import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1
import Mathlib

/-!
A reduction of `OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1.H2` (Osin's small-cancellation
quotient theorem for one cyclic peripheral subgroup) to pure Gromov word-hyperbolic group
theory, decomposing it into three canonical theorems:

1. `H1`: Gromov-Bowditch theorem: every finitely presented group with a linear Dehn function
   is Gromov word-hyperbolic.
2. `H2`: Ol'shanskii's small-cancellation quotient theorem (1993) for a torsion-free Gromov
   word-hyperbolic group: collapsing one element into a suitable subgroup while preserving
   hyperbolicity, torsion-freeness, non-commutativity, and primitivity of a distinguished element.
3. `H3`: Relative hyperbolicity (linear relative Dehn function) of a torsion-free Gromov
   word-hyperbolic group with respect to a trivial or primitive cyclic subgroup
   (Bowditch 2012 / Farb 1998 / Osin 2006).

Inside `main`, we prove completely from scratch:
- Every torsion-free group with a linear relative Dehn function with respect to a cyclic
  subgroup `⟨a⟩` admits a finite presentation with a linear Dehn function (since `⟨a⟩` is
  either trivial or free of rank 1).
- Malnormality of the cyclic peripheral subgroup `⟨a⟩` in any torsion-free group with a
  linear relative Dehn function relative to `⟨a⟩`, via a 1-cocycle into the semidirect
  product `((G ⧸ ⟨a⟩) →₀ ℤ) ⋊ G` whose `L¹` norm grows linearly on conjugating words of
  constant relative length.
- Primitivity from malnormality and injectivity of `η` on `⟨a⟩` from primitivity of `η a`
  and torsion-freeness of `K`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1

/- ### Part 1: Elementary helpers for cyclic subgroups and lists -/

private theorem zpow_injective {G : Type} [Group G]
    (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) {a : G} (ha : a ≠ 1) :
    Function.Injective (fun n : ℤ => a ^ n) := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact ha (ht a n hn.ne' hpow)

private theorem exists_powersEquiv {G : Type} [Group G]
    (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) (a : G) (ha : a ≠ 1) :
    ∃ e : Multiplicative ℤ ≃* Subgroup.zpowers a,
      e (Multiplicative.ofAdd (1 : ℤ)) = ⟨a, Subgroup.mem_zpowers a⟩ := by
  let e : Multiplicative ℤ ≃* Subgroup.zpowers a :=
    MulEquiv.ofBijective (zpowersHom G a).rangeRestrict
      ⟨fun _ _ h => zpow_injective ht ha (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  refine ⟨e, Subtype.ext ?_⟩
  change a ^ (1 : ℤ) = a
  simp

private theorem primitive_ne_one {G : Type} [Group G] {a : G}
    (h : ∀ g : G, ∀ n : ℤ, g ^ n = a → n = 1 ∨ n = -1) : a ≠ 1 := by
  rintro rfl
  have hn := h 1 0 (by simp)
  omega

private theorem primitive_of_malnormal {G : Type} [Group G] (a : G) (ha : a ≠ 1)
    (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hm : ∀ u x : G, x ∈ Subgroup.zpowers a → x ≠ 1 →
      u * x * u⁻¹ ∈ Subgroup.zpowers a → u ∈ Subgroup.zpowers a) :
    ∀ g : G, ∀ n : ℤ, g ^ n = a → n = 1 ∨ n = -1 := by
  intro h n he
  have hcomm : Commute h a := he ▸ (Commute.refl h).zpow_right n
  have hconj : h * a * h⁻¹ = a := by
    rw [hcomm.eq, mul_inv_cancel_right]
  have hm' : h ∈ Subgroup.zpowers a :=
    hm h a (Subgroup.mem_zpowers a) ha (hconj.symm ▸ Subgroup.mem_zpowers a)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm'
  have hkn : k * n = 1 := zpow_injective ht ha (by simpa only [zpow_mul, zpow_one] using he)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkn with hpos | hneg
  · exact Or.inl hpos.2
  · exact Or.inr hneg.2

private lemma list_prod_map_hom {W₁ W₂ : Type} [Group W₁] [Group W₂] (ψ : W₁ →* W₂)
    (L : List (W₁ × W₁)) :
    ψ (L.map fun (u, r) => u * r * u⁻¹).prod =
      ((L.map fun (u, r) => (ψ u, ψ r)).map fun (u, r) => u * r * u⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rcases q with ⟨u, r⟩
    simp [map_mul, map_inv, ih]

private def evalRel {G : Type} [Group G] {m : ℕ} {a : G}
    (l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool)) :
    Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a) :=
  (l.map fun (s, b) =>
    let x : Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a) :=
      s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
    cond b x x⁻¹).prod

private lemma evalRel_append {G : Type} [Group G] {m : ℕ} {a : G}
    (l₁ l₂ : List ((Fin m ⊕ Subgroup.zpowers a) × Bool)) :
    evalRel (l₁ ++ l₂) = evalRel l₁ * evalRel l₂ := by
  simp [evalRel, List.map_append, List.prod_append]

private def invRelList {α : Type*} (l : List (α × Bool)) : List (α × Bool) :=
  (l.reverse).map fun (s, b) => (s, !b)

private lemma invRelList_length {α : Type*} (l : List (α × Bool)) :
    (invRelList l).length = l.length := by
  simp [invRelList]

private lemma evalRel_invRelList {G : Type} [Group G] {m : ℕ} {a : G}
    (l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool)) :
    evalRel (invRelList l) = (evalRel l)⁻¹ := by
  induction l with
  | nil => simp [invRelList, evalRel]
  | cons p rest ih =>
    rcases p with ⟨s, b⟩
    simp only [invRelList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalRel_append]
    change evalRel (invRelList rest) * _ = _
    rw [ih]
    cases b <;> simp [evalRel, mul_inv_rev]

private lemma exists_evalRel_eq {G : Type} [Group G] {m : ℕ} {a : G}
    (w : Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)) :
    ∃ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool), evalRel l = w := by
  induction w using Monoid.Coprod.induction_on with
  | inl s =>
    induction s using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp [evalRel]⟩
    | of i => exact ⟨[(Sum.inl i, true)], by simp [evalRel]⟩
    | inv_of i => exact ⟨[(Sum.inl i, false)], by simp [evalRel]⟩
    | mul s₁ s₂ h₁ h₂ =>
      obtain ⟨l₁, hl₁⟩ := h₁
      obtain ⟨l₂, hl₂⟩ := h₂
      refine ⟨l₁ ++ l₂, ?_⟩
      rw [evalRel_append, hl₁, hl₂, map_mul]
  | inr h => exact ⟨[(Sum.inr h, true)], by simp [evalRel]⟩
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨l₁, hl₁⟩ := h₁
    obtain ⟨l₂, hl₂⟩ := h₂
    exact ⟨l₁ ++ l₂, by rw [evalRel_append, hl₁, hl₂]⟩

/- ### Part 2: Linear relative Dehn function relative to `⟨a⟩` implies linear Dehn function -/

private lemma eval_free_mk {G : Type} [Group G] {n : ℕ} (ψ : FreeGroup (Fin n) →* G)
    (l : List (Fin n × Bool)) :
    ψ (FreeGroup.mk l) =
      (l.map fun (i, b) => cond b (ψ (FreeGroup.of i)) (ψ (FreeGroup.of i))⁻¹).prod := by
  induction l with
  | nil =>
    change ψ 1 = 1
    simp
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    have hcons : FreeGroup.mk ((i, b) :: rest) = FreeGroup.mk [(i, b)] * FreeGroup.mk rest := rfl
    rw [hcons, map_mul, ih]
    cases b
    · have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [hinv, map_inv]
      simp
    · have hpos : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [hpos]
      simp

private theorem linDehn_of_rh {G : Type} [Group G] (a : G)
    (htf : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hrh :
      ∃ (m : ℕ) (X : Fin m → G),
        let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
        let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
        ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
          ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
            let w := (l.map fun (s, b) =>
              let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
              cond b x x⁻¹).prod
            p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
              (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod) :
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* G) (R : Set (FreeGroup (Fin n))) (C : ℕ),
      Function.Surjective f ∧ R.Finite ∧ (∀ r ∈ R, f r = 1) ∧
      ∀ l : List (Fin n × Bool),
        f (FreeGroup.mk l) = 1 →
        ∃ L : List (FreeGroup (Fin n) × FreeGroup (Fin n)),
          L.length ≤ C * l.length ∧
          (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
          FreeGroup.mk l = (L.map fun (u, r) => u * r * u⁻¹).prod := by
  obtain ⟨m, X, hrh⟩ := hrh
  dsimp only at hrh
  obtain ⟨R, C, hsurj, hfin, hRker, hDehn⟩ := hrh
  let H := Subgroup.zpowers a
  let W := Monoid.Coprod (FreeGroup (Fin m)) H
  let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  by_cases ha : a = 1
  · have hH_one : ∀ h : H, h = 1 := by
      intro h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
      apply Subtype.ext
      rw [← hk, ha, one_zpow]
      rfl
    let ψ : FreeGroup (Fin m) →* W := Monoid.Coprod.inl
    let ψInv : W →* FreeGroup (Fin m) := Monoid.Coprod.lift (MonoidHom.id _) 1
    have hleft : ∀ s : FreeGroup (Fin m), ψInv (ψ s) = s := fun _ => rfl
    have hright : ∀ w : W, ψ (ψInv w) = w := by
      intro w
      induction w using Monoid.Coprod.induction_on with
      | inl s => rfl
      | inr h =>
        rw [hH_one h]
        simp [ψ, ψInv]
      | mul w₁ w₂ h₁ h₂ => simp [map_mul, h₁, h₂]
    refine ⟨m, p.comp ψ, ψInv '' R, C, ?_, hfin.image _, ?_, ?_⟩
    · intro g
      obtain ⟨w, rfl⟩ := hsurj g
      refine ⟨ψInv w, ?_⟩
      change p (ψ (ψInv w)) = p w
      rw [hright w]
    · rintro _ ⟨r, hr, rfl⟩
      change p (ψ (ψInv r)) = 1
      rw [hright r]
      exact hRker r hr
    · intro l hl
      let l' : List ((Fin m ⊕ H) × Bool) := l.map fun (i, b) => (Sum.inl i, b)
      have heval : evalRel l' = ψ (FreeGroup.mk l) := by
        rw [eval_free_mk ψ l]
        simp only [evalRel, l', List.map_map]
        congr 1
      have hpw : p (evalRel l') = 1 := by
        rw [heval]
        exact hl
      obtain ⟨L, hLlen, hLmem, hLprod⟩ := hDehn l' hpw
      refine ⟨L.map fun (u, r) => (ψInv u, ψInv r), ?_, ?_, ?_⟩
      · simpa [l'] using hLlen
      · intro q hq
        obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
        rcases hLmem (u, r) hqr with hr | hr
        · exact Or.inl ⟨r, hr, rfl⟩
        · exact Or.inr ⟨r⁻¹, hr, map_inv ψInv r⟩
      · have hLprod' : evalRel l' = (L.map fun (u, r) => u * r * u⁻¹).prod := hLprod
        have h1 := congrArg ψInv hLprod'
        rw [heval, hleft, list_prod_map_hom ψInv L] at h1
        exact h1
  · obtain ⟨ea, hea⟩ := exists_powersEquiv htf a ha
    let exp : H →* Multiplicative ℤ := ea.symm.toMonoidHom
    let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
    have hexp_a : exp aH = Multiplicative.ofAdd (1 : ℤ) := by
      change ea.symm ⟨a, Subgroup.mem_zpowers a⟩ = Multiplicative.ofAdd (1 : ℤ)
      rw [← hea, MulEquiv.symm_apply_apply]
    let tFree : FreeGroup (Fin (m + 1)) := FreeGroup.of (Fin.last m)
    let ψ : FreeGroup (Fin (m + 1)) →* W :=
      FreeGroup.lift (Fin.lastCases (Monoid.Coprod.inr aH)
        (fun i => Monoid.Coprod.inl (FreeGroup.of i)))
    let toLast : Multiplicative ℤ →* FreeGroup (Fin (m + 1)) := zpowersHom _ tFree
    let ψInv : W →* FreeGroup (Fin (m + 1)) :=
      Monoid.Coprod.lift
        (FreeGroup.lift (fun i => FreeGroup.of i.castSucc))
        (toLast.comp exp)
    have hleft : ∀ s : FreeGroup (Fin (m + 1)), ψInv (ψ s) = s := by
      have hcomp : ψInv.comp ψ = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
          dsimp only [ψ, ψInv]
          rw [FreeGroup.lift_apply_of, Fin.lastCases_last, Monoid.Coprod.lift_apply_inr,
            MonoidHom.comp_apply, hexp_a]
          change tFree ^ (1 : ℤ) = tFree
          simp
        · intro j
          rw [MonoidHom.comp_apply, MonoidHom.id_apply]
          dsimp only [ψ, ψInv]
          rw [FreeGroup.lift_apply_of, Fin.lastCases_castSucc, Monoid.Coprod.lift_apply_inl,
            FreeGroup.lift_apply_of]
      intro s
      exact DFunLike.congr_fun hcomp s
    have hright : ∀ w : W, ψ (ψInv w) = w := by
      have hcomp : ψ.comp ψInv = MonoidHom.id _ := by
        apply Monoid.Coprod.hom_ext
        · apply FreeGroup.ext_hom
          intro j
          change ψ (ψInv (Monoid.Coprod.inl (FreeGroup.of j))) = Monoid.Coprod.inl (FreeGroup.of j)
          dsimp only [ψ, ψInv]
          rw [Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
            Fin.lastCases_castSucc]
        · ext h
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
          have hkh : h = aH ^ k := Subtype.ext (by simpa [aH] using hk.symm)
          rw [hkh]
          simp only [MonoidHom.comp_apply, map_zpow]
          change (ψ (toLast (exp aH))) ^ k = (Monoid.Coprod.inr aH) ^ k
          rw [hexp_a]
          change (ψ (tFree ^ (1 : ℤ))) ^ k = (Monoid.Coprod.inr aH) ^ k
          rw [zpow_one]
          dsimp only [ψ, tFree]
          rw [FreeGroup.lift_apply_of, Fin.lastCases_last]
      intro w
      exact DFunLike.congr_fun hcomp w
    refine ⟨m + 1, p.comp ψ, ψInv '' R, C, ?_, hfin.image _, ?_, ?_⟩
    · intro g
      obtain ⟨w, rfl⟩ := hsurj g
      refine ⟨ψInv w, ?_⟩
      change p (ψ (ψInv w)) = p w
      rw [hright w]
    · rintro _ ⟨r, hr, rfl⟩
      change p (ψ (ψInv r)) = 1
      rw [hright r]
      exact hRker r hr
    · intro l hl
      let l' : List ((Fin m ⊕ H) × Bool) :=
        l.map fun (i, b) => (Fin.lastCases (Sum.inr aH) (fun j => Sum.inl j) i, b)
      have heval : evalRel l' = ψ (FreeGroup.mk l) := by
        rw [eval_free_mk ψ l]
        simp only [evalRel, l', List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rcases p with ⟨i, b⟩
        refine Fin.lastCases ?_ ?_ i
        · cases b <;> simp [ψ]
        · intro j
          cases b <;> simp [ψ]
      have hpw : p (evalRel l') = 1 := by
        rw [heval]
        exact hl
      obtain ⟨L, hLlen, hLmem, hLprod⟩ := hDehn l' hpw
      refine ⟨L.map fun (u, r) => (ψInv u, ψInv r), ?_, ?_, ?_⟩
      · simpa [l'] using hLlen
      · intro q hq
        obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
        rcases hLmem (u, r) hqr with hr | hr
        · exact Or.inl ⟨r, hr, rfl⟩
        · exact Or.inr ⟨r⁻¹, hr, map_inv ψInv r⟩
      · have hLprod' : evalRel l' = (L.map fun (u, r) => u * r * u⁻¹).prod := hLprod
        have h1 := congrArg ψInv hLprod'
        rw [heval, hleft, list_prod_map_hom ψInv L] at h1
        exact h1

/- ### Part 3: Malnormality of `⟨a⟩` via a 1-cocycle into `((G ⧸ ⟨a⟩) →₀ ℤ) ⋊ G` -/

private noncomputable def actV {G : Type} [Group G] {H : Subgroup G}
    (g : G) (v : (G ⧸ H) →₀ ℤ) : (G ⧸ H) →₀ ℤ :=
  v.mapDomain (fun q : G ⧸ H => g • q)

private lemma actV_one {G : Type} [Group G] {H : Subgroup G} (v : (G ⧸ H) →₀ ℤ) :
    actV (1 : G) v = v := by
  have hfun : (fun q : G ⧸ H => (1 : G) • q) = id := by
    funext q
    exact one_smul G q
  rw [actV, hfun, Finsupp.mapDomain_id]

private lemma actV_mul {G : Type} [Group G] {H : Subgroup G}
    (g₁ g₂ : G) (v : (G ⧸ H) →₀ ℤ) :
    actV (g₁ * g₂) v = actV g₁ (actV g₂ v) := by
  have hfun : (fun q : G ⧸ H => (g₁ * g₂) • q) =
      (fun q : G ⧸ H => g₁ • q) ∘ (fun q : G ⧸ H => g₂ • q) := by
    funext q
    exact mul_smul g₁ g₂ q
  rw [actV, actV, actV, hfun, Finsupp.mapDomain_comp]

private lemma actV_add {G : Type} [Group G] {H : Subgroup G}
    (g : G) (v₁ v₂ : (G ⧸ H) →₀ ℤ) :
    actV g (v₁ + v₂) = actV g v₁ + actV g v₂ :=
  Finsupp.mapDomain_add

private lemma actV_zero {G : Type} [Group G] {H : Subgroup G} (g : G) :
    actV g (0 : (G ⧸ H) →₀ ℤ) = 0 :=
  Finsupp.mapDomain_zero

private lemma actV_neg {G : Type} [Group G] {H : Subgroup G}
    (g : G) (v : (G ⧸ H) →₀ ℤ) :
    actV g (-v) = -actV g v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← actV_add, neg_add_cancel, actV_zero]

private lemma actV_single {G : Type} [Group G] {H : Subgroup G}
    (g : G) (q : G ⧸ H) (k : ℤ) :
    actV g (Finsupp.single q k) = Finsupp.single (g • q) k :=
  Finsupp.mapDomain_single

private def l1V {α : Type*} (v : α →₀ ℤ) : ℕ :=
  v.sum (fun _ k => k.natAbs)

private lemma l1V_zero {α : Type*} : l1V (0 : α →₀ ℤ) = 0 := by
  simp [l1V]

private lemma l1V_neg {α : Type*} (v : α →₀ ℤ) : l1V (-v) = l1V v := by
  classical
  simp only [l1V, Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, Int.natAbs_neg]

private lemma l1V_add_le {α : Type*} (v₁ v₂ : α →₀ ℤ) :
    l1V (v₁ + v₂) ≤ l1V v₁ + l1V v₂ := by
  classical
  let s := v₁.support ∪ v₂.support
  have h12 : l1V (v₁ + v₂) = ∑ q ∈ s, (v₁ q + v₂ q).natAbs := by
    unfold l1V Finsupp.sum
    refine Finset.sum_subset (Finsupp.support_add.trans Finset.Subset.rfl) ?_
    intro q _ hq
    simp [Finsupp.notMem_support_iff.mp hq]
  have h1 : l1V v₁ = ∑ q ∈ s, (v₁ q).natAbs := by
    unfold l1V Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro q _ hq
    simp [Finsupp.notMem_support_iff.mp hq]
  have h2 : l1V v₂ = ∑ q ∈ s, (v₂ q).natAbs := by
    unfold l1V Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro q _ hq
    simp [Finsupp.notMem_support_iff.mp hq]
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => Int.natAbs_add_le (v₁ q) (v₂ q)

private lemma l1V_actV {G : Type} [Group G] {H : Subgroup G}
    (g : G) (v : (G ⧸ H) →₀ ℤ) :
    l1V (actV g v) = l1V v := by
  unfold l1V actV
  rw [Finsupp.sum_mapDomain_index_inj (MulAction.injective g)]

private lemma natAbs_apply_le_l1V {α : Type*} (v : α →₀ ℤ) (q : α) :
    (v q).natAbs ≤ l1V v := by
  classical
  by_cases hq : q ∈ v.support
  · exact Finset.single_le_sum (f := fun x => (v x).natAbs) (fun _ _ => Nat.zero_le _) hq
  · simp [Finsupp.notMem_support_iff.mp hq]

private structure Semi (G : Type) [Group G] (H : Subgroup G) where
  v : (G ⧸ H) →₀ ℤ
  g : G

private lemma Semi.ext {G : Type} [Group G] {H : Subgroup G} {x y : Semi G H}
    (hv : x.v = y.v) (hg : x.g = y.g) : x = y := by
  cases x
  cases y
  simp_all

private noncomputable instance instGroupSemi {G : Type} [Group G] (H : Subgroup G) :
    Group (Semi G H) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.v + actV x.g y.v, x.g * y.g⟩
  inv x := ⟨-(actV x.g⁻¹ x.v), x.g⁻¹⟩
  mul_assoc x y z := by
    apply Semi.ext
    · change x.v + actV x.g y.v + actV (x.g * y.g) z.v =
        x.v + actV x.g (y.v + actV y.g z.v)
      rw [actV_add, actV_mul, add_assoc]
    · exact mul_assoc x.g y.g z.g
  one_mul x := by
    apply Semi.ext
    · change 0 + actV (1 : G) x.v = x.v
      rw [zero_add, actV_one]
    · exact one_mul x.g
  mul_one x := by
    apply Semi.ext
    · change x.v + actV x.g 0 = x.v
      rw [actV_zero, add_zero]
    · exact mul_one x.g
  inv_mul_cancel x := by
    apply Semi.ext
    · change -(actV x.g⁻¹ x.v) + actV x.g⁻¹ x.v = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel x.g

private lemma semi_conj_of_g_eq_one {G : Type} [Group G] {H : Subgroup G}
    (u r : Semi G H) (hr : r.g = 1) :
    u * r * u⁻¹ = ⟨actV u.g r.v, 1⟩ := by
  apply Semi.ext
  · change u.v + actV u.g r.v + actV (u.g * r.g) (-(actV u.g⁻¹ u.v)) = actV u.g r.v
    rw [hr, mul_one, actV_neg, ← actV_mul, mul_inv_cancel, actV_one]
    abel
  · change u.g * r.g * u.g⁻¹ = 1
    rw [hr, mul_one, mul_inv_cancel]

private lemma semi_inv_of_g_eq_one {G : Type} [Group G] {H : Subgroup G}
    (r : Semi G H) (hr : r.g = 1) :
    r⁻¹ = ⟨-r.v, 1⟩ := by
  apply Semi.ext
  · change -(actV r.g⁻¹ r.v) = -r.v
    rw [hr, inv_one, actV_one]
  · change r.g⁻¹ = 1
    rw [hr, inv_one]

private lemma semi_prod_l1_le {G : Type} [Group G] {H : Subgroup G} {W : Type} [Group W]
    (Φ : W →* Semi G H) (M : ℕ) (L : List (W × W))
    (hker : ∀ q ∈ L, (Φ q.2).g = 1)
    (hbd : ∀ q ∈ L, l1V (Φ q.2).v ≤ M) :
    (Φ (L.map fun (u, r) => u * r * u⁻¹).prod).g = 1 ∧
      l1V (Φ (L.map fun (u, r) => u * r * u⁻¹).prod).v ≤ L.length * M := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, List.length_nil, zero_mul]
    exact ⟨rfl, by change l1V 0 ≤ 0; simp [l1V_zero]⟩
  | cons q rest ih =>
    rcases q with ⟨u, r⟩
    have hker_r : (Φ r).g = 1 := hker (u, r) (by simp)
    have hbd_r : l1V (Φ r).v ≤ M := hbd (u, r) (by simp)
    obtain ⟨ihg, ihl⟩ := ih
      (fun p hp => hker p (List.mem_cons_of_mem _ hp))
      (fun p hp => hbd p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.prod_cons, map_mul, map_inv, List.length_cons]
    have hconj : Φ u * Φ r * (Φ u)⁻¹ = ⟨actV (Φ u).g (Φ r).v, 1⟩ :=
      semi_conj_of_g_eq_one (Φ u) (Φ r) hker_r
    rw [hconj]
    constructor
    · change (1 : G) * (Φ (rest.map fun (u, r) => u * r * u⁻¹).prod).g = 1
      rw [one_mul, ihg]
    · change l1V (actV (Φ u).g (Φ r).v +
        actV (1 : G) (Φ (rest.map fun (u, r) => u * r * u⁻¹).prod).v) ≤ (rest.length + 1) * M
      rw [actV_one]
      have h1 := l1V_add_le (actV (Φ u).g (Φ r).v)
        (Φ (rest.map fun (u, r) => u * r * u⁻¹).prod).v
      rw [l1V_actV] at h1
      calc
        l1V (actV (Φ u).g (Φ r).v +
            (Φ (rest.map fun (u, r) => u * r * u⁻¹).prod).v)
          ≤ l1V (Φ r).v + l1V (Φ (rest.map fun (u, r) => u * r * u⁻¹).prod).v := h1
        _ ≤ M + rest.length * M := Nat.add_le_add hbd_r ihl
        _ = (rest.length + 1) * M := by ring

private theorem malnormal_of_rh {G : Type} [Group G] (a : G)
    (htf : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hrh :
      ∃ (m : ℕ) (X : Fin m → G),
        let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
        let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
        ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
          ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
            let w := (l.map fun (s, b) =>
              let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
              cond b x x⁻¹).prod
            p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
              (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod) :
    ∀ u x : G, x ∈ Subgroup.zpowers a → x ≠ 1 →
      u * x * u⁻¹ ∈ Subgroup.zpowers a → u ∈ Subgroup.zpowers a := by
  classical
  intro u x hx hxne hux
  by_contra hu
  have ha : a ≠ 1 := by
    rintro rfl
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact hxne (by rw [← hk, one_zpow])
  obtain ⟨m, X, hrh⟩ := hrh
  dsimp only at hrh
  obtain ⟨R, C, hsurj, hfin, hRker, hDehn⟩ := hrh
  let H := Subgroup.zpowers a
  let W := Monoid.Coprod (FreeGroup (Fin m)) H
  let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  obtain ⟨ea, _⟩ := exists_powersEquiv htf a ha
  let expZ : H → ℤ := fun h => Multiplicative.toAdd (ea.symm h)
  have hexpZ_one : expZ 1 = 0 := by
    simp [expZ]
  have hexpZ_mul : ∀ h₁ h₂ : H, expZ (h₁ * h₂) = expZ h₁ + expZ h₂ := by
    intro h₁ h₂
    simp [expZ, map_mul]
  have hexpZ_pow : ∀ (h : H) (n : ℕ), expZ (h ^ n) = (n : ℤ) * expZ h := by
    intro h n
    induction n with
    | zero => simp [hexpZ_one]
    | succ n ih =>
      rw [pow_succ, hexpZ_mul, ih]
      push_cast
      ring
  let q1 : G ⧸ H := ((1 : G) : G ⧸ H)
  have hsmul_H_one : ∀ h : H, (h : G) • q1 = q1 := by
    intro h
    change ((h.1 * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one, QuotientGroup.eq]
    simp [inv_mem h.2]
  let φH : H →* Semi G H :=
    { toFun := fun h => ⟨Finsupp.single q1 (expZ h), h.1⟩
      map_one' := by
        apply Semi.ext
        · simp [hexpZ_one]
          rfl
        · rfl
      map_mul' := fun h₁ h₂ => by
        apply Semi.ext
        · change Finsupp.single q1 (expZ (h₁ * h₂)) =
            Finsupp.single q1 (expZ h₁) +
              actV h₁.1 (Finsupp.single q1 (expZ h₂))
          rw [actV_single, hsmul_H_one h₁, ← Finsupp.single_add, hexpZ_mul]
        · rfl }
  let Φ : W →* Semi G H :=
    Monoid.Coprod.lift (FreeGroup.lift fun i => ⟨0, X i⟩) φH
  have hΦ_g : ∀ w : W, (Φ w).g = p w := by
    let proj : Semi G H →* G :=
      { toFun := Semi.g
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hcomp : proj.comp Φ = p := by
      apply Monoid.Coprod.hom_ext
      · apply FreeGroup.ext_hom
        intro i
        simp [proj, Φ, p]
      · ext h
        simp [proj, Φ, φH, p]
    intro w
    exact DFunLike.congr_fun hcomp w
  let M : ℕ := hfin.toFinset.sup (fun r => l1V (Φ r).v)
  have hM : ∀ r ∈ R, l1V (Φ r).v ≤ M := fun r hr =>
    Finset.le_sup (f := fun r => l1V (Φ r).v) (hfin.mem_toFinset.mpr hr)
  obtain ⟨uW, huW⟩ := hsurj u
  obtain ⟨lu, hlu⟩ := exists_evalRel_eq uW
  have hpu : p (evalRel lu) = u := by rw [hlu, huW]
  let xH : H := ⟨x, hx⟩
  let yH : H := ⟨u * x * u⁻¹, hux⟩
  have hxZ_ne : expZ xH ≠ 0 := by
    intro h0
    have he1 : ea.symm xH = 1 := by
      change Multiplicative.toAdd (ea.symm xH) = 0 at h0
      exact Multiplicative.toAdd.injective (by simpa using h0)
    have hx1 : xH = 1 := by
      have := congrArg ea he1
      simpa using this
    exact hxne (congrArg Subtype.val hx1)
  have hxabs_pos : 1 ≤ (expZ xH).natAbs := Int.natAbs_pos.mpr hxZ_ne
  let v0 : (G ⧸ H) →₀ ℤ := (Φ (evalRel lu)).v
  let q0 : G ⧸ H := (u : G ⧸ H)
  have hq0_ne : q0 ≠ q1 := by
    intro hq
    have hmem : u⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hq
    rw [mul_one] at hmem
    exact hu (by simpa using inv_mem hmem)
  let N0 : ℕ := C * (2 * lu.length + 2) * M + 2 * l1V v0 + 1
  let lN : List ((Fin m ⊕ H) × Bool) :=
    lu ++ [(Sum.inr (xH ^ N0), true)] ++ invRelList lu ++ [(Sum.inr (yH ^ N0), false)]
  have hlN_len : lN.length = 2 * lu.length + 2 := by
    simp [lN, invRelList_length]
    omega
  have hlN_eval :
      evalRel lN =
        evalRel lu * Monoid.Coprod.inr (xH ^ N0) * (evalRel lu)⁻¹ *
          (Monoid.Coprod.inr (yH ^ N0))⁻¹ := by
    dsimp only [lN]
    rw [evalRel_append, evalRel_append, evalRel_append, evalRel_invRelList]
    simp [evalRel]
  have hplN : p (evalRel lN) = 1 := by
    rw [hlN_eval, map_mul, map_mul, map_mul, map_inv, map_inv, hpu]
    change u * (xH ^ N0 : H).1 * u⁻¹ * ((yH ^ N0 : H).1)⁻¹ = 1
    have hconj_pow : u * x ^ N0 * u⁻¹ = (u * x * u⁻¹) ^ N0 := by
      rw [conj_pow]
    change u * x ^ N0 * u⁻¹ * ((u * x * u⁻¹) ^ N0)⁻¹ = 1
    rw [hconj_pow, mul_inv_cancel]
  obtain ⟨L, hLlen, hLmem, hLprod⟩ := hDehn lN hplN
  have hL_ker : ∀ q ∈ L, (Φ q.2).g = 1 := by
    intro q hq
    rw [hΦ_g]
    rcases hLmem q hq with hr | hr
    · exact hRker q.2 hr
    · have := hRker q.2⁻¹ hr
      simpa [map_inv] using this
  have hL_bd : ∀ q ∈ L, l1V (Φ q.2).v ≤ M := by
    intro q hq
    rcases hLmem q hq with hr | hr
    · exact hM q.2 hr
    · have hker_inv : (Φ q.2⁻¹).g = 1 := by
        rw [hΦ_g]
        exact hRker q.2⁻¹ hr
      have hinv : Φ q.2 = ⟨-(Φ q.2⁻¹).v, 1⟩ := by
        have h1 := semi_inv_of_g_eq_one (Φ q.2⁻¹) hker_inv
        calc
          Φ q.2 = (Φ q.2⁻¹)⁻¹ := by rw [map_inv, inv_inv]
          _ = ⟨-(Φ q.2⁻¹).v, 1⟩ := h1
      rw [hinv, l1V_neg]
      exact hM q.2⁻¹ hr
  have hupper : l1V (Φ (evalRel lN)).v ≤ C * (2 * lu.length + 2) * M := by
    have hLprod' : evalRel lN = (L.map fun (u, r) => u * r * u⁻¹).prod := hLprod
    rw [hLprod']
    have h1 := (semi_prod_l1_le Φ M L hL_ker hL_bd).2
    calc
      l1V (Φ (L.map fun (u, r) => u * r * u⁻¹).prod).v
        ≤ L.length * M := h1
      _ ≤ (C * lN.length) * M := Nat.mul_le_mul_right M hLlen
      _ = C * (2 * lu.length + 2) * M := by rw [hlN_len]
  have hΦ_u : Φ (evalRel lu) = ⟨v0, u⟩ := Semi.ext rfl (by rw [hΦ_g, hpu])
  have hΦ_x : Φ (Monoid.Coprod.inr (xH ^ N0)) =
      ⟨Finsupp.single q1 ((N0 : ℤ) * expZ xH), x ^ N0⟩ := by
    apply Semi.ext
    · change Finsupp.single q1 (expZ (xH ^ N0)) = Finsupp.single q1 ((N0 : ℤ) * expZ xH)
      rw [hexpZ_pow]
    · rfl
  have hΦ_y : Φ ((Monoid.Coprod.inr (yH ^ N0))⁻¹) =
      ⟨Finsupp.single q1 (-((N0 : ℤ) * expZ yH)), ((u * x * u⁻¹) ^ N0)⁻¹⟩ := by
    have h1 : (Monoid.Coprod.inr (yH ^ N0) : W)⁻¹ = Monoid.Coprod.inr ((yH ^ N0)⁻¹) := by
      rw [map_inv]
    rw [h1]
    apply Semi.ext
    · change Finsupp.single q1 (expZ ((yH ^ N0)⁻¹)) = Finsupp.single q1 (-((N0 : ℤ) * expZ yH))
      have hinvZ : expZ ((yH ^ N0)⁻¹) = -expZ (yH ^ N0) := by
        have := hexpZ_mul (yH ^ N0) (yH ^ N0)⁻¹
        rw [mul_inv_cancel, hexpZ_one] at this
        omega
      rw [hinvZ, hexpZ_pow]
    · rfl
  have hΦ_lN_v :
      (Φ (evalRel lN)).v =
        v0 + Finsupp.single q0 ((N0 : ℤ) * expZ xH) +
          (-(actV ((u * x * u⁻¹) ^ N0) v0)) +
          Finsupp.single q1 (-((N0 : ℤ) * expZ yH)) := by
    rw [hlN_eval, map_mul, map_mul, map_mul, map_inv, hΦ_u, hΦ_x, hΦ_y]
    change v0 + actV u (Finsupp.single q1 ((N0 : ℤ) * expZ xH)) +
        actV (u * x ^ N0) (-(actV u⁻¹ v0)) +
        actV (u * x ^ N0 * u⁻¹) (Finsupp.single q1 (-((N0 : ℤ) * expZ yH))) = _
    have hsmul_u : u • q1 = q0 := by
      change ((u * 1 : G) : G ⧸ H) = (u : G ⧸ H)
      rw [mul_one]
    have hconj_eq : u * x ^ N0 * u⁻¹ = (u * x * u⁻¹) ^ N0 := by
      rw [conj_pow]
    have hyN_mem : (u * x * u⁻¹) ^ N0 ∈ H := Subgroup.pow_mem H hux N0
    have hsmul_yN : ((u * x * u⁻¹) ^ N0) • q1 = q1 :=
      hsmul_H_one ⟨(u * x * u⁻¹) ^ N0, hyN_mem⟩
    rw [actV_single, hsmul_u, actV_neg, ← actV_mul, hconj_eq, actV_single, hsmul_yN]
  have hcoord :
      (Φ (evalRel lN)).v q0 =
        v0 q0 + (N0 : ℤ) * expZ xH - (actV ((u * x * u⁻¹) ^ N0) v0) q0 := by
    rw [hΦ_lN_v]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same, Finsupp.single_apply]
    split_ifs with h
    · exact False.elim (hq0_ne (by simp_all))
    · ring
  have hval_le : ((Φ (evalRel lN)).v q0).natAbs ≤ C * (2 * lu.length + 2) * M :=
    (natAbs_apply_le_l1V (Φ (evalRel lN)).v q0).trans hupper
  have hv0_le : (v0 q0).natAbs ≤ l1V v0 := natAbs_apply_le_l1V v0 q0
  have hvy_le : ((actV ((u * x * u⁻¹) ^ N0) v0) q0).natAbs ≤ l1V v0 := by
    calc
      ((actV ((u * x * u⁻¹) ^ N0) v0) q0).natAbs
        ≤ l1V (actV ((u * x * u⁻¹) ^ N0) v0) := natAbs_apply_le_l1V _ q0
      _ = l1V v0 := l1V_actV _ v0
  have htri :
      ((N0 : ℤ) * expZ xH).natAbs ≤
        ((Φ (evalRel lN)).v q0).natAbs + (v0 q0).natAbs +
          ((actV ((u * x * u⁻¹) ^ N0) v0) q0).natAbs := by
    have heq : (N0 : ℤ) * expZ xH =
        (Φ (evalRel lN)).v q0 + (-(v0 q0)) + (actV ((u * x * u⁻¹) ^ N0) v0) q0 := by
      omega
    calc
      ((N0 : ℤ) * expZ xH).natAbs
        ≤ ((Φ (evalRel lN)).v q0 + (-(v0 q0))).natAbs +
            ((actV ((u * x * u⁻¹) ^ N0) v0) q0).natAbs := by
          rw [heq]
          exact Int.natAbs_add_le _ _
      _ ≤ ((Φ (evalRel lN)).v q0).natAbs + (-(v0 q0)).natAbs +
            ((actV ((u * x * u⁻¹) ^ N0) v0) q0).natAbs := by
          exact Nat.add_le_add_right (Int.natAbs_add_le _ _) _
      _ = _ := by rw [Int.natAbs_neg]
  have hmul_abs : ((N0 : ℤ) * expZ xH).natAbs = N0 * (expZ xH).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hge : N0 ≤ N0 * (expZ xH).natAbs := by
    simpa using Nat.mul_le_mul_left N0 hxabs_pos
  omega

/- ### Part 4: Sub-reduction hypotheses and `main` -/

/-- Gromov-Bowditch theorem: every finitely presented group with a linear Dehn function is
Gromov word-hyperbolic. -/
def H1 : Prop :=
  let IsLinDehn (G : Type) [Group G] :=
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* G) (R : Set (FreeGroup (Fin n))) (C : ℕ),
      Function.Surjective f ∧ R.Finite ∧ (∀ r ∈ R, f r = 1) ∧
      ∀ l : List (Fin n × Bool),
        f (FreeGroup.mk l) = 1 →
        ∃ L : List (FreeGroup (Fin n) × FreeGroup (Fin n)),
          L.length ≤ C * l.length ∧
          (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
          FreeGroup.mk l = (L.map fun (u, r) => u * r * u⁻¹).prod
  let IsHyp (G : Type) [Group G] :=
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* G), Function.Surjective f ∧
      ∃ δ : ℕ, ∀ x y z w : G,
        let d (u v : G) := sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
        d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  ∀ (G : Type) [Group G], IsLinDehn G → IsHyp G

/-- Ol'shanskii's small-cancellation quotient theorem for a torsion-free Gromov word-hyperbolic
group: collapsing one element into a suitable subgroup while preserving hyperbolicity,
torsion-freeness, non-commutativity, and primitivity of a distinguished element. -/
def H2 : Prop :=
  let IsHyp (G : Type) [Group G] :=
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* G), Function.Surjective f ∧
      ∃ δ : ℕ, ∀ x y z w : G,
        let d (u v : G) := sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
        d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  let S (G : Type) [Group G] (a : G) (P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P, (∀ n : ℤ, ¬ IsConj x (a ^ n)) ∧
      (∀ n : ℤ, ¬ IsConj y (a ^ n)) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  ∀ (G : Type) [Group G] (a t : G) (P : Subgroup G),
    TF G → IsHyp G → (a = 1 ∨ ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1) → S G a P →
    ∃ (K : Type) (_ : Group K) (η : G →* K), Function.Surjective η ∧
      η t ∈ P.map η ∧
      (a ≠ 1 → ∀ h : K, ∀ n : ℤ, h ^ n = η a → n = 1 ∨ n = -1) ∧
      TF K ∧ IsHyp K ∧ (∃ u v : K, ¬ Commute u v)

/-- Relative hyperbolicity (linear relative Dehn function) of a torsion-free Gromov
word-hyperbolic group with respect to a trivial or primitive cyclic subgroup
(Bowditch 2012 / Farb 1998 / Osin 2006). -/
def H3 : Prop :=
  let RH (G : Type) [Group G] (a : G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let IsHyp (G : Type) [Group G] :=
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* G), Function.Surjective f ∧
      ∃ δ : ℕ, ∀ x y z w : G,
        let d (u v : G) := sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
        d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  ∀ (K : Type) [Group K] (b : K),
    TF K → IsHyp K → (b = 1 ∨ ∀ h : K, ∀ n : ℤ, h ^ n = b → n = 1 ∨ n = -1) → RH K b

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1.H2 := by
  intro h1 h2 h3 G _ a t P htf hrh hS
  have hld := linDehn_of_rh a htf hrh
  have hhyp := h1 G hld
  have hmal := malnormal_of_rh a htf hrh
  have ha_prim : a = 1 ∨ ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1 := by
    by_cases ha : a = 1
    · exact Or.inl ha
    · exact Or.inr (primitive_of_malnormal a ha htf hmal)
  obtain ⟨K, _, η, hsurj, hηt, hηa_prim, htfK, hhypK, hnoncomm⟩ :=
    h2 G a t P htf hhyp ha_prim hS
  have hb_prim : η a = 1 ∨ ∀ h : K, ∀ n : ℤ, h ^ n = η a → n = 1 ∨ n = -1 := by
    by_cases ha : a = 1
    · exact Or.inl (by rw [ha, map_one])
    · exact Or.inr (hηa_prim ha)
  have hrhK := h3 K (η a) htfK hhypK hb_prim
  have hinj : Set.InjOn η (Subgroup.zpowers a : Set G) := by
    intro x hx y hy hxy
    by_cases ha : a = 1
    · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      simp [ha]
    · have hηa_ne : η a ≠ 1 := primitive_ne_one (hηa_prim ha)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hpow : (η a) ^ m = (η a) ^ n := by
        simpa [map_zpow] using hxy
      have hmn : m = n := zpow_injective htfK hηa_ne hpow
      rw [hmn]
  exact ⟨K, inferInstance, η, hsurj, hηt, hinj, htfK, hrhK, hnoncomm⟩

end OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1
