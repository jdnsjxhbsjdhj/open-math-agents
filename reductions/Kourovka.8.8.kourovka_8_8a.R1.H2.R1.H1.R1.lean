import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1
import Mathlib

/-!
A reduction of the HNN combination and suitability step to three properties of
torsion-free non-abelian 2-generated hyperbolic groups:
1. `H1`: Elementary closures of nontrivial elements are contained in cyclic subgroups.
2. `H2`: Existence of four nontrivial elements with pairwise non-conjugate nonzero powers.
3. `H3`: Relative hyperbolicity (finite relative presentation with linear relative Dehn
   function) with respect to two primitive non-conjugate cyclic subgroups.

Inside `main`, we prove completely via Britton's lemma (`HNNExtension.ReducedWord`):
- Lifting of the linear relative Dehn function from `G` relative to `{⟨a⟩, ⟨c⟩}` to the
  HNN extension `HNNExtension G ⟨c⟩ ⟨a⟩ φ` relative to `⟨of a⟩` (preserving the linear
  constant `C`);
- The HNN conjugacy separation lemma (conjugation of elements avoiding `⟨c⟩ ∪ ⟨a⟩` back
  into `G` forces the conjugator into `G`);
- Suitability `S E (of a) of.range` from `H1` and `H2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1

open HNNExtension HNNExtension.NormalWord

/- ### Part 1: HNN conjugacy separation via Britton's lemma -/

private def conjList {G : Type} [Group G] (h0 g : G) : List (ℤˣ × G) → List (ℤˣ × G)
  | [] => []
  | [(ε, x)] => [(ε, x * g * x⁻¹), (-ε, h0⁻¹)]
  | (ε, x) :: y :: rest => (ε, x) :: conjList x g (y :: rest) ++ [(-ε, h0⁻¹)]

private lemma conjList_ne_nil {G : Type} [Group G] (h0 g : G) :
    ∀ {l : List (ℤˣ × G)}, l ≠ [] → conjList h0 g l ≠ []
  | [], h => absurd rfl h
  | [(_, _)], _ => by simp [conjList]
  | (_, _) :: _ :: _, _ => by simp [conjList]

private lemma conjList_head_fst {G : Type} [Group G] (h0 g : G) :
    ∀ {l : List (ℤˣ × G)} (hl : l ≠ []),
      ((conjList h0 g l).head (conjList_ne_nil h0 g hl)).1 = (l.head hl).1
  | [], hl => absurd rfl hl
  | [(_, _)], _ => rfl
  | (_, _) :: _ :: _, _ => rfl

private lemma conjList_getLast {G : Type} [Group G] (h0 g : G) :
    ∀ {l : List (ℤˣ × G)} (hl : l ≠ []),
      (conjList h0 g l).getLast (conjList_ne_nil h0 g hl) = (-(l.head hl).1, h0⁻¹)
  | [], hl => absurd rfl hl
  | [(_, _)], _ => rfl
  | (_, _) :: _ :: _, _ => by simp [conjList]

private lemma conjList_chain {G : Type} [Group G] {A B : Subgroup G}
    (g : G) (hA : ∀ a ∈ A, ¬ IsConj g a) (hB : ∀ b ∈ B, ¬ IsConj g b) :
    ∀ (h0 : G) (l : List (ℤˣ × G)), l ≠ [] →
      l.IsChain (fun p q => p.2 ∈ toSubgroup A B p.1 → p.1 = q.1) →
      (conjList h0 g l).IsChain (fun p q => p.2 ∈ toSubgroup A B p.1 → p.1 = q.1)
  | _, [], hl, _ => absurd rfl hl
  | h0, [(ε, x)], _, _ => by
    simp only [conjList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    intro hmem
    exfalso
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [toSubgroup_one] at hmem
      exact hA (x * g * x⁻¹) hmem (isConj_iff.mpr ⟨x, rfl⟩)
    · simp only [toSubgroup_neg_one] at hmem
      exact hB (x * g * x⁻¹) hmem (isConj_iff.mpr ⟨x, rfl⟩)
  | h0, (ε, x) :: y :: rest, _, hchain => by
    have hxy : x ∈ toSubgroup A B ε → ε = y.1 := (List.isChain_cons_cons.mp hchain).1
    have htail : (y :: rest).IsChain (fun p q => p.2 ∈ toSubgroup A B p.1 → p.1 = q.1) :=
      (List.isChain_cons_cons.mp hchain).2
    have hih := conjList_chain g hA hB x (y :: rest) (List.cons_ne_nil _ _) htail
    have hne : conjList x g (y :: rest) ≠ [] := conjList_ne_nil x g (List.cons_ne_nil _ _)
    simp only [conjList]
    have hmid : (conjList x g (y :: rest) ++ [(-ε, h0⁻¹)]).IsChain
        (fun p q => p.2 ∈ toSubgroup A B p.1 → p.1 = q.1) := by
      refine hih.append (List.isChain_singleton _) ?_
      intro p hp q hq hpmem
      have hp' : p = (-y.1, x⁻¹) := by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hp
        rw [← hp, conjList_getLast x g (List.cons_ne_nil y rest)]
        rfl
      have hq' : q = (-ε, h0⁻¹) := by simpa [eq_comm] using hq
      subst hp'
      subst hq'
      by_contra hne_u
      have hε : -y.1 = ε := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or y.1 with hy | hy <;> simp_all
      rw [hε] at hpmem
      have hxmem : x ∈ toSubgroup A B ε := by simpa using inv_mem hpmem
      have heq := hxy hxmem
      exact hne_u (by simp [heq])
    refine List.isChain_cons.mpr ⟨?_, hmid⟩
    intro p hp hxmem
    have hp1 : p.1 = y.1 := by
      rw [List.append_eq, List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne,
        Option.mem_some_iff] at hp
      rw [← hp, conjList_head_fst x g (List.cons_ne_nil y rest)]
      rfl
    rw [hp1]
    exact hxy hxmem

private lemma conjList_eval {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (g : G) :
    ∀ (h0 : G) (l : List (ℤˣ × G)), l ≠ [] →
      (of h0 : HNNExtension G A B φ) *
        ((conjList h0 g l).map fun x => t ^ (x.1 : ℤ) * of x.2).prod =
      (of h0 * (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod) * of g *
        (of h0 * (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod)⁻¹
  | _, [], hl => absurd rfl hl
  | h0, [(ε, x)], _ => by
    simp only [conjList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Units.val_neg, zpow_neg, map_mul, map_inv]
    group
  | h0, (ε, x) :: y :: rest, _ => by
    have hih := conjList_eval φ g x (y :: rest) (List.cons_ne_nil _ _)
    simp only [conjList, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
      List.prod_append, List.prod_nil, mul_one, Units.val_neg, zpow_neg, map_inv]
    calc
      _ = of h0 * t ^ (ε : ℤ) *
            (of x * ((conjList x g (y :: rest)).map fun x => t ^ (x.1 : ℤ) * of x.2).prod) *
            (t ^ (ε : ℤ))⁻¹ * (of h0)⁻¹ := by group
      _ = of h0 * t ^ (ε : ℤ) *
            ((of x * ((y :: rest).map fun x => t ^ (x.1 : ℤ) * of x.2).prod) * of g *
              (of x * ((y :: rest).map fun x => t ^ (x.1 : ℤ) * of x.2).prod)⁻¹) *
            (t ^ (ε : ℤ))⁻¹ * (of h0)⁻¹ := by rw [hih]
      _ = _ := by
        simp only [List.map_cons, List.prod_cons]
        group

private theorem hnn_conj_sep {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {g h : G} (hA : ∀ a ∈ A, ¬ IsConj g a) (hB : ∀ b ∈ B, ¬ IsConj g b)
    {u : HNNExtension G A B φ} (hu : u * of g * u⁻¹ = of h) :
    u ∈ (of : G →* HNNExtension G A B φ).range := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  let w : NormalWord d := NormalWord.equiv φ d u
  have hwprod : w.prod φ = u := (NormalWord.equiv φ d).symm_apply_apply u
  by_cases hnil : w.toList = []
  · refine ⟨w.head, ?_⟩
    simpa [ReducedWord.prod, hnil] using hwprod
  · let cw : ReducedWord G A B :=
      ⟨w.head, conjList w.head g w.toList, conjList_chain g hA hB w.head w.toList hnil w.chain⟩
    have hcprod : cw.prod φ = of h := by
      change of w.head * ((conjList w.head g w.toList).map fun x => t ^ (x.1 : ℤ) * of x.2).prod =
        of h
      rw [conjList_eval φ g w.head w.toList hnil]
      change w.prod φ * of g * (w.prod φ)⁻¹ = of h
      rw [hwprod, hu]
    have hcnil : cw.toList = [] :=
      HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ cw ⟨h, hcprod.symm⟩
    exact absurd hcnil (conjList_ne_nil w.head g hnil)

/- ### Part 2: Lifting linear relative Dehn function to the HNN extension -/

private lemma exists_not_rel_of_not_isChain {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, ¬ l.IsChain R →
      ∃ pre x y post, l = pre ++ x :: y :: post ∧ ¬ R x y
  | [], h => absurd List.isChain_nil h
  | [_], h => absurd (List.isChain_singleton _) h
  | x :: y :: rest, h => by
    by_cases hxy : R x y
    · have hrest : ¬ (y :: rest).IsChain R := fun hr => h (List.isChain_cons_cons.mpr ⟨hxy, hr⟩)
      obtain ⟨pre, a, b, post, heq, hnab⟩ := exists_not_rel_of_not_isChain hrest
      exact ⟨x :: pre, a, b, post, by simp [heq], hnab⟩
    · exact ⟨[], x, y, rest, rfl, hxy⟩

private lemma list_prod_conj {W : Type} [Group W] (g : W) (L : List (W × W)) :
    g * (L.map fun (u, r) => u * r * u⁻¹).prod * g⁻¹ =
      ((L.map fun (u, r) => (g * u, r)).map fun (u, r) => u * r * u⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rcases q with ⟨u, r⟩
    simp only [List.map_cons, List.prod_cons]
    calc
      g * (u * r * u⁻¹ * (L.map fun (u, r) => u * r * u⁻¹).prod) * g⁻¹
        = (g * u * r * (g * u)⁻¹) * (g * (L.map fun (u, r) => u * r * u⁻¹).prod * g⁻¹) := by group
      _ = _ := by rw [ih]

private lemma list_prod_map_hom {W₁ W₂ : Type} [Group W₁] [Group W₂] (ψ : W₁ →* W₂)
    (L : List (W₁ × W₁)) :
    ψ (L.map fun (u, r) => u * r * u⁻¹).prod =
      ((L.map fun (u, r) => (ψ u, ψ r)).map fun (u, r) => u * r * u⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rcases q with ⟨u, r⟩
    simp [map_mul, map_inv, ih]

private lemma hnn_rh_lift {G : Type} [Group G] (a c : G)
    (φ : Subgroup.zpowers c ≃* Subgroup.zpowers a)
    (hRH2 :
      ∃ (m : ℕ) (X : Fin m → G),
        let W := Monoid.Coprod (Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a))
          (Subgroup.zpowers c)
        let p : W →* G := Monoid.Coprod.lift
          (Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype)
          (Subgroup.zpowers c).subtype
        ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
          ∀ l : List (((Fin m ⊕ Subgroup.zpowers a) ⊕ Subgroup.zpowers c) × Bool),
            let w := (l.map fun (s, b) =>
              let x : W := s.elim
                (fun t => t.elim
                  (fun i => Monoid.Coprod.inl (Monoid.Coprod.inl (FreeGroup.of i)))
                  (fun y => Monoid.Coprod.inl (Monoid.Coprod.inr y)))
                Monoid.Coprod.inr
              cond b x x⁻¹).prod
            p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
              (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod) :
    ∃ (m : ℕ) (X : Fin m → HNNExtension G (Subgroup.zpowers c) (Subgroup.zpowers a) φ),
      let E := HNNExtension G (Subgroup.zpowers c) (Subgroup.zpowers a) φ
      let i : G →* E := HNNExtension.of
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers (i a))
      let p : W →* E := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers (i a)).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ Subgroup.zpowers (i a)) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun j => Monoid.Coprod.inl (FreeGroup.of j)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod := by
  classical
  obtain ⟨m, X, hRH2⟩ := hRH2
  dsimp only at hRH2
  obtain ⟨R, C, hsurj, hfin, hRker, hDehn⟩ := hRH2
  let A := Subgroup.zpowers c
  let B := Subgroup.zpowers a
  let E := HNNExtension G A B φ
  let i : G →* E := HNNExtension.of
  let T : E := HNNExtension.t
  let BE := Subgroup.zpowers (i a)
  let WG := Monoid.Coprod (Monoid.Coprod (FreeGroup (Fin m)) B) A
  let pG : WG →* G :=
    Monoid.Coprod.lift (Monoid.Coprod.lift (FreeGroup.lift X) B.subtype) A.subtype
  let X' : Fin (m + 1) → E := Fin.lastCases T (fun j => i (X j))
  let WE := Monoid.Coprod (FreeGroup (Fin (m + 1))) BE
  let pE : WE →* E := Monoid.Coprod.lift (FreeGroup.lift X') BE.subtype
  let tW : WE := Monoid.Coprod.inl (FreeGroup.of (Fin.last m))
  let eB_to : B →* BE :=
    { toFun := fun b =>
        ⟨i b.1, by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp b.2
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let eB_inv : BE → B := fun y =>
    let k := Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)
    ⟨a ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
  have heB_right : ∀ y : BE, eB_to (eB_inv y) = y := by
    intro y
    apply Subtype.ext
    change i (a ^ Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)) = y.1
    rw [map_zpow]
    exact Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)
  let ψF : FreeGroup (Fin m) →* WE :=
    FreeGroup.lift (fun j => Monoid.Coprod.inl (FreeGroup.of j.castSucc))
  let ψB : B →* WE := Monoid.Coprod.inr.comp eB_to
  let ψA : A →* WE :=
    { toFun := fun x => tW⁻¹ * ψB (φ x) * tW
      map_one' := by simp [map_one]
      map_mul' := fun x y => by simp only [map_mul, mul_assoc]; rw [mul_inv_cancel_left] }
  let ψ : WG →* WE := Monoid.Coprod.lift (Monoid.Coprod.lift ψF ψB) ψA
  have hpE_tW : pE tW = T := by
    rw [show pE tW = FreeGroup.lift X' (FreeGroup.of (Fin.last m)) from
      Monoid.Coprod.lift_apply_inl (FreeGroup.lift X') BE.subtype (FreeGroup.of (Fin.last m))]
    simp [X']
  have hpE_ψ : pE.comp ψ = i.comp pG := by
    apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply FreeGroup.ext_hom
        intro j
        simp only [MonoidHom.comp_apply, ψ, ψF, pG, Monoid.Coprod.lift_apply_inl,
          FreeGroup.lift_apply_of]
        rw [show pE (Monoid.Coprod.inl (FreeGroup.of j.castSucc)) =
            FreeGroup.lift X' (FreeGroup.of j.castSucc) from
          Monoid.Coprod.lift_apply_inl (FreeGroup.lift X') BE.subtype (FreeGroup.of j.castSucc)]
        simp [X']
      · ext b
        simp only [MonoidHom.comp_apply, ψ, ψB, pG, eB_to, Monoid.Coprod.lift_apply_inl,
          Monoid.Coprod.lift_apply_inr]
        exact Monoid.Coprod.lift_apply_inr (FreeGroup.lift X') BE.subtype _
    · ext x
      simp only [MonoidHom.comp_apply, ψ, pG, Monoid.Coprod.lift_apply_inr]
      change pE (tW⁻¹ * ψB (φ x) * tW) = i x.1
      rw [map_mul, map_mul, map_inv, hpE_tW]
      have hψB : pE (ψB (φ x)) = i (φ x : G) :=
        Monoid.Coprod.lift_apply_inr (FreeGroup.lift X') BE.subtype (eB_to (φ x))
      rw [hψB]
      simp only [T, i]
      rw [HNNExtension.equiv_eq_conj x]
      group
  have hpE_ψ_apply : ∀ w : WG, pE (ψ w) = i (pG w) := fun w =>
    congrArg (fun f => f w) hpE_ψ
  let RE : Set WE := ψ '' R
  have hRE_fin : RE.Finite := hfin.image ψ
  have hRE_ker : ∀ r ∈ RE, pE r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hpE_ψ_apply, hRker r hr, map_one]
  have hpE_surj : Function.Surjective pE := by
    intro e
    change e ∈ pE.range
    induction e using HNNExtension.induction_on with
    | of g =>
      obtain ⟨w, hw⟩ := hsurj g
      exact ⟨ψ w, by rw [hpE_ψ_apply, hw]⟩
    | t => exact ⟨tW, hpE_tW⟩
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
    | inv x hx => exact Subgroup.inv_mem _ hx
  refine ⟨m + 1, X', RE, C, hpE_surj, hRE_fin, hRE_ker, ?_⟩
  let β := ((Fin m ⊕ B) ⊕ A) × Bool
  let evalGLet : β → WG := fun (s, b) =>
    let x : WG := s.elim
      (fun t => t.elim
        (fun j => Monoid.Coprod.inl (Monoid.Coprod.inl (FreeGroup.of j)))
        (fun y => Monoid.Coprod.inl (Monoid.Coprod.inr y)))
      Monoid.Coprod.inr
    cond b x x⁻¹
  let evalG : List β → WG := fun l => (l.map evalGLet).prod
  let IsRelProd (w : WE) (k : ℕ) : Prop :=
    ∃ L : List (WE × WE), L.length ≤ k ∧ (∀ q ∈ L, q.2 ∈ RE ∨ q.2⁻¹ ∈ RE) ∧
      w = (L.map fun (u, r) => u * r * u⁻¹).prod
  have hRel_from_G : ∀ (l : List β), pG (evalG l) = 1 → IsRelProd (ψ (evalG l)) (C * l.length) := by
    intro l hl
    obtain ⟨L, hlen, hmem, hprod⟩ := hDehn l hl
    refine ⟨L.map (fun (u, r) => (ψ u, ψ r)), by simpa using hlen, ?_, ?_⟩
    · intro q hq
      obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
      rcases hmem (u, r) hqr with hr | hr
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨r⁻¹, hr, map_inv ψ r⟩
    · exact (congrArg ψ hprod).trans (list_prod_map_hom ψ L)
  have hRel_conj : ∀ (g w : WE) (k : ℕ), IsRelProd w k → IsRelProd (g * w * g⁻¹) k := by
    rintro g w k ⟨L, hlen, hmem, hprod⟩
    refine ⟨L.map (fun (u, r) => (g * u, r)), by simpa using hlen, ?_, ?_⟩
    · intro q hq
      obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
      exact hmem (u, r) hqr
    · rw [hprod, list_prod_conj]
  have hRel_mul : ∀ {w₁ w₂ : WE} {k₁ k₂ : ℕ},
      IsRelProd w₁ k₁ → IsRelProd w₂ k₂ → IsRelProd (w₁ * w₂) (k₁ + k₂) := by
    rintro w₁ w₂ k₁ k₂ ⟨L₁, hl₁, hm₁, hp₁⟩ ⟨L₂, hl₂, hm₂, hp₂⟩
    refine ⟨L₁ ++ L₂, by simp; omega, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hm₁ q hq
      · exact hm₂ q hq
    · simp [hp₁, hp₂]
  have hRel_splice : ∀ (P Y Xw Q : WE) (k₁ k₂ : ℕ),
      IsRelProd (Y * Xw⁻¹) k₁ → IsRelProd (P * Xw * Q) k₂ →
      IsRelProd (P * Y * Q) (k₁ + k₂) := by
    intro P Y Xw Q k₁ k₂ h1 h2
    have heq : P * Y * Q = (P * (Y * Xw⁻¹) * P⁻¹) * (P * Xw * Q) := by
      simp only [mul_assoc]
      rw [inv_mul_cancel_left, inv_mul_cancel_left]
    rw [heq]
    exact hRel_mul (hRel_conj P _ k₁ h1) h2
  let segEval (segs : List (ℤˣ × List β)) : WE :=
    (segs.map fun p => tW ^ (p.1 : ℤ) * ψ (evalG p.2)).prod
  let wordEval (hd : List β) (segs : List (ℤˣ × List β)) : WE :=
    ψ (evalG hd) * segEval segs
  let wordLen (hd : List β) (segs : List (ℤˣ × List β)) : ℕ :=
    hd.length + segs.length + (segs.map fun p => p.2.length).sum
  have hsegEval_append : ∀ s₁ s₂, segEval (s₁ ++ s₂) = segEval s₁ * segEval s₂ := by
    intro s₁ s₂
    simp [segEval]
  have hmain_ind : ∀ n : ℕ, ∀ (hd : List β) (segs : List (ℤˣ × List β)),
      segs.length ≤ n → pE (wordEval hd segs) = 1 →
      IsRelProd (wordEval hd segs) (C * wordLen hd segs) := by
    intro n
    induction n with
    | zero =>
      intro hd segs hlen hp1
      have hnil : segs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      have hpG1 : pG (evalG hd) = 1 := by
        apply HNNExtension.of_injective φ
        rw [map_one, ← hpE_ψ_apply]
        simpa [wordEval, segEval] using hp1
      simpa [wordEval, segEval, wordLen] using hRel_from_G hd hpG1
    | succ n ih =>
      intro hd segs hlen hp1
      by_cases hnil : segs = []
      · subst hnil
        have hpG1 : pG (evalG hd) = 1 := by
          apply HNNExtension.of_injective φ
          rw [map_one, ← hpE_ψ_apply]
          simpa [wordEval, segEval] using hp1
        simpa [wordEval, segEval, wordLen] using hRel_from_G hd hpG1
      have hnot_chain : ¬ segs.IsChain
          (fun p q : ℤˣ × List β => pG (evalG p.2) ∈ toSubgroup A B p.1 → p.1 = q.1) := by
        intro hchain
        let rwList : List (ℤˣ × G) := segs.map fun p => (p.1, pG (evalG p.2))
        have hrwChain : rwList.IsChain (fun p q => p.2 ∈ toSubgroup A B p.1 → p.1 = q.1) := by
          simpa [rwList, List.isChain_map] using hchain
        let rw : ReducedWord G A B := ⟨pG (evalG hd), rwList, hrwChain⟩
        have hrwProd : rw.prod φ = 1 := by
          change i (pG (evalG hd)) * (rwList.map fun x => T ^ (x.1 : ℤ) * i x.2).prod = 1
          have hsegMap : ∀ s : List (ℤˣ × List β),
              ((s.map fun p => (p.1, pG (evalG p.2))).map fun x => T ^ (x.1 : ℤ) * i x.2).prod =
                pE (segEval s) := by
            intro s
            induction s with
            | nil => simp [segEval]
            | cons p rest ihs =>
              simp only [segEval, List.map_cons, List.prod_cons, map_mul, map_zpow,
                hpE_tW, hpE_ψ_apply]
              rw [ihs]
          rw [hsegMap segs, ← hpE_ψ_apply, ← map_mul]
          exact hp1
        have hrwNil : rwList = [] :=
          HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ rw
            (hrwProd.symm ▸ Subgroup.one_mem i.range)
        exact hnil (List.map_eq_nil_iff.mp hrwNil)
      obtain ⟨pre, ⟨ε₁, s₁⟩, ⟨ε₂, s₂⟩, post, hsegs, hbad⟩ :=
        exists_not_rel_of_not_isChain hnot_chain
      push Not at hbad
      obtain ⟨hg₁, hεne⟩ := hbad
      have hε₂ : ε₂ = -ε₁ := by
        rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp_all
      subst hε₂
      let Y : WE := tW ^ (ε₁ : ℤ) * ψ (evalG s₁) * tW ^ ((-ε₁ : ℤˣ) : ℤ)
      have hpinch : ∃ z : β,
          IsRelProd (Y * (ψ (evalGLet z))⁻¹) (C * (s₁.length + 1)) ∧
          pE Y = pE (ψ (evalGLet z)) := by
        rcases Int.units_eq_one_or ε₁ with hε₁ | hε₁
        · rw [hε₁] at hg₁
          simp only [toSubgroup_one] at hg₁
          let g₁ : A := ⟨pG (evalG s₁), hg₁⟩
          let z : β := (Sum.inl (Sum.inr (φ g₁)), true)
          refine ⟨z, ?_, ?_⟩
          · let sub : List β := s₁ ++ [(Sum.inr g₁, false)]
            have hsub1 : pG (evalG sub) = 1 := by
              simp only [sub, evalG, evalGLet, List.map_append, List.map_cons, List.map_nil,
                List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
                Sum.elim_inr, cond_false]
              change pG (evalG s₁) * (pG (evalG s₁))⁻¹ = 1
              exact mul_inv_cancel _
            have hsubRel := hRel_from_G sub hsub1
            have hsubLen : sub.length = s₁.length + 1 := by simp [sub]
            rw [hsubLen] at hsubRel
            have hconj := hRel_conj tW _ _ hsubRel
            have heq : tW * ψ (evalG sub) * tW⁻¹ = Y * (ψ (evalGLet z))⁻¹ := by
              simp only [sub, evalG, evalGLet, z, Y, hε₁, List.map_append, List.map_cons,
                List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
                Sum.elim_inr, Sum.elim_inl, cond_false, cond_true, Units.val_one,
                Units.val_neg, zpow_one, zpow_neg]
              rw [map_inv]
              change tW * (ψ (evalG s₁) * (tW⁻¹ * ψB (φ g₁) * tW)⁻¹) * tW⁻¹ =
                tW * ψ (evalG s₁) * tW⁻¹ * (ψB (φ g₁))⁻¹
              simp only [mul_inv_rev, mul_assoc]
              rw [inv_mul_cancel, mul_one]
            rwa [heq] at hconj
          · simp only [Y, hε₁, evalGLet, z, Units.val_one, Units.val_neg, zpow_one, zpow_neg,
              map_mul, map_inv, hpE_tW, hpE_ψ_apply, Sum.elim_inl, Sum.elim_inr, cond_true]
            change T * i g₁.1 * T⁻¹ = i (φ g₁ : G)
            exact (HNNExtension.equiv_eq_conj g₁).symm
        · rw [hε₁] at hg₁
          simp only [toSubgroup_neg_one] at hg₁
          let g₁ : B := ⟨pG (evalG s₁), hg₁⟩
          let z : β := (Sum.inr (φ.symm g₁), true)
          refine ⟨z, ?_, ?_⟩
          · let sub : List β := s₁ ++ [(Sum.inl (Sum.inr g₁), false)]
            have hsub1 : pG (evalG sub) = 1 := by
              simp only [sub, evalG, evalGLet, List.map_append, List.map_cons, List.map_nil,
                List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
                Sum.elim_inl, Sum.elim_inr, cond_false]
              change pG (evalG s₁) * (pG (evalG s₁))⁻¹ = 1
              exact mul_inv_cancel _
            have hsubRel := hRel_from_G sub hsub1
            have hsubLen : sub.length = s₁.length + 1 := by simp [sub]
            rw [hsubLen] at hsubRel
            have hconj := hRel_conj tW⁻¹ _ _ hsubRel
            have heq : tW⁻¹ * ψ (evalG sub) * (tW⁻¹)⁻¹ = Y * (ψ (evalGLet z))⁻¹ := by
              simp only [sub, evalG, evalGLet, z, Y, hε₁, List.map_append, List.map_cons,
                List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
                Sum.elim_inl, Sum.elim_inr, cond_false, cond_true, Units.val_neg,
                Units.val_one, neg_neg, zpow_neg, zpow_one]
              rw [map_inv]
              change tW⁻¹ * (ψ (evalG s₁) * (ψB g₁)⁻¹) * (tW⁻¹)⁻¹ =
                tW⁻¹ * ψ (evalG s₁) * tW * (tW⁻¹ * ψB (φ (φ.symm g₁)) * tW)⁻¹
              rw [MulEquiv.apply_symm_apply]
              simp only [mul_inv_rev, mul_assoc]
              rw [mul_inv_cancel_left]
            rwa [heq] at hconj
          · simp only [Y, hε₁, evalGLet, z, Units.val_neg, Units.val_one, neg_neg, zpow_neg,
              zpow_one, map_mul, map_inv, hpE_tW, hpE_ψ_apply, Sum.elim_inr, cond_true]
            change T⁻¹ * i g₁.1 * T = i (φ.symm g₁ : G)
            exact (HNNExtension.equiv_symm_eq_conj g₁).symm
      obtain ⟨z, hzRel, hzpE⟩ := hpinch
      have hlen_segs : pre.length + post.length ≤ n := by
        rw [hsegs] at hlen
        simp only [List.length_append, List.length_cons] at hlen
        omega
      let Q : WE := ψ (evalG s₂) * segEval post
      let P : WE := ψ (evalG hd) * segEval pre
      have hdecomp : wordEval hd segs = P * Y * Q := by
        simp only [wordEval, hsegs, hsegEval_append, segEval, List.map_cons, List.prod_cons,
          P, Y, Q, mul_assoc]
      rcases List.eq_nil_or_concat pre with hpre | ⟨pre₀, ⟨ε₀, s₀⟩, hpre⟩
      · let hd' : List β := hd ++ [z] ++ s₂
        let segs' : List (ℤˣ × List β) := post
        have hdecomp' : wordEval hd' segs' = P * ψ (evalGLet z) * Q := by
          simp only [wordEval, hd', segs', P, Q, hpre, segEval, evalG, List.map_append,
            List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
            map_mul, mul_assoc]
        have hp1' : pE (wordEval hd' segs') = 1 := by
          rw [hdecomp', map_mul, map_mul, ← hzpE, ← map_mul, ← map_mul, ← hdecomp, hp1]
        have hih := ih hd' segs' (by simpa [segs', hpre] using hlen_segs) hp1'
        have hlen_eq : C * (s₁.length + 1) + C * wordLen hd' segs' = C * wordLen hd segs := by
          rw [← Nat.mul_add]
          congr 1
          simp only [wordLen, hd', segs', hsegs, hpre, List.nil_append, List.length_append,
            List.length_cons, List.length_nil, List.map_cons, List.sum_cons]
          omega
        rw [hdecomp, ← hlen_eq]
        exact hRel_splice P Y (ψ (evalGLet z)) Q _ _ hzRel (hdecomp' ▸ hih)
      · rw [List.concat_eq_append] at hpre
        let hd' : List β := hd
        let segs' : List (ℤˣ × List β) := pre₀ ++ [(ε₀, s₀ ++ [z] ++ s₂)] ++ post
        have hdecomp' : wordEval hd' segs' = P * ψ (evalGLet z) * Q := by
          simp only [wordEval, hd', segs', P, Q, hpre, hsegEval_append, segEval, evalG,
            List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
            List.prod_nil, mul_one, map_mul, mul_assoc]
        have hp1' : pE (wordEval hd' segs') = 1 := by
          rw [hdecomp', map_mul, map_mul, ← hzpE, ← map_mul, ← map_mul, ← hdecomp, hp1]
        have hlen' : segs'.length ≤ n := by
          rw [hpre] at hlen_segs
          simp only [segs', List.length_append, List.length_cons, List.length_nil] at hlen_segs ⊢
          omega
        have hih := ih hd' segs' hlen' hp1'
        have hlen_eq : C * (s₁.length + 1) + C * wordLen hd' segs' = C * wordLen hd segs := by
          rw [← Nat.mul_add]
          congr 1
          simp only [wordLen, hd', segs', hsegs, hpre, List.length_append, List.length_cons,
            List.length_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
            List.sum_cons, List.sum_nil]
          omega
        rw [hdecomp, ← hlen_eq]
        exact hRel_splice P Y (ψ (evalGLet z)) Q _ _ hzRel (hdecomp' ▸ hih)
  -- Convert any input list in `(Fin (m + 1) ⊕ BE) × Bool` to `(hd, segs)`
  let splitL : List ((Fin (m + 1) ⊕ BE) × Bool) → List β × List (ℤˣ × List β) :=
    List.foldr (fun (s, b) acc =>
      match s with
      | Sum.inl k =>
        Fin.lastCases
          ([], (if b then (1 : ℤˣ) else -1, acc.1) :: acc.2)
          (fun j => ((Sum.inl (Sum.inl j), b) :: acc.1, acc.2))
          k
      | Sum.inr y => (((Sum.inl (Sum.inr (eB_inv y)), b) :: acc.1), acc.2))
      ([], [])
  have hsplit_len : ∀ l, wordLen (splitL l).1 (splitL l).2 = l.length := by
    intro l
    induction l with
    | nil => simp [splitL, wordLen]
    | cons x l ih =>
      rcases x with ⟨s, b⟩
      rcases s with k | y
      · refine Fin.lastCases ?_ ?_ k
        · simp only [splitL, List.foldr_cons, Fin.lastCases_last, wordLen, List.length_nil,
            List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
          omega
        · intro j
          simp only [splitL, List.foldr_cons, Fin.lastCases_castSucc, wordLen,
            List.length_cons] at ih ⊢
          omega
      · simp only [splitL, List.foldr_cons, wordLen, List.length_cons] at ih ⊢
        omega
  have hsplit_eval : ∀ l : List ((Fin (m + 1) ⊕ BE) × Bool),
      wordEval (splitL l).1 (splitL l).2 =
        (l.map fun (s, b) =>
          let x : WE := s.elim (fun j => Monoid.Coprod.inl (FreeGroup.of j)) Monoid.Coprod.inr
          cond b x x⁻¹).prod := by
    intro l
    induction l with
    | nil => simp [splitL, wordEval, segEval, evalG]
    | cons x l ih =>
      rcases x with ⟨s, b⟩
      rcases s with k | y
      · refine Fin.lastCases ?_ ?_ k
        · cases b <;>
            simp [splitL, wordEval, segEval, evalG, tW, ← ih, mul_assoc]
        · intro j
          have hψ_F : ψ (Monoid.Coprod.inl (Monoid.Coprod.inl (FreeGroup.of j))) =
              Monoid.Coprod.inl (FreeGroup.of j.castSucc) := rfl
          cases b
          · simp [splitL, wordEval, segEval, evalG, evalGLet, ← ih, mul_assoc]
            rw [map_inv, hψ_F]
          · simp [splitL, wordEval, segEval, evalG, evalGLet, hψ_F, ← ih, mul_assoc]
      · have hψ_B : ψ (Monoid.Coprod.inl (Monoid.Coprod.inr (eB_inv y))) = Monoid.Coprod.inr y := by
          change Monoid.Coprod.inr (eB_to (eB_inv y)) = Monoid.Coprod.inr y
          rw [heB_right]
        cases b
        · simp [splitL, wordEval, segEval, evalG, evalGLet, ← ih, mul_assoc]
          rw [map_inv, hψ_B]
        · simp [splitL, wordEval, segEval, evalG, evalGLet, hψ_B, ← ih, mul_assoc]
  intro l
  dsimp only
  intro hpw
  rw [← hsplit_eval l] at hpw ⊢
  rw [← hsplit_len l]
  exact hmain_ind (splitL l).2.length (splitL l).1 (splitL l).2 le_rfl hpw

/-- Every nontrivial element of a torsion-free 2-generated hyperbolic group has its
elementary closure contained in a cyclic subgroup. -/
def H1 : Prop :=
  let FP (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G) :=
    ∃ δ : ℕ, ∀ x y z w : G,
      let d (u v : G) := sInf {k : ℕ | ∃ s, s.toWord.length = k ∧ f s = u⁻¹ * v}
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  let E (G : Type) [Group G] (g u : G) :=
    ∃ n : ℕ, n ≠ 0 ∧ (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
  ∀ (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G), Function.Surjective f → FP G f →
    (∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) →
    ∀ g : G, g ≠ 1 → ∃ d : G, ∀ u : G, E G g u → u ∈ Subgroup.zpowers d

/-- Every torsion-free non-abelian 2-generated hyperbolic group contains four nontrivial
elements with pairwise non-conjugate nonzero powers. -/
def H2 : Prop :=
  let FP (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G) :=
    ∃ δ : ℕ, ∀ x y z w : G,
      let d (u v : G) := sInf {k : ℕ | ∃ s, s.toWord.length = k ∧ f s = u⁻¹ * v}
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  ∀ (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G), Function.Surjective f → FP G f →
    (∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) →
    ¬ Commute (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) →
    ∃ x : Fin 4 → G, (∀ i, x i ≠ 1) ∧
      ∀ i j : Fin 4, i ≠ j → ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x i ^ m) (x j ^ n)

/-- A torsion-free non-abelian 2-generated hyperbolic group has a finite relative presentation
with linear relative Dehn function relative to two primitive non-conjugate cyclic subgroups. -/
def H3 : Prop :=
  let RH2 (G : Type) [Group G] (a c : G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)) (Subgroup.zpowers c)
      let p : W →* G := Monoid.Coprod.lift
        (Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype) (Subgroup.zpowers c).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List (((Fin m ⊕ Subgroup.zpowers a) ⊕ Subgroup.zpowers c) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun t => t.elim (fun i => .inl (.inl (.of i))) (fun y => .inl (.inr y))) .inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let FP (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G) :=
    ∃ δ : ℕ, ∀ x y z w : G,
      let d (u v : G) := sInf {k : ℕ | ∃ s, s.toWord.length = k ∧ f s = u⁻¹ * v}
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  ∀ (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G), Function.Surjective f → FP G f →
    (∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) →
    ¬ Commute (f (.of 0)) (f (.of 1)) →
    let a := f (.of 0)
    let P (x : G) := ∀ h : G, ∀ n : ℤ, h ^ n = x → n = 1 ∨ n = -1
    ∀ c : G, P a → P c → ¬ IsConj c a → ¬ IsConj c a⁻¹ → RH2 G a c

/- ### Part 3: Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1.H1 := by
  intro h1 h2 h3
  dsimp only [OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1.H1]
  intro G _ f hsurj hFP hTF hnoncomm c hPa hPc hcA hcAinv φ hφ
  let a : G := f (FreeGroup.of 0)
  let E := HNNExtension G (Subgroup.zpowers c) (Subgroup.zpowers a) φ
  let i : G →* E := HNNExtension.of
  refine ⟨?_, ?_⟩
  · -- Part A: Relative hyperbolicity of the HNN extension
    exact hnn_rh_lift a c φ (h3 G f hsurj hFP hTF hnoncomm c hPa hPc hcA hcAinv)
  · -- Part B: Suitability of `i.range` in `E` relative to `⟨i a⟩`
    obtain ⟨x, hxne, hxdisj⟩ := h2 G f hsurj hFP hTF hnoncomm
    let badA (k : Fin 4) : Prop := ∃ m r : ℤ, m ≠ 0 ∧ IsConj (x k ^ m) (a ^ r)
    let badC (k : Fin 4) : Prop := ∃ m r : ℤ, m ≠ 0 ∧ IsConj (x k ^ m) (c ^ r)
    have hzpow_ne_one : ∀ g : G, g ≠ 1 → ∀ m : ℤ, m ≠ 0 → g ^ m ≠ 1 := by
      intro g hg m hm hgm
      have hnat : g ^ m.natAbs = 1 := by
        cases Int.natAbs_eq m with
        | inl h =>
          have : (m.natAbs : ℤ) = m := h.symm
          rw [← zpow_natCast, this]
          exact hgm
        | inr h =>
          have : (m.natAbs : ℤ) = -m := by omega
          rw [← zpow_natCast, this, zpow_neg, hgm, inv_one]
      exact hg (hTF g m.natAbs (Int.natAbs_ne_zero.mpr hm) hnat)
    have hbadA_uniq : ∀ j k : Fin 4, badA j → badA k → j = k := by
      intro j k ⟨m₁, r₁, hm₁, hc₁⟩ ⟨m₂, r₂, hm₂, hc₂⟩
      by_contra hne
      have hr₁ : r₁ ≠ 0 := by
        rintro rfl
        rw [zpow_zero, isConj_iff] at hc₁
        obtain ⟨u, hu⟩ := hc₁
        have : x j ^ m₁ = 1 := by simpa using hu
        exact hzpow_ne_one (x j) (hxne j) m₁ hm₁ this
      have hr₂ : r₂ ≠ 0 := by
        rintro rfl
        rw [zpow_zero, isConj_iff] at hc₂
        obtain ⟨u, hu⟩ := hc₂
        have : x k ^ m₂ = 1 := by simpa using hu
        exact hzpow_ne_one (x k) (hxne k) m₂ hm₂ this
      have hpow1 : IsConj (x j ^ (m₁ * r₂)) (a ^ (r₁ * r₂)) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hc₁
        refine isConj_iff.mpr ⟨u, ?_⟩
        rw [zpow_mul, ← conj_zpow, hu, ← zpow_mul]
      have hpow2 : IsConj (x k ^ (m₂ * r₁)) (a ^ (r₁ * r₂)) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hc₂
        refine isConj_iff.mpr ⟨u, ?_⟩
        rw [zpow_mul, ← conj_zpow, hu, ← zpow_mul, mul_comm r₂ r₁]
      exact hxdisj j k hne (m₁ * r₂) (m₂ * r₁) (mul_ne_zero hm₁ hr₂) (mul_ne_zero hm₂ hr₁)
        (hpow1.trans hpow2.symm)
    have hbadC_uniq : ∀ j k : Fin 4, badC j → badC k → j = k := by
      intro j k ⟨m₁, r₁, hm₁, hc₁⟩ ⟨m₂, r₂, hm₂, hc₂⟩
      by_contra hne
      have hr₁ : r₁ ≠ 0 := by
        rintro rfl
        rw [zpow_zero, isConj_iff] at hc₁
        obtain ⟨u, hu⟩ := hc₁
        have : x j ^ m₁ = 1 := by simpa using hu
        exact hzpow_ne_one (x j) (hxne j) m₁ hm₁ this
      have hr₂ : r₂ ≠ 0 := by
        rintro rfl
        rw [zpow_zero, isConj_iff] at hc₂
        obtain ⟨u, hu⟩ := hc₂
        have : x k ^ m₂ = 1 := by simpa using hu
        exact hzpow_ne_one (x k) (hxne k) m₂ hm₂ this
      have hpow1 : IsConj (x j ^ (m₁ * r₂)) (c ^ (r₁ * r₂)) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hc₁
        refine isConj_iff.mpr ⟨u, ?_⟩
        rw [zpow_mul, ← conj_zpow, hu, ← zpow_mul]
      have hpow2 : IsConj (x k ^ (m₂ * r₁)) (c ^ (r₁ * r₂)) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hc₂
        refine isConj_iff.mpr ⟨u, ?_⟩
        rw [zpow_mul, ← conj_zpow, hu, ← zpow_mul, mul_comm r₂ r₁]
      exact hxdisj j k hne (m₁ * r₂) (m₂ * r₁) (mul_ne_zero hm₁ hr₂) (mul_ne_zero hm₂ hr₁)
        (hpow1.trans hpow2.symm)
    -- Choose two distinct indices in `Fin 4` satisfying neither `badA` nor `badC`
    classical
    let good : Finset (Fin 4) := Finset.univ.filter fun k => ¬ badA k ∧ ¬ badC k
    have hcard_good : 2 ≤ good.card := by
      let sA : Finset (Fin 4) := Finset.univ.filter badA
      let sC : Finset (Fin 4) := Finset.univ.filter badC
      have hsA : sA.card ≤ 1 := Finset.card_le_one.mpr fun j hj k hk =>
        hbadA_uniq j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
      have hsC : sC.card ≤ 1 := Finset.card_le_one.mpr fun j hj k hk =>
        hbadC_uniq j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
      have hunion : (good ∪ (sA ∪ sC)) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          good, sA, sC]
        by_cases hA : badA k
        · exact Or.inr (Or.inl hA)
        · by_cases hC : badC k
          · exact Or.inr (Or.inr hC)
          · exact Or.inl ⟨hA, hC⟩
      have h4 : 4 ≤ good.card + (sA.card + sC.card) := by
        calc
          4 = (Finset.univ : Finset (Fin 4)).card := by decide
          _ = (good ∪ (sA ∪ sC)).card := by rw [hunion]
          _ ≤ good.card + (sA ∪ sC).card := Finset.card_union_le _ _
          _ ≤ good.card + (sA.card + sC.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < good.card)
    have hgood₁ : ¬ badA j₁ ∧ ¬ badC j₁ := (Finset.mem_filter.mp hj₁).2
    have hgood₂ : ¬ badA j₂ ∧ ¬ badC j₂ := (Finset.mem_filter.mp hj₂).2
    let x₀ : G := x j₁
    let y₀ : G := x j₂
    have havoid : ∀ k : Fin 4, ¬ badA k → ¬ badC k → ∀ m : ℤ, m ≠ 0 →
        (∀ z ∈ Subgroup.zpowers c, ¬ IsConj (x k ^ m) z) ∧
        (∀ z ∈ Subgroup.zpowers a, ¬ IsConj (x k ^ m) z) := by
      intro k hA hC m hm
      refine ⟨?_, ?_⟩
      · intro z hz hconj
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact hC ⟨m, r, hm, hconj⟩
      · intro z hz hconj
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact hA ⟨m, r, hm, hconj⟩
    refine ⟨i x₀, ⟨x₀, rfl⟩, i y₀, ⟨y₀, rfl⟩, ?_, ?_, ?_, ?_⟩
    · -- `∀ n : ℤ, ¬ IsConj (i x₀) ((i a) ^ n)`
      intro n hconj
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      have hu' : u * i (x₀ ^ (1 : ℤ)) * u⁻¹ = i (a ^ n) := by
        simpa [zpow_one, map_zpow] using hu
      have hsep := havoid j₁ hgood₁.1 hgood₁.2 1 one_ne_zero
      obtain ⟨u₀, rfl⟩ := hnn_conj_sep φ hsep.1 hsep.2 hu'
      have hG : u₀ * x₀ * u₀⁻¹ = a ^ n := HNNExtension.of_injective φ (by
        simpa [map_mul, map_inv, zpow_one] using hu')
      exact hgood₁.1 ⟨1, n, one_ne_zero, isConj_iff.mpr ⟨u₀, by simpa [zpow_one] using hG⟩⟩
    · -- `∀ n : ℤ, ¬ IsConj (i y₀) ((i a) ^ n)`
      intro n hconj
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      have hu' : u * i (y₀ ^ (1 : ℤ)) * u⁻¹ = i (a ^ n) := by
        simpa [zpow_one, map_zpow] using hu
      have hsep := havoid j₂ hgood₂.1 hgood₂.2 1 one_ne_zero
      obtain ⟨u₀, rfl⟩ := hnn_conj_sep φ hsep.1 hsep.2 hu'
      have hG : u₀ * y₀ * u₀⁻¹ = a ^ n := HNNExtension.of_injective φ (by
        simpa [map_mul, map_inv, zpow_one] using hu')
      exact hgood₂.1 ⟨1, n, one_ne_zero, isConj_iff.mpr ⟨u₀, by simpa [zpow_one] using hG⟩⟩
    · -- `∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (i x₀ ^ m) (i y₀ ^ n)`
      intro m n hm hn hconj
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      have hu' : u * i (x₀ ^ m) * u⁻¹ = i (y₀ ^ n) := by
        simpa [map_zpow] using hu
      have hsep := havoid j₁ hgood₁.1 hgood₁.2 m hm
      obtain ⟨u₀, rfl⟩ := hnn_conj_sep φ hsep.1 hsep.2 hu'
      have hG : u₀ * x₀ ^ m * u₀⁻¹ = y₀ ^ n := HNNExtension.of_injective φ (by
        simpa [map_mul, map_inv] using hu')
      exact hxdisj j₁ j₂ hjne m n hm hn (isConj_iff.mpr ⟨u₀, hG⟩)
    · -- `∀ u : E, E_sub (i x₀) u → E_sub (i y₀) u → u = 1`
      intro u ⟨n₁, hn₁, hux⟩ ⟨n₂, hn₂, huy⟩
      have hsep₁ := havoid j₁ hgood₁.1 hgood₁.2 (n₁ : ℤ) (Int.natCast_ne_zero.mpr hn₁)
      have hu_in_G : u ∈ i.range := by
        rcases hux with hux | hux
        · have hu' : u * i (x₀ ^ (n₁ : ℤ)) * u⁻¹ = i (x₀ ^ n₁) := by
            simpa [zpow_natCast, map_pow] using hux
          exact hnn_conj_sep φ hsep₁.1 hsep₁.2 hu'
        · have hu' : u * i (x₀ ^ (n₁ : ℤ)) * u⁻¹ = i ((x₀ ^ n₁)⁻¹) := by
            simpa [zpow_natCast, map_pow, map_inv] using hux
          exact hnn_conj_sep φ hsep₁.1 hsep₁.2 hu'
      obtain ⟨u₀, rfl⟩ := hu_in_G
      have hEx : ∃ n : ℕ, n ≠ 0 ∧ (u₀ * x₀ ^ n * u₀⁻¹ = x₀ ^ n ∨ u₀ * x₀ ^ n * u₀⁻¹ = (x₀ ^ n)⁻¹) := by
        refine ⟨n₁, hn₁, ?_⟩
        rcases hux with hux | hux
        · exact Or.inl (HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using hux))
        · exact Or.inr (HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using hux))
      have hEy : ∃ n : ℕ, n ≠ 0 ∧ (u₀ * y₀ ^ n * u₀⁻¹ = y₀ ^ n ∨ u₀ * y₀ ^ n * u₀⁻¹ = (y₀ ^ n)⁻¹) := by
        refine ⟨n₂, hn₂, ?_⟩
        rcases huy with huy | huy
        · exact Or.inl (HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using huy))
        · exact Or.inr (HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using huy))
      obtain ⟨d₁, hd₁⟩ := h1 G f hsurj hFP hTF x₀ (hxne j₁)
      obtain ⟨d₂, hd₂⟩ := h1 G f hsurj hFP hTF y₀ (hxne j₂)
      have hx₀_mem : x₀ ∈ Subgroup.zpowers d₁ :=
        hd₁ x₀ ⟨1, one_ne_zero, Or.inl (by simp)⟩
      have hy₀_mem : y₀ ∈ Subgroup.zpowers d₂ :=
        hd₂ y₀ ⟨1, one_ne_zero, Or.inl (by simp)⟩
      have hu₀_mem₁ : u₀ ∈ Subgroup.zpowers d₁ := hd₁ u₀ hEx
      have hu₀_mem₂ : u₀ ∈ Subgroup.zpowers d₂ := hd₂ u₀ hEy
      suffices hu₀_eq : u₀ = 1 by rw [hu₀_eq, map_one]
      by_contra hu₀_ne
      obtain ⟨r₁, hr₁⟩ := Subgroup.mem_zpowers_iff.mp hx₀_mem
      obtain ⟨r₂, hr₂⟩ := Subgroup.mem_zpowers_iff.mp hy₀_mem
      obtain ⟨p₁, hp₁⟩ := Subgroup.mem_zpowers_iff.mp hu₀_mem₁
      obtain ⟨p₂, hp₂⟩ := Subgroup.mem_zpowers_iff.mp hu₀_mem₂
      have hr₁_ne : r₁ ≠ 0 := by rintro rfl; exact hxne j₁ (by simpa using hr₁.symm)
      have hr₂_ne : r₂ ≠ 0 := by rintro rfl; exact hxne j₂ (by simpa using hr₂.symm)
      have hp₁_ne : p₁ ≠ 0 := by rintro rfl; exact hu₀_ne (by simpa using hp₁.symm)
      have hp₂_ne : p₂ ≠ 0 := by rintro rfl; exact hu₀_ne (by simpa using hp₂.symm)
      have heq_pow : x₀ ^ (p₁ * r₂) = y₀ ^ (p₂ * r₁) := by
        calc
          x₀ ^ (p₁ * r₂) = (d₁ ^ r₁) ^ (p₁ * r₂) := by rw [hr₁]
          _ = (d₁ ^ p₁) ^ (r₁ * r₂) := by rw [← zpow_mul, ← zpow_mul]; ring_nf
          _ = u₀ ^ (r₁ * r₂) := by rw [hp₁]
          _ = (d₂ ^ p₂) ^ (r₁ * r₂) := by rw [← hp₂]
          _ = (d₂ ^ r₂) ^ (p₂ * r₁) := by rw [← zpow_mul, ← zpow_mul]; ring_nf
          _ = y₀ ^ (p₂ * r₁) := by rw [hr₂]
      exact hxdisj j₁ j₂ hjne (p₁ * r₂) (p₂ * r₁)
        (mul_ne_zero hp₁_ne hr₂_ne) (mul_ne_zero hp₂_ne hr₁_ne)
        (heq_pow ▸ IsConj.refl _)

end OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1
