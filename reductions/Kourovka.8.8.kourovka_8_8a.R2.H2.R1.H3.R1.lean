import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1
import Mathlib

/-!
Sub-reduction of `Kourovka.8.8.kourovka_8_8a.R2.H2.R1.H3` (Loxodromic HNN combination).

We eliminate the HNN extension completely by proving in `main`:
1. Osin (2010, Theorem 2.5): if `(G, {H, K})` has a finite relative presentation with a linear
   relative Dehn function and `φ : K ≃* B` with `B ≤ H`, then `HNNExtension G K B φ` has a finite
   relative presentation with a linear relative Dehn function with respect to `H.map i` (proved
   directly via Britton's Lemma and strong induction on word length, preserving the exact constant).
2. Collins' Lemma for suitability: any pair of independent loxodromic elements `x, y ∈ G` whose
   nonzero powers avoid conjugacy into `H` and `⟨g₀⟩` remains a suitable pair for
   `(HNNExtension G ⟨g₀⟩ ⟨a⟩ φ, H.map i)` inside `i.range`.

This reduces `H3` to two purely base-group theorems in `(G, H)` with no HNN extension:
- `H1`: Osin (2006, Corollary 1.7) — peripheralization of a primitive loxodromic cyclic subgroup.
- `H2`: Existence of a third independent loxodromic element in a non-elementary torsion-free RH group.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1

open HNNExtension HNNExtension.NormalWord

private def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

private def RH (G : Type) [Group G] (H : Subgroup G) : Prop :=
  ∃ (m : ℕ) (X : Fin m → G),
    let W := Monoid.Coprod (FreeGroup (Fin m)) H
    let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
    ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
      ∀ l : List ((Fin m ⊕ H) × Bool),
        let w := (l.map fun (s, b) =>
          let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
          cond b x x⁻¹).prod
        p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
          (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod

private def RH₂ (G : Type) [Group G] (H K : Subgroup G) : Prop :=
  ∃ (m : ℕ) (X : Fin m → G),
    let W := Monoid.Coprod (FreeGroup (Fin m)) (Monoid.Coprod H K)
    let p : W →* G :=
      Monoid.Coprod.lift (FreeGroup.lift X) (Monoid.Coprod.lift H.subtype K.subtype)
    ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
      ∀ l : List ((Fin m ⊕ (H ⊕ K)) × Bool),
        let w := (l.map fun (s, b) =>
          let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i))
            (fun hk => hk.elim (fun h => Monoid.Coprod.inr (Monoid.Coprod.inl h))
              (fun k => Monoid.Coprod.inr (Monoid.Coprod.inr k)))
          cond b x x⁻¹).prod
        p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
          (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod

private def E_elem {G : Type} [Group G] (g u : G) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)

private def Suit (G : Type) [Group G] (H P : Subgroup G) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P,
    (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
    ∀ u, E_elem x u → E_elem y u → u = 1

/- Part 1: Collins' Lemma for HNN conjugacy and suitability transfer -/

private def invTail {G : Type} [Group G] : G → List (ℤˣ × G) → List (ℤˣ × G)
  | _, [] => []
  | h, (j, g) :: rest => invTail g rest ++ [(-j, h⁻¹)]

private lemma invTail_ne_nil {G : Type} [Group G] (h : G) {l : List (ℤˣ × G)} (hl : l ≠ []) :
    invTail h l ≠ [] := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x rest =>
    rcases x with ⟨j, g⟩
    simp [invTail]

private lemma invTail_getLast? {G : Type} [Group G] (h : G) (j : ℤˣ) (g : G)
    (rest : List (ℤˣ × G)) :
    (invTail h ((j, g) :: rest)).getLast? = some (-j, h⁻¹) := by
  simp [invTail]

private lemma invTail_head?_fst {G : Type} [Group G] (h : G) :
    ∀ (l : List (ℤˣ × G)) (hl : l ≠ []),
      ((invTail h l).head?).map Prod.fst = some (-(l.getLast hl).1)
  | [], hl => False.elim (hl rfl)
  | [(j, g)], _ => by simp [invTail]
  | (j, g) :: c :: rest, _ => by
    have hne : invTail g (c :: rest) ≠ [] := invTail_ne_nil g (by simp)
    rw [invTail, List.head?_append_of_ne_nil _ hne]
    simpa using invTail_head?_fst g (c :: rest) (by simp)

private lemma invTail_chain {G : Type} [Group G] {A B : Subgroup G} :
    ∀ (l : List (ℤˣ × G)) (h : G),
      l.IsChain (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) →
      (invTail h l).IsChain (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)
  | [], _, _ => List.isChain_nil
  | [(_, _)], _, _ => by simp [invTail]
  | (j₁, g₁) :: (j₂, g₂) :: rest, h, hc => by
    rw [invTail]
    have h12 : g₁ ∈ toSubgroup A B j₁ → j₁ = j₂ := (List.isChain_cons_cons.mp hc).1
    have htail : ((j₂, g₂) :: rest).IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
      (List.isChain_cons_cons.mp hc).2
    have ih := invTail_chain ((j₂, g₂) :: rest) g₁ htail
    refine ih.append (List.isChain_singleton _) (fun x hx y hy => ?_)
    have hx' : x = (-j₂, g₁⁻¹) := by
      rw [invTail_getLast?] at hx
      exact Option.some.inj hx.symm
    have hy' : (-j₁, h⁻¹) = y := by simpa using hy
    subst hx' hy'
    intro hg
    by_contra hne
    rcases Int.units_eq_one_or j₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or j₂ with rfl | rfl
    · exact hne rfl
    · have hg' : g₁ ∈ toSubgroup A B 1 := by
        simpa using (toSubgroup A B 1).inv_mem_iff.mp (by simpa using hg)
      have hbad := h12 hg'
      exact absurd hbad (by decide)
    · have hg' : g₁ ∈ toSubgroup A B (-1) := by
        simpa using (toSubgroup A B (-1)).inv_mem_iff.mp (by simpa using hg)
      have hbad := h12 hg'
      exact absurd hbad (by decide)
    · exact hne rfl

private lemma inv_eval_eq_invTail {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    ∀ (l : List (ℤˣ × G)) (hl : l ≠ []) (h : G),
      (HNNExtension.of h *
        (l.map fun p : ℤˣ × G =>
          (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod)⁻¹ =
      HNNExtension.of (l.getLast hl).2⁻¹ *
        ((invTail h l).map fun p : ℤˣ × G =>
          (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod
  | [], hl, _ => False.elim (hl rfl)
  | [(j, g)], _, h => by
    simp [invTail, mul_assoc, zpow_neg]
  | (j, g) :: c :: rest, _, h => by
    have ih := inv_eval_eq_invTail φ (c :: rest) (by simp) g
    have hsplit : HNNExtension.of h *
        ((HNNExtension.t : HNNExtension G A B φ) ^ (j : ℤ) * HNNExtension.of g *
          ((c :: rest).map fun p : ℤˣ × G =>
            (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod) =
        (HNNExtension.of h * (HNNExtension.t : HNNExtension G A B φ) ^ (j : ℤ)) *
        (HNNExtension.of g * ((c :: rest).map fun p : ℤˣ × G =>
            (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod) := by
      group
    change (HNNExtension.of h *
        ((HNNExtension.t : HNNExtension G A B φ) ^ (j : ℤ) * HNNExtension.of g *
          ((c :: rest).map fun p : ℤˣ × G =>
            (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod))⁻¹ =
      HNNExtension.of ((c :: rest).getLast (by simp)).2⁻¹ *
        (((invTail g (c :: rest)) ++ [(-j, h⁻¹)]).map fun p : ℤˣ × G =>
          (HNNExtension.t : HNNExtension G A B φ) ^ (p.1 : ℤ) * HNNExtension.of p.2).prod
    rw [hsplit, mul_inv_rev, ih, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    simp only [mul_inv_rev, ← map_inv, zpow_neg, Units.val_neg]
    group

private theorem hnn_conj_mem_of_range {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {g₁ g₂ : G} {u : HNNExtension G A B φ}
    (hconj : u * HNNExtension.of g₁ * u⁻¹ = HNNExtension.of g₂)
    (hA : ∀ a ∈ A, ¬ IsConj g₁ a) (hB : ∀ b ∈ B, ¬ IsConj g₁ b) :
    u ∈ (HNNExtension.of : G →* HNNExtension G A B φ).range := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  let w : ReducedWord G A B := (NormalWord.equiv φ d u).toReducedWord
  have hw_prod : w.prod φ = u := (NormalWord.equiv φ d).symm_apply_apply u
  by_cases hnil : w.toList = []
  · refine ⟨w.head, ?_⟩
    rw [← hw_prod]
    simp [ReducedWord.prod, hnil]
  · exfalso
    rcases List.eq_nil_or_concat w.toList with he | ⟨m, x, he⟩
    · exact hnil he
    rw [List.concat_eq_append] at he
    rcases x with ⟨jk, gk⟩
    let mid : ℤˣ × G := (jk, gk * g₁ * gk⁻¹)
    let leftList : List (ℤˣ × G) := m ++ [mid]
    let rightList : List (ℤˣ × G) := invTail w.head w.toList
    have hR_left : leftList.IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      have hc := List.isChain_append.mp (he ▸ w.chain)
      refine hc.1.append (List.isChain_singleton _) (fun q hq p hp => ?_)
      obtain rfl : mid = p := by simpa using hp
      exact hc.2.2 q hq (jk, gk) (by simp)
    have hR_right : rightList.IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
      invTail_chain w.toList w.head w.chain
    have hR_full : (leftList ++ rightList).IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      refine hR_left.append hR_right (fun q hq p _ => ?_)
      have hq' : q = mid := by
        simp [leftList] at hq
        exact hq.symm
      subst hq'
      intro hg
      exfalso
      dsimp only [mid] at hg
      have hcg : IsConj g₁ (gk * g₁ * gk⁻¹) := isConj_iff.mpr ⟨gk, rfl⟩
      rcases Int.units_eq_one_or jk with hjk | hjk
      · rw [hjk] at hg
        exact hA (gk * g₁ * gk⁻¹) hg hcg
      · rw [hjk] at hg
        exact hB (gk * g₁ * gk⁻¹) hg hcg
    let wConj : ReducedWord G A B := ⟨w.head, leftList ++ rightList, hR_full⟩
    have hlast : w.toList.getLast hnil = (jk, gk) := by
      simp [he]
    have hprod_conj : wConj.prod φ = HNNExtension.of g₂ := by
      rw [← hconj, ← hw_prod]
      dsimp only [wConj, ReducedWord.prod]
      rw [List.map_append, List.prod_append]
      have hinv := inv_eval_eq_invTail φ w.toList hnil w.head
      rw [hlast] at hinv
      rw [hinv]
      dsimp only [leftList, rightList, mid]
      rw [he]
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        map_mul, map_inv]
      group
    have hfull_nil : wConj.toList = [] :=
      HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ wConj ⟨g₂, hprod_conj.symm⟩
    have hlen := congrArg List.length hfull_nil
    simp [wConj, leftList] at hlen

private theorem suit_hnn_of_avoid {G : Type} [Group G] (H A B : Subgroup G) (φ : A ≃* B)
    (hB_le : B ≤ H) {x y : G}
    (hxH : ∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h)
    (hxA : ∀ m : ℤ, m ≠ 0 → ∀ k ∈ A, ¬ IsConj (x ^ m) k)
    (hyH : ∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h)
    (hyA : ∀ n : ℤ, n ≠ 0 → ∀ k ∈ A, ¬ IsConj (y ^ n) k)
    (hxy : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n))
    (hE : ∀ u : G, E_elem x u → E_elem y u → u = 1) :
    let E := HNNExtension G A B φ
    let i : G →* E := HNNExtension.of
    Suit E (H.map i) i.range := by
  intro E i
  refine ⟨i x, ⟨x, rfl⟩, i y, ⟨y, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm h' hh' hc
    obtain ⟨h, hh, rfl⟩ := hh'
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    rw [← map_zpow] at hu
    obtain ⟨v, rfl⟩ := hnn_conj_mem_of_range φ hu (hxA m hm)
      (fun b hb => hxH m hm b (hB_le hb))
    have hv : v * x ^ m * v⁻¹ = h :=
      HNNExtension.of_injective φ (by simpa [map_mul, map_inv] using hu)
    exact hxH m hm h hh (isConj_iff.mpr ⟨v, hv⟩)
  · intro n hn h' hh' hc
    obtain ⟨h, hh, rfl⟩ := hh'
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    rw [← map_zpow] at hu
    obtain ⟨v, rfl⟩ := hnn_conj_mem_of_range φ hu (hyA n hn)
      (fun b hb => hyH n hn b (hB_le hb))
    have hv : v * y ^ n * v⁻¹ = h :=
      HNNExtension.of_injective φ (by simpa [map_mul, map_inv] using hu)
    exact hyH n hn h hh (isConj_iff.mpr ⟨v, hv⟩)
  · intro m n hm hn hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    rw [← map_zpow, ← map_zpow] at hu
    obtain ⟨v, rfl⟩ := hnn_conj_mem_of_range φ hu (hxA m hm)
      (fun b hb => hxH m hm b (hB_le hb))
    have hv : v * x ^ m * v⁻¹ = y ^ n :=
      HNNExtension.of_injective φ (by simpa [map_mul, map_inv] using hu)
    exact hxy m n hm hn (isConj_iff.mpr ⟨v, hv⟩)
  · intro u ⟨n₁, hn₁, hu₁⟩ ⟨n₂, hn₂, hu₂⟩
    have hu_range : u ∈ i.range := by
      have hm : (n₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn₁
      rcases hu₁ with h1 | h1
      · have h1' : u * i (x ^ (n₁ : ℤ)) * u⁻¹ = i (x ^ (n₁ : ℤ)) := by
          simpa [map_pow, zpow_natCast] using h1
        exact hnn_conj_mem_of_range φ h1' (hxA _ hm) (fun b hb => hxH _ hm b (hB_le hb))
      · have h1' : u * i (x ^ (n₁ : ℤ)) * u⁻¹ = i ((x ^ n₁)⁻¹) := by
          simpa [map_pow, map_inv, zpow_natCast] using h1
        exact hnn_conj_mem_of_range φ h1' (hxA _ hm) (fun b hb => hxH _ hm b (hB_le hb))
    obtain ⟨v, rfl⟩ := hu_range
    have hv1 : E_elem x v := by
      refine ⟨n₁, hn₁, ?_⟩
      rcases hu₁ with h1 | h1
      · left; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h1)
      · right; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h1)
    have hv2 : E_elem y v := by
      refine ⟨n₂, hn₂, ?_⟩
      rcases hu₂ with h2 | h2
      · left; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h2)
      · right; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h2)
    rw [hE v hv1 hv2, map_one]

/- Part 2: Osin (2010, Theorem 2.5) via Britton's Lemma and word-length induction -/

private def splitBlocks {α : Type*} : List (ℤˣ ⊕ α) → List α × List (ℤˣ × List α)
  | [] => ([], [])
  | Sum.inr a :: rest =>
    let p := splitBlocks rest
    (a :: p.1, p.2)
  | Sum.inl j :: rest =>
    let p := splitBlocks rest
    ([], (j, p.1) :: p.2)

private def unsplitBlocks {α : Type*} (hd : List α) (tl : List (ℤˣ × List α)) : List (ℤˣ ⊕ α) :=
  hd.map Sum.inr ++ (tl.map fun p => Sum.inl p.1 :: p.2.map Sum.inr).flatten

private lemma unsplitBlocks_splitBlocks {α : Type*} :
    ∀ l : List (ℤˣ ⊕ α), unsplitBlocks (splitBlocks l).1 (splitBlocks l).2 = l
  | [] => rfl
  | Sum.inr a :: rest => by
    have ih := unsplitBlocks_splitBlocks rest
    simpa [splitBlocks, unsplitBlocks] using ih
  | Sum.inl j :: rest => by
    have ih := unsplitBlocks_splitBlocks rest
    simpa [splitBlocks, unsplitBlocks] using ih

private lemma exists_adjacent_of_not_isChain {β : Type*} {P : β → β → Prop} {l : List β}
    (h : ¬ l.IsChain P) :
    ∃ l₁ a b l₂, l = l₁ ++ [a, b] ++ l₂ ∧ ¬ P a b := by
  induction l with
  | nil => exact False.elim (h List.isChain_nil)
  | cons x xs ih =>
    cases xs with
    | nil => exact False.elim (h (List.isChain_singleton _))
    | cons y ys =>
      rw [List.isChain_cons_cons] at h
      by_cases hxy : P x y
      · have htail : ¬ (y :: ys).IsChain P := fun ht => h ⟨hxy, ht⟩
        obtain ⟨l₁, a, b, l₂, heq, hnab⟩ := ih htail
        exact ⟨x :: l₁, a, b, l₂, by simp [heq], hnab⟩
      · exact ⟨[], x, y, ys, by simp, hxy⟩

private lemma prodConj_conj {W : Type*} [Group W] (c : W) (L : List (W × W)) :
    c * (L.map fun q => q.1 * q.2 * q.1⁻¹).prod * c⁻¹ =
    ((L.map fun q => (c * q.1, q.2)).map fun q => q.1 * q.2 * q.1⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons]
    calc c * (q.1 * q.2 * q.1⁻¹ * (rest.map fun q => q.1 * q.2 * q.1⁻¹).prod) * c⁻¹
        = (c * q.1) * q.2 * (c * q.1)⁻¹ *
          (c * (rest.map fun q => q.1 * q.2 * q.1⁻¹).prod * c⁻¹) := by group
      _ = _ := by rw [ih]

private lemma map_prodConj_eq_one {W E : Type*} [Group W] [Group E] (p : W →* E)
    {R : Set W} (hR : ∀ r ∈ R, p r = 1) (L : List (W × W))
    (hL : ∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) :
    p (L.map fun q => q.1 * q.2 * q.1⁻¹).prod = 1 := by
  induction L with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_inv]
    have hq : p q.2 = 1 := by
      rcases hL q List.mem_cons_self with h1 | h2
      · exact hR q.2 h1
      · have := hR q.2⁻¹ h2
        rw [map_inv, inv_eq_one] at this
        exact this
    have hrest := ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq'))
    rw [hq, hrest]
    simp

private theorem rh_hnn_of_rh2 {G : Type} [Group G] (H K B : Subgroup G) (φ : K ≃* B)
    (hB_le : B ≤ H) (hRH2 : RH₂ G H K) :
    let E := HNNExtension G K B φ
    let i : G →* E := HNNExtension.of
    RH E (H.map i) := by
  intro E i
  obtain ⟨m, X, R, C, hsurj, hfin, hR, hdehn⟩ := hRH2
  let W_G := Monoid.Coprod (FreeGroup (Fin m)) (Monoid.Coprod H K)
  let p_G : W_G →* G :=
    Monoid.Coprod.lift (FreeGroup.lift X) (Monoid.Coprod.lift H.subtype K.subtype)
  let H' : Subgroup E := H.map i
  let eH_hom : H →* H' :=
    { toFun := fun h => ⟨i h.1, h.1, h.2, rfl⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  have heH_bij : Function.Bijective eH_hom := by
    constructor
    · intro x y hxy
      exact Subtype.ext (HNNExtension.of_injective φ (congrArg Subtype.val hxy))
    · rintro ⟨_, h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  let eH : H ≃* H' := MulEquiv.ofBijective eH_hom heH_bij
  let X_E : Fin (m + 1) → E := Fin.cases HNNExtension.t (fun j => i (X j))
  let W_E := Monoid.Coprod (FreeGroup (Fin (m + 1))) H'
  let p_E : W_E →* E := Monoid.Coprod.lift (FreeGroup.lift X_E) H'.subtype
  let tW : W_E := Monoid.Coprod.inl (FreeGroup.of (0 : Fin (m + 1)))
  have hp_E_tW : p_E tW = HNNExtension.t := by
    change (Monoid.Coprod.lift (FreeGroup.lift X_E) H'.subtype)
      (Monoid.Coprod.inl (FreeGroup.of 0)) = HNNExtension.t
    rw [Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of]
    rfl
  let psiK : K →* W_E :=
    { toFun := fun k => tW⁻¹ * Monoid.Coprod.inr (eH ⟨(φ k : G), hB_le (φ k).2⟩) * tW
      map_one' := by
        have h1 : (⟨(φ 1 : G), hB_le (φ 1).2⟩ : H) = 1 := by ext; simp
        rw [h1, map_one, map_one, mul_one, inv_mul_cancel]
      map_mul' := fun k₁ k₂ => by
        have hm : (⟨(φ (k₁ * k₂) : G), hB_le (φ (k₁ * k₂)).2⟩ : H) =
            ⟨(φ k₁ : G), hB_le (φ k₁).2⟩ * ⟨(φ k₂ : G), hB_le (φ k₂).2⟩ := by
          ext; simp
        rw [hm, map_mul, map_mul]
        simp only [mul_assoc]
        apply congrArg; apply congrArg
        exact (mul_inv_cancel_left tW _).symm }
  let psi : W_G →* W_E :=
    Monoid.Coprod.lift
      (FreeGroup.lift fun j : Fin m => Monoid.Coprod.inl (FreeGroup.of j.succ))
      (Monoid.Coprod.lift (Monoid.Coprod.inr.comp eH.toMonoidHom) psiK)
  have hp_comm : ∀ w : W_G, p_E (psi w) = i (p_G w) := by
    intro w
    change (p_E.comp psi) w = (i.comp p_G) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply]
      change p_E (psi (Monoid.Coprod.inl (FreeGroup.of j))) =
        i (p_G (Monoid.Coprod.inl (FreeGroup.of j)))
      dsimp only [psi, p_E, p_G]
      rw [Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of,
        Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of,
        Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of]
      rfl
    · apply Monoid.Coprod.hom_ext
      · ext ⟨h, hh⟩
        simp only [MonoidHom.comp_apply]
        change p_E (psi (Monoid.Coprod.inr (Monoid.Coprod.inl ⟨h, hh⟩))) =
          i (p_G (Monoid.Coprod.inr (Monoid.Coprod.inl ⟨h, hh⟩)))
        dsimp only [psi, p_E, p_G]
        rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl,
          MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inr,
          Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
        rfl
      · ext k
        simp only [MonoidHom.comp_apply]
        change p_E (psi (Monoid.Coprod.inr (Monoid.Coprod.inr k))) =
          i (p_G (Monoid.Coprod.inr (Monoid.Coprod.inr k)))
        have h1 : psi (Monoid.Coprod.inr (Monoid.Coprod.inr k)) =
            tW⁻¹ * Monoid.Coprod.inr (eH ⟨(φ k : G), hB_le (φ k).2⟩) * tW := by
          dsimp only [psi]
          rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
          rfl
        have h1' : p_G (Monoid.Coprod.inr (Monoid.Coprod.inr k)) = k.1 := by
          dsimp only [p_G]
          rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
          rfl
        rw [h1, h1', map_mul, map_mul, map_inv, hp_E_tW]
        have h2 : p_E (Monoid.Coprod.inr (eH ⟨(φ k : G), hB_le (φ k).2⟩)) = i (φ k : G) := by
          dsimp only [p_E]
          rw [Monoid.Coprod.lift_apply_inr]
          rfl
        rw [h2, HNNExtension.equiv_eq_conj (φ := φ) k]
        group
        rfl
  let R_E : Set W_E := psi '' R
  have hR_E_one : ∀ r ∈ R_E, p_E r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hp_comm, hR r hr, map_one]
  refine ⟨m + 1, X_E, R_E, C, ?_, hfin.image psi, hR_E_one, ?_⟩
  · intro e
    induction e using HNNExtension.induction_on with
    | of g =>
      obtain ⟨w, hw⟩ := hsurj g
      exact ⟨psi w, by rw [hp_comm, hw]⟩
    | t => exact ⟨tW, hp_E_tW⟩
    | mul _ _ hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx * wy, by rw [map_mul, hwx, hwy]⟩
    | inv _ hx =>
      obtain ⟨wx, hwx⟩ := hx
      exact ⟨wx⁻¹, by rw [map_inv, hwx]⟩
  · -- Linear relative Dehn function via strong induction on extended words
    let GAlph := (Fin m ⊕ (H ⊕ K)) × Bool
    let evalGLetter : GAlph → W_G := fun (s, b) =>
      let x : W_G := s.elim (fun j => Monoid.Coprod.inl (FreeGroup.of j))
        (fun hk => hk.elim (fun h => Monoid.Coprod.inr (Monoid.Coprod.inl h))
          (fun k => Monoid.Coprod.inr (Monoid.Coprod.inr k)))
      cond b x x⁻¹
    let evalG : List GAlph → W_G := fun u => (u.map evalGLetter).prod
    let evalExtLetter : ℤˣ ⊕ GAlph → W_E := fun x =>
      match x with
      | Sum.inl j => tW ^ (j : ℤ)
      | Sum.inr α => psi (evalGLetter α)
    let evalExt : List (ℤˣ ⊕ GAlph) → W_E := fun l => (l.map evalExtLetter).prod
    have hevalExt_append (l₁ l₂ : List (ℤˣ ⊕ GAlph)) :
        evalExt (l₁ ++ l₂) = evalExt l₁ * evalExt l₂ := by
      simp [evalExt, List.prod_append]
    have hevalExt_inr (u : List GAlph) : evalExt (u.map Sum.inr) = psi (evalG u) := by
      dsimp only [evalExt, evalG]
      rw [map_list_prod, List.map_map, List.map_map]
      rfl
    have hevalExt_unsplit (hd : List GAlph) (tl : List (ℤˣ × List GAlph)) :
        evalExt (unsplitBlocks hd tl) =
        psi (evalG hd) *
          (tl.map fun p => tW ^ (p.1 : ℤ) * psi (evalG p.2)).prod := by
      induction tl generalizing hd with
      | nil => simp [unsplitBlocks, hevalExt_inr]
      | cons a rest ih =>
        rcases a with ⟨j, u⟩
        have hstep : unsplitBlocks hd ((j, u) :: rest) =
            hd.map Sum.inr ++ [Sum.inl j] ++ unsplitBlocks u rest := by
          simp [unsplitBlocks, List.append_assoc]
        rw [hstep, hevalExt_append, hevalExt_append, hevalExt_inr, ih]
        simp [evalExt, evalExtLetter, mul_assoc]
    have hstrong : ∀ (n : ℕ) (l : List (ℤˣ ⊕ GAlph)), l.length = n → p_E (evalExt l) = 1 →
        ∃ L : List (W_E × W_E), L.length ≤ C * n ∧
          (∀ q ∈ L, q.2 ∈ R_E ∨ q.2⁻¹ ∈ R_E) ∧
          evalExt l = (L.map fun q => q.1 * q.2 * q.1⁻¹).prod := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro l hlen hp1
        let sb := splitBlocks l
        have hsb : unsplitBlocks sb.1 sb.2 = l := unsplitBlocks_splitBlocks l
        cases htl : sb.2 with
        | nil =>
          have hl_eq : l = sb.1.map Sum.inr := by
            rw [← hsb, htl]
            simp [unsplitBlocks]
          have hlen_hd : sb.1.length = n := by
            rw [← hlen, hl_eq, List.length_map]
          have hpg1 : p_G (evalG sb.1) = 1 := by
            apply HNNExtension.of_injective φ
            rw [map_one, ← hp_comm, ← hevalExt_inr, ← hl_eq]
            exact hp1
          obtain ⟨L, hLlen, hLR, hLw⟩ := hdehn sb.1 hpg1
          refine ⟨L.map fun q => (psi q.1, psi q.2), ?_, ?_, ?_⟩
          · rw [List.length_map, ← hlen_hd]; exact hLlen
          · intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            rcases hLR q₀ hq₀ with h1 | h2
            · exact Or.inl ⟨q₀.2, h1, rfl⟩
            · exact Or.inr ⟨q₀.2⁻¹, h2, map_inv psi q₀.2⟩
          · rw [hl_eq, hevalExt_inr]
            have hLw' : evalG sb.1 = (L.map fun q => q.1 * q.2 * q.1⁻¹).prod := hLw
            rw [hLw', map_list_prod]
            congr 1
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            rintro ⟨u, r⟩ _
            change psi (u * r * u⁻¹) = psi u * psi r * (psi u)⁻¹
            rw [map_mul, map_mul, map_inv]
        | cons b0 brest =>
          let P (a b : ℤˣ × List GAlph) : Prop :=
            p_G (evalG a.2) ∈ toSubgroup K B a.1 → a.1 = b.1
          have hnot_chain : ¬ sb.2.IsChain P := by
            intro hch
            let pairs : List (ℤˣ × G) := sb.2.map fun q => (q.1, p_G (evalG q.2))
            have hpairs_ch : pairs.IsChain
                (fun a b : ℤˣ × G => a.2 ∈ toSubgroup K B a.1 → a.1 = b.1) := by
              rw [List.isChain_map]
              exact hch
            let wRed : ReducedWord G K B := ⟨p_G (evalG sb.1), pairs, hpairs_ch⟩
            have hwRed_prod : wRed.prod φ = 1 := by
              rw [← hp1, ← hsb, hevalExt_unsplit, map_mul, hp_comm]
              dsimp only [wRed, ReducedWord.prod, pairs]
              apply congrArg (i (p_G (evalG sb.1)) * ·)
              rw [map_list_prod, List.map_map, List.map_map]
              congr 1
              apply List.map_congr_left
              rintro ⟨j, u⟩ _
              change HNNExtension.t ^ (j : ℤ) * i (p_G (evalG u)) =
                p_E (tW ^ (j : ℤ) * psi (evalG u))
              rw [map_mul, map_zpow, hp_E_tW, hp_comm]
            have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ wRed
              ⟨1, by rw [map_one, hwRed_prod]⟩
            simp [wRed, pairs, htl] at hnil
          obtain ⟨b₁, ⟨j₁, u⟩, ⟨j₂, v⟩, b₂, hb_eq, hnotP⟩ :=
            exists_adjacent_of_not_isChain hnot_chain
          have hu_mem : p_G (evalG u) ∈ toSubgroup K B j₁ := by
            by_contra hnm
            exact hnotP (fun h => False.elim (hnm h))
          have hj_ne : j₁ ≠ j₂ := fun heq => hnotP (fun _ => heq)
          have hj₂ : j₂ = -j₁ := by
            rcases Int.units_eq_one_or j₁ with rfl | rfl <;>
              rcases Int.units_eq_one_or j₂ with rfl | rfl <;>
              simp_all
          subst hj₂
          let l₁ : List (ℤˣ ⊕ GAlph) := unsplitBlocks sb.1 b₁
          let l₂ : List (ℤˣ ⊕ GAlph) := unsplitBlocks v b₂
          have hl_split : l = l₁ ++ [Sum.inl j₁] ++ u.map Sum.inr ++ [Sum.inl (-j₁)] ++ l₂ := by
            rw [← hsb, hb_eq]
            simp [l₁, l₂, unsplitBlocks, List.append_assoc]
          have hlen_split : n = l₁.length + 1 + u.length + 1 + l₂.length := by
            rw [← hlen, hl_split]
            simp
            omega
          rcases Int.units_eq_one_or j₁ with rfl | rfl
          · -- Pinch `t * u * t⁻¹`, `p_G (evalG u) ∈ K`
            let k : K := ⟨p_G (evalG u), hu_mem⟩
            let h : H := ⟨(φ k : G), hB_le (φ k).2⟩
            let uWord : List GAlph := u ++ [(Sum.inr (Sum.inr k), false)]
            have huWord_p : p_G (evalG uWord) = 1 := by
              have h1 : evalG uWord = evalG u * (Monoid.Coprod.inr (Monoid.Coprod.inr k))⁻¹ := by
                dsimp only [uWord, evalG]
                rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
                rfl
              rw [h1, map_mul, map_inv]
              have hk' : p_G (Monoid.Coprod.inr (Monoid.Coprod.inr k)) = p_G (evalG u) := by
                dsimp only [p_G]
                rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
                rfl
              rw [hk', mul_inv_cancel]
            obtain ⟨L₁, hL₁len, hL₁R, hL₁w⟩ := hdehn uWord huWord_p
            let c : W_E := evalExt l₁ * tW
            let L₁' : List (W_E × W_E) := L₁.map fun q => (c * psi q.1, psi q.2)
            have hL₁'_rel : ∀ q ∈ L₁', q.2 ∈ R_E ∨ q.2⁻¹ ∈ R_E := by
              intro q hq
              obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
              rcases hL₁R q₀ hq₀ with h1 | h2
              · exact Or.inl ⟨q₀.2, h1, rfl⟩
              · exact Or.inr ⟨q₀.2⁻¹, h2, map_inv psi q₀.2⟩
            let l' : List (ℤˣ ⊕ GAlph) := l₁ ++ [Sum.inr (Sum.inr (Sum.inl h), true)] ++ l₂
            have hlen' : l'.length = l₁.length + 1 + l₂.length := by
              simp [l']
              omega
            have hlt : l'.length < n := by omega
            have hpsi_u : psi (evalG u) =
                (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod *
                  (tW⁻¹ * Monoid.Coprod.inr (eH h) * tW) := by
              have h1 := congrArg psi hL₁w
              have h2 : psi (evalG uWord) =
                  psi (evalG u) * (tW⁻¹ * Monoid.Coprod.inr (eH h) * tW)⁻¹ := by
                have h0 : evalG uWord = evalG u * (Monoid.Coprod.inr (Monoid.Coprod.inr k))⁻¹ := by
                  dsimp only [uWord, evalG]
                  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
                  rfl
                rw [h0, map_mul, map_inv]
                exact congrArg (fun z => psi (evalG u) * z⁻¹) (by
                  dsimp only [psi]
                  rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
                  rfl)
              have h3 : psi (L₁.map fun q => q.1 * q.2 * q.1⁻¹).prod =
                  (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod := by
                rw [map_list_prod, List.map_map]
                congr 1
                apply List.map_congr_left
                rintro ⟨a, r⟩ _
                change psi (a * r * a⁻¹) = psi a * psi r * (psi a)⁻¹
                rw [map_mul, map_mul, map_inv]
              rw [h2, h3] at h1
              exact eq_mul_of_mul_inv_eq h1
            have heval_eq : evalExt l =
                (L₁'.map fun q => q.1 * q.2 * q.1⁻¹).prod * evalExt l' := by
              rw [hl_split]
              simp only [hevalExt_append, hevalExt_inr]
              have ht1 : evalExt [Sum.inl (1 : ℤˣ)] = tW := by
                simp [evalExt, evalExtLetter]
              have ht2 : evalExt [Sum.inl (-1 : ℤˣ)] = tW⁻¹ := by
                simp [evalExt, evalExtLetter]
              have hmid : evalExt [Sum.inr (Sum.inr (Sum.inl h), true)] =
                  Monoid.Coprod.inr (eH h) := by
                change psi (Monoid.Coprod.inr (Monoid.Coprod.inl h)) * 1 = Monoid.Coprod.inr (eH h)
                rw [mul_one]
                dsimp only [psi]
                rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
                rfl
              rw [ht1, ht2, hpsi_u]
              have hl'_eval : evalExt l' = evalExt l₁ * Monoid.Coprod.inr (eH h) * evalExt l₂ := by
                rw [show l' = (l₁ ++ [Sum.inr (Sum.inr (Sum.inl h), true)]) ++ l₂ from rfl]
                rw [hevalExt_append, hevalExt_append, hmid]
              rw [hl'_eval]
              have hconj' : c * (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod * c⁻¹ =
                  (L₁'.map fun q => q.1 * q.2 * q.1⁻¹).prod := by
                have h := prodConj_conj c (L₁.map fun q => (psi q.1, psi q.2))
                simpa only [L₁', List.map_map, Function.comp_def] using h
              rw [← hconj']
              dsimp only [c]
              rw [mul_inv_rev]
              simp only [mul_assoc, inv_mul_cancel_left]
              apply congrArg; apply congrArg; apply congrArg; apply congrArg; apply congrArg
              exact mul_inv_cancel_left tW (evalExt l₂)
            have hp1' : p_E (evalExt l') = 1 := by
              have h1 := congrArg p_E heval_eq
              rw [hp1, map_mul, map_prodConj_eq_one p_E hR_E_one L₁' hL₁'_rel, one_mul] at h1
              exact h1.symm
            obtain ⟨L₂, hL₂len, hL₂R, hL₂w⟩ := ih l'.length hlt l' rfl hp1'
            refine ⟨L₁' ++ L₂, ?_, ?_, ?_⟩
            · have hL₁'_len : L₁'.length ≤ C * (u.length + 1) := by
                rw [List.length_map]
                simpa [uWord] using hL₁len
              rw [List.length_append]
              calc L₁'.length + L₂.length
                  ≤ C * (u.length + 1) + C * l'.length := Nat.add_le_add hL₁'_len hL₂len
                _ = C * (u.length + 1 + l'.length) := (Nat.mul_add C _ _).symm
                _ = C * n := by congr 1; omega
            · intro q hq
              rcases List.mem_append.mp hq with h1 | h2
              · exact hL₁'_rel q h1
              · exact hL₂R q h2
            · rw [heval_eq, hL₂w, List.map_append, List.prod_append]
          · -- Pinch `t⁻¹ * u * t`, `p_G (evalG u) ∈ B ≤ H`
            let b : B := ⟨p_G (evalG u), hu_mem⟩
            let k : K := φ.symm b
            let h : H := ⟨b.1, hB_le b.2⟩
            have hφk : (⟨(φ k : G), hB_le (φ k).2⟩ : H) = h := by
              ext
              change (φ (φ.symm b) : G) = b.1
              rw [φ.apply_symm_apply]
            let uWord : List GAlph := u ++ [(Sum.inr (Sum.inl h), false)]
            have huWord_p : p_G (evalG uWord) = 1 := by
              have h1 : evalG uWord = evalG u * (Monoid.Coprod.inr (Monoid.Coprod.inl h))⁻¹ := by
                dsimp only [uWord, evalG]
                rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
                rfl
              rw [h1, map_mul, map_inv]
              have hh' : p_G (Monoid.Coprod.inr (Monoid.Coprod.inl h)) = p_G (evalG u) := by
                dsimp only [p_G]
                rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
                rfl
              rw [hh', mul_inv_cancel]
            obtain ⟨L₁, hL₁len, hL₁R, hL₁w⟩ := hdehn uWord huWord_p
            let c : W_E := evalExt l₁ * tW⁻¹
            let L₁' : List (W_E × W_E) := L₁.map fun q => (c * psi q.1, psi q.2)
            have hL₁'_rel : ∀ q ∈ L₁', q.2 ∈ R_E ∨ q.2⁻¹ ∈ R_E := by
              intro q hq
              obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
              rcases hL₁R q₀ hq₀ with h1 | h2
              · exact Or.inl ⟨q₀.2, h1, rfl⟩
              · exact Or.inr ⟨q₀.2⁻¹, h2, map_inv psi q₀.2⟩
            let l' : List (ℤˣ ⊕ GAlph) := l₁ ++ [Sum.inr (Sum.inr (Sum.inr k), true)] ++ l₂
            have hlen' : l'.length = l₁.length + 1 + l₂.length := by
              simp [l']
              omega
            have hlt : l'.length < n := by omega
            have hpsi_u : psi (evalG u) =
                (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod *
                  Monoid.Coprod.inr (eH h) := by
              have h1 := congrArg psi hL₁w
              have h2 : psi (evalG uWord) =
                  psi (evalG u) * (Monoid.Coprod.inr (eH h))⁻¹ := by
                have h0 : evalG uWord = evalG u * (Monoid.Coprod.inr (Monoid.Coprod.inl h))⁻¹ := by
                  dsimp only [uWord, evalG]
                  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
                  rfl
                rw [h0, map_mul, map_inv]
                exact congrArg (fun z => psi (evalG u) * z⁻¹) (by
                  dsimp only [psi]
                  rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
                  rfl)
              have h3 : psi (L₁.map fun q => q.1 * q.2 * q.1⁻¹).prod =
                  (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod := by
                rw [map_list_prod, List.map_map]
                congr 1
                apply List.map_congr_left
                rintro ⟨a, r⟩ _
                change psi (a * r * a⁻¹) = psi a * psi r * (psi a)⁻¹
                rw [map_mul, map_mul, map_inv]
              rw [h2, h3] at h1
              exact eq_mul_of_mul_inv_eq h1
            have heval_eq : evalExt l =
                (L₁'.map fun q => q.1 * q.2 * q.1⁻¹).prod * evalExt l' := by
              rw [hl_split]
              simp only [hevalExt_append, hevalExt_inr]
              have ht1 : evalExt [Sum.inl (-1 : ℤˣ)] = tW⁻¹ := by
                simp [evalExt, evalExtLetter]
              have ht2 : evalExt [Sum.inl (-(-1 : ℤˣ))] = tW := by
                simp [evalExt, evalExtLetter]
              have hmid : evalExt [Sum.inr (Sum.inr (Sum.inr k), true)] =
                  tW⁻¹ * Monoid.Coprod.inr (eH h) * tW := by
                simp only [evalExt, evalExtLetter, evalGLetter, List.map_singleton,
                  List.prod_singleton]
                change psi (Monoid.Coprod.inr (Monoid.Coprod.inr k)) = _
                dsimp only [psi]
                rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
                change tW⁻¹ * Monoid.Coprod.inr (eH ⟨(φ k : G), hB_le (φ k).2⟩) * tW = _
                rw [hφk]
              rw [ht1, ht2, hpsi_u]
              have hl'_eval : evalExt l' =
                  evalExt l₁ * (tW⁻¹ * Monoid.Coprod.inr (eH h) * tW) * evalExt l₂ := by
                rw [show l' = (l₁ ++ [Sum.inr (Sum.inr (Sum.inr k), true)]) ++ l₂ from rfl]
                rw [hevalExt_append, hevalExt_append, hmid]
              rw [hl'_eval]
              have hconj' : c * (L₁.map fun q => psi q.1 * psi q.2 * (psi q.1)⁻¹).prod * c⁻¹ =
                  (L₁'.map fun q => q.1 * q.2 * q.1⁻¹).prod := by
                have h := prodConj_conj c (L₁.map fun q => (psi q.1, psi q.2))
                simpa only [L₁', List.map_map, Function.comp_def] using h
              rw [← hconj']
              dsimp only [c]
              rw [mul_inv_rev, inv_inv]
              simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
            have hp1' : p_E (evalExt l') = 1 := by
              have h1 := congrArg p_E heval_eq
              rw [hp1, map_mul, map_prodConj_eq_one p_E hR_E_one L₁' hL₁'_rel, one_mul] at h1
              exact h1.symm
            obtain ⟨L₂, hL₂len, hL₂R, hL₂w⟩ := ih l'.length hlt l' rfl hp1'
            refine ⟨L₁' ++ L₂, ?_, ?_, ?_⟩
            · have hL₁'_len : L₁'.length ≤ C * (u.length + 1) := by
                rw [List.length_map]
                simpa [uWord] using hL₁len
              rw [List.length_append]
              calc L₁'.length + L₂.length
                  ≤ C * (u.length + 1) + C * l'.length := Nat.add_le_add hL₁'_len hL₂len
                _ = C * (u.length + 1 + l'.length) := (Nat.mul_add C _ _).symm
                _ = C * n := by congr 1; omega
            · intro q hq
              rcases List.mem_append.mp hq with h1 | h2
              · exact hL₁'_rel q h1
              · exact hL₂R q h2
            · rw [heval_eq, hL₂w, List.map_append, List.prod_append]
    -- Translate `l : List ((Fin (m + 1) ⊕ H') × Bool)` into `List (ℤˣ ⊕ GAlph)`
    intro l
    dsimp only
    intro hw
    let conv : (Fin (m + 1) ⊕ H') × Bool → ℤˣ ⊕ GAlph := fun (s, b) =>
      match s with
      | Sum.inl idx =>
        Fin.cases (Sum.inl (cond b (1 : ℤˣ) (-1 : ℤˣ)))
          (fun j => Sum.inr (Sum.inl j, b)) idx
      | Sum.inr h' =>
        Sum.inr (Sum.inr (Sum.inl (eH.symm h')), b)
    have hconv_eval : evalExt (l.map conv) = (l.map fun (s, b) =>
        let x : W_E := s.elim (fun j => Monoid.Coprod.inl (FreeGroup.of j)) Monoid.Coprod.inr
        cond b x x⁻¹).prod := by
      simp only [evalExt, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨s, b⟩ _
      rcases s with idx | h'
      · refine Fin.cases ?_ (fun j => ?_) idx
        · cases b
          · simp [conv, evalExtLetter, tW]
          · simp [conv, evalExtLetter, tW]
        · cases b
          · change psi (Monoid.Coprod.inl (FreeGroup.of j))⁻¹ =
              (Monoid.Coprod.inl (FreeGroup.of j.succ))⁻¹
            rw [map_inv]
            exact congrArg Inv.inv (by
              dsimp only [psi]
              rw [Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of])
          · change psi (Monoid.Coprod.inl (FreeGroup.of j)) =
              Monoid.Coprod.inl (FreeGroup.of j.succ)
            dsimp only [psi]
            rw [Monoid.Coprod.lift_apply_inl, FreeGroup.lift_apply_of]
      · cases b
        · change psi (Monoid.Coprod.inr (Monoid.Coprod.inl (eH.symm h')))⁻¹ =
            (Monoid.Coprod.inr h')⁻¹
          rw [map_inv]
          congr 1
          dsimp only [psi]
          rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
          simp
        · change psi (Monoid.Coprod.inr (Monoid.Coprod.inl (eH.symm h'))) =
            Monoid.Coprod.inr h'
          dsimp only [psi]
          rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
          simp
    obtain ⟨L, hLlen, hLR, hLw⟩ :=
      hstrong (l.map conv).length (l.map conv) rfl (hconv_eval.symm ▸ hw)
    exact ⟨L, by simpa [List.length_map] using hLlen, hLR, hconv_eval ▸ hLw⟩

/- Helper lemmas: transitivity of nonzero-power conjugacy (commensurability) -/

private lemma isConj_zpow {G : Type} [Group G] {a b : G} (h : IsConj a b) (k : ℤ) :
    IsConj (a ^ k) (b ^ k) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨u, ?_⟩
  rw [← hu, conj_zpow]

private lemma commensurable_trans {G : Type} [Group G] {a b c : G}
    {m₁ k₁ m₂ k₂ : ℤ} (hm₁ : m₁ ≠ 0) (hk₁ : k₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hk₂ : k₂ ≠ 0)
    (h1 : IsConj (a ^ m₁) (c ^ k₁)) (h2 : IsConj (b ^ m₂) (c ^ k₂)) :
    ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ IsConj (a ^ p) (b ^ q) := by
  refine ⟨m₁ * k₂, m₂ * k₁, mul_ne_zero hm₁ hk₂, mul_ne_zero hm₂ hk₁, ?_⟩
  have ha : IsConj (a ^ (m₁ * k₂)) (c ^ (k₁ * k₂)) := by
    rw [zpow_mul, zpow_mul]
    exact isConj_zpow h1 k₂
  have hb : IsConj (b ^ (m₂ * k₁)) (c ^ (k₁ * k₂)) := by
    rw [zpow_mul, mul_comm k₁ k₂, zpow_mul]
    exact isConj_zpow h2 k₁
  exact ha.trans hb.symm

private lemma avoid_zpowers_of_not_comm {G : Type} [Group G] {H : Subgroup G} {x g₀ : G}
    (hxH : ∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h)
    (hnc : ∀ m k : ℤ, m ≠ 0 → k ≠ 0 → ¬ IsConj (x ^ m) (g₀ ^ k)) :
    ∀ m : ℤ, m ≠ 0 → ∀ w ∈ Subgroup.zpowers g₀, ¬ IsConj (x ^ m) w := by
  intro m hm w hw
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  by_cases hk : k = 0
  · subst hk
    simpa using hxH m hm 1 (Subgroup.one_mem H)
  · exact hnc m k hm hk

/- Part 3: Sub-reduction hypotheses (purely on `(G, H)`, no HNN extension) -/

/-- Osin (2006, Corollary 1.7): in a finitely generated torsion-free relatively hyperbolic group
`(G, H)`, adjoining the cyclic subgroup generated by a primitive loxodromic element `g₀` as a
second peripheral subgroup preserves relative hyperbolicity (finite relative presentation with a
linear relative Dehn function). -/
def H1 : Prop :=
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  let RH (G : Type) [Group G] (H : Subgroup G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) H
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ H) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let RH₂ (G : Type) [Group G] (H K : Subgroup G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Monoid.Coprod H K)
      let p : W →* G :=
        Monoid.Coprod.lift (FreeGroup.lift X) (Monoid.Coprod.lift H.subtype K.subtype)
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ (H ⊕ K)) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i))
              (fun hk => hk.elim (fun h => Monoid.Coprod.inr (Monoid.Coprod.inl h))
                (fun k => Monoid.Coprod.inr (Monoid.Coprod.inr k)))
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  ∀ (G : Type) [Group G] (H : Subgroup G) (g₀ : G),
    Group.FG G → TF G → RH G H →
    (∀ h ∈ H, ¬ IsConj g₀ h) →
    (∀ u : G, ∀ n : ℤ, u ^ n = g₀ → n = 1 ∨ n = -1) →
    RH₂ G H (Subgroup.zpowers g₀)

/-- Existence of a third independent loxodromic element in a non-elementary finitely generated
torsion-free relatively hyperbolic group `(G, H)`: given two independent loxodromics `x, y`,
there exists a loxodromic `z` non-commensurable with both `x` and `y` such that
`E(x) ∩ E(z) = {1}`. -/
def H2 : Prop :=
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  let RH (G : Type) [Group G] (H : Subgroup G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) H
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ H) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let E {G : Type} [Group G] (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
    (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G),
    Group.FG G → TF G → RH G H →
    (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) →
    (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) →
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) →
    (∀ u : G, E x u → E y u → u = 1) →
    ∃ z : G,
      (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (z ^ m) h) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (z ^ n)) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (y ^ m) (z ^ n)) ∧
      (∀ u : G, E x u → E z u → u = 1)

/- Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1.H3 := by
  intro h1 h2 G instG H g₀ a hFG hTF hRH hSuit haH ha1 hg₀_lox hg₀_prim φ
  have hB_le : Subgroup.zpowers a ≤ H := Subgroup.zpowers_le.mpr haH
  refine ⟨?_, ?_⟩
  · -- Part A: Osin (2010, Theorem 2.5)
    have hRH2 : RH₂ G H (Subgroup.zpowers g₀) := h1 G H g₀ hFG hTF hRH hg₀_lox hg₀_prim
    exact rh_hnn_of_rh2 H (Subgroup.zpowers g₀) (Subgroup.zpowers a) φ hB_le hRH2
  · -- Part B: Suitability transfer via Collins' Lemma and H2
    obtain ⟨x, _, y, _, hxH, hyH, hxy, hExy⟩ := hSuit
    by_cases hx_comm : ∃ m k : ℤ, m ≠ 0 ∧ k ≠ 0 ∧ IsConj (x ^ m) (g₀ ^ k)
    · -- `x` is commensurable with `g₀`, so `y` cannot be; apply `H2` to `(y, x)`
      obtain ⟨mx, kx, hmx, hkx, hx_g₀⟩ := hx_comm
      have hy_nc : ∀ m k : ℤ, m ≠ 0 → k ≠ 0 → ¬ IsConj (y ^ m) (g₀ ^ k) := by
        intro my ky hmy hky hy_g₀
        obtain ⟨p, q, hp, hq, hpc⟩ := commensurable_trans hmx hkx hmy hky hx_g₀ hy_g₀
        exact hxy p q hp hq hpc
      have hyx : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (y ^ m) (x ^ n) :=
        fun m n hm hn hc => hxy n m hn hm hc.symm
      have hEyx : ∀ u : G, E_elem y u → E_elem x u → u = 1 :=
        fun u huy hux => hExy u hux huy
      obtain ⟨z, hzH, hyz, hxz, hEyz⟩ := h2 G H y x hFG hTF hRH hyH hxH hyx hEyx
      have hz_nc : ∀ m k : ℤ, m ≠ 0 → k ≠ 0 → ¬ IsConj (z ^ m) (g₀ ^ k) := by
        intro mz kz hmz hkz hz_g₀
        obtain ⟨p, q, hp, hq, hpc⟩ := commensurable_trans hmx hkx hmz hkz hx_g₀ hz_g₀
        exact hxz p q hp hq hpc
      exact suit_hnn_of_avoid H (Subgroup.zpowers g₀) (Subgroup.zpowers a) φ hB_le
        hyH (avoid_zpowers_of_not_comm hyH hy_nc)
        hzH (avoid_zpowers_of_not_comm hzH hz_nc)
        hyz hEyz
    · push Not at hx_comm
      by_cases hy_comm : ∃ m k : ℤ, m ≠ 0 ∧ k ≠ 0 ∧ IsConj (y ^ m) (g₀ ^ k)
      · -- `y` is commensurable with `g₀`, `x` is not; apply `H2` to `(x, y)`
        obtain ⟨my, ky, hmy, hky, hy_g₀⟩ := hy_comm
        obtain ⟨z, hzH, hxz, hyz, hExz⟩ := h2 G H x y hFG hTF hRH hxH hyH hxy hExy
        have hz_nc : ∀ m k : ℤ, m ≠ 0 → k ≠ 0 → ¬ IsConj (z ^ m) (g₀ ^ k) := by
          intro mz kz hmz hkz hz_g₀
          obtain ⟨p, q, hp, hq, hpc⟩ := commensurable_trans hmy hky hmz hkz hy_g₀ hz_g₀
          exact hyz p q hp hq hpc
        exact suit_hnn_of_avoid H (Subgroup.zpowers g₀) (Subgroup.zpowers a) φ hB_le
          hxH (avoid_zpowers_of_not_comm hxH hx_comm)
          hzH (avoid_zpowers_of_not_comm hzH hz_nc)
          hxz hExz
      · push Not at hy_comm
        -- Neither `x` nor `y` is commensurable with `g₀`; use `(x, y)` directly
        exact suit_hnn_of_avoid H (Subgroup.zpowers g₀) (Subgroup.zpowers a) φ hB_le
          hxH (avoid_zpowers_of_not_comm hxH hx_comm)
          hyH (avoid_zpowers_of_not_comm hyH hy_comm)
          hxy hExy

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1
