import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1.H1`: Parabolic HNN Combination.

Given a group `G`, a subgroup `H ≤ G`, elements `h, a ∈ H`, and an isomorphism
`φ : Subgroup.zpowers h ≃* Subgroup.zpowers a`, the HNN extension
`E = HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ` is canonically
the amalgamated free product `G *_H K` where `K = H.map of ⊔ Subgroup.zpowers t`.
Using Britton's lemma (`HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range`), we prove:
1. `RH E K` (with the same relative generating set `X`, same relators `R`, and same linear Dehn
   constant `C`, via an alternating-word reduction with exact potential `Phi = sum |u_j| + r`).
2. `Suit E K of.range` (two independent loxodromics of `(G, H)` remain independent loxodromics
   of `(E, K)`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H1

open HNNExtension HNNExtension.NormalWord

section BrittonHelpers

variable {G : Type} [Group G] {H : Subgroup G} {h a : G}

private lemma toSubgroup_le_H (hhH : h ∈ H) (haH : a ∈ H) (j : ℤˣ) :
    toSubgroup (Subgroup.zpowers h) (Subgroup.zpowers a) j ≤ H := by
  rcases Int.units_eq_one_or j with rfl | rfl
  · change Subgroup.zpowers h ≤ H
    exact Subgroup.zpowers_le.mpr hhH
  · change Subgroup.zpowers a ≤ H
    exact Subgroup.zpowers_le.mpr haH

private lemma zpowers_mem_iff_sub {x : G} (hxH : x ∈ H) (y : H) :
    (y : G) ∈ Subgroup.zpowers x ↔ y ∈ Subgroup.zpowers (⟨x, hxH⟩ : H) := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    simpa using hn
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩

private lemma toSubgroup_mem_iff_sub (hhH : h ∈ H) (haH : a ∈ H) (j : ℤˣ) (x : H) :
    (x : G) ∈ toSubgroup (Subgroup.zpowers h) (Subgroup.zpowers a) j ↔
      x ∈ toSubgroup (Subgroup.zpowers (⟨h, hhH⟩ : H)) (Subgroup.zpowers (⟨a, haH⟩ : H)) j := by
  rcases Int.units_eq_one_or j with rfl | rfl
  · exact zpowers_mem_iff_sub hhH x
  · exact zpowers_mem_iff_sub haH x

private lemma exists_reducedWord_in_H (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (k : HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ)
    (hk : k ∈ H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t) :
    ∃ w : ReducedWord G (Subgroup.zpowers h) (Subgroup.zpowers a),
      w.prod φ = k ∧ w.head ∈ H ∧ ∀ p ∈ w.toList, p.2 ∈ H := by
  let A := Subgroup.zpowers h
  let B := Subgroup.zpowers a
  let AH : Subgroup H := Subgroup.zpowers ⟨h, hhH⟩
  let BH : Subgroup H := Subgroup.zpowers ⟨a, haH⟩
  have hAle : A ≤ H := Subgroup.zpowers_le.mpr hhH
  have hBle : B ≤ H := Subgroup.zpowers_le.mpr haH
  let eA : AH ≃* A :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, (zpowers_mem_iff_sub hhH x).mpr hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨⟨y, hAle hy⟩, (zpowers_mem_iff_sub hhH ⟨y, hAle hy⟩).mp hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  let eB : BH ≃* B :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, (zpowers_mem_iff_sub haH x).mpr hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨⟨y, hBle hy⟩, (zpowers_mem_iff_sub haH ⟨y, hBle hy⟩).mp hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  let φH : AH ≃* BH := (eA.trans φ).trans eB.symm
  let ι : HNNExtension H AH BH φH →* HNNExtension G A B φ :=
    HNNExtension.lift (HNNExtension.of.comp H.subtype) HNNExtension.t (fun x => by
      have h1 : (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (eA x : G) =
          HNNExtension.of (φ (eA x) : G) * HNNExtension.t :=
        HNNExtension.t_mul_of (φ := φ) (eA x)
      simpa [φH, eA, eB] using h1)
  have hK_le : (H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t :
      Subgroup (HNNExtension G A B φ)) ≤ ι.range := by
    refine sup_le ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨HNNExtension.of ⟨g, hg⟩, by simp [ι]⟩
    · refine Subgroup.zpowers_le.mpr ?_
      exact ⟨HNNExtension.t, by simp [ι]⟩
  obtain ⟨eH, rfl⟩ := hK_le hk
  obtain ⟨d⟩ := TransversalPair.nonempty H AH BH
  let nw := NormalWord.equiv φH d eH
  let wH := nw.toReducedWord
  have hprodH : wH.prod φH = eH := (NormalWord.equiv φH d).symm_apply_apply eH
  have hchain : (wH.toList.map fun p => (p.1, (p.2 : G))).IsChain
      (fun x y => x.2 ∈ toSubgroup A B x.1 → x.1 = y.1) := by
    rw [List.isChain_map]
    refine wH.chain.imp ?_
    intro x y hxy hxmem
    exact hxy ((toSubgroup_mem_iff_sub hhH haH x.1 x.2).mp hxmem)
  let w : ReducedWord G A B :=
    ⟨wH.head.1, wH.toList.map fun p => (p.1, (p.2 : G)), hchain⟩
  refine ⟨w, ?_, wH.head.2, ?_⟩
  · rw [← hprodH]
    change HNNExtension.of wH.head.1 *
        ((wH.toList.map fun p => (p.1, (p.2 : G))).map
          fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2).prod =
      ι (HNNExtension.of wH.head *
        (wH.toList.map fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2).prod)
    rw [map_mul, map_list_prod]
    apply congrArg₂ (· * ·)
    · simp [ι]
    · simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨j, x⟩ _
      simp [ι, map_mul, map_zpow]
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact q.2.2

private lemma mem_H_of_mem_K_of_of (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a) {g : G}
    (hg : (HNNExtension.of g : HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ) ∈
      H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t) : g ∈ H := by
  obtain ⟨w, hw_prod, hw_head, _⟩ := exists_reducedWord_in_H hhH haH φ _ hg
  have hnil : w.toList = [] :=
    ReducedWord.toList_eq_nil_of_mem_of_range φ w ⟨g, hw_prod.symm⟩
  have heq : (HNNExtension.of w.head : HNNExtension G _ _ φ) = HNNExtension.of g := by
    simpa [ReducedWord.prod, hnil] using hw_prod
  rw [← HNNExtension.of_injective φ heq]
  exact hw_head

private def evalList {A B : Subgroup G} (φ : A ≃* B) (l : List (ℤˣ × G)) :
    HNNExtension G A B φ :=
  (l.map fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2).prod

private lemma evalList_append {A B : Subgroup G} (φ : A ≃* B) (l₁ l₂ : List (ℤˣ × G)) :
    evalList φ (l₁ ++ l₂) = evalList φ l₁ * evalList φ l₂ := by
  simp [evalList, List.prod_append]

private def invAux : G → List (ℤˣ × G) → G × List (ℤˣ × G)
  | h₀, [] => (h₀⁻¹, [])
  | h₀, (j, g) :: l =>
    let res := invAux g l
    (res.1, res.2 ++ [(-j, h₀⁻¹)])

private lemma invAux_length (h₀ : G) (l : List (ℤˣ × G)) :
    (invAux h₀ l).2.length = l.length := by
  induction l generalizing h₀ with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨j, g⟩
    simp [invAux, ih]

private lemma invAux_head_of_ne_nil (h₀ : G) (l : List (ℤˣ × G)) (hl : l ≠ []) :
    (invAux h₀ l).1 = (l.getLast hl).2⁻¹ := by
  induction l generalizing h₀ with
  | nil => exact False.elim (hl rfl)
  | cons p l ih =>
    rcases p with ⟨j, g⟩
    cases l with
    | nil => simp [invAux]
    | cons p' l' =>
      simp only [invAux, List.getLast_cons (List.cons_ne_nil p' l')]
      exact ih g (List.cons_ne_nil p' l')

private lemma invAux_getLast?_cons (h₀ : G) (j : ℤˣ) (g : G) (l : List (ℤˣ × G)) :
    (invAux h₀ ((j, g) :: l)).2.getLast? = some (-j, h₀⁻¹) := by
  simp [invAux]

private lemma invAux_prod {A B : Subgroup G} (φ : A ≃* B) (h₀ : G) (l : List (ℤˣ × G)) :
    HNNExtension.of (invAux h₀ l).1 * evalList φ (invAux h₀ l).2 =
      (HNNExtension.of h₀ * evalList φ l)⁻¹ := by
  induction l generalizing h₀ with
  | nil => simp [invAux, evalList]
  | cons p l ih =>
    rcases p with ⟨j, g⟩
    simp only [invAux, evalList_append]
    rw [← mul_assoc, ih g]
    have h1 : evalList φ [(-j, h₀⁻¹)] = (HNNExtension.t ^ (j : ℤ))⁻¹ * (HNNExtension.of h₀)⁻¹ := by
      simp [evalList, Units.val_neg, zpow_neg]
    have h2 : evalList φ ((j, g) :: l) =
        HNNExtension.t ^ (j : ℤ) * HNNExtension.of g * evalList φ l := by
      simp [evalList, mul_assoc]
    rw [h1, h2]
    group

private lemma invAux_chain {A B : Subgroup G} (h₀ : G) (l : List (ℤˣ × G))
    (hc : l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)) :
    (invAux h₀ l).2.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  induction l generalizing h₀ with
  | nil => simp [invAux]
  | cons p l ih =>
    rcases p with ⟨j, g⟩
    simp only [invAux]
    refine (ih g hc.tail).append (List.isChain_singleton _) ?_
    intro x hx y hy hxmem
    have hy' : y = (-j, h₀⁻¹) := (by simpa using hy : (-j, h₀⁻¹) = y).symm
    subst hy'
    cases l with
    | nil => simp [invAux] at hx
    | cons p' l' =>
      rcases p' with ⟨j', g'⟩
      have hx' : x = (-j', g⁻¹) := by
        rw [invAux_getLast?_cons] at hx
        exact (by simpa using hx : (-j', g⁻¹) = x).symm
      subst hx'
      by_contra hne
      have hjne : j' ≠ j := fun h => hne (by simp [h])
      have hneg : -j' = j := by
        rcases Int.units_eq_one_or j with rfl | rfl <;>
          rcases Int.units_eq_one_or j' with rfl | rfl <;>
          simp_all
      rw [hneg] at hxmem
      have hgmem : g ∈ toSubgroup A B j := (Subgroup.inv_mem_iff _).mp hxmem
      have heq := (List.isChain_cons_cons.mp hc).1 hgmem
      exact hjne heq.symm

private def reducedWordInv {A B : Subgroup G} (w : ReducedWord G A B) : ReducedWord G A B :=
  ⟨(invAux w.head w.toList).1, (invAux w.head w.toList).2, invAux_chain w.head w.toList w.chain⟩

private lemma reducedWordInv_prod {A B : Subgroup G} (φ : A ≃* B) (w : ReducedWord G A B) :
    (reducedWordInv w).prod φ = (w.prod φ)⁻¹ :=
  invAux_prod φ w.head w.toList

private lemma reducedWord_concat_outside_H (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (w₁ w₂ : ReducedWord G (Subgroup.zpowers h) (Subgroup.zpowers a))
    (h₁ : w₁.toList ≠ []) (h₂ : w₂.toList ≠ []) (g : G)
    (hout : (w₁.toList.getLast h₁).2 * g * w₂.head ∉ H) :
    ∃ w : ReducedWord G (Subgroup.zpowers h) (Subgroup.zpowers a),
      w.head = w₁.head ∧
      w.toList.length = w₁.toList.length + w₂.toList.length ∧
      (∃ hne : w.toList ≠ [], w.toList.getLast hne = w₂.toList.getLast h₂) ∧
      w.prod φ = w₁.prod φ * HNNExtension.of g * w₂.prod φ := by
  let A := Subgroup.zpowers h
  let B := Subgroup.zpowers a
  have hsplit : w₁.toList = w₁.toList.dropLast ++ [w₁.toList.getLast h₁] :=
    (List.dropLast_append_getLast h₁).symm
  set last₁ := w₁.toList.getLast h₁
  set pre₁ := w₁.toList.dropLast
  let mid : ℤˣ × G := (last₁.1, last₁.2 * g * w₂.head)
  have hc₁ := List.isChain_append.mp (hsplit ▸ w₁.chain)
  have hchain_left : (pre₁ ++ [mid]).IsChain
      (fun x y => x.2 ∈ toSubgroup A B x.1 → x.1 = y.1) := by
    refine hc₁.1.append (List.isChain_singleton _) fun x hx y hy => ?_
    have hy' : y = mid := (by simpa using hy : mid = y).symm
    subst hy'
    exact hc₁.2.2 x hx last₁ (by simp)
  have hchain_all : ((pre₁ ++ [mid]) ++ w₂.toList).IsChain
      (fun x y => x.2 ∈ toSubgroup A B x.1 → x.1 = y.1) := by
    refine hchain_left.append w₂.chain fun x hx y _ hxmem => ?_
    have hx' : x = mid := (by simpa using hx : mid = x).symm
    subst hx'
    exact False.elim (hout (toSubgroup_le_H hhH haH mid.1 hxmem))
  let w : ReducedWord G A B := ⟨w₁.head, (pre₁ ++ [mid]) ++ w₂.toList, hchain_all⟩
  have hlen1 : pre₁.length + 1 = w₁.toList.length := by
    have := congrArg List.length hsplit
    simpa using this.symm
  have hne_w : w.toList ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp [w] at this
  refine ⟨w, rfl, by simp [w]; omega, ⟨hne_w, ?_⟩, ?_⟩
  · change ((pre₁ ++ [mid]) ++ w₂.toList).getLast _ = w₂.toList.getLast h₂
    rw [List.getLast_append_of_ne_nil _ h₂]
  · change HNNExtension.of w₁.head * evalList φ ((pre₁ ++ [mid]) ++ w₂.toList) =
      (HNNExtension.of w₁.head * evalList φ w₁.toList) * HNNExtension.of g *
        (HNNExtension.of w₂.head * evalList φ w₂.toList)
    rw [evalList_append, evalList_append, hsplit, evalList_append]
    have hmid : evalList φ [mid] = evalList φ [last₁] * HNNExtension.of g * HNNExtension.of w₂.head := by
      simp [evalList, mid, map_mul, mul_assoc]
    rw [hmid]
    group

private lemma reducedWord_conj_outside_H (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (w : ReducedWord G (Subgroup.zpowers h) (Subgroup.zpowers a))
    (hw : w.toList ≠ []) {x : G} (hx : ∀ q : G, q * x * q⁻¹ ∉ H) :
    ∃ wc : ReducedWord G (Subgroup.zpowers h) (Subgroup.zpowers a),
      wc.head = w.head ∧
      wc.toList.length = 2 * w.toList.length ∧
      wc.prod φ = w.prod φ * HNNExtension.of x * (w.prod φ)⁻¹ := by
  let wi := reducedWordInv w
  have hwi : wi.toList ≠ [] := by
    intro h0
    have hlen := invAux_length w.head w.toList
    rw [show (invAux w.head w.toList).2 = [] from h0] at hlen
    exact hw (List.eq_nil_of_length_eq_zero hlen.symm)
  have hwi_head : wi.head = (w.toList.getLast hw).2⁻¹ := invAux_head_of_ne_nil w.head w.toList hw
  have hout : (w.toList.getLast hw).2 * x * wi.head ∉ H := by
    rw [hwi_head]
    exact hx _
  obtain ⟨wc, hhead, hlen, _, hprod⟩ :=
    reducedWord_concat_outside_H hhH haH φ w wi hw hwi x hout
  refine ⟨wc, hhead, ?_, ?_⟩
  · have hlen_i : wi.toList.length = w.toList.length := invAux_length w.head w.toList
    omega
  · rw [hprod, reducedWordInv_prod]

private lemma reducedWord_mul_left_right {A B : Subgroup G} (φ : A ≃* B)
    (w : ReducedWord G A B) (hw : w.toList ≠ []) (g₁ g₂ : G) :
    ∃ w' : ReducedWord G A B,
      w'.toList.length = w.toList.length ∧
      w'.prod φ = HNNExtension.of g₁ * w.prod φ * HNNExtension.of g₂ := by
  have hsplit : w.toList = w.toList.dropLast ++ [w.toList.getLast hw] :=
    (List.dropLast_append_getLast hw).symm
  set last := w.toList.getLast hw
  set pre := w.toList.dropLast
  let last' : ℤˣ × G := (last.1, last.2 * g₂)
  have hc := List.isChain_append.mp (hsplit ▸ w.chain)
  have hchain' : (pre ++ [last']).IsChain
      (fun x y => x.2 ∈ toSubgroup A B x.1 → x.1 = y.1) := by
    refine hc.1.append (List.isChain_singleton _) fun x hx y hy => ?_
    have hy' : y = last' := (by simpa using hy : last' = y).symm
    subst hy'
    exact hc.2.2 x hx last (by simp)
  let w' : ReducedWord G A B := ⟨g₁ * w.head, pre ++ [last'], hchain'⟩
  have hlen : pre.length + 1 = w.toList.length := by
    have := congrArg List.length hsplit
    simpa using this.symm
  refine ⟨w', by simp [w']; omega, ?_⟩
  change HNNExtension.of (g₁ * w.head) * evalList φ (pre ++ [last']) =
    HNNExtension.of g₁ * (HNNExtension.of w.head * evalList φ w.toList) * HNNExtension.of g₂
  rw [hsplit, evalList_append, evalList_append]
  have hlast' : evalList φ [last'] = evalList φ [last] * HNNExtension.of g₂ := by
    simp [evalList, last', map_mul, mul_assoc]
  rw [hlast', map_mul]
  group

end BrittonHelpers

section SuitProof

private lemma suit_parabolic_hnn {G : Type} [Group G] (H : Subgroup G) (h a : G)
    (hSuit : ∃ x ∈ (⊤ : Subgroup G), ∃ y ∈ (⊤ : Subgroup G),
      (∀ m : ℤ, m ≠ 0 → ∀ q ∈ H, ¬ IsConj (x ^ m) q) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ q ∈ H, ¬ IsConj (y ^ n) q) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, (∃ n : ℕ, n ≠ 0 ∧ (u * x ^ n * u⁻¹ = x ^ n ∨ u * x ^ n * u⁻¹ = (x ^ n)⁻¹)) →
           (∃ n : ℕ, n ≠ 0 ∧ (u * y ^ n * u⁻¹ = y ^ n ∨ u * y ^ n * u⁻¹ = (y ^ n)⁻¹)) →
           u = 1)
    (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a) :
    let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
    let i : G →* E := HNNExtension.of
    let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
    let Ec (g u : E) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ i.range, ∃ y ∈ i.range,
      (∀ m : ℤ, m ≠ 0 → ∀ k ∈ K, ¬ IsConj (x ^ m) k) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ k ∈ K, ¬ IsConj (y ^ n) k) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, Ec x u → Ec y u → u = 1 := by
  classical
  obtain ⟨x, _, y, _, hxH, hyH, hxy, he⟩ := hSuit
  let A := Subgroup.zpowers h
  let B := Subgroup.zpowers a
  let E := HNNExtension G A B φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  have hnot_conj_K : ∀ (z : G), (∀ q ∈ H, ¬ IsConj z q) → ∀ k ∈ K, ¬ IsConj (i z) k := by
    intro z hz k hk hconj
    have hz_out : ∀ q : G, q * z * q⁻¹ ∉ H := fun q hq =>
      hz _ hq (isConj_iff.mpr ⟨q, rfl⟩)
    let P (len : ℕ) : Prop :=
      ∃ (w : ReducedWord G A B) (k' : E),
        w.toList.length = len ∧ k' ∈ K ∧ w.prod φ * i z * (w.prod φ)⁻¹ = k'
    have hP : ∃ len, P len := by
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      obtain ⟨d⟩ := TransversalPair.nonempty G A B
      let w := (NormalWord.equiv φ d u).toReducedWord
      refine ⟨w.toList.length, w, k, rfl, hk, ?_⟩
      have hwu : w.prod φ = u := (NormalWord.equiv φ d).symm_apply_apply u
      rw [hwu]
      exact hu
    obtain ⟨w, k', hlen, hk', hwconj⟩ := Nat.find_spec hP
    cases hlist : w.toList with
    | nil =>
      have hw_of : w.prod φ = i w.head := by simp [ReducedWord.prod, hlist, i]
      rw [hw_of] at hwconj
      have hmem : i (w.head * z * w.head⁻¹) ∈ K := by
        simpa [map_mul, map_inv] using hwconj.symm ▸ hk'
      exact hz_out w.head (mem_H_of_mem_K_of_of hhH haH φ hmem)
    | cons p rest =>
      rcases p with ⟨j, g⟩
      by_cases hheadH : w.head ∈ H
      · let v : E := (i w.head * HNNExtension.t ^ (j : ℤ))⁻¹
        have hvK : v ∈ K := by
          refine Subgroup.inv_mem K (Subgroup.mul_mem K ?_ ?_)
          · exact Subgroup.mem_sup_left ⟨w.head, hheadH, rfl⟩
          · exact Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
        let w' : ReducedWord G A B := ⟨g, rest, (hlist ▸ w.chain).tail⟩
        have hvw : v * w.prod φ = w'.prod φ := by
          change (i w.head * HNNExtension.t ^ (j : ℤ))⁻¹ *
              (i w.head * evalList φ w.toList) = i g * evalList φ rest
          rw [hlist]
          have hev : evalList φ ((j, g) :: rest) =
              HNNExtension.t ^ (j : ℤ) * i g * evalList φ rest := by
            simp [evalList, i, mul_assoc]
          rw [hev]
          group
        have hP' : P rest.length := by
          refine ⟨w', v * k' * v⁻¹, rfl, Subgroup.mul_mem K (Subgroup.mul_mem K hvK hk')
            (Subgroup.inv_mem K hvK), ?_⟩
          rw [← hvw, ← hwconj]
          group
        have hmin := Nat.find_min' hP hP'
        rw [← hlen, hlist] at hmin
        simp at hmin
      · have hw_ne : w.toList ≠ [] := by simp [hlist]
        obtain ⟨wc, hwc_head, hwc_len, hwc_prod⟩ :=
          reducedWord_conj_outside_H hhH haH φ w hw_ne hz_out
        have hwc_ne : wc.toList ≠ [] := by
          intro h0
          rw [h0] at hwc_len
          simp [hlist] at hwc_len
        obtain ⟨wk, hwk_prod, hwk_head, hwk_list⟩ :=
          exists_reducedWord_in_H hhH haH φ k'⁻¹ (Subgroup.inv_mem K hk')
        have hprod1 : wk.prod φ * wc.prod φ = 1 := by
          rw [hwk_prod, hwc_prod, hwconj, inv_mul_cancel]
        by_cases hwk_nil : wk.toList = []
        · let wtot : ReducedWord G A B := ⟨wk.head * wc.head, wc.toList, wc.chain⟩
          have hwtot_prod : wtot.prod φ = 1 := by
            change i (wk.head * wc.head) * evalList φ wc.toList = 1
            rw [map_mul, mul_assoc]
            have hwk_of : wk.prod φ = i wk.head := by simp [ReducedWord.prod, hwk_nil, i]
            rw [← hwk_of]
            exact hprod1
          have hnil := ReducedWord.toList_eq_nil_of_mem_of_range φ wtot
            (hwtot_prod.symm ▸ Subgroup.one_mem i.range)
          exact hwc_ne hnil
        · have hout2 : (wk.toList.getLast hwk_nil).2 * 1 * wc.head ∉ H := by
            rw [mul_one, hwc_head]
            intro hmem
            have hlastH : (wk.toList.getLast hwk_nil).2 ∈ H :=
              hwk_list _ (List.getLast_mem hwk_nil)
            exact hheadH ((H.mul_mem_cancel_left hlastH).mp hmem)
          obtain ⟨wtot, _, hwtot_len, _, hwtot_prod⟩ :=
            reducedWord_concat_outside_H hhH haH φ wk wc hwk_nil hwc_ne 1 hout2
          have hwtot_one : wtot.prod φ = 1 := by
            rw [hwtot_prod, map_one, mul_one]
            exact hprod1
          have hnil := ReducedWord.toList_eq_nil_of_mem_of_range φ wtot
            (hwtot_one.symm ▸ Subgroup.one_mem i.range)
          rw [hnil] at hwtot_len
          simp only [List.length_nil] at hwtot_len
          have hpos : 0 < wc.toList.length := by
            cases h : wc.toList with
            | nil => exact False.elim (hwc_ne h)
            | cons _ _ => simp
          omega
  have hconj_in_range : ∀ {z₁ z₂ : G}, (∀ q ∈ H, ¬ IsConj z₁ q) →
      ∀ u : E, u * i z₁ * u⁻¹ = i z₂ → u ∈ i.range := by
    intro z₁ z₂ hz₁ u hu
    have hz₁_out : ∀ q : G, q * z₁ * q⁻¹ ∉ H := fun q hq =>
      hz₁ _ hq (isConj_iff.mpr ⟨q, rfl⟩)
    obtain ⟨d⟩ := TransversalPair.nonempty G A B
    let w := (NormalWord.equiv φ d u).toReducedWord
    have hwu : w.prod φ = u := (NormalWord.equiv φ d).symm_apply_apply u
    by_cases hw_nil : w.toList = []
    · refine ⟨w.head, ?_⟩
      rw [← hwu]
      simp [ReducedWord.prod, hw_nil, i]
    · obtain ⟨wc, _, hwc_len, hwc_prod⟩ :=
        reducedWord_conj_outside_H hhH haH φ w hw_nil hz₁_out
      rw [hwu, hu] at hwc_prod
      have hnil := ReducedWord.toList_eq_nil_of_mem_of_range φ wc ⟨z₂, hwc_prod.symm⟩
      rw [hnil] at hwc_len
      have hpos : 0 < w.toList.length := by
        cases h : w.toList with
        | nil => exact False.elim (hw_nil h)
        | cons _ _ => simp
      simp only [List.length_nil] at hwc_len
      omega
  refine ⟨i x, ⟨x, rfl⟩, i y, ⟨y, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm k hk
    rw [← map_zpow]
    exact hnot_conj_K (x ^ m) (hxH m hm) k hk
  · intro n hn k hk
    rw [← map_zpow]
    exact hnot_conj_K (y ^ n) (hyH n hn) k hk
  · intro m n hm hn hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    rw [← map_zpow, ← map_zpow] at hu
    obtain ⟨u₀, rfl⟩ := hconj_in_range (hxH m hm) u hu
    apply hxy m n hm hn
    refine isConj_iff.mpr ⟨u₀, HNNExtension.of_injective φ ?_⟩
    simpa [map_mul, map_inv] using hu
  · intro u ⟨n₁, hn₁, hu₁⟩ ⟨n₂, hn₂, hu₂⟩
    have hu_range : u ∈ i.range := by
      have hx_out : ∀ q ∈ H, ¬ IsConj (x ^ n₁) q := by
        simpa [zpow_natCast] using hxH (n₁ : ℤ) (Int.natCast_ne_zero.mpr hn₁)
      rcases hu₁ with h1 | h2
      · rw [← map_pow] at h1
        exact hconj_in_range hx_out u h1
      · rw [← map_pow, ← map_inv] at h2
        exact hconj_in_range hx_out u h2
    obtain ⟨u₀, rfl⟩ := hu_range
    have h1 : u₀ * x ^ n₁ * u₀⁻¹ = x ^ n₁ ∨ u₀ * x ^ n₁ * u₀⁻¹ = (x ^ n₁)⁻¹ := by
      rcases hu₁ with h1 | h2
      · left; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h1)
      · right; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h2)
    have h2 : u₀ * y ^ n₂ * u₀⁻¹ = y ^ n₂ ∨ u₀ * y ^ n₂ * u₀⁻¹ = (y ^ n₂)⁻¹ := by
      rcases hu₂ with h1 | h2
      · left; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h1)
      · right; exact HNNExtension.of_injective φ (by simpa [map_mul, map_inv, map_pow] using h2)
    have hu0 : u₀ = 1 := he u₀ ⟨n₁, hn₁, h1⟩ ⟨n₂, hn₂, h2⟩
    rw [hu0, map_one]

end SuitProof

section RHProof

private def evalWord {m : ℕ} {H : Type} [Group H]
    (l : List ((Fin m ⊕ H) × Bool)) : Monoid.Coprod (FreeGroup (Fin m)) H :=
  (l.map fun (s, b) =>
    let x : Monoid.Coprod (FreeGroup (Fin m)) H :=
      s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
    cond b x x⁻¹).prod

private lemma evalWord_nil {m : ℕ} {H : Type} [Group H] :
    evalWord (m := m) (H := H) [] = 1 := rfl

private lemma evalWord_cons {m : ℕ} {H : Type} [Group H]
    (a : (Fin m ⊕ H) × Bool) (l : List ((Fin m ⊕ H) × Bool)) :
    evalWord (a :: l) = evalWord [a] * evalWord l := by
  simp [evalWord]

private lemma evalWord_append {m : ℕ} {H : Type} [Group H]
    (l₁ l₂ : List ((Fin m ⊕ H) × Bool)) :
    evalWord (l₁ ++ l₂) = evalWord l₁ * evalWord l₂ := by
  simp [evalWord, List.prod_append]

private lemma conj_prod_shift {W : Type*} [Group W] (a b : W) (L : List (W × W)) :
    a * (L.map fun (u, r) => u * r * u⁻¹).prod * b =
      ((L.map fun (u, r) => (a * u, r)).map fun (u, r) => u * r * u⁻¹).prod * (a * b) := by
  have h : ((L.map fun (u, r) => (a * u, r)).map fun (u, r) => u * r * u⁻¹).prod =
      a * (L.map fun (u, r) => u * r * u⁻¹).prod * a⁻¹ := by
    induction L with
    | nil => simp
    | cons p rest ih =>
      rcases p with ⟨u, r⟩
      simp only [List.map_cons, List.prod_cons, ih]
      group
  rw [h]
  group

private def evalSeg {m : ℕ} {H K : Type} [Group H] [Group K] (ιH : H →* K)
    (s : K × List ((Fin m ⊕ H) × Bool)) : Monoid.Coprod (FreeGroup (Fin m)) K :=
  Monoid.Coprod.inr s.1 * Monoid.Coprod.map (MonoidHom.id _) ιH (evalWord s.2)

private def evalAlt {m : ℕ} {H K : Type} [Group H] [Group K] (ιH : H →* K)
    (u₀ : List ((Fin m ⊕ H) × Bool)) (segs : List (K × List ((Fin m ⊕ H) × Bool))) :
    Monoid.Coprod (FreeGroup (Fin m)) K :=
  Monoid.Coprod.map (MonoidHom.id _) ιH (evalWord u₀) * (segs.map (evalSeg ιH)).prod

private def phiAlt {m : ℕ} {H K : Type}
    (u₀ : List ((Fin m ⊕ H) × Bool)) (segs : List (K × List ((Fin m ⊕ H) × Bool))) : ℕ :=
  u₀.length + (segs.map fun s => s.2.length + 1).sum

private lemma split_list_alt {m : ℕ} {G : Type} [Group G] (H : Subgroup G) {h a : G}
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (l : List ((Fin m ⊕ ↥(H.map (HNNExtension.of (φ := φ)) ⊔ Subgroup.zpowers HNNExtension.t)) × Bool)) :
    let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
    let i : G →* E := HNNExtension.of
    let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
    let ιH : H →* K :=
      { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one i)
        map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
    ∃ (u₀ : List ((Fin m ⊕ H) × Bool)) (segs : List (K × List ((Fin m ⊕ H) × Bool))),
      (∀ s ∈ segs, (s.1 : E) ∉ H.map i) ∧
      evalAlt ιH u₀ segs = evalWord l ∧
      phiAlt u₀ segs = l.length := by
  classical
  dsimp only
  let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  let ιH : H →* K :=
    { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let ιW : Monoid.Coprod (FreeGroup (Fin m)) H →* Monoid.Coprod (FreeGroup (Fin m)) K :=
    Monoid.Coprod.map (MonoidHom.id _) ιH
  induction l with
  | nil =>
    refine ⟨[], [], by simp, ?_, by simp [phiAlt]⟩
    simp [evalAlt, evalWord]
  | cons hd tl ih =>
    obtain ⟨u₀, segs, hout, heval, hphi⟩ := ih
    rcases hd with ⟨s, b⟩
    cases s with
    | inl j =>
      refine ⟨(Sum.inl j, b) :: u₀, segs, hout, ?_, ?_⟩
      · dsimp only [evalAlt] at heval ⊢
        rw [evalWord_cons, evalWord_cons, map_mul, mul_assoc, heval]
        congr 1
        cases b <;> simp [evalWord]
      · simp only [phiAlt, List.length_cons] at hphi ⊢
        omega
    | inr k =>
      let k' : K := cond b k k⁻¹
      by_cases hkH : (k' : E) ∈ H.map i
      · obtain ⟨h₀, hh₀, hk_eq⟩ := hkH
        refine ⟨(Sum.inr ⟨h₀, hh₀⟩, true) :: u₀, segs, hout, ?_, ?_⟩
        · dsimp only [evalAlt] at heval ⊢
          rw [evalWord_cons, map_mul, mul_assoc, heval]
          have hk_sub : ιH ⟨h₀, hh₀⟩ = k' := Subtype.ext hk_eq
          have h1 : ιW (evalWord [(Sum.inr ⟨h₀, hh₀⟩, true)]) = Monoid.Coprod.inr k' := by
            rw [evalWord]
            simp only [List.map_singleton, Sum.elim_inr, cond_true, List.prod_singleton]
            exact (Monoid.Coprod.map_apply_inr (MonoidHom.id _) ιH ⟨h₀, hh₀⟩).trans
              (congrArg Monoid.Coprod.inr hk_sub)
          have h2 : evalWord (m := m) [(Sum.inr k, b)] = Monoid.Coprod.inr k' := by
            cases b <;> simp [evalWord, k']
          calc ιW (evalWord [(Sum.inr ⟨h₀, hh₀⟩, true)]) * evalWord tl
              = evalWord (m := m) [(Sum.inr k, b)] * evalWord tl := by rw [h1, h2]
            _ = evalWord ((Sum.inr k, b) :: tl) := (evalWord_cons _ _).symm
        · simp only [phiAlt, List.length_cons] at hphi ⊢
          omega
      · refine ⟨[], (k', u₀) :: segs, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hx_eq | hx'
          · rw [hx_eq]; exact hkH
          · exact hout x hx'
        · dsimp only [evalAlt] at heval ⊢
          rw [evalWord_nil, map_one, one_mul, List.map_cons, List.prod_cons, evalSeg, mul_assoc,
            heval, evalWord_cons]
          congr 1
          cases b <;> simp [evalWord, k']
        · simp only [phiAlt, List.length_nil, zero_add, List.map_cons, List.sum_cons,
            List.length_cons] at hphi ⊢
          omega

private lemma britton_alt_lemma {m : ℕ} {G : Type} [Group G] (H : Subgroup G) {h a : G}
    (hhH : h ∈ H) (haH : a ∈ H) (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (X : Fin m → G)
    (u₀ : List ((Fin m ⊕ H) × Bool))
    (segs : List (↥(H.map (HNNExtension.of (φ := φ)) ⊔ Subgroup.zpowers HNNExtension.t) ×
      List ((Fin m ⊕ H) × Bool))) :
    let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
    let i : G →* E := HNNExtension.of
    let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
    let ιH : H →* K :=
      { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one i)
        map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
    let pG : Monoid.Coprod (FreeGroup (Fin m)) H →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
    let pE : Monoid.Coprod (FreeGroup (Fin m)) K →* E := Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
    (∀ s ∈ segs, (s.1 : E) ∉ H.map i) →
    segs ≠ [] →
    pE (evalAlt ιH u₀ segs) = 1 →
    ∃ (pre post : List (K × List ((Fin m ⊕ H) × Bool))) (k₁ k₂ : K)
      (u₁ u₂ : List ((Fin m ⊕ H) × Bool)),
      segs = pre ++ (k₁, u₁) :: (k₂, u₂) :: post ∧ pG (evalWord u₁) ∈ H := by
  classical
  dsimp only
  let A := Subgroup.zpowers h
  let B := Subgroup.zpowers a
  let E := HNNExtension G A B φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  let ιH : H →* K :=
    { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let ιW : Monoid.Coprod (FreeGroup (Fin m)) H →* Monoid.Coprod (FreeGroup (Fin m)) K :=
    Monoid.Coprod.map (MonoidHom.id _) ιH
  let pG : Monoid.Coprod (FreeGroup (Fin m)) H →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  let pE : Monoid.Coprod (FreeGroup (Fin m)) K →* E := Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
  have hp_comm : ∀ w, pE (ιW w) = i (pG w) := by
    intro w
    change (pE.comp ιW) w = (i.comp pG) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inl (FreeGroup.of j)) = i (pG (Monoid.Coprod.inl (FreeGroup.of j)))
      dsimp only [pE, pG]
      rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · ext ⟨x, hx⟩
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inr (ιH ⟨x, hx⟩)) = i (pG (Monoid.Coprod.inr ⟨x, hx⟩))
      rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
      rfl
  intro hout hne h1
  by_contra hno
  have build_chain : ∀ (s : K × List ((Fin m ⊕ H) × Bool))
      (rest : List (K × List ((Fin m ⊕ H) × Bool))),
      (∀ x ∈ s :: rest, (x.1 : E) ∉ H.map i) →
      (∀ pre post k₁ k₂ u₁ u₂,
        s :: rest = pre ++ (k₁, u₁) :: (k₂, u₂) :: post → pG (evalWord u₁) ∉ H) →
      ∃ w : ReducedWord G A B,
        w.head ∈ H ∧
        (∃ hne_w : w.toList ≠ [], (w.toList.getLast hne_w).2 ∈ H) ∧
        w.prod φ * i (pG (evalWord ((s :: rest).getLast (List.cons_ne_nil s rest)).2)) =
          pE ((s :: rest).map (evalSeg ιH)).prod := by
    intro s rest
    induction rest generalizing s with
    | nil =>
      intro hall _
      obtain ⟨w, hw_prod, hw_head, hw_list⟩ :=
        exists_reducedWord_in_H hhH haH φ s.1.1 s.1.2
      have hw_ne : w.toList ≠ [] := by
        intro hnil
        apply hall s (by simp)
        refine ⟨w.head, hw_head, ?_⟩
        simpa [ReducedWord.prod, hnil, i] using hw_prod
      refine ⟨w, hw_head, ⟨hw_ne, hw_list _ (List.getLast_mem hw_ne)⟩, ?_⟩
      change w.prod φ * i (pG (evalWord s.2)) = pE (Monoid.Coprod.inr s.1 * ιW (evalWord s.2) * 1)
      rw [mul_one, map_mul, hp_comm, hw_prod]
      rfl
    | cons s₂ rest₂ ih =>
      intro hall hno_in
      have hall_tl : ∀ x ∈ s₂ :: rest₂, (x.1 : E) ∉ H.map i :=
        fun x hx => hall x (List.mem_cons_of_mem s hx)
      have hno_tl : ∀ pre post k₁ k₂ u₁ u₂,
          s₂ :: rest₂ = pre ++ (k₁, u₁) :: (k₂, u₂) :: post → pG (evalWord u₁) ∉ H := by
        intro pre post k₁ k₂ u₁ u₂ heq
        exact hno_in (s :: pre) post k₁ k₂ u₁ u₂ (by simp [heq])
      obtain ⟨w₂, hw₂_head, ⟨hw₂_ne, hw₂_last⟩, hw₂_prod⟩ := ih s₂ hall_tl hno_tl
      obtain ⟨w₁, hw₁_prod, hw₁_head, hw₁_list⟩ :=
        exists_reducedWord_in_H hhH haH φ s.1.1 s.1.2
      have hw₁_ne : w₁.toList ≠ [] := by
        intro hnil
        apply hall s (by simp)
        refine ⟨w₁.head, hw₁_head, ?_⟩
        simpa [ReducedWord.prod, hnil, i] using hw₁_prod
      have hu₁_out : pG (evalWord s.2) ∉ H :=
        hno_in [] rest₂ s.1 s₂.1 s.2 s₂.2 rfl
      have hmid_out : (w₁.toList.getLast hw₁_ne).2 * pG (evalWord s.2) * w₂.head ∉ H := by
        intro hmem
        have hlastH : (w₁.toList.getLast hw₁_ne).2 ∈ H := hw₁_list _ (List.getLast_mem hw₁_ne)
        have h1' : (w₁.toList.getLast hw₁_ne).2 * pG (evalWord s.2) ∈ H :=
          (H.mul_mem_cancel_right hw₂_head).mp hmem
        exact hu₁_out ((H.mul_mem_cancel_left hlastH).mp h1')
      obtain ⟨w, hw_head, _, ⟨hw_ne, hw_last⟩, hw_prod⟩ :=
        reducedWord_concat_outside_H hhH haH φ w₁ w₂ hw₁_ne hw₂_ne (pG (evalWord s.2)) hmid_out
      refine ⟨w, by rw [hw_head]; exact hw₁_head, ⟨hw_ne, by rw [hw_last]; exact hw₂_last⟩, ?_⟩
      have hseg : pE (evalSeg ιH s) = w₁.prod φ * i (pG (evalWord s.2)) := by
        change pE (Monoid.Coprod.inr s.1 * ιW (evalWord s.2)) = _
        rw [map_mul, hp_comm, hw₁_prod]
        rfl
      calc w.prod φ * i (pG (evalWord ((s :: s₂ :: rest₂).getLast (List.cons_ne_nil s _)).2))
          = w₁.prod φ * i (pG (evalWord s.2)) *
              (w₂.prod φ * i (pG (evalWord ((s₂ :: rest₂).getLast (List.cons_ne_nil s₂ rest₂)).2))) := by
                rw [List.getLast_cons (List.cons_ne_nil s₂ rest₂), hw_prod]
                simp only [mul_assoc, i]
        _ = pE (evalSeg ιH s) * pE ((s₂ :: rest₂).map (evalSeg ιH)).prod := by
                rw [hw₂_prod, hseg]
        _ = pE ((s :: s₂ :: rest₂).map (evalSeg ιH)).prod := by
                symm
                rw [List.map_cons, List.prod_cons, map_mul]
  obtain ⟨s₀, rest, hsegs_eq⟩ := List.exists_cons_of_ne_nil hne
  rw [hsegs_eq] at hout h1
  have hno' : ∀ pre post k₁ k₂ u₁ u₂,
      s₀ :: rest = pre ++ (k₁, u₁) :: (k₂, u₂) :: post → pG (evalWord u₁) ∉ H := by
    intro pre post k₁ k₂ u₁ u₂ heq hmem
    exact hno ⟨pre, post, k₁, k₂, u₁, u₂, hsegs_eq.trans heq, hmem⟩
  obtain ⟨w, _, ⟨hw_ne, _⟩, hw_prod⟩ := build_chain s₀ rest hout hno'
  obtain ⟨w', hw'_len, hw'_prod⟩ := reducedWord_mul_left_right φ w hw_ne
    (pG (evalWord u₀)) (pG (evalWord ((s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)).2))
  have hw'_one : w'.prod φ = 1 := by
    rw [hw'_prod, mul_assoc, hw_prod]
    have hcomm0 : pE (ιW (evalWord u₀)) = i (pG (evalWord u₀)) := hp_comm (evalWord u₀)
    rw [← hcomm0, ← map_mul]
    exact h1
  have hnil := ReducedWord.toList_eq_nil_of_mem_of_range φ w'
    (by rw [hw'_one]; exact Subgroup.one_mem i.range)
  rw [hnil] at hw'_len
  exact hw_ne (List.eq_nil_of_length_eq_zero hw'_len.symm)

private lemma reduce_alt_lemma {m : ℕ} {G : Type} [Group G] (H : Subgroup G) {h a : G}
    (hhH : h ∈ H) (haH : a ∈ H) (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a)
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hR : ∀ r ∈ R, (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype) r = 1)
    (hdehn : ∀ l : List ((Fin m ⊕ H) × Bool),
      (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype) (evalWord l) = 1 →
      ∃ L : List (Monoid.Coprod (FreeGroup (Fin m)) H × Monoid.Coprod (FreeGroup (Fin m)) H),
        L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        evalWord l = (L.map fun (u, r) => u * r * u⁻¹).prod) :
    let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
    let i : G →* E := HNNExtension.of
    let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
    let ιH : H →* K :=
      { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one i)
        map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
    let ιW : Monoid.Coprod (FreeGroup (Fin m)) H →* Monoid.Coprod (FreeGroup (Fin m)) K :=
      Monoid.Coprod.map (MonoidHom.id _) ιH
    let pE : Monoid.Coprod (FreeGroup (Fin m)) K →* E :=
      Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
    ∀ (n : ℕ) (u₀ : List ((Fin m ⊕ H) × Bool)) (segs : List (K × List ((Fin m ⊕ H) × Bool))),
      segs.length ≤ n → (∀ s ∈ segs, (s.1 : E) ∉ H.map i) → pE (evalAlt ιH u₀ segs) = 1 →
      ∃ L : List (Monoid.Coprod (FreeGroup (Fin m)) K × Monoid.Coprod (FreeGroup (Fin m)) K),
        L.length ≤ C * phiAlt u₀ segs ∧
        (∀ q ∈ L, q.2 ∈ ιW '' R ∨ q.2⁻¹ ∈ ιW '' R) ∧
        evalAlt ιH u₀ segs = (L.map fun (u, r) => u * r * u⁻¹).prod := by
  classical
  dsimp only
  let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  let ιH : H →* K :=
    { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let WG := Monoid.Coprod (FreeGroup (Fin m)) H
  let WE := Monoid.Coprod (FreeGroup (Fin m)) K
  let ιW : WG →* WE := Monoid.Coprod.map (MonoidHom.id _) ιH
  let pG : WG →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  let pE : WE →* E := Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
  have hp_comm : ∀ w : WG, pE (ιW w) = i (pG w) := by
    intro w
    change (pE.comp ιW) w = (i.comp pG) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inl (FreeGroup.of j)) = i (pG (Monoid.Coprod.inl (FreeGroup.of j)))
      dsimp only [pE, pG]
      rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · ext ⟨x, hx⟩
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inr (ιH ⟨x, hx⟩)) = i (pG (Monoid.Coprod.inr ⟨x, hx⟩))
      rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
      rfl
  let R' : Set WE := ιW '' R
  have hR' : ∀ r ∈ R', pE r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hp_comm, hR r hr, map_one]
  intro n
  induction n with
  | zero =>
    intro u₀ segs hlen _ h1
    have hnil : segs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    rw [hnil] at h1 ⊢
    have hp0 : pG (evalWord u₀) = 1 := by
      apply HNNExtension.of_injective φ
      rw [map_one, ← hp_comm]
      simpa [evalAlt, ιW] using h1
    obtain ⟨L, hLlen, hLR, hLw⟩ := hdehn u₀ hp0
    refine ⟨L.map fun (u, r) => (ιW u, ιW r), ?_, ?_, ?_⟩
    · simpa [phiAlt] using hLlen
    · rintro ⟨u', r'⟩ hq
      obtain ⟨⟨u, r⟩, hmem, hpair⟩ := List.mem_map.mp hq
      obtain ⟨_, hr'⟩ := Prod.mk.inj hpair
      rw [← hr']
      rcases hLR (u, r) hmem with h1 | h2
      · exact Or.inl ⟨r, h1, rfl⟩
      · exact Or.inr ⟨r⁻¹, h2, map_inv ιW r⟩
    · simp only [evalAlt, List.map_nil, List.prod_nil, mul_one]
      change ιW (evalWord u₀) = _
      rw [hLw, map_list_prod]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      rintro ⟨u, r⟩ _
      change ιW (u * r * u⁻¹) = ιW u * ιW r * (ιW u)⁻¹
      rw [map_mul, map_mul, map_inv]
  | succ n ih =>
    intro u₀ segs hlen hout h1
    by_cases hnil : segs = []
    · rw [hnil] at hout h1 ⊢
      exact ih u₀ [] (Nat.zero_le n) hout h1
    obtain ⟨pre, post, k₁, k₂, u₁, u₂, hsegs, hu₁H⟩ :=
      britton_alt_lemma H hhH haH φ X u₀ segs hout hnil h1
    let h₀ : H := ⟨pG (evalWord u₁), hu₁H⟩
    have hp_u₁ : pG (evalWord (u₁ ++ [(Sum.inr h₀, false)])) = 1 := by
      rw [evalWord_append, map_mul]
      have hlast : pG (evalWord [(Sum.inr h₀, false)]) = (pG (evalWord u₁))⁻¹ := by
        rw [evalWord]
        simp only [List.map_singleton, Sum.elim_inr, cond_false, List.prod_singleton]
        rw [map_inv]
        rfl
      rw [hlast, mul_inv_cancel]
    obtain ⟨L₁, hL₁len, hL₁R, hL₁w⟩ := hdehn (u₁ ++ [(Sum.inr h₀, false)]) hp_u₁
    have hu₁_eq : evalWord u₁ =
        (L₁.map fun (u, r) => u * r * u⁻¹).prod * Monoid.Coprod.inr h₀ := by
      rw [evalWord_append] at hL₁w
      have hlast : evalWord (m := m) [(Sum.inr h₀, false)] = (Monoid.Coprod.inr h₀)⁻¹ := by
        simp [evalWord]
      rw [hlast] at hL₁w
      exact mul_inv_eq_iff_eq_mul.mp hL₁w
    let L₁' : List (WE × WE) := L₁.map fun (u, r) => (ιW u, ιW r)
    have hL₁'_prod : ιW (evalWord u₁) =
        (L₁'.map fun (u, r) => u * r * u⁻¹).prod * Monoid.Coprod.inr (ιH h₀) := by
      rw [hu₁_eq, map_mul, map_list_prod]
      apply congrArg₂ (· * ·)
      · congr 1
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        rintro ⟨u, r⟩ _
        change ιW (u * r * u⁻¹) = ιW u * ιW r * (ιW u)⁻¹
        rw [map_mul, map_mul, map_inv]
      · exact Monoid.Coprod.map_apply_inr (MonoidHom.id _) ιH h₀
    have hL₁'_R : ∀ q ∈ L₁', q.2 ∈ R' ∨ q.2⁻¹ ∈ R' := by
      rintro ⟨u', r'⟩ hq
      obtain ⟨⟨u, r⟩, hmem, hpair⟩ := List.mem_map.mp hq
      obtain ⟨_, hr'⟩ := Prod.mk.inj hpair
      rw [← hr']
      rcases hL₁R (u, r) hmem with h1 | h2
      · exact Or.inl ⟨r, h1, rfl⟩
      · exact Or.inr ⟨r⁻¹, h2, map_inv ιW r⟩
    let prefW : WE := ιW (evalWord u₀) * (pre.map (evalSeg ιH)).prod * Monoid.Coprod.inr k₁
    let suffW : WE := Monoid.Coprod.inr k₂ * ιW (evalWord u₂) * (post.map (evalSeg ιH)).prod
    let kNew : K := k₁ * ιH h₀ * k₂
    let wMid : WE := ιW (evalWord u₀) * (pre.map (evalSeg ιH)).prod *
      (Monoid.Coprod.inr kNew * ιW (evalWord u₂) * (post.map (evalSeg ιH)).prod)
    have heval_shift : evalAlt ιH u₀ segs =
        ((L₁'.map fun (u, r) => (prefW * u, r)).map fun (u, r) => u * r * u⁻¹).prod * wMid := by
      have hsplitW : evalAlt ιH u₀ segs = prefW * ιW (evalWord u₁) * suffW := by
        simp only [evalAlt, hsegs, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, evalSeg, prefW, suffW, ιW, mul_assoc]
      have hshift := conj_prod_shift prefW (Monoid.Coprod.inr (ιH h₀) * suffW) L₁'
      have hcomb : prefW * (Monoid.Coprod.inr (ιH h₀) * suffW) = wMid := by
        simp only [prefW, suffW, wMid, kNew, map_mul, mul_assoc]
      have h1_step : evalAlt ιH u₀ segs =
          prefW * (L₁'.map fun (u, r) => u * r * u⁻¹).prod *
            (Monoid.Coprod.inr (ιH h₀) * suffW) := by
        rw [hsplitW, hL₁'_prod]
        simp only [mul_assoc]
      exact h1_step.trans (hshift.trans (congrArg _ hcomb))
    have hp_wMid : pE wMid = 1 := by
      have hp_L₁ : pE ((L₁'.map fun (u, r) => (prefW * u, r)).map
          fun (u, r) => u * r * u⁻¹).prod = 1 := by
        rw [map_list_prod, List.map_map, List.map_map]
        apply List.prod_eq_one
        intro x hx
        obtain ⟨⟨u₀', r₀'⟩, hmem₀, hx_eq⟩ := List.mem_map.mp hx
        rw [← hx_eq]
        have hr1 : pE r₀' = 1 := by
          rcases hL₁'_R (u₀', r₀') hmem₀ with h1' | h2'
          · exact hR' r₀' h1'
          · exact inv_eq_one.mp (by rw [← map_inv]; exact hR' r₀'⁻¹ h2')
        change pE ((prefW * u₀') * r₀' * (prefW * u₀')⁻¹) = 1
        rw [map_mul, map_mul, map_inv, hr1, mul_one, mul_inv_cancel]
      have h := congrArg pE heval_shift
      rw [h1, map_mul, hp_L₁, one_mul] at h
      exact h.symm
    have finish_with : ∀ (u₀' : List ((Fin m ⊕ H) × Bool))
        (segs' : List (K × List ((Fin m ⊕ H) × Bool))),
        segs'.length ≤ n → (∀ s ∈ segs', (s.1 : E) ∉ H.map i) →
        evalAlt ιH u₀' segs' = wMid →
        phiAlt u₀' segs' + (u₁.length + 1) = phiAlt u₀ segs →
        ∃ L : List (WE × WE), L.length ≤ C * phiAlt u₀ segs ∧
          (∀ q ∈ L, q.2 ∈ R' ∨ q.2⁻¹ ∈ R') ∧
          evalAlt ιH u₀ segs = (L.map fun (u, r) => u * r * u⁻¹).prod := by
      intro u₀' segs' hlen' hout' heq' hphi'
      have hp_new : pE (evalAlt ιH u₀' segs') = 1 := by rw [heq']; exact hp_wMid
      obtain ⟨L₂, hL₂len, hL₂R, hL₂w⟩ := ih u₀' segs' hlen' hout' hp_new
      refine ⟨(L₁'.map fun (u, r) => (prefW * u, r)) ++ L₂, ?_, ?_, ?_⟩
      · have hL₁len' : L₁'.length ≤ C * (u₁.length + 1) := by
          simpa [L₁'] using hL₁len
        rw [List.length_append, List.length_map]
        have hmul : C * (u₁.length + 1) + C * phiAlt u₀' segs' = C * phiAlt u₀ segs := by
          rw [← Nat.mul_add, Nat.add_comm, hphi']
        omega
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · obtain ⟨⟨u, r⟩, hmem, hq_eq⟩ := List.mem_map.mp hq1
          rw [← hq_eq]
          exact hL₁'_R (u, r) hmem
        · exact hL₂R q hq2
      · rw [List.map_append, List.prod_append, ← hL₂w, heq', ← heval_shift]
    by_cases hkNew : (kNew : E) ∈ H.map i
    · obtain ⟨h₁, hh₁, hkNew_eq⟩ := hkNew
      have hkNew_sub : ιH ⟨h₁, hh₁⟩ = kNew := Subtype.ext hkNew_eq
      rcases List.eq_nil_or_concat pre with hpre | ⟨pre', sPrev, hpre⟩
      · let u₀' := u₀ ++ [(Sum.inr ⟨h₁, hh₁⟩, true)] ++ u₂
        refine finish_with u₀' post ?_ ?_ ?_ ?_
        · rw [hsegs, hpre] at hlen; simp at hlen ⊢; omega
        · intro s hs; exact hout s (by rw [hsegs, hpre]; simp [hs])
        · simp only [evalAlt, wMid, hpre, u₀', evalWord_append, map_mul, List.map_nil,
            List.prod_nil, mul_one, ιW]
          have h1' : ιW (evalWord [(Sum.inr ⟨h₁, hh₁⟩, true)]) = Monoid.Coprod.inr kNew := by
            rw [evalWord]
            simp only [List.map_singleton, Sum.elim_inr, cond_true, List.prod_singleton]
            exact (Monoid.Coprod.map_apply_inr (MonoidHom.id _) ιH ⟨h₁, hh₁⟩).trans
              (congrArg Monoid.Coprod.inr hkNew_sub)
          change ιW (evalWord u₀) * ιW (evalWord [(Sum.inr ⟨h₁, hh₁⟩, true)]) *
              ιW (evalWord u₂) * (post.map (evalSeg ιH)).prod = _
          rw [h1']
          simp only [ιW, mul_assoc]
        · simp only [phiAlt, hsegs, hpre, u₀', List.length_append, List.length_singleton,
            List.nil_append, List.map_cons, List.sum_cons]
          dsimp only [K, i, E]
          omega
      · have hpre_app : pre = pre' ++ [sPrev] := by
          simpa [List.concat_eq_append] using hpre
        let sMerged := (sPrev.1, sPrev.2 ++ [(Sum.inr ⟨h₁, hh₁⟩, true)] ++ u₂)
        let segs' := pre' ++ [sMerged] ++ post
        refine finish_with u₀ segs' ?_ ?_ ?_ ?_
        · rw [hsegs, hpre_app] at hlen; simp [segs'] at hlen ⊢; omega
        · intro s hs
          simp only [segs', List.mem_append, List.mem_singleton] at hs
          rcases hs with (hs1 | hs_eq) | hs2
          · exact hout s (by rw [hsegs, hpre_app]; simp [hs1])
          · rw [hs_eq]; exact hout sPrev (by rw [hsegs, hpre_app]; simp)
          · exact hout s (by rw [hsegs, hpre_app]; simp [hs2])
        · simp only [evalAlt, wMid, hpre_app, segs', List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton, evalSeg, sMerged, evalWord_append, map_mul,
            ιW]
          have h1' : ιW (evalWord [(Sum.inr ⟨h₁, hh₁⟩, true)]) = Monoid.Coprod.inr kNew := by
            rw [evalWord]
            simp only [List.map_singleton, Sum.elim_inr, cond_true, List.prod_singleton]
            exact (Monoid.Coprod.map_apply_inr (MonoidHom.id _) ιH ⟨h₁, hh₁⟩).trans
              (congrArg Monoid.Coprod.inr hkNew_sub)
          change _ * (_ * (_ * (ιW (evalWord sPrev.2) *
              ιW (evalWord [(Sum.inr ⟨h₁, hh₁⟩, true)]) * ιW (evalWord u₂))) * _) = _
          rw [h1']
          simp only [ιW, mul_assoc]
        · simp only [phiAlt, hsegs, hpre_app, segs', sMerged, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.length_append,
            List.length_singleton]
          dsimp only [K, i, E]
          omega
    · let segs' := pre ++ (kNew, u₂) :: post
      refine finish_with u₀ segs' ?_ ?_ ?_ ?_
      · rw [hsegs] at hlen; simp [segs'] at hlen ⊢; omega
      · intro s hs
        simp only [segs', List.mem_append, List.mem_cons] at hs
        rcases hs with hs1 | hs_eq | hs2
        · exact hout s (by rw [hsegs]; simp [hs1])
        · rw [hs_eq]; exact hkNew
        · exact hout s (by rw [hsegs]; simp [hs2])
      · simp only [evalAlt, wMid, segs', List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, evalSeg, ιW, mul_assoc]
      · simp only [phiAlt, hsegs, segs', List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        dsimp only [K, i, E]
        omega

private lemma surj_coprod_hnn {m : ℕ} {G : Type} [Group G] (H : Subgroup G) {h a : G}
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a) (X : Fin m → G)
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) :
    Function.Surjective
      (Monoid.Coprod.lift (FreeGroup.lift ((HNNExtension.of (φ := φ)) ∘ X))
        (H.map (HNNExtension.of (φ := φ)) ⊔ Subgroup.zpowers HNNExtension.t).subtype) := by
  intro e
  let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  let ιH : H →* K :=
    { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let ιW := Monoid.Coprod.map (MonoidHom.id (FreeGroup (Fin m))) ιH
  let pG := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  let pE := Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
  have hp_comm : ∀ w, pE (ιW w) = i (pG w) := by
    intro w
    change (pE.comp ιW) w = (i.comp pG) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inl (FreeGroup.of j)) = i (pG (Monoid.Coprod.inl (FreeGroup.of j)))
      dsimp only [pE, pG]
      rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · ext ⟨x, hx⟩
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inr (ιH ⟨x, hx⟩)) = i (pG (Monoid.Coprod.inr ⟨x, hx⟩))
      rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
      rfl
  change e ∈ pE.range
  induction e using HNNExtension.induction_on with
  | of g =>
    obtain ⟨w, hw⟩ := hsurj g
    exact ⟨ιW w, by rw [hp_comm, hw]⟩
  | t =>
    exact ⟨Monoid.Coprod.inr ⟨HNNExtension.t, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩,
      by simp [pE]⟩
  | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  | inv _ hx => exact Subgroup.inv_mem _ hx

private def RHDef (G : Type) [Group G] (H : Subgroup G) : Prop :=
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

private lemma rh_parabolic_hnn {G : Type} [Group G] (H : Subgroup G) (h a : G)
    (hRH : RHDef G H) (hhH : h ∈ H) (haH : a ∈ H)
    (φ : Subgroup.zpowers h ≃* Subgroup.zpowers a) :
    RHDef (HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ)
      (H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t) := by
  classical
  obtain ⟨m, X, R, C, hsurj, hfin, hR, hdehn⟩ := hRH
  let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
  let i : G →* E := HNNExtension.of
  let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
  let ιH : H →* K :=
    { toFun := fun x => ⟨i x.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1) }
  let ιW := Monoid.Coprod.map (MonoidHom.id (FreeGroup (Fin m))) ιH
  let pG := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  let pE := Monoid.Coprod.lift (FreeGroup.lift (i ∘ X)) K.subtype
  have hp_comm : ∀ w, pE (ιW w) = i (pG w) := by
    intro w
    change (pE.comp ιW) w = (i.comp pG) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inl (FreeGroup.of j)) = i (pG (Monoid.Coprod.inl (FreeGroup.of j)))
      dsimp only [pE, pG]
      rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · ext ⟨x, hx⟩
      simp only [MonoidHom.comp_apply]
      change pE (Monoid.Coprod.inr (ιH ⟨x, hx⟩)) = i (pG (Monoid.Coprod.inr ⟨x, hx⟩))
      rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
      rfl
  have hR' : ∀ r ∈ ιW '' R, pE r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hp_comm, hR r hr, map_one]
  refine ⟨m, i ∘ X, ιW '' R, C, surj_coprod_hnn H φ X hsurj, hfin.image ιW, hR', ?_⟩
  intro l
  dsimp only
  intro hw
  obtain ⟨u₀, segs, hout, heval, hphi⟩ := split_list_alt H φ l
  have hw' : pE (evalAlt ιH u₀ segs) = 1 := by
    rw [heval]
    exact hw
  obtain ⟨L, hLlen, hLR, hLw⟩ :=
    reduce_alt_lemma H hhH haH φ X R C hR hdehn segs.length u₀ segs le_rfl hout hw'
  refine ⟨L, ?_, hLR, ?_⟩
  · rw [← hphi]
    exact hLlen
  · exact heval.symm.trans hLw

end RHProof

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1.H1 := by
  intro G instG H h a _ hRH hSuit hhH haH _ _ φ
  exact ⟨OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H1.rh_parabolic_hnn H h a hRH hhH haH φ,
    OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H1.suit_parabolic_hnn H h a hSuit hhH haH φ⟩
