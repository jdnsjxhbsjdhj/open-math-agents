import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1
import Mathlib

/-! Split the relative filling argument into the generator change,
quasigeodesicity, the piece bound, and the local shortening step. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open Monoid.Coprod

private def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

private def word {W A : Type} [Group W] (letter : A → W) (l : List (A × Bool)) : W :=
  (l.map fun (s, b) => cond b (letter s) (letter s)⁻¹).prod

private def area {W G A : Type} [Group W] [Group G] (p : W →* G) (letter : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word letter l) = 1 →
      ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        word letter l = (L.map fun (u, r) => u * r * u⁻¹).prod

private abbrev W (m : ℕ) {G : Type} [Group G] (H : Subgroup G) :=
  Monoid.Coprod (FreeGroup (Fin m)) H

private def baseLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (s : Fin m ⊕ H) : W m H :=
  s.elim (fun i => inl (FreeGroup.of i)) inr
private abbrev W₂ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x : G) :=
  Monoid.Coprod (W m H) (Subgroup.zpowers x)

private abbrev W₃ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  Monoid.Coprod (W₂ m H x) (Subgroup.zpowers y)

private def tripleLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (s : ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y) : W₃ m H x y :=
  s.elim (fun z => inl (z.elim (fun a => inl (baseLetter m H a)) inr)) inr

private def RH₃ {G : Type} [Group G] (H : Subgroup G) (x y : G) : Prop :=
  ∃ (m : ℕ) (X : Fin m → G),
    area (lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
      (Subgroup.zpowers y).subtype) (tripleLetter m H x y)

private theorem move_area {U V G A B : Type} [Group U] [Group V] [Group G]
    {p : U →* G} {q : V →* G} {a : A → U} {b : B → V}
    (f : V →* U) (e : A → B) (hp : p.comp f = q)
    (he : ∀ i, f (b (e i)) = a i) (h : area q b) : area p a := by
  obtain ⟨R, C, hsurj, hfin, hrel, hfill⟩ := h
  have hcomm (v : V) : p (f v) = q v := DFunLike.congr_fun hp v
  refine ⟨f '' R, C, ?_, hfin.image _, ?_, ?_⟩
  · intro g
    obtain ⟨v, rfl⟩ := hsurj g
    exact ⟨f v, hcomm v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hcomm v).trans (hrel v hv)
  · intro l hl
    let l' := l.map fun z => (e z.1, z.2)
    have hw : f (word b l') = word a l := by
      dsimp [word, l']
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨i, sign⟩ _
      cases sign <;> simp [he]
    obtain ⟨L, hL, hmem, hprod⟩ := hfill l' (by rw [← hcomm, hw, hl])
    refine ⟨L.map (fun z => (f z.1, f z.2)), by simpa [l'] using hL, ?_, ?_⟩
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      rcases hmem r hr with h₁ | h₂
      · exact Or.inl ⟨r.2, h₁, rfl⟩
      · exact Or.inr ⟨r.2⁻¹, h₂, map_inv f r.2⟩
    · rw [← hw, hprod, map_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, map_mul, map_inv]

private def tailWord {G : Type} [Group G] (x y : G) (n : ℕ) : G :=
  ((List.range n).map fun j => x ^ (n + j) * y ^ (n + j)).prod

private abbrev kernelFor {G : Type} [Group G] (t x y : G) (n : ℕ) : Subgroup G :=
  Subgroup.normalClosure {t * tailWord x y n}

private abbrev fillingMap {G : Type} [Group G] (t x y : G) (n : ℕ) :
    G →* (G ⧸ kernelFor t x y n) :=
  QuotientGroup.mk' _

private def CyclicDisjoint {G : Type} [Group G] (x y : G) : Prop :=
  ∀ u ∈ Subgroup.zpowers x, u ∈ Subgroup.zpowers y → u = 1

private def TailDistinct {G : Type} [Group G] (x : G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    (x ^ (n + i) = x ^ (n + j) → i = j) ∧ x ^ (n + i) ≠ (x ^ (n + j))⁻¹

private def CleanTail {G : Type} [Group G] (x y : G) (F : Set G) (n : ℕ) : Prop :=
  (∀ j < n, x ^ (n + j) ∉ F ∧ y ^ (n + j) ∉ F) ∧
    0 < n ∧ TailDistinct x n ∧ TailDistinct y n


private abbrev Letters (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y

private abbrev SignedWord (A : Type) := List (A × Bool)

private def presentation {m : ℕ} {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (X : Fin m → G) : W₃ m H x y →* G :=
  lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
    (Subgroup.zpowers y).subtype

private def invWord {A : Type} (w : SignedWord A) : SignedWord A :=
  w.reverse.map fun a => (a.1, !a.2)

private def cyclicWords {A : Type} (r : SignedWord A) : Set (SignedWord A) :=
  {s | ∃ u v, (u ++ v = r ∨ u ++ v = invWord r) ∧ s = v ++ u}

private def RelativeQuasigeodesic {G A : Type} [Group G] (eval : SignedWord A → G)
    (r : SignedWord A) : Prop :=
  ∀ s ∈ cyclicWords r,
    ∀ u v w q, s = u ++ v ++ w → eval v = eval q → v.length ≤ 3 * (q.length + 2)

private def SmallPieces {G A : Type} [Group G] (eval : SignedWord A → G)
    (k ε : ℕ) (r : SignedWord A) : Prop :=
  ∀ s ∈ cyclicWords r, ∀ s' ∈ cyclicWords r,
    ∀ u v u' v' a b, s = u ++ v → s' = u' ++ v' →
      a.length ≤ ε → b.length ≤ ε →
      eval u' = eval a * eval u * eval b →
      eval a * eval s * (eval a)⁻¹ ≠ eval s' →
      (k + 1) * max u.length u'.length < s.length

/-- Relative small cancellation with quasigeodesic constants one third and two.
The overlap ratio is the reciprocal of k plus one. -/
private def SmallCancellation {G A : Type} [Group G] (eval : SignedWord A → G)
    (k ε ρ : ℕ) (r : SignedWord A) : Prop :=
  (∀ s ∈ cyclicWords r, ρ ≤ s.length) ∧ RelativeQuasigeodesic eval r ∧
    SmallPieces eval k ε r

private theorem cyclicWords_length {A : Type} {r s : SignedWord A}
    (hs : s ∈ cyclicWords r) : s.length = r.length := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · rw [← hr, List.length_append, List.length_append, Nat.add_comm]
  · have he := congrArg List.length hr
    simp [invWord] at he
    simpa [List.length_append, Nat.add_comm] using he

private def tailRelator {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) : SignedWord (Letters m H x y) :=
  (Sum.inl (Sum.inl (Sum.inl j)), true) ::
    ((List.range n).flatMap fun i =>
      [(Sum.inl (Sum.inr ⟨x ^ (n + i),
        (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _⟩), true),
       (Sum.inr ⟨y ^ (n + i),
        (Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) _⟩, true)])

private theorem tailRelator_length {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) :
    (tailRelator H x y j n).length = 2 * n + 1 := by
  simp [tailRelator, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

private theorem CleanTail.shrink {G : Type} [Group G] {x y : G} {F F' : Set G} {n : ℕ}
    (h : CleanTail x y F' n) (hs : F ⊆ F') : CleanTail x y F n :=
  ⟨fun j hj => ⟨fun hx => (h.1 j hj).1 (hs hx), fun hy => (h.1 j hj).2 (hs hy)⟩, h.2⟩

private theorem tail_eval {G : Type} [Group G] {m : ℕ} (H : Subgroup G) (x y : G)
    (X : Fin m → G) (j : Fin m) (n : ℕ) :
    presentation H x y X (word (tripleLetter m H x y) (tailRelator H x y j n)) =
      X j * tailWord x y n := by
  simp only [tailRelator, word, tailWord, List.map_cons, List.prod_cons, cond_true,
    map_mul, tripleLetter, Sum.elim_inl, baseLetter, presentation, lift_apply_inl,
    FreeGroup.lift_apply_of, map_list_prod]
  congr 1
  generalize List.range n = l
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_map] at ih
      simp [ih, mul_assoc]

private def conjugateProduct {W : Type} [Group W] (L : List (W × W)) : W :=
  (L.map fun (u, r) => u * r * u⁻¹).prod

private def UsesRelators {W : Type} [Group W] (R : Set W) (L : List (W × W)) : Prop :=
  ∀ z ∈ L, z.2 ∈ R ∨ z.2⁻¹ ∈ R

/-- A local area estimate for one shortening step. A word which is already
trivial in the base group may instead be filled using the old relators. -/
private def Shortening {W G K A : Type} [Group W] [Group G] [Group K]
    (p : W →* G) (η : G →* K) (a : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), R.Finite ∧ (∀ r ∈ R, η (p r) = 1) ∧
    ∀ l : SignedWord A, η (p (word a l)) = 1 →
      (p (word a l) = 1 →
        ∃ L : List (W × W), L.length ≤ C * l.length ∧ UsesRelators R L ∧
          word a l = conjugateProduct L) ∧
      (p (word a l) ≠ 1 →
        1 < l.length ∧ ∃ (l' : SignedWord A) (L : List (W × W)) (c : W),
          l'.length < l.length ∧ η (p (word a l')) = 1 ∧
          L.length + C * l'.length ≤ C * l.length ∧ UsesRelators R L ∧
          word a l = conjugateProduct L * (c * word a l' * c⁻¹))

private theorem conjugateProduct_conj {U : Type} [Group U] (z : U) (L : List (U × U)) :
    conjugateProduct (L.map fun (u, r) => (z * u, r)) = z * conjugateProduct L * z⁻¹ := by
  induction L with
  | nil => simp [conjugateProduct]
  | cons head L ih =>
    rcases head with ⟨u, r⟩
    rw [List.map_cons]
    change (z * u * r * (z * u)⁻¹) * conjugateProduct (L.map fun (u, r) => (z * u, r)) =
      z * ((u * r * u⁻¹) * conjugateProduct L) * z⁻¹
    rw [ih]
    group

private theorem area_of_shortening {W G K A : Type} [Group W] [Group G] [Group K]
    {p : W →* G} {η : G →* K} {a : A → W}
    (hsurj : Function.Surjective (η.comp p)) (h : Shortening p η a) :
    (∀ i, η (p (a i)) = 1 → p (a i) = 1) ∧ area (η.comp p) a := by
  classical
  obtain ⟨R, C, hfin, hrel, hshort⟩ := h
  constructor
  · intro i hi
    by_contra hne
    have hs := (hshort [(i, true)] (by simpa [word] using hi)).2
    have hn : p (word a [(i, true)]) ≠ 1 := by simpa [word] using hne
    have := (hs hn).1
    simp at this
  · refine ⟨R, C, hsurj, hfin, hrel, ?_⟩
    intro l hl
    induction l using (measure List.length).wf.induction with
    | h l ih =>
      have hs := hshort l hl
      by_cases he : p (word a l) = 1
      · exact hs.1 he
      · obtain ⟨_, l', L, c, hlt, hnull, hlen, hmem, heq⟩ := hs.2 he
        obtain ⟨M, hM, hm, he'⟩ := ih l' hlt hnull
        let M' := M.map fun (u, r) => (c * u, r)
        refine ⟨L ++ M', ?_, ?_, ?_⟩
        · simp only [M', List.length_append, List.length_map]
          omega
        · intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hmem z hz
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
            exact hm v hv
        · have hprod : conjugateProduct (L ++ M') =
              conjugateProduct L * conjugateProduct M' := by
            simp [conjugateProduct, List.map_append, List.prod_append]
          change word a l = conjugateProduct (L ++ M')
          change word a l' = conjugateProduct M at he'
          rw [heq, he', hprod, conjugateProduct_conj]

private def ShorteningFor {W G A : Type} [Group W] [Group G] (p : W →* G)
    (a : A → W) (z : G) : Prop :=
  Shortening p (QuotientGroup.mk' (Subgroup.normalClosure {z})) a

private theorem area_quotient_peripherals {G K : Type} [Group G] [Group K]
    (η : G →* K) (H : Subgroup G) (x y : G) {m : ℕ} (X : Fin m → G)
    (h : area (η.comp (presentation H x y X)) (tripleLetter m H x y)) :
    RH₃ (H.map η) (η x) (η y) := by
  classical
  let X' := η ∘ X
  let p := presentation H x y X
  let p' := presentation (H.map η) (η x) (η y) X'
  let hmap := η.subgroupMap H
  let xmap' : Subgroup.zpowers x →* Subgroup.zpowers (η x) :=
    (η.comp (Subgroup.zpowers x).subtype).codRestrict (Subgroup.zpowers (η x)) fun g => by
      obtain ⟨k, hk⟩ := g.property
      exact ⟨k, by simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_zpow] using congrArg η hk⟩
  let ymap' : Subgroup.zpowers y →* Subgroup.zpowers (η y) :=
    (η.comp (Subgroup.zpowers y).subtype).codRestrict (Subgroup.zpowers (η y)) fun g => by
      obtain ⟨k, hk⟩ := g.property
      exact ⟨k, by simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_zpow] using congrArg η hk⟩
  let f := Monoid.Coprod.map (Monoid.Coprod.map (Monoid.Coprod.map (.id (FreeGroup (Fin m))) hmap) xmap') ymap'
  have hcomm : p'.comp f = η.comp p := by
    apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply Monoid.Coprod.hom_ext
        · apply FreeGroup.ext_hom
          intro i
          simp [p', f, p, X', presentation]
        · ext i
          simp [p', f, p, presentation, hmap]
      · ext i
        simp [p', f, p, presentation, xmap']
    · ext i
      simp [p', f, p, presentation, ymap']
  have hxmap : Function.Surjective xmap' := by
    intro g
    obtain ⟨k, hk⟩ := g.property
    exact ⟨⟨x ^ k, Subgroup.zpow_mem_zpowers x k⟩, Subtype.ext (by simpa [xmap'] using hk)⟩
  have hymap : Function.Surjective ymap' := by
    intro g
    obtain ⟨k, hk⟩ := g.property
    exact ⟨⟨y ^ k, Subgroup.zpow_mem_zpowers y k⟩, Subtype.ext (by simpa [ymap'] using hk)⟩
  have hhmap : Function.Surjective hmap := by
    intro g
    obtain ⟨v, hv, he⟩ := g.property
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  let e : Letters m (H.map η) (η x) (η y) → Letters m H x y :=
    Sum.map (Sum.map (Sum.map id (fun g => Classical.choose (hhmap g)))
      (fun g => Classical.choose (hxmap g))) (fun g => Classical.choose (hymap g))
  refine ⟨m, X', move_area f e hcomm ?_ h⟩
  have eh := fun g => Classical.choose_spec (hhmap g)
  have ex := fun g => Classical.choose_spec (hxmap g)
  have ey := fun g => Classical.choose_spec (hymap g)
  rintro (((i | i) | i) | i) <;> simp [e, f, tripleLetter, baseLetter, eh, ex, ey]

/-- Add a specified element to the finite set of ordinary generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y t : G), RH₃ H x y →
    ∃ (m : ℕ) (X : Fin m → G) (j : Fin m),
      X j = t ∧ area (presentation H x y X) (tripleLetter m H x y)

/-- Osin 2010, Lemma 7.1. Alternating long peripheral powers give
quasigeodesic subpaths of every cyclic shift and its inverse. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G)
    (j : Fin m), TF G → x ≠ 1 → y ≠ 1 → CyclicDisjoint x y →
    area (presentation H x y X) (tripleLetter m H x y) →
    ∃ (F : Set G), F.Finite ∧ ∀ n, CleanTail x y F n →
      RelativeQuasigeodesic (fun w => presentation H x y X (word (tripleLetter m H x y) w))
        (tailRelator H x y j n)

/-- Osin 2010, Theorem 7.5. Long overlaps of cyclic shifts are
equivalent under conjugation, so all pieces have small relative length. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G)
    (j : Fin m), TF G → x ≠ 1 → y ≠ 1 → CyclicDisjoint x y →
    area (presentation H x y X) (tripleLetter m H x y) →
    ∀ k ε : ℕ, ∃ (N : ℕ) (F : Set G), F.Finite ∧ ∀ n ≥ N, CleanTail x y F n →
      SmallPieces (fun w => presentation H x y X (word (tripleLetter m H x y) w))
        k ε (tailRelator H x y j n)

/-- Local shortening in the proof of Osin 2010, Lemma 5.1.
A contiguity subdiagram supplies the shortening step and its area estimate. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G),
    let p := presentation H x y X
    let a := tripleLetter m H x y
    area p a →
    ∃ k ε ρ : ℕ, ∀ r : SignedWord (Letters m H x y),
      SmallCancellation (fun w => p (word a w)) k ε ρ r →
      ShorteningFor p a (p (word a r))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1.H3 := by
  intro h₁ h₂ h₃ h₄ G inst H t x y _ ht hx hy hr hd
  obtain ⟨m, X, j, hj, ha⟩ := h₁ G H x y t hr
  obtain ⟨k, ε, ρ, hc⟩ := h₄ G H x y m X ha
  obtain ⟨F, hF, hgeo⟩ := h₂ G H x y m X j ht hx hy hd ha
  obtain ⟨N, E, hE, hpieces⟩ := h₃ G H x y m X j ht hx hy hd ha k ε
  refine ⟨max ρ N, F ∪ E, hF.union hE, fun n hn hnclean => ?_⟩
  let η := fillingMap t x y n
  have hsmall : SmallCancellation
      (fun w => presentation H x y X (word (tripleLetter m H x y) w)) k ε ρ (tailRelator H x y j n) := by
    refine ⟨?_, hgeo n (CleanTail.shrink hnclean Set.subset_union_left),
      hpieces n ((le_max_right _ _).trans hn) (CleanTail.shrink hnclean Set.subset_union_right)⟩
    intro r hr
    rw [cyclicWords_length hr, tailRelator_length]
    have := (le_max_left ρ N).trans hn
    omega
  have hresult := hc (tailRelator H x y j n) hsmall
  rw [tail_eval, hj] at hresult
  have hsurj : Function.Surjective (η.comp (presentation H x y X)) :=
    QuotientGroup.mk_surjective.comp ha.choose_spec.choose_spec.1
  obtain ⟨hkern, harea⟩ := area_of_shortening hsurj hresult
  refine ⟨?_, ?_, ?_, area_quotient_peripherals η H x y X harea⟩
  · intro a ha b hb hab
    have hab' : η a = η b := hab
    have hh : η (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab', mul_inv_cancel]
    have hc := hkern (Sum.inl (Sum.inl (Sum.inr ⟨a * b⁻¹, H.mul_mem ha (H.inv_mem hb)⟩)))
    exact mul_inv_eq_one.mp (hc hh)
  · exact fun he => hx (hkern (Sum.inl (Sum.inr ⟨x, Subgroup.mem_zpowers x⟩)) he)
  · exact fun he => hy (hkern (Sum.inr ⟨y, Subgroup.mem_zpowers y⟩) he)

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
