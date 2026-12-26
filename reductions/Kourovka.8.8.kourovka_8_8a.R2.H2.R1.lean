import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2
import Mathlib

/-!
Sub-reduction of `Kourovka.8.8.kourovka_8_8a.R2.H2` via Osin (2010)

Following D. Osin (Small cancellations over relatively hyperbolic groups and embedding theorems,
Annals of Mathematics 172 (2010), 1-39), we construct an infinite 2-generated torsion-free group
with exactly two conjugacy classes as the direct limit `G = FreeGroup (Fin 2) ⧸ (⨆ k, N k)` of
quotients `(Q_k, H_k)` equipped with a peripheral subgroup `H_k` containing the fixed generator
`a = mk (of 0)`, reducing `H2` to four modular theorems:
1. `H1`: Parabolic HNN combination preserving relative hyperbolicity and suitability.
2. `H2`: Loxodromic primitive root theorem in finitely generated torsion-free relatively
   hyperbolic groups.
3. `H3`: Loxodromic HNN combination (Dahmani-Osin) gluing a maximal cyclic loxodromic subgroup
   into the peripheral subgroup.
4. `H4`: Osin small cancellation quotient (Osin 2010, Theorem 2.4).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1

open HNNExtension HNNExtension.NormalWord

private abbrev F2 := FreeGroup (Fin 2)
private abbrev a0 : F2 := FreeGroup.of 0
private abbrev b0 : F2 := FreeGroup.of 1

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

private def Suit (G : Type) [Group G] (H P : Subgroup G) : Prop :=
  let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
    (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
  ∃ x ∈ P, ∃ y ∈ P,
    (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
    ∀ u, E x u → E y u → u = 1

/- Helper lemmas: torsion-freeness of HNN extensions -/

private theorem hnn_pinch {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (j : ℤˣ) (g : G) (hg : g ∈ toSubgroup A B j) :
    ∃ k : G, (HNNExtension.t ^ (j : ℤ) : HNNExtension G A B φ) *
      HNNExtension.of g * HNNExtension.t ^ ((-j : ℤˣ) : ℤ) = HNNExtension.of k := by
  rcases Int.units_eq_one_or j with rfl | rfl
  · exact ⟨φ ⟨g, hg⟩, by simpa using (equiv_eq_conj (φ := φ) ⟨g, hg⟩).symm⟩
  · exact ⟨φ.symm ⟨g, hg⟩, by simpa using (equiv_symm_eq_conj (φ := φ) ⟨g, hg⟩).symm⟩

private theorem torsion_free_hnn (G : Type) [Group G] (A B : Subgroup G)
    (φ : A ≃* B) (hG : TF G) : TF (HNNExtension G A B φ) := by
  classical
  let E := HNNExtension G A B φ
  let i : G →* E := HNNExtension.of
  let T : E := HNNExtension.t
  let letter (p : ℤˣ × G) := T ^ (p.1 : ℤ) * i p.2
  let eval (l : List (ℤˣ × G)) := (l.map letter).prod
  have happ (l₁ l₂ : List (ℤˣ × G)) : eval (l₁ ++ l₂) = eval l₁ * eval l₂ := by
    simp [eval, List.prod_append]
  have move_head (w : ReducedWord G A B) :
      ∃ w' : ReducedWord G A B, w'.toList.length = w.toList.length ∧
        (w'.head = 1 ∨ w'.toList = []) ∧ IsConj (w.prod φ) (w'.prod φ) := by
    rcases List.eq_nil_or_concat w.toList with he | ⟨l, x, he⟩
    · exact ⟨w, rfl, Or.inr he, IsConj.refl _⟩
    rw [List.concat_eq_append] at he
    let y : ℤˣ × G := (x.1, x.2 * w.head)
    have hc := List.isChain_append.mp (he ▸ w.chain)
    have hnew : (l ++ [y]).IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      refine hc.1.append (by simp) (fun q hq p hp => ?_)
      obtain rfl : y = p := by simpa using hp
      exact hc.2.2 q hq x (by simp)
    refine ⟨⟨1, l ++ [y], hnew⟩, by rw [he]; simp, Or.inl rfl, ?_⟩
    refine isConj_iff.mpr ⟨(i w.head)⁻¹, ?_⟩
    change (i w.head)⁻¹ * (i w.head * eval w.toList) * ((i w.head)⁻¹)⁻¹ =
      i 1 * eval (l ++ [y])
    rw [he, happ, happ, inv_inv]
    simp [eval, letter, y, mul_assoc]
  intro g n hn hg
  let P (k : ℕ) := ∃ w : ReducedWord G A B, w.toList.length = k ∧ IsConj g (w.prod φ)
  have hP : ∃ k, P k := by
    obtain ⟨d⟩ := TransversalPair.nonempty G A B
    let w := NormalWord.equiv φ d g
    exact ⟨w.toList.length, w.toReducedWord, rfl,
      (NormalWord.equiv φ d).symm_apply_apply g ▸ IsConj.refl _⟩
  obtain ⟨w₀, hl₀, hc₀⟩ := Nat.find_spec hP
  obtain ⟨w, hlw, hheadw, hshift⟩ := move_head w₀
  have hlen := hlw.trans hl₀
  have hconj := hc₀.trans hshift
  have hw : (w.prod φ) ^ n = 1 := by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    rw [← hu, conj_pow, hg, mul_one, mul_inv_cancel]
  suffices h : w.prod φ = 1 by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
    simpa [h] using hu.symm
  by_cases hempty : w.toList = []
  · have hw' : i (w.head ^ n) = 1 := by
      simpa [ReducedWord.prod, hempty, ← map_pow] using hw
    have hg' : w.head ^ n = 1 := HNNExtension.of_injective φ (hw'.trans (map_one i).symm)
    simp [ReducedWord.prod, hempty, hG _ _ hn hg']
  have hheadone := hheadw.resolve_right hempty
  have hboundary :
      ∀ x ∈ w.toList.getLast?, ∀ y ∈ w.toList.head?, x.2 ∈ toSubgroup A B x.1 → x.1 = y.1 := by
    intro x hx y hy hxG
    by_contra hxy
    obtain ⟨y', l, hl⟩ := List.exists_cons_of_ne_nil hempty
    have hyy : y' = y := by simpa [hl] using hy
    subst y'
    rcases List.eq_nil_or_concat l with rfl | ⟨m, x', rfl⟩
    · exact hxy (congrArg Prod.fst (by simpa [hl] using hx : y = x)).symm
    have hlist' : w.toList = (y :: m) ++ [x'] := by
      simpa [List.concat_eq_append] using hl
    have hxx : x' = x := by
      rw [hlist', List.getLast?_append] at hx
      simpa using hx
    subst x'
    have hlist : w.toList = y :: (m ++ [x]) := hlist'
    have hj : y.1 = -x.1 := by
      rcases Int.units_eq_one_or x.1 with hx1 | hx1 <;>
        rcases Int.units_eq_one_or y.1 with hy1 | hy1 <;>
        simp_all
    obtain ⟨z, hz⟩ := hnn_pinch φ x.1 x.2 hxG
    have hz' : T ^ (x.1 : ℤ) * i x.2 * T ^ (y.1 : ℤ) = i z := by
      rw [hj]
      exact hz
    have hm : m.IsChain (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
      (List.isChain_append.mp (hlist ▸ w.chain).tail).1
    let w' : ReducedWord G A B := ⟨z * y.2, m, hm⟩
    have hshort : IsConj (w.prod φ) (w'.prod φ) := by
      apply isConj_iff.mpr
      let v := i z * (T ^ (y.1 : ℤ))⁻¹
      refine ⟨v, ?_⟩
      change v * (i w.head * eval w.toList) * v⁻¹ = i (z * y.2) * eval m
      rw [hlist, hheadone, map_one, one_mul]
      have hev : eval (y :: (m ++ [x])) =
          (T ^ (y.1 : ℤ) * i y.2) * (eval m * (T ^ (x.1 : ℤ) * i x.2)) := by
        change eval ([y] ++ (m ++ [x])) = _
        rw [happ, happ]
        simp [eval, letter]
      rw [hev]
      calc
        _ = i z * i y.2 * eval m * (T ^ (x.1 : ℤ) * i x.2 * T ^ (y.1 : ℤ)) * (i z)⁻¹ := by
          dsimp only [v]
          group
        _ = _ := by rw [hz', mul_inv_cancel_right, map_mul]
    have hmin := Nat.find_min' hP (show P m.length from ⟨w', rfl, hconj.trans hshort⟩)
    rw [← hlen, hlist] at hmin
    simp at hmin
  let repeatWord (k : ℕ) := (List.replicate k w.toList).flatten
  have hrepeat (k : ℕ) : repeatWord (k + 1) = w.toList ++ repeatWord k := by
    simp [repeatWord, List.replicate_succ]
  have hhead (k : ℕ) : (repeatWord (k + 1)).head? = w.toList.head? := by
    obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil hempty
    simp [hrepeat, hl]
  have hchain (k : ℕ) :
      (repeatWord k).IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
    induction k with
    | zero => exact List.isChain_nil
    | succ k ih =>
      rw [hrepeat]
      apply w.chain.append ih
      intro x hx y hy
      cases k with
      | zero => simp [repeatWord] at hy
      | succ k => exact hboundary x hx y (hhead k ▸ hy)
  have heval (k : ℕ) : eval (repeatWord k) = eval w.toList ^ k := by
    induction k with
    | zero => simp [repeatWord, eval]
    | succ k ih => rw [hrepeat, happ, ih, pow_succ']
  let wn : ReducedWord G A B := ⟨1, repeatWord n, hchain n⟩
  have hprod : wn.prod φ = 1 := by
    change i 1 * eval (repeatWord n) = 1
    rw [map_one, one_mul, heval]
    simpa [ReducedWord.prod, hheadone, eval, letter, T, i] using hw
  have hnil : repeatWord n = [] :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ wn
      (hprod.symm ▸ Subgroup.one_mem i.range)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact False.elim (hempty (by simpa [hnil] using (hhead k).symm))

/- Helper lemmas: base case `F2 = FreeGroup (Fin 2)` -/

private lemma isReduced_append_of_join {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} {x y : α × Bool}
    (h₁ : FreeGroup.IsReduced (L₁ ++ [x])) (h₂ : FreeGroup.IsReduced (y :: L₂))
    (hjoin : ¬ (x.1 = y.1 ∧ x.2 = !y.2)) :
    FreeGroup.IsReduced (L₁ ++ [x] ++ y :: L₂) := by
  rw [FreeGroup.IsReduced] at h₁ h₂ ⊢
  rw [List.append_assoc, List.singleton_append]
  have hrel : (fun a b : α × Bool => a.1 = b.1 → a.2 = b.2) x y := by
    intro hfst
    cases hx : x.2 <;> cases hy : y.2
    · rfl
    · exfalso; exact hjoin ⟨hfst, by simp [hx, hy]⟩
    · exfalso; exact hjoin ⟨hfst, by simp [hx, hy]⟩
    · rfl
  have h2' : List.IsChain (fun a b : α × Bool => a.1 = b.1 → a.2 = b.2) (x :: y :: L₂) :=
    List.IsChain.cons_cons hrel h₂
  induction L₁ with
  | nil => exact h2'
  | cons hd tl ih =>
    simp only [List.cons_append] at h₁ ⊢
    cases tl with
    | nil =>
      simp only [List.nil_append] at h₁ ⊢
      exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h₁).1 h2'
    | cons hd2 tl2 =>
      exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h₁).1 (ih (List.IsChain.tail h₁))

private lemma isReduced_replicate_flatten {α : Type*} [DecidableEq α]
    {L : List (α × Bool)} (hred : FreeGroup.IsReduced L)
    (hcyc : ∀ a b L', (hL : L = a :: L') → L.getLast (by simp [hL]) = b →
      ¬ (b.1 = a.1 ∧ b.2 = !a.2)) :
    ∀ n : ℕ, FreeGroup.IsReduced (List.replicate n L).flatten
  | 0 => by simp [FreeGroup.IsReduced]
  | 1 => by simpa using hred
  | n + 2 => by
    rw [List.replicate_succ, List.flatten_cons]
    cases hL : L with
    | nil => simp [FreeGroup.IsReduced]
    | cons a L' =>
      have hne : L ≠ [] := by simp [hL]
      have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
      have htail_red : FreeGroup.IsReduced (List.replicate (n + 1) L).flatten :=
        isReduced_replicate_flatten hred hcyc (n + 1)
      have htail_cons : (List.replicate (n + 1) L).flatten =
          a :: (L' ++ (List.replicate n L).flatten) := by
        rw [List.replicate_succ, List.flatten_cons, hL, List.cons_append]
      have hjoin := hcyc a (L.getLast hne) L' hL rfl
      rw [htail_cons] at htail_red
      rw [← hL, htail_cons]
      have h1 : FreeGroup.IsReduced (L.dropLast ++ [L.getLast hne]) := hsplit ▸ hred
      have hres := isReduced_append_of_join h1 htail_red hjoin
      rwa [← hsplit] at hres

private lemma freeGroup_torsionFree : TF F2 := by
  intro g n hn hg
  suffices ∀ k : ℕ, ∀ x : F2, x.toWord.length ≤ k → x ^ n = 1 → x = 1 from
    this g.toWord.length g le_rfl hg
  intro k
  induction k with
  | zero =>
    intro x hx _
    exact FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx))
  | succ k ih =>
    intro x hx hxn
    cases hL : x.toWord with
    | nil => exact FreeGroup.toWord_eq_nil_iff.mp hL
    | cons a L' =>
      by_cases hcancel :
          (x.toWord.getLast (by simp [hL])).1 = a.1 ∧
          (x.toWord.getLast (by simp [hL])).2 = !a.2
      · cases L' with
        | nil => simp [hL] at hcancel
        | cons c rest =>
          have hsplit := List.dropLast_append_getLast (l := c :: rest) (by simp)
          set b := (c :: rest).getLast (by simp)
          set m := (c :: rest).dropLast
          have hb_eq : x.toWord.getLast (by simp [hL]) = b := by simp [hL, b]
          have hb_inv : b = (a.1, !a.2) := by
            rw [hb_eq] at hcancel
            exact Prod.ext hcancel.1 hcancel.2
          have hx_eq : x = FreeGroup.mk [a] * FreeGroup.mk m * (FreeGroup.mk [a])⁻¹ := by
            rw [← FreeGroup.mk_toWord (x := x), hL, ← hsplit, hb_inv]
            have hinv_a : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
              rw [FreeGroup.inv_mk]; rfl
            rw [hinv_a, FreeGroup.mul_mk, FreeGroup.mul_mk]
            simp [List.cons_append]
          have hm_pow : (FreeGroup.mk m) ^ n = 1 := by
            rw [hx_eq, conj_pow] at hxn
            have h1 : FreeGroup.mk [a] * (FreeGroup.mk m) ^ n = FreeGroup.mk [a] * 1 := by
              calc FreeGroup.mk [a] * (FreeGroup.mk m) ^ n
                  = FreeGroup.mk [a] * (FreeGroup.mk m) ^ n * (FreeGroup.mk [a])⁻¹ *
                      FreeGroup.mk [a] := by rw [mul_assoc, inv_mul_cancel, mul_one]
                _ = 1 * FreeGroup.mk [a] := congrArg (· * FreeGroup.mk [a]) hxn
                _ = FreeGroup.mk [a] * 1 := by rw [one_mul, mul_one]
            exact mul_left_cancel h1
          have hm_len : (FreeGroup.mk m).toWord.length ≤ k := by
            have h1 : (FreeGroup.mk m).toWord.length ≤ m.length := FreeGroup.norm_mk_le
            have h2 : m.length + 1 = (c :: rest).length := by
              have hlen := congrArg List.length hsplit
              simp only [List.length_append, List.length_singleton] at hlen
              exact hlen
            have h3 : x.toWord.length = (c :: rest).length + 1 := by simp [hL]
            omega
          have hm1 : FreeGroup.mk m = 1 := ih (FreeGroup.mk m) hm_len hm_pow
          rw [hx_eq, hm1, mul_one, mul_inv_cancel]
      · have hred_rep : FreeGroup.IsReduced (List.replicate n x.toWord).flatten := by
          refine isReduced_replicate_flatten FreeGroup.isReduced_toWord ?_ n
          intro a' b' L'' hL'' hb'
          rw [hL] at hL''
          injection hL'' with ha' _
          subst ha' hb'
          exact hcancel
        have htw : (x ^ n).toWord = (List.replicate n x.toWord).flatten := by
          rw [FreeGroup.toWord_pow, hred_rep.reduce_eq]
        rw [hxn, FreeGroup.toWord_one] at htw
        have hlen := congrArg List.length htw
        simp only [List.length_nil, List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul, hL, List.length_cons] at hlen
        have hpos : 0 < n * (L'.length + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.succ_pos _)
        omega

private lemma a0_ne_one_F2 : a0 ≠ 1 := by
  intro h
  have htw := congrArg FreeGroup.toWord h
  simp [a0] at htw

private lemma isReduced_invRev {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, h.reduce_eq]

private lemma b0_pow_toWord (n : ℕ) : (b0 ^ n).toWord = List.replicate n ((1 : Fin 2), true) := by
  have hred : FreeGroup.IsReduced (List.replicate n [((1 : Fin 2), true)]).flatten := by
    refine isReduced_replicate_flatten (by simp [FreeGroup.IsReduced]) ?_ n
    intro a b L' hL hb
    injection hL with ha hL'
    subst ha hL'
    simp at hb
    subst hb
    simp
  rw [FreeGroup.toWord_pow]
  have hb : b0.toWord = [((1 : Fin 2), true)] := by simp [b0]
  rw [hb, hred.reduce_eq]
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

private lemma centralizer_b0_F2 (u : F2) (n : ℕ) (hn : n ≠ 0)
    (hu : u * b0 ^ n * u⁻¹ = b0 ^ n ∨ u * b0 ^ n * u⁻¹ = (b0 ^ n)⁻¹) :
    u ∈ Subgroup.zpowers b0 := by
  suffices ∀ k : ℕ, ∀ x : F2, x.toWord.length ≤ k →
      (x * b0 ^ n * x⁻¹ = b0 ^ n ∨ x * b0 ^ n * x⁻¹ = (b0 ^ n)⁻¹) →
      x ∈ Subgroup.zpowers b0 from
    this u.toWord.length u le_rfl hu
  intro k
  induction k with
  | zero =>
    intro x hx _
    have hx1 : x = 1 := FreeGroup.toWord_eq_nil_iff.mp
      (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx))
    exact hx1 ▸ Subgroup.one_mem _
  | succ k ih =>
    intro x hx hxn
    by_cases hnil : x.toWord = []
    · exact (FreeGroup.toWord_eq_nil_iff.mp hnil) ▸ Subgroup.one_mem _
    have hsplit : x.toWord = x.toWord.dropLast ++ [x.toWord.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    set p := x.toWord.getLast hnil
    set m := x.toWord.dropLast
    have hlen_m : m.length + 1 = x.toWord.length := by
      have h := congrArg List.length hsplit
      simp only [List.length_append, List.length_singleton] at h
      exact h.symm
    by_cases hp1 : p.1 = 1
    · have hmk_p : FreeGroup.mk [p] ∈ Subgroup.zpowers b0 := by
        cases hc : p.2
        · have hp : p = (1, false) := Prod.ext hp1 hc
          rw [hp]
          have : FreeGroup.mk [(1, false)] = b0⁻¹ := by
            change FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.mk [((1 : Fin 2), true)])⁻¹
            rw [FreeGroup.inv_mk]
            rfl
          rw [this]
          exact Subgroup.inv_mem _ (Subgroup.mem_zpowers b0)
        · have hp : p = (1, true) := Prod.ext hp1 hc
          rw [hp]
          exact Subgroup.mem_zpowers b0
      have hx_eq : x = FreeGroup.mk m * FreeGroup.mk [p] := by
        rw [← FreeGroup.mk_toWord (x := x), hsplit, FreeGroup.mul_mk]
      have hcomm_p : FreeGroup.mk [p] * b0 ^ n * (FreeGroup.mk [p])⁻¹ = b0 ^ n := by
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmk_p
        rw [← hr, ← zpow_natCast, ← zpow_add, ← zpow_sub]
        congr 1
        omega
      have hm_conj : FreeGroup.mk m * b0 ^ n * (FreeGroup.mk m)⁻¹ = b0 ^ n ∨
          FreeGroup.mk m * b0 ^ n * (FreeGroup.mk m)⁻¹ = (b0 ^ n)⁻¹ := by
        have heq : FreeGroup.mk m * b0 ^ n * (FreeGroup.mk m)⁻¹ = x * b0 ^ n * x⁻¹ := by
          rw [hx_eq]
          calc FreeGroup.mk m * b0 ^ n * (FreeGroup.mk m)⁻¹
              = FreeGroup.mk m * (FreeGroup.mk [p] * b0 ^ n * (FreeGroup.mk [p])⁻¹) *
                  (FreeGroup.mk m)⁻¹ := by rw [hcomm_p]
            _ = FreeGroup.mk m * FreeGroup.mk [p] * b0 ^ n *
                  (FreeGroup.mk m * FreeGroup.mk [p])⁻¹ := by group
        rw [heq]
        exact hxn
      have hm_mem : FreeGroup.mk m ∈ Subgroup.zpowers b0 :=
        ih (FreeGroup.mk m) (le_trans FreeGroup.norm_mk_le (by omega)) hm_conj
      rw [hx_eq]
      exact Subgroup.mul_mem _ hm_mem hmk_p
    · exfalso
      have hp0 : p.1 = 0 := by
        ext
        have hlt := p.1.isLt
        have hne : p.1.val ≠ 1 := fun hv => hp1 (Fin.ext hv)
        change p.1.val = 0
        omega
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      let oneT : Fin 2 × Bool := (1, true)
      have hred_x : FreeGroup.IsReduced (m ++ [p]) := hsplit ▸ FreeGroup.isReduced_toWord
      have hred_bn : FreeGroup.IsReduced (List.replicate (n' + 1) oneT) := by
        have h := FreeGroup.isReduced_toWord (x := b0 ^ (n' + 1))
        rwa [b0_pow_toWord] at h
      have hinv_cons : FreeGroup.invRev x.toWord = (p.1, !p.2) :: FreeGroup.invRev m := by
        rw [hsplit, FreeGroup.invRev_append]
        simp [FreeGroup.invRev]
      have hred_inv : FreeGroup.IsReduced ((p.1, !p.2) :: FreeGroup.invRev m) := by
        rw [← hinv_cons]
        exact isReduced_invRev FreeGroup.isReduced_toWord
      have hbn_split : List.replicate (n' + 1) oneT = List.replicate n' oneT ++ [oneT] := by
        rw [List.replicate_succ']
      have hred_right : FreeGroup.IsReduced (List.replicate (n' + 1) oneT ++
          FreeGroup.invRev x.toWord) := by
        rw [hbn_split, hinv_cons]
        have hbn' : FreeGroup.IsReduced (List.replicate n' oneT ++ [oneT]) :=
          hbn_split ▸ hred_bn
        have hres := isReduced_append_of_join hbn' hred_inv (by simp [oneT, hp0])
        simpa [List.append_assoc] using hres
      have hred_all : FreeGroup.IsReduced (x.toWord ++
          (List.replicate (n' + 1) oneT ++ FreeGroup.invRev x.toWord)) := by
        have hright_cons : List.replicate (n' + 1) oneT ++ FreeGroup.invRev x.toWord =
            oneT :: (List.replicate n' oneT ++ FreeGroup.invRev x.toWord) := by
          rw [List.replicate_succ, List.cons_append]
        have hred_right' : FreeGroup.IsReduced
            (oneT :: (List.replicate n' oneT ++ FreeGroup.invRev x.toWord)) :=
          hright_cons ▸ hred_right
        have hres := isReduced_append_of_join hred_x hred_right' (by simp [oneT, hp0])
        rw [List.append_assoc, ← hright_cons] at hres
        have hres' : FreeGroup.IsReduced ((m ++ [p]) ++
            (List.replicate (n' + 1) oneT ++ FreeGroup.invRev x.toWord)) := by
          simpa [List.append_assoc] using hres
        rwa [← hsplit] at hres'
      have htw : (x * b0 ^ (n' + 1) * x⁻¹).toWord =
          x.toWord ++ (List.replicate (n' + 1) (1, true) ++ FreeGroup.invRev x.toWord) := by
        rw [mul_assoc, FreeGroup.toWord_mul, FreeGroup.toWord_mul, FreeGroup.toWord_inv,
          b0_pow_toWord, hred_right.reduce_eq, hred_all.reduce_eq]
      have hlen_lhs : (x * b0 ^ (n' + 1) * x⁻¹).toWord.length =
          2 * x.toWord.length + (n' + 1) := by
        rw [htw, List.length_append, List.length_append, List.length_replicate,
          FreeGroup.invRev_length]
        omega
      have hlen_rhs : (x * b0 ^ (n' + 1) * x⁻¹).toWord.length = n' + 1 := by
        rcases hxn with h1 | h2
        · rw [h1, b0_pow_toWord, List.length_replicate]
        · rw [h2, FreeGroup.toWord_inv, FreeGroup.invRev_length, b0_pow_toWord,
            List.length_replicate]
      omega

private lemma suit_F2 : Suit F2 (Subgroup.zpowers a0) ⊤ := by
  let ψa : F2 →* Multiplicative ℤ :=
    FreeGroup.lift fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1
  let ψb : F2 →* Multiplicative ℤ :=
    FreeGroup.lift fun i : Fin 2 => if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1
  have hψa_a0 : ψa a0 = Multiplicative.ofAdd (1 : ℤ) := by simp [ψa, a0]
  have hψa_b0 : ψa b0 = 1 := by simp [ψa, b0]
  have hψb_a0 : ψb a0 = 1 := by simp [ψb, a0]
  have hψb_b0 : ψb b0 = Multiplicative.ofAdd (1 : ℤ) := by simp [ψb, b0]
  have hconj_map : ∀ (ψ : F2 →* Multiplicative ℤ) {x y : F2}, IsConj x y → ψ x = ψ y := by
    intro ψ x y hxy
    obtain ⟨u, hu⟩ := isConj_iff.mp hxy
    have h := congrArg ψ hu
    simp only [map_mul, map_inv] at h
    rw [← h, mul_comm (ψ u), mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨b0, Subgroup.mem_top _, a0 * b0, Subgroup.mem_top _, ?_, ?_, ?_, ?_⟩
  · intro m hm h hh hc
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have h1 := hconj_map ψb hc
    simp only [map_zpow, hψb_b0, hψb_a0, one_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp [toAdd_zpow] at h2
    exact hm h2
  · intro n hn h hh hc
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have h1 := hconj_map ψb hc
    simp only [map_zpow, map_mul, hψb_a0, hψb_b0, one_mul, one_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp [toAdd_zpow] at h2
    exact hn h2
  · intro m n _ hn hc
    have h1 := hconj_map ψa hc
    simp only [map_zpow, map_mul, hψa_a0, hψa_b0, one_zpow, mul_one] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp [toAdd_zpow] at h2
    exact hn h2.symm
  · intro u ⟨n₁, hn₁, hu₁⟩ ⟨n₂, hn₂, hu₂⟩
    have hu_b0 : u ∈ Subgroup.zpowers b0 := centralizer_b0_F2 u n₁ hn₁ hu₁
    let τinv : F2 →* F2 :=
      FreeGroup.lift fun i : Fin 2 => if i = 0 then a0 else a0⁻¹ * b0
    have hτinv_ab : τinv (a0 * b0) = b0 := by
      simp [τinv, a0, b0]
    have hτinv_e : τinv u * b0 ^ n₂ * (τinv u)⁻¹ = b0 ^ n₂ ∨
        τinv u * b0 ^ n₂ * (τinv u)⁻¹ = (b0 ^ n₂)⁻¹ := by
      rcases hu₂ with h1 | h2
      · left
        have h := congrArg τinv h1
        simpa [map_mul, map_inv, map_pow, hτinv_ab] using h
      · right
        have h := congrArg τinv h2
        simpa [map_mul, map_inv, map_pow, hτinv_ab] using h
    have hu_ab : τinv u ∈ Subgroup.zpowers b0 := centralizer_b0_F2 (τinv u) n₂ hn₂ hτinv_e
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu_b0
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hu_ab
    have hψ : ψa (τinv (b0 ^ k)) = ψa (b0 ^ l) := congrArg ψa hl.symm
    have hτinv_b0 : τinv b0 = a0⁻¹ * b0 := by simp [τinv, b0]
    simp only [map_zpow, hτinv_b0, map_mul, map_inv, hψa_a0, hψa_b0, mul_one, one_zpow] at hψ
    have h2 := congrArg Multiplicative.toAdd hψ
    simp [toAdd_zpow] at h2
    rw [h2, zpow_zero]

private lemma rh_F2 : RH F2 (Subgroup.zpowers a0) := by
  refine ⟨1, fun _ => b0, ∅, 0, ?_, Set.finite_empty, by simp, ?_⟩
  · intro g
    let q : F2 →* Monoid.Coprod (FreeGroup (Fin 1)) (Subgroup.zpowers a0) :=
      FreeGroup.lift fun i : Fin 2 =>
        if i = 0 then Monoid.Coprod.inr ⟨a0, Subgroup.mem_zpowers a0⟩
        else Monoid.Coprod.inl (FreeGroup.of 0)
    refine ⟨q g, ?_⟩
    have hcomp : (Monoid.Coprod.lift (FreeGroup.lift fun _ : Fin 1 => b0)
        (Subgroup.zpowers a0).subtype).comp q = MonoidHom.id F2 := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · simp [q, a0]
      · simp [q, b0]
    exact DFunLike.congr_fun hcomp g
  · intro l
    dsimp only
    intro hw
    let W := Monoid.Coprod (FreeGroup (Fin 1)) (Subgroup.zpowers a0)
    let p : W →* F2 :=
      Monoid.Coprod.lift (FreeGroup.lift fun _ : Fin 1 => b0) (Subgroup.zpowers a0).subtype
    let q : F2 →* W :=
      FreeGroup.lift fun i : Fin 2 =>
        if i = 0 then Monoid.Coprod.inr ⟨a0, Subgroup.mem_zpowers a0⟩
        else Monoid.Coprod.inl (FreeGroup.of 0)
    have hqp : q.comp p = MonoidHom.id W := by
      apply Monoid.Coprod.hom_ext
      · apply FreeGroup.ext_hom
        intro i
        fin_cases i
        simp [p, q, b0]
      · ext ⟨x, hx⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hsub : (⟨a0 ^ k, hx⟩ : Subgroup.zpowers a0) =
            (⟨a0, Subgroup.mem_zpowers a0⟩ : Subgroup.zpowers a0) ^ k := by
          ext; simp
        rw [hsub]
        simp [p, q, a0, map_zpow]
    have hw1 : (l.map fun (s, b) =>
        let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
        cond b x x⁻¹).prod = 1 := by
      have h := DFunLike.congr_fun hqp (l.map fun (s, b) =>
        let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
        cond b x x⁻¹).prod
      change q (p _) = _ at h
      rw [hw, map_one] at h
      exact h.symm
    exact ⟨[], by simp, by simp, by simpa using hw1⟩

/- Helper lemmas: transport along `MulEquiv`, `Group.FG`, and cyclic isomorphisms -/

private lemma zpow_injective {G : Type} [Group G] (ht : TF G) {a : G} (ha : a ≠ 1) :
    Function.Injective (fun n : ℤ => a ^ n) := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact ha (ht a n hn.ne' hpow)

private lemma exists_powersEquiv {G : Type} [Group G] (ht : TF G) (a : G) (ha : a ≠ 1) :
    ∃ e : Multiplicative ℤ ≃* Subgroup.zpowers a,
      e (Multiplicative.ofAdd (1 : ℤ)) = ⟨a, Subgroup.mem_zpowers a⟩ := by
  let e : Multiplicative ℤ ≃* Subgroup.zpowers a :=
    MulEquiv.ofBijective (zpowersHom G a).rangeRestrict
      ⟨fun _ _ h => zpow_injective ht ha (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  refine ⟨e, Subtype.ext ?_⟩
  change a ^ (1 : ℤ) = a
  simp

private lemma fg_quotient_F2 (N : Subgroup F2) [N.Normal] : Group.FG (F2 ⧸ N) := by
  classical
  let S : Finset (F2 ⧸ N) := {QuotientGroup.mk a0, QuotientGroup.mk b0}
  have hof_mem : ∀ i : Fin 2, (QuotientGroup.mk (FreeGroup.of i) : F2 ⧸ N) ∈
      Subgroup.closure (S : Set (F2 ⧸ N)) := by
    intro i
    fin_cases i
    · exact Subgroup.subset_closure (by simp [S, a0])
    · exact Subgroup.subset_closure (by simp [S, b0])
  have hmemS : ∀ x : F2, (QuotientGroup.mk x : F2 ⧸ N) ∈
      Subgroup.closure (S : Set (F2 ⧸ N)) := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of i => exact hof_mem i
    | inv_of i => exact Subgroup.inv_mem _ (hof_mem i)
    | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  refine ⟨S, eq_top_iff.mpr fun g _ => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  exact hmemS x

private lemma fg_hnn_of_fg {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (hfg : Group.FG G) : Group.FG (HNNExtension G A B φ) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let i : G →* HNNExtension G A B φ := HNNExtension.of
  let T : Finset (HNNExtension G A B φ) := insert HNNExtension.t (S.image i)
  have hmem : ∀ e : HNNExtension G A B φ,
      e ∈ Subgroup.closure (T : Set (HNNExtension G A B φ)) := by
    intro e
    induction e using HNNExtension.induction_on with
    | of g =>
      have hg : g ∈ Subgroup.closure (S : Set G) := hS.symm ▸ Subgroup.mem_top g
      have hmap : i g ∈ (Subgroup.closure (S : Set G)).map i := ⟨g, hg, rfl⟩
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      intro x hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
    | t =>
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy
    | inv _ hx => exact Subgroup.inv_mem _ hx
  exact ⟨T, eq_top_iff.mpr fun e _ => hmem e⟩

private lemma tf_of_mulEquiv {G K : Type} [Group G] [Group K] (e : G ≃* K) (h : TF G) : TF K := by
  intro k n hn hk
  have hg : e.symm k ^ n = 1 := by rw [← map_pow, hk, map_one]
  have h1 := h (e.symm k) n hn hg
  rw [← e.apply_symm_apply k, h1, map_one]

private lemma suit_of_mulEquiv {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (H : Subgroup G) (h : Suit G H ⊤) : Suit K (H.map e.toMonoidHom) ⊤ := by
  obtain ⟨x, _, y, _, hx, hy, hxy, he⟩ := h
  refine ⟨e x, Subgroup.mem_top _, e y, Subgroup.mem_top _, ?_, ?_, ?_, ?_⟩
  · intro m hm k hk hc
    obtain ⟨h₀, hh₀, rfl⟩ := hk
    apply hx m hm h₀ hh₀
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    refine isConj_iff.mpr ⟨e.symm u, ?_⟩
    apply e.injective
    simpa [map_mul, map_inv, map_zpow] using hu
  · intro n hn k hk hc
    obtain ⟨h₀, hh₀, rfl⟩ := hk
    apply hy n hn h₀ hh₀
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    refine isConj_iff.mpr ⟨e.symm u, ?_⟩
    apply e.injective
    simpa [map_mul, map_inv, map_zpow] using hu
  · intro m n hm hn hc
    apply hxy m n hm hn
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    refine isConj_iff.mpr ⟨e.symm u, ?_⟩
    apply e.injective
    simpa [map_mul, map_inv, map_zpow] using hu
  · intro u ⟨n₁, hn₁, hu₁⟩ ⟨n₂, hn₂, hu₂⟩
    have h1 : e.symm u * x ^ n₁ * (e.symm u)⁻¹ = x ^ n₁ ∨
        e.symm u * x ^ n₁ * (e.symm u)⁻¹ = (x ^ n₁)⁻¹ := by
      rcases hu₁ with h | h
      · left; apply e.injective; simpa [map_mul, map_inv, map_pow] using h
      · right; apply e.injective; simpa [map_mul, map_inv, map_pow] using h
    have h2 : e.symm u * y ^ n₂ * (e.symm u)⁻¹ = y ^ n₂ ∨
        e.symm u * y ^ n₂ * (e.symm u)⁻¹ = (y ^ n₂)⁻¹ := by
      rcases hu₂ with h | h
      · left; apply e.injective; simpa [map_mul, map_inv, map_pow] using h
      · right; apply e.injective; simpa [map_mul, map_inv, map_pow] using h
    have hu0 := he (e.symm u) ⟨n₁, hn₁, h1⟩ ⟨n₂, hn₂, h2⟩
    rw [← e.apply_symm_apply u, hu0, map_one]

private lemma rh_of_mulEquiv {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (H : Subgroup G) (h : RH G H) : RH K (H.map e.toMonoidHom) := by
  obtain ⟨m, X, R, C, hsurj, hfin, hR, hdehn⟩ := h
  let H' : Subgroup K := H.map e.toMonoidHom
  let eH : H ≃* H' := e.subgroupMap H
  let W := Monoid.Coprod (FreeGroup (Fin m)) H
  let W' := Monoid.Coprod (FreeGroup (Fin m)) H'
  let eW : W ≃* W' :=
    { toFun := Monoid.Coprod.map (MonoidHom.id _) eH.toMonoidHom
      invFun := Monoid.Coprod.map (MonoidHom.id _) eH.symm.toMonoidHom
      left_inv := fun w => by
        change (Monoid.Coprod.map (MonoidHom.id _) eH.symm.toMonoidHom).comp
          (Monoid.Coprod.map (MonoidHom.id _) eH.toMonoidHom) w = MonoidHom.id W w
        congr 1
        apply Monoid.Coprod.hom_ext <;> ext <;> simp
      right_inv := fun w => by
        change (Monoid.Coprod.map (MonoidHom.id _) eH.toMonoidHom).comp
          (Monoid.Coprod.map (MonoidHom.id _) eH.symm.toMonoidHom) w = MonoidHom.id W' w
        congr 1
        apply Monoid.Coprod.hom_ext <;> ext <;> simp
      map_mul' := map_mul _ }
  let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  let p' : W' →* K := Monoid.Coprod.lift (FreeGroup.lift (e ∘ X)) H'.subtype
  have hp_comm : ∀ w : W, p' (eW w) = e (p w) := by
    intro w
    change (p'.comp eW.toMonoidHom) w = (e.toMonoidHom.comp p) w
    congr 1
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply]
      change p' (Monoid.Coprod.inl (FreeGroup.of i)) = e (p (Monoid.Coprod.inl (FreeGroup.of i)))
      dsimp only [p, p']
      rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · ext ⟨g, hg⟩
      change (Monoid.Coprod.lift (FreeGroup.lift (e ∘ X)) H'.subtype)
        (Monoid.Coprod.inr (eH ⟨g, hg⟩)) = e g
      rw [Monoid.Coprod.lift_apply_inr]
      rfl
  refine ⟨m, e ∘ X, eW '' R, C, ?_, hfin.image eW, ?_, ?_⟩
  · intro k
    obtain ⟨w, hw⟩ := hsurj (e.symm k)
    refine ⟨eW w, ?_⟩
    rw [hp_comm, hw, e.apply_symm_apply]
  · rintro _ ⟨r, hr, rfl⟩
    rw [hp_comm, hR r hr, map_one]
  · intro l
    dsimp only
    intro hw'
    let l₀ : List ((Fin m ⊕ H) × Bool) :=
      l.map fun (s, b) => (s.elim Sum.inl (fun y => Sum.inr (eH.symm y)), b)
    have hmap_w : eW (l₀.map fun (s, b) =>
        let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
        cond b x x⁻¹).prod =
      (l.map fun (s, b) =>
        let x : W' := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
        cond b x x⁻¹).prod := by
      rw [map_list_prod]
      congr 1
      simp only [l₀, List.map_map]
      apply List.map_congr_left
      rintro ⟨s | y, b⟩ _
      · cases b
        · simp only [Function.comp_apply, Sum.elim_inl, cond_false]
          rw [map_inv]
          rfl
        · simp only [Function.comp_apply, Sum.elim_inl, cond_true]
          rfl
      · cases b
        · simp only [Function.comp_apply, Sum.elim_inr, cond_false]
          rw [map_inv]
          congr 1
          exact (Monoid.Coprod.map_apply_inr (MonoidHom.id _) eH.toMonoidHom (eH.symm y)).trans
            (congrArg Monoid.Coprod.inr (eH.apply_symm_apply y))
        · simp only [Function.comp_apply, Sum.elim_inr, cond_true]
          exact (Monoid.Coprod.map_apply_inr (MonoidHom.id _) eH.toMonoidHom (eH.symm y)).trans
            (congrArg Monoid.Coprod.inr (eH.apply_symm_apply y))
    have hp0 : p (l₀.map fun (s, b) =>
        let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
        cond b x x⁻¹).prod = 1 := by
      apply e.injective
      rw [← hp_comm, hmap_w, map_one]
      exact hw'
    obtain ⟨L, hLlen, hLR, hLw⟩ := hdehn l₀ hp0
    refine ⟨L.map fun (u, r) => (eW u, eW r), ?_, ?_, ?_⟩
    · have hl0 : l₀.length = l.length := List.length_map _
      rw [List.length_map]
      exact hl0 ▸ hLlen
    · rintro ⟨u', r'⟩ hq
      obtain ⟨⟨u, r⟩, hmem, hpair⟩ := List.mem_map.mp hq
      injection hpair with _ hr'
      subst hr'
      rcases hLR (u, r) hmem with h1 | h2
      · exact Or.inl ⟨r, h1, rfl⟩
      · exact Or.inr ⟨r⁻¹, h2, map_inv eW r⟩
    · rw [← hmap_w, hLw, map_list_prod]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      rintro ⟨u, r⟩ _
      change eW (u * r * u⁻¹) = eW u * eW r * (eW u)⁻¹
      rw [map_mul, map_mul, map_inv]

/-- Parabolic HNN combination: extending a torsion-free relatively hyperbolic group `(G, H)`
by conjugating two nontrivial elements inside `H` preserves relative hyperbolicity with
respect to `H' = ⟨i(H), t⟩` and suitability of the embedded base group `i(G)`. -/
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
  let Suit (G : Type) [Group G] (H P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P,
      (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  ∀ (G : Type) [Group G] (H : Subgroup G) (h a : G),
    TF G → RH G H → Suit G H ⊤ → h ∈ H → a ∈ H → h ≠ 1 → a ≠ 1 →
    ∀ φ : Subgroup.zpowers h ≃* Subgroup.zpowers a,
      let E := HNNExtension G (Subgroup.zpowers h) (Subgroup.zpowers a) φ
      let i : G →* E := HNNExtension.of
      let K : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
      RH E K ∧ Suit E K i.range

/-- Loxodromic primitive root theorem (Osin 2006, Theorem 4.30): in a finitely generated
torsion-free relatively hyperbolic group `(G, H)`, every nontrivial element not conjugate
into `H` is a nonzero integer power of a primitive loxodromic element. -/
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
  ∀ (G : Type) [Group G] (H : Subgroup G) (g : G),
    Group.FG G → TF G → RH G H → g ≠ 1 → (∀ h ∈ H, ¬ IsConj g h) →
    ∃ (g₀ : G) (r : ℤ), r ≠ 0 ∧ g = g₀ ^ r ∧
      (∀ h ∈ H, ¬ IsConj g₀ h) ∧
      (∀ u : G, ∀ n : ℤ, u ^ n = g₀ → n = 1 ∨ n = -1)

/-- Loxodromic HNN combination (Dahmani 2003, Theorem 0.1(2); Osin 2010, Theorem 2.5):
gluing the maximal cyclic subgroup of a primitive loxodromic element into the peripheral
subgroup preserves relative hyperbolicity with respect to `H` and suitability of `i(G)`. -/
def H3 : Prop :=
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
  let Suit (G : Type) [Group G] (H P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P,
      (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  ∀ (G : Type) [Group G] (H : Subgroup G) (g₀ a : G),
    Group.FG G → TF G → RH G H → Suit G H ⊤ →
    a ∈ H → a ≠ 1 → (∀ h ∈ H, ¬ IsConj g₀ h) →
    (∀ u : G, ∀ n : ℤ, u ^ n = g₀ → n = 1 ∨ n = -1) →
    ∀ φ : Subgroup.zpowers g₀ ≃* Subgroup.zpowers a,
      let E := HNNExtension G (Subgroup.zpowers g₀) (Subgroup.zpowers a) φ
      let i : G →* E := HNNExtension.of
      RH E (H.map i) ∧ Suit E (H.map i) i.range

/-- Osin small cancellation quotient (Osin, Annals of Mathematics 172 (2010), Theorem 2.4):
given a finitely generated torsion-free relatively hyperbolic group `(G, H)`, a suitable
subgroup `P`, and an element `t`, there is a torsion-free relatively hyperbolic quotient
`η : G →* K` mapping `t` into `η(P)`, injective on `H`, with `(K, η(H))` non-elementary. -/
def H4 : Prop :=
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
  let Suit (G : Type) [Group G] (H P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P,
      (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  ∀ (G : Type) [Group G] (H P : Subgroup G) (t : G),
    Group.FG G → TF G → RH G H → Suit G H P →
    ∃ (K : Type) (_ : Group K) (η : G →* K),
      Function.Surjective η ∧
      η t ∈ P.map η ∧
      Set.InjOn η (H : Set G) ∧
      TF K ∧
      RH K (H.map η) ∧
      Suit K (H.map η) ⊤

/- Main reduction theorem -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2.H2 := by
  intro h1 h2 h3 h4
  let Inv (N : Subgroup F2) : Prop :=
    ∃ (hN : N.Normal) (H : Subgroup (F2 ⧸ N)),
      TF (F2 ⧸ N) ∧ RH (F2 ⧸ N) H ∧ Suit (F2 ⧸ N) H ⊤ ∧
      QuotientGroup.mk a0 ∈ H ∧ (QuotientGroup.mk a0 : F2 ⧸ N) ≠ 1
  -- Base case: `N = ⊥`
  have hbase : Inv ⊥ := by
    let eBot : F2 ≃* F2 ⧸ (⊥ : Subgroup F2) := (QuotientGroup.quotientBot).symm
    have heBot_mk : ∀ w : F2, eBot w = QuotientGroup.mk w := fun _ => rfl
    refine ⟨inferInstance, (Subgroup.zpowers a0).map eBot.toMonoidHom,
      tf_of_mulEquiv eBot freeGroup_torsionFree,
      rh_of_mulEquiv eBot (Subgroup.zpowers a0) rh_F2,
      suit_of_mulEquiv eBot (Subgroup.zpowers a0) suit_F2,
      ⟨a0, Subgroup.mem_zpowers a0, rfl⟩, ?_⟩
    intro h
    apply a0_ne_one_F2
    exact eBot.injective (h.trans (map_one eBot).symm)
  -- Helper: from a quotient of an HNN extension of `F2 ⧸ N` with `η t ∈ i.range.map η`,
  -- pull back to `F2 ⧸ g.ker` preserving `Inv`
  have pull_back : ∀ (N : Subgroup F2) [N.Normal] (A B : Subgroup (F2 ⧸ N)) (φ : A ≃* B)
      (H_E : Subgroup (HNNExtension (F2 ⧸ N) A B φ))
      (K : Type) [Group K] (η : HNNExtension (F2 ⧸ N) A B φ →* K),
      Function.Surjective η →
      η HNNExtension.t ∈ HNNExtension.of.range.map η →
      Set.InjOn η (H_E : Set (HNNExtension (F2 ⧸ N) A B φ)) →
      TF K → RH K (H_E.map η) → Suit K (H_E.map η) ⊤ →
      HNNExtension.of (QuotientGroup.mk a0 : F2 ⧸ N) ∈ H_E →
      (QuotientGroup.mk a0 : F2 ⧸ N) ≠ 1 →
      ∃ N' : Subgroup F2, N ≤ N' ∧ Inv N' ∧
        ∀ (w : F2) (c : F2 ⧸ N),
          IsConj (η (HNNExtension.of (QuotientGroup.mk w : F2 ⧸ N)))
            (η (HNNExtension.of c)) →
          ∀ (N'_norm : N'.Normal),
            IsConj (QuotientGroup.mk w : F2 ⧸ N')
              (QuotientGroup.mk (Classical.choose (QuotientGroup.mk_surjective c)) : F2 ⧸ N') := by
    intro N hN A B φ H_E K instK η hη_surj hηt hη_inj hTF_K hRH_K hSuit_K haE ha1
    let i : (F2 ⧸ N) →* HNNExtension (F2 ⧸ N) A B φ := HNNExtension.of
    let g : F2 →* K := η.comp (i.comp (QuotientGroup.mk' N))
    have hsurj : Function.Surjective g := by
      intro k
      obtain ⟨e, rfl⟩ := hη_surj k
      have hmem : η e ∈ i.range.map η := by
        induction e using HNNExtension.induction_on with
        | of q => exact ⟨i q, ⟨q, rfl⟩, rfl⟩
        | t => exact hηt
        | mul _ _ hx hy => exact (map_mul η _ _).symm ▸ Subgroup.mul_mem _ hx hy
        | inv _ hx => exact (map_inv η _).symm ▸ Subgroup.inv_mem _ hx
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hmem
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨w, hq⟩
    let e : F2 ⧸ g.ker ≃* K := QuotientGroup.quotientKerEquivOfSurjective g hsurj
    have he (w : F2) : e (QuotientGroup.mk w) = g w := rfl
    refine ⟨g.ker, ?_, ?_, ?_⟩
    · intro w hw
      change η (i (QuotientGroup.mk w)) = 1
      have hw' : (QuotientGroup.mk w : F2 ⧸ N) = 1 := (QuotientGroup.eq_one_iff w).mpr hw
      simp [hw']
    · refine ⟨inferInstance, (H_E.map η).map e.symm.toMonoidHom,
        tf_of_mulEquiv e.symm hTF_K,
        rh_of_mulEquiv e.symm (H_E.map η) hRH_K,
        suit_of_mulEquiv e.symm (H_E.map η) hSuit_K, ?_, ?_⟩
      · refine ⟨g a0, ⟨i (QuotientGroup.mk a0), haE, rfl⟩, ?_⟩
        exact e.injective (by simp [he])
      · intro h0
        have hga : g a0 = 1 := by
          have := congrArg e h0
          simpa [he] using this
        have hi : i (QuotientGroup.mk a0) = 1 :=
          hη_inj haE (Subgroup.one_mem _) (hga.trans (map_one η).symm)
        exact ha1 (HNNExtension.of_injective φ (hi.trans (map_one i).symm))
    · intro w c hc _
      obtain ⟨u, hu⟩ := isConj_iff.mp hc
      refine isConj_iff.mpr ⟨e.symm u, e.injective ?_⟩
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply, he, he]
      have hspec : (QuotientGroup.mk (Classical.choose (QuotientGroup.mk_surjective c)) : F2 ⧸ N) = c :=
        Classical.choose_spec (QuotientGroup.mk_surjective c)
      simpa [g, hspec] using hu
  -- Parabolic step: conjugate a nontrivial element `h ∈ H` to `mk a0`
  have parabolic_step : ∀ (N : Subgroup F2) (hN : N.Normal) (H : Subgroup (F2 ⧸ N)),
      TF (F2 ⧸ N) → RH (F2 ⧸ N) H → Suit (F2 ⧸ N) H ⊤ →
      QuotientGroup.mk a0 ∈ H → (QuotientGroup.mk a0 : F2 ⧸ N) ≠ 1 →
      ∀ (w : F2) (h : F2 ⧸ N), h ∈ H → h ≠ 1 → IsConj (QuotientGroup.mk w : F2 ⧸ N) h →
      ∃ N' : Subgroup F2, N ≤ N' ∧ Inv N' ∧
        ∃ u : F2, u * w * u⁻¹ * a0⁻¹ ∈ N' := by
    intro N hN H hTF hRH hSuit haH ha1 w h hhH hh1 hwh
    have : N.Normal := hN
    obtain ⟨ea, hea⟩ := exists_powersEquiv hTF (QuotientGroup.mk a0 : F2 ⧸ N) ha1
    obtain ⟨eh, heh⟩ := exists_powersEquiv hTF h hh1
    let φ : Subgroup.zpowers h ≃* Subgroup.zpowers (QuotientGroup.mk a0 : F2 ⧸ N) :=
      eh.symm.trans ea
    have hφ : (φ ⟨h, Subgroup.mem_zpowers h⟩ : F2 ⧸ N) = QuotientGroup.mk a0 := by
      rw [← heh]
      change (ea (eh.symm (eh (Multiplicative.ofAdd (1 : ℤ)))) : F2 ⧸ N) = QuotientGroup.mk a0
      rw [MulEquiv.symm_apply_apply]
      exact congrArg Subtype.val hea
    let E := HNNExtension (F2 ⧸ N) _ _ φ
    let i : (F2 ⧸ N) →* E := HNNExtension.of
    let H' : Subgroup E := H.map i ⊔ Subgroup.zpowers HNNExtension.t
    have hTF_E : TF E := torsion_free_hnn (F2 ⧸ N) _ _ φ hTF
    obtain ⟨hRH_E, hSuit_E⟩ :=
      h1 (F2 ⧸ N) H h (QuotientGroup.mk a0) hTF hRH hSuit hhH haH hh1 ha1 φ
    have hFG_E : Group.FG E := fg_hnn_of_fg φ (fg_quotient_F2 N)
    obtain ⟨K, instK, η, hη_surj, hηt, hη_inj, hTF_K, hRH_K, hSuit_K⟩ :=
      h4 E H' i.range HNNExtension.t hFG_E hTF_E hRH_E hSuit_E
    have haE : i (QuotientGroup.mk a0) ∈ H' :=
      Subgroup.mem_sup_left ⟨QuotientGroup.mk a0, haH, rfl⟩
    obtain ⟨N', hle, hInv', hconj'⟩ :=
      pull_back N _ _ φ H' K η hη_surj hηt hη_inj hTF_K hRH_K hSuit_K haE ha1
    have hN'_norm : N'.Normal := hInv'.1
    have : N'.Normal := hN'_norm
    have hconj_E : IsConj (η (i (QuotientGroup.mk w))) (η (i (QuotientGroup.mk a0))) := by
      have hc1 : IsConj (η (i (QuotientGroup.mk w))) (η (i h)) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hwh
        refine isConj_iff.mpr ⟨η (i u), ?_⟩
        simpa [map_mul, map_inv] using congrArg (η.comp i) hu
      have hc2 : IsConj (η (i h)) (η (i (QuotientGroup.mk a0))) := by
        refine isConj_iff.mpr ⟨η HNNExtension.t, ?_⟩
        have hh := HNNExtension.equiv_eq_conj (φ := φ) ⟨h, Subgroup.mem_zpowers h⟩
        rw [hφ] at hh
        simpa [map_mul, map_inv] using congrArg η hh.symm
      exact hc1.trans hc2
    have hconj_N' : IsConj (QuotientGroup.mk w : F2 ⧸ N') (QuotientGroup.mk a0) := by
      have htmp := hconj' w (QuotientGroup.mk a0) hconj_E hN'_norm
      set w0 := Classical.choose (QuotientGroup.mk_surjective (QuotientGroup.mk a0 : F2 ⧸ N))
      have hw0 : (QuotientGroup.mk w0 : F2 ⧸ N) = QuotientGroup.mk a0 :=
        Classical.choose_spec (QuotientGroup.mk_surjective (QuotientGroup.mk a0 : F2 ⧸ N))
      have hdiff : w0⁻¹ * a0 ∈ N := (QuotientGroup.eq).mp hw0
      have heq' : (QuotientGroup.mk w0 : F2 ⧸ N') = QuotientGroup.mk a0 :=
        (QuotientGroup.eq).mpr (hle hdiff)
      rwa [heq'] at htmp
    obtain ⟨uBar, huBar⟩ := isConj_iff.mp hconj_N'
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uBar
    refine ⟨N', hle, hInv', u, ?_⟩
    rw [← QuotientGroup.eq_one_iff]
    have hu' : (QuotientGroup.mk (u * w * u⁻¹) : F2 ⧸ N') = QuotientGroup.mk a0 := by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using huBar
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hu']
  -- Single-word inductive step
  have hstep : ∀ (N : Subgroup F2), Inv N → ∀ w : F2,
      ∃ N' : Subgroup F2, N ≤ N' ∧ Inv N' ∧
        (w ∈ N ∨ ∃ u : F2, u * w * u⁻¹ * a0⁻¹ ∈ N') := by
    intro N hN w
    obtain ⟨hN_norm, H, hTF, hRH, hSuit, haH, ha1⟩ := hN
    have : N.Normal := hN_norm
    by_cases hw1 : w ∈ N
    · exact ⟨N, le_rfl, ⟨hN_norm, H, hTF, hRH, hSuit, haH, ha1⟩, Or.inl hw1⟩
    have hwne : (QuotientGroup.mk w : F2 ⧸ N) ≠ 1 := fun h => hw1 ((QuotientGroup.eq_one_iff w).mp h)
    by_cases hpar : ∃ h ∈ H, IsConj (QuotientGroup.mk w : F2 ⧸ N) h
    · obtain ⟨h, hhH, hwh⟩ := hpar
      have hh1 : h ≠ 1 := by
        rintro rfl
        exact hwne (isConj_one_right.mp hwh.symm)
      obtain ⟨N', hle, hInv', u, hu⟩ :=
        parabolic_step N hN_norm H hTF hRH hSuit haH ha1 w h hhH hh1 hwh
      exact ⟨N', hle, hInv', Or.inr ⟨u, hu⟩⟩
    · push Not at hpar
      obtain ⟨g₀, r, hr, hwr, hg₀_lox, hg₀_prim⟩ :=
        h2 (F2 ⧸ N) H (QuotientGroup.mk w) (fg_quotient_F2 N) hTF hRH hwne hpar
      have hg₀_ne : g₀ ≠ 1 := by
        rintro rfl
        exact hg₀_lox 1 (Subgroup.one_mem H) (IsConj.refl 1)
      obtain ⟨ea, hea⟩ := exists_powersEquiv hTF (QuotientGroup.mk a0 : F2 ⧸ N) ha1
      obtain ⟨eg, heg⟩ := exists_powersEquiv hTF g₀ hg₀_ne
      let φ₀ : Subgroup.zpowers g₀ ≃* Subgroup.zpowers (QuotientGroup.mk a0 : F2 ⧸ N) :=
        eg.symm.trans ea
      have hφ₀ : (φ₀ ⟨g₀, Subgroup.mem_zpowers g₀⟩ : F2 ⧸ N) = QuotientGroup.mk a0 := by
        rw [← heg]
        change (ea (eg.symm (eg (Multiplicative.ofAdd (1 : ℤ)))) : F2 ⧸ N) = QuotientGroup.mk a0
        rw [MulEquiv.symm_apply_apply]
        exact congrArg Subtype.val hea
      let E₁ := HNNExtension (F2 ⧸ N) _ _ φ₀
      let i₁ : (F2 ⧸ N) →* E₁ := HNNExtension.of
      have hTF_E₁ : TF E₁ := torsion_free_hnn (F2 ⧸ N) _ _ φ₀ hTF
      obtain ⟨hRH_E₁, hSuit_E₁⟩ :=
        h3 (F2 ⧸ N) H g₀ (QuotientGroup.mk a0) (fg_quotient_F2 N) hTF hRH hSuit haH ha1
          hg₀_lox hg₀_prim φ₀
      have hFG_E₁ : Group.FG E₁ := fg_hnn_of_fg φ₀ (fg_quotient_F2 N)
      obtain ⟨K₁, instK₁, η₁, hη₁_surj, hη₁t, hη₁_inj, hTF_K₁, hRH_K₁, hSuit_K₁⟩ :=
        h4 E₁ (H.map i₁) i₁.range HNNExtension.t hFG_E₁ hTF_E₁ hRH_E₁ hSuit_E₁
      have haE₁ : i₁ (QuotientGroup.mk a0) ∈ H.map i₁ := ⟨QuotientGroup.mk a0, haH, rfl⟩
      obtain ⟨N₁, hle₁, hInv₁, hconj₁⟩ :=
        pull_back N _ _ φ₀ (H.map i₁) K₁ η₁ hη₁_surj hη₁t hη₁_inj hTF_K₁ hRH_K₁ hSuit_K₁ haE₁ ha1
      obtain ⟨hN₁_norm, H₁, hTF₁, hRH₁, hSuit₁, haH₁, ha1₁⟩ := hInv₁
      have : N₁.Normal := hN₁_norm
      have hconj_w_ar : IsConj (QuotientGroup.mk w : F2 ⧸ N₁) ((QuotientGroup.mk a0 : F2 ⧸ N₁) ^ r) := by
        have hc_E₁ : IsConj (η₁ (i₁ (QuotientGroup.mk w))) (η₁ (i₁ ((QuotientGroup.mk a0) ^ r))) := by
          refine isConj_iff.mpr ⟨η₁ HNNExtension.t, ?_⟩
          have hh := HNNExtension.equiv_eq_conj (φ := φ₀) ⟨g₀, Subgroup.mem_zpowers g₀⟩
          rw [hφ₀] at hh
          have hpow : HNNExtension.t * i₁ (g₀ ^ r) * HNNExtension.t⁻¹ =
              i₁ ((QuotientGroup.mk a0 : F2 ⧸ N) ^ r) := by
            rw [map_zpow, map_zpow, ← conj_zpow]
            exact congrArg (· ^ r) hh.symm
          rw [hwr]
          simpa [map_mul, map_inv] using congrArg η₁ hpow
        have htmp := hconj₁ w ((QuotientGroup.mk a0) ^ r) hc_E₁ hN₁_norm
        set w1 := Classical.choose (QuotientGroup.mk_surjective ((QuotientGroup.mk a0 : F2 ⧸ N) ^ r))
        have hw1' : (QuotientGroup.mk w1 : F2 ⧸ N) = QuotientGroup.mk (a0 ^ r) := by
          simpa [QuotientGroup.mk_zpow] using
            Classical.choose_spec (QuotientGroup.mk_surjective ((QuotientGroup.mk a0 : F2 ⧸ N) ^ r))
        have hdiff : w1⁻¹ * a0 ^ r ∈ N := (QuotientGroup.eq).mp hw1'
        have heq1 : (QuotientGroup.mk w1 : F2 ⧸ N₁) = (QuotientGroup.mk a0 : F2 ⧸ N₁) ^ r := by
          simpa [QuotientGroup.mk_zpow] using (QuotientGroup.eq).mpr (hle₁ hdiff)
        rwa [heq1] at htmp
      have har_mem : (QuotientGroup.mk a0 : F2 ⧸ N₁) ^ r ∈ H₁ := Subgroup.zpow_mem H₁ haH₁ r
      have har_ne : (QuotientGroup.mk a0 : F2 ⧸ N₁) ^ r ≠ 1 := by
        intro h0
        have hinj := zpow_injective hTF₁ ha1₁
        exact hr (hinj (h0.trans (zpow_zero _).symm))
      obtain ⟨N', hle₂, hInv', u, hu⟩ :=
        parabolic_step N₁ hN₁_norm H₁ hTF₁ hRH₁ hSuit₁ haH₁ ha1₁ w
          ((QuotientGroup.mk a0 : F2 ⧸ N₁) ^ r) har_mem har_ne hconj_w_ar
      exact ⟨N', le_trans hle₁ hle₂, hInv', Or.inr ⟨u, hu⟩⟩
  -- Enumerate `F2` and build the ascending chain `N : ℕ → Subgroup F2`
  have : Countable F2 :=
    Function.Injective.countable (f := FreeGroup.toWord) FreeGroup.toWord_injective
  obtain ⟨enum, henum⟩ := exists_surjective_nat F2
  let recChain : ℕ → {N : Subgroup F2 // Inv N} :=
    Nat.rec ⟨⊥, hbase⟩ fun k acc =>
      let hex := hstep acc.1 acc.2 (enum k)
      ⟨Classical.choose hex, (Classical.choose_spec hex).2.1⟩
  let N : ℕ → Subgroup F2 := fun k => (recChain k).1
  have hN_inv : ∀ k, Inv (N k) := fun k => (recChain k).2
  have hN_step : ∀ k, N k ≤ N (k + 1) ∧
      (enum k ∈ N k ∨ ∃ u : F2, u * enum k * u⁻¹ * a0⁻¹ ∈ N (k + 1)) := by
    intro k
    have hspec := Classical.choose_spec (hstep (recChain k).1 (recChain k).2 (enum k))
    exact ⟨hspec.1, hspec.2.2⟩
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun k => (hN_step k).1
  have hN_dir : Directed (· ≤ ·) N := hN_mono.directed_le
  -- Direct limit `G = F2 ⧸ (⨆ k, N k)`
  let Ninf : Subgroup F2 := ⨆ k, N k
  have hNinf_mem : ∀ x : F2, x ∈ Ninf ↔ ∃ k, x ∈ N k :=
    fun x => Subgroup.mem_iSup_of_directed hN_dir
  have hNinf_norm : Ninf.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, hk⟩ := (hNinf_mem x).mp hx
    obtain ⟨hNk_norm, _⟩ := hN_inv k
    exact (hNinf_mem _).mpr ⟨k, hNk_norm.conj_mem x hk g⟩
  have : Ninf.Normal := hNinf_norm
  have ha_ne : (QuotientGroup.mk a0 : F2 ⧸ Ninf) ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (hNinf_mem a0).mp ((QuotientGroup.eq_one_iff a0).mp h1)
    obtain ⟨hNk_norm, _, _, _, _, _, ha_nk⟩ := hN_inv k
    have : (N k).Normal := hNk_norm
    exact ha_nk ((QuotientGroup.eq_one_iff a0).mpr hk)
  have hinf : Infinite (F2 ⧸ Ninf) := by
    refine Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ n) ?_
    intro m n hmn
    by_contra hne
    have hpow : ∃ d : ℕ, d ≠ 0 ∧ (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ d = 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨n - m, by omega, ?_⟩
        have h1 : (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ m *
            (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ (n - m) =
            (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ m * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact hmn.symm
        exact mul_left_cancel h1
      · refine ⟨m - n, by omega, ?_⟩
        have h1 : (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ n *
            (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ (m - n) =
            (QuotientGroup.mk a0 : F2 ⧸ Ninf) ^ n * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
          exact hmn
        exact mul_left_cancel h1
    obtain ⟨d, hd, hpd⟩ := hpow
    have hmem : a0 ^ d ∈ Ninf :=
      (QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_pow] using hpd)
    obtain ⟨k, hk⟩ := (hNinf_mem _).mp hmem
    obtain ⟨hNk_norm, _, hTF_k, _, _, _, ha_nk⟩ := hN_inv k
    have : (N k).Normal := hNk_norm
    have hpk : (QuotientGroup.mk a0 : F2 ⧸ N k) ^ d = 1 := by
      simpa [QuotientGroup.mk_pow] using (QuotientGroup.eq_one_iff _).mpr hk
    exact ha_nk (hTF_k _ d hd hpk)
  refine ⟨F2 ⧸ Ninf, inferInstance, hinf, fg_quotient_F2 Ninf, QuotientGroup.mk a0, ha_ne, ?_⟩
  intro g hg
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨k, rfl⟩ := henum w
  have hw_not_inf : enum k ∉ Ninf := fun h => hg ((QuotientGroup.eq_one_iff _).mpr h)
  have hw_not_k : enum k ∉ N k := fun h => hw_not_inf ((hNinf_mem _).mpr ⟨k, h⟩)
  rcases (hN_step k).2 with hmem | ⟨u, hu⟩
  · exact False.elim (hw_not_k hmem)
  · refine isConj_iff.mpr ⟨QuotientGroup.mk u, ?_⟩
    have hmem' : u * enum k * u⁻¹ * a0⁻¹ ∈ Ninf := (hNinf_mem _).mpr ⟨k + 1, hu⟩
    have h1 : (QuotientGroup.mk (u * enum k * u⁻¹ * a0⁻¹) : F2 ⧸ Ninf) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem'
    have h2 : (QuotientGroup.mk u : F2 ⧸ Ninf) * QuotientGroup.mk (enum k) *
        (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk a0 : F2 ⧸ Ninf)⁻¹ = 1 := by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h1
    exact mul_inv_eq_one.mp h2

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1
