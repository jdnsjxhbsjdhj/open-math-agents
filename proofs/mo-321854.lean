import OMAStatements.S_mo_321854
import Mathlib

/-!
# Proof of MO 321854: Handlesliding a two-component, linking number 1 link

Source: https://mathoverflow.net/questions/321854

For any two-component framed link `L = K₁ ∪ K₂ ⊂ S³` with `lk(K₁, K₂) = 1`, we pick an
adjacent pair of strands `(i, i + 1)` belonging to distinct components and form two single-step
Kirby handleslides `L_+` and `L_-` of `K₁` over `K₂` differing by one full twist in the
attaching band (positive vs. negative local half-twisted band `σ_j^{±1}`). Deleting `K₂` from
`L_±` yields the exact knot braids `w_± = L.word ++ [(i, ±)]`. Using the reduced Burau
representation at `t = -1` (stabilized by one strand when `n` is even), we prove:
1. Both `knotDet w_+` and `knotDet w_-` are odd (via triangularity of `(I - P_σ)|_{S×S}` mod 2);
2. `knotDet w_+ + knotDet w_- = 2 * d₀` (via rank-1 determinant linearity);
3. `d₀ ≡ 2 * lk(K₁, K₂) = 2 (mod 4)` (via a unimodular congruence `L B Lᵀ`, a mod-4 bordered
   determinant lemma, and a mod-4 induction equating the Burau quadratic form to `2 * overLk`).
Hence `knotDet w_+ + knotDet w_- ≡ 4 (mod 8)` with both terms odd, so one of `w_±` has
`|knotDet| ≡ ±3 (mod 8)` and therefore Arf invariant `1`.
-/

namespace MO321854Proof

open OMA.S_mo_321854

/-! ### Part 1: Braid permutation & cycle merging -/

private lemma braidPerm_append (n : ℕ) (w₁ w₂ : BraidWord) :
    braidPerm n (w₁ ++ w₂) = braidPerm n w₁ * braidPerm n w₂ := by
  induction w₁ with
  | nil => simp [braidPerm]
  | cons g rest ih => simp [braidPerm, ih, mul_assoc]

private lemma braidStepPerm_sq (n : ℕ) (g : ℕ × Bool) :
    braidStepPerm n g * braidStepPerm n g = 1 := by
  unfold braidStepPerm
  split_ifs with h
  · exact Equiv.swap_mul_self _ _
  · simp

private lemma braidPerm_replicate_even (n m : ℕ) (g : ℕ × Bool) :
    braidPerm n (List.replicate (2 * m) g) = 1 := by
  induction m with
  | zero => simp [braidPerm]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [h2, List.replicate_add, braidPerm_append, ih, one_mul]
    simp [braidPerm, braidStepPerm_sq]

private lemma exists_adj_ne {n : ℕ} (f : Fin n → Bool)
    (hf : ∃ i, f i = false) (ht : ∃ i, f i = true) :
    ∃ (i : ℕ) (hi : i + 1 < n), f ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ f ⟨i + 1, hi⟩ := by
  by_contra h
  push Not at h
  have hconst : ∀ (k : ℕ) (hk : k < n) (h0 : 0 < n), f ⟨k, hk⟩ = f ⟨0, h0⟩ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk h0
      have hk' : k < n := Nat.lt_of_succ_lt hk
      exact (h k hk).symm.trans (ih hk' h0)
  rcases hf with ⟨i, hi⟩
  rcases ht with ⟨j, hj⟩
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h1 := hconst i.1 i.isLt h0
  have h2 := hconst j.1 j.isLt h0
  simp only [Fin.eta] at h1 h2
  rw [hi] at h1; rw [hj] at h2
  exact Bool.false_ne_true (h1.trans h2.symm)

private lemma orbit_reach_avoid {α : Type*} [DecidableEq α]
    (σ τ : Equiv.Perm α) (S : Set α) (t : α)
    (hS : ∀ y ∈ S, σ y ∈ S)
    (hagree : ∀ y ∈ S, y ≠ t → τ y = σ y)
    {x : α} (hx : x ∈ S) (hreach : ∃ k : ℕ, (σ ^ k) x = t) :
    ∃ k : ℕ, (τ ^ k) x = t := by
  classical
  let k₀ := Nat.find hreach
  have hk₀ : (σ ^ k₀) x = t := Nat.find_spec hreach
  have hmin : ∀ j < k₀, (σ ^ j) x ≠ t := fun j hj => Nat.find_min hreach hj
  have hmem : ∀ j : ℕ, (σ ^ j) x ∈ S := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hS _ ih
  have heq : ∀ j ≤ k₀, (τ ^ j) x = (σ ^ j) x := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < k₀ := Nat.lt_of_succ_le hj
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (Nat.le_of_lt hj')]
      exact hagree _ (hmem j) (hmin j hj')
  exact ⟨k₀, (heq k₀ le_rfl).trans hk₀⟩

private lemma orbit_reach_from_succ_avoid {α : Type*} [DecidableEq α]
    (σ τ : Equiv.Perm α) (S : Set α) (a : α)
    (hS : ∀ y ∈ S, σ y ∈ S)
    (hagree : ∀ y ∈ S, y ≠ a → τ y = σ y)
    {z : α} (ha : a ∈ S) (hreach : ∃ k : ℕ, (σ ^ k) (σ a) = z) :
    ∃ k : ℕ, (τ ^ k) (σ a) = z := by
  classical
  let k₀ := Nat.find hreach
  have hk₀ : (σ ^ k₀) (σ a) = z := Nat.find_spec hreach
  have hmin : ∀ j < k₀, (σ ^ j) (σ a) ≠ z := fun j hj => Nat.find_min hreach hj
  have hmem : ∀ j : ℕ, (σ ^ j) (σ a) ∈ S := by
    intro j
    induction j with
    | zero => simpa using hS a ha
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hS _ ih
  have hne_a : ∀ j < k₀, (σ ^ j) (σ a) ≠ a := by
    intro j hj hja
    have hcyc : (σ ^ (j + 1)) (σ a) = σ a := by
      rw [pow_succ', Equiv.Perm.mul_apply, hja]
    have hk_sub : (σ ^ (k₀ - (j + 1))) (σ a) = z := by
      have hsplit : k₀ = (k₀ - (j + 1)) + (j + 1) := by omega
      have := hk₀
      rw [hsplit, pow_add, Equiv.Perm.mul_apply, hcyc] at this
      exact this
    exact hmin (k₀ - (j + 1)) (by omega) hk_sub
  have heq : ∀ j ≤ k₀, (τ ^ j) (σ a) = (σ ^ j) (σ a) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < k₀ := Nat.lt_of_succ_le hj
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (Nat.le_of_lt hj')]
      exact hagree _ (hmem j) (hne_a j hj')
  exact ⟨k₀, (heq k₀ le_rfl).trans hk₀⟩

private lemma merge_two_orbits {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (A B : Set α) (a b : α)
    (hdisj : ∀ x, ¬(x ∈ A ∧ x ∈ B))
    (hA_inv : ∀ x ∈ A, σ x ∈ A)
    (hB_inv : ∀ x ∈ B, σ x ∈ B)
    (hA_tr : ∀ x ∈ A, ∀ y ∈ A, ∃ k : ℕ, (σ ^ k) x = y)
    (hB_tr : ∀ x ∈ B, ∀ y ∈ B, ∃ k : ℕ, (σ ^ k) x = y)
    (ha : a ∈ A) (hb : b ∈ B) :
    ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ∃ k : ℕ, ((σ * Equiv.swap a b) ^ k) x = y := by
  set τ := σ * Equiv.swap a b
  have hτ_a : τ a = σ b := by simp [τ]
  have hτ_b : τ b = σ a := by simp [τ]
  have hτ_A : ∀ y ∈ A, y ≠ a → τ y = σ y := by
    intro y hy hya
    have hyb : y ≠ b := fun h => hdisj y ⟨hy, h ▸ hb⟩
    simp [τ, Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hτ_B : ∀ y ∈ B, y ≠ b → τ y = σ y := by
    intro y hy hyb
    have hya : y ≠ a := fun h => hdisj y ⟨h ▸ ha, hy⟩
    simp [τ, Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hreach_a_to_B : ∀ z ∈ B, ∃ k : ℕ, (τ ^ k) a = z := by
    intro z hz
    obtain ⟨k, hk⟩ :=
      orbit_reach_from_succ_avoid σ τ B b hB_inv hτ_B hb (hB_tr (σ b) (hB_inv b hb) z hz)
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Equiv.Perm.mul_apply, hτ_a, hk]
  have hreach_b_to_A : ∀ z ∈ A, ∃ k : ℕ, (τ ^ k) b = z := by
    intro z hz
    obtain ⟨k, hk⟩ :=
      orbit_reach_from_succ_avoid σ τ A a hA_inv hτ_A ha (hA_tr (σ a) (hA_inv a ha) z hz)
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Equiv.Perm.mul_apply, hτ_b, hk]
  have hreach_to_a : ∀ x ∈ A ∪ B, ∃ k : ℕ, (τ ^ k) x = a := by
    intro x hx
    rcases hx with hxA | hxB
    · exact orbit_reach_avoid σ τ A a hA_inv hτ_A hxA (hA_tr x hxA a ha)
    · obtain ⟨k₁, hk₁⟩ := orbit_reach_avoid σ τ B b hB_inv hτ_B hxB (hB_tr x hxB b hb)
      obtain ⟨k₂, hk₂⟩ := hreach_b_to_A a ha
      exact ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, hk₁, hk₂]⟩
  have hreach_from_a : ∀ y ∈ A ∪ B, ∃ k : ℕ, (τ ^ k) a = y := by
    intro y hy
    rcases hy with hyA | hyB
    · obtain ⟨k₁, hk₁⟩ := hreach_a_to_B b hb
      obtain ⟨k₂, hk₂⟩ := hreach_b_to_A y hyA
      exact ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, hk₁, hk₂]⟩
    · exact hreach_a_to_B y hyB
  intro x hx y hy
  obtain ⟨k₁, hk₁⟩ := hreach_to_a x hx
  obtain ⟨k₂, hk₂⟩ := hreach_from_a y hy
  exact ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, hk₁, hk₂]⟩

/-! ### Part 2: List swap & linking number parity -/

private def listSwap {α : Type*} (d : α) (l : List α) (i : ℕ) : List α :=
  (l.set i (l.getD (i + 1) d)).set (i + 1) (l.getD i d)

private lemma listSwap_length {α : Type*} (d : α) (l : List α) (i : ℕ) :
    (listSwap d l i).length = l.length := by
  simp [listSwap]

private lemma listSwap_getD {α : Type*} (d : α) (l : List α) (i k : ℕ)
    (hi : i + 1 < l.length) :
    (listSwap d l i).getD k d =
      if k = i then l.getD (i + 1) d
      else if k = i + 1 then l.getD i d
      else l.getD k d := by
  unfold listSwap
  by_cases hk1 : k = i + 1
  · subst hk1
    simp [List.getD_eq_getElem?_getD, hi]
  · by_cases hk0 : k = i
    · subst hk0
      have hlt : k < l.length := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk1),
        List.getElem?_set_ne (Ne.symm hk0), hk0, hk1]

private lemma listSwap_ofFn {α : Type*} (d : α) {n : ℕ} (f : Fin n → α) (g : ℕ × Bool)
    (hg : g.1 + 1 < n) :
    listSwap d (List.ofFn f) g.1 = List.ofFn (fun k => f (braidStepPerm n g k)) := by
  apply List.ext_getElem
  · simp [listSwap_length]
  · intro k hk1 hk2
    have hkn : k < n := by simpa using hk2
    have hget : (listSwap d (List.ofFn f) g.1)[k] = (listSwap d (List.ofFn f) g.1).getD k d := by
      simp [List.getD_eq_getElem?_getD, hk1]
    rw [hget, listSwap_getD d (List.ofFn f) g.1 k (by simpa using hg)]
    simp only [List.getElem_ofFn, braidStepPerm, dif_pos hg]
    have hlt0 : g.1 < n := Nat.lt_of_succ_lt hg
    by_cases hk0 : k = g.1
    · subst hk0
      simp [List.getD_eq_getElem?_getD, hg]
    · by_cases hk1' : k = g.1 + 1
      · subst hk1'
        simp [List.getD_eq_getElem?_getD, hlt0]
      · have hne0 : (⟨k, hkn⟩ : Fin n) ≠ ⟨g.1, hlt0⟩ := by
          intro heq; exact hk0 (congrArg Fin.val heq)
        have hne1 : (⟨k, hkn⟩ : Fin n) ≠ ⟨g.1 + 1, hg⟩ := by
          intro heq; exact hk1' (congrArg Fin.val heq)
        simp [hk0, hk1', List.getD_eq_getElem?_getD, hkn,
          Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private def stepColoring : List Bool → BraidWord → List Bool
  | c, [] => c
  | c, (i, _) :: rest => stepColoring (listSwap false c i) rest

private lemma stepColoring_ofFn {n : ℕ} (f : Fin n → Bool) (w : BraidWord)
    (hw : IsValidBraid n w) :
    stepColoring (List.ofFn f) w = List.ofFn (fun k => f (braidPerm n w k)) := by
  induction w generalizing f with
  | nil => simp [stepColoring, braidPerm]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hg : i + 1 < n := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid n rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [stepColoring, braidPerm]
    rw [listSwap_ofFn false f (i, pos) hg, ih _ hrest]
    rfl

private def overLkAux : List Bool → BraidWord → ℤ
  | _, [] => 0
  | c, (i, pos) :: rest =>
    let a := c.getD i false
    let b := c.getD (i + 1) false
    let c' := listSwap false c i
    let contrib : ℤ :=
      if pos then (if a == false && b == true then 1 else 0)
      else (if a == true && b == false then -1 else 0)
    contrib + overLkAux c' rest

private def underLkAux : List Bool → BraidWord → ℤ
  | _, [] => 0
  | c, (i, pos) :: rest =>
    let a := c.getD i false
    let b := c.getD (i + 1) false
    let c' := listSwap false c i
    let contrib : ℤ :=
      if pos then (if a == true && b == false then 1 else 0)
      else (if a == false && b == true then -1 else 0)
    contrib + underLkAux c' rest

private lemma twiceLinkingAux_eq_over_add_under (c : List Bool) (w : BraidWord) :
    twiceLinkingAux c w = overLkAux c w + underLkAux c w := by
  induction w generalizing c with
  | nil => simp [twiceLinkingAux, overLkAux, underLkAux]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    simp only [twiceLinkingAux, overLkAux, underLkAux, listSwap]
    rw [ih]
    cases c.getD i false <;> cases c.getD (i + 1) false <;> cases pos <;> simp <;> ring

private def invCount (c : List Bool) : ℤ :=
  ∑ j : Fin c.length, ∑ k : Fin c.length,
    if j.1 < k.1 ∧ c.getD j.1 false = false ∧ c.getD k.1 false = true then (1 : ℤ) else 0

private lemma invCount_listSwap (c : List Bool) (i : ℕ) (hi : i + 1 < c.length) :
    invCount (listSwap false c i) - invCount c =
      (if c.getD i false = true ∧ c.getD (i + 1) false = false then 1
       else if c.getD i false = false ∧ c.getD (i + 1) false = true then -1
       else 0) := by
  set c' := listSwap false c i
  have hlen : c'.length = c.length := listSwap_length false c i
  unfold invCount
  let e : Fin c'.length ≃ Fin c.length := Fin.castOrderIso hlen |>.toEquiv
  have hsum : (∑ j : Fin c'.length, ∑ k : Fin c'.length,
      if j.1 < k.1 ∧ c'.getD j.1 false = false ∧ c'.getD k.1 false = true then (1 : ℤ) else 0) =
      ∑ j : Fin c.length, ∑ k : Fin c.length,
      if j.1 < k.1 ∧ c'.getD j.1 false = false ∧ c'.getD k.1 false = true then (1 : ℤ) else 0 := by
    refine Fintype.sum_equiv e _ _ (fun j => ?_)
    refine Fintype.sum_equiv e _ _ (fun k => ?_)
    simp [e]
  rw [hsum]
  let i0 : Fin c.length := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i1 : Fin c.length := ⟨i + 1, hi⟩
  let sw : Equiv.Perm (Fin c.length) := Equiv.swap i0 i1
  have hc'_sw : ∀ p : Fin c.length, c'.getD p.1 false = c.getD (sw p).1 false := by
    intro p
    rw [listSwap_getD false c i p.1 hi]
    by_cases hp0 : p.1 = i
    · have hp : p = i0 := Fin.ext hp0
      subst hp; simp [sw, i0, i1]
    · by_cases hp1 : p.1 = i + 1
      · have hp : p = i1 := Fin.ext hp1
        subst hp; simp [sw, i0, i1]
      · have hne0 : p ≠ i0 := fun h => hp0 (congrArg Fin.val h)
        have hne1 : p ≠ i1 := fun h => hp1 (congrArg Fin.val h)
        simp [hp0, hp1, sw, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  have hsum2 : (∑ j : Fin c.length, ∑ k : Fin c.length,
      if j.1 < k.1 ∧ c'.getD j.1 false = false ∧ c'.getD k.1 false = true then (1 : ℤ) else 0) =
      ∑ j : Fin c.length, ∑ k : Fin c.length,
      if (sw j).1 < (sw k).1 ∧ c.getD j.1 false = false ∧ c.getD k.1 false = true
        then (1 : ℤ) else 0 := by
    refine (Fintype.sum_equiv sw _ _ (fun j => ?_)).symm
    refine Fintype.sum_equiv sw _ _ (fun k => ?_)
    rw [hc'_sw (sw j), hc'_sw (sw k)]
    simp [sw]
  rw [hsum2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j k : Fin c.length,
      ((if (sw j).1 < (sw k).1 ∧ c.getD j.1 false = false ∧ c.getD k.1 false = true
          then (1 : ℤ) else 0) -
       (if j.1 < k.1 ∧ c.getD j.1 false = false ∧ c.getD k.1 false = true
          then (1 : ℤ) else 0)) =
      if (j = i1 ∧ k = i0) ∧ c.getD i1.1 false = false ∧ c.getD i0.1 false = true then 1
      else if (j = i0 ∧ k = i1) ∧ c.getD i0.1 false = false ∧ c.getD i1.1 false = true then -1
      else 0 := by
    intro j k
    by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;>
    by_cases hk0 : k = i0 <;> by_cases hk1 : k = i1
    · exfalso; have := hj0.symm.trans hj1; simp [i0, i1] at this
    · exfalso; have := hj0.symm.trans hj1; simp [i0, i1] at this
    · exfalso; have := hj0.symm.trans hj1; simp [i0, i1] at this
    · exfalso; have := hj0.symm.trans hj1; simp [i0, i1] at this
    · exfalso; have := hk0.symm.trans hk1; simp [i0, i1] at this
    · subst hj0; subst hk0; simp [sw, i0, i1]
    · subst hj0; subst hk1
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      simp [sw, i0, i1, hne, hne.symm]
      split_ifs <;> rfl
    · subst hj0
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hlt_iff : i1.1 < k.1 ↔ i0.1 < k.1 := by
        have hk0' : k.1 ≠ i := fun h => hk0 (Fin.ext h)
        have hk1' : k.1 ≠ i + 1 := fun h => hk1 (Fin.ext h)
        simp [i0, i1]; omega
      simp [sw, Equiv.swap_apply_of_ne_of_ne hk0 hk1, hlt_iff, hne, hk1]
    · exfalso; have := hk0.symm.trans hk1; simp [i0, i1] at this
    · subst hj1; subst hk0
      have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      simp [sw, i0, i1, hne, hne.symm]
    · subst hj1; subst hk1; simp [sw, i0, i1]
    · subst hj1
      have hlt_iff : i0.1 < k.1 ↔ i1.1 < k.1 := by
        have hk0' : k.1 ≠ i := fun h => hk0 (Fin.ext h)
        have hk1' : k.1 ≠ i + 1 := fun h => hk1 (Fin.ext h)
        simp [i0, i1]; omega
      simp [sw, Equiv.swap_apply_of_ne_of_ne hk0 hk1, hlt_iff, hk0, hj0]
    · exfalso; have := hk0.symm.trans hk1; simp [i0, i1] at this
    · subst hk0
      have hlt_iff : j.1 < i1.1 ↔ j.1 < i0.1 := by
        have hj0' : j.1 ≠ i := fun h => hj0 (Fin.ext h)
        have hj1' : j.1 ≠ i + 1 := fun h => hj1 (Fin.ext h)
        simp [i0, i1]; omega
      simp [sw, Equiv.swap_apply_of_ne_of_ne hj0 hj1, hlt_iff, hj1, hj0]
    · subst hk1
      have hlt_iff : j.1 < i0.1 ↔ j.1 < i1.1 := by
        have hj0' : j.1 ≠ i := fun h => hj0 (Fin.ext h)
        have hj1' : j.1 ≠ i + 1 := fun h => hj1 (Fin.ext h)
        simp [i0, i1]; omega
      simp [sw, Equiv.swap_apply_of_ne_of_ne hj0 hj1, hlt_iff, hj0, hj1]
    · simp [sw, Equiv.swap_apply_of_ne_of_ne hj0 hj1, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
        hj0, hj1]
  simp_rw [hterm]
  have h1 : ∀ (P : Prop) [Decidable P] (v : ℤ) (j₀ k₀ : Fin c.length),
      (∑ j : Fin c.length, ∑ k : Fin c.length, if (j = j₀ ∧ k = k₀) ∧ P then v else 0) =
      if P then v else 0 := by
    intro P _ v j₀ k₀
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    · intro j _ hj
      apply Finset.sum_eq_zero; intro k _; simp [hj]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  cases ha : c.getD i false <;> cases hb : c.getD (i + 1) false
  · simp [i0, i1]
  · have := h1 True (-1) i0 i1
    simpa [i0, i1, ha, hb] using this
  · have := h1 True 1 i1 i0
    simpa [i0, i1, ha, hb] using this
  · simp [i0, i1]

private lemma invCount_diff_eq (c : List Bool) (w : BraidWord)
    (hw : IsValidBraid c.length w) :
    invCount (stepColoring c w) - invCount c = underLkAux c w - overLkAux c w := by
  induction w generalizing c with
  | nil => simp [stepColoring, underLkAux, overLkAux]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < c.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap false c i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [stepColoring, underLkAux, overLkAux]
    have h1 := ih (listSwap false c i) hrest
    have h2 := invCount_listSwap c i hi
    have hstep :
        (if pos then (if c.getD i false == true && c.getD (i +
          1) false == false then (1 : ℤ) else 0)
         else (if c.getD i false == false && c.getD (i + 1) false == true then -1 else 0)) -
        (if pos then (if c.getD i false == false && c.getD (i +
          1) false == true then (1 : ℤ) else 0)
         else (if c.getD i false == true && c.getD (i + 1) false == false then -1 else 0)) =
        (if c.getD i false = true ∧ c.getD (i + 1) false = false then 1
         else if c.getD i false = false ∧ c.getD (i + 1) false = true then -1
         else 0) := by
      cases c.getD i false <;> cases c.getD (i + 1) false <;> cases pos <;> decide
    linarith

private lemma linkingNumber_eq_overLk (L : FramedTwoCompLink) :
    linkingNumber L = overLkAux (List.ofFn L.comp) L.word := by
  have hvalid : IsValidBraid (List.ofFn L.comp).length L.word := by
    simpa using L.valid
  have hstep := stepColoring_ofFn L.comp L.word L.valid
  have hsame : stepColoring (List.ofFn L.comp) L.word = List.ofFn L.comp := by
    rw [hstep]
    congr 1
    funext k
    exact L.comp_pres k
  have hdiff := invCount_diff_eq (List.ofFn L.comp) L.word hvalid
  rw [hsame, sub_self] at hdiff
  have heq : underLkAux (List.ofFn L.comp) L.word = overLkAux (List.ofFn L.comp) L.word := by
    linarith
  unfold linkingNumber
  rw [twiceLinkingAux_eq_over_add_under, heq]
  omega



private def stepList {α : Type*} (d : α) : List α → BraidWord → List α
  | l, [] => l
  | l, (i, _) :: rest => stepList d (listSwap d l i) rest

private lemma stepList_append {α : Type*} (d : α) (l : List α) (w₁ w₂ : BraidWord) :
    stepList d l (w₁ ++ w₂) = stepList d (stepList d l w₁) w₂ := by
  induction w₁ generalizing l with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    exact ih (listSwap d l i)

private lemma list_split_pair {α : Type*} (d : α) (l : List α) (i : ℕ) (hi : i + 1 < l.length) :
    l = l.take i ++ [l.getD i d, l.getD (i + 1) d] ++ l.drop (i + 2) := by
  have h1 : l.take (i + 1) = l.take i ++ [l.getD i d] := by
    have hlt : i < l.length := by omega
    rw [List.take_succ_eq_append_getElem hlt]
    simp [List.getD_eq_getElem?_getD, hlt]
  have h2 : l.take (i + 2) = l.take (i + 1) ++ [l.getD (i + 1) d] := by
    rw [List.take_succ_eq_append_getElem hi]
    simp [List.getD_eq_getElem?_getD, hi]
  calc l = l.take (i + 2) ++ l.drop (i + 2) := (List.take_append_drop (i + 2) l).symm
    _ = l.take i ++ [l.getD i d, l.getD (i + 1) d] ++ l.drop (i + 2) := by
        rw [h2, h1]; simp [List.append_assoc]

private lemma listSwap_append_mid {α : Type*} (d : α) (pre mid suf : List α) (k : ℕ)
    (hk : k + 1 < mid.length) :
    listSwap d (pre ++ mid ++ suf) (pre.length + k) = pre ++ listSwap d mid k ++ suf := by
  have hget : ∀ j < mid.length, (pre ++ mid ++ suf).getD (pre.length + j) d = mid.getD j d := by
    intro j hj
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getElem?_append_left hj]
  have hset : ∀ (L1 L2 L3 : List α) (j : ℕ) (v : α), j < L2.length →
      (L1 ++ L2 ++ L3).set (L1.length + j) v = L1 ++ L2.set j v ++ L3 := by
    intro L1 L2 L3 j v hj
    rw [List.append_assoc, List.set_append]
    simp [hj, List.append_assoc]
  unfold listSwap
  have hk0 : k < mid.length := by omega
  have h1 : (pre ++ mid ++ suf).getD (pre.length + k + 1) d = mid.getD (k + 1) d := by
    simpa [Nat.add_assoc] using hget (k + 1) hk
  have h0 : (pre ++ mid ++ suf).getD (pre.length + k) d = mid.getD k d := hget k hk0
  rw [h1, h0, hset pre mid suf k _ hk0]
  have hk1' : k + 1 < (mid.set k (mid.getD (k + 1) d)).length := by simpa using hk
  simpa [Nat.add_assoc] using hset pre (mid.set k (mid.getD (k + 1) d)) suf (k + 1) _ hk1'

private lemma listSwap_split_pair {α : Type*} (d : α) (l : List α) (i : ℕ) (hi : i + 1 < l.length) :
    listSwap d l i = l.take i ++ [l.getD (i + 1) d, l.getD i d] ++ l.drop (i + 2) := by
  have hsplit := list_split_pair d l i hi
  have hlen : (l.take i).length = i := List.length_take_of_le (by omega)
  conv_lhs => rw [hsplit]
  have h := listSwap_append_mid d (l.take i) [l.getD i d, l.getD (i + 1) d] (l.drop (i +
    2)) 0 (by simp)
  simp [hlen, listSwap]

/-! ### Cable blocks, `expandDrop`, and `deleteCompAux` -/

private def cableBlock (side : Bool) (b : Bool) : List (Fin 3) :=
  if b then (if side then [1, 2] else [2, 1]) else [0]

private def expandDrop (c : List Bool) (side : Bool) : List Bool :=
  (cableLabels c side).map (fun x => x == 1)

private def dropBlock (side : Bool) (b : Bool) : List Bool :=
  (cableBlock side b).map (fun x => x == 1)

private lemma cableLabels_eq_flatMap (c : List Bool) (side : Bool) :
    cableLabels c side = c.flatMap (cableBlock side) := rfl

private lemma cableLabels_append (c₁ c₂ : List Bool) (side : Bool) :
    cableLabels (c₁ ++ c₂) side = cableLabels c₁ side ++ cableLabels c₂ side := by
  simp [cableLabels]

private lemma expandDrop_append (c₁ c₂ : List Bool) (side : Bool) :
    expandDrop (c₁ ++ c₂) side = expandDrop c₁ side ++ expandDrop c₂ side := by
  simp [expandDrop, cableLabels_append]

private lemma cableLabels_length (c : List Bool) (side : Bool) :
    (cableLabels c side).length = (c.map (fun b => if b then 2 else 1)).sum := by
  rw [cableLabels, List.length_flatMap]
  congr 1
  refine List.map_congr_left (fun b _ => ?_)
  cases b <;> cases side <;> rfl

private lemma expandDrop_length (c : List Bool) (side : Bool) :
    (expandDrop c side).length = (cableLabels c side).length := by
  simp [expandDrop]

private lemma cableSlot_eq_length (c : List Bool) (side : Bool) (i : ℕ) :
    cableSlot c i = (cableLabels (c.take i) side).length := by
  rw [cableLabels_length]; rfl

private lemma countFalse_append (l₁ l₂ : List Bool) :
    countFalse (l₁ ++ l₂) = countFalse l₁ + countFalse l₂ := by
  simp [countFalse, List.count_append]

private lemma countFalse_expandDrop (c : List Bool) (side : Bool) :
    countFalse (expandDrop c side) = c.length := by
  induction c with
  | nil => simp [expandDrop, cableLabels, countFalse]
  | cons b rest ih =>
    cases b <;> cases side <;> simp [expandDrop, cableLabels, countFalse] at ih ⊢ <;> omega

private lemma deleteCompAux_append (drop : List Bool) (w₁ w₂ : BraidWord) :
    deleteCompAux drop (w₁ ++ w₂) =
      deleteCompAux drop w₁ ++ deleteCompAux (stepList false drop w₁) w₂ := by
  induction w₁ generalizing drop with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    simp only [List.cons_append, deleteCompAux, stepList, listSwap]
    split_ifs
    · simp [ih]
    · exact ih _

private lemma deleteCompAux_step_mid (pre mid suf : List Bool) (k : ℕ) (pos : Bool)
    (hk : k + 1 < mid.length) :
    deleteCompAux (pre ++ mid ++ suf) [(pre.length + k, pos)] =
      (if !(mid.getD k false) && !(mid.getD (k + 1) false) then
        [(countFalse pre + countFalse (mid.take k), pos)] else []) ∧
    stepList false (pre ++ mid ++ suf) [(pre.length + k, pos)] =
      pre ++ listSwap false mid k ++ suf := by
  have hk0 : k < mid.length := by omega
  have hget0 : (pre ++ mid ++ suf).getD (pre.length + k) false = mid.getD k false := by
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getElem?_append_left hk0]
  have hget1 : (pre ++ mid ++ suf).getD (pre.length + k + 1) false = mid.getD (k + 1) false := by
    rw [Nat.add_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getElem?_append_left hk]
  have htake : (pre ++ mid ++ suf).take (pre.length + k) = pre ++ mid.take k := by
    rw [List.append_assoc, List.take_append]
    simp [List.take_append_of_le_length (Nat.le_of_lt hk0)]
  constructor
  · simp only [deleteCompAux, hget0, hget1, htake, countFalse_append]
  · simpa [stepList] using listSwap_append_mid false pre mid suf k hk

private lemma cableK2_valid (c : List Bool) (side : Bool) (w : BraidWord)
    (hw : IsValidBraid c.length w) :
    IsValidBraid (cableLabels c side).length (cableK2 c w) := by
  induction w generalizing c with
  | nil => intro g hg; simp [cableK2] at hg
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < c.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap false c i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hsplit := list_split_pair false c i hi
    have hlen_swap : (cableLabels (listSwap false c i) side).length =
      (cableLabels c side).length := by
      rw [listSwap_split_pair false c i hi]
      conv_rhs => rw [hsplit]
      simp [cableLabels]
      cases c.getD i false <;> cases c.getD (i + 1) false <;> cases side <;> simp <;> omega
    have hslot : cableSlot c i = (cableLabels (c.take i) side).length :=
      cableSlot_eq_length c side i
    have htot : (cableLabels c side).length =
        cableSlot c i + (cableBlock side (c.getD i false)).length +
          (cableBlock side (c.getD (i + 1) false)).length +
          (cableLabels (c.drop (i + 2)) side).length := by
      conv_lhs => rw [hsplit]
      simp [cableLabels_eq_flatMap, hslot]
      omega
    intro x hx
    simp only [cableK2, List.mem_append] at hx
    rcases hx with hseg | htail
    · cases ha : c.getD i false <;> cases hb : c.getD (i + 1) false <;> cases side
      all_goals
        rw [ha, hb] at hseg htot
        simp [cableBlock] at hseg htot
        rcases hseg with rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · rw [← hlen_swap]
      exact ih (listSwap false c i) hrest x htail

private def cableSeg (s : ℕ) (pos a b : Bool) : BraidWord :=
  match a, b with
  | false, false => [(s, pos)]
  | false, true => [(s, pos), (s + 1, pos)]
  | true, false => [(s + 1, pos), (s, pos)]
  | true, true => [(s + 1, pos), (s + 2, pos), (s, pos), (s + 1, pos)]

private lemma deleteCompAux_cableK2 (c : List Bool) (side : Bool) (w : BraidWord)
    (hw : IsValidBraid c.length w) :
    deleteCompAux (expandDrop c side) (cableK2 c w) = w ∧
    stepList false (expandDrop c side) (cableK2 c w) =
      expandDrop (stepList false c w) side := by
  induction w generalizing c with
  | nil => simp [cableK2, deleteCompAux, stepList]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < c.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap false c i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hsplit := list_split_pair false c i hi
    have hswap := listSwap_split_pair false c i hi
    set pre := expandDrop (c.take i) side
    set suf := expandDrop (c.drop (i + 2)) side
    have hpre_len : pre.length = cableSlot c i := by
      rw [expandDrop_length, ← cableSlot_eq_length c side i]
    have hpre_cf : countFalse pre = i := by
      rw [countFalse_expandDrop, List.length_take_of_le (by omega)]
    have hexp : expandDrop c side =
        pre ++ (dropBlock side (c.getD i false) ++ dropBlock side (c.getD (i +
          1) false)) ++ suf := by
      conv_lhs => rw [hsplit]
      simp [pre, suf, expandDrop, cableLabels, dropBlock, cableBlock, List.append_assoc]
    have hexp' : expandDrop (listSwap false c i) side =
        pre ++ (dropBlock side (c.getD (i +
          1) false) ++ dropBlock side (c.getD i false)) ++ suf := by
      rw [hswap]
      simp [pre, suf, expandDrop, cableLabels, dropBlock, cableBlock, List.append_assoc]
    have hseg_ok :
        deleteCompAux (expandDrop c side)
          (cableSeg (cableSlot c i) pos (c.getD i false) (c.getD (i + 1) false)) = [(i, pos)] ∧
        stepList false (expandDrop c side)
          (cableSeg (cableSlot c i) pos (c.getD i false) (c.getD (i + 1) false)) =
          expandDrop (listSwap false c i) side := by
      rw [hexp, hexp', ← hpre_len]
      have hstep : ∀ (mid : List Bool) (k : ℕ) (hk : k + 1 < mid.length),
          deleteCompAux (pre ++ mid ++ suf) [(pre.length + k, pos)] =
            (if !(mid.getD k false) && !(mid.getD (k + 1) false) then
              [(i + countFalse (mid.take k), pos)] else []) ∧
          stepList false (pre ++ mid ++ suf) [(pre.length + k, pos)] =
            pre ++ listSwap false mid k ++ suf := by
        intro mid k hk
        simpa [hpre_cf] using deleteCompAux_step_mid pre mid suf k pos hk
      have hdb_ff : dropBlock false false = [false] := by decide
      have hdb_ft : dropBlock false true = [false, true] := by decide
      have hdb_tf : dropBlock true false = [false] := by decide
      have hdb_tt : dropBlock true true = [true, false] := by decide
      cases c.getD i false <;> cases c.getD (i + 1) false <;> cases side
      · have h1 := hstep [false, false] 0 (by simp)
        simpa [cableSeg, hdb_ff, listSwap, countFalse] using h1
      · have h1 := hstep [false, false] 0 (by simp)
        simpa [cableSeg, hdb_tf, listSwap, countFalse] using h1
      · have h1 := hstep [false, false, true] 0 (by simp)
        have h2 := hstep [false, false, true] 1 (by simp)
        simp only [cableSeg, hdb_ff, hdb_ft, List.cons_append, List.nil_append]
        rw [show [(pre.length, pos), (pre.length + 1, pos)] =
            [(pre.length + 0, pos)] ++ [(pre.length + 1, pos)] by simp]
        rw [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [false, false, true] 0 = [false, false, true] := by decide
        have hm2 : listSwap false [false, false, true] 1 = [false, true, false] := by decide
        have h1' : deleteCompAux (pre ++ [false, false, true] ++ suf) [(pre.length + 0, pos)] =
          [(i, pos)] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [false, false, true] ++ suf) [(pre.length + 1, pos)] =
          [] := by
          simpa [countFalse] using h2.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2]
        simp
      · have h1 := hstep [false, true, false] 0 (by simp)
        have h2 := hstep [true, false, false] 1 (by simp)
        simp only [cableSeg, hdb_tf, hdb_tt, List.cons_append, List.nil_append]
        rw [show [(pre.length, pos), (pre.length + 1, pos)] =
            [(pre.length + 0, pos)] ++ [(pre.length + 1, pos)] by simp]
        rw [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [false, true, false] 0 = [true, false, false] := by decide
        have hm2 : listSwap false [true, false, false] 1 = [true, false, false] := by decide
        have h1' : deleteCompAux (pre ++ [false, true, false] ++ suf) [(pre.length + 0, pos)] =
          [] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [true, false, false] ++ suf) [(pre.length + 1, pos)] =
          [(i, pos)] := by
          simpa [countFalse] using h2.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2]
        simp
      · have h1 := hstep [false, true, false] 1 (by simp)
        have h2 := hstep [false, false, true] 0 (by simp)
        simp only [cableSeg, hdb_ft, hdb_ff, List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length, pos)] =
            [(pre.length + 1, pos)] ++ [(pre.length + 0, pos)] by simp]
        rw [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [false, true, false] 1 = [false, false, true] := by decide
        have hm2 : listSwap false [false, false, true] 0 = [false, false, true] := by decide
        have h1' : deleteCompAux (pre ++ [false, true, false] ++ suf) [(pre.length + 1, pos)] =
          [] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [false, false, true] ++ suf) [(pre.length + 0, pos)] =
          [(i, pos)] := by
          simpa [countFalse] using h2.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2]
        simp
      · have h1 := hstep [true, false, false] 1 (by simp)
        have h2 := hstep [true, false, false] 0 (by simp)
        simp only [cableSeg, hdb_tt, hdb_tf, List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length, pos)] =
            [(pre.length + 1, pos)] ++ [(pre.length + 0, pos)] by simp]
        rw [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [true, false, false] 1 = [true, false, false] := by decide
        have hm2 : listSwap false [true, false, false] 0 = [false, true, false] := by decide
        have h1' : deleteCompAux (pre ++ [true, false, false] ++ suf) [(pre.length + 1, pos)] =
          [(i, pos)] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [true, false, false] ++ suf) [(pre.length + 0, pos)] =
          [] := by
          simpa [countFalse] using h2.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2]
        simp
      · have h1 := hstep [false, true, false, true] 1 (by simp)
        have h2 := hstep [false, false, true, true] 2 (by simp)
        have h3 := hstep [false, false, true, true] 0 (by simp)
        have h4 := hstep [false, false, true, true] 1 (by simp)
        simp only [cableSeg, hdb_ft, List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length + 2, pos), (pre.length, pos), (pre.length +
          1, pos)] =
            [(pre.length + 1, pos)] ++ ([(pre.length + 2, pos)] ++
              ([(pre.length + 0, pos)] ++ [(pre.length + 1, pos)])) by simp]
        simp only [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [false, true, false, true] 1 = [false, false, true, true] :=
          by decide
        have hm2 : listSwap false [false, false, true, true] 2 = [false, false, true, true] :=
          by decide
        have hm3 : listSwap false [false, false, true, true] 0 = [false, false, true, true] :=
          by decide
        have hm4 : listSwap false [false, false, true, true] 1 = [false, true, false, true] :=
          by decide
        have h1' : deleteCompAux (pre ++ [false, true, false, true] ++ suf) [(pre.length +
          1, pos)] = [] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [false, false, true, true] ++ suf) [(pre.length +
          2, pos)] = [] := by
          simpa [countFalse] using h2.1
        have h3' : deleteCompAux (pre ++ [false, false, true, true] ++ suf) [(pre.length +
          0, pos)] = [(i, pos)] := by
          simpa [countFalse] using h3.1
        have h4' : deleteCompAux (pre ++ [false, false, true, true] ++ suf) [(pre.length +
          1, pos)] = [] := by
          simpa [countFalse] using h4.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2, h3', h3.2, hm3, h4', h4.2, hm4]
        simp
      · have h1 := hstep [true, false, true, false] 1 (by simp)
        have h2 := hstep [true, true, false, false] 2 (by simp)
        have h3 := hstep [true, true, false, false] 0 (by simp)
        have h4 := hstep [true, true, false, false] 1 (by simp)
        simp only [cableSeg, hdb_tt, List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length + 2, pos), (pre.length, pos), (pre.length +
          1, pos)] =
            [(pre.length + 1, pos)] ++ ([(pre.length + 2, pos)] ++
              ([(pre.length + 0, pos)] ++ [(pre.length + 1, pos)])) by simp]
        simp only [deleteCompAux_append, stepList_append]
        have hm1 : listSwap false [true, false, true, false] 1 = [true, true, false, false] :=
          by decide
        have hm2 : listSwap false [true, true, false, false] 2 = [true, true, false, false] :=
          by decide
        have hm3 : listSwap false [true, true, false, false] 0 = [true, true, false, false] :=
          by decide
        have hm4 : listSwap false [true, true, false, false] 1 = [true, false, true, false] :=
          by decide
        have h1' : deleteCompAux (pre ++ [true, false, true, false] ++ suf) [(pre.length +
          1, pos)] = [] := by
          simpa [countFalse] using h1.1
        have h2' : deleteCompAux (pre ++ [true, true, false, false] ++ suf) [(pre.length +
          2, pos)] = [(i, pos)] := by
          simpa [countFalse] using h2.1
        have h3' : deleteCompAux (pre ++ [true, true, false, false] ++ suf) [(pre.length +
          0, pos)] = [] := by
          simpa [countFalse] using h3.1
        have h4' : deleteCompAux (pre ++ [true, true, false, false] ++ suf) [(pre.length +
          1, pos)] = [] := by
          simpa [countFalse] using h4.1
        rw [h1', h1.2, hm1, h2', h2.2, hm2, h3', h3.2, hm3, h4', h4.2, hm4]
        simp
    have hck : cableK2 c ((i, pos) :: rest) =
        cableSeg (cableSlot c i) pos (c.getD i false) (c.getD (i + 1) false) ++
          cableK2 (listSwap false c i) rest := rfl
    rw [hck, deleteCompAux_append, stepList_append, hseg_ok.1, hseg_ok.2]
    obtain ⟨ih1, ih2⟩ := ih (listSwap false c i) hrest
    exact ⟨by simp [ih1], ih2⟩

private lemma deleteCompAux_framingTwists (drop : List Bool) (idx : ℕ) (d : ℤ)
    (hidx : idx + 1 < drop.length)
    (hne : drop.getD idx false ≠ drop.getD (idx + 1) false) :
    deleteCompAux drop (framingTwists idx d) = [] ∧
    stepList false drop (framingTwists idx d) = drop := by
  unfold framingTwists
  set pos := decide (0 ≤ d)
  set m := d.natAbs
  induction m with
  | zero => simp [deleteCompAux, stepList]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, List.replicate_add, deleteCompAux_append, stepList_append, ih.1, ih.2]
    have hsplit := list_split_pair false drop idx hidx
    have hlen : (drop.take idx).length = idx := List.length_take_of_le (by omega)
    set pre := drop.take idx
    set suf := drop.drop (idx + 2)
    have hstep1 := deleteCompAux_step_mid pre [drop.getD idx false, drop.getD (idx + 1) false]
      suf 0 pos (by simp)
    have hstep2 := deleteCompAux_step_mid pre [drop.getD (idx + 1) false, drop.getD idx false]
      suf 0 pos (by simp)
    have hrep2 : List.replicate 2 (idx, pos) =
      [(pre.length + 0, pos)] ++ [(pre.length + 0, pos)] := by
      simp [pre, hlen]
    rw [hrep2, deleteCompAux_append, stepList_append]
    have hm1 : listSwap false [drop.getD idx false, drop.getD (idx + 1) false] 0 =
        [drop.getD (idx + 1) false, drop.getD idx false] := by
      cases drop.getD idx false <;> cases drop.getD (idx + 1) false <;> decide
    have hm2 : listSwap false [drop.getD (idx + 1) false, drop.getD idx false] 0 =
        [drop.getD idx false, drop.getD (idx + 1) false] := by
      cases drop.getD idx false <;> cases drop.getD (idx + 1) false <;> decide
    constructor
    · conv_lhs => rw [hsplit]
      rw [hstep1.1, hstep1.2, hm1, hstep2.1]
      cases ha : drop.getD idx false <;> cases hb : drop.getD (idx + 1) false
      · exact (hne (ha.trans hb.symm)).elim
      · simp
      · simp
      · exact (hne (ha.trans hb.symm)).elim
    · conv_lhs => rw [hsplit]
      rw [hstep1.2, hm1, hstep2.2, hm2, ← hsplit]

/-! ### Cable strand origins & permutation equivariance -/

private def originBlock (side : Bool) (x : ℕ) (b : Bool) : List (ℕ × Fin 3) :=
  if b then (if side then [(x, 1), (x, 2)] else [(x, 2), (x, 1)]) else [(x, 0)]

private def cableOrigin (l : List (ℕ × Bool)) (side : Bool) : List (ℕ × Fin 3) :=
  l.flatMap (fun p => originBlock side p.1 p.2)

private lemma cableOrigin_append (l₁ l₂ : List (ℕ × Bool)) (side : Bool) :
    cableOrigin (l₁ ++ l₂) side = cableOrigin l₁ side ++ cableOrigin l₂ side := by
  simp [cableOrigin]

private lemma cableOrigin_map_snd (l : List (ℕ × Bool)) (side : Bool) :
    (cableOrigin l side).map Prod.snd = cableLabels (l.map Prod.snd) side := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, b⟩
    cases b <;> cases side <;> simp [cableOrigin, originBlock, cableLabels] at ih ⊢ <;> exact ih

private lemma cableOrigin_length (l : List (ℕ × Bool)) (side : Bool) :
    (cableOrigin l side).length = (cableLabels (l.map Prod.snd) side).length := by
  rw [← cableOrigin_map_snd l side, List.length_map]

private lemma listSwap_map {α β : Type*} (d : α) (f : α → β) (l : List α) (i : ℕ)
    (hi : i + 1 < l.length) :
    (listSwap d l i).map f = listSwap (f d) (l.map f) i := by
  have h1 := listSwap_split_pair d l i hi
  have h2 := listSwap_split_pair (f d) (l.map f) i (by simpa using hi)
  rw [h1, h2]
  have hi0 : i < l.length := by omega
  have hg0 : (l.map f).getD i (f d) = f (l.getD i d) := by
    simp [List.getD_eq_getElem?_getD, hi0]
  have hg1 : (l.map f).getD (i + 1) (f d) = f (l.getD (i + 1) d) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hg0, hg1]
  simp [List.map_take, List.map_drop]

private lemma stepList_cableOrigin (l : List (ℕ × Bool)) (side : Bool) (w : BraidWord)
    (hw : IsValidBraid l.length w) :
    stepList (0, 0) (cableOrigin l side) (cableK2 (l.map Prod.snd) w) =
      cableOrigin (stepList (0, false) l w) side := by
  induction w generalizing l with
  | nil => simp [cableK2, stepList]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < l.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap (0, false) l i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hsplit := list_split_pair (0, false) l i hi
    have hswap := listSwap_split_pair (0, false) l i hi
    set p₀ := l.getD i (0, false)
    set p₁ := l.getD (i + 1) (0, false)
    set pre := cableOrigin (l.take i) side
    set suf := cableOrigin (l.drop (i + 2)) side
    have hi0 : i < l.length := by omega
    have hcs0 : (l.map Prod.snd).getD i false = p₀.2 := by
      simp [p₀, List.getD_eq_getElem?_getD, hi0]
    have hcs1 : (l.map Prod.snd).getD (i + 1) false = p₁.2 := by
      simp [p₁, List.getD_eq_getElem?_getD, hi]
    have hpre_len : pre.length = cableSlot (l.map Prod.snd) i := by
      rw [cableOrigin_length, cableSlot_eq_length (l.map Prod.snd) side i, List.map_take]
    have horig : cableOrigin l side =
        pre ++ (originBlock side p₀.1 p₀.2 ++ originBlock side p₁.1 p₁.2) ++ suf := by
      conv_lhs => rw [hsplit]
      simp [pre, suf, cableOrigin, List.append_assoc]
    have horig' : cableOrigin (listSwap (0, false) l i) side =
        pre ++ (originBlock side p₁.1 p₁.2 ++ originBlock side p₀.1 p₀.2) ++ suf := by
      rw [hswap]
      simp [pre, suf, cableOrigin, List.append_assoc]
    have hseg :
        stepList (0, 0) (cableOrigin l side)
          (cableSeg (cableSlot (l.map Prod.snd) i) pos p₀.2 p₁.2) =
          cableOrigin (listSwap (0, false) l i) side := by
      rw [horig, horig', ← hpre_len]
      set d0 : ℕ × Fin 3 := (0, 0)
      have hst : ∀ (mid : List (ℕ × Fin 3)) (k : ℕ) (hk : k + 1 < mid.length),
          stepList d0 (pre ++ mid ++ suf) [(pre.length + k, pos)] =
            pre ++ listSwap d0 mid k ++ suf :=
        fun mid k hk => listSwap_append_mid d0 pre mid suf k hk
      rcases p₀ with ⟨x₀, a⟩
      rcases p₁ with ⟨x₁, b⟩
      dsimp only
      cases a <;> cases b <;> cases side
      · simpa [cableSeg, originBlock, listSwap] using hst [(x₀, 0), (x₁, 0)] 0 (by simp)
      · simpa [cableSeg, originBlock, listSwap] using hst [(x₀, 0), (x₁, 0)] 0 (by simp)
      · simp only [cableSeg, originBlock, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length, pos), (pre.length + 1, pos)] =
            [(pre.length + 0, pos)] ++ [(pre.length + 1, pos)] by simp, stepList_append]
        rw [hst [(x₀, 0), (x₁, 2), (x₁, 1)] 0 (by simp)]
        have hm1 : listSwap d0 [(x₀, 0), (x₁, 2), (x₁, 1)] 0 = [(x₁, 2), (x₀, 0), (x₁, 1)] := rfl
        have hm2 : listSwap d0 [(x₁, 2), (x₀, 0), (x₁, 1)] 1 = [(x₁, 2), (x₁, 1), (x₀, 0)] := rfl
        rw [hm1, hst _ 1 (by simp), hm2]
      · simp only [cableSeg, originBlock, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length, pos), (pre.length + 1, pos)] =
            [(pre.length + 0, pos)] ++ [(pre.length + 1, pos)] by simp, stepList_append]
        rw [hst [(x₀, 0), (x₁, 1), (x₁, 2)] 0 (by simp)]
        have hm1 : listSwap d0 [(x₀, 0), (x₁, 1), (x₁, 2)] 0 = [(x₁, 1), (x₀, 0), (x₁, 2)] := rfl
        have hm2 : listSwap d0 [(x₁, 1), (x₀, 0), (x₁, 2)] 1 = [(x₁, 1), (x₁, 2), (x₀, 0)] := rfl
        rw [hm1, hst _ 1 (by simp), hm2]
      · simp only [cableSeg, originBlock, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length, pos)] =
            [(pre.length + 1, pos)] ++ [(pre.length + 0, pos)] by simp, stepList_append]
        rw [hst [(x₀, 2), (x₀, 1), (x₁, 0)] 1 (by simp)]
        have hm1 : listSwap d0 [(x₀, 2), (x₀, 1), (x₁, 0)] 1 = [(x₀, 2), (x₁, 0), (x₀, 1)] := rfl
        have hm2 : listSwap d0 [(x₀, 2), (x₁, 0), (x₀, 1)] 0 = [(x₁, 0), (x₀, 2), (x₀, 1)] := rfl
        rw [hm1, hst _ 0 (by simp), hm2]
      · simp only [cableSeg, originBlock, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length, pos)] =
            [(pre.length + 1, pos)] ++ [(pre.length + 0, pos)] by simp, stepList_append]
        rw [hst [(x₀, 1), (x₀, 2), (x₁, 0)] 1 (by simp)]
        have hm1 : listSwap d0 [(x₀, 1), (x₀, 2), (x₁, 0)] 1 = [(x₀, 1), (x₁, 0), (x₀, 2)] := rfl
        have hm2 : listSwap d0 [(x₀, 1), (x₁, 0), (x₀, 2)] 0 = [(x₁, 0), (x₀, 1), (x₀, 2)] := rfl
        rw [hm1, hst _ 0 (by simp), hm2]
      · simp only [cableSeg, originBlock, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length + 2, pos), (pre.length, pos), (pre.length +
          1, pos)] =
            [(pre.length + 1, pos)] ++ ([(pre.length + 2, pos)] ++
              ([(pre.length + 0, pos)] ++ [(pre.length + 1, pos)])) by simp]
        simp only [stepList_append]
        rw [hst [(x₀, 2), (x₀, 1), (x₁, 2), (x₁, 1)] 1 (by simp)]
        have hm1 : listSwap d0 [(x₀, 2), (x₀, 1), (x₁, 2), (x₁, 1)] 1 =
            [(x₀, 2), (x₁, 2), (x₀, 1), (x₁, 1)] := rfl
        have hm2 : listSwap d0 [(x₀, 2), (x₁, 2), (x₀, 1), (x₁, 1)] 2 =
            [(x₀, 2), (x₁, 2), (x₁, 1), (x₀, 1)] := rfl
        have hm3 : listSwap d0 [(x₀, 2), (x₁, 2), (x₁, 1), (x₀, 1)] 0 =
            [(x₁, 2), (x₀, 2), (x₁, 1), (x₀, 1)] := rfl
        have hm4 : listSwap d0 [(x₁, 2), (x₀, 2), (x₁, 1), (x₀, 1)] 1 =
            [(x₁, 2), (x₁, 1), (x₀, 2), (x₀, 1)] := rfl
        rw [hm1, hst _ 2 (by simp), hm2, hst _ 0 (by simp), hm3, hst _ 1 (by simp), hm4]
      · simp only [cableSeg, originBlock, ↓reduceIte,
          List.cons_append, List.nil_append]
        rw [show [(pre.length + 1, pos), (pre.length + 2, pos), (pre.length, pos), (pre.length +
          1, pos)] =
            [(pre.length + 1, pos)] ++ ([(pre.length + 2, pos)] ++
              ([(pre.length + 0, pos)] ++ [(pre.length + 1, pos)])) by simp]
        simp only [stepList_append]
        rw [hst [(x₀, 1), (x₀, 2), (x₁, 1), (x₁, 2)] 1 (by simp)]
        have hm1 : listSwap d0 [(x₀, 1), (x₀, 2), (x₁, 1), (x₁, 2)] 1 =
            [(x₀, 1), (x₁, 1), (x₀, 2), (x₁, 2)] := rfl
        have hm2 : listSwap d0 [(x₀, 1), (x₁, 1), (x₀, 2), (x₁, 2)] 2 =
            [(x₀, 1), (x₁, 1), (x₁, 2), (x₀, 2)] := rfl
        have hm3 : listSwap d0 [(x₀, 1), (x₁, 1), (x₁, 2), (x₀, 2)] 0 =
            [(x₁, 1), (x₀, 1), (x₁, 2), (x₀, 2)] := rfl
        have hm4 : listSwap d0 [(x₁, 1), (x₀, 1), (x₁, 2), (x₀, 2)] 1 =
            [(x₁, 1), (x₁, 2), (x₀, 1), (x₀, 2)] := rfl
        rw [hm1, hst _ 2 (by simp), hm2, hst _ 0 (by simp), hm3, hst _ 1 (by simp), hm4]
    have hck : cableK2 (l.map Prod.snd) ((i, pos) :: rest) =
        cableSeg (cableSlot (l.map Prod.snd) i) pos p₀.2 p₁.2 ++
          cableK2 ((listSwap (0, false) l i).map Prod.snd) rest := by
      have hmap_sw := listSwap_map (0, false) Prod.snd l i hi
      rw [hmap_sw]
      change cableSeg (cableSlot (l.map Prod.snd) i) pos ((l.map Prod.snd).getD i false)
          ((l.map Prod.snd).getD (i + 1) false) ++
          cableK2 (listSwap false (l.map Prod.snd) i) rest = _
      rw [hcs0, hcs1]
    rw [hck, stepList_append, hseg]
    exact ih (listSwap (0, false) l i) hrest

private lemma cableOrigin_nodup {n : ℕ} (f : Fin n → Bool) (side : Bool) :
    (cableOrigin (List.ofFn fun x : Fin n => (x.1, f x)) side).Nodup := by
  have hgen : ∀ (l : List (ℕ × Bool)), (l.map Prod.fst).Nodup → (cableOrigin l side).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp [cableOrigin]
    | cons p rest ih =>
      intro hnd
      rcases p with ⟨x, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hrest := ih hnd.2
      have hblk : (originBlock side x b).Nodup := by
        cases b <;> cases side <;> simp [originBlock]
      have hdisj : ∀ q ∈ originBlock side x b, q ∉ cableOrigin rest side := by
        intro q hq hq2
        have hqx : q.1 = x := by
          cases b <;> cases side <;> simp [originBlock] at hq <;> rcases hq with rfl | rfl <;> rfl
        simp only [cableOrigin, List.mem_flatMap] at hq2
        rcases hq2 with ⟨p', hp', hqp'⟩
        have hqp'1 : q.1 = p'.1 := by
          cases hp2 : p'.2 <;> cases side <;> simp [originBlock, hp2] at hqp' <;>
            rcases hqp' with rfl | rfl <;> rfl
        apply hnd.1
        rw [← hqx, hqp'1]
        exact List.mem_map.mpr ⟨p', hp', rfl⟩
      simp only [cableOrigin, List.flatMap_cons]
      exact List.nodup_append.mpr ⟨hblk, hrest, fun a ha b' hb' hab => hdisj a ha (hab ▸ hb')⟩
  apply hgen
  have : ((List.ofFn fun x : Fin n => (x.1, f x)).map Prod.fst) = List.range n := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  rw [this]
  exact List.nodup_range

private lemma cableOrigin_fst_lt {n : ℕ} (f : Fin n → Bool) (side : Bool)
    (q : ℕ × Fin 3) (hq : q ∈ cableOrigin (List.ofFn fun x : Fin n => (x.1, f x)) side) :
    q.1 < n := by
  simp only [cableOrigin, List.mem_flatMap, List.mem_ofFn] at hq
  rcases hq with ⟨_, ⟨x, rfl⟩, hq2⟩
  cases hfx : f x <;> cases side <;> simp [originBlock, hfx] at hq2 <;>
    rcases hq2 with rfl | rfl <;> exact x.isLt

private lemma cableOrigin_comp_role {n : ℕ} (f : Fin n → Bool) (side : Bool)
    (q : ℕ × Fin 3) (hq : q ∈ cableOrigin (List.ofFn fun x : Fin n => (x.1, f x)) side)
    (hql : q.1 < n) :
    (q.2 = 0 → f ⟨q.1, hql⟩ = false) ∧
    (q.2 = 1 → f ⟨q.1, hql⟩ = true) ∧
    (q.2 = 2 → f ⟨q.1, hql⟩ = true) := by
  simp only [cableOrigin, List.mem_flatMap, List.mem_ofFn] at hq
  rcases hq with ⟨_, ⟨x, rfl⟩, hq2⟩
  cases hfx : f x <;> cases side <;> simp [originBlock, hfx] at hq2 <;>
    rcases hq2 with rfl | rfl <;> simp [hfx]



private lemma burauMat_append (n : ℕ) (w₁ w₂ : BraidWord) :
    burauMat n (w₁ ++ w₂) = burauMat n w₁ * burauMat n w₂ := by
  induction w₁ with
  | nil => simp [burauMat]
  | cons g rest ih => simp [burauMat, ih, mul_assoc]

/-! ### Rank-1 determinant linearity -/

private def rankOneMat {m : ℕ} (a b : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r c => a r * b c

private lemma det_add_smul_rankOne {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) (a b : Fin m → ℤ) :
    ∃ c₁ : ℤ, ∀ t : ℤ, Matrix.det (X + t • rankOneMat a b) = Matrix.det X + t * c₁ := by
  classical
  let term : Finset (Fin m) → ℤ := fun S =>
    ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) *
        (∏ r ∈ S, a r * b (σ r)) *
        (∏ r ∈ Sᶜ, X r (σ r))
  have hexpand : ∀ t : ℤ,
      Matrix.det (X + t • rankOneMat a b) =
        ∑ S : Finset (Fin m), t ^ S.card * term S := by
    intro t
    have h1 : ∀ σ : Equiv.Perm (Fin m),
        (∏ r : Fin m, (X + t • rankOneMat a b) r (σ r)) =
          ∑ S : Finset (Fin m), t ^ S.card * ((∏ r ∈ S, a r * b (σ r)) * (∏ r ∈ Sᶜ,
            X r (σ r))) := by
      intro σ
      have : (∏ r : Fin m, (X + t • rankOneMat a b) r (σ r)) =
          ∏ r ∈ (Finset.univ : Finset (Fin m)), (t * (a r * b (σ r)) + X r (σ r)) := by
        refine Finset.prod_congr rfl (fun r _ => ?_)
        simp [rankOneMat, add_comm]
      rw [this, Finset.prod_add]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.sdiff_eq_inter_compl,
        Finset.univ_inter]
      ring
    have hdet : Matrix.det (X + t • rankOneMat a b) =
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) *
          ∏ r : Fin m, (X + t • rankOneMat a b) r (σ r) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      rfl
    rw [hdet]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    simp only [term, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    ring
  have hvanish : ∀ S : Finset (Fin m), 2 ≤ S.card → term S = 0 := by
    intro S hS
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hS)
    let sw : Equiv.Perm (Fin m) := Equiv.swap r₁ r₂
    let f : Equiv.Perm (Fin m) → ℤ := fun σ =>
      (Equiv.Perm.sign σ : ℤ) * (∏ r ∈ S, a r * b (σ r)) * (∏ r ∈ Sᶜ, X r (σ r))
    have hneg : ∀ σ : Equiv.Perm (Fin m), f (σ * sw) = -f σ := by
      intro σ
      dsimp only [f]
      have hsign : (Equiv.Perm.sign (σ * sw) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
        rw [map_mul, Equiv.Perm.sign_swap hne]
        simp
      have hS_prod : (∏ r ∈ S, a r * b ((σ * sw) r)) = ∏ r ∈ S, a r * b (σ r) := by
        simp_rw [Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun r _ => sw r) ?_ ?_ ?_ ?_
        · intro r hr
          by_cases h1 : r = r₁
          · subst h1; simpa [sw] using hr₂
          · by_cases h2 : r = r₂
            · subst h2; simpa [sw] using hr₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hr
        · intro x _ y _ hxy; exact sw.injective hxy
        · intro r hr
          refine ⟨sw r, ?_, by simp [sw]⟩
          by_cases h1 : r = r₁
          · subst h1; simpa [sw] using hr₂
          · by_cases h2 : r = r₂
            · subst h2; simpa [sw] using hr₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hr
        · intro r _; rfl
      have hSc_prod : (∏ r ∈ Sᶜ, X r ((σ * sw) r)) = ∏ r ∈ Sᶜ, X r (σ r) := by
        refine Finset.prod_congr rfl (fun r hr => ?_)
        have hrS : r ∉ S := Finset.mem_compl.mp hr
        have h1 : r ≠ r₁ := fun h => hrS (h ▸ hr₁)
        have h2 : r ≠ r₂ := fun h => hrS (h ▸ hr₂)
        simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsign, hS_prod, hSc_prod]
      ring
    have hsum_eq : term S = -term S := by
      change (∑ σ, f σ) = -(∑ σ, f σ)
      rw [← Finset.sum_neg_distrib]
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulRight sw) f]
      exact Finset.sum_congr rfl (fun σ _ => hneg σ)
    linarith
  have hzero : term ∅ = Matrix.det X := by
    have := hexpand 0
    simp only [zero_smul, add_zero] at this
    rw [this, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      simp [zero_pow (Nat.ne_of_gt hpos)]
    · intro h; exact (h (Finset.mem_univ ∅)).elim
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1), term S, ?_⟩
  intro t
  rw [hexpand t]
  have hsplit : (∑ S : Finset (Fin m), t ^ S.card * term S) =
      term ∅ + t * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1), term S := by
    rw [Finset.mul_sum]
    have : ∀ S : Finset (Fin m),
        t ^ S.card * term S =
          (if S = ∅ then term ∅ else 0) + (if S.card = 1 then t * term S else 0) := by
      intro S
      by_cases h0 : S = ∅
      · subst h0; simp
      · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        by_cases h1 : S.card = 1
        · simp [h0, h1]
        · have h2 : 2 ≤ S.card := by omega
          simp [h0, h1, hvanish S h2]
    simp_rw [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ ∅ (fun _ => term ∅), if_pos (Finset.mem_univ ∅),
      ← Finset.sum_filter]
  rw [hsplit, hzero]

private lemma det_add_rankOne_add_sub {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) (a b : Fin m → ℤ) :
    Matrix.det (X + rankOneMat a b) + Matrix.det (X - rankOneMat a b) = 2 * Matrix.det X := by
  obtain ⟨c₁, hc⟩ := det_add_smul_rankOne X a b
  have h1 := hc 1
  have h2 := hc (-1)
  simp only [one_smul, neg_smul, one_mul] at h1 h2
  rw [show X - rankOneMat a b = X + -rankOneMat a b from sub_eq_add_neg _ _]
  linarith

private lemma det_one_add_rankOne {m : ℕ} (a b : Fin m → ℤ) :
    Matrix.det ((1 : Matrix (Fin m) (Fin m) ℤ) + rankOneMat a b) = 1 + ∑ r : Fin m, a r * b r := by
  classical
  -- Direct check via the same degree-<=1 expansion
  have h1 : ∀ σ : Equiv.Perm (Fin m),
      (∏ r : Fin m, ((1 : Matrix (Fin m) (Fin m) ℤ) + rankOneMat a b) r (σ r)) =
        ∑ S : Finset (Fin m), (∏ r ∈ S, a r * b (σ r)) * (∏ r ∈ Sᶜ,
          (1 : Matrix (Fin m) (Fin m) ℤ) r (σ r)) := by
    intro σ
    have : (∏ r : Fin m, ((1 : Matrix (Fin m) (Fin m) ℤ) + rankOneMat a b) r (σ r)) =
        ∏ r ∈ (Finset.univ : Finset (Fin m)), (a r * b (σ r) +
          (1 : Matrix (Fin m) (Fin m) ℤ) r (σ r)) := by
      refine Finset.prod_congr rfl (fun r _ => ?_)
      simp [rankOneMat, add_comm]
    rw [this, Finset.prod_add]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  have hdet : Matrix.det ((1 : Matrix (Fin m) (Fin m) ℤ) + rankOneMat a b) =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) *
        ∏ r : Fin m, ((1 : Matrix (Fin m) (Fin m) ℤ) + rankOneMat a b) r (σ r) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
  rw [hdet]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  let term : Finset (Fin m) → ℤ := fun S =>
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) *
      ((∏ r ∈ S, a r * b (σ r)) * (∏ r ∈ Sᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) r (σ r)))
  have hvanish : ∀ S : Finset (Fin m), 2 ≤ S.card → term S = 0 := by
    intro S hS
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hS)
    let sw : Equiv.Perm (Fin m) := Equiv.swap r₁ r₂
    let f : Equiv.Perm (Fin m) → ℤ := fun σ =>
      (Equiv.Perm.sign σ : ℤ) * ((∏ r ∈ S, a r * b (σ r)) *
        (∏ r ∈ Sᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) r (σ r)))
    have hneg : ∀ σ, f (σ * sw) = -f σ := by
      intro σ; dsimp only [f]
      have hsign : (Equiv.Perm.sign (σ * sw) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
        rw [map_mul, Equiv.Perm.sign_swap hne]; simp
      have hS_prod : (∏ r ∈ S, a r * b ((σ * sw) r)) = ∏ r ∈ S, a r * b (σ r) := by
        simp_rw [Finset.prod_mul_distrib]; congr 1
        refine Finset.prod_bij (fun r _ => sw r) ?_ ?_ ?_ ?_
        · intro r hr
          by_cases h1 : r = r₁
          · subst h1; simpa [sw] using hr₂
          · by_cases h2 : r = r₂
            · subst h2; simpa [sw] using hr₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hr
        · intro x _ y _ hxy; exact sw.injective hxy
        · intro r hr
          refine ⟨sw r, ?_, by simp [sw]⟩
          by_cases h1 : r = r₁
          · subst h1; simpa [sw] using hr₂
          · by_cases h2 : r = r₂
            · subst h2; simpa [sw] using hr₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hr
        · intro r _; rfl
      have hSc_prod : (∏ r ∈ Sᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) r ((σ * sw) r)) =
          ∏ r ∈ Sᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) r (σ r) := by
        refine Finset.prod_congr rfl (fun r hr => ?_)
        have hrS : r ∉ S := Finset.mem_compl.mp hr
        have h1 : r ≠ r₁ := fun h => hrS (h ▸ hr₁)
        have h2 : r ≠ r₂ := fun h => hrS (h ▸ hr₂)
        have hsw : (σ * sw) r = σ r := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hsw]
      rw [hsign, hS_prod, hSc_prod]; ring
    have : term S = -term S := by
      change (∑ σ, f σ) = -(∑ σ, f σ)
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight sw) f]
      exact Finset.sum_congr rfl (fun σ _ => hneg σ)
    linarith
  have hsingle : ∀ r₀ : Fin m, term {r₀} = a r₀ * b r₀ := by
    intro r₀
    dsimp only [term]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp [Matrix.one_apply]
    · intro σ _ hσ
      have hnotid : ∃ r ∈ ({r₀} : Finset (Fin m))ᶜ, σ r ≠ r := by
        by_contra hall
        push Not at hall
        apply hσ; ext x
        by_cases hx : x = r₀
        · subst hx
          by_contra hxr
          have hxr' : σ x ≠ x := fun h => hxr (congrArg Fin.val h)
          have hmem : σ x ∈ ({x} : Finset (Fin m))ᶜ := by simp [hxr']
          have := hall (σ x) hmem
          exact hxr' (σ.injective this)
        · exact congrArg Fin.val (hall x (by simp [hx]))
      rcases hnotid with ⟨r, hr, hne⟩
      have hzero : (∏ x ∈ ({r₀} : Finset (Fin m))ᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) x (σ x)) = 0 :=
        Finset.prod_eq_zero hr (by simp [Ne.symm hne])
      simp [hzero]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  have hempty : term ∅ = 1 := by
    dsimp only [term]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp [Matrix.one_apply]
    · intro σ _ hσ
      have hnotid : ∃ r : Fin m, σ r ≠ r := by
        by_contra hall; push Not at hall; apply hσ; ext x; exact congrArg Fin.val (hall x)
      rcases hnotid with ⟨r, hne⟩
      have hzero : (∏ x ∈ (∅ : Finset (Fin m))ᶜ, (1 : Matrix (Fin m) (Fin m) ℤ) x (σ x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr (Finset.notMem_empty r))
          (by simp [Ne.symm hne])
      rw [hzero, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  change (∑ S : Finset (Fin m), term S) = 1 + ∑ r : Fin m, a r * b r
  have hsplit : ∀ S : Finset (Fin m),
      term S = (if S = ∅ then term ∅ else 0) + (if S.card = 1 then term S else 0) := by
    intro S
    by_cases h0 : S = ∅
    · subst h0; simp
    · by_cases h1 : S.card = 1
      · simp [h0, h1]
      · have h2 : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
        rw [if_neg h0, if_neg h1, hvanish S h2, add_zero]
  rw [Finset.sum_congr rfl (fun S _ => hsplit S), Finset.sum_add_distrib]
  have h0sum : (∑ S : Finset (Fin m), if S = ∅ then term ∅ else 0) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simp [hempty]
    · intro S _ hS; simp [hS]
    · intro h; exact (h (Finset.mem_univ ∅)).elim
  rw [h0sum]
  congr 1
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun r _ => ({r} : Finset (Fin m))) ?_ ?_ ?_ ?_).symm
  · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton r⟩
  · intro x _ y _ hxy; exact Finset.singleton_injective hxy
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hS
    exact ⟨r, Finset.mem_univ r, rfl⟩
  · intro r _; exact (hsingle r).symm

/-! ### Eigenvectors of `burauMat` and principal minor equality -/

private lemma vecMul_alt_burauGen (n : ℕ) (g : ℕ × Bool) :
    Matrix.vecMul (fun k : Fin n => (-1 : ℤ) ^ k.1) (burauGen n g) =
      fun k => (-1 : ℤ) ^ k.1 := by
  ext c
  simp only [Matrix.vecMul, dotProduct, burauGen, Matrix.of_apply]
  by_cases hg : g.1 + 1 < n
  · have hlt0 : g.1 < n := Nat.lt_of_succ_lt hg
    let i0 : Fin n := ⟨g.1, hlt0⟩
    let i1 : Fin n := ⟨g.1 + 1, hg⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    by_cases hc0 : c.1 = g.1
    · have hc : c = i0 := Fin.ext hc0
      subst hc
      rw [Finset.sum_eq_add i0 i1 hne]
      · cases g.2
        · simp [i0, i1, hg, pow_succ]
        · simp [i0, i1, hg, pow_succ]; ring
      · intro r _ hne_pair
        have h0 : r.1 ≠ g.1 := fun h => hne_pair.1 (Fin.ext h)
        have h1 : r.1 ≠ g.1 + 1 := fun h => hne_pair.2 (Fin.ext h)
        simp [hg, h0, h1, hne_pair.1]
      · intro h; exact (h (Finset.mem_univ i0)).elim
      · intro h; exact (h (Finset.mem_univ i1)).elim
    · by_cases hc1 : c.1 = g.1 + 1
      · have hc : c = i1 := Fin.ext hc1
        subst hc
        rw [Finset.sum_eq_add i0 i1 hne]
        · cases g.2
          · simp [i0, i1, hg, pow_succ]; ring
          · simp [i0, i1, hg, pow_succ]
        · intro r _ hne_pair
          have h0 : r.1 ≠ g.1 := fun h => hne_pair.1 (Fin.ext h)
          have h1 : r.1 ≠ g.1 + 1 := fun h => hne_pair.2 (Fin.ext h)
          simp [hg, h0, h1, hne_pair.2]
        · intro h; exact (h (Finset.mem_univ i0)).elim
        · intro h; exact (h (Finset.mem_univ i1)).elim
      · rw [Finset.sum_eq_single c]
        · simp [hg, hc0, hc1]
        · intro r _ hrc
          simp [hg, hc0, hc1, hrc]
        · intro h; exact (h (Finset.mem_univ c)).elim
  · rw [Finset.sum_eq_single c]
    · simp [hg]
    · intro r _ hrc; simp [hg, hrc]
    · intro h; exact (h (Finset.mem_univ c)).elim

private lemma vecMul_alt_burauMat (n : ℕ) (w : BraidWord) :
    Matrix.vecMul (fun k : Fin n => (-1 : ℤ) ^ k.1) (burauMat n w) =
      fun k => (-1 : ℤ) ^ k.1 := by
  induction w with
  | nil => simp [burauMat]
  | cons g rest ih =>
    simp only [burauMat, ← Matrix.vecMul_vecMul, vecMul_alt_burauGen, ih]

private def topLeftSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun r c =>
    A ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n 1)⟩
      ⟨c.1, Nat.lt_of_lt_of_le c.isLt (Nat.sub_le n 1)⟩

private lemma redBurauDet_eq_topLeft_det (n : ℕ) (hn : n % 2 = 1) (w : BraidWord) :
    redBurauDet n w = Matrix.det (topLeftSub (1 - burauMat n w)) := by
  set M := burauMat n w
  set A := (1 : Matrix (Fin n) (Fin n) ℤ) - M
  have hrow_sum : ∀ c : Fin (n - 1),
      A ⟨n - 1, by omega⟩ ⟨c.1, by omega⟩ =
        -∑ s : Fin (n - 1), (-1 : ℤ) ^ s.1 * A ⟨s.1, by omega⟩ ⟨c.1, by omega⟩ := by
    intro c
    have hv := congrFun (vecMul_alt_burauMat n w) ⟨c.1, by omega⟩
    have hzero : ∑ r : Fin n, (-1 : ℤ) ^ r.1 * A r ⟨c.1, by omega⟩ = 0 := by
      have : (∑ r : Fin n, (-1 : ℤ) ^ r.1 * (1 : Matrix (Fin n) (Fin n) ℤ) r ⟨c.1, by omega⟩) -
          (∑ r : Fin n, (-1 : ℤ) ^ r.1 * M r ⟨c.1, by omega⟩) = 0 := by
        have h1 : (∑ r : Fin n, (-1 : ℤ) ^ r.1 * (1 : Matrix (Fin n) (Fin n) ℤ) r ⟨c.1, by omega⟩) =
            (-1 : ℤ) ^ c.1 := by
          rw [Finset.sum_eq_single ⟨c.1, by omega⟩]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : (∑ r : Fin n, (-1 : ℤ) ^ r.1 * M r ⟨c.1, by omega⟩) = (-1 : ℤ) ^ c.1 := by
          simpa [Matrix.vecMul, dotProduct] using hv
        rw [h1, h2, sub_self]
      simpa [A, mul_sub, Finset.sum_sub_distrib] using this
    have hsplit : ∑ r : Fin n, (-1 : ℤ) ^ r.1 * A r ⟨c.1, by omega⟩ =
        (∑ s : Fin (n - 1), (-1 : ℤ) ^ s.1 * A ⟨s.1, by omega⟩ ⟨c.1, by omega⟩) +
          (-1 : ℤ) ^ (n - 1) * A ⟨n - 1, by omega⟩ ⟨c.1, by omega⟩ := by
      have hcast : n = (n - 1) + 1 := by omega
      have := Fin.sum_univ_castSucc (n := n - 1)
        (fun r : Fin ((n - 1) + 1) => (-1 : ℤ) ^ r.1 * A ⟨r.1, by omega⟩ ⟨c.1, by omega⟩)
      have heq_l : (∑ r : Fin n, (-1 : ℤ) ^ r.1 * A r ⟨c.1, by omega⟩) =
          ∑ r : Fin ((n - 1) + 1), (-1 : ℤ) ^ r.1 * A ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
        refine Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun r => rfl)
      rw [heq_l, this]
      rfl
    have heven : (-1 : ℤ) ^ (n - 1) = 1 := by
      have h2 : Even (n - 1)
        := by obtain ⟨k, hk⟩ : ∃ k, n - 1 = 2 * k := ⟨(n - 1) / 2, by omega⟩; exact ⟨k, by omega⟩
      exact Even.neg_one_pow h2
    rw [hsplit, heven, one_mul] at hzero
    linarith
  have hmat :
      (Matrix.of fun r c : Fin (n - 1) =>
        let hr : r.1 < n := Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n 1)
        let hc : c.1 < n := Nat.lt_of_lt_of_le c.isLt (Nat.sub_le n 1)
        let hn' : n - 1 < n :=
          Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le r.1) hr) Nat.one_pos
        (if r = c then (1 : ℤ) else 0) - (M ⟨r.1, hr⟩ ⟨c.1, hc⟩ - M ⟨n - 1, hn'⟩ ⟨c.1, hc⟩)) =
      ((1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ) +
        rankOneMat (fun _ => 1) (fun s : Fin (n - 1) => (-1 : ℤ) ^ s.1)) * topLeftSub A := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      rankOneMat, topLeftSub, one_mul]
    have hA_last : A ⟨n - 1, by omega⟩ ⟨c.1, by omega⟩ = -M ⟨n - 1, by omega⟩ ⟨c.1, by omega⟩ := by
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨c.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [A, hne]
    have hA_rc : A ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ =
        (if r = c then (1 : ℤ) else 0) - M ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
      have : ((⟨r.1, by omega⟩ : Fin n) = ⟨c.1, by omega⟩) ↔ r = c := by
        constructor
        · intro h; exact Fin.ext (congrArg (fun x : Fin n => x.1) h)
        · intro h; subst h; rfl
      simp [A, Matrix.one_apply, this]
    rw [Finset.sum_congr rfl (fun s _ => add_mul _ _ _), Finset.sum_add_distrib]
    have h1 : (∑ s : Fin (n - 1), (if r = s then (1 : ℤ) else 0) *
        A ⟨s.1, by omega⟩ ⟨c.1, by omega⟩) = A ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [Ne.symm hsr]
      · intro h; exact (h (Finset.mem_univ r)).elim
    rw [h1, hA_rc]
    have hrs := hrow_sum c
    rw [hA_last] at hrs
    linarith
  unfold redBurauDet
  dsimp only
  rw [hmat, Matrix.det_mul, det_one_add_rankOne]
  have halt_zero : ∑ s : Fin (n - 1), (1 : ℤ) * (-1 : ℤ) ^ s.1 = 0 := by
    simp only [one_mul]
    have h2 : ∃ k, n - 1 = 2 * k := ⟨(n - 1) / 2, by omega⟩
    rcases h2 with ⟨k, hk⟩
    have hsum_k : ∀ m : ℕ, ∑ s : Fin (2 * m), (-1 : ℤ) ^ s.1 = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have heq : (∑ s : Fin (2 * (m + 1)), (-1 : ℤ) ^ s.1) =
            ∑ s : Fin ((2 * m + 1) + 1), (-1 : ℤ) ^ s.1 :=
          Fintype.sum_equiv (Fin.castOrderIso hstep).toEquiv _ _ (fun _ => rfl)
        rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, zero_add, pow_succ]
        ring
    have heq : (∑ s : Fin (n - 1), (-1 : ℤ) ^ s.1) = ∑ s : Fin (2 * k), (-1 : ℤ) ^ s.1 :=
      Fintype.sum_equiv (Fin.castOrderIso hk).toEquiv _ _ (fun _ => rfl)
    rw [heq, hsum_k k]
  rw [halt_zero, add_zero, one_mul]

/-! ### Mod-2 Burau and path-matrix determinant -/

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r c => if r = σ c then 1 else 0

private lemma permMat_one (n : ℕ) : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext r c
  simp only [permMat, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : r = c <;> simp [h]

private lemma permMat_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  ext r c
  simp only [permMat, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ c)]
  · by_cases h : r = σ (τ c) <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma burauGen_mod2 (n : ℕ) (g : ℕ × Bool) (r c : Fin n) :
    ((burauGen n g r c : ℤ) : ZMod 2) = ((permMat (braidStepPerm n g) r c : ℤ) : ZMod 2) := by
  simp only [burauGen, permMat, braidStepPerm, Matrix.of_apply]
  by_cases hg : g.1 + 1 < n
  · simp only [dif_pos hg, if_pos hg]
    set i0 : Fin n := ⟨g.1, Nat.lt_of_succ_lt hg⟩
    set i1 : Fin n := ⟨g.1 + 1, hg⟩
    by_cases hr0 : r.1 = g.1 <;> by_cases hr1 : r.1 = g.1 + 1 <;>
    by_cases hc0 : c.1 = g.1 <;> by_cases hc1 : c.1 = g.1 + 1
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hr : r = i0 := Fin.ext hr0; have hc : c = i0 := Fin.ext hc0
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      subst hr; subst hc
      cases g.2
      · simp [i0, i1, hne]
      · simp [i0, i1, hne]; decide
    · have hr : r = i0 := Fin.ext hr0; have hc : c = i1 := Fin.ext hc1
      subst hr; subst hc; cases g.2 <;> simp [i0, i1]
    · have hr : r = i0 := Fin.ext hr0
      have hnc0 : c ≠ i0 := fun h => hc0 (congrArg Fin.val h)
      have hnc1 : c ≠ i1 := fun h => hc1 (congrArg Fin.val h)
      subst hr
      rw [Equiv.swap_apply_of_ne_of_ne hnc0 hnc1]
      simp [hr0, hc0, hc1, hnc0.symm]
    · omega
    · have hr : r = i1 := Fin.ext hr1; have hc : c = i0 := Fin.ext hc0
      subst hr; subst hc; cases g.2 <;> simp [i0, i1]
    · have hr : r = i1 := Fin.ext hr1; have hc : c = i1 := Fin.ext hc1
      have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      subst hr; subst hc
      cases g.2
      · simp [i0, i1, hne]; decide
      · simp [i0, i1, hne]
    · have hr : r = i1 := Fin.ext hr1
      have hnc0 : c ≠ i0 := fun h => hc0 (congrArg Fin.val h)
      have hnc1 : c ≠ i1 := fun h => hc1 (congrArg Fin.val h)
      subst hr
      rw [Equiv.swap_apply_of_ne_of_ne hnc0 hnc1]
      simp [hr1, hc0, hc1, hnc1.symm]
    · omega
    · have hc : c = i0 := Fin.ext hc0
      have hnr1 : r ≠ i1 := fun h => hr1 (congrArg Fin.val h)
      have hnr0 : r ≠ i0 := fun h => hr0 (congrArg Fin.val h)
      subst hc
      rw [Equiv.swap_apply_left]
      simp [hr0, hr1, hc0, hnr0, hnr1]
    · have hc : c = i1 := Fin.ext hc1
      have hnr0 : r ≠ i0 := fun h => hr0 (congrArg Fin.val h)
      have hnr1 : r ≠ i1 := fun h => hr1 (congrArg Fin.val h)
      subst hc
      rw [Equiv.swap_apply_right]
      simp [hr0, hr1, hc1, hnr0, hnr1]
    · have hnc0 : c ≠ i0 := fun h => hc0 (congrArg Fin.val h)
      have hnc1 : c ≠ i1 := fun h => hc1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hnc0 hnc1]
      simp [hr0, hr1, hc0, hc1]
  · simp [hg]

private lemma burauMat_map_zmod2 (n : ℕ) (w : BraidWord) :
    (burauMat n w).map (Int.castRingHom (ZMod 2)) =
      (permMat (braidPerm n w)).map (Int.castRingHom (ZMod 2)) := by
  induction w with
  | nil =>
    ext r c; simp [burauMat, braidPerm, permMat_one]
  | cons g rest ih =>
    simp only [burauMat, braidPerm, permMat_mul, Matrix.map_mul]
    have hg : (burauGen n g).map (Int.castRingHom (ZMod 2)) =
        (permMat (braidStepPerm n g)).map (Int.castRingHom (ZMod 2)) := by
      ext r c; exact burauGen_mod2 n g r c
    rw [hg, ih]

private structure KeyWrap (α : Type*) where
  val : α

private lemma det_id_sub_perm_escape_zmod2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hesc : ∀ x ∈ S, ∃ k : ℕ, (σ ^ k) x ∉ S) :
    Matrix.det (Matrix.of fun r c : S =>
      (((if r.1 = c.1 then (1 : ℤ) else 0) - permMat σ r.1 c.1 : ℤ) : ZMod 2)) = 1 := by
  classical
  let depth : S → ℕ := fun x => Nat.find (hesc x.1 x.2)
  have hdepth_pos : ∀ x : S, 0 < depth x := by
    intro x
    have h0 : ¬((σ ^ 0) x.1 ∉ S) := by simp [x.2]
    exact Nat.pos_of_ne_zero (fun hd => h0 (hd ▸ Nat.find_spec (hesc x.1 x.2)))
  have hdepth_step : ∀ x : S, ∀ hmem : σ x.1 ∈ S, depth ⟨σ x.1, hmem⟩ < depth x := by
    intro x hmem
    have hspec : (σ ^ depth x) x.1 ∉ S := Nat.find_spec (hesc x.1 x.2)
    have hpos : 0 < depth x := hdepth_pos x
    have hsub : (σ ^ (depth x - 1)) (σ x.1) ∉ S := by
      have : (σ ^ (depth x - 1)) (σ x.1) = (σ ^ depth x) x.1 := by
        have h1 : depth x = (depth x - 1) + 1 := by omega
        conv_rhs => rw [h1, pow_succ, Equiv.Perm.mul_apply]
      rw [this]; exact hspec
    have hle : depth ⟨σ x.1, hmem⟩ ≤ depth x - 1 :=
      Nat.find_min' (hesc (σ x.1) hmem) hsub
    omega
  let key : S ↪ ℕ ×ₗ ℕ :=
    ⟨fun x => toLex (depth x, x.1.1), fun x y hxy => by
      have h := congrArg ofLex hxy
      exact Subtype.ext (Fin.ext (congrArg Prod.snd h))⟩
  let lo : LinearOrder S := LinearOrder.lift' key key.injective
  let M : Matrix S S (ZMod 2) :=
    Matrix.of fun r c =>
      (((if r.1 = c.1 then (1 : ℤ) else 0) - permMat σ r.1 c.1 : ℤ) : ZMod 2)
  have hne_fix : ∀ x : S, σ x.1 ≠ x.1 := by
    intro x hfix
    have hall : ∀ k : ℕ, (σ ^ k) x.1 = x.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    obtain ⟨k, hk⟩ := hesc x.1 x.2
    rw [hall k] at hk
    exact hk x.2
  have htri : @Matrix.IsUpperTriangular S (ZMod 2) _ lo.toLT M := by
    intro r c hlt
    have hkey : key c < key r := hlt
    have hne : r ≠ c := fun h => lt_irrefl (key c) (h ▸ hkey)
    have hne_sigma : r.1 ≠ σ c.1 := by
      intro hrc
      have hds : depth r < depth c := by
        have hr_eq : r = ⟨σ c.1, hrc ▸ r.2⟩ := Subtype.ext hrc
        rw [hr_eq]
        exact hdepth_step c (hrc ▸ r.2)
      have hle : depth c ≤ depth r := by
        have hlt_lex := Prod.Lex.lt_iff.mp hkey
        rcases hlt_lex with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      omega
    simp [M, permMat, hne, hne_sigma]
  have hdet : M.det = ∏ r : S, M r r := by
    let e : S ≃ KeyWrap S := ⟨KeyWrap.mk, KeyWrap.val, fun _ => rfl, fun _ => rfl⟩
    let _ : Fintype (KeyWrap S) := Fintype.ofEquiv S e
    let _ : DecidableEq (KeyWrap S) := e.symm.decidableEq
    let _ : LinearOrder (KeyWrap S) := LinearOrder.lift' (fun x : KeyWrap S => key x.val)
      (fun x y h => e.symm.injective (key.injective h))
    let M' : Matrix (KeyWrap S) (KeyWrap S) (ZMod 2) := Matrix.reindex e e M
    have htri' : M'.IsUpperTriangular := by
      intro r c hlt
      exact htri (i := r.val) (j := c.val) hlt
    have h1 := Matrix.det_of_isUpperTriangular htri'
    rw [Matrix.det_reindex_self] at h1
    rw [h1]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  change M.det = 1
  rw [hdet]
  refine Finset.prod_eq_one (fun r _ => ?_)
  simp [M, permMat, Ne.symm (hne_fix r)]

/-! ### Mod-4 bordered determinant lemma -/

private lemma det_mod4_even_border {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (y₀ : Fin m)
    (hdiag : (2 : ℤ) ∣ H y₀ y₀)
    (hrow : ∀ c : Fin m, c ≠ y₀ → (2 : ℤ) ∣ H y₀ c)
    (hcol : ∀ r : Fin m, r ≠ y₀ → (2 : ℤ) ∣ H r y₀)
    (hminor : ((Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) : ℤ) : ZMod 2)
      = 1) :
    ((Matrix.det H : ℤ) : ZMod 4) = ((H y₀ y₀ : ℤ) : ZMod 4) := by
  classical
  -- Expand det H by Leibniz: split permutations σ into those fixing y₀ vs not fixing y₀.
  have hdet_eq : Matrix.det H =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
  -- If σ y₀ ≠ y₀, then σ⁻¹ y₀ ≠ y₀ as well, so BOTH H y₀ (σ y₀) and H (σ⁻¹ y₀) y₀ are even!
  have hnonfix_div4 : ∀ σ : Equiv.Perm (Fin m), σ y₀ ≠ y₀ →
      (4 : ℤ) ∣ (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r) := by
    intro σ hσ
    let r₁ : Fin m := σ⁻¹ y₀
    have hr₁_ne : r₁ ≠ y₀ := by
      intro h; apply hσ; calc σ y₀ = σ r₁ := by rw [h]
        _ = y₀ := by simp [r₁]
    have h1 : (2 : ℤ) ∣ H y₀ (σ y₀) := hrow (σ y₀) hσ
    have h2 : (2 : ℤ) ∣ H r₁ (σ r₁) := by
      have : σ r₁ = y₀ := by simp [r₁]
      rw [this]; exact hcol r₁ hr₁_ne
    have hmul : (4 : ℤ) ∣ H y₀ (σ y₀) * H r₁ (σ r₁) := by
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have hpair_dvd : H y₀ (σ y₀) * H r₁ (σ r₁) ∣ ∏ r : Fin m, H r (σ r) := by
      have hsub : ({y₀, r₁} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hdvd := Finset.prod_dvd_prod_of_subset ({y₀, r₁} : Finset (Fin m)) Finset.univ
        (fun r => H r (σ r)) hsub
      rw [Finset.prod_pair hr₁_ne.symm] at hdvd
      exact hdvd
    exact dvd_mul_of_dvd_right (dvd_trans hmul hpair_dvd) _
  -- Sum over σ fixing y₀ equals H y₀ y₀ * det (minor)
  let Sfix : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (fun σ => σ y₀ = y₀)
  have hsplit : Matrix.det H =
      (∑ σ ∈ Sfix, (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r)) +
      (∑ σ ∈ Finset.univ.filter (fun σ => σ y₀ ≠ y₀),
        (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r)) := by
    rw [hdet_eq]
    simpa [Sfix] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin
      m) => σ y₀ = y₀)
      (fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r))).symm
  have htail_div4 : (4 : ℤ) ∣
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ y₀ ≠ y₀),
        (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r) := by
    refine Finset.dvd_sum (fun σ hσ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact hnonfix_div4 σ hσ
  -- Biject Sfix with Equiv.Perm {x : Fin m // x ≠ y₀}
  let subPermEquiv : Equiv.Perm {x : Fin m // x ≠ y₀} ≃ {σ : Equiv.Perm (Fin m) // σ y₀ = y₀} :=
    { toFun := fun τ =>
        ⟨{ toFun := fun x => if hx : x = y₀ then y₀ else (τ ⟨x, hx⟩).1
           invFun := fun x => if hx : x = y₀ then y₀ else (τ⁻¹ ⟨x, hx⟩).1
           left_inv := fun x => by
             by_cases hx : x = y₀
             · simp [hx]
             · have hne : (τ ⟨x, hx⟩).1 ≠ y₀ := (τ ⟨x, hx⟩).2
               simp [hx, hne]
           right_inv := fun x => by
             by_cases hx : x = y₀
             · simp [hx]
             · have hne : (τ⁻¹ ⟨x, hx⟩).1 ≠ y₀ := (τ⁻¹ ⟨x, hx⟩).2
               simp only [dif_neg hx, dif_neg hne, Subtype.eta]
               exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩) }, by simp⟩
      invFun := fun σ =>
        { toFun := fun x => ⟨σ.1 x.1, fun h => x.2 (σ.1.injective (h.trans σ.2.symm))⟩
          invFun := fun x => ⟨σ.1⁻¹ x.1, fun h => x.2 (by
            have := congrArg σ.1 h; simpa [σ.2] using this)⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
      left_inv := fun τ => by
        ext x; simp [x.2]
      right_inv := fun σ => by
        apply Subtype.ext; ext x
        by_cases hx : x = y₀
        · subst hx; simp [σ.2]
        · simp [hx] }
  have hsign_eq : ∀ τ : Equiv.Perm {x : Fin m // x ≠ y₀},
      Equiv.Perm.sign (subPermEquiv τ).1 = Equiv.Perm.sign τ := by
    intro τ
    -- subPermEquiv τ is literally Equiv.Perm.ofSubtype τ!
    have hof : (subPermEquiv τ).1 = Equiv.Perm.ofSubtype τ := by
      ext x
      by_cases hx : x = y₀
      · subst hx
        simp [subPermEquiv, Equiv.Perm.ofSubtype_apply_of_not_mem]
      · simp [subPermEquiv, Equiv.Perm.ofSubtype_apply_of_mem, hx]
    rw [hof, Equiv.Perm.sign_ofSubtype]
  have hfix_sum : (∑ σ ∈ Sfix, (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, H r (σ r)) =
      H y₀ y₀ * Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) := by
    have hminor_det : Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) =
        ∑ τ : Equiv.Perm {x : Fin m // x ≠ y₀}, (Equiv.Perm.sign τ : ℤ) *
          ∏ r : {x : Fin m // x ≠ y₀}, H r.1 (τ r).1 := by
      rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
    rw [hminor_det, Finset.mul_sum]
    refine (Finset.sum_bij (fun τ _ => (subPermEquiv τ).1) ?_ ?_ ?_ ?_).symm
    · intro τ _; simp [Sfix, (subPermEquiv τ).2]
    · intro τ₁ _ τ₂ _ h
      exact subPermEquiv.injective (Subtype.ext h)
    · intro σ hσ
      simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨subPermEquiv.symm ⟨σ, hσ⟩, Finset.mem_univ _,
        congrArg Subtype.val (subPermEquiv.apply_symm_apply ⟨σ, hσ⟩)⟩
    · intro τ _
      rw [hsign_eq τ]
      have hprod : (∏ r : Fin m, H r ((subPermEquiv τ).1 r)) =
          H y₀ y₀ * ∏ r : {x : Fin m // x ≠ y₀}, H r.1 (τ r).1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r => H r ((subPermEquiv τ).1 r))
          (Finset.mem_univ y₀)]
        rw [(subPermEquiv τ).2]
        congr 1
        refine (Finset.prod_bij (fun (r : {x : Fin m // x ≠ y₀}) _ => r.1) ?_ ?_ ?_ ?_).symm
        · intro r _; exact Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ r.1⟩
        · intro r₁ _ r₂ _ h; exact Subtype.ext h
        · intro r hr
          exact ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩
        · intro r _; simp [subPermEquiv, r.2]
      rw [hprod]; ring
  have hminor_odd : (2 : ℤ) ∣
      Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) - 1 := by
    have h0 : ((Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) -
      1 : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hminor, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  have hdiff_div4 : (4 : ℤ) ∣ Matrix.det H - H y₀ y₀ := by
    rw [hsplit, hfix_sum]
    rcases hdiag with ⟨a, ha⟩
    rcases hminor_odd with ⟨b, hb⟩
    rcases htail_div4 with ⟨c, hc⟩
    refine ⟨a * b + c, ?_⟩
    have hminor_eq : Matrix.det (Matrix.of fun r c : {x : Fin m // x ≠ y₀} => H r.1 c.1) =
      2 * b + 1 := by
      linarith
    rw [ha, hminor_eq, hc]
    ring
  have hz : ((Matrix.det H - H y₀ y₀ : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdiff_div4
  rw [Int.cast_sub] at hz
  exact sub_eq_zero.mp hz

/-! ### Mod-4 Burau quadratic form & linking number congruence -/


private def indVec {n : ℕ} (c : Fin n → Bool) : Fin n → ℤ :=
  fun k => if c k then 0 else 1

private def quadForm {n : ℕ} (u : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  ∑ r : Fin n, ∑ c : Fin n, u r * A r c * v c

private lemma quadForm_add {n : ℕ} (u : Fin n → ℤ) (A B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n →
  ℤ) :
    quadForm u (A + B) v = quadForm u A v + quadForm u B v := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma quadForm_sub {n : ℕ} (u : Fin n → ℤ) (A B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n →
  ℤ) :
    quadForm u (A - B) v = quadForm u A v - quadForm u B v := by
  simp only [quadForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma quadForm_perm_left {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    quadForm u (permMat σ * A) v = quadForm (fun k => u (σ k)) A v := by
  unfold quadForm
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  have h1 : ∀ r c : Fin n,
      (∑ k : Fin n, (if r = σ k then (1 : ℤ) else 0) * A k c) = A (σ⁻¹ r) c := by
    intro r c
    rw [Finset.sum_eq_single (σ⁻¹ r)]
    · simp
    · intro k _ hk
      have hne : r ≠ σ k := fun h => hk (by rw [h]; simp)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  refine (Fintype.sum_equiv σ _ _ (fun r => ?_)).symm
  simp

private lemma quadForm_perm_right {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    quadForm u (A * permMat σ) v = quadForm u A (fun k => v (σ⁻¹ k)) := by
  unfold quadForm
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  have h1 : ∀ r c : Fin n,
      (∑ k : Fin n, A r k * (if k = σ c then (1 : ℤ) else 0)) = A r (σ c) := by
    intro r c
    rw [Finset.sum_eq_single (σ c)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  refine Fintype.sum_equiv σ _ _ (fun c => ?_)
  simp

private lemma quadForm_perm_sub_burauGen {n : ℕ} (c : Fin n → Bool) (i : ℕ) (pos : Bool)
    (hi : i + 1 < n) :
    ((quadForm (indVec c) (permMat (braidStepPerm n (i, pos)) - burauGen n (i, pos))
      (indVec (fun k => c (braidStepPerm n (i, pos) k))) : ℤ) : ZMod 4) =
    ((2 * (if pos then (if c ⟨i, Nat.lt_of_succ_lt hi⟩ == false && c ⟨i +
      1, hi⟩ == true then 1 else 0)
           else (if c ⟨i, Nat.lt_of_succ_lt hi⟩ == true && c ⟨i +
             1, hi⟩ == false then -1 else 0)) : ℤ) : ZMod 4) := by
  set i0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  set i1 : Fin n := ⟨i + 1, hi⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  set D : Matrix (Fin n) (Fin n) ℤ := permMat (braidStepPerm n (i, pos)) - burauGen n (i, pos)
  have hD_zero : ∀ r k : Fin n, (r ≠ i0 ∧ r ≠ i1) ∨ (k ≠ i0 ∧ k ≠ i1) → D r k = 0 := by
    intro r k h
    simp only [D, Matrix.sub_apply, permMat, burauGen, braidStepPerm, Matrix.of_apply, dif_pos hi,
      if_pos hi]
    rcases h with ⟨hr0, hr1⟩ | ⟨hk0, hk1⟩
    · have hr0' : r.1 ≠ i := fun h => hr0 (Fin.ext h)
      have hr1' : r.1 ≠ i + 1 := fun h => hr1 (Fin.ext h)
      by_cases hk0 : k = i0
      · subst hk0
        rw [Equiv.swap_apply_left]
        simp [hr0', hr1', hr1, hr0, i0, i1]
      · by_cases hk1 : k = i1
        · subst hk1
          rw [Equiv.swap_apply_right]
          simp [hr0', hr1', hr0, hr1, i0, i1]
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]; simp [hr0', hr1']
    · have hk0' : k.1 ≠ i := fun h => hk0 (Fin.ext h)
      have hk1' : k.1 ≠ i + 1 := fun h => hk1 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
      simp [hk0', hk1']
  have hsum : quadForm (indVec c) D (indVec (fun k => c (braidStepPerm n (i, pos) k))) =
      indVec c i0 * D i0 i0 * indVec c i1 + indVec c i0 * D i0 i1 * indVec c i0 +
      indVec c i1 * D i1 i0 * indVec c i1 + indVec c i1 * D i1 i1 * indVec c i0 := by
    unfold quadForm
    have hrow : ∀ r : Fin n,
        (∑ k : Fin n, indVec c r * D r k * indVec (fun x => c (braidStepPerm n (i, pos) x)) k) =
        indVec c r * D r i0 * indVec c i1 + indVec c r * D r i1 * indVec c i0 := by
      intro r
      rw [Finset.sum_eq_add i0 i1 hne]
      · simp only [braidStepPerm, dif_pos hi, indVec]
        change _ * D r i0 * (if c (Equiv.swap i0 i1 i0) = true then 0 else 1) +
            _ * D r i1 * (if c (Equiv.swap i0 i1 i1) = true then 0 else 1) = _
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · intro k _ hk; rw [hD_zero r k (Or.inr hk)]; simp
      · intro h; exact (h (Finset.mem_univ i0)).elim
      · intro h; exact (h (Finset.mem_univ i1)).elim
    simp_rw [hrow]
    rw [Finset.sum_eq_add i0 i1 hne]
    · ring
    · intro r _ hr; rw [hD_zero r i0 (Or.inl hr), hD_zero r i1 (Or.inl hr)]; simp
    · intro h; exact (h (Finset.mem_univ i0)).elim
    · intro h; exact (h (Finset.mem_univ i1)).elim
  have hD00 : D i0 i0 = if pos then -2 else 0 := by
    cases pos <;> simp [D, permMat, burauGen, braidStepPerm, hi, i0, i1, hne]
  have hD01 : D i0 i1 = if pos then 2 else 0 := by
    cases pos <;> simp [D, permMat, burauGen, braidStepPerm, hi, i0, i1]
  have hD10 : D i1 i0 = if pos then 0 else 2 := by
    cases pos <;> simp [D, permMat, burauGen, braidStepPerm, hi, i0, i1]
  have hD11 : D i1 i1 = if pos then 0 else -2 := by
    cases pos <;> simp [D, permMat, burauGen, braidStepPerm, hi, i0, i1, hne.symm]
  rw [hsum, hD00, hD01, hD10, hD11]
  simp only [indVec]
  cases c i0 <;> cases c i1 <;> cases pos <;> decide

private lemma quadForm_burau_mod4 {n : ℕ} (c : Fin n → Bool) (w : BraidWord)
    (hw : IsValidBraid n w) :
    ((quadForm (indVec c) (permMat (braidPerm n w) - burauMat n w)
      (indVec (fun k => c (braidPerm n w k))) : ℤ) : ZMod 4) =
    ((2 * overLkAux (List.ofFn c) w : ℤ) : ZMod 4) := by
  induction w generalizing c with
  | nil =>
    simp [braidPerm, burauMat, permMat_one, overLkAux, quadForm]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < n := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid n rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    set s := braidStepPerm n (i, pos)
    set τ := braidPerm n rest
    set c' : Fin n → Bool := fun k => c (s k)
    have hmat_id :
        permMat (s * τ) - burauGen n (i, pos) * burauMat n rest =
          (permMat s - burauGen n (i, pos)) * permMat τ +
          permMat s * (permMat τ - burauMat n rest) -
          (permMat s - burauGen n (i, pos)) * (permMat τ - burauMat n rest) := by
      rw [permMat_mul]; noncomm_ring
    have hcross_div4 : (4 : ℤ) ∣
        quadForm (indVec c)
          ((permMat s - burauGen n (i, pos)) * (permMat τ - burauMat n rest))
          (indVec (fun k => c ((s * τ) k))) := by
      unfold quadForm
      refine Finset.dvd_sum (fun r _ => Finset.dvd_sum (fun k _ => ?_))
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum (fun j _ => ?_)
      have h1 : (2 : ℤ) ∣ (permMat s - burauGen n (i, pos)) r j := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
        simp only [Matrix.sub_apply, Int.cast_sub]
        rw [burauGen_mod2 n (i, pos) r j, sub_self]
      have h2 : (2 : ℤ) ∣ (permMat τ - burauMat n rest) j k := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
        simp only [Matrix.sub_apply, Int.cast_sub]
        have hm := congrFun (congrFun (burauMat_map_zmod2 n rest) j) k
        simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
        rw [hm, sub_self]
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have hcross_z4 :
        ((quadForm (indVec c)
          ((permMat s - burauGen n (i, pos)) * (permMat τ - burauMat n rest))
          (indVec (fun k => c ((s * τ) k))) : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hcross_div4
    simp only [braidPerm, burauMat]
    rw [hmat_id, quadForm_sub, quadForm_add, Int.cast_sub, Int.cast_add, hcross_z4, sub_zero]
    have hterm1 :
        quadForm (indVec c) ((permMat s - burauGen n (i, pos)) * permMat τ)
          (indVec (fun k => c ((s * τ) k))) =
        quadForm (indVec c) (permMat s - burauGen n (i, pos)) (indVec c') := by
      rw [quadForm_perm_right]
      congr 1; funext k
      simp [indVec, c', Equiv.Perm.mul_apply]
    have hterm2 :
        quadForm (indVec c) (permMat s * (permMat τ - burauMat n rest))
          (indVec (fun k => c ((s * τ) k))) =
        quadForm (indVec c') (permMat τ - burauMat n rest) (indVec (fun k => c' (τ k))) := by
      rw [quadForm_perm_left]
      rfl
    rw [hterm1, hterm2, quadForm_perm_sub_burauGen c i pos hi, ih c' hrest]
    have hswap_list : listSwap false (List.ofFn c) i = List.ofFn c' :=
      listSwap_ofFn false c (i, pos) hi
    have hget0 : (List.ofFn c).getD i false = c ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      simp [List.getD_eq_getElem?_getD, Nat.lt_of_succ_lt hi]
    have hget1 : (List.ofFn c).getD (i + 1) false = c ⟨i + 1, hi⟩ := by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [overLkAux]
    rw [hswap_list, hget0, hget1]
    simp only [mul_add, Int.cast_add]

/-! ### Knot oddness, 2-component mod-4 det, and rank-1 band flip -/

private lemma knot_redBurauDet_odd (n : ℕ) (hn : n % 2 = 1) (w : BraidWord)
    (hsingle : ∀ i j : Fin n, ∃ k : ℕ, (braidPerm n w ^ k) i = j) :
    ((redBurauDet n w : ℤ) : ZMod 2) = 1 := by
  rw [redBurauDet_eq_topLeft_det n hn w]
  have hmap : ((Matrix.det (topLeftSub (1 - burauMat n w)) : ℤ) : ZMod 2) =
      Matrix.det ((topLeftSub (1 - burauMat n w)).map (Int.castRingHom (ZMod 2))) := by
    change (Int.castRingHom (ZMod 2)) (Matrix.det (topLeftSub (1 - burauMat n w))) = _
    rw [RingHom.map_det]; rfl
  rw [hmap]
  let S : Finset (Fin n) := Finset.univ.erase ⟨n - 1, by omega⟩
  let e : Fin (n - 1) ≃ S :=
    { toFun := fun r => ⟨⟨r.1, by omega⟩, Finset.mem_erase.mpr ⟨by
        intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
      invFun := fun x => ⟨x.1.1, by
        have hne : x.1 ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp x.2).1
        have hval : x.1.1 ≠ n - 1 := fun h => hne (Fin.ext h)
        omega⟩
      left_inv := fun r => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  have hre : Matrix.det ((topLeftSub (1 - burauMat n w)).map (Int.castRingHom (ZMod 2))) =
      Matrix.det (Matrix.of fun r c : S =>
        (((if r.1 = c.1 then (1 : ℤ) else 0) - permMat (braidPerm n w) r.1 c.1 : ℤ) : ZMod 2)) := by
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, topLeftSub,
      Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Int.coe_castRingHom, Int.cast_sub]
    have hr_eq : (⟨(e.symm r).1, Nat.lt_of_lt_of_le (e.symm r).isLt (Nat.sub_le n 1)⟩ : Fin n) =
      r.1 :=
      Fin.ext rfl
    have hc_eq : (⟨(e.symm c).1, Nat.lt_of_lt_of_le (e.symm c).isLt (Nat.sub_le n 1)⟩ : Fin n) =
      c.1 :=
      Fin.ext rfl
    rw [hr_eq, hc_eq]
    have hm := congrFun (congrFun (burauMat_map_zmod2 n w) r.1) c.1
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
    rw [hm]
  rw [hre]
  refine det_id_sub_perm_escape_zmod2 (braidPerm n w) S ?_
  intro x _
  obtain ⟨k, hk⟩ := hsingle x ⟨n - 1, by omega⟩
  exact ⟨k, by rw [hk]; simp [S]⟩

private lemma twoComp_redBurauDet_mod4 (n : ℕ) (hn : n % 2 = 1) (w : BraidWord)
    (hw : IsValidBraid n w)
    (comp : Fin n → Bool)
    (hpres : ∀ i : Fin n, comp (braidPerm n w i) = comp i)
    (hfalse : ∃ i : Fin n, comp i = false)
    (hlast : comp ⟨n - 1, by omega⟩ = true)
    (htrans : ∀ i j : Fin n, comp i = comp j → ∃ k : ℕ, (braidPerm n w ^ k) i = j) :
    ((redBurauDet n w : ℤ) : ZMod 4) =
      ((2 * overLkAux (List.ofFn comp) w : ℤ) : ZMod 4) := by
  classical
  have h1 : redBurauDet n w = Matrix.det (topLeftSub (1 - burauMat n w)) :=
    redBurauDet_eq_topLeft_det n hn w
  rcases hfalse with ⟨x₀, hx₀⟩
  have hx₀_lt : x₀.1 < n - 1 := by
    have hne : x₀ ≠ ⟨n - 1, by omega⟩ := by
      intro h; rw [h, hlast] at hx₀; exact Bool.false_ne_true hx₀.symm
    have hval : x₀.1 ≠ n - 1 := fun h => hne (Fin.ext h)
    omega
  let y₀ : Fin (n - 1) := ⟨x₀.1, hx₀_lt⟩
  let A : Matrix (Fin n) (Fin n) ℤ := 1 - burauMat n w
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := topLeftSub A
  let cSub : Fin (n - 1) → Bool := fun r => comp ⟨r.1, by omega⟩
  have hy₀_false : cSub y₀ = false := by
    change comp ⟨x₀.1, by omega⟩ = false
    simpa using hx₀
  let Lmat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    1 + rankOneMat (fun r => if r = y₀ then 1 else 0)
      (fun c => if c ≠ y₀ ∧ cSub c = false then 1 else 0)
  have hL_det : Matrix.det Lmat = 1 := by
    rw [det_one_add_rankOne]
    have hzero : ∑ r : Fin (n - 1),
        (if r = y₀ then (1 : ℤ) else 0) * (if r ≠ y₀ ∧ cSub r = false then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun r _ => ?_)
      by_cases h : r = y₀ <;> simp [h]
    rw [hzero, add_zero]
  let H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := Lmat * B * Lmat.transpose
  have hH_det : Matrix.det H = redBurauDet n w := by
    rw [h1]
    simp only [H, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
    rfl
  have hL_apply : ∀ r c : Fin (n - 1),
      Lmat r c = if r = y₀ then (if cSub c = false then 1 else 0) else (if r =
        c then 1 else 0) := by
    intro r c
    simp only [Lmat, Matrix.add_apply, Matrix.one_apply, rankOneMat, Matrix.of_apply]
    by_cases hr : r = y₀
    · subst hr
      by_cases hc : c = y₀
      · subst hc; simp [hy₀_false]
      · simp [hc, Ne.symm hc]
    · simp [hr]
  have hLB_y0 : ∀ c : Fin (n - 1),
      (Lmat * B) y₀ c = ∑ k : Fin (n - 1), (if cSub k = false then 1 else 0) * B k c := by
    intro c
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hL_apply y₀ k]; simp
  have hLB_ne : ∀ r c : Fin (n - 1), r ≠ y₀ → (Lmat * B) r c = B r c := by
    intro r c hr
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · rw [hL_apply r r]; simp [hr]
    · intro k _ hk; rw [hL_apply r k]; simp [hr, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hH_entry : ∀ r c : Fin (n - 1), H r c = ∑ k : Fin (n - 1), (Lmat * B) r k * Lmat c k := by
    intro r c
    change ((Lmat * B) * Lmat.transpose) r c = _
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hH_y0_y0 : H y₀ y₀ = quadForm (indVec comp) A (indVec comp) := by
    have h1' : H y₀ y₀ =
        ∑ r : Fin (n - 1), ∑ c : Fin (n - 1),
          (if cSub r = false then (1 : ℤ) else 0) * B r c *
            (if cSub c = false then (1 : ℤ) else 0) := by
      rw [hH_entry]
      have : ∀ c : Fin (n - 1), (Lmat * B) y₀ c * Lmat y₀ c =
          ∑ r : Fin (n - 1), (if cSub r = false then (1 : ℤ) else 0) * B r c *
            (if cSub c = false then (1 : ℤ) else 0) := by
        intro c
        rw [hLB_y0 c, hL_apply y₀ c]
        rw [if_pos rfl, Finset.sum_mul]
      simp_rw [this]
      rw [Finset.sum_comm]
    rw [h1']
    unfold quadForm
    have hsplit_fin : ∀ f : Fin n → ℤ, f ⟨n - 1, by omega⟩ = 0 →
        (∑ r : Fin n, f r) = ∑ r : Fin (n - 1), f ⟨r.1, by omega⟩ := by
      intro f hf
      have hcast : n = (n - 1) + 1 := by omega
      have heq : (∑ r : Fin n, f r) = ∑ r : Fin ((n - 1) + 1), f ⟨r.1, by omega⟩ :=
        Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun _ => rfl)
      rw [heq, Fin.sum_univ_castSucc]
      have hlast' : f ⟨(Fin.last (n - 1)).1, by omega⟩ = 0 := hf
      rw [hlast', add_zero]
      rfl
    rw [hsplit_fin _ (by simp [indVec, hlast])]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hsplit_fin _ (by simp [indVec, hlast])]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [B, topLeftSub, Matrix.of_apply, cSub, indVec]
    have hbool : ∀ b : Bool, (if b = false then (1 : ℤ) else 0) = (if b = true then 0 else 1) := by
      intro b; cases b <;> rfl
    rw [hbool, hbool]
  have hH_y0_c : ∀ c : Fin (n - 1), c ≠ y₀ →
      H y₀ c = ∑ k : Fin n, indVec comp k * A k ⟨c.1, by omega⟩ := by
    intro c hc
    have h1' : H y₀ c = (Lmat * B) y₀ c := by
      rw [hH_entry, Finset.sum_eq_single c]
      · rw [hL_apply c c]; simp [hc]
      · intro k _ hk; rw [hL_apply c k]; simp [hc, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ c)).elim
    rw [h1', hLB_y0 c]
    have hcast : n = (n - 1) + 1 := by omega
    have heq : (∑ k : Fin n, indVec comp k * A k ⟨c.1, by omega⟩) =
        ∑ k : Fin ((n - 1) + 1), indVec comp ⟨k.1, by omega⟩ * A ⟨k.1, by omega⟩ ⟨c.1, by omega⟩ :=
      Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun _ => rfl)
    rw [heq, Fin.sum_univ_castSucc]
    have hlast0 : indVec comp ⟨(Fin.last (n - 1)).1, by omega⟩ = 0 := by simp [indVec, hlast]
    rw [hlast0, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [B, topLeftSub, Matrix.of_apply, cSub, indVec, Fin.val_castSucc]
    have hbool : ∀ b : Bool, (if b = false then (1 : ℤ) else 0) = (if b = true then 0 else 1) := by
      intro b; cases b <;> rfl
    rw [hbool]
  have hH_r_y0 : ∀ r : Fin (n - 1), r ≠ y₀ →
      H r y₀ = ∑ k : Fin n, A ⟨r.1, by omega⟩ k * indVec comp k := by
    intro r hr
    rw [hH_entry]
    have h1' : (∑ k : Fin (n - 1), (Lmat * B) r k * Lmat y₀ k) =
        ∑ k : Fin (n - 1), B r k * (if cSub k = false then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hLB_ne r k hr, hL_apply y₀ k]; simp
    rw [h1']
    have hcast : n = (n - 1) + 1 := by omega
    have heq : (∑ k : Fin n, A ⟨r.1, by omega⟩ k * indVec comp k) =
        ∑ k : Fin ((n - 1) + 1), A ⟨r.1, by omega⟩ ⟨k.1, by omega⟩ * indVec comp ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun _ => rfl)
    rw [heq, Fin.sum_univ_castSucc]
    have hlast0 : indVec comp ⟨(Fin.last (n - 1)).1, by omega⟩ = 0 := by simp [indVec, hlast]
    rw [hlast0, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [B, topLeftSub, Matrix.of_apply, cSub, indVec, Fin.val_castSucc]
    have hbool : ∀ b : Bool, (if b = false then (1 : ℤ) else 0) = (if b = true then 0 else 1) := by
      intro b; cases b <;> rfl
    rw [hbool]
  have hH_rc : ∀ r c : Fin (n - 1), r ≠ y₀ → c ≠ y₀ → H r c = B r c := by
    intro r c hr hc
    rw [hH_entry, Finset.sum_eq_single c]
    · rw [hLB_ne r c hr, hL_apply c c]; simp [hc]
    · intro k _ hk; rw [hL_apply c k]; simp [hc, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ c)).elim
  -- Mod-2 vanishing of row sums and col sums of (1 - P) weighted by indVec comp
  have hrow_even : ∀ c : Fin (n - 1), c ≠ y₀ → (2 : ℤ) ∣ H y₀ c := by
    intro c hc
    rw [hH_y0_c c hc]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [Int.cast_sum]
    have hA_mod2 : ∀ k : Fin n,
        ((indVec comp k * A k ⟨c.1, by omega⟩ : ℤ) : ZMod 2) =
          ((indVec comp k * ((1 : Matrix (Fin n) (Fin n) ℤ) - permMat (braidPerm n w))
            k ⟨c.1, by omega⟩ : ℤ) : ZMod 2) := by
      intro k
      simp only [A, Matrix.sub_apply, Int.cast_mul, Int.cast_sub]
      have hm := congrFun (congrFun (burauMat_map_zmod2 n w) k) ⟨c.1, by omega⟩
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
      rw [hm]
    simp_rw [hA_mod2, ← Int.cast_sum]
    suffices h0 : ∑ k : Fin n, indVec comp k *
        ((1 : Matrix (Fin n) (Fin n) ℤ) - permMat (braidPerm n w)) k ⟨c.1, by omega⟩ = 0 by
      rw [h0, Int.cast_zero]
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, permMat,
      Matrix.of_apply]
    have hs1 : ∑ k : Fin n, indVec comp k * (if k = ⟨c.1, by omega⟩ then (1 : ℤ) else 0) =
        indVec comp ⟨c.1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨c.1, by omega⟩]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs2 : ∑ k : Fin n, indVec comp k *
        (if k = braidPerm n w ⟨c.1, by omega⟩ then (1 : ℤ) else 0) =
        indVec comp (braidPerm n w ⟨c.1, by omega⟩) := by
      rw [Finset.sum_eq_single (braidPerm n w ⟨c.1, by omega⟩)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs1, hs2]
    simp only [indVec]
    rw [hpres, sub_self]
  have hcol_even : ∀ r : Fin (n - 1), r ≠ y₀ → (2 : ℤ) ∣ H r y₀ := by
    intro r hr
    rw [hH_r_y0 r hr]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [Int.cast_sum]
    have hA_mod2 : ∀ k : Fin n,
        ((A ⟨r.1, by omega⟩ k * indVec comp k : ℤ) : ZMod 2) =
          ((((1 : Matrix (Fin n) (Fin n) ℤ) - permMat (braidPerm n w))
            ⟨r.1, by omega⟩ k * indVec comp k : ℤ) : ZMod 2) := by
      intro k
      simp only [A, Matrix.sub_apply, Int.cast_mul, Int.cast_sub]
      have hm := congrFun (congrFun (burauMat_map_zmod2 n w) ⟨r.1, by omega⟩) k
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
      rw [hm]
    simp_rw [hA_mod2, ← Int.cast_sum]
    suffices h0 : ∑ k : Fin n,
        ((1 : Matrix (Fin n) (Fin n) ℤ) - permMat (braidPerm n w)) ⟨r.1, by omega⟩ k *
          indVec comp k = 0 by
      rw [h0, Int.cast_zero]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, permMat,
      Matrix.of_apply]
    have hs1 : ∑ k : Fin n, (if (⟨r.1, by omega⟩ : Fin n) = k then (1 : ℤ) else 0) * indVec comp k =
        indVec comp ⟨r.1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs2 : ∑ k : Fin n, (if (⟨r.1, by omega⟩ : Fin n) = braidPerm n w k then (1 : ℤ) else 0) *
        indVec comp k = indVec comp ((braidPerm n w)⁻¹ ⟨r.1, by omega⟩) := by
      rw [Finset.sum_eq_single ((braidPerm n w)⁻¹ ⟨r.1, by omega⟩)]
      · simp
      · intro k _ hk
        have hne : (⟨r.1, by omega⟩ : Fin n) ≠ braidPerm n w k := fun h => hk (by rw [h]; simp)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs1, hs2]
    have hpres_inv : comp ((braidPerm n w)⁻¹ ⟨r.1, by omega⟩) = comp ⟨r.1, by omega⟩ := by
      have := hpres ((braidPerm n w)⁻¹ ⟨r.1, by omega⟩)
      simpa using this.symm
    simp only [indVec]
    rw [hpres_inv, sub_self]
  have hquad_perm_eq :
      quadForm (indVec comp) A (indVec comp) =
        quadForm (indVec comp) (permMat (braidPerm n w) - burauMat n w)
          (indVec (fun k => comp (braidPerm n w k))) := by
    have hfun : (fun k => comp (braidPerm n w k)) = comp := funext hpres
    rw [hfun]
    have hzero : quadForm (indVec comp) (1 - permMat (braidPerm n w)) (indVec comp) = 0 := by
      unfold quadForm
      simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        permMat, Matrix.of_apply]
      have hs1 : ∑ r : Fin n, ∑ c : Fin n, indVec comp r * (if r =
        c then (1 : ℤ) else 0) * indVec comp c =
          ∑ r : Fin n, indVec comp r * indVec comp r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hs2 : ∑ r : Fin n, ∑ c : Fin n, indVec comp r *
            (if r = braidPerm n w c then (1 : ℤ) else 0) * indVec comp c =
          ∑ c : Fin n, indVec comp c * indVec comp c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_eq_single (braidPerm n w c)]
        · simp [indVec, hpres]
        · intro r _ hr; simp [hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2, sub_self]
    have hsplit : A = (1 - permMat (braidPerm n w)) + (permMat (braidPerm n w) - burauMat n w) := by
      simp [A]
    rw [hsplit, quadForm_add, hzero, zero_add]
  have hdiag_even : (2 : ℤ) ∣ H y₀ y₀ := by
    rw [hH_y0_y0, hquad_perm_eq]
    have h4 := quadForm_burau_mod4 comp w hw
    have hsub : ((quadForm (indVec comp) (permMat (braidPerm n w) - burauMat n w)
        (indVec (fun k => comp (braidPerm n w k))) -
          2 * overLkAux (List.ofFn comp) w : ℤ) : ZMod 4) = 0 := by
      rw [Int.cast_sub, h4, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsub
    exact ⟨2 * t + overLkAux (List.ofFn comp) w, by push_cast at ht; linarith⟩
  have hminor : ((Matrix.det (Matrix.of fun r c : {x : Fin (n -
    1) // x ≠ y₀} => H r.1 c.1) : ℤ) : ZMod 2) = 1 := by
    have hmap : ((Matrix.det (Matrix.of fun r c : {x : Fin (n -
      1) // x ≠ y₀} => H r.1 c.1) : ℤ) : ZMod 2) =
        Matrix.det ((Matrix.of fun r c : {x : Fin (n -
          1) // x ≠ y₀} => H r.1 c.1).map (Int.castRingHom (ZMod 2))) := by
      change (Int.castRingHom (ZMod 2)) (Matrix.det _) = _
      rw [RingHom.map_det]; rfl
    rw [hmap]
    let S : Finset (Fin n) := (Finset.univ.erase ⟨n - 1, by omega⟩).erase x₀
    let e : {x : Fin (n - 1) // x ≠ y₀} ≃ S :=
      { toFun := fun r => ⟨⟨r.1.1, by omega⟩, by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h; apply r.2; exact Fin.ext (congrArg (fun z : Fin n => z.1) h)
          · intro h; have := congrArg (fun z : Fin n => z.1) h; dsimp at this; omega⟩
        invFun := fun x =>
          ⟨⟨x.1.1, by
            have hne := (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1
            have hval : x.1.1 ≠ n - 1 := fun h => hne (Fin.ext h)
            omega⟩, by
            have hne := (Finset.mem_erase.mp x.2).1
            intro h; apply hne; exact Fin.ext (congrArg (fun z : Fin (n - 1) => z.1) h)⟩
        left_inv := fun r => Subtype.ext (Fin.ext rfl)
        right_inv := fun x => Subtype.ext (Fin.ext rfl) }
    have hre : Matrix.det ((Matrix.of fun r c : {x : Fin (n -
      1) // x ≠ y₀} => H r.1 c.1).map (Int.castRingHom (ZMod 2))) =
        Matrix.det (Matrix.of fun r c : S =>
          (((if r.1 = c.1 then (1 : ℤ) else 0) -
            permMat (braidPerm n w) r.1 c.1 : ℤ) : ZMod 2)) := by
      rw [← Matrix.det_reindex_self e]
      congr 1; ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom]
      rw [hH_rc (e.symm r).1 (e.symm c).1 (e.symm r).2 (e.symm c).2]
      simp only [B, topLeftSub, A, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
        Int.cast_sub]
      have hr_eq : (⟨(e.symm r).1.1,
        Nat.lt_of_lt_of_le (e.symm r).1.isLt (Nat.sub_le n 1)⟩ : Fin n) = r.1 :=
        Fin.ext rfl
      have hc_eq : (⟨(e.symm c).1.1,
        Nat.lt_of_lt_of_le (e.symm c).1.isLt (Nat.sub_le n 1)⟩ : Fin n) = c.1 :=
        Fin.ext rfl
      rw [hr_eq, hc_eq]
      have hm := congrFun (congrFun (burauMat_map_zmod2 n w) r.1) c.1
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
      rw [hm]
    rw [hre]
    refine det_id_sub_perm_escape_zmod2 (braidPerm n w) S ?_
    intro x _
    cases hx : comp x
    · obtain ⟨k, hk⟩ := htrans x x₀ (hx.trans hx₀.symm)
      exact ⟨k, by rw [hk]; simp [S]⟩
    · obtain ⟨k, hk⟩ := htrans x ⟨n - 1, by omega⟩ (hx.trans hlast.symm)
      exact ⟨k, by rw [hk]; simp [S]⟩
  rw [← hH_det, det_mod4_even_border H y₀ hdiag_even hrow_even hcol_even hminor,
    hH_y0_y0, hquad_perm_eq, quadForm_burau_mod4 comp w hw]

private lemma burauGen_eq_one_add_sub_rankOne (n i : ℕ) (hi : i + 1 < n) :
    let u : Fin n → ℤ := fun r => if r.1 = i ∨ r.1 = i + 1 then 1 else 0
    let v : Fin n → ℤ := fun c => if c.1 = i then 1 else if c.1 = i + 1 then -1 else 0
    burauGen n (i, true) = 1 + rankOneMat u v ∧
    burauGen n (i, false) = 1 - rankOneMat u v := by
  intro u v
  constructor <;> (
    ext r c
    simp only [burauGen, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, rankOneMat,
      Matrix.of_apply, if_pos hi, u, v]
    by_cases hr0 : r.1 = i <;> by_cases hr1 : r.1 = i + 1 <;>
    by_cases hc0 : c.1 = i <;> by_cases hc1 : c.1 = i + 1
    all_goals first | omega | (
      have hrc : (r = c) ↔ (r.1 = c.1) := ⟨congrArg Fin.val, Fin.ext⟩
      simp [hr0, hr1, hc0, hc1, hrc])
  )

private lemma mul_rankOne_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    M₁ * rankOneMat u v * M₂ = rankOneMat (M₁.mulVec u) (M₂.transpose.mulVec v) := by
  ext r c
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

private lemma redBurauDet_band_flip (n : ℕ) (hn : n % 2 = 1) (w₁ w₂ : BraidWord) (i : ℕ)
    (hi : i + 1 < n) :
    redBurauDet n (w₁ ++ [(i, true)] ++ w₂) + redBurauDet n (w₁ ++ [(i, false)] ++ w₂) =
      2 * redBurauDet n (w₁ ++ w₂) := by
  rw [redBurauDet_eq_topLeft_det n hn, redBurauDet_eq_topLeft_det n hn,
    redBurauDet_eq_topLeft_det n hn]
  have hgen := burauGen_eq_one_add_sub_rankOne n i hi
  set u : Fin n → ℤ := fun r => if r.1 = i ∨ r.1 = i + 1 then 1 else 0
  set v : Fin n → ℤ := fun c => if c.1 = i then 1 else if c.1 = i + 1 then -1 else 0
  set M₁ := burauMat n w₁
  set M₂ := burauMat n w₂
  set a : Fin (n - 1) → ℤ := fun r => (M₁.mulVec u) ⟨r.1, by omega⟩
  set b : Fin (n - 1) → ℤ := fun c => (M₂.transpose.mulVec v) ⟨c.1, by omega⟩
  have hplus : topLeftSub (1 - burauMat n (w₁ ++ [(i, true)] ++ w₂)) =
      topLeftSub (1 - M₁ * M₂) - rankOneMat a b := by
    rw [burauMat_append, burauMat_append]
    simp only [burauMat, mul_one, hgen.1, mul_add, add_mul, mul_rankOne_mul]
    ext r c
    simp only [topLeftSub, rankOneMat, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      a, b, M₁, M₂]
    ring
  have hminus : topLeftSub (1 - burauMat n (w₁ ++ [(i, false)] ++ w₂)) =
      topLeftSub (1 - M₁ * M₂) + rankOneMat a b := by
    rw [burauMat_append, burauMat_append]
    simp only [burauMat, mul_one, hgen.2, mul_sub, sub_mul, mul_rankOne_mul]
    ext r c
    simp only [topLeftSub, rankOneMat, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      a, b, M₁, M₂]
    ring
  have hmid : burauMat n (w₁ ++ w₂) = M₁ * M₂ := burauMat_append n w₁ w₂
  rw [hplus, hminus, hmid, add_comm]
  exact det_add_rankOne_add_sub (topLeftSub (1 - M₁ * M₂)) a b


/-! ### Part 5: Final glue — handleslide construction, stabilization, and Arf invariant flip -/

private lemma stepList_ofFn {α : Type*} (d : α) {n : ℕ} (f : Fin n → α) (w : BraidWord)
    (hw : IsValidBraid n w) :
    stepList d (List.ofFn f) w = List.ofFn (fun k => f (braidPerm n w k)) := by
  induction w generalizing f with
  | nil => simp [stepList, braidPerm]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hg : i + 1 < n := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid n rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [stepList, braidPerm]
    rw [listSwap_ofFn d f (i, pos) hg, ih _ hrest]
    rfl

private lemma stepList_eq_stepColoring (c : List Bool) (w : BraidWord) :
    stepList false c w = stepColoring c w := by
  induction w generalizing c with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    exact ih (listSwap false c i)

private lemma exists_handleslide_with_knot (L : FramedTwoCompLink) (i : ℕ) (hi : i + 1 < L.n)
    (hdiff : L.comp ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ L.comp ⟨i + 1, hi⟩) (bandPos : Bool) :
    ∃ L' : FramedTwoCompLink,
      HandleslideStep L L' ∧
      ContainsKnot L' L.n (L.word ++ [(i, bandPos)]) ∧
      IsValidBraid L.n (L.word ++ [(i, bandPos)]) ∧
      IsKnot L.n (L.word ++ [(i, bandPos)]) := by
  set c : List Bool := List.ofFn L.comp
  have hc_len : c.length = L.n := List.length_ofFn
  have hi_c : i + 1 < c.length := hc_len.symm ▸ hi
  set side : Bool := L.comp ⟨i, Nat.lt_of_succ_lt hi⟩
  have hc_i : c.getD i false = side := by
    simp [c, side, List.getD_eq_getElem?_getD, Nat.lt_of_succ_lt hi]
  have hc_i1 : c.getD (i + 1) false = !side := by
    have h1 : c.getD (i + 1) false = L.comp ⟨i + 1, hi⟩ := by
      simp [c, List.getD_eq_getElem?_getD, hi]
    rw [h1]
    cases hs : side <;> cases h2 : L.comp ⟨i + 1, hi⟩
    · exact (hdiff (hs.trans h2.symm)).elim
    · rfl
    · rfl
    · exact (hdiff (hs.trans h2.symm)).elim
  set L3 : List (Fin 3) := cableLabels c side
  set N : ℕ := L3.length
  set s : ℕ := cableSlot c i
  set twistIdx : ℕ := if side then s else s + 1
  set bandIdx : ℕ := if side then s + 1 else s
  set d : ℤ := L.framing2 - compWritheAux true c L.word
  have hsplit_c := list_split_pair false c i hi_c
  set pre3 : List (Fin 3) := cableLabels (c.take i) side
  set suf3 : List (Fin 3) := cableLabels (c.drop (i + 2)) side
  have hpre3_len : pre3.length = s := (cableSlot_eq_length c side i).symm
  have hL3_split : L3 = pre3 ++ (cableBlock side side ++ cableBlock side (!side)) ++ suf3 := by
    change cableLabels c side = _
    conv_lhs => rw [hsplit_c, hc_i, hc_i1]
    simp [pre3, suf3, cableLabels, cableBlock, List.append_assoc]
  have hL3_mid : cableBlock side side ++ cableBlock side (!side) =
      if side then [1, 2, 0] else [0, 2, 1] := by
    cases side <;> decide
  have hL3_get : ∀ k < 3, L3.getD (s + k) 0 =
      (if side then ([1, 2, 0] : List (Fin 3)) else [0, 2, 1]).getD k 0 := by
    intro k hk
    rw [hL3_split, hL3_mid, ← hpre3_len, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
    have hmid_len : (if side then ([1, 2, 0] : List (Fin 3)) else [0, 2, 1]).length = 3 := by
      cases side <;> rfl
    simp [List.getElem?_append_left (hk.trans_eq hmid_len.symm)]
  have hN_ge : s + 3 ≤ N := by
    change s + 3 ≤ L3.length
    rw [hL3_split, hL3_mid]
    have hmid_len : (if side then ([1, 2, 0] : List (Fin 3)) else [0, 2, 1]).length = 3 := by
      cases side <;> rfl
    simp only [List.length_append, hpre3_len, hmid_len]
    omega
  have h_twist : twistIdx + 1 < N ∧
      ((L3.getD twistIdx 0 = 1 ∧ L3.getD (twistIdx + 1) 0 = 2) ∨
       (L3.getD twistIdx 0 = 2 ∧ L3.getD (twistIdx + 1) 0 = 1)) := by
    cases hside : side
    · refine ⟨by simp [twistIdx, hside]; omega, Or.inr ⟨?_, ?_⟩⟩
      · simpa [twistIdx, hside] using hL3_get 1 (by omega)
      · simpa [twistIdx, hside, Nat.add_assoc] using hL3_get 2 (by omega)
    · refine ⟨by simp [twistIdx, hside]; omega, Or.inl ⟨?_, ?_⟩⟩
      · simpa [twistIdx, hside] using hL3_get 0 (by omega)
      · simpa [twistIdx, hside] using hL3_get 1 (by omega)
  have h_band : bandIdx + 1 < N ∧
      ((L3.getD bandIdx 0 = 0 ∧ L3.getD (bandIdx + 1) 0 = 2) ∨
       (L3.getD bandIdx 0 = 2 ∧ L3.getD (bandIdx + 1) 0 = 0)) := by
    cases hside : side
    · refine ⟨by simp [bandIdx, hside]; omega, Or.inl ⟨?_, ?_⟩⟩
      · simpa [bandIdx, hside] using hL3_get 0 (by omega)
      · simpa [bandIdx, hside] using hL3_get 1 (by omega)
    · refine ⟨by simp [bandIdx, hside]; omega, Or.inr ⟨?_, ?_⟩⟩
      · simpa [bandIdx, hside] using hL3_get 1 (by omega)
      · simpa [bandIdx, hside, Nat.add_assoc] using hL3_get 2 (by omega)
  -- Origin list & equivariance of braidPerm N (cableK2 c L.word)
  set l₀ : List (ℕ × Bool) := List.ofFn fun x : Fin L.n => (x.1, L.comp x)
  have hl₀_snd : l₀.map Prod.snd = c := by
    apply List.ext_getElem
    · simp [l₀, c]
    · intro k hk1 hk2; simp [l₀, c]
  set origList : List (ℕ × Fin 3) := cableOrigin l₀ side
  have horig_len : origList.length = N := by
    rw [cableOrigin_length, hl₀_snd]
  have horig_snd : origList.map Prod.snd = L3 := by
    rw [cableOrigin_map_snd, hl₀_snd]
  let orig : Fin N → Fin L.n × Fin 3 := fun k =>
    let q := origList[k.1]'(horig_len.symm ▸ k.isLt)
    (⟨q.1, cableOrigin_fst_lt L.comp side q (List.getElem_mem _)⟩, q.2)
  have horig_snd_eq : ∀ k : Fin N, (orig k).2 = L3.getD k.1 0 := by
    intro k
    have hk_lt : k.1 < L3.length := k.isLt
    have h1 : L3.getD k.1 0 = L3[k.1]'hk_lt := by simp [List.getD_eq_getElem?_getD, hk_lt]
    rw [h1]
    have h2 : L3[k.1]'hk_lt =
      (origList.map Prod.snd)[k.1]'(by rw [List.length_map, horig_len]; exact hk_lt) := by
      congr 1; exact horig_snd.symm
    rw [h2, List.getElem_map]
  have horig_inj : Function.Injective orig := by
    intro k₁ k₂ h
    have hnd : origList.Nodup := cableOrigin_nodup L.comp side
    have heq_elem : origList[k₁.1]'(horig_len.symm ▸ k₁.isLt) =
        origList[k₂.1]'(horig_len.symm ▸ k₂.isLt) := by
      apply Prod.ext
      · exact congrArg (fun p : Fin L.n × Fin 3 => p.1.1) h
      · exact congrArg (fun p : Fin L.n × Fin 3 => p.2) h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq_elem)
  have horig_role : ∀ k : Fin N,
      ((orig k).2 = 0 → L.comp (orig k).1 = false) ∧
      ((orig k).2 = 1 → L.comp (orig k).1 = true) ∧
      ((orig k).2 = 2 → L.comp (orig k).1 = true) := by
    intro k
    have hmem : origList[k.1]'(horig_len.symm ▸ k.isLt) ∈ origList := List.getElem_mem _
    exact cableOrigin_comp_role L.comp side _ hmem _
  have hcw_valid : IsValidBraid N (cableK2 c L.word) :=
    cableK2_valid c side L.word (hc_len.symm ▸ L.valid)
  set π_c : Equiv.Perm (Fin N) := braidPerm N (cableK2 c L.word)
  have horig_equiv : ∀ k : Fin N, orig (π_c k) = (braidPerm L.n L.word (orig k).1, (orig k).2) := by
    have hstep1 := stepList_cableOrigin l₀ side L.word (by simpa [l₀] using L.valid)
    rw [hl₀_snd] at hstep1
    have hstep2 : stepList (0, false) l₀ L.word =
        List.ofFn (fun x : Fin L.n => ((braidPerm L.n L.word x).1, L.comp x)) := by
      have hs := stepList_ofFn (0, false) (fun x : Fin L.n => (x.1, L.comp x)) L.word L.valid
      rw [hs]
      congr 1; funext x
      rw [L.comp_pres x]
    have hstep3 : stepList (0, 0) origList (cableK2 c L.word) =
        List.ofFn (fun k : Fin N => origList[ (π_c k).1 ]'(horig_len.symm ▸ (π_c k).isLt)) := by
      have horig_ofFn : origList =
        List.ofFn (fun k : Fin N => origList[k.1]'(horig_len.symm ▸ k.isLt)) := by
        apply List.ext_getElem
        · simp [horig_len]
        · intro j hj1 hj2; simp
      conv_lhs => rw [horig_ofFn]
      exact stepList_ofFn (0, 0) _ (cableK2 c L.word) hcw_valid
    -- Also cableOrigin of `List.ofFn (fun x => ((σ x).1, L.comp x))` equals
    -- `List.ofFn (fun k => ((σ (orig k).1).1, (orig k).2))`!
    have hco_map : ∀ (g : Fin L.n → ℕ),
        cableOrigin (List.ofFn fun x : Fin L.n => (g x, L.comp x)) side =
          List.ofFn fun k : Fin N => (g (orig k).1, (orig k).2) := by
      intro g
      have hgen : ∀ (sd : Bool) (l : List (ℕ × Bool)) (h : ℕ → ℕ),
          cableOrigin (l.map fun p => (h p.1, p.2)) sd =
            (cableOrigin l sd).map fun q => (h q.1, q.2) := by
        intro sd l h
        induction l with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨x, b⟩
          cases b <;> cases sd <;> simp [cableOrigin, originBlock] at ih ⊢ <;> exact ih
      let h : ℕ → ℕ := fun m => if hm : m < L.n then g ⟨m, hm⟩ else 0
      have hl_eq : (List.ofFn fun x : Fin L.n => (g x, L.comp x)) =
          l₀.map (fun p => (h p.1, p.2)) := by
        apply List.ext_getElem
        · simp [l₀]
        · intro j hj1 hj2
          have hjn : j < L.n := by simpa using hj1
          simp [l₀, h, hjn]
      rw [hl_eq, hgen side l₀ h]
      apply List.ext_getElem
      · rw [List.length_map, List.length_ofFn]; exact horig_len
      · intro j hj1 hj2
        have hjN : j < N := by simpa using hj2
        simp only [List.getElem_map, List.getElem_ofFn, orig, h]
        have hlt : (origList[j]'(horig_len.symm ▸ hjN)).1 < L.n :=
          cableOrigin_fst_lt L.comp side _ (List.getElem_mem _)
        change (if hm : (origList[j]'(horig_len.symm ▸ hjN)).1 < L.n then
            g ⟨(origList[j]'(horig_len.symm ▸ hjN)).1, hm⟩ else 0, _) = _
        rw [dif_pos hlt]
    have hcomb : List.ofFn (fun k : Fin N => origList[(π_c k).1]'(horig_len.symm ▸ (π_c k).isLt)) =
        List.ofFn (fun k : Fin N => ((braidPerm L.n L.word (orig k).1).1, (orig k).2)) := by
      rw [← hstep3, hstep1, hstep2, hco_map (fun x => (braidPerm L.n L.word x).1)]
    intro k
    have hk := congrArg (fun l => l[k.1]?) hcomb
    simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hk
    have hk1 : (origList[(π_c k).1]'(horig_len.symm ▸ (π_c k).isLt)).1 =
        (braidPerm L.n L.word (orig k).1).1 := by rw [hk]
    have hk2 : (origList[(π_c k).1]'(horig_len.symm ▸ (π_c k).isLt)).2 = (orig k).2 := by
      rw [hk]
    exact Prod.ext (Fin.ext hk1) hk2
  have horig_pow : ∀ (t : ℕ) (k : Fin N),
      orig ((π_c ^ t) k) = ((braidPerm L.n L.word ^ t) (orig k).1, (orig k).2) := by
    intro t
    induction t with
    | zero => intro k; simp
    | succ t ih =>
      intro k
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, horig_equiv, ih]
  -- Build L'
  set w' : BraidWord := cableK2 c L.word ++ framingTwists twistIdx d ++ [(bandIdx, bandPos)]
  have hw'_valid : IsValidBraid N w' := by
    intro g hg
    simp only [w', List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg1 | hg2) | rfl
    · exact hcw_valid g hg1
    · unfold framingTwists at hg2
      have := List.eq_of_mem_replicate hg2
      rw [this]; exact h_twist.1
    · exact h_band.1
  let b0 : Fin N := ⟨bandIdx, Nat.lt_of_succ_lt h_band.1⟩
  let b1 : Fin N := ⟨bandIdx + 1, h_band.1⟩
  have hperm_w' : braidPerm N w' = π_c * Equiv.swap b0 b1 := by
    simp only [w', braidPerm_append, framingTwists, braidPerm_replicate_even, mul_one]
    simp only [braidPerm, mul_one, braidStepPerm, dif_pos h_band.1]
    rfl
  let comp' : Fin N → Bool := fun k => L3.getD k.1 0 == 1
  have hcomp'_iff : ∀ k : Fin N, comp' k = true ↔ (orig k).2 = 1 := by
    intro k; simp [comp', horig_snd_eq]
  have hcomp'_false_iff : ∀ k : Fin N, comp' k = false ↔ ((orig k).2 = 0 ∨ (orig k).2 = 2) := by
    intro k
    have h1 : comp' k = false ↔ (orig k).2 ≠ 1 := by
      simp [comp', horig_snd_eq]
    rw [h1]
    have hfin3 : ∀ x : Fin 3, x ≠ 1 ↔ x = 0 ∨ x = 2 := by decide
    exact hfin3 (orig k).2
  have hb0_orig : (orig b0).2 = 0 ∨ (orig b0).2 = 2 := by
    rw [horig_snd_eq]
    rcases h_band.2 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
  have hb1_orig : (orig b1).2 = 0 ∨ (orig b1).2 = 2 := by
    rw [horig_snd_eq]
    rcases h_band.2 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact Or.inr h1
    · exact Or.inl h1
  have hcomp'_pres : ∀ k : Fin N, comp' (braidPerm N w' k) = comp' k := by
    intro k
    rw [hperm_w', Equiv.Perm.mul_apply]
    have hsw : comp' (Equiv.swap b0 b1 k) = comp' k := by
      by_cases hk0 : k = b0
      · subst hk0; rw [Equiv.swap_apply_left]
        rw [(hcomp'_false_iff b1).mpr hb1_orig, (hcomp'_false_iff b0).mpr hb0_orig]
      · by_cases hk1 : k = b1
        · subst hk1; rw [Equiv.swap_apply_right]
          rw [(hcomp'_false_iff b0).mpr hb0_orig, (hcomp'_false_iff b1).mpr hb1_orig]
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    have hπ : ∀ x : Fin N, comp' (π_c x) = comp' x := by
      intro x
      simp only [comp', ← horig_snd_eq, horig_equiv]
    rw [hπ, hsw]
  have hcomp'_false_ne : ∃ k : Fin N, comp' k = false :=
    ⟨b0, (hcomp'_false_iff b0).mpr hb0_orig⟩
  have hcomp'_true_ne : ∃ k : Fin N, comp' k = true := by
    rcases h_twist.2 with ⟨ht0, _⟩ | ⟨_, ht1⟩
    · refine ⟨⟨twistIdx, Nat.lt_of_succ_lt h_twist.1⟩, ?_⟩
      simp only [comp', ht0]; rfl
    · refine ⟨⟨twistIdx + 1, h_twist.1⟩, ?_⟩
      simp only [comp', ht1]; rfl
  have hrole_tr : ∀ (r : Fin 3) (k₁ k₂ : Fin N),
      (orig k₁).2 = r → (orig k₂).2 = r → ∃ t : ℕ, (π_c ^ t) k₁ = k₂ := by
    intro r k₁ k₂ hr₁ hr₂
    have hsame_comp : L.comp (orig k₁).1 = L.comp (orig k₂).1 := by
      fin_cases r
      · rw [(horig_role k₁).1 hr₁, (horig_role k₂).1 hr₂]
      · rw [(horig_role k₁).2.1 hr₁, (horig_role k₂).2.1 hr₂]
      · rw [(horig_role k₁).2.2 hr₁, (horig_role k₂).2.2 hr₂]
    obtain ⟨t, ht⟩ := L.comp_trans (orig k₁).1 (orig k₂).1 hsame_comp
    refine ⟨t, horig_inj ?_⟩
    rw [horig_pow, ht, hr₁, ← hr₂]
  have hcomp'_trans : ∀ k₁ k₂ : Fin N, comp' k₁ = comp' k₂ → SameComponent N w' k₁ k₂ := by
    intro k₁ k₂ hck
    unfold SameComponent
    rw [hperm_w']
    cases h1 : comp' k₁
    · have h2 : comp' k₂ = false := hck.symm.trans h1
      set A : Set (Fin N) := {k | (orig k).2 = 0}
      set B : Set (Fin N) := {k | (orig k).2 = 2}
      have hk₁_mem : k₁ ∈ A ∪ B := (hcomp'_false_iff k₁).mp h1
      have hk₂_mem : k₂ ∈ A ∪ B := (hcomp'_false_iff k₂).mp h2
      rcases h_band.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact merge_two_orbits π_c A B b0 b1
          (fun x ⟨hA, hB⟩ => by simp [A, B] at hA hB; rw [hA] at hB; exact absurd hB (by decide))
          (fun x hA => by simp only [A, Set.mem_ofPred_eq, horig_equiv]; exact hA)
          (fun x hB => by simp only [B, Set.mem_ofPred_eq, horig_equiv]; exact hB)
          (fun x hA y hA' => hrole_tr 0 x y hA hA')
          (fun x hB y hB' => hrole_tr 2 x y hB hB')
          (by change (orig b0).2 = 0; rw [horig_snd_eq]; exact ha)
          (by change (orig b1).2 = 2; rw [horig_snd_eq]; exact hb)
          k₁ hk₁_mem k₂ hk₂_mem
      · rw [Equiv.swap_comm b0 b1]
        exact merge_two_orbits π_c A B b1 b0
          (fun x ⟨hA, hB⟩ => by simp [A, B] at hA hB; rw [hA] at hB; exact absurd hB (by decide))
          (fun x hA => by simp only [A, Set.mem_ofPred_eq, horig_equiv]; exact hA)
          (fun x hB => by simp only [B, Set.mem_ofPred_eq, horig_equiv]; exact hB)
          (fun x hA y hA' => hrole_tr 0 x y hA hA')
          (fun x hB y hB' => hrole_tr 2 x y hB hB')
          (by change (orig b1).2 = 0; rw [horig_snd_eq]; exact ha)
          (by change (orig b0).2 = 2; rw [horig_snd_eq]; exact hb)
          k₁ hk₁_mem k₂ hk₂_mem
    · have h2 : comp' k₂ = true := hck.symm.trans h1
      have hr₁ : (orig k₁).2 = 1 := (hcomp'_iff k₁).mp h1
      have hr₂ : (orig k₂).2 = 1 := (hcomp'_iff k₂).mp h2
      obtain ⟨t, ht⟩ := hrole_tr 1 k₁ k₂ hr₁ hr₂
      refine ⟨t, ?_⟩
      have hpow_eq : ∀ (m : ℕ) (x : Fin N), (orig x).2 = 1 →
          ((π_c * Equiv.swap b0 b1) ^ m) x = (π_c ^ m) x := by
        intro m
        induction m with
        | zero => intro x _; simp
        | succ m ih =>
          intro x hx
          have hπx : (orig (π_c x)).2 = 1 := by rw [horig_equiv]; exact hx
          have hne0 : x ≠ b0 := by
            intro h; subst h; rcases hb0_orig with h0 | h0 <;> rw [h0] at hx <;> exact absurd hx
              (by decide)
          have hne1 : x ≠ b1 := by
            intro h; subst h; rcases hb1_orig with h0 | h0 <;> rw [h0] at hx <;> exact absurd hx
              (by decide)
          rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, ih (π_c x) hπx]
      rw [hpow_eq t k₁ hr₁, ht]
  let L' : FramedTwoCompLink :=
    { n := N
      word := w'
      valid := hw'_valid
      comp := comp'
      comp_pres := hcomp'_pres
      comp_false_ne := hcomp'_false_ne
      comp_true_ne := hcomp'_true_ne
      comp_trans := hcomp'_trans
      framing1 := L.framing1 + L.framing2 + 2 * linkingNumber L
      framing2 := L.framing2 }
  refine ⟨L', ?_, ?_, ?_, ?_⟩
  · exact HandleslideStep.slide_first_over_second L L' side twistIdx bandIdx bandPos
      h_twist h_band rfl rfl (fun _ => rfl) rfl rfl
  · -- ContainsKnot L' L.n (L.word ++ [(i, bandPos)])
    have hdrop_eq : (List.ofFn L'.comp).map (fun b => b == true) = expandDrop c side := by
      apply List.ext_getElem
      · simp [L', expandDrop, N, L3]
      · intro k hk1 hk2
        have hkN : k < N := by simpa [L'] using hk1
        simp only [List.getElem_map, List.getElem_ofFn, L', comp', expandDrop, beq_true]
        change (L3.getD k 0 == 1) = (L3[k]'hkN == 1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkN]
        rfl
    refine ⟨true, ?_, ?_⟩
    · rw [hdrop_eq, countFalse_expandDrop, hc_len]
    · rw [hdrop_eq]
      simp only [L', w', deleteCompAux_append, stepList_append]
      have h1 := deleteCompAux_cableK2 c side L.word (hc_len.symm ▸ L.valid)
      have hstep_c : stepList false c L.word = c := by
        rw [stepList_eq_stepColoring, stepColoring_ofFn L.comp L.word L.valid]
        congr 1; funext k; exact L.comp_pres k
      rw [h1.1, h1.2, hstep_c]
      have hdrop_len : (expandDrop c side).length = N := expandDrop_length c side
      have hdrop_get : ∀ k < N, (expandDrop c side).getD k false = (L3.getD k 0 == 1) := by
        intro k hk
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [expandDrop_length]; exact hk),
          List.getElem?_eq_getElem hk]
        simp [expandDrop, L3]
      have htw_ne : (expandDrop c side).getD twistIdx false ≠
          (expandDrop c side).getD (twistIdx + 1) false := by
        rw [hdrop_get twistIdx (Nat.lt_of_succ_lt h_twist.1), hdrop_get (twistIdx + 1) h_twist.1]
        rcases h_twist.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> decide
      have h2 := deleteCompAux_framingTwists (expandDrop c side) twistIdx d
        (hdrop_len.symm ▸ h_twist.1) htw_ne
      rw [h2.1, h2.2, List.append_nil]
      congr 1
      -- Final band crossing [(bandIdx, bandPos)]
      have hband_drop0 : (expandDrop c side).getD bandIdx false = false := by
        rw [hdrop_get bandIdx (Nat.lt_of_succ_lt h_band.1)]
        rcases h_band.2 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> decide
      have hband_drop1 : (expandDrop c side).getD (bandIdx + 1) false = false := by
        rw [hdrop_get (bandIdx + 1) h_band.1]
        rcases h_band.2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> decide
      have hcf_band : countFalse ((expandDrop c side).take bandIdx) = i := by
        have hexp_split : expandDrop c side =
            expandDrop (c.take i) side ++
              (if side then [true, false, false] else [false, false, true]) ++
              expandDrop (c.drop (i + 2)) side := by
          have : expandDrop c side = L3.map (fun x => x == 1) := rfl
          rw [this, hL3_split, hL3_mid]
          have hmt : ([1, 2, 0] : List (Fin 3)).map (fun x => x == 1) = [true, false, false] :=
            by decide
          have hmf : ([0, 2, 1] : List (Fin 3)).map (fun x => x == 1) = [false, false, true] :=
            by decide
          cases hside : side
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, hmf, expandDrop, pre3,
            suf3, hside]
          · simp only [↓reduceIte, List.map_append, hmt, expandDrop, pre3, suf3, hside]
        have hplen : (expandDrop (c.take i) side).length = s := by
          rw [expandDrop_length, ← hpre3_len]
        have hpcf : countFalse (expandDrop (c.take i) side) = i := by
          rw [countFalse_expandDrop, List.length_take_of_le (by omega)]
        rw [hexp_split]
        cases hside : side
        · simp only [bandIdx, hside, Bool.false_eq_true, ↓reduceIte]
          rw [hside] at hplen hpcf
          rw [← hplen, List.append_assoc, List.take_left, hpcf]
        · simp only [bandIdx, hside, ↓reduceIte]
          rw [hside] at hplen hpcf
          rw [← hplen, List.append_assoc, List.take_append]
          have hsub : (expandDrop (c.take i) true).length +
            1 - (expandDrop (c.take i) true).length = 1 := by omega
          rw [List.take_of_length_le (Nat.le_add_right _ _), hsub, countFalse_append, hpcf]
          simp [countFalse]
      simp only [deleteCompAux]
      rw [hband_drop0, hband_drop1, hcf_band]
      rfl
  · -- IsValidBraid L.n (L.word ++ [(i, bandPos)])
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact L.valid g hg
    · exact hi
  · -- IsKnot L.n (L.word ++ [(i, bandPos)])
    refine ⟨by omega, ?_⟩
    intro x y
    unfold SameComponent
    rw [braidPerm_append]
    simp only [braidPerm, mul_one, braidStepPerm, dif_pos hi]
    let a0 : Fin L.n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let a1 : Fin L.n := ⟨i + 1, hi⟩
    set A : Set (Fin L.n) := {z | L.comp z = false}
    set B : Set (Fin L.n) := {z | L.comp z = true}
    have hmem : ∀ z : Fin L.n, z ∈ A ∪ B := fun z => by
      cases hz : L.comp z <;> simp [A, B, hz]
    cases ha0 : L.comp a0
    · have ha1 : L.comp a1 = true := by
        cases h : L.comp a1
        · exact (hdiff (ha0.trans h.symm)).elim
        · rfl
      exact merge_two_orbits (braidPerm L.n L.word) A B a0 a1
        (fun z ⟨hA, hB⟩ => by simp [A, B] at hA hB; rw [hA] at hB; exact Bool.false_ne_true hB)
        (fun z hA => by simp only [A, Set.mem_ofPred_eq, L.comp_pres]; exact hA)
        (fun z hB => by simp only [B, Set.mem_ofPred_eq, L.comp_pres]; exact hB)
        (fun z hA z' hA' => L.comp_trans z z' (hA.trans hA'.symm))
        (fun z hB z' hB' => L.comp_trans z z' (hB.trans hB'.symm))
        ha0 ha1 x (hmem x) y (hmem y)
    · have ha1 : L.comp a1 = false := by
        cases h : L.comp a1
        · rfl
        · exact (hdiff (ha0.trans h.symm)).elim
      rw [Equiv.swap_comm a0 a1]
      exact merge_two_orbits (braidPerm L.n L.word) A B a1 a0
        (fun z ⟨hA, hB⟩ => by simp [A, B] at hA hB; rw [hA] at hB; exact Bool.false_ne_true hB)
        (fun z hA => by simp only [A, Set.mem_ofPred_eq, L.comp_pres]; exact hA)
        (fun z hB => by simp only [B, Set.mem_ofPred_eq, L.comp_pres]; exact hB)
        (fun z hA z' hA' => L.comp_trans z z' (hA.trans hA'.symm))
        (fun z hB z' hB' => L.comp_trans z z' (hB.trans hB'.symm))
        ha1 ha0 x (hmem x) y (hmem y)

private lemma overLkAux_map_not (c : List Bool) (w : BraidWord) (hw : IsValidBraid c.length w) :
    overLkAux (c.map (!·)) w = underLkAux c w := by
  induction w generalizing c with
  | nil => simp [overLkAux, underLkAux]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < c.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap false c i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hi0 : i < c.length := by omega
    have hg0 : (c.map (!·)).getD i false = !(c.getD i false) := by
      simp [List.getD_eq_getElem?_getD, hi0]
    have hg1 : (c.map (!·)).getD (i + 1) false = !(c.getD (i + 1) false) := by
      simp [List.getD_eq_getElem?_getD, hi]
    have hsw : listSwap false (c.map (!·)) i = (listSwap false c i).map (!·) := by
      have h1 := listSwap_map false (!·) c i hi
      have h2 : listSwap (!false) (c.map (!·)) i = listSwap false (c.map (!·)) i := by
        have hlen : i + 1 < (c.map (!·)).length := by simpa using hi
        change listSwap true (c.map (!·)) i = listSwap false (c.map (!·)) i
        rw [listSwap_split_pair true _ i hlen, listSwap_split_pair false _ i hlen]
        have h0 : (c.map (!·)).getD i true = (c.map (!·)).getD i false := by
          simp [List.getD_eq_getElem?_getD, hi0]
        have h1' : (c.map (!·)).getD (i + 1) true = (c.map (!·)).getD (i + 1) false := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [h0, h1']
      rw [← h2, ← h1]
    simp only [overLkAux, underLkAux, hg0, hg1, hsw, ih (listSwap false c i) hrest]
    cases c.getD i false <;> cases c.getD (i + 1) false <;> cases pos <;> simp

private lemma twoComp_redBurauDet_mod4_any (n : ℕ) (hn : n % 2 = 1) (w : BraidWord)
    (hw : IsValidBraid n w)
    (comp : Fin n → Bool)
    (hpres : ∀ i : Fin n, comp (braidPerm n w i) = comp i)
    (hfalse : ∃ i : Fin n, comp i = false)
    (htrue : ∃ i : Fin n, comp i = true)
    (htrans : ∀ i j : Fin n, comp i = comp j → ∃ k : ℕ, (braidPerm n w ^ k) i = j) :
    ((redBurauDet n w : ℤ) : ZMod 4) =
      ((2 * overLkAux (List.ofFn comp) w : ℤ) : ZMod 4) := by
  cases hlast : comp ⟨n - 1, by omega⟩
  · let comp' : Fin n → Bool := fun k => !(comp k)
    have hpres' : ∀ i : Fin n, comp' (braidPerm n w i) = comp' i := fun i => by
      simp [comp', hpres]
    have hfalse' : ∃ i : Fin n, comp' i = false := by
      rcases htrue with ⟨j, hj⟩; exact ⟨j, by simp [comp', hj]⟩
    have hlast' : comp' ⟨n - 1, by omega⟩ = true := by simp [comp', hlast]
    have htrans' : ∀ i j : Fin n, comp' i = comp' j → ∃ k : ℕ, (braidPerm n w ^ k) i = j := by
      intro i j hij
      apply htrans i j
      simp only [comp'] at hij
      cases hi : comp i <;> cases hj : comp j <;> simp_all
    have hres := twoComp_redBurauDet_mod4 n hn w hw comp' hpres' hfalse' hlast' htrans'
    have hofFn : List.ofFn comp' = (List.ofFn comp).map (!·) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2; simp [comp']
    rw [hofFn, overLkAux_map_not (List.ofFn comp) w (by simpa using hw)] at hres
    have hsame : stepColoring (List.ofFn comp) w = List.ofFn comp := by
      rw [stepColoring_ofFn comp w hw]
      congr 1; funext k; exact hpres k
    have hdiff := invCount_diff_eq (List.ofFn comp) w (by simpa using hw)
    rw [hsame, sub_self] at hdiff
    have heq : underLkAux (List.ofFn comp) w = overLkAux (List.ofFn comp) w := by linarith
    rw [heq] at hres
    exact hres
  · exact twoComp_redBurauDet_mod4 n hn w hw comp hpres hfalse hlast htrans

private lemma braidPerm_succ_lift {n : ℕ} (w : BraidWord) (hw : IsValidBraid n w) :
    (∀ k : Fin n,
      braidPerm (n + 1) w ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ =
        ⟨(braidPerm n w k).1, Nat.lt_succ_of_lt (braidPerm n w k).isLt⟩) ∧
    braidPerm (n + 1) w ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
  induction w with
  | nil => simp [braidPerm]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < n := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid n rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih1, ih2⟩ := ih hrest
    have hi' : i + 1 < n + 1 := Nat.lt_succ_of_lt hi
    have hstep_lt : ∀ k : Fin n,
        braidStepPerm (n + 1) (i, pos) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ =
          ⟨(braidStepPerm n (i, pos) k).1, Nat.lt_succ_of_lt (braidStepPerm n (i,
            pos) k).isLt⟩ := by
      intro k
      apply Fin.ext
      simp only [braidStepPerm, dif_pos hi, dif_pos hi']
      by_cases h0 : k.1 = i
      · have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h0
        subst hk; simp
      · by_cases h1 : k.1 = i + 1
        · have hk : k = ⟨i + 1, hi⟩ := Fin.ext h1
          subst hk; simp
        · have hne0 : k ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => h0 (congrArg Fin.val h)
          have hne1 : k ≠ ⟨i + 1, hi⟩ := fun h => h1 (congrArg Fin.val h)
          have hne0' : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ :=
            fun h => h0 (congrArg Fin.val h)
          have hne1' : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) ≠ ⟨i + 1, hi'⟩ :=
            fun h => h1 (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hne0' hne1']
    have hstep_last : braidStepPerm (n + 1) (i, pos) ⟨n, Nat.lt_succ_self n⟩ =
        ⟨n, Nat.lt_succ_self n⟩ := by
      simp only [braidStepPerm, dif_pos hi']
      have hne0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨i + 1, hi'⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
    constructor
    · intro k
      simp only [braidPerm, Equiv.Perm.mul_apply, ih1 k, hstep_lt]
    · simp only [braidPerm, Equiv.Perm.mul_apply, ih2, hstep_last]

private lemma overLkAux_append_last (c : List Bool) (b_last : Bool) (w : BraidWord)
    (hw : IsValidBraid c.length w) :
    overLkAux (c ++ [b_last]) w = overLkAux c w ∧
    stepList false (c ++ [b_last]) w = stepList false c w ++ [b_last] := by
  induction w generalizing c with
  | nil => simp [overLkAux, stepList]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < c.length := hw (i, pos) (List.mem_cons_self ..)
    have hrest : IsValidBraid (listSwap false c i).length rest := by
      rw [listSwap_length]
      exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hg0 : (c ++ [b_last]).getD i false = c.getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < c.length)]
    have hg1 : (c ++ [b_last]).getD (i + 1) false = c.getD (i + 1) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have hsw : listSwap false (c ++ [b_last]) i = listSwap false c i ++ [b_last] := by
      have := listSwap_append_mid false [] c [b_last] i hi
      simpa using this
    obtain ⟨ih1, ih2⟩ := ih (listSwap false c i) hrest
    constructor
    · simp only [overLkAux, hg0, hg1, hsw, ih1]
    · simp only [stepList, hsw, ih2]

private lemma overLkAux_append (c : List Bool) (w₁ w₂ : BraidWord) :
    overLkAux c (w₁ ++ w₂) = overLkAux c w₁ + overLkAux (stepList false c w₁) w₂ := by
  induction w₁ generalizing c with
  | nil => simp [overLkAux, stepList]
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    simp only [List.cons_append, overLkAux, stepList, ih, add_assoc]

private lemma arf_flip_of_sum_mod8 (dp dm d0 : ℤ)
    (hdp : (dp : ZMod 2) = 1) (hdm : (dm : ZMod 2) = 1)
    (hsum : dp + dm = 2 * d0) (hd0 : (d0 : ZMod 4) = 2) :
    ((dp.natAbs % 8 = 3 ∨ dp.natAbs % 8 = 5) ∨
     (dm.natAbs % 8 = 3 ∨ dm.natAbs % 8 = 5)) := by
  have hd0_dvd : (4 : ℤ) ∣ d0 - 2 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_
    rw [Int.cast_sub, hd0]; decide
  have hdp_dvd : (2 : ℤ) ∣ dp - 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [Int.cast_sub, hdp]; decide
  have hdm_dvd : (2 : ℤ) ∣ dm - 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [Int.cast_sub, hdm]; decide
  rcases hd0_dvd with ⟨k, hk⟩
  rcases hdp_dvd with ⟨a, ha⟩
  rcases hdm_dvd with ⟨b, hb⟩
  omega

private theorem main_proof :
    ∀ L : FramedTwoCompLink, linkingNumber L = 1 →
      ∃ (L' : FramedTwoCompLink) (m : ℕ) (w : BraidWord),
        HandleslideReachable L L' ∧
        ContainsKnot L' m w ∧
        IsValidBraid m w ∧
        IsKnot m w ∧
        arfInvariant m w = 1 := by
  intro L hlk
  obtain ⟨i, hi, hdiff⟩ := exists_adj_ne L.comp L.comp_false_ne L.comp_true_ne
  obtain ⟨L_pos, hstep_pos, hcont_pos, hval_pos, hknot_pos⟩ :=
    exists_handleslide_with_knot L i hi hdiff true
  obtain ⟨L_neg, hstep_neg, hcont_neg, hval_neg, hknot_neg⟩ :=
    exists_handleslide_with_knot L i hi hdiff false
  set w_pos := L.word ++ [(i, true)]
  set w_neg := L.word ++ [(i, false)]
  have hover1 : overLkAux (List.ofFn L.comp) L.word = 1 := by
    rw [← linkingNumber_eq_overLk L, hlk]
  have hflip :
      ((knotDet L.n w_pos).natAbs % 8 = 3 ∨ (knotDet L.n w_pos).natAbs % 8 = 5) ∨
      ((knotDet L.n w_neg).natAbs % 8 = 3 ∨ (knotDet L.n w_neg).natAbs % 8 = 5) := by
    by_cases hodd : L.n % 2 = 1
    · have hdp_eq : knotDet L.n w_pos = redBurauDet L.n w_pos := by simp [knotDet, hodd]
      have hdm_eq : knotDet L.n w_neg = redBurauDet L.n w_neg := by simp [knotDet, hodd]
      rw [hdp_eq, hdm_eq]
      refine arf_flip_of_sum_mod8 _ _ (redBurauDet L.n L.word)
        (knot_redBurauDet_odd L.n hodd w_pos hknot_pos.2)
        (knot_redBurauDet_odd L.n hodd w_neg hknot_neg.2)
        ?_ ?_
      · simpa [w_pos, w_neg] using redBurauDet_band_flip L.n hodd L.word [] i hi
      · rw [twoComp_redBurauDet_mod4_any L.n hodd L.word L.valid L.comp L.comp_pres
          L.comp_false_ne L.comp_true_ne L.comp_trans, hover1]
        norm_num
    · have hodd' : (L.n + 1) % 2 = 1 := by omega
      have hdp_eq : knotDet L.n w_pos = redBurauDet (L.n + 1) (w_pos ++ [(L.n - 1, true)]) := by
        simp [knotDet, hodd]
      have hdm_eq : knotDet L.n w_neg = redBurauDet (L.n + 1) (w_neg ++ [(L.n - 1, true)]) := by
        simp [knotDet, hodd]
      rw [hdp_eq, hdm_eq]
      have hn_pos : 0 < L.n := by omega
      have hstab_knot : ∀ (w : BraidWord), IsValidBraid L.n w → IsKnot L.n w →
          ∀ x y : Fin (L.n + 1), ∃ k : ℕ, (braidPerm (L.n + 1) (w ++ [(L.n - 1, true)]) ^ k) x =
            y := by
        intro w hw hk x y
        rw [braidPerm_append]
        have hlt_n : L.n - 1 + 1 < L.n + 1 := by omega
        simp only [braidPerm, mul_one, braidStepPerm, dif_pos hlt_n]
        obtain ⟨hlift, hfix⟩ := braidPerm_succ_lift w hw
        have hpow_lt : ∀ (t : ℕ) (z : Fin L.n),
            (braidPerm (L.n + 1) w ^ t) ⟨z.1, Nat.lt_succ_of_lt z.isLt⟩ =
              ⟨((braidPerm L.n w ^ t) z).1, Nat.lt_succ_of_lt ((braidPerm L.n w ^ t) z).isLt⟩ := by
          intro t; induction t with
          | zero => intro z; simp
          | succ t ih =>
            intro z
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hlift]
        set A : Set (Fin (L.n + 1)) := {z | z.1 < L.n}
        set B : Set (Fin (L.n + 1)) := {z | z.1 = L.n}
        have hmem : ∀ z : Fin (L.n + 1), z ∈ A ∪ B := fun z => by
          by_cases h : z.1 < L.n
          · exact Or.inl h
          · exact Or.inr (show z.1 = L.n by have := z.isLt; omega)
        exact merge_two_orbits (braidPerm (L.n + 1) w) A B
          ⟨L.n - 1, by omega⟩ ⟨L.n - 1 + 1, hlt_n⟩
          (fun z ⟨hA, hB⟩ => by simp [A, B] at hA hB; omega)
          (fun z hA => by
            have hz : z = ⟨z.1, Nat.lt_succ_of_lt hA⟩ := rfl
            rw [hz, hlift ⟨z.1, hA⟩]; exact (braidPerm L.n w ⟨z.1, hA⟩).isLt)
          (fun z hB => by
            have hz : z = ⟨L.n, Nat.lt_succ_self L.n⟩ := Fin.ext hB
            rw [hz, hfix]; rfl)
          (fun z hA z' hA' => by
            obtain ⟨t, ht⟩ := hk.2 ⟨z.1, hA⟩ ⟨z'.1, hA'⟩
            refine ⟨t, ?_⟩
            have hz : z = ⟨z.1, Nat.lt_succ_of_lt hA⟩ := rfl
            rw [hz, hpow_lt t ⟨z.1, hA⟩]
            exact Fin.ext (congrArg (fun p : Fin L.n => p.1) ht))
          (fun z hB z' hB' => ⟨0, by simp; exact Fin.ext (hB.trans hB'.symm)⟩)
          (by simp [A]; omega) (by simp [B]; omega)
          x (hmem x) y (hmem y)
      -- Stabilized 2-component braid L.word ++ [(L.n - 1, true)] on L.n + 1 strands
      set w_stab := L.word ++ [(L.n - 1, true)]
      have hw_stab_valid : IsValidBraid (L.n + 1) w_stab := by
        intro g hg
        simp only [w_stab, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact Nat.lt_succ_of_lt (L.valid g hg)
        · omega
      let comp_s : Fin (L.n + 1) → Bool := fun k =>
        if hk : k.1 < L.n then L.comp ⟨k.1, hk⟩ else L.comp ⟨L.n - 1, by omega⟩
      obtain ⟨hlift, hfix⟩ := braidPerm_succ_lift L.word L.valid
      have hlt_n : L.n - 1 + 1 < L.n + 1 := by omega
      have hperm_stab : braidPerm (L.n + 1) w_stab =
          braidPerm (L.n + 1) L.word * Equiv.swap ⟨L.n - 1, by omega⟩ ⟨L.n - 1 + 1, hlt_n⟩ := by
        simp only [w_stab, braidPerm_append, braidPerm, mul_one, braidStepPerm, dif_pos hlt_n]
      have hcomp_s_last : comp_s ⟨L.n - 1 + 1, hlt_n⟩ = L.comp ⟨L.n - 1, by omega⟩ := by
        have hnot : ¬(L.n - 1 + 1 < L.n) := by omega
        simp [comp_s, hnot]
      have hcomp_s_prev : comp_s ⟨L.n - 1, by omega⟩ = L.comp ⟨L.n - 1, by omega⟩ := by
        have hlt' : L.n - 1 < L.n := by omega
        simp [comp_s, hlt']
      have hcomp_s_pres : ∀ k : Fin (L.n + 1), comp_s (braidPerm (L.n + 1) w_stab k) =
        comp_s k := by
        intro k
        rw [hperm_stab, Equiv.Perm.mul_apply]
        have hsw : comp_s (Equiv.swap ⟨L.n - 1, by omega⟩ ⟨L.n - 1 + 1, hlt_n⟩ k) = comp_s k := by
          by_cases hk0 : k = ⟨L.n - 1, by omega⟩
          · subst hk0; rw [Equiv.swap_apply_left, hcomp_s_last, hcomp_s_prev]
          · by_cases hk1 : k = ⟨L.n - 1 + 1, hlt_n⟩
            · subst hk1; rw [Equiv.swap_apply_right, hcomp_s_prev, hcomp_s_last]
            · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        have hπ : ∀ x : Fin (L.n + 1), comp_s (braidPerm (L.n + 1) L.word x) = comp_s x := by
          intro x
          by_cases hx : x.1 < L.n
          · have hx_eq : x = ⟨x.1, Nat.lt_succ_of_lt hx⟩ := rfl
            rw [hx_eq, hlift ⟨x.1, hx⟩]
            simp [comp_s, hx, (braidPerm L.n L.word ⟨x.1, hx⟩).isLt, L.comp_pres]
          · have hx_eq : x = ⟨L.n, Nat.lt_succ_self L.n⟩ :=
              Fin.ext (show x.1 = L.n by have := x.isLt; omega)
            rw [hx_eq, hfix]
        rw [hπ, hsw]
      have hcomp_s_false : ∃ k : Fin (L.n + 1), comp_s k = false := by
        rcases L.comp_false_ne with ⟨j, hj⟩
        exact ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, by simp [comp_s, j.isLt, hj]⟩
      have hcomp_s_true : ∃ k : Fin (L.n + 1), comp_s k = true := by
        rcases L.comp_true_ne with ⟨j, hj⟩
        exact ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, by simp [comp_s, j.isLt, hj]⟩
      have hpow_lt : ∀ (t : ℕ) (z : Fin L.n),
          (braidPerm (L.n + 1) L.word ^ t) ⟨z.1, Nat.lt_succ_of_lt z.isLt⟩ =
            ⟨((braidPerm L.n L.word ^ t) z).1,
              Nat.lt_succ_of_lt ((braidPerm L.n L.word ^ t) z).isLt⟩ := by
        intro t; induction t with
        | zero => intro z; simp
        | succ t ih =>
          intro z
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hlift]
      have hcomp_s_trans : ∀ x y : Fin (L.n + 1), comp_s x = comp_s y →
          ∃ t : ℕ, (braidPerm (L.n + 1) w_stab ^ t) x = y := by
        intro x y hxy
        rw [hperm_stab]
        by_cases hsame_last : comp_s x = L.comp ⟨L.n - 1, by omega⟩
        · set A : Set (Fin (L.n + 1)) := {z | z.1 < L.n ∧ comp_s z = L.comp ⟨L.n - 1, by omega⟩}
          set B : Set (Fin (L.n + 1)) := {z | z.1 = L.n}
          have hmem_s : ∀ z : Fin (L.n + 1), comp_s z = L.comp ⟨L.n - 1, by omega⟩ → z ∈ A ∪ B := by
            intro z hz
            by_cases hlt : z.1 < L.n
            · exact Or.inl ⟨hlt, hz⟩
            · exact Or.inr (show z.1 = L.n by have := z.isLt; omega)
          exact merge_two_orbits (braidPerm (L.n + 1) L.word) A B
            ⟨L.n - 1, by omega⟩ ⟨L.n - 1 + 1, hlt_n⟩
            (fun z ⟨hA, hB⟩ => by simp [A, B] at hA hB; omega)
            (fun z ⟨hz_lt, hz_c⟩ => by
              have hz_eq : z = ⟨z.1, Nat.lt_succ_of_lt hz_lt⟩ := rfl
              rw [hz_eq, hlift ⟨z.1, hz_lt⟩]
              refine ⟨(braidPerm L.n L.word ⟨z.1, hz_lt⟩).isLt, ?_⟩
              simp [comp_s, (braidPerm L.n L.word ⟨z.1, hz_lt⟩).isLt, L.comp_pres]
              simpa [comp_s, hz_lt] using hz_c)
            (fun z hB => by
              have hz_eq : z = ⟨L.n, Nat.lt_succ_self L.n⟩ := Fin.ext hB
              rw [hz_eq, hfix]; rfl)
            (fun z ⟨hz_lt, hz_c⟩ z' ⟨hz'_lt, hz'_c⟩ => by
              have hc_eq : L.comp ⟨z.1, hz_lt⟩ = L.comp ⟨z'.1, hz'_lt⟩ := by
                have h1 : L.comp ⟨z.1, hz_lt⟩ = comp_s z := by simp [comp_s, hz_lt]
                have h2 : L.comp ⟨z'.1, hz'_lt⟩ = comp_s z' := by simp [comp_s, hz'_lt]
                rw [h1, h2, hz_c, hz'_c]
              obtain ⟨t, ht⟩ := L.comp_trans ⟨z.1, hz_lt⟩ ⟨z'.1, hz'_lt⟩ hc_eq
              refine ⟨t, ?_⟩
              have hz_eq : z = ⟨z.1, Nat.lt_succ_of_lt hz_lt⟩ := rfl
              rw [hz_eq, hpow_lt t ⟨z.1, hz_lt⟩]
              exact Fin.ext (congrArg (fun p : Fin L.n => p.1) ht))
            (fun z hB z' hB' => ⟨0, by simp; exact Fin.ext (hB.trans hB'.symm)⟩)
            ⟨by dsimp; omega, hcomp_s_prev⟩ (by simp [B]; omega)
            x (hmem_s x hsame_last) y (hmem_s y (hxy.symm.trans hsame_last))
        · have hx_lt : x.1 < L.n := by
            by_contra h
            have hxl := x.isLt
            have hx_eq : x = ⟨L.n - 1 + 1, hlt_n⟩ := Fin.ext (by dsimp; omega)
            exact hsame_last (hx_eq ▸ hcomp_s_last)
          have hy_lt : y.1 < L.n := by
            by_contra h
            have hyl := y.isLt
            have hy_eq : y = ⟨L.n - 1 + 1, hlt_n⟩ := Fin.ext (by dsimp; omega)
            exact hsame_last (hxy.trans (hy_eq ▸ hcomp_s_last))
          have hcx : L.comp ⟨x.1, hx_lt⟩ = L.comp ⟨y.1, hy_lt⟩ := by
            simpa [comp_s, hx_lt, hy_lt] using hxy
          obtain ⟨t, ht⟩ := L.comp_trans ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ hcx
          refine ⟨t, ?_⟩
          let e0 : Fin (L.n + 1) := ⟨L.n - 1, by omega⟩
          let e1 : Fin (L.n + 1) := ⟨L.n - 1 + 1, hlt_n⟩
          have hpow_eq : ∀ (m : ℕ) (z : Fin (L.n + 1)), comp_s z ≠ L.comp ⟨L.n - 1, by omega⟩ →
              ((braidPerm (L.n + 1) L.word * Equiv.swap e0 e1) ^ m) z =
                (braidPerm (L.n + 1) L.word ^ m) z := by
            intro m; induction m with
            | zero => intro z _; simp
            | succ m ih =>
              intro z hz
              have hne0 : z ≠ e0 := fun h => hz (h ▸ hcomp_s_prev)
              have hne1 : z ≠ e1 := fun h => hz (h ▸ hcomp_s_last)
              have hz_lt : z.1 < L.n := by
                by_contra h
                have hzl := z.isLt
                exact hne1 (Fin.ext (by dsimp [e1]; omega))
              have hπz : comp_s (braidPerm (L.n + 1) L.word z) ≠ L.comp ⟨L.n - 1, by omega⟩ := by
                have hz_eq : z = ⟨z.1, Nat.lt_succ_of_lt hz_lt⟩ := rfl
                rw [hz_eq, hlift ⟨z.1, hz_lt⟩]
                simpa [comp_s, hz_lt, (braidPerm L.n L.word ⟨z.1, hz_lt⟩).isLt,
                  L.comp_pres] using hz
              rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, ih _ hπz]
          rw [hpow_eq t x hsame_last]
          have hx_eq : x = ⟨x.1, Nat.lt_succ_of_lt hx_lt⟩ := rfl
          rw [hx_eq, hpow_lt t ⟨x.1, hx_lt⟩]
          exact Fin.ext (congrArg (fun p : Fin L.n => p.1) ht)
      have hover_stab : overLkAux (List.ofFn comp_s) w_stab = 1 := by
        have hlist : List.ofFn comp_s = List.ofFn L.comp ++ [L.comp ⟨L.n - 1, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            by_cases hkn : k < L.n
            · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hkn),
                List.getElem_ofFn]
              simp [comp_s, hkn]
            · have hk_eq : k = L.n := by simp at hk1; omega
              subst hk_eq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              simp [comp_s]
        rw [hlist, overLkAux_append]
        have h1 := overLkAux_append_last (List.ofFn L.comp) (L.comp ⟨L.n - 1, by omega⟩)
          L.word (by simpa using L.valid)
        have hstep_same : stepList false (List.ofFn L.comp) L.word = List.ofFn L.comp := by
          rw [stepList_eq_stepColoring, stepColoring_ofFn L.comp L.word L.valid]
          congr 1; funext k; exact L.comp_pres k
        rw [h1.1, h1.2, hstep_same, hover1]
        have hlen_c : (List.ofFn L.comp).length = L.n := List.length_ofFn
        have hg0 : (List.ofFn L.comp ++ [L.comp ⟨L.n - 1, by omega⟩]).getD (L.n - 1) false =
            L.comp ⟨L.n - 1, by omega⟩ := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlen_c]; omega),
            List.getElem?_eq_getElem (by rw [hlen_c]; omega)]
          simp
        have hg1 : (List.ofFn L.comp ++ [L.comp ⟨L.n - 1, by omega⟩]).getD (L.n - 1 + 1) false =
            L.comp ⟨L.n - 1, by omega⟩ := by
          have heq_idx : L.n - 1 + 1 = (List.ofFn L.comp).length := by omega
          rw [heq_idx, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
          simp
        simp only [overLkAux]
        rw [hg0, hg1]
        cases L.comp ⟨L.n - 1, by omega⟩ <;> simp
      refine arf_flip_of_sum_mod8 _ _ (redBurauDet (L.n + 1) w_stab)
        (knot_redBurauDet_odd (L.n + 1) hodd' _ (hstab_knot w_pos hval_pos hknot_pos))
        (knot_redBurauDet_odd (L.n + 1) hodd' _ (hstab_knot w_neg hval_neg hknot_neg))
        ?_ ?_
      · simpa [w_pos, w_neg, w_stab, List.append_assoc] using
          redBurauDet_band_flip (L.n + 1) hodd' L.word [(L.n - 1, true)] i (Nat.lt_succ_of_lt hi)
      · rw [twoComp_redBurauDet_mod4_any (L.n + 1) hodd' w_stab hw_stab_valid comp_s
          hcomp_s_pres hcomp_s_false hcomp_s_true hcomp_s_trans, hover_stab]
        norm_num
  rcases hflip with hp | hm
  · exact ⟨L_pos, L.n, w_pos, Relation.ReflTransGen.single hstep_pos, hcont_pos, hval_pos,
      hknot_pos, by simp [arfInvariant, hp]⟩
  · exact ⟨L_neg, L.n, w_neg, Relation.ReflTransGen.single hstep_neg, hcont_neg, hval_neg,
      hknot_neg, by simp [arfInvariant, hm]⟩

end MO321854Proof

theorem OMA.solution : type_of% @OMA.S_mo_321854.main :=
  MO321854Proof.main_proof
