import OMAStatements.S_arxiv_2010_13162
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2010_13162 Equiv.Perm

lemma rel_iff {α : Type*} (σ : Equiv.Perm α) (x y : α) :
    (MulAction.orbitRel (Subgroup.zpowers σ) α) x y ↔ σ.SameCycle x y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, i, rfl⟩, h⟩
    exact SameCycle.symm ⟨i, h⟩
  · intro h
    obtain ⟨i, h⟩ := h.symm
    exact ⟨⟨σ ^ i, i, rfl⟩, h⟩

lemma push {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) (f : α → β)
    (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) {x y : α} (h : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => exact SameCycle.refl _ _
  | succ i ih =>
    have := hf ((σ ^ (i : ℤ)) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm] at this
    exact ih.trans this
  | pred i ih =>
    have := hf ((σ ^ (-(i : ℤ) - 1)) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
    exact ih.trans this.symm

lemma card_eq {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) (f : α → β) (r : β → α)
    (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) (hr : ∀ x, σ.SameCycle (r x) (r (τ x)))
    (h1 : ∀ x, σ.SameCycle (r (f x)) x) (h2 : ∀ y, τ.SameCycle (f (r y)) y) :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) =
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers τ) β)) := by
  refine Nat.card_congr ⟨Quotient.map f ?_, Quotient.map r ?_, ?_, ?_⟩
  · intro x y h
    exact (rel_iff _ _ _).2 (push σ τ f hf ((rel_iff _ _ _).1 h))
  · intro x y h
    exact (rel_iff _ _ _).2 (push τ σ r hr ((rel_iff _ _ _).1 h))
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound ((rel_iff _ _ _).2 (h1 x))
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound ((rel_iff _ _ _).2 (h2 x))

lemma perm_append (n : ℕ) (a b : BraidWord n) :
    braidPerm n (a ++ b) = braidPerm n a * braidPerm n b := by
  induction a with
  | nil => simp [braidPerm]
  | cons e a ih =>
    change adjSwap e.1 * braidPerm n (a ++ b) = adjSwap e.1 * braidPerm n a * braidPerm n b
    rw [ih, mul_assoc]

lemma adj_val {n : ℕ} (i : Fin (n - 1)) (y : Fin n) :
    (adjSwap i y).val = if y.val = i.val then i.val + 1 else
      if y.val = i.val + 1 then i.val else y.val := by
  unfold adjSwap
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

lemma lift_perm (n : ℕ) (w : BraidWord n) (x : Fin (n + 1)) :
    (∀ h : x.val < n, (braidPerm (n + 1) (liftWord n w) x).val = (braidPerm n w ⟨x, h⟩).val) ∧
    (x.val = n → (braidPerm (n + 1) (liftWord n w) x).val = n) := by
  induction w with
  | nil => exact ⟨fun _ => rfl, fun h => h⟩
  | cons e w ih =>
    have key : (braidPerm (n + 1) (liftWord n (e :: w)) x) =
      adjSwap (n := n + 1) ⟨e.1.1, by omega⟩ (braidPerm (n + 1) (liftWord n w) x) := rfl
    rw [key, adj_val]
    constructor
    · intro h
      have k2 : braidPerm n (e :: w) ⟨x, h⟩ = adjSwap e.1 (braidPerm n w ⟨x, h⟩) := rfl
      rw [k2, adj_val, ih.1 h]
    · intro h
      rw [ih.2 h]
      have := e.1.2
      dsimp only
      split_ifs <;> omega

lemma stab (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n) (b : Bool) :
    numComponents (n + 1) ((⟨n - 1, by omega⟩, b) :: liftWord n w) = numComponents n w := by
  have hτ : ∀ x, (braidPerm (n + 1) ((⟨n - 1, by omega⟩, b) :: liftWord n w) x) =
    adjSwap (n := n + 1) ⟨n - 1, by omega⟩ (braidPerm (n + 1) (liftWord n w) x) := fun _ => rfl
  unfold numComponents
  generalize braidPerm (n + 1) ((⟨n - 1, by omega⟩, b) :: liftWord n w) = τ at *
  have v1 : ∀ x : Fin n, (τ x.castSucc).val =
      if (braidPerm n w x).val = n - 1 then n else (braidPerm n w x).val := by
    intro x
    rw [hτ, adj_val, (lift_perm n w x.castSucc).1 x.2]
    have := (braidPerm n w x).2
    simp only [Fin.val_castSucc, Fin.eta]
    split_ifs <;> omega
  have v2 : τ (Fin.last n) = Fin.castSucc ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    rw [hτ, adj_val, (lift_perm n w (Fin.last n)).2 rfl]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  generalize braidPerm n w = σ at *
  have c : ∀ x, (σ x = ⟨n - 1, by omega⟩ ∧ τ x.castSucc = Fin.last n) ∨
      τ x.castSucc = (σ x).castSucc := by
    intro x
    have := v1 x
    split_ifs at this with h
    · exact Or.inl ⟨Fin.ext h, Fin.ext this⟩
    · exact Or.inr (Fin.ext this)
  symm
  refine card_eq σ τ Fin.castSucc (Fin.lastCases ⟨n - 1, by omega⟩ id) ?_ ?_ ?_ ?_
  · intro x
    rcases c x with ⟨h, h'⟩ | h
    · refine ⟨2, ?_⟩
      rw [h, ← v2, ← h']
      rfl
    · exact ⟨1, by simpa using h⟩
  · intro x
    induction x using Fin.lastCases with
    | last =>
      rw [v2, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact SameCycle.refl _ _
    | cast x =>
      rcases c x with ⟨h, h'⟩ | h
      · rw [h']
        exact ⟨1, by simpa using h⟩
      · rw [h]
        exact ⟨1, by simp⟩
  · intro x; simp [SameCycle.refl]
  · intro x
    induction x using Fin.lastCases with
    | last => exact SameCycle.symm ⟨1, by simpa using v2⟩
    | cast x => simp [SameCycle.refl]

lemma step_aux (k : ℕ) (L : BraidWord (k + 1)) : ∀ s l : ℕ,
    L.map (fun e => e.1.val) = List.range' s l → s + l = k → ∀ x : Fin (k + 1),
    (braidPerm (k + 1) L x).val =
      if x.val < s then x.val else if x.val = k then s else x.val + 1 := by
  induction L with
  | nil =>
    intro s l h hs x
    have : l = 0 := by simpa using (congrArg List.length h).symm
    have := x.2
    change x.val = _
    split_ifs <;> omega
  | cons e L ih =>
    intro s l h hs x
    cases l with
    | zero => simp at h
    | succ l =>
      rw [List.range'_succ, List.map_cons, List.cons.injEq] at h
      have key : braidPerm (k + 1) (e :: L) x = adjSwap e.1 (braidPerm (k + 1) L x) := rfl
      rw [key, adj_val, ih (s + 1) l h.2 (by omega) x, h.1]
      have := x.2
      split_ifs <;> omega

lemma step_perm (k : ℕ) (x : Fin (k + 1)) :
    braidPerm (k + 1) (torusStep (k + 1)) x = x + 1 := by
  apply Fin.ext
  rw [step_aux k _ 0 k ?_ (by omega) x, Fin.val_add_one]
  · simp [Fin.ext_iff]
  · unfold torusStep
    rw [List.map_map, ← List.range_eq_range']
    exact List.map_coe_finRange_eq_range

lemma torus_succ (p q : ℕ) : torusBraid p (q + 1) = torusStep p ++ torusBraid p q := by
  simp [torusBraid, List.replicate_succ]

lemma torus_perm (k q : ℕ) (x : ZMod (k + 1)) :
    (braidPerm (k + 1) (torusBraid (k + 1) q) x : ZMod (k + 1)) = x + (q : ZMod (k + 1)) := by
  induction q with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ q ih =>
    rw [torus_succ, perm_append]
    refine (step_perm k _).trans ?_
    refine (congrArg (fun y : ZMod (k + 1) => y + 1) ih).trans ?_
    push_cast
    exact add_assoc x _ _

lemma card_rot (p q : ℕ) (hp : p ≠ 0) (σ : Equiv.Perm (ZMod p)) (h : ∀ x, σ x = x + q) :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (ZMod p))) = Nat.gcd p q := by
  have hz : ∀ (i : ℤ) x, (σ ^ i) x = x + i • (q : ZMod p) := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h, add_zsmul, one_zsmul]; abel
    | pred i ih =>
      intro x
      have h' : σ⁻¹ x = x - q := by rw [Equiv.Perm.inv_eq_iff_eq, h]; abel
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h', sub_zsmul, one_zsmul]; abel
  have e : Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (ZMod p))) =
      (AddSubgroup.zmultiples (q : ZMod p)).index := by
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) ?_)
    intro x y
    refine (rel_iff σ x y).trans (Iff.trans ?_ QuotientAddGroup.leftRel_apply.symm)
    rw [AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun i => ?_
    rw [hz, Equiv.refl_apply, Equiv.refl_apply, eq_neg_add_iff_add_eq]
  rw [e]
  have h1 := (AddSubgroup.zmultiples (q : ZMod p)).card_mul_index
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe q hp, Nat.card_zmod] at h1
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have h3 : 0 < p / p.gcd q := Nat.pos_of_ne_zero (by intro h0; rw [h0] at h2; omega)
  exact Nat.eq_of_mul_eq_mul_left h3 (h1.trans h2.symm)

lemma writhe_append {n : ℕ} (a b : BraidWord n) : writhe (a ++ b) = writhe a + writhe b := by
  simp [writhe]

lemma writhe_le {n : ℕ} (w : BraidWord n) :
    writhe w ≤ w.length ∧ (writhe w = w.length ↔ isPositive w) := by
  induction w with
  | nil => simp [writhe, isPositive]
  | cons e w ih =>
    have h : writhe (e :: w) = (if e.2 then (1 : ℤ) else -1) + writhe w := by simp [writhe]
    have h' : isPositive (e :: w) ↔ e.2 = true ∧ isPositive w := by simp [isPositive]
    rw [h, h', ← ih.2, List.length_cons]
    push_cast
    have := ih.1
    cases e.2
    · simp; constructor <;> omega
    · simp; constructor <;> omega

lemma torus_pos (p q : ℕ) : isPositive (torusBraid p q) := by
  intro e he
  simp only [torusBraid, torusStep, List.mem_flatten, List.mem_replicate] at he
  obtain ⟨l, ⟨_, rfl⟩, he⟩ := he
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
  rfl

lemma torus_len (p q : ℕ) : (torusBraid p q).length = q * (p - 1) := by
  simp [torusBraid, torusStep]

end OMA_Helpers

open OMA.S_arxiv_2010_13162 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13162.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n w
    have h := writhe_le w
    rw [← h.2]
    unfold selfLinking canonicalSeifertChi
    constructor
    · linarith [h.1]
    · constructor <;> intro <;> linarith
  · intro n hn w
    have hl : writhe (liftWord n w) = writhe w := by
      simp [writhe, liftWord, Function.comp_def]
    have hp : writhe (posStabilize n hn w) = 1 + writhe (liftWord n w) := by
      simp [writhe, posStabilize]
    have hm : writhe (negStabilize n hn w) = -1 + writhe (liftWord n w) := by
      simp [writhe, negStabilize]
    refine ⟨?_, ?_, ?_, stab n hn w true, stab n hn w false⟩
    · unfold selfLinking; rw [hp, hl]; push_cast; ring
    · unfold selfLinking; rw [hm, hl]; push_cast; ring
    · simp [canonicalSeifertChi, posStabilize, liftWord]
  · intro n a b
    constructor
    · unfold selfLinking; rw [writhe_append, writhe_append, add_comm (writhe a)]
    · unfold numComponents
      rw [perm_append, perm_append]
      generalize braidPerm n a = s
      generalize braidPerm n b = t
      refine card_eq _ _ t t.symm ?_ ?_ ?_ ?_
      · intro x; exact ⟨1, by simp⟩
      · intro x; exact ⟨1, by simp⟩
      · intro x; exact ⟨0, by simp⟩
      · intro x; exact ⟨0, by simp⟩
  · intro n m hn hm a b
    have hc : ((n + m - 1 : ℕ) : ℤ) = n + m - 1 := by omega
    constructor
    · unfold selfLinking braidConnectSum
      rw [writhe_append, hc]
      simp only [writhe, List.map_map, Function.comp_def]
      ring
    · unfold canonicalSeifertChi braidConnectSum
      rw [hc, List.length_append, List.length_map, List.length_map]
      push_cast; ring
  · intro p q hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hw := (writhe_le _).2.2 (torus_pos (k + 1) q)
    rw [torus_len] at hw
    have hs : selfLinking (k + 1) (torusBraid (k + 1) q) = ((k + 1 : ℕ) : ℤ) * q - (k + 1 : ℕ) - q := by
      unfold selfLinking; rw [hw]; push_cast [Nat.add_sub_cancel]; ring
    have hχ : canonicalSeifertChi (k + 1) (torusBraid (k + 1) q) =
        ((k + 1 : ℕ) : ℤ) + q - (k + 1 : ℕ) * q := by
      unfold canonicalSeifertChi; rw [torus_len]; push_cast [Nat.add_sub_cancel]; ring
    refine ⟨torus_pos _ _, hs, hχ, card_rot (k + 1) q (by omega) _ (torus_perm k q), ?_, ?_⟩
    · intro χ h
      rw [hs] at h; rw [hχ]; linarith
    · intro g hq h
      rw [hs] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast at h
      zify
      nlinarith
