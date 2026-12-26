import OMAStatements.S_mo_509613
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_509613
universe u
variable {G : Type u} [Group G]

theorem ltE (C : FreeZGCx G) (k n i : ℕ) (h : i < C.rank n) : i < (elemExpand C k).rank n :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem topE (C : FreeZGCx G) (k n : ℕ) (h : n = k ∨ n = k + 1) :
    C.rank n < (elemExpand C k).rank n := by
  change C.rank n < C.rank n + if n = k ∨ n = k + 1 then 1 else 0
  rw [if_pos h]; omega

theorem geE (C : FreeZGCx G) (k n : ℕ) (i : Fin ((elemExpand C k).rank n))
    (h : ¬ i.1 < C.rank n) : (n = k ∨ n = k + 1) ∧ i.1 = C.rank n := by
  have h2 : i.1 < C.rank n + if n = k ∨ n = k + 1 then 1 else 0 := i.2
  split_ifs at h2 with h3
  · exact ⟨h3, by omega⟩
  · omega

theorem dE (C : FreeZGCx G) (k n : ℕ) (v : Fin ((elemExpand C k).rank (n+1)) → ZG G)
    (i : Fin ((elemExpand C k).rank n)) :
    (elemExpand C k).d n v i = if hi : i.1 < C.rank n then
      C.d n (fun j => v ⟨j.1, ltE C k _ _ j.2⟩) ⟨i.1, hi⟩
      else if hn : n = k then v ⟨C.rank (n+1), topE C k _ (by omega)⟩ else 0 := rfl

noncomputable def incL (C : FreeZGCx G) (k n : ℕ) :
    (Fin (C.rank n) → ZG G) →ₗ[ZG G] (Fin ((elemExpand C k).rank n) → ZG G) where
  toFun v i := if hi : i.1 < C.rank n then v ⟨i.1, hi⟩ else 0
  map_add' u v := by
    funext i
    by_cases hi : i.1 < C.rank n <;> simp [hi]
  map_smul' r v := by
    funext i
    by_cases hi : i.1 < C.rank n <;> simp [hi]

theorem incE (C : FreeZGCx G) (k n : ℕ) (v) (i) :
    incL C k n v i = if hi : i.1 < C.rank n then v ⟨i.1, hi⟩ else 0 := rfl

noncomputable def projL (C : FreeZGCx G) (k n : ℕ) :
    (Fin ((elemExpand C k).rank n) → ZG G) →ₗ[ZG G] (Fin (C.rank n) → ZG G) where
  toFun v i := v ⟨i.1, ltE C k _ _ i.2⟩
  map_add' u v := rfl
  map_smul' r v := rfl

noncomputable def homL (C : FreeZGCx G) (k n : ℕ) :
    (Fin ((elemExpand C k).rank n) → ZG G) →ₗ[ZG G]
      (Fin ((elemExpand C k).rank (n+1)) → ZG G) where
  toFun v i := if h : ¬ i.1 < C.rank (n+1) ∧ n = k then
    - v ⟨C.rank n, topE C k _ (Or.inl h.2)⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : ¬ i.1 < C.rank (n+1) ∧ n = k
    · simp only [dif_pos h, Pi.add_apply, neg_add]
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' r v := by
    funext i
    by_cases h : ¬ i.1 < C.rank (n+1) ∧ n = k
    · simp only [dif_pos h, Pi.smul_apply, smul_neg, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, smul_zero]

theorem homE (C : FreeZGCx G) (k n : ℕ) (v) (i) :
    homL C k n v i = if h : ¬ i.1 < C.rank (n+1) ∧ n = k then
    - v ⟨C.rank n, topE C k _ (Or.inl h.2)⟩ else 0 := rfl

noncomputable def inc (C : FreeZGCx G) (k : ℕ) : FreeZGMap C (elemExpand C k) where
  f := incL C k
  comm n := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dE, incE]
    by_cases hi : i.1 < C.rank n
    · rw [dif_pos hi, dif_pos hi]
      refine congrArg (fun w => C.d n w ⟨i.1, hi⟩) (funext fun j => ?_)
      rw [incE, dif_pos j.2]
    · rw [dif_neg hi, dif_neg hi]
      split_ifs
      · rw [incE, dif_neg (lt_irrefl _)]
      · rfl

noncomputable def proj (C : FreeZGCx G) (k : ℕ) : FreeZGMap (elemExpand C k) C where
  f := projL C k
  comm n := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change _ = (elemExpand C k).d n v ⟨i.1, _⟩
    rw [dE, dif_pos i.2]
    rfl

theorem dh (C : FreeZGCx G) (k n : ℕ) (x) (i) :
    (elemExpand C k).d n (homL C k n x) i =
      if h : ¬ i.1 < C.rank n ∧ n = k then - x i else 0 := by
  rw [dE]
  by_cases hi : i.1 < C.rank n
  · rw [dif_pos hi, dif_neg (fun h => h.1 hi)]
    have : (fun j : Fin (C.rank (n+1)) => homL C k n x ⟨j.1, ltE C k _ _ j.2⟩) = 0 := by
      funext j
      rw [homE, dif_neg (fun h => h.1 j.2)]; rfl
    rw [this, map_zero]; rfl
  · rw [dif_neg hi]
    by_cases hn : n = k
    · rw [dif_pos hn, dif_pos ⟨hi, hn⟩, homE, dif_pos ⟨lt_irrefl _, hn⟩]
      congr 2
      exact Fin.ext (geE C k n i hi).2.symm
    · rw [dif_neg hn, dif_neg (fun h => hn h.2)]

theorem ip (C : FreeZGCx G) (k n : ℕ) (x) (i) :
    (incL C k n (projL C k n x) - x) i = if i.1 < C.rank n then 0 else - x i := by
  rw [Pi.sub_apply, incE]
  split_ifs
  · exact sub_self _
  · exact zero_sub _

theorem part4 {S : Type u} (act : G → S → S) (hact : IsFreeGAct act) (st : Setoid S)
    (hst : ∀ s t, st.r s t ↔ ∃ g, act g s = t) : Nonempty ((G × Quotient st) ≃ S) := by
  refine ⟨Equiv.ofBijective (fun p => act p.1 p.2.out) ⟨?_, ?_⟩⟩
  · rintro ⟨g, q⟩ ⟨g', q'⟩ h
    dsimp only at h
    have e : act (g'⁻¹ * g) q.out = q'.out := by
      rw [hact.2.1, h, ← hact.2.1, inv_mul_cancel, hact.1]
    have hq : q = q' := by
      rw [← q.out_eq, ← q'.out_eq]
      exact Quotient.sound ((hst _ _).2 ⟨_, e⟩)
    subst hq
    have := hact.2.2 _ _ e
    rw [inv_mul_eq_one] at this
    rw [this]
  · intro s
    obtain ⟨g, hg⟩ := (hst _ _).1 (Quotient.mk_out s)
    exact ⟨(g, Quotient.mk st s), hg⟩

theorem euler (C : FreeZGCx G) (k N : ℕ) (h : k + 1 ≤ N) :
    eulerChar (elemExpand C k) N = eulerChar C N := by
  have e : ∀ n, (((elemExpand C k).rank n : ℕ) : ℤ) =
      C.rank n + ((if n = k then 1 else 0) + (if n = k + 1 then 1 else 0)) := by
    intro n
    change ((C.rank n + if n = k ∨ n = k + 1 then 1 else 0 : ℕ) : ℤ) = _
    push_cast
    split_ifs <;> first | omega | simp
  unfold eulerChar
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), pow_succ]
  ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_509613 in
theorem OMA.solution : type_of% @OMA.S_mo_509613.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C k
    refine ⟨inc C k, proj C k, ?_, homL C k, ?_, ?_⟩
    · intro n x
      funext i
      change incL C k n x ⟨i.1, _⟩ = _
      rw [incE, dif_pos i.2]
    · intro x
      funext i
      change (incL C k 0 (projL C k 0 x) - x) i = _
      rw [ip, dh]
      by_cases hi : i.1 < C.rank 0
      · rw [if_pos hi, dif_neg (fun h => h.1 hi)]
      · have := (geE C k 0 i hi).1
        rw [if_neg hi, dif_pos ⟨hi, by omega⟩]
    · intro n x
      funext i
      change (incL C k (n+1) (projL C k (n+1) x) - x) i = _
      rw [ip, Pi.add_apply, dh, homE]
      by_cases hi : i.1 < C.rank (n+1)
      · rw [if_pos hi, dif_neg (fun h => h.1 hi), dif_neg (fun h => h.1 hi), add_zero]
      · obtain ⟨h1, h2⟩ := geE C k (n+1) i hi
        rw [if_neg hi]
        by_cases hn : n = k
        · rw [dif_neg (by omega), dif_pos ⟨hi, hn⟩, zero_add, dE, dif_neg (lt_irrefl _),
            dif_pos hn]
          congr 2
          exact Fin.ext h2
        · rw [dif_pos ⟨hi, by omega⟩, dif_neg (fun h => hn h.2), add_zero]
  · intro G _ C k N h
    exact euler C k N h
  · intro G _ s₁ s₂ g₁ g₂
    apply Units.ext
    cases s₁ <;> cases s₂ <;> simp [trivUnit, MonoidAlgebra.single_mul_single]
  · intro G S _ act hact
    exact part4 act hact _ (fun _ _ => Iff.rfl)
