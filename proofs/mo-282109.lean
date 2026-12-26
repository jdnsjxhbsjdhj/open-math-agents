import OMAStatements.S_mo_282109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282109.main := by
  intro n hn u inCone
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := Finite.exists_min x
    rcases le_total 0 (x i) with h | h
    · refine ⟨(i, true), Sum.elim (fun j => x j - x i) (fun s => if s then x i else 0), ?_, ?_, ?_⟩
      · rintro (j | s)
        · simpa using hi j
        · cases s <;> simp [h]
      · rintro (j | s) hs
        · have : j = i := by simpa [inCone] using hs
          simp [this]
        · cases s <;> simp [inCone] at hs ⊢
      · funext k
        simp [u, Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply]
    · refine ⟨(i, false), Sum.elim (fun j => x j - x i) (fun s => if s then 0 else -x i), ?_, ?_, ?_⟩
      · rintro (j | s)
        · simpa using hi j
        · cases s <;> simp [h]
      · rintro (j | s) hs
        · have : j = i := by simpa [inCone] using hs
          simp [this]
        · cases s <;> simp [inCone] at hs ⊢
      · funext k
        simp [u, Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply]
  · intro a b D
    constructor
    · intro H
      obtain ⟨i⟩ := hne
      obtain ⟨m, h1, h2⟩ := H (i, true)
      have e1 := h1 (Sum.inr true) (by simp [inCone])
      have e2 := h2 (Sum.inr false) (by simp [inCone])
      have e3 := h2 (Sum.inl i) (by simp [inCone])
      have e4 : ∀ j, j ≠ i → m j = 0 := by
        intro j hj
        have := h1 (Sum.inl j) (by simpa [inCone] using hj)
        simpa [u, D, Pi.single_apply] using this
      have e5 : ∑ k, m k = m i := Finset.sum_eq_single i (fun j _ hj => e4 j hj) (by simp)
      simp [u, D, Pi.single_apply, e5] at e1 e2 e3
      constructor <;> linarith
    · rintro ⟨hb, hab⟩ ⟨i, s⟩
      refine ⟨Pi.single i (if s then b else a), ?_, ?_⟩
      · rintro (j | t) ht
        · have hj : j ≠ i := by simpa [inCone] using ht
          simp [u, D, Pi.single_apply, hj]
        · have hj : t = s := by simpa [inCone] using ht
          subst hj
          cases t <;> simp [u, D, Pi.single_apply]
      · rintro (j | t) ht
        · have hj : j = i := by simpa [inCone] using ht
          subst hj
          cases s <;> simp [u, D, Pi.single_apply] <;> linarith
        · have hj : t ≠ s := by simpa [inCone] using ht
          cases t <;> cases s <;> simp [u, D, Pi.single_apply] at hj ⊢ <;> linarith
