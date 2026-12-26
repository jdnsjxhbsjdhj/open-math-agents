import OMAStatements.S_mo_306553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306553.main := by
  refine ⟨?_, ?_⟩
  · intro A B C A' B' C' _ _ _ _ _ _ L L' φ hB hC i
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 : L.f (j + 1) a = 0 := by
        apply (hB (j + 1)).1
        rw [φ.comm_f, ha, map_zero, map_zero]
      obtain ⟨c, rfl⟩ := (L.exact_A j a).1 h1
      rw [φ.comm_d] at ha
      obtain ⟨b', hb'⟩ := (L'.exact_C j _).1 ha
      obtain ⟨b, rfl⟩ := (hB j).2 b'
      rw [← φ.comm_g] at hb'
      have h2 := (hC j).1 hb'
      exact (L.exact_C j c).2 ⟨b, h2⟩
    · intro a'
      obtain ⟨b, hb⟩ := (hB (j + 1)).2 (L'.f (j + 1) a')
      have h1 : L.g (j + 1) b = 0 := by
        apply (hC (j + 1)).1
        rw [φ.comm_g, hb, map_zero]
        exact (L'.exact_B (j + 1) _).2 ⟨a', rfl⟩
      obtain ⟨a, rfl⟩ := (L.exact_B (j + 1) b).1 h1
      rw [φ.comm_f] at hb
      have h2 : L'.f (j + 1) (a' - φ.mA (j + 1) a) = 0 := by
        rw [map_sub, hb, sub_self]
      obtain ⟨c', hc'⟩ := (L'.exact_A j _).1 h2
      obtain ⟨c, rfl⟩ := (hC j).2 c'
      refine ⟨a + L.d j c, ?_⟩
      rw [map_add, φ.comm_d, hc']
      abel
  · intro k _ n V _ _ _ δ h0 hex hsurj
    have key : ∀ m, m ≤ n → ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ)
          = (-1) ^ m * (Module.finrank k (LinearMap.range (δ m)) : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [LinearMap.finrank_range_of_inj h0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 := LinearMap.finrank_range_add_finrank_ker (δ (m + 1))
        rw [LinearMap.exact_iff.1 (hex m (by omega))] at h1
        rw [← h1]
        push_cast
        ring
    rw [Finset.sum_range_succ, key n le_rfl, LinearMap.range_eq_top.2 hsurj, finrank_top]
    ring
