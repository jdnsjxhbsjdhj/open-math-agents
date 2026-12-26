import OMAStatements.S_mo_92316
import Mathlib

open OMA.S_mo_92316

theorem OMA.solution : type_of% @OMA.S_mo_92316.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X r F h0 hlast hdec
    have hanti : ∀ (a b : Fin (r + 1)), a ≤ b → F b ⊆ F a := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; exact Set.Subset.rfl
      | succ d ih =>
        let prev : Fin (r + 1) := ⟨a.1 + d, by omega⟩
        have hstep : F b ⊆ F prev := by
          have h := hdec ⟨a.1 + d, by omega⟩
          have hb_eq : (⟨a.1 + d, by omega⟩ : Fin r).succ = b :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          simpa [hb_eq, prev] using h
        exact hstep.trans (ih prev (by show a.1 ≤ a.1 + d; omega) rfl)
    constructor
    · intro p q hpq
      rw [Set.disjoint_left]
      intro x hxp hxq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have hle : p.succ ≤ q.castSucc := by show p.1 + 1 ≤ q.1; omega
        exact hxp.2 (hanti p.succ q.castSucc hle hxq.1)
      · have hle : q.succ ≤ p.castSucc := by show q.1 + 1 ≤ p.1; omega
        exact hxq.2 (hanti q.succ p.castSucc hle hxp.1)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx0 : x ∈ F 0 := by rw [h0]; trivial
      have hxn : x ∉ F (Fin.last r) := by rw [hlast]; exact Set.notMem_empty x
      have hex : ∃ m : ℕ, ∃ hm : m ≤ r, x ∉ F ⟨m, by omega⟩ := ⟨r, le_rfl, hxn⟩
      classical
      let m := Nat.find hex
      have hm_spec : ∃ hm : m ≤ r, x ∉ F ⟨m, by omega⟩ := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hc
        have hm0 : m = 0 := by omega
        have : x ∉ F 0 := by
          obtain ⟨hm, hn⟩ := hm_spec
          have heq : (⟨m, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hm0
          simpa [heq] using hn
        exact this hx0
      have hprev_in : x ∈ F ⟨m - 1, by obtain ⟨hm, _⟩ := hm_spec; omega⟩ := by
        by_contra hnot
        have hlt : m - 1 < m := by omega
        exact Nat.find_min hex hlt ⟨by obtain ⟨hm, _⟩ := hm_spec; omega, hnot⟩
      refine ⟨⟨m - 1, by obtain ⟨hm, _⟩ := hm_spec; omega⟩, hprev_in, ?_⟩
      obtain ⟨hm, hn⟩ := hm_spec
      have heq : (⟨m - 1, by omega⟩ : Fin r).succ = ⟨m, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      simpa [heq] using hn
  · intro G _ X _ r F hinv p g x ⟨hx1, hx2⟩
    refine ⟨hinv p.castSucc g x hx1, fun hmem => hx2 ?_⟩
    have := hinv p.succ g⁻¹ (g • x) hmem
    simpa [inv_smul_smul] using this
  · intro r χ hlast
    have hsum : ∀ n : ℕ, ∀ (hn : n ≤ r),
        ∑ p : Fin r, (if p.1 < n then χ p.castSucc - χ p.succ else 0) =
        χ 0 - χ ⟨n, by omega⟩ := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit :
            ∑ p : Fin r, (if p.1 < n + 1 then χ p.castSucc - χ p.succ else 0) =
            (∑ p : Fin r, (if p.1 < n then χ p.castSucc - χ p.succ else 0)) +
            (χ ⟨n, by omega⟩ - χ ⟨n + 1, by omega⟩) := by
          let pn : Fin r := ⟨n, by omega⟩
          have heq_f : ∀ p : Fin r,
              (if p.1 < n + 1 then χ p.castSucc - χ p.succ else 0) =
              (if p.1 < n then χ p.castSucc - χ p.succ else 0) +
              (if p = pn then χ p.castSucc - χ p.succ else 0) := by
            intro p
            by_cases hlt : p.1 < n
            · have h1 : p.1 < n + 1 := by omega
              have h2 : p ≠ pn := fun h => by have := congrArg Fin.val h; dsimp [pn] at this; omega
              simp [hlt, h1, h2]
            · by_cases he : p.1 = n
              · have h1 : p.1 < n + 1 := by omega
                have h2 : p = pn := Fin.ext he
                rw [if_pos h1, if_neg hlt, if_pos h2, zero_add]
              · have h1 : ¬ p.1 < n + 1 := by omega
                have h2 : p ≠ pn := fun h => he (congrArg Fin.val h)
                simp [hlt, h1, h2]
          simp_rw [heq_f]
          rw [Finset.sum_add_distrib]
          congr 1
          simp [pn, Fin.castSucc, Fin.succ]
        rw [hsplit, ih (by omega)]
        ring
    have h := hsum r le_rfl
    have hall : ∀ p : Fin r, p.1 < r := fun p => p.2
    simp only [hall, ↓reduceIte] at h
    have hlast_eq : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := rfl
    rw [hlast_eq, hlast, sub_zero] at h
    exact h.symm
  · intro k _ N s V _ _ _ d hodd hvan hsq
    have hH : ∀ i : ℕ,
        (Module.finrank k (LinearMap.ker (d i) ⧸ (incomingRange d i).comap (LinearMap.ker (d i)).subtype) : ℤ) =
        (Module.finrank k (V i) : ℤ) - (Module.finrank k (LinearMap.range (d i)) : ℤ) -
          (Module.finrank k (incomingRange d i) : ℤ) := by
      intro i
      let B := (incomingRange d i).comap (LinearMap.ker (d i)).subtype
      have hq := Submodule.finrank_quotient_add_finrank B
      have hB_eq : Module.finrank k B = Module.finrank k (incomingRange d i) := by
        have hmap : B.map (LinearMap.ker (d i)).subtype = incomingRange d i := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype]
          exact inf_eq_right.mpr (hsq i)
        rw [← hmap]
        exact (Submodule.finrank_map_subtype_eq (LinearMap.ker (d i)) B).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker (d i)
      have hz1 : (Module.finrank k (LinearMap.ker (d i) ⧸ B) : ℤ) +
          (Module.finrank k (incomingRange d i) : ℤ) =
          (Module.finrank k (LinearMap.ker (d i)) : ℤ) := by
        rw [← hB_eq]; exact_mod_cast hq
      have hz2 : (Module.finrank k (LinearMap.range (d i)) : ℤ) +
          (Module.finrank k (LinearMap.ker (d i)) : ℤ) =
          (Module.finrank k (V i) : ℤ) := by
        exact_mod_cast hrn
      linarith
    have hinc : ∀ i : ℕ,
        (Module.finrank k (incomingRange d i) : ℤ) =
        if s ≤ i then (Module.finrank k (LinearMap.range (d (i - s))) : ℤ) else 0 := by
      intro i
      unfold incomingRange
      by_cases h : s ≤ i
      · rw [dif_pos h, if_pos h]
        have heq := LinearEquiv.finrank_map_eq
          (idxEquiv V (Nat.sub_add_cancel h))
          (LinearMap.range (d (i - s)))
        exact_mod_cast heq
      · rw [dif_neg h, if_neg h]; simp
    have hzero_tail : ∀ i : ℕ, N ≤ i + s → Module.finrank k (LinearMap.range (d i)) = 0 := by
      intro i hi
      have : Subsingleton (V (i + s)) := hvan (i + s) hi
      have : LinearMap.range (d i) = ⊥ := Subsingleton.elim _ _
      rw [this]; simp
    simp_rw [hH, hinc, mul_sub, Finset.sum_sub_distrib]
    suffices hcancel :
        (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.range (d i)) : ℤ)) +
        (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
          (if s ≤ i then (Module.finrank k (LinearMap.range (d (i - s))) : ℤ) else 0)) = 0 by
      linarith
    have hshift :
        (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
          (if s ≤ i then (Module.finrank k (LinearMap.range (d (i - s))) : ℤ) else 0)) =
        -(∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.range (d i)) : ℤ)) := by
      have hLHS :
          ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
            (if s ≤ i then (Module.finrank k (LinearMap.range (d (i - s))) : ℤ) else 0) =
          ∑ i ∈ (Finset.range N).filter (s ≤ ·),
            (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.range (d (i - s))) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      have hRHS :
          ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.range (d i)) : ℤ) =
          ∑ i ∈ (Finset.range N).filter (fun i => i + s < N),
            (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.range (d i)) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _
        split_ifs with hlt
        · rfl
        · rw [hzero_tail i (by omega)]; simp
      rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i _ => i - s) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_filter.mp hi
        have := Finset.mem_range.mp this.1
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · intro i1 hi1 i2 hi2 heq
        have := (Finset.mem_filter.mp hi1).2
        have := (Finset.mem_filter.mp hi2).2
        omega
      · intro j hj
        have h := Finset.mem_filter.mp hj
        exact ⟨j + s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, by omega⟩, by omega⟩
      · intro i hi
        have hs := (Finset.mem_filter.mp hi).2
        have hpow : (-1 : ℤ) ^ i = -(-1 : ℤ) ^ (i - s) := by
          calc (-1 : ℤ) ^ i = (-1 : ℤ) ^ ((i - s) + s) := by rw [Nat.sub_add_cancel hs]
            _ = (-1 : ℤ) ^ (i - s) * (-1 : ℤ) ^ s := pow_add _ _ _
            _ = -(-1 : ℤ) ^ (i - s) := by rw [hodd.neg_one_pow]; ring
        rw [hpow]; ring
    rw [hshift, add_neg_cancel]
