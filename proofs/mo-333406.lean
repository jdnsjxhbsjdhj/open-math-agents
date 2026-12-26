import OMAStatements.S_mo_333406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333406.main := by
  refine ⟨?_, fun A₁ A₂ _ _ h1 h2 ↦ by letI : Fintype A₁ := @Fintype.ofFinite A₁ h1; letI : Fintype A₂ := @Fintype.ofFinite A₂ h2; infer_instance, fun _ _ _ _ f hf hA ↦ Finite.of_surjective f hf, ?_⟩
  · intro A _ hfg
    constructor
    · intro hfin P
      letI : Fintype A := Fintype.ofFinite A
      exact ⟨Fintype.card A, Fintype.card_pos_iff.mpr ⟨P⟩, card_nsmul_eq_zero⟩
    · intro htors
      obtain ⟨s, hs⟩ := hfg.out
      choose ord hord_pos hord_zero using htors
      let N : ℕ := ∏ x ∈ s, ord x
      have hNpos : 0 < N := Finset.prod_pos fun x _ ↦ hord_pos x
      have hNkill : ∀ a : A, N • a = 0 := by
        intro a
        have ha : a ∈ AddSubgroup.closure (s : Set A) := by rw [hs]; trivial
        induction ha using AddSubgroup.closure_induction with
        | mem x hx =>
          have hd : ord x ∣ N := Finset.dvd_prod_of_mem ord hx
          obtain ⟨q, hq⟩ := hd
          rw [hq, mul_comm, mul_nsmul', hord_zero x, smul_zero]
        | zero => simp
        | add x y _ _ ihx ihy => rw [nsmul_add, ihx, ihy, add_zero]
        | neg x _ ihx => rw [smul_neg, ihx, neg_zero]
      let φ : (s → Fin N) → A := fun f ↦ ∑ x : s, (f x).val • x.1
      have hsurj : Function.Surjective φ := fun a ↦ by
        have ha : a ∈ AddSubgroup.closure (s : Set A) := by rw [hs]; trivial
        have hrepr : ∀ y ∈ AddSubgroup.closure (s : Set A), ∃ c : s → ℤ, (∑ x : s, c x • x.1) = y := by
          intro y hy
          induction hy using AddSubgroup.closure_induction with
          | mem x hx =>
            classical
            refine ⟨fun t ↦ if t.1 = x then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single ⟨x, hx⟩]
            · simp
            · intro t _ ht; simp [show t.1 ≠ x from fun h ↦ ht (Subtype.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          | zero => exact ⟨0, by simp⟩
          | add u v _ _ ihu ihv =>
            obtain ⟨cu, hcu⟩ := ihu
            obtain ⟨cv, hcv⟩ := ihv
            refine ⟨fun t ↦ cu t + cv t, ?_⟩
            simp only [add_zsmul, Finset.sum_add_distrib, hcu, hcv]
          | neg u _ ihu =>
            obtain ⟨cu, hcu⟩ := ihu
            refine ⟨fun t ↦ -cu t, ?_⟩
            simp only [neg_zsmul, Finset.sum_neg_distrib, hcu]
        obtain ⟨c, hc⟩ := hrepr a ha
        refine ⟨fun x ↦ ⟨(c x % (N : ℤ)).toNat, by
          have hlt := Int.emod_lt_of_pos (c x) (by exact_mod_cast hNpos : (0 : ℤ) < N)
          have hnn := Int.emod_nonneg (c x) (by exact_mod_cast (ne_of_gt hNpos) : (N : ℤ) ≠ 0)
          omega⟩, ?_⟩
        rw [← hc]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hnn := Int.emod_nonneg (c x) (by exact_mod_cast (ne_of_gt hNpos) : (N : ℤ) ≠ 0)
        have hdiv : c x = (N : ℤ) * (c x / (N : ℤ)) + c x % (N : ℤ) := (Int.mul_ediv_add_emod (c x) N).symm
        calc (((c x % (N : ℤ)).toNat) : ℕ) • x.1
            = ((((c x % (N : ℤ)).toNat) : ℕ) : ℤ) • x.1 := (natCast_zsmul x.1 _).symm
          _ = (c x % (N : ℤ)) • x.1 := by rw [Int.toNat_of_nonneg hnn]
          _ = (c x - (N : ℤ) * (c x / (N : ℤ))) • x.1 := by congr 1; linarith [hdiv]
          _ = c x • x.1 - (c x / (N : ℤ)) • (N • x.1) := by
              rw [sub_zsmul, ← natCast_zsmul, ← mul_zsmul, mul_comm, sub_eq_add_neg]
          _ = c x • x.1 := by rw [hNkill x.1, smul_zero, sub_zero]
      exact Finite.of_surjective φ hsurj
  · intro A _ hfin φ
    letI : Fintype A := Fintype.ofFinite A
    ext a
    have h0 : (Fintype.card A : ℤ) * φ a = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, card_nsmul_eq_zero, map_zero]
    have hne : (Fintype.card A : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr ⟨a⟩))
    exact (mul_eq_zero.mp h0).resolve_left hne
