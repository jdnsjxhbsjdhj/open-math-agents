import OMAStatements.S_mo_449090
import Mathlib

open OMA.S_mo_449090

private lemma k0Class_add {Obj Simp : Type u} (jh : Obj → Simp →₀ ℕ)
    {A B C : Obj} (h : jh B = jh A + jh C) :
    k0Class jh B = k0Class jh A + k0Class jh C := by
  ext s
  change ((jh B s : ℕ) : ℤ) = ((jh A s : ℕ) : ℤ) + ((jh C s : ℕ) : ℤ)
  rw [h]; simp

theorem OMA.solution : type_of% @OMA.S_mo_449090.main := by
  refine ⟨fun jh A B C h => k0Class_add jh h, ?_, ?_, ?_, ?_, ?_⟩
  · intro Obj Simp jh F Fss S h
    dsimp only [eulerClass]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1; ext s; exact congrArg (fun m : Simp →₀ ℕ => (m s : ℤ)) (h k hk)
  · intro Obj Simp jh A B C S h
    dsimp only [eulerClass]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [k0Class_add jh (h k hk), smul_add]
  · intro Obj₁ Simp₁ Obj₂ Simp₂ jh₁ jh₂ F
    have hact : ∀ X : Obj₁, inducedK0 F (k0Class jh₁ X) = k0Class jh₂ (F.toFun X) := by
      intro X
      rw [F.compat X]
      dsimp only [inducedK0, k0Class]
      rw [Finsupp.liftAddHom_apply]
      change ((jh₁ X).mapRange (fun n : ℕ => (n : ℤ)) rfl).sum
          (fun s (n : ℤ) => n • k0Class jh₂ (F.gen s)) = _
      rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      rfl
    refine ⟨hact, fun H Hss S h => ?_⟩
    congr 1
    dsimp only [eulerClass]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1; ext s; exact congrArg (fun m : Simp₁ →₀ ℕ => (m s : ℤ)) (h k hk)
  · intro Obj Simp jh zero hzero hsurj A _ φ hadd heq mkS hmkS
    let ψ : K0Group Simp →+ A := Finsupp.liftAddHom fun s => zmultiplesHom A (φ (mkS s))
    have hφ0 : φ zero = 0 := by
      have h := hadd zero zero zero (by rw [hzero, add_zero])
      exact add_left_cancel (show φ zero + φ zero = φ zero + 0 by rw [add_zero]; exact h.symm)
    have hψ_eval : ∀ (m : Simp →₀ ℕ),
        ψ (m.mapRange (fun n : ℕ => (n : ℤ)) rfl) =
        ∑ s ∈ m.support, (m s) • φ (mkS s) := by
      intro m
      dsimp only [ψ]
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index (fun _ => by simp)]
      change ∑ s ∈ m.support, ((m s : ℕ) : ℤ) • φ (mkS s) = _
      refine Finset.sum_congr rfl fun s _ => natCast_zsmul _ _
    have hφ_eval : ∀ (X : Obj), φ X = ∑ s ∈ (jh X).support, (jh X s) • φ (mkS s) := by
      intro X
      have hfin : ∀ (S : Finset Simp) (m : Simp →₀ ℕ),
          (∀ s ∈ m.support, s ∈ S) →
          ∀ Y : Obj, jh Y = m →
          (∀ m', ∃ Z, jh Z = m') →
          φ Y = ∑ s ∈ S, (m s) • φ (mkS s) := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          intro m hm Y hY _
          have hm0 : m = 0 := by
            ext s; by_contra hne
            exact Finset.notMem_empty s (hm s (Finsupp.mem_support_iff.mpr hne))
          rw [Finset.sum_empty]
          exact (heq Y zero (hY.trans (hm0.trans hzero.symm))).trans hφ0
        | cons a S ha ih =>
          intro m hm Y hY hex
          have hsub : m = Finsupp.single a (m a) + m.erase a := by
            ext s
            by_cases hs : s = a
            · subst hs; simp
            · simp [hs]
          have hsupp : ∀ s ∈ (m.erase a).support, s ∈ S := by
            intro s hs
            have hne : s ≠ a := fun h => by
              rw [h] at hs; exact (Finsupp.mem_support_iff.mp hs) (by simp)
            have hms : s ∈ m.support :=
              Finsupp.mem_support_iff.mpr (by simpa [hne] using Finsupp.mem_support_iff.mp hs)
            rcases Finset.mem_cons.mp (hm s hms) with rfl | hS
            · exact (hne rfl).elim
            · exact hS
          rcases hex (Finsupp.single a (m a)) with ⟨Ya, hYa⟩
          rcases hex (m.erase a) with ⟨Yr, hYr⟩
          have hYsum : φ Y = φ Ya + φ Yr := hadd Ya Y Yr (by rw [hY, hYa, hYr, ← hsub])
          have hYa_val : ∀ k : ℕ, ∀ Z : Obj, jh Z = Finsupp.single a k → φ Z = k • φ (mkS a) := by
            intro k
            induction k with
            | zero =>
              intro Z hZ
              simp only [Finsupp.single_zero] at hZ
              rw [zero_nsmul]
              exact (heq Z zero (hZ.trans hzero.symm)).trans hφ0
            | succ k ihk =>
              intro Z hZ
              rcases hex (Finsupp.single a k) with ⟨Zk, hZk⟩
              have hstep : φ Z = φ Zk + φ (mkS a) :=
                hadd Zk Z (mkS a) (by
                  rw [hZ, hZk, hmkS a, ← Finsupp.single_add])
              rw [hstep, ihk Zk hZk, succ_nsmul]
          rw [hYsum, hYa_val (m a) Ya hYa, ih (m.erase a) hsupp Yr hYr hex, Finset.sum_cons]
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne : s ≠ a := fun h => ha (h ▸ hs)
          simp [hne]
      exact hfin (jh X).support (jh X) (fun _ h => h) X rfl hsurj
    refine ⟨ψ, fun X => (hψ_eval (jh X)).trans (hφ_eval X).symm, ?_⟩
    intro ψ' hψ'
    apply Finsupp.addHom_ext
    intro s n
    have h1 := hψ' (mkS s)
    dsimp only [k0Class] at h1
    rw [hmkS s, Finsupp.mapRange_single] at h1
    change ψ' (Finsupp.single s (1 : ℤ)) = φ (mkS s) at h1
    change ψ' (Finsupp.single s n) = ψ (Finsupp.single s n)
    have hns : Finsupp.single s n = n • Finsupp.single s (1 : ℤ) := by
      ext t; by_cases ht : t = s <;> simp [ht]
    rw [hns, map_zsmul, map_zsmul, h1]
    simp [ψ]
  · intro Obj₁ Simp₁ Obj₂ Simp₂ Obj₃ Simp₃ jh₁ jh₂ jh₃ F G x
    induction x using Finsupp.induction with
    | zero => simp
    | single_add s n y _ _ ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      have hns : Finsupp.single s n = n • Finsupp.single s (1 : ℤ) := by
        ext t; by_cases ht : t = s <;> simp [ht]
      rw [hns, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      simp [inducedK0]
