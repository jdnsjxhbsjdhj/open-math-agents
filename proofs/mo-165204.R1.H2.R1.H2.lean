import OMAReductions.R_mo_165204_R1_H2_R1

-- Credit: @mjkang-estrella

namespace OMA.Sol165204

open Projectivization
open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K] [Finite K] {d : ℕ}

lemma indep {a b : ℙ K (Fin d → K)} (h : a ≠ b) : LinearIndependent K ![a.rep, b.rep] :=
  (independent_mk_iff_LinearIndependent a.rep_nonzero b.rep_nonzero).1 (by simpa using h)

lemma eq_mk {z : ℙ K (Fin d → K)} {v : Fin d → K} {hv : v ≠ 0} (k : K) (h : z.rep = k • v) :
    z = mk K v hv := by
  rw [← mk_rep z, mk_eq_mk_iff']
  exact ⟨k, h.symm⟩

lemma dual1 {s : Set (Fin d → K)} {x : Fin d → K} (hx : x ∉ Submodule.span K s) :
    ∃ f : Module.Dual K (Fin d → K), f x = 1 ∧ ∀ v ∈ s, f v = 0 := by
  obtain ⟨f, hf, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  exact ⟨(f x)⁻¹ • f, inv_mul_cancel₀ hf, fun v hv => by
    simp [LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 h (Submodule.subset_span hv))]⟩

lemma act (H : Subgroup (Equiv.Perm (ℙ K (Fin d → K))))
    (hSL : ∀ A : Matrix.SpecialLinearGroup (Fin d) K,
        ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span K {A.1.mulVec x.rep})
    (L : (Fin d → K) →ₗ[K] Fin d → K) (hL : L.det = 1) :
    ∃ h ∈ H, ∀ {v w : Fin d → K} {hv : v ≠ 0} {hw : w ≠ 0},
      (∃ k : K, k • w = L v) → h (mk K v hv) = mk K w hw := by
  obtain ⟨h, hH, hh⟩ := hSL ⟨_, (LinearMap.det_toMatrix' L).trans hL⟩
  refine ⟨h, hH, fun {v w hv hw} ⟨k, hk⟩ => ?_⟩
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K v hv
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hh (mk K v hv))
  exact eq_mk (r * (u * k)) (by simp [← hr, ← hu, ← hk, Units.smul_def, smul_smul])

lemma key (hd : 3 ≤ d) (H : Subgroup (Equiv.Perm (ℙ K (Fin d → K))))
    (hSL : ∀ A : Matrix.SpecialLinearGroup (Fin d) K,
        ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span K {A.1.mulVec x.rep})
    (hcol : ∀ h ∈ H, ∀ x y z,
        z.rep ∈ Submodule.span K ({x.rep, y.rep} : Set (Fin d → K)) →
        (h z).rep ∈ Submodule.span K ({(h x).rep, (h y).rep} : Set (Fin d → K)))
    (a b : ℙ K (Fin d → K)) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧
      ∀ y, y ≠ a → y ≠ b →
        Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h y = z} =
        Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} →
        ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = y := by
  classical
  have hli := indep hab
  have hind := LinearIndependent.pair_iff.1 hli
  set va := a.rep
  set vb := b.rep
  have ha0 : va ≠ 0 := a.rep_nonzero
  have hb0 : vb ≠ 0 := b.rep_nonzero
  have hmka : mk K va ha0 = a := mk_rep a
  have hmkb : mk K vb hb0 = b := mk_rep b
  have hne' : ∀ t : K, va + t • vb ≠ 0 := fun t h0 =>
    one_ne_zero (hind 1 t (by simpa using h0)).1
  have hsum : va + vb ≠ 0 := by simpa using hne' 1
  set c := mk K (va + vb) hsum with hc
  have hca : c ≠ a := by
    rw [← hmka, hc, Ne, mk_eq_mk_iff']
    rintro ⟨k, hk⟩
    exact one_ne_zero (hind (1 - k) 1 (by linear_combination (norm := module) -hk)).2
  have hcb : c ≠ b := by
    rw [← hmkb, hc, Ne, mk_eq_mk_iff']
    rintro ⟨k, hk⟩
    exact one_ne_zero (hind 1 (1 - k) (by linear_combination (norm := module) -hk)).1
  have hcS : c.rep ∈ Submodule.span K {va, vb} := by
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (va + vb) hsum
    exact Submodule.mem_span_pair.2 ⟨u, u, by rw [hc, ← hu, Units.smul_def, smul_add]⟩
  refine ⟨c, hca, hcb, fun y hya hyb hcard => ?_⟩
  by_cases hyS : y.rep ∈ Submodule.span K {va, vb}
  · obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hyS
    have hs : s ≠ 0 := by
      rintro rfl
      exact hyb ((eq_mk t (by rw [← hst, zero_smul, zero_add])).trans hmkb)
    have ht : t ≠ 0 := by
      rintro rfl
      exact hya ((eq_mk s (by rw [← hst, zero_smul, add_zero])).trans hmka)
    obtain ⟨φ, φa, φb⟩ := dual1 (linearIndependent_finCons.1 hli).2
    obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank hli (by simp; omega)
    obtain ⟨χ, χw, χS⟩ := dual1 (linearIndependent_finCons.1 hw).2
    set l := s / t with hl
    have hl0 : l ≠ 0 := div_ne_zero hs ht
    obtain ⟨h, hH, hh⟩ := act H hSL ((LinearMap.transvection φ ((l - 1) • va)).comp
      (LinearMap.transvection χ ((l⁻¹ - 1) • w))) (by simp [φa, χw, hl0])
    refine ⟨h, hH, ?_⟩
    rw [← hmka, ← hmkb, ← mk_rep y]
    refine ⟨hh ⟨l, ?_⟩, hh ⟨1, ?_⟩, hh ⟨t⁻¹, ?_⟩⟩ <;>
      simp [LinearMap.transvection.apply, φa, φb vb ⟨0, rfl⟩, χS va ⟨0, rfl⟩, χS vb ⟨1, rfl⟩]
    · module
    · rw [← hst, hl]
      match_scalars <;> field_simp <;> ring
  · obtain ⟨ψ, ψy, ψS⟩ := dual1 hyS
    have := indep hya
    have hind2 := LinearIndependent.pair_iff.1 this
    have hne : ∀ t : K, y.rep + t • va ≠ 0 := fun t h0 =>
      one_ne_zero (hind2 1 t (by simpa using h0)).1
    let g : K → ℙ K (Fin d → K) := fun t => mk K (y.rep + t • va) (hne t)
    have ginj : Function.Injective g := fun t t' htt => by
      obtain ⟨k, hk⟩ := (mk_eq_mk_iff' K _ _ _ _).1 htt
      have := hind2 (k - 1) (k * t' - t) (by linear_combination (norm := module) hk)
      linear_combination t' * this.1 - this.2
    have gsub : Set.range g ⊆ {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h y = z} := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨h, hH, hh⟩ :=
        act H hSL (LinearMap.transvection ψ (t • va)) (by simp [ψS va (by simp)])
      refine ⟨h, hH, ?_⟩
      rw [← hmka, ← hmkb, ← mk_rep y]
      refine ⟨hh ⟨1, ?_⟩, hh ⟨1, ?_⟩, hh ⟨1, ?_⟩⟩ <;>
        simp [LinearMap.transvection.apply, ψS va (by simp), ψS vb (by simp), ψy]
    let g' : K → ℙ K (Fin d → K) := fun t => mk K (va + t • vb) (hne' t)
    have hanot : a ∉ {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} :=
      fun ⟨h, _, h1, _, h3⟩ => hca (h.injective (h3.trans h1.symm))
    have g'sub : insert a {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} ⊆ Set.range g' := by
      rintro z (rfl | ⟨h, hH, h1, h2, rfl⟩)
      · exact ⟨0, by simp [g', hmka]⟩
      · have hm := hcol h hH a b c hcS
        rw [h1, h2] at hm
        obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hm
        have hs : s ≠ 0 := by
          rintro rfl
          exact hcb (h.injective (((eq_mk t (by rw [← hst, zero_smul, zero_add])).trans
            hmkb).trans h2.symm))
        exact ⟨t / s, (eq_mk s (by rw [← hst]; match_scalars <;> field_simp)).symm⟩
    have c1 := Set.ncard_le_ncard g'sub
    rw [Set.ncard_insert_of_notMem hanot] at c1
    have c2 : (Set.range g').ncard ≤ Nat.card K := Finite.card_range_le g'
    have c3 := Set.ncard_le_ncard gsub
    rw [Set.ncard_range_of_injective ginj] at c3
    omega

end OMA.Sol165204

theorem OMA.solution : OMA.R_mo_165204_R1_H2_R1.H2 := by
  intro p r d _ _ hd
  exact OMA.Sol165204.key hd
