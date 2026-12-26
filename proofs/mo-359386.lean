import OMAStatements.S_mo_359386

/-!
# Orthogonal spectral decomposition V = V_cusp + V_res + V_cont for unitary representations

Source: https://mathoverflow.net/questions/359386
Credit: @D_S / @Kay0k1

Proof of closedness, G-invariance, pairwise orthogonality, unique Pythagorean three-way
decomposition, and absence of closed irreducible subrepresentations in V_cont.
-/

private lemma orth_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : Type} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    ∀ g : G, ∀ v ∈ Wᗮ, ρ g v ∈ Wᗮ := by
  intro g v hv w hw
  have hgw : ρ g⁻¹ w ∈ W := hW g⁻¹ w hw
  have h1 : inner ℂ (ρ g⁻¹ w) v = 0 := hv (ρ g⁻¹ w) hgw
  have h2 : inner ℂ (ρ g (ρ g⁻¹ w)) (ρ g v) = inner ℂ (ρ g⁻¹ w) v := (ρ g).inner_map_map _ _
  have hcancel : ρ g (ρ g⁻¹ w) = w := by
    change (ρ g * ρ g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hcancel, h1] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_359386.main := by
  intro H _ _ _ G _ ρ V_cusp hcusp_closed hcusp_inv
  dsimp only
  set S : Set (Submodule ℂ H) :=
    { W : Submodule ℂ H |
      IsClosed (W : Set H) ∧
      (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) ∧
      W ≠ ⊥ ∧
      ∀ U : Submodule ℂ H, U ≤ W → IsClosed (U : Set H) →
        (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = W }
  set irrSpan : Submodule ℂ H := sSup S
  set V_disc : Submodule ℂ H := irrSpan.topologicalClosure
  intro hcusp_le_disc
  set V_res : Submodule ℂ H := V_disc ⊓ V_cuspᗮ
  set V_cont : Submodule ℂ H := V_discᗮ
  have hdisc_closed : IsClosed (V_disc : Set H) := Submodule.isClosed_topologicalClosure irrSpan
  have hirr_inv : ∀ g : G, ∀ v ∈ irrSpan, ρ g v ∈ irrSpan := by
    intro g
    have hle : irrSpan ≤ irrSpan.comap (ρ g).toLinearMap := by
      refine sSup_le fun W hW => ?_
      intro v hv
      exact le_sSup hW (hW.2.1 g v hv)
    intro v hv
    exact hle hv
  have hdisc_inv : ∀ g : G, ∀ v ∈ V_disc, ρ g v ∈ V_disc := by
    intro g v hv
    have hcont_g : Continuous (ρ g) := (ρ g).continuous
    have hmem : v ∈ (ρ g) ⁻¹' (V_disc : Set H) := by
      refine (Submodule.topologicalClosure_minimal (s := irrSpan) (t := V_disc.comap (ρ g).toLinearMap) ?_ ?_) hv
      · intro w hw
        exact Submodule.le_topologicalClosure irrSpan (hirr_inv g w hw)
      · exact hdisc_closed.preimage hcont_g
    exact hmem
  have hcont_closed : IsClosed (V_cont : Set H) := Submodule.isClosed_orthogonal V_disc
  have hcusp_orth_closed : IsClosed (V_cuspᗮ : Set H) := Submodule.isClosed_orthogonal V_cusp
  have hres_closed : IsClosed (V_res : Set H) := hdisc_closed.inter hcusp_orth_closed
  have hcont_inv : ∀ g : G, ∀ v ∈ V_cont, ρ g v ∈ V_cont := orth_invariant ρ V_disc hdisc_inv
  have hres_inv : ∀ g : G, ∀ v ∈ V_res, ρ g v ∈ V_res := fun g v hv =>
    ⟨hdisc_inv g v hv.1, orth_invariant ρ V_cusp hcusp_inv g v hv.2⟩
  have horth_cr : ∀ u ∈ V_cusp, ∀ v ∈ V_res, inner ℂ u v = 0 := fun u hu v hv => hv.2 u hu
  have horth_cc : ∀ u ∈ V_cusp, ∀ w ∈ V_cont, inner ℂ u w = 0 :=
    fun u hu w hw => hw u (hcusp_le_disc hu)
  have horth_rc : ∀ v ∈ V_res, ∀ w ∈ V_cont, inner ℂ v w = 0 := fun v hv w hw => hw v hv.1
  have : CompleteSpace V_disc := hdisc_closed.completeSpace_coe
  have : CompleteSpace V_cusp := hcusp_closed.completeSpace_coe
  refine ⟨hres_closed, hcont_closed, hres_inv, hcont_inv, horth_cr, horth_cc, horth_rc, ?_, ?_⟩
  · intro f
    have hsplit_disc : ∃ u ∈ V_disc, ∃ w ∈ V_discᗮ, f = u + w := by
      have hsup : V_disc ⊔ V_discᗮ = ⊤ := V_disc.sup_orthogonal_of_hasOrthogonalProjection
      rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := f)) with ⟨u, hu, w, hw, heq⟩
      exact ⟨u, hu, w, hw, heq.symm⟩
    rcases hsplit_disc with ⟨f_disc, hf_disc_mem, f_cont, hf_cont_mem, hf_eq⟩
    have hsplit_cusp : ∃ u ∈ V_cusp, ∃ v ∈ V_cuspᗮ, f_disc = u + v := by
      have hsup : V_cusp ⊔ V_cuspᗮ = ⊤ := V_cusp.sup_orthogonal_of_hasOrthogonalProjection
      rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := f_disc)) with ⟨u, hu, v, hv, heq⟩
      exact ⟨u, hu, v, hv, heq.symm⟩
    rcases hsplit_cusp with ⟨f_cusp, hf_cusp_mem, f_res, hf_res_orth, hdisc_eq⟩
    have hf_res_disc : f_res ∈ V_disc := by
      have : f_res = f_disc - f_cusp := eq_sub_of_add_eq' hdisc_eq.symm
      rw [this]
      exact V_disc.sub_mem hf_disc_mem (hcusp_le_disc hf_cusp_mem)
    have hf_res_mem : f_res ∈ V_res := ⟨hf_res_disc, hf_res_orth⟩
    have hsum : f = f_cusp + f_res + f_cont := by
      rw [hf_eq, hdisc_eq]
    have hpyth_aux : ∀ (u v w : H),
        inner ℂ u v = 0 → inner ℂ u w = 0 → inner ℂ v w = 0 →
        ‖u + v + w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      intro u v w huv huw hvw
      have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv
      have huvw : inner ℂ (u + v) w = 0 := by
        rw [inner_add_left, huw, hvw, add_zero]
      have h2 : ‖(u + v) + w‖ ^ 2 = ‖u + v‖ ^ 2 + ‖w‖ ^ 2 := by
        simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u + v) w huvw
      rw [h2, h1]
    have hpyth : ‖f‖ ^ 2 = ‖f_cusp‖ ^ 2 + ‖f_res‖ ^ 2 + ‖f_cont‖ ^ 2 := by
      conv_lhs => rw [hsum]
      exact hpyth_aux f_cusp f_res f_cont
        (horth_cr _ hf_cusp_mem _ hf_res_mem)
        (horth_cc _ hf_cusp_mem _ hf_cont_mem)
        (horth_rc _ hf_res_mem _ hf_cont_mem)
    refine ⟨⟨⟨f_cusp, hf_cusp_mem⟩, ⟨f_res, hf_res_mem⟩, ⟨f_cont, hf_cont_mem⟩⟩, ⟨hsum, hpyth⟩, ?_⟩
    rintro ⟨u, v, w⟩ ⟨hsum', _⟩
    have hzero : ((u : H) - f_cusp) + ((v : H) - f_res) + ((w : H) - f_cont) = 0 := by
      have : (u : H) + (v : H) + (w : H) = f_cusp + f_res + f_cont := hsum'.symm.trans hsum
      calc ((u : H) - f_cusp) + ((v : H) - f_res) + ((w : H) - f_cont)
          = ((u : H) + (v : H) + (w : H)) - (f_cusp + f_res + f_cont) := by abel
        _ = 0 := sub_eq_zero.mpr this
    have du : (u : H) - f_cusp ∈ V_cusp := V_cusp.sub_mem u.2 hf_cusp_mem
    have dv : (v : H) - f_res ∈ V_res := V_res.sub_mem v.2 hf_res_mem
    have dw : (w : H) - f_cont ∈ V_cont := V_cont.sub_mem w.2 hf_cont_mem
    have hnorm0 : ‖((u : H) - f_cusp)‖ ^ 2 + ‖((v : H) - f_res)‖ ^ 2 + ‖((w : H) - f_cont)‖ ^ 2 = 0 := by
      rw [← hpyth_aux _ _ _ (horth_cr _ du _ dv) (horth_cc _ du _ dw) (horth_rc _ dv _ dw), hzero, norm_zero]
      norm_num
    have hu0 : (u : H) - f_cusp = 0 := by
      have : ‖(u : H) - f_cusp‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(u : H) - f_cusp‖, sq_nonneg ‖(v : H) - f_res‖,
                   sq_nonneg ‖(w : H) - f_cont‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hv0 : (v : H) - f_res = 0 := by
      have : ‖(v : H) - f_res‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(u : H) - f_cusp‖, sq_nonneg ‖(v : H) - f_res‖,
                   sq_nonneg ‖(w : H) - f_cont‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hw0 : (w : H) - f_cont = 0 := by
      have : ‖(w : H) - f_cont‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(u : H) - f_cusp‖, sq_nonneg ‖(v : H) - f_res‖,
                   sq_nonneg ‖(w : H) - f_cont‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    ext
    · exact sub_eq_zero.mp hu0
    · exact sub_eq_zero.mp hv0
    · exact sub_eq_zero.mp hw0
  · intro W hW_le hW_closed hW_inv hW_irr
    by_contra hne
    have hW_mem : W ∈ S := ⟨hW_closed, hW_inv, hne, hW_irr⟩
    have hW_disc : W ≤ V_disc :=
      (le_sSup hW_mem).trans (Submodule.le_topologicalClosure irrSpan)
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hinner : inner ℂ x x = 0 := hW_le hx x (hW_disc hx)
    exact inner_self_eq_zero.mp hinner
