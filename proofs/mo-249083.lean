import OMAStatements.S_mo_249083

/-!
# Frobenius invariants, coinvariants, and the naive H^2_ur obstruction (l != p)

Source: https://mathoverflow.net/questions/249083
Credit: @Kay0k1

Proof of the triviality of naive H^2_ur when cd_p(I) = 1, the exact 6-term snake-lemma sequence
for Frobenius invariants and coinvariants, and the eigenvalue criterion for unramified H^2
vanishing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H2G H2I _ _ _ res
    ext x
    simp [Subsingleton.elim (res x) 0]
  · intro R T V W _ _ _ _ _ _ _ i p φT φV φW hi hp hex hci hcp
    dsimp only
    set dT : T →ₗ[R] T := φT - LinearMap.id
    set dV : V →ₗ[R] V := φV - LinearMap.id
    set dW : W →ₗ[R] W := φW - LinearMap.id
    have hdci : ∀ t : T, dV (i t) = i (dT t) := by
      intro t
      simp only [dV, dT, LinearMap.sub_apply, LinearMap.id_apply, hci, map_sub]
    have hdcp : ∀ v : V, dW (p v) = p (dV v) := by
      intro v
      simp only [dW, dV, LinearMap.sub_apply, LinearMap.id_apply, hcp, map_sub]
    let i0 : LinearMap.ker dT →ₗ[R] LinearMap.ker dV :=
      { toFun := fun t => ⟨i t.1, by
          change dV (i t.1) = 0
          rw [hdci, t.2, map_zero]⟩
        map_add' := fun a b => Subtype.ext (map_add i a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul i r a.1) }
    let p0 : LinearMap.ker dV →ₗ[R] LinearMap.ker dW :=
      { toFun := fun v => ⟨p v.1, by
          change dW (p v.1) = 0
          rw [hdcp, v.2, map_zero]⟩
        map_add' := fun a b => Subtype.ext (map_add p a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul p r a.1) }
    let i1 : (T ⧸ LinearMap.range dT) →ₗ[R] (V ⧸ LinearMap.range dV) :=
      Submodule.liftQ (LinearMap.range dT)
        ((LinearMap.range dV).mkQ.comp i)
        (by
          rintro _ ⟨t, rfl⟩
          change Submodule.Quotient.mk (i (dT t)) = 0
          rw [Submodule.Quotient.mk_eq_zero, ← hdci]
          exact ⟨i t, rfl⟩)
    let p1 : (V ⧸ LinearMap.range dV) →ₗ[R] (W ⧸ LinearMap.range dW) :=
      Submodule.liftQ (LinearMap.range dV)
        ((LinearMap.range dW).mkQ.comp p)
        (by
          rintro _ ⟨v, rfl⟩
          change Submodule.Quotient.mk (p (dV v)) = 0
          rw [Submodule.Quotient.mk_eq_zero, ← hdcp]
          exact ⟨p v, rfl⟩)
    have hδ_ex : ∀ (w : LinearMap.ker dW), ∃ t : T, ∃ v : V, p v = w.1 ∧ i t = dV v := by
      intro w
      rcases hp w.1 with ⟨v, hv⟩
      have hpdv : p (dV v) = 0 := by rw [← hdcp, hv, w.2]
      rcases (hex (dV v)).mp hpdv with ⟨t, ht⟩
      exact ⟨t, v, hv, ht⟩
    let δfun : LinearMap.ker dW → (T ⧸ LinearMap.range dT) := fun w =>
      Submodule.Quotient.mk (Classical.choose (hδ_ex w))
    have hδ_spec : ∀ (w : LinearMap.ker dW) (v : V) (t : T),
        p v = w.1 → i t = dV v → δfun w = Submodule.Quotient.mk t := by
      intro w v t hv ht
      rcases Classical.choose_spec (hδ_ex w) with ⟨v', hv', ht'⟩
      have hdiff : p (v' - v) = 0 := by rw [map_sub, hv', hv, sub_self]
      rcases (hex (v' - v)).mp hdiff with ⟨s, hs⟩
      have hid : i (Classical.choose (hδ_ex w) - t) = i (dT s) := by
        rw [map_sub, ht', ht, ← map_sub, ← hs, hdci]
      have hsub : Classical.choose (hδ_ex w) - t = dT s := hi hid
      change Submodule.Quotient.mk (Classical.choose (hδ_ex w)) = Submodule.Quotient.mk t
      rw [Submodule.Quotient.eq]
      exact ⟨s, hsub.symm⟩
    let δ : LinearMap.ker dW →ₗ[R] (T ⧸ LinearMap.range dT) :=
      { toFun := δfun
        map_add' := fun w₁ w₂ => by
          rcases Classical.choose_spec (hδ_ex w₁) with ⟨v₁, hv₁, ht₁⟩
          rcases Classical.choose_spec (hδ_ex w₂) with ⟨v₂, hv₂, ht₂⟩
          have hv12 : p (v₁ + v₂) = (w₁ + w₂).1 := by
            change p (v₁ + v₂) = w₁.1 + w₂.1; rw [map_add, hv₁, hv₂]
          have ht12 : i (Classical.choose (hδ_ex w₁) + Classical.choose (hδ_ex w₂)) = dV (v₁ + v₂) := by
            rw [map_add, ht₁, ht₂, map_add]
          rw [hδ_spec (w₁ + w₂) (v₁ + v₂) _ hv12 ht12]
          rfl
        map_smul' := fun r w => by
          rcases Classical.choose_spec (hδ_ex w) with ⟨v, hv, ht⟩
          have hvr : p (r • v) = (r • w).1 := by
            change p (r • v) = r • w.1; rw [map_smul, hv]
          have htr : i (r • Classical.choose (hδ_ex w)) = dV (r • v) := by
            rw [map_smul, ht, map_smul]
          rw [hδ_spec (r • w) (r • v) _ hvr htr]
          rfl }
    refine ⟨i0, p0, δ, i1, p1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (hi (congrArg Subtype.val hab))
    · intro v
      constructor
      · intro hp0
        have hpv : p v.1 = 0 := congrArg Subtype.val hp0
        rcases (hex v.1).mp hpv with ⟨t, ht⟩
        have hdt : dT t = 0 := hi (by rw [← hdci, ht, v.2, map_zero])
        exact ⟨⟨t, hdt⟩, Subtype.ext ht⟩
      · rintro ⟨t, rfl⟩
        exact Subtype.ext ((hex (i t.1)).mpr ⟨t.1, rfl⟩)
    · intro w
      constructor
      · intro hδ0
        rcases Classical.choose_spec (hδ_ex w) with ⟨v, hv, ht⟩
        have hmk : (Submodule.Quotient.mk (Classical.choose (hδ_ex w)) : T ⧸ LinearMap.range dT) = 0 := hδ0
        rcases (Submodule.Quotient.mk_eq_zero _).mp hmk with ⟨s, hs⟩
        let v' : V := v - i s
        have hdv' : dV v' = 0 := by
          simp only [v', map_sub, hdci, hs, ht, sub_self]
        have hpv' : p v' = w.1 := by
          simp only [v', map_sub, hv, (hex (i s)).mpr ⟨s, rfl⟩, sub_zero]
        exact ⟨⟨v', hdv'⟩, Subtype.ext hpv'⟩
      · rintro ⟨v, rfl⟩
        change δfun (p0 v) = 0
        rw [hδ_spec (p0 v) v.1 0 rfl (by rw [map_zero, v.2])]
        rfl
    · intro x
      refine Submodule.Quotient.induction_on _ x fun t => ?_
      constructor
      · intro hi1
        have hmk : (Submodule.Quotient.mk (i t) : V ⧸ LinearMap.range dV) = 0 := hi1
        rcases (Submodule.Quotient.mk_eq_zero _).mp hmk with ⟨v, hv⟩
        have hdw : dW (p v) = 0 := by rw [hdcp, hv, (hex (i t)).mpr ⟨t, rfl⟩]
        refine ⟨⟨p v, hdw⟩, ?_⟩
        change δfun ⟨p v, hdw⟩ = Submodule.Quotient.mk t
        exact hδ_spec ⟨p v, hdw⟩ v t rfl hv.symm
      · rintro ⟨w, hw⟩
        rcases Classical.choose_spec (hδ_ex w) with ⟨v, hv, ht⟩
        have hsub : Submodule.Quotient.mk (Classical.choose (hδ_ex w)) = Submodule.Quotient.mk t := hw
        have hdiff : Classical.choose (hδ_ex w) - t ∈ LinearMap.range dT :=
          (Submodule.Quotient.eq _).mp hsub
        rcases hdiff with ⟨s, hs⟩
        change (Submodule.Quotient.mk (i t) : V ⧸ LinearMap.range dV) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨v - i s, ?_⟩
        have h1 : i (dT s) = i (Classical.choose (hδ_ex w)) - i t := by rw [hs, map_sub]
        have h2 : dV (v - i s) = i t := by
          rw [map_sub, hdci, h1, ht]; abel
        exact h2
    · intro y
      refine Submodule.Quotient.induction_on _ y fun v => ?_
      constructor
      · intro hp1
        have hmk : (Submodule.Quotient.mk (p v) : W ⧸ LinearMap.range dW) = 0 := hp1
        rcases (Submodule.Quotient.mk_eq_zero _).mp hmk with ⟨w, hw⟩
        rcases hp w with ⟨u, rfl⟩
        have hdiff : p (v - dV u) = 0 := by rw [map_sub, ← hdcp, hw, sub_self]
        rcases (hex (v - dV u)).mp hdiff with ⟨t, ht⟩
        refine ⟨Submodule.Quotient.mk t, ?_⟩
        change (Submodule.Quotient.mk (i t) : V ⧸ LinearMap.range dV) = Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq]
        refine ⟨-u, ?_⟩
        rw [map_neg, ht]; abel
      · rintro ⟨x, hx⟩
        rw [← hx]
        refine Submodule.Quotient.induction_on _ x fun t => ?_
        change (Submodule.Quotient.mk (p (i t)) : W ⧸ LinearMap.range dW) = 0
        rw [(hex (i t)).mpr ⟨t, rfl⟩]
        rfl
    · intro z
      refine Submodule.Quotient.induction_on _ z fun w => ?_
      rcases hp w with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  · intro k V _ _ _ _ q φ
    set T : V →ₗ[k] V := (q⁻¹ : kˣ) • φ - LinearMap.id
    set S : V →ₗ[k] V := φ - (q : k) • LinearMap.id
    have hTS : S = (q : k) • T := by
      ext v
      simp only [S, T, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, smul_sub,
        Units.smul_def, smul_smul, Units.mul_inv, one_smul]
    have hker_eq : LinearMap.ker T = LinearMap.ker S := by
      ext v
      simp only [LinearMap.mem_ker, hTS, LinearMap.smul_apply, smul_eq_zero,
        Units.ne_zero q, false_or]
    have hsub_iff : Subsingleton (V ⧸ LinearMap.range T) ↔ LinearMap.range T = ⊤ :=
      Submodule.Quotient.subsingleton_iff
    rw [hsub_iff, ← hker_eq]
    constructor
    · intro hsurj
      have hfin := LinearMap.finrank_range_add_finrank_ker T
      rw [hsurj, finrank_top] at hfin
      have hk0 : Module.finrank k (LinearMap.ker T) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hk0
    · intro hker0
      have hfin := LinearMap.finrank_range_add_finrank_ker T
      rw [hker0, finrank_bot, add_zero] at hfin
      exact Submodule.eq_top_of_finrank_eq hfin
