import OMAStatements.S_mo_419187

open OMA.S_mo_419187

namespace OMA.P_mo_419187

theorem pzc {B : Type} [Group B] (a : B) (l : ℤ) : (a ^ l) ^ 2 = (a ^ 2) ^ l := by
  rw [← zpow_natCast (a ^ l) 2, ← zpow_mul, ← zpow_natCast a 2, ← zpow_mul, mul_comm]

theorem cz {B : Type} [Group B] (a b : B) (i : ℤ) : (a⁻¹ * b * a) ^ i = a⁻¹ * b ^ i * a := by
  have h := conj_zpow (i := i) (a := a⁻¹) (b := b)
  rw [inv_inv] at h
  exact h

theorem conj_mem_of_gens {B : Type} [Group B] (S : Set B) (g : B)
    (hg : ∀ a ∈ S, g * a * g⁻¹ ∈ Subgroup.closure S) :
    ∀ a ∈ Subgroup.closure S, g * a * g⁻¹ ∈ Subgroup.closure S := by
  have h : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    intro a ha
    show g * a * g⁻¹ ∈ Subgroup.closure S
    exact hg a ha
  intro a ha
  exact h ha

theorem partA {B : Type} [Group B] (s₁ s₂ f : B) (l : ℤ) (Phi : B →* B)
    (hb : s₁ * s₂ * s₁ = s₂ * s₁ * s₂) (hc : (s₁ * s₂) ^ 3 = 1)
    (h₁ : Phi s₁ = s₁ ^ l) (h₂ : Phi s₂ = f⁻¹ * s₂ ^ l * f) :
    (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₂⁻¹ * s₁ ^ 2 * s₂ ∧
      InertiaConj Phi l (s₁ ^ 2) 1 ∧
      InertiaConj Phi l (s₂ ^ 2) f⁻¹ ∧
      InertiaConj Phi l (s₁ ^ 2 * s₂ ^ 2)⁻¹ (f⁻¹ * s₂ ^ (-l) * f * s₂) ∧
      (Odd l → f ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) →
        f⁻¹ * s₂ ^ (-l) * f * s₂ ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B)) := by
  have e3 : (s₁ * s₂) ^ 3 = s₁ * s₂ * (s₁ * s₂) * (s₁ * s₂) := by
    rw [pow_succ, pow_two]
  have key : (s₁ ^ 2 * s₂) * (s₁ ^ 2 * s₂) = 1 := by
    calc (s₁ ^ 2 * s₂) * (s₁ ^ 2 * s₂) = s₁ * (s₁ * s₂ * s₁) * s₁ * s₂ := by
          simp only [pow_two, mul_assoc]
      _ = s₁ * (s₂ * s₁ * s₂) * s₁ * s₂ := by rw [hb]
      _ = s₁ * s₂ * (s₁ * s₂) * (s₁ * s₂) := by simp only [mul_assoc]
      _ = 1 := by rw [← e3, hc]
  have k2 : s₁ ^ 2 * s₂ = (s₁ ^ 2 * s₂)⁻¹ := eq_inv_of_mul_eq_one_left key
  have hz : (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₂⁻¹ * s₁ ^ 2 * s₂ := by
    calc (s₁ ^ 2 * s₂ ^ 2)⁻¹ = s₂⁻¹ * (s₁ ^ 2 * s₂)⁻¹ := by
          simp only [pow_two, mul_inv_rev, mul_assoc]
      _ = s₂⁻¹ * (s₁ ^ 2 * s₂) := congrArg (fun w => s₂⁻¹ * w) k2.symm
      _ = s₂⁻¹ * s₁ ^ 2 * s₂ := by simp only [mul_assoc]
  have hx : Phi (s₁ ^ 2) = (s₁ ^ 2) ^ l := by
    rw [map_pow, h₁, pzc]
  have hy : Phi (s₂ ^ 2) = f⁻¹ * (s₂ ^ 2) ^ l * f := by
    rw [map_pow, h₂, ← pzc s₂ l, pow_two, pow_two]
    generalize s₂ ^ l = t
    group
  have hzc : Phi (s₁ ^ 2 * s₂ ^ 2)⁻¹ = (f⁻¹ * s₂ ^ (-l) * f * s₂) * ((s₁ ^ 2 * s₂ ^ 2)⁻¹) ^ l *
      (f⁻¹ * s₂ ^ (-l) * f * s₂)⁻¹ := by
    rw [hz, map_mul, map_mul, map_inv, hx, h₂, cz, zpow_neg]
    generalize s₂ ^ l = t
    generalize (s₁ ^ 2) ^ l = u
    group
  refine ⟨hz, ?_, ?_, hzc, ?_⟩
  · show Phi (s₁ ^ 2) = 1 * (s₁ ^ 2) ^ l * 1⁻¹
    rw [hx]
    simp
  · show Phi (s₂ ^ 2) = f⁻¹ * (s₂ ^ 2) ^ l * f⁻¹⁻¹
    rw [hy, inv_inv]
  · intro hodd hf
    have hxP : s₁ ^ 2 ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hyP : s₂ ^ 2 ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hzP : s₂⁻¹ * s₁ ^ 2 * s₂ ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) := by
      rw [← hz]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hxP hyP)
    -- conjugation by s₂ and by its inverse preserve the subgroup
    have cplus := conj_mem_of_gens ({s₁ ^ 2, s₂ ^ 2} : Set B) s₂ (by
      intro a ha
      rcases ha with rfl | ha
      · have e : s₂ * s₁ ^ 2 * s₂⁻¹ = s₂ ^ 2 * (s₂⁻¹ * s₁ ^ 2 * s₂) * (s₂ ^ 2)⁻¹ := by
          simp only [pow_two]
          group
        rw [e]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hyP hzP) (Subgroup.inv_mem _ hyP)
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        have e : s₂ * s₂ ^ 2 * s₂⁻¹ = s₂ ^ 2 := by
          simp only [pow_two]
          group
        rw [e]
        exact hyP)
    have cminus := conj_mem_of_gens ({s₁ ^ 2, s₂ ^ 2} : Set B) s₂⁻¹ (by
      intro a ha
      rcases ha with rfl | ha
      · rw [inv_inv]
        exact hzP
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        have e : s₂⁻¹ * s₂ ^ 2 * s₂⁻¹⁻¹ = s₂ ^ 2 := by
          simp only [pow_two]
          group
        rw [e]
        exact hyP)
    have hN : s₂ ∈ Subgroup.normalizer (Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) : Set B) := by
      rw [Subgroup.mem_normalizer_iff]
      intro a
      constructor
      · exact cplus a
      · intro ha
        have h := cminus _ ha
        have e : s₂⁻¹ * (s₂ * a * s₂⁻¹) * s₂⁻¹⁻¹ = a := by group
        rw [e] at h
        exact h
    have hk : s₂ ^ (-l) ∈ Subgroup.normalizer (Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) : Set B) :=
      Subgroup.zpow_mem _ hN _
    have hconj : s₂ ^ (-l) * f * (s₂ ^ (-l))⁻¹ ∈ Subgroup.closure ({s₁ ^ 2, s₂ ^ 2} : Set B) :=
      (Subgroup.mem_normalizer_iff.mp hk f).mp hf
    obtain ⟨m, hm⟩ := hodd
    have e1 : s₂ ^ (-l) * s₂ = (s₂ ^ 2) ^ (-m) := by
      calc s₂ ^ (-l) * s₂ = s₂ ^ (-l) * s₂ ^ (1 : ℤ) := by rw [zpow_one]
        _ = s₂ ^ (-l + 1) := (zpow_add s₂ (-l) 1).symm
        _ = s₂ ^ (((2 : ℕ) : ℤ) * (-m)) := by
            congr 1
            rw [hm]
            push_cast
            ring
        _ = (s₂ ^ ((2 : ℕ) : ℤ)) ^ (-m) := zpow_mul s₂ _ _
        _ = (s₂ ^ 2) ^ (-m) := by rw [zpow_natCast]
    have e2 : f⁻¹ * s₂ ^ (-l) * f * s₂ =
        f⁻¹ * (s₂ ^ (-l) * f * (s₂ ^ (-l))⁻¹) * (s₂ ^ (-l) * s₂) := by
      generalize s₂ ^ (-l) = t
      group
    rw [e2]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hf) hconj) ?_
    rw [e1]
    exact Subgroup.zpow_mem _ hyP _

theorem partB {G : Type} [Group G] (phi : G →* G) (l : ℤ) (a g : G)
    (h : InertiaConj phi l a g) (c : G) (hc : Commute c a) :
    Commute (g⁻¹ * phi c * g) (a ^ l) := by
  have h' : phi a = g * a ^ l * g⁻¹ := h
  have h2 : phi c * (g * a ^ l * g⁻¹) = g * a ^ l * g⁻¹ * phi c := by
    rw [← h', ← map_mul, ← map_mul, hc.eq]
  show g⁻¹ * phi c * g * a ^ l = a ^ l * (g⁻¹ * phi c * g)
  generalize a ^ l = u at h2 ⊢
  generalize phi c = d at h2 ⊢
  calc g⁻¹ * d * g * u = g⁻¹ * (d * (g * u * g⁻¹)) * g := by group
    _ = g⁻¹ * (g * u * g⁻¹ * d) * g := by rw [h2]
    _ = u * (g⁻¹ * d * g) := by group

theorem partC {G : Type} [Group G] (phi psi : G →* G) (l m : ℤ) (a g k : G)
    (h : InertiaConj phi l a g) (h' : InertiaConj psi m a k) :
    InertiaConj (phi.comp psi) (l * m) a (phi k * g) := by
  have e1 : phi a = g * a ^ l * g⁻¹ := h
  have e2 : psi a = k * a ^ m * k⁻¹ := h'
  show (phi.comp psi) a = phi k * g * a ^ (l * m) * (phi k * g)⁻¹
  rw [MonoidHom.comp_apply, e2, map_mul, map_mul, map_inv, map_zpow, e1, conj_zpow, ← zpow_mul]
  generalize a ^ (l * m) = u
  generalize phi k = d
  group

end OMA.P_mo_419187

open OMA.P_mo_419187

theorem OMA.solution : type_of% @OMA.S_mo_419187.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ s₁ s₂ f l Phi hb hc h₁ h₂
    exact partA s₁ s₂ f l Phi hb hc h₁ h₂
  · intro G _ phi l a g h c hc
    exact partB phi l a g h c hc
  · intro G _ phi psi l m a g k h h'
    exact partC phi psi l m a g k h h'
