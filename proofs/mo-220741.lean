import OMAStatements.S_mo_220741

open OMA.S_mo_220741

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_220741.main := by
  intro E H E' H' M Γ _ _ _ I _ _ _ I' _ _ _ _ _ _ _ S hS
  have : IsTopologicalGroup Γ := topologicalGroup_of_lieGroup I' ∞
  have key : SmoothSections I I' S → LocallyProduct I I' S := by
    intro h p x₀ y₀
    obtain ⟨A, σ, hxA, hA, hσ, hσS⟩ := h x₀
    obtain ⟨B, τ, hyB, hB, hτ, hτS⟩ := h y₀
    obtain ⟨a, ha⟩ := hS.trans p x₀
    obtain ⟨b, hb⟩ := hS.trans p y₀
    refine ⟨A, B, fun x => σ x * a, fun y => τ y * b, hA, hB, hxA, hyB,
      hσ.mul contMDiffOn_const, hτ.mul contMDiffOn_const, fun x hx y hy g => ?_⟩
    have h1 : (p, σ x * a, x) ∈ S := hS.mul _ _ _ _ _ ha (hσS x hx)
    have h2 : (p, τ y * b, y) ∈ S := hS.mul _ _ _ _ _ hb (hτS y hy)
    constructor
    · intro hg
      have := hS.mul _ _ _ _ _ (hS.mul _ _ _ _ _ h1 hg) (hS.inv _ _ _ h2)
      show (p, (τ y * b)⁻¹ * g * (σ x * a), p) ∈ S
      rwa [mul_assoc]
    · intro hg
      have hg : (p, (τ y * b)⁻¹ * g * (σ x * a), p) ∈ S := hg
      have := hS.mul _ _ _ _ _ (hS.mul _ _ _ _ _ (hS.inv _ _ _ h1) hg) h2
      have e : τ y * b * ((τ y * b)⁻¹ * g * (σ x * a) * (σ x * a)⁻¹) = g := by group
      rwa [e] at this
  refine ⟨⟨key, ?_⟩, ?_, ?_⟩
  · intro h p
    obtain ⟨A, B, α, β, hA, hB, hpA, hpB, hα, hβ, hiff⟩ := h p p p
    refine ⟨B, fun x => β x * (α p)⁻¹, hpB, hB, hβ.mul contMDiffOn_const, fun x hx => ?_⟩
    rw [hiff p hpA x hx]
    have e : (β x)⁻¹ * (β x * (α p)⁻¹) * α p = 1 := by group
    rw [e]
    exact hS.one p
  · rintro p A B σ τ ⟨hA, hσ, hσS⟩ ⟨hB, hτ, hτS⟩
    refine ⟨(hτ.mono Set.inter_subset_right).inv.mul (hσ.mono Set.inter_subset_left), ?_⟩
    rintro x ⟨hx, hx'⟩
    exact hS.mul _ _ _ _ _ (hσS x hx) (hS.inv _ _ _ (hτS x hx'))
  · intro h p
    constructor
    · intro hc
      exact hc.preimage (f := fun g : Γ => (p, g, p)) (by fun_prop)
    · intro hc
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨x₀, g₀, y₀⟩ hz
      obtain ⟨A, B, α, β, hA, hB, hxA, hyB, hα, hβ, hiff⟩ := key h p x₀ y₀
      have hO : IsOpen (A ×ˢ (Set.univ : Set Γ) ×ˢ B) := hA.prod (isOpen_univ.prod hB)
      have hφ : ContinuousOn (fun z : M × Γ × M => (β z.2.2)⁻¹ * z.2.1 * α z.1)
          (A ×ˢ (Set.univ : Set Γ) ×ˢ B) := by
        have h1 : ContinuousOn (fun z : M × Γ × M => α z.1) (A ×ˢ (Set.univ : Set Γ) ×ˢ B) :=
          hα.continuousOn.comp continuous_fst.continuousOn fun z hz => hz.1
        have h2 : ContinuousOn (fun z : M × Γ × M => β z.2.2) (A ×ˢ (Set.univ : Set Γ) ×ˢ B) :=
          hβ.continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn fun z hz => hz.2.2
        exact (h2.inv.mul (continuous_fst.comp continuous_snd).continuousOn).mul h1
      have hopen := hφ.isOpen_inter_preimage hO hc.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨hxA, trivial, hyB⟩, ?_⟩) ?_
      · exact fun h' => hz ((hiff x₀ hxA y₀ hyB g₀).2 h')
      · rintro ⟨x, g, y⟩ ⟨⟨hx, -, hy⟩, hg⟩ hmem
        exact hg ((hiff x hx y hy g).1 hmem)
