import OMAStatements.S_mo_220516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220516.main := by
  intro K _
  dsimp only
  let T₁ : Module.End K (K × K) :=
    { toFun := fun p ↦ (0, p.1)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let T₂ : Module.End K (K × K) := 0
  let Inv1 := fun T : Module.End K (K × K) ↦
    {W : Submodule K (K × K) // Module.finrank K W = 1 ∧ ∀ x ∈ W, T x ∈ W}
  have hmk : ∀ (v : K × K), v ≠ 0 → Module.finrank K (Submodule.span K {v}) = 1 :=
    fun v hv ↦ finrank_span_singleton hv
  let e1 : K × K := (1, 0)
  let e2 : K × K := (0, 1)
  let e3 : K × K := (1, 1)
  have he1 : e1 ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have he2 : e2 ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  have he3 : e3 ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  let L0 : Inv1 T₁ := ⟨Submodule.span K {e2}, hmk e2 he2, fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have : T₁ (c • e2) = 0 := by ext <;> simp [T₁, e2]
    rw [this]; exact Submodule.zero_mem _⟩
  have huniq : ∀ W : Inv1 T₁, W = L0 := fun ⟨W, hdim, hinv⟩ ↦ by
    apply Subtype.ext
    have hle : W ≤ Submodule.span K {e2} := by
      intro ⟨a, b⟩ hab
      have hT : (0, a) ∈ W := hinv (a, b) hab
      by_cases ha : a = 0
      · subst ha
        exact Submodule.mem_span_singleton.mpr ⟨b, by ext <;> simp [e2]⟩
      · exfalso
        have hli : LinearIndependent K ![((a, b) : K × K), ((0, a) : K × K)] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h1 := congrArg Prod.fst hc
          have h2 := congrArg Prod.snd hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            mul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
          have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right ha
          rw [hc0, zero_mul, zero_add] at h2
          have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right ha
          intro i; fin_cases i <;> assumption
        have hspan_le : Submodule.span K (Set.range ![((a, b) : K × K), ((0, a) : K × K)]) ≤ W := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> assumption
        have h2le : 2 ≤ Module.finrank K W := by
          have := Submodule.finrank_mono hspan_le
          rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
        omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hmk e2 he2])
  have hsub : Subsingleton (Inv1 T₁) := ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
  let W1 : Inv1 T₂ := ⟨Submodule.span K {e1}, hmk e1 he1, fun _ _ ↦ Submodule.zero_mem _⟩
  let W2 : Inv1 T₂ := ⟨Submodule.span K {e2}, hmk e2 he2, fun _ _ ↦ Submodule.zero_mem _⟩
  let W3 : Inv1 T₂ := ⟨Submodule.span K {e3}, hmk e3 he3, fun _ _ ↦ Submodule.zero_mem _⟩
  have h12 : W1 ≠ W2 := fun h ↦ by
    have hm : e1 ∈ W1.1 := Submodule.subset_span (Set.mem_singleton _)
    rw [h] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hf := congrArg Prod.fst hc; simp [e1, e2] at hf
  have h13 : W1 ≠ W3 := fun h ↦ by
    have hm : e1 ∈ W1.1 := Submodule.subset_span (Set.mem_singleton _)
    rw [h] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
    simp [e1, e3] at h1 h2; exact one_ne_zero (h1.symm.trans h2)
  have h23 : W2 ≠ W3 := fun h ↦ by
    have hm : e2 ∈ W2.1 := Submodule.subset_span (Set.mem_singleton _)
    rw [h] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
    simp [e2, e3] at h1 h2; exact one_ne_zero (h2.symm.trans h1)
  have hempty : IsEmpty (Inv1 T₁ ≃ Inv1 T₂) := ⟨fun e ↦ by
    have heq : e.symm W1 = e.symm W2 := hsub.elim _ _
    exact h12 (e.symm.injective heq)⟩
  exact ⟨⟨L0⟩, hsub, ⟨W1, W2, W3, h12, h13, h23⟩, hempty⟩
