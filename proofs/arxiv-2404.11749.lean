import OMAStatements.S_arxiv_2404_11749
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2404_11749
open TensorProduct

variable {n : ℕ} {Chat : Fin (n + 1) → Fin (n + 1) → ℤ} {d : Fin (n + 1) → ℕ} {q : ℂˣ}

theorem comps {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
    (hN : ∀ u, ∀ v ∈ N, ρ u v ∈ N) (s : Finset (Fin n → ℂˣ)) :
    ∀ f : (Fin n → ℂˣ) → V, (∀ ω ∈ s, f ω ∈ weightSpace ρ ω) → ∑ ω ∈ s, f ω ∈ N →
      ∀ ω ∈ s, f ω ∈ N := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro f hf hs ω0 h0
    rcases s.eq_singleton_or_nontrivial h0 with rfl | h
    · simpa using hs
    obtain ⟨ω1, h1, hne⟩ := h.exists_ne ω0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine (N.smul_mem_iff ?_).1 (ih _ (Finset.erase_ssubset h1) (fun ω => ((ω i : ℂ) - ω1 i) • f ω)
      (fun ω hω => Submodule.smul_mem _ _ (hf ω (Finset.mem_of_mem_erase hω))) ?_ ω0
      (Finset.mem_erase.2 ⟨hne.symm, h0⟩))
    · exact sub_ne_zero.2 fun e => hi (Units.ext e).symm
    rw [Finset.sum_erase s (by simp)]
    convert N.sub_mem (hN (kGen Chat d q i) _ hs) (N.smul_mem (ω1 i : ℂ) hs) using 1
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω hω => by rw [hf ω hω i, sub_smul]

theorem indep {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) : iSupIndep (weightSpace ρ) :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s f hf h0 ω hω => by
    simpa using comps ρ ⊥ (by simp) s f hf (by simpa using h0) ω hω

theorem intl {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) :
    DirectSum.IsInternal (weightSpace ρ) ↔ iSup (weightSpace ρ) = ⊤ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).trans (and_iff_right (indep ρ))

theorem wt_add (x y : Fin n → ℤ) : wtOfP d q (x + y) = wtOfP d q x * wtOfP d q y := by
  funext i; simp [wtOfP, zpow_add]

end OMA_H_S

open OMA.S_arxiv_2404_11749 OMA_H_S TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11749.main := by
  classical
  intro n C Chat d q w hd hq hC
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hk
    have h1 : weightSpace ρ 1 = ⊤ := top_unique fun v _ i => by simp [hk]
    refine ⟨(intl ρ).2 (top_unique (h1 ▸ le_iSup _ 1)), fun ω => inferInstance,
      {(wtOfP d q (w (negRootCombo C 0)))⁻¹}, fun ω hω => ⟨_, Finset.mem_singleton_self _, 0, ?_⟩⟩
    rw [inv_mul_cancel]
    by_contra hne
    exact hω (Disjoint.eq_bot_of_le ((indep ρ).pairwiseDisjoint hne) (h1 ▸ le_top))
  · intro V _ _ ρ ⟨hint, hfin, A, hA⟩ N hN
    have htop := (intl ρ).1 hint
    have hw : ∀ ω, weightSpace (subAction ρ N hN) ω = (weightSpace ρ ω).comap N.subtype := by
      intro ω
      ext v
      exact forall_congr' fun i => Subtype.ext_iff
    have hle : ∀ ω, (weightSpace ρ ω).map N.mkQ ≤ weightSpace (quotAction ρ N hN) ω := by
      rintro ω x ⟨v, hv, rfl⟩ i
      change Submodule.Quotient.mk (ρ (kGen Chat d q i) v) = _
      rw [hv i]; rfl
    have hp : ⨆ ω, (weightSpace ρ ω).map N.mkQ = ⊤ := by
      rw [← Submodule.map_iSup, htop, Submodule.map_top, Submodule.range_mkQ]
    have heq := ((indep (quotAction ρ N hN)).le_iff_eq_of_iSup_eq_top hp).1 hle
    refine ⟨⟨(intl _).2 ?_, fun ω => ?_, A, fun ω hω => hA ω fun h => hω (by simp [hw, h])⟩,
      (intl _).2 (heq ▸ hp), fun ω => ?_, A, fun ω hω => hA ω fun h => hω (by rw [← heq]; simp [h])⟩
    · apply Submodule.map_injective_of_injective N.injective_subtype
      rw [Submodule.map_iSup, Submodule.map_subtype_top]
      simp only [hw, Submodule.map_comap_subtype]
      refine le_antisymm (iSup_le fun _ => inf_le_left) fun v hv => ?_
      obtain ⟨f, hf, rfl⟩ :=
        (Submodule.mem_iSup_iff_exists_finsupp (weightSpace ρ) v).1 (htop ▸ Submodule.mem_top)
      exact Submodule.sum_mem _ fun ω h => Submodule.mem_iSup_of_mem ω
        ⟨comps ρ N hN f.support f (fun ω _ => hf ω) hv ω h, hf ω⟩
    · have := hfin ω
      exact Module.Finite.of_injective ((N.subtype.domRestrict _).codRestrict (weightSpace ρ ω) fun v => (hw ω).le v.2)
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : weightSpace ρ ω => (z : V)) h))
    · rw [← heq]
      have := hfin ω
      exact Module.Finite.map _ _
  · intro V W _ _ _ _ ρV ρW ρT ⟨hiV, hfV, A, hA⟩ ⟨hiW, hfW, B, hB⟩ hk
    let p := fun x : (Fin n → ℂˣ) × (Fin n → ℂˣ) =>
      Submodule.map₂ (TensorProduct.mk ℂ V W) (weightSpace ρV x.1) (weightSpace ρW x.2)
    let r := fun ω => ⨆ x : {x : (Fin n → ℂˣ) × (Fin n → ℂˣ) // x.1 * x.2 = ω}, p x.1
    have hle : ∀ ω, r ω ≤ weightSpace ρT ω := fun ω => iSup_le fun ⟨x, hx⟩ =>
      Submodule.map₂_le.2 fun a ha b hb i => by
        simp only [TensorProduct.mk_apply, hk, TensorProduct.map_tmul]
        rw [ha i, hb i, TensorProduct.smul_tmul_smul]
        simp [← hx]
    have hr : iSup r = ⊤ := by
      rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← (intl ρV).1 hiV, ← (intl ρW).1 hiW,
        Submodule.map₂_iSup_left]
      exact iSup_le fun ω1 => (Submodule.map₂_iSup_right ..).trans_le (iSup_le fun ω2 =>
        le_iSup_of_le (ω1 * ω2) (le_iSup_of_le ⟨(ω1, ω2), rfl⟩ le_rfl))
    have heq := ((indep ρT).le_iff_eq_of_iSup_eq_top hr).1 hle
    have pne : ∀ x, p x ≠ ⊥ → weightSpace ρV x.1 ≠ ⊥ ∧ weightSpace ρW x.2 ≠ ⊥ := fun x hx =>
      ⟨fun h => hx (by simp [p, h]), fun h => hx (by simp [p, h])⟩
    have wtinj : Function.Injective (wtOfP d q) := fun x y h => funext fun i =>
      injective_zpow_iff_not_isOfFinOrder.2 (fun h' => by
        obtain ⟨m, hm, e⟩ := (h'.of_pow (hd _).ne').exists_pow_eq_one
        exact hq m hm (by rw [← Units.val_pow_eq_pow_val, e, Units.val_one])) (congrFun h i)
    have ninj : Function.Injective (negRootCombo C) := fun c c' h => funext fun j =>
      Nat.cast_inj.1 (congrFun (@hC (fun j => c j) (fun j => c' j)
        (funext fun i => by simpa only [negRootCombo, neg_inj, mul_comm] using congrFun h i)) j)
    have prodwt : ∀ (a b : Fin n → ℂˣ) (c c' : Fin n → ℕ),
        a * wtOfP d q (w (negRootCombo C c)) * (b * wtOfP d q (w (negRootCombo C c')))
          = a * b * wtOfP d q (w (negRootCombo C (c + c'))) := fun a b c c' => by
      rw [show negRootCombo C (c + c') = negRootCombo C c + negRootCombo C c' from funext fun i => by
        simp [negRootCombo, add_mul, Finset.sum_add_distrib, add_comm], map_add, wt_add,
        mul_mul_mul_comm]
    refine ⟨(intl ρT).2 (heq ▸ hr), fun ω => ?_, (A ×ˢ B).image (fun y => y.1 * y.2), fun ω hω => ?_⟩
    · have : ∀ x, Module.Finite ℂ (p x) := fun x => Module.Finite.iff_fg.2
        ((Module.Finite.iff_fg.1 (hfV x.1)).map₂ _ (Module.Finite.iff_fg.1 (hfW x.2)))
      have fin : Set.Finite {x : (Fin n → ℂˣ) × (Fin n → ℂˣ) |
          x.1 * x.2 = ω ∧ weightSpace ρV x.1 ≠ ⊥ ∧ weightSpace ρW x.2 ≠ ⊥} := by
        refine (A.finite_toSet.biUnion fun a _ => B.finite_toSet.biUnion fun b _ =>
          (((Set.subsingleton_singleton (a := ω)).preimage ((mul_right_injective (a * b)).comp
            (wtinj.comp (w.injective.comp ninj)))).finite.biUnion fun e _ => Set.finite_Iic (e, e)).image
              fun y => (a * wtOfP d q (w (negRootCombo C y.1)), b * wtOfP d q (w (negRootCombo C y.2)))).subset ?_
        rintro ⟨x1, x2⟩ ⟨h, h1, h2⟩
        obtain ⟨a, ha, c, rfl⟩ := hA x1 h1
        obtain ⟨b, hb, c', rfl⟩ := hB x2 h2
        exact Set.mem_biUnion ha (Set.mem_biUnion hb ⟨(c, c'), Set.mem_biUnion (x := c + c')
          ((prodwt a b c c').symm.trans h) ⟨fun i => Nat.le_add_right _ _, fun i => Nat.le_add_left _ _⟩, rfl⟩)
      rw [← heq]
      refine Submodule.finiteDimensional_of_le (S₂ := ⨆ x : fin.toFinset, p x) (iSup_le fun ⟨x, hx⟩ => ?_)
      by_cases h : p x = ⊥
      · simp [h]
      · exact le_iSup_of_le ⟨x, fin.mem_toFinset.2 ⟨hx, pne x h⟩⟩ le_rfl
    · rw [← heq] at hω
      obtain ⟨⟨x, hx⟩, h⟩ := not_forall.1 (mt iSup_eq_bot.2 hω)
      obtain ⟨h1, h2⟩ := pne x h
      obtain ⟨a, ha, c, hc⟩ := hA x.1 h1
      obtain ⟨b, hb, c', hc'⟩ := hB x.2 h2
      exact ⟨a * b, Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, c + c', by
        rw [← prodwt, ← hc, ← hc', hx]⟩
