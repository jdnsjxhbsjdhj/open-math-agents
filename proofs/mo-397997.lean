import OMAStatements.S_mo_397997
import Mathlib
-- ID: mo-397997
-- UTC: 2026-12-25T07:59:46.138Z
-- SHA: b00fed7bc98ae7fb4f5f964524c1b400d64e9ca2
-- Model: GPT-6
open scoped unitInterval
open OMA.S_mo_397997 MulAction
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_397997.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ x a b H ha hb he
    let p : Path x x := ⟨⟨fun s => H (s,0), by fun_prop⟩, (ha 0).trans a.source, (hb 0).trans b.source⟩
    have e : (a.trans p).Homotopic (p.trans b) := by
      let u : Path ((0,0) : I × I) (1,1) := .prod (.trans (.refl _) .id) (.trans .id (.refl _))
      let v : Path ((0,0) : I × I) (1,1) := .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
      let F : u.Homotopy v :=
        Path.Homotopic.prodHomotopy (.trans (.reflTrans _) (.symm <| .transRefl _))
          (.trans (.transRefl _) (.symm <| .reflTrans _))
      refine ⟨((F.map H).pathCast ((ha 0).trans a.source).symm ((hb 1).trans b.target).symm).cast ?_ ?_⟩
      all_goals
        ext t
        simp [u,v,p,Path.trans_apply]
        split <;> simp [ha,hb,← he]
    have eq : loopClass p * loopClass a = loopClass b * loopClass p :=
      Path.Homotopic.Quotient.eq.mpr e
    exact ⟨(loopClass p)⁻¹, by rw [inv_inv, mul_assoc, ← eq, inv_mul_cancel_left]⟩
  · intro G _ K _ h
    let X := G ⧸ K
    let f := MulAction.toPermHom G X
    let P := f.range
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype X := Fintype.ofFinite _
    letI : IsPretransitive P X := ⟨fun a b => by
      obtain ⟨g,hg⟩ := exists_smul_eq G a b
      exact ⟨⟨f g,g,rfl⟩,hg⟩⟩
    letI := (pretransitive_iff_subsingleton_quotient P X).mp inferInstance
    letI : Fintype (orbitRel.Quotient P X) := Fintype.ofFinite _
    letI (g : P) : Fintype (fixedBy X g) := Fintype.ofFinite _
    have pos (g : P) : 1 ≤ Fintype.card (fixedBy X g) := by
      obtain ⟨_,x,rfl⟩ := g
      obtain ⟨y,hy⟩ := h x
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨(↑(y⁻¹) : G ⧸ K), ?_⟩⟩
      change ((↑(x * y⁻¹) : G ⧸ K)) = ↑(y⁻¹)
      symm
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using hy
    have sum := sum_card_fixedBy_eq_card_orbits_mul_card_group P X
    rw [Fintype.card_eq_one_iff.mpr ⟨default, fun _ => Subsingleton.elim _ _⟩, one_mul] at sum
    have small : Subsingleton X := by
      by_contra hn
      letI := not_subsingleton_iff_nontrivial.mp hn
      have lt : 1 < Fintype.card (fixedBy X (1 : P)) := by
        exact lt_of_lt_of_le Fintype.one_lt_card (Fintype.card_le_of_injective (fun x : X => (⟨x,one_smul P x⟩ : fixedBy X (1 : P))) (fun _ _ h => congrArg Subtype.val h))
      have := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => pos g) ⟨1,Finset.mem_univ _,lt⟩
      rw [sum] at this
      simp at this
    apply top_unique
    intro x _
    simpa using (QuotientGroup.eq.mp (Subsingleton.elim (↑(1:G) : G ⧸ K) ↑x))
  · intro G _ H K h
    have le (n : K.Normal) : H ≤ K := by
      intro x hx
      obtain ⟨g,hg⟩ := h x hx
      simpa [mul_assoc] using n.conj_mem _ hg g⁻¹
    refine ⟨fun e => bot_unique (e ▸ le (by rw [e]; infer_instance)), le, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg⟩ := h x hx
    exact ⟨_,hg,by simp [mul_comm,mul_left_comm,mul_assoc]⟩
  · let a := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
    let b := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3
    let c := Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2
    let H : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = a ∨ x = b ∨ x = c}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;> decide +kernel
        inv_mem' := by
          rintro x (rfl|rfl|rfl|rfl) <;> decide +kernel }
    let K : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = a}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl|rfl) (rfl|rfl) <;> decide +kernel
        inv_mem' := by
          rintro x (rfl|rfl) <;> decide +kernel }
    refine ⟨H,K,?_,?_⟩
    · rintro x (rfl|rfl|rfl|rfl)
      · exact ⟨1,by simp⟩
      · exact ⟨1,by simpa using (show a ∈ K from Or.inr rfl)⟩
      · exact ⟨Equiv.swap 1 2,Or.inr (by decide +kernel)⟩
      · exact ⟨Equiv.swap 1 3,Or.inr (by decide +kernel)⟩
    · intro g h
      have aux (x) (hx : x ∈ H) (ne : x ≠ 1) : g * x * g⁻¹ = a := by
        rcases h x hx with e|e
        · apply (ne _).elim
          simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) e
        · exact e
      have e := (aux a (Or.inr (Or.inl rfl)) (by decide +kernel)).trans
        (aux b (Or.inr (Or.inr (Or.inl rfl))) (by decide +kernel)).symm
      exact (show a ≠ b by decide +kernel) (mul_left_cancel (mul_right_cancel e))
  · let D := Metric.closedBall (0 : ℂ) 1
    let F : I → SolidTorus → SolidTorus := fun s x =>
      (x.1, ⟨AffineMap.lineMap (x.2 : ℂ) 1 (s : ℝ),
        (convex_closedBall (0 : ℂ) 1).lineMap_mem x.2.property (by simp) s.property⟩)
    have cont : Continuous (fun z : I × SolidTorus => F z.1 z.2) := by
      unfold F
      simp only [AffineMap.lineMap_apply]
      fun_prop
    have zero (x) : F 0 x = x := by simp [F]
    have one (x) : F 1 x ∈ solidTorusBoundary := by simp [F,solidTorusBoundary]
    have fix (s) : F s solidTorusBasepoint = solidTorusBasepoint := by
      simp [F,solidTorusBasepoint]
    refine ⟨?_,?_,?_⟩
    · ext x
      have le := x.2.property
      rw [Metric.mem_closedBall, dist_zero_right] at le
      simp [solidTorusBoundary, solidTorusInterior]
      exact ⟨fun h => h.ge,fun h => le_antisymm le h⟩
    · intro γ h
      exact ⟨⟨fun z => F z.1 (γ z.2),cont.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩,
        fun t => zero _,fun s => congrArg (F s) h,fun t => one _⟩
    · intro y
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
      let q : Path solidTorusBasepoint solidTorusBasepoint :=
        ⟨⟨fun t => ⟨F 1 (p t),one _⟩,
          (cont.comp (continuous_const.prodMk p.continuous)).subtype_mk _⟩,
          Subtype.ext ((congrArg (F 1) p.source).trans (fix _)),
          Subtype.ext ((congrArg (F 1) p.target).trans (fix _))⟩
      refine ⟨loopClass q, Eq.symm ?_⟩
      apply Path.Homotopic.Quotient.eq.mpr
      refine ⟨⟨⟨⟨fun z => F z.1 (p z.2),cont.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩,
        fun t => zero _,fun t => rfl⟩,?_⟩⟩
      intro s t ht
      change F s (p t) = p t
      rcases ht with rfl|ht
      · rw [p.source]; exact fix _
      · change t = 1 at ht
        rw [ht,p.target]; exact fix _

