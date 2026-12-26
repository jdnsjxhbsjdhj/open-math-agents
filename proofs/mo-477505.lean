import OMAStatements.S_mo_477505

/-!
# Grounds without excluded middle, and Heyting-valued extensions

Source: https://mathoverflow.net/questions/477505
Credit: @Kay0k1
-/

namespace Mo477505

open OMA.S_mo_477505 Function

/-! ### Inner models -/

lemma upd {W : Set ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ W) (i : ℕ) {x : ZFSet.{0}}
    (hx : x ∈ W) : ∀ n, update e i x n ∈ W := by
  intro n
  by_cases h : n = i
  · rw [h, update_self]
    exact hx
  · rw [update_of_ne h]
    exact he n

lemma izf_zf {W : Set ZFSet.{0}} (h : IZF W) : ZF W := by
  refine { h.toBasic with
    excluded_middle := fun φ e _ => em (Sat W φ e)
    foundation := ?_
    collection := h.collection
    replacement := ?_ }
  · intro a ha hx
    by_contra hc
    push Not at hc
    obtain ⟨x, hxW, hxa⟩ := hx
    have := h.induction (.imp (.mem 0 1) .bot) (fun _ => a) 0 (fun _ => ha)
      (fun x hx ih => by
        intro hxa
        have hxa' : x ∈ a := by simpa [Sat] using hxa
        obtain ⟨y, hy, hyx, hya⟩ := hc x hx hxa'
        exact ih y hy hyx (by simpa [Sat] using hya)) x hxW
    exact this (by simpa [Sat] using hxa)
  · intro φ e i j he a ha hu
    obtain ⟨b, hb, hb'⟩ := h.collection φ e i j he a ha fun x hx hxa => (hu x hx hxa).exists
    refine ⟨b, hb, fun x hx hxa y hy hφ => ?_⟩
    obtain ⟨z, hz, hzb, hφ'⟩ := hb' x hx hxa
    exact (hu x hx hxa).unique ⟨hy, hφ⟩ ⟨hz, hφ'⟩ ▸ hzb

lemma zf_izf {W : Set ZFSet.{0}} (hW : ∀ x ∈ W, ∀ y ∈ x, y ∈ W) (h : ZF W) : IZF W := by
  refine { h.toBasic with
    collection := h.collection
    induction := ?_ }
  intro φ e i _ hs x
  induction x using ZFSet.inductionOn with
  | _ x ih => exact fun hx => hs x hx fun y hy hyx => ih y hyx hy

/-! ### Heyting-valued extensions -/

section

variable {H : Type} [Order.Frame H]

lemma veq_check : ∀ x y : PSet.{0},
    (PSet.Equiv x y → veq (check H x) (check H y) = ⊤) ∧
    (¬ PSet.Equiv x y → veq (check H x) (check H y) = ⊥)
  | .mk ι A, .mk κ C => by
    have ih := fun i k => veq_check (A i) (C k)
    have key : ∀ i, (∃ k, PSet.Equiv (A i) (C k)) ∨ ∀ k, ¬ PSet.Equiv (A i) (C k) := fun i => by
      by_cases h : ∃ k, PSet.Equiv (A i) (C k)
      · exact Or.inl h
      · exact Or.inr fun k hk => h ⟨k, hk⟩
    constructor
    · rintro ⟨h1, h2⟩
      simp only [check, veq, top_himp, top_inf_eq]
      refine le_antisymm le_top (le_inf (le_iInf fun i => ?_) (le_iInf fun k => ?_))
      · obtain ⟨k, hk⟩ := h1 i
        exact ((ih i k).1 hk).ge.trans (le_iSup (fun k => veq (check H (A i)) (check H (C k))) k)
      · obtain ⟨i, hi⟩ := h2 k
        exact ((ih i k).1 hi).ge.trans (le_iSup (fun i => veq (check H (A i)) (check H (C k))) i)
    · intro h
      simp only [check, veq, top_himp, top_inf_eq]
      by_cases h1 : ∀ i, ∃ k, PSet.Equiv (A i) (C k)
      · have h2 : ¬ ∀ k, ∃ i, PSet.Equiv (A i) (C k) := fun h2 => h ⟨h1, h2⟩
        push Not at h2
        obtain ⟨k, hk⟩ := h2
        exact le_bot_iff.1 (inf_le_right.trans
          ((iInf_le _ k).trans (iSup_le fun i => ((ih i k).2 (hk i)).le)))
      · push Not at h1
        obtain ⟨i, hi⟩ := h1
        exact le_bot_iff.1 (inf_le_left.trans
          ((iInf_le _ i).trans (iSup_le fun k => ((ih i k).2 (hi k)).le)))

lemma vmem_check (x y : PSet.{0}) :
    (x ∈ y → vmem (check H x) (check H y) = ⊤) ∧
    (x ∉ y → vmem (check H x) (check H y) = ⊥) := by
  obtain ⟨κ, C⟩ := y
  simp only [check, vmem, top_inf_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact le_antisymm le_top (((veq_check x (C k)).1 hk).ge.trans
      (le_iSup (fun k => veq (check H x) (check H (C k))) k))
  · intro h
    exact le_bot_iff.1 (iSup_le fun k => ((veq_check x (C k)).2 fun hk => h ⟨k, hk⟩).le)

lemma value (a : H) : ∃ y : Name H, vmem (check H ∅) y = a := by
  refine ⟨.mk Unit (fun _ => check H ∅) fun _ => a, ?_⟩
  simp only [vmem, (veq_check (∅ : PSet.{0}) ∅).1 (PSet.Equiv.refl _), inf_top_eq, iSup_const]

lemma classical_iff : Classical H ↔ ∀ a : H, a ⊔ aᶜ = ⊤ := by
  constructor
  · intro h a
    obtain ⟨y, hy⟩ := value a
    have := h (.mem 0 1) fun n => if n = 0 then check H ∅ else y
    simpa [lem, val, hy, himp_bot] using this
  · intro h φ e
    simpa [lem, val, himp_bot] using h (val φ e)

end

lemma lower (P : Type) [Preorder P] :
    (∀ a : LowerSet P, a ⊔ aᶜ = ⊤) ↔ ∀ p q : P, p ≤ q → q ≤ p := by
  constructor
  · intro h p q hpq
    have hq : q ∈ LowerSet.Iic p ⊔ (LowerSet.Iic p)ᶜ := by
      rw [h]
      exact LowerSet.mem_top
    rcases LowerSet.mem_sup_iff.1 hq with h1 | h1
    · exact h1
    · have h2 : p ∈ LowerSet.Iic p ⊓ (LowerSet.Iic p)ᶜ :=
        LowerSet.mem_inf_iff.2 ⟨LowerSet.mem_Iic_iff.2 le_rfl, (LowerSet.Iic p)ᶜ.lower hpq h1⟩
      rw [inf_compl_self] at h2
      exact absurd h2 LowerSet.notMem_bot
  · intro h a
    let b : LowerSet P := ⟨{x | x ∉ a}, fun x y hyx hx hy => hx (a.lower (h _ _ hyx) hy)⟩
    have hb : b ≤ aᶜ := by
      rw [le_compl_iff_disjoint_left, disjoint_iff_inf_le]
      intro x hx
      exact absurd (LowerSet.mem_inf_iff.1 hx).1 (LowerSet.mem_inf_iff.1 hx).2
    refine le_antisymm le_top fun x _ => ?_
    by_cases hx : x ∈ a
    · exact LowerSet.mem_sup_iff.2 (Or.inl hx)
    · exact LowerSet.mem_sup_iff.2 (Or.inr (hb hx))

end Mo477505

open OMA.S_mo_477505 Mo477505 in
theorem OMA.solution : type_of% @OMA.S_mo_477505.main :=
  ⟨fun _ hW => ⟨izf_zf, zf_izf hW⟩,
    fun _ _ => ⟨fun x y => ⟨(veq_check x y).1, (veq_check x y).2, (vmem_check x y).1,
      (vmem_check x y).2⟩, value, classical_iff⟩,
    fun P _ => classical_iff.trans (lower P)⟩
