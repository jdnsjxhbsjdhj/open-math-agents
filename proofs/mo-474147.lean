import OMAStatements.S_mo_474147

namespace OMA.S_mo_474147

open Ordinal Cardinal

section
variable {r : ℕ → ℕ → Prop} [IsWellOrder ℕ r]

lemma bounded {h : Ordinal.{0}} {N P : Finset ℕ} (d : Der r h N P) :
    ∀ b : Ordinal, (∀ m ∈ N, typein r m < b) → ∃ p ∈ P, typein r p < b + ω ^ h := by
  induction d with
  | @ax α N P n hN hP =>
      intro b hb
      exact ⟨n, hP, (hb n hN).trans_le le_self_add⟩
  | @prog α δ β N P n hδ hβ γ hγ below above ih1 ih2 =>
      intro b hb
      by_cases hP : ∃ p ∈ P, typein r p < b + ω ^ α
      · exact hP
      exfalso
      have hpow : ∀ c < α, (ω : Ordinal.{0}) ^ c < ω ^ α :=
        fun c hc => (opow_lt_opow_iff_right one_lt_omega0).2 hc
      have hrank : typein r n ≤ b + ω ^ δ := by
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨y, hy⟩ := typein_surj r (hc.trans (typein_lt_type r n))
        have hyn : r y n := by
          rw [← typein_lt_typein r, hy]; exact hc
        obtain ⟨p, hp, hlt⟩ := ih1 y hyn b hb
        have hγα : γ y < α := (hγ y hyn).trans hδ
        rcases Finset.mem_insert.1 hp with rfl | hp
        · rw [← hy]
          exact hlt.trans_le (add_le_add_right
            (opow_le_opow_right omega0_pos (hγ p hyn).le) b)
        · exact absurd ⟨p, hp, hlt.trans (add_lt_add_right (hpow _ hγα) b)⟩ hP
      obtain ⟨p, hp, hlt⟩ := ih2 (b + ω ^ δ + 1) (fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hrank.trans_lt (lt_add_of_pos_right _ zero_lt_one)
        · exact (hb m hm).trans_le (le_self_add.trans le_self_add))
      refine hP ⟨p, hp, hlt.trans ?_⟩
      have hα : α ≠ 0 := ((zero_le).trans_lt hβ).ne'
      have h1 : (1 : Ordinal.{0}) < ω ^ α := by
        simpa using (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hα)
      have pr := isPrincipal_add_omega0_opow α
      have h2 : ω ^ δ + 1 + ω ^ β < (ω : Ordinal.{0}) ^ α := pr (pr (hpow _ hδ) h1) (hpow _ hβ)
      have := add_lt_add_right h2 b
      simpa only [add_assoc] using this

lemma weaken {h : Ordinal.{0}} {N P : Finset ℕ} (d : Der r h N P) :
    ∀ P', P ⊆ P' → Der r h N P' := by
  induction d with
  | ax n hN hP => intro P' hs; exact .ax n hN (hs hP)
  | prog n hδ hβ γ hγ below above ih1 ih2 =>
      intro P' hs
      exact .prog n hδ hβ γ hγ (fun y hy => ih1 y hy _ (Finset.insert_subset_insert _ hs))
        (ih2 _ hs)

lemma derivable (n : ℕ) : Der r (2 * typein r n + 2) ∅ {n} := by
  induction n using (IsWellFounded.wf (α := ℕ) (r := r)).induction with
  | h n ih =>
    have hlt : 2 * typein r n + 1 < 2 * typein r n + 2 :=
      add_lt_add_right (by norm_num) _
    refine .prog (δ := 2 * typein r n + 1) (β := 0) n hlt ((zero_le).trans_lt hlt)
      (fun y => 2 * typein r y + 2) (fun y hy => ?_)
      (fun y hy => weaken (ih y hy) _ (by simp)) (.ax n (by simp) (by simp))
    have h1 : typein r y + 1 ≤ typein r n :=
      Order.add_one_le_of_lt ((typein_lt_typein r).2 hy)
    have h2 : 2 * typein r y + 2 ≤ 2 * typein r n := by
      have := mul_le_mul_right h1 (2 : Ordinal)
      rwa [mul_add, mul_one] at this
    exact h2.trans_lt (lt_add_of_pos_right _ zero_lt_one)

lemma rank_lt {h : Ordinal} {n : ℕ} (d : Der r h ∅ {n}) : typein r n < ω ^ h := by
  obtain ⟨p, hp, hlt⟩ := bounded d 0 (by simp)
  rw [Finset.mem_singleton] at hp
  subst hp
  simpa using hlt

lemma type_le {h : Ordinal} (hp : ProvesTI r h) : type r ≤ ω ^ h := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨n, rfl⟩ := typein_surj r hc
  obtain ⟨γ, hγ, d⟩ := hp n
  exact (rank_lt d).trans_le (opow_le_opow_right omega0_pos hγ.le)

lemma least (heps : ω ^ type r = type r) : IsLeast {h | ProvesTI r h} (type r) := by
  constructor
  · intro n
    refine ⟨2 * typein r n + 2, ?_, derivable n⟩
    have hω : ω ≤ type r := by
      have : (ℵ₀ : Cardinal) ≤ (type r).card := by
        rw [card_type, Cardinal.mk_nat]
      exact (ord_aleph0 ▸ Cardinal.ord_le.2 this)
    have h1 : (1 : Ordinal) < type r := one_lt_omega0.trans_le hω
    have pr : IsPrincipal (· + ·) (type r) := heps ▸ isPrincipal_add_omega0_opow (type r)
    have hx : typein r n < type r := typein_lt_type r n
    have hx1 : typein r n + 1 < type r := pr hx h1
    have hx2 : 1 + (typein r n + 1) < type r := pr h1 hx1
    have h3 : (2 : Ordinal) * (typein r n + 1) ≤ ω ^ (1 + (typein r n + 1)) := by
      rw [opow_add, opow_one]
      exact mul_le_mul' (natCast_lt_omega0 2).le (right_le_opow _ one_lt_omega0)
    rw [mul_add, mul_one] at h3
    refine h3.trans_lt ?_
    exact ((opow_lt_opow_iff_right one_lt_omega0).2 hx2).trans_eq heps
  · intro h hp
    have := type_le hp
    rw [← heps] at this
    exact (opow_le_opow_iff_right one_lt_omega0).1 this

end

lemma exists_eps : ∃ r : ℕ → ℕ → Prop, ∃ _ : IsWellOrder ℕ r, ω ^ type r = type r := by
  obtain ⟨ε, hε⟩ : ∃ ε : Ordinal.{0}, ε = nfp (fun a => ω ^ a) 0 := ⟨_, rfl⟩
  have hfix : ω ^ ε = ε := by
    rw [hε]; exact Ordinal.nfp_fp (isNormal_opow one_lt_omega0) 0
  have hω : ω ≤ ε := by
    have := iterate_le_nfp (fun a => (ω : Ordinal.{0}) ^ a) 0 2
    simpa [← hε, Function.iterate_succ_apply'] using this
  have hreg := Cardinal.isRegular_aleph_one.{0}
  have hlt : ε < (ℵ_ 1 : Cardinal.{0}).ord := by
    have hω1 : ω < (ℵ_ 1 : Cardinal.{0}).ord := by
      rw [← ord_aleph0]
      exact Cardinal.ord_lt_ord.2 aleph0_lt_aleph_one
    rw [hε]
    refine nfp_lt_ord_of_isRegular hreg aleph0_lt_aleph_one.ne' (fun i hi => ?_)
      ((zero_le).trans_lt hω1)
    exact isPrincipal_opow_ord aleph0_lt_aleph_one.le hω1 hi
  have hcard : ε.card = ℵ₀ := by
    apply le_antisymm
    · have := Cardinal.lt_ord.1 hlt
      rwa [← succ_aleph0, Order.lt_succ_iff] at this
    · have := card_le_card hω
      rwa [card_omega0] at this
  have : Cardinal.mk ℕ = Cardinal.mk ε.ToType := by
    rw [Cardinal.mk_nat, mk_toType, hcard]
  obtain ⟨e⟩ := Cardinal.eq.1 this
  let r : ℕ → ℕ → Prop := e ⁻¹'o (· < ·)
  let f : r ≃r ((· < ·) : ε.ToType → ε.ToType → Prop) := RelIso.preimage e _
  have hwo : IsWellOrder ℕ r := f.toRelEmbedding.isWellOrder
  refine ⟨r, hwo, ?_⟩
  have : type r = ε := by
    rw [← type_toType ε]; exact f.ordinalType_congr
  rw [this, hfix]

theorem proof_main :
    (∀ (r : ℕ → ℕ → Prop) [IsWellOrder ℕ r],
      (∀ (h : Ordinal) (n : ℕ), Der r h ∅ {n} → typein r n < ω ^ h) ∧
      (∀ n : ℕ, Der r (2 * typein r n + 2) ∅ {n}) ∧
      (∀ h, ProvesTI r h → type r ≤ ω ^ h) ∧
      (ω ^ type r = type r → IsLeast {h | ProvesTI r h} (type r))) ∧
    (∃ r : ℕ → ℕ → Prop, ∃ _ : IsWellOrder ℕ r, ω ^ type r = type r) :=
  ⟨fun _ _ => ⟨fun _ _ d => rank_lt d, derivable, fun _ h => type_le h, least⟩, exists_eps⟩

end OMA.S_mo_474147

theorem OMA.solution : type_of% @OMA.S_mo_474147.main :=
  OMA.S_mo_474147.proof_main
