import OMAStatements.S_mo_180283

/-!
Source: https://mathoverflow.net/questions/180283
Credit: @Kay0k1

The cofinality of the length can only drop along the iteration, so it drops finitely often.
-/

namespace OMA.S_mo_180283

open Ordinal

universe u

section One

variable {Q : Type u} [Preorder Q] {α δ δ' : Ordinal.{0}} {p q : Q}

lemma CofMap.anti (h : CofMap p δ α) (hq : q ≤ p) : CofMap q δ α := by
  obtain ⟨R, h1, h2, h3, h4⟩ := h
  exact ⟨R, h1, fun r hr => h2 r (hr.trans hq), fun ξ hξ r hr => h3 ξ hξ r (hr.trans hq),
    fun β hβ r hr => h4 β hβ r (hr.trans hq)⟩

lemma CofEq.anti (h : CofEq p α δ) (hq : q ≤ p) : CofEq q α δ :=
  ⟨h.1.anti hq, fun d hd r hr => h.2 d hd r (hr.trans hq)⟩

lemma CofEq.uniq (h : CofEq p α δ) (h' : CofEq p α δ') : δ = δ' := by
  rcases lt_trichotomy δ δ' with h1 | h1 | h1
  · exact absurd h.1 (h'.2 δ h1 p le_rfl)
  · exact h1
  · exact absurd h'.1 (h.2 δ' h1 p le_rfl)

lemma CofMap.refl (p : Q) (α : Ordinal.{0}) : CofMap p α α :=
  ⟨fun _ ξ η => ξ = η, fun _ _ _ _ _ h => h,
    fun _ _ ξ ξ' η η' h h' e e' => by subst e; subst e'; exact ⟨h, h'⟩,
    fun ξ _ q _ => ⟨q, le_rfl, ξ, rfl⟩, fun β hβ q _ => ⟨q, le_rfl, β, hβ, β, le_rfl, rfl⟩⟩

/-- the cofinality can be decided, with a value at most a given bound -/
lemma decide_cof (h : CofMap p δ α) : ∃ q ≤ p, ∃ d ≤ δ, CofEq q α d := by
  let S : Set Ordinal.{0} := {d | ∃ q ≤ p, CofMap q d α}
  have hS : S.Nonempty := ⟨δ, p, le_rfl, h⟩
  obtain ⟨q, hq, hd⟩ := csInf_mem hS
  refine ⟨q, hq, sInf S, csInf_le' ⟨p, le_rfl, h⟩, hd, fun d hd' r hr hc => ?_⟩
  exact absurd (csInf_le' (show d ∈ S from ⟨r, hr.trans hq, hc⟩)) (not_le.2 hd')

lemma CofMap.comp (h : CofMap p δ α) (h' : CofMap p δ' δ) : CofMap p δ' α := by
  obtain ⟨R, a1, a2, a3, a4⟩ := h
  obtain ⟨S, b1, b2, b3, b4⟩ := h'
  refine ⟨fun q ξ η => ∃ ζ, S q ξ ζ ∧ R q ζ η, ?_, ?_, ?_, ?_⟩
  · rintro q r ξ η hq ⟨ζ, h1, h2⟩
    exact ⟨ζ, b1 _ _ _ _ hq h1, a1 _ _ _ _ hq h2⟩
  · rintro q hq ξ ξ' η η' h1 h2 ⟨ζ, c1, c2⟩ ⟨ζ', c3, c4⟩
    obtain ⟨d1, d2⟩ := b2 q hq ξ ξ' ζ ζ' h1 h2 c1 c3
    exact a2 q hq ζ ζ' η η' d1 d2 c2 c4
  · intro ξ hξ q hq
    obtain ⟨r, hr, ζ, hζ⟩ := b3 ξ hξ q hq
    have := (b2 r (hr.trans hq) ξ ξ ζ ζ le_rfl hξ hζ hζ).2
    obtain ⟨s, hs, η, hη⟩ := a3 ζ this r (hr.trans hq)
    exact ⟨s, hs.trans hr, η, ζ, b1 _ _ _ _ hs hζ, hη⟩
  · intro β hβ q hq
    obtain ⟨r, hr, ζ, hζ, η, hη, h1⟩ := a4 β hβ q hq
    obtain ⟨s, hs, ξ, hξ, ζ', hζ', h2⟩ := b4 ζ hζ r (hr.trans hq)
    have hsp := hs.trans (hr.trans hq)
    have h3 := (b2 s hsp ξ ξ ζ' ζ' le_rfl hξ h2 h2).2
    obtain ⟨t, ht, η', h4⟩ := a3 ζ' h3 s hsp
    have h5 := a2 t (ht.trans hsp) ζ ζ' η η' hζ' h3 (a1 _ _ _ _ (ht.trans hs) h1) h4
    exact ⟨t, ht.trans (hs.trans hr), ξ, hξ, η', hη.trans h5.1, ζ', b1 _ _ _ _ ht h2, h4⟩

lemma omega_le (hα : Order.IsSuccLimit α) (h : CofMap p δ α) : ω ≤ δ := by
  obtain ⟨R, a1, a2, a3, a4⟩ := h
  have h0 : (0 : Ordinal.{0}) < α := by
    rcases eq_or_ne α 0 with h | h
    · exact absurd (h ▸ isMin_iff_eq_bot.2 rfl) hα.not_isMin
    · exact pos_iff_ne_zero.2 h
  by_contra hc
  obtain ⟨n, rfl⟩ := lt_omega0.1 (not_le.1 hc)
  obtain ⟨r, hr, ξ, hξ, η, -, -⟩ := a4 0 h0 p le_rfl
  rcases n with - | n
  · simp at hξ
  · have hn : (n : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨s, hs, θ, hθ⟩ := a3 n hn r hr
    have hsp := hs.trans hr
    have h1 := (a2 s hsp _ _ θ θ le_rfl hn hθ hθ).2
    obtain ⟨t, ht, ζ, hζ, η', h2, h3⟩ := a4 (Order.succ θ) (hα.succ_lt h1) s hsp
    have h4 : ζ ≤ n := by
      have : ζ < Order.succ (n : Ordinal.{0}) := by
        rw [← add_one_eq_succ]; exact_mod_cast hζ
      exact Order.lt_succ_iff.1 this
    have h5 := (a2 t (ht.trans hsp) ζ n η' θ h4 hn h3 (a1 _ _ _ _ ht hθ)).1
    exact absurd (Order.succ_le_iff.1 (h2.trans h5)) (lt_irrefl _)

end One

section It

variable {α : Ordinal.{0}} {P : Ordinal.{0} → Type u} [∀ i, Preorder (P i)]
  {ρ : ∀ i j, P j → P i} (I : Iter α P ρ)

include I

lemma lift_map {i j δ β : Ordinal.{0}} (hij : i ≤ j) (hj : j ≤ α) {p : P i} (h : CofMap p δ β)
    {r : P j} (hr : ρ i j r ≤ p) : CofMap r δ β := by
  obtain ⟨R, a1, a2, a3, a4⟩ := h
  have hm : ∀ q ≤ r, ρ i j q ≤ p := fun q hq => (I.mono i j hij hj q r hq).trans hr
  refine ⟨fun q => R (ρ i j q), fun q r ξ η h => a1 _ _ _ _ (I.mono i j hij hj q r h),
    fun q hq => a2 _ (hm q hq), fun ξ hξ q hq => ?_, fun β hβ q hq => ?_⟩
  · obtain ⟨s, hs, η, hη⟩ := a3 ξ hξ _ (hm q hq)
    obtain ⟨t, ht, hts⟩ := I.lift i j hij hj q s hs
    exact ⟨t, ht, η, a1 _ _ _ _ hts hη⟩
  · obtain ⟨s, hs, ξ, hξ, η, hη, h⟩ := a4 β hβ _ (hm q hq)
    obtain ⟨t, ht, hts⟩ := I.lift i j hij hj q s hs
    exact ⟨t, ht, ξ, hξ, η, hη, a1 _ _ _ _ hts h⟩

lemma exists_good (hα : Order.IsSuccLimit α) {i : Ordinal.{0}} (hi : i < α) (p : P i) :
    ∃ γ, i ≤ γ ∧ γ < α ∧ ∃ q : P γ, ρ i γ q ≤ p ∧ Good α P ρ γ q := by
  let S : Set Ordinal.{0} := {d | ∃ γ, i ≤ γ ∧ γ < α ∧ ∃ q : P γ, ρ i γ q ≤ p ∧ CofEq q α d}
  have hS : S.Nonempty := by
    obtain ⟨q, hq, d, -, hd⟩ := decide_cof (CofMap.refl p α)
    exact ⟨d, i, le_rfl, hi, q, by rw [I.id i hi.le]; exact hq, hd⟩
  obtain ⟨γ, h1, h2, q, h3, h4⟩ := csInf_mem hS
  refine ⟨γ, h1, h2, q, h3, fun q' hq' δ hδ => ?_⟩
  have hδ' : δ = sInf S := hδ.uniq (h4.anti hq')
  rcases (omega_le hα hδ.1).eq_or_lt with h5 | h5
  · exact Or.inl h5.symm
  refine Or.inr fun k hk hkα r hr => ⟨h5, fun δ' hd' s hs hc => ?_⟩
  have hsq : ρ γ k s ≤ q' := (I.mono γ k hk.le hkα.le s r hs).trans hr
  obtain ⟨t, ht, d, hd, hdt⟩ := decide_cof ((lift_map I hk.le hkα.le hδ.1 hsq).comp hc)
  have : d ∈ S := by
    refine ⟨k, h1.trans hk.le, hkα, t, ?_, hdt⟩
    rw [← I.comp i γ k h1 hk.le hkα.le]
    refine (I.mono i γ h1 h2.le _ _ ?_).trans h3
    exact (I.mono γ k hk.le hkα.le t s ht).trans (hsq.trans hq')
  have := csInf_le' this
  rw [← hδ'] at this
  exact absurd (hd.trans_lt hd') (not_lt.2 this)

omit I in
lemma good_anti {γ : Ordinal.{0}} {p q : P γ} (h : Good α P ρ γ p) (hq : q ≤ p) :
    Good α P ρ γ q := fun r hr => h r (hr.trans hq)

end It

end OMA.S_mo_180283

open OMA.S_mo_180283 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_180283.main := by
  intro α hα P _ ρ I
  let D : ∀ γ, Set (P γ) := fun γ =>
    {p | Good α P ρ γ p ∧ ∀ γ' < γ, ∀ q ≤ p, ¬ Good α P ρ γ' (ρ γ' γ q)}
  have hc : ∀ i < α, ∀ p : P i, ∃ k γ, i ≤ k ∧ γ ≤ k ∧ k < α ∧
      ∃ q : P k, ρ i k q ≤ p ∧ ρ γ k q ∈ D γ := by
    intro i hi p
    obtain ⟨k, hik, hk, q, hq, hg⟩ := exists_good I hα hi p
    let S : Set Ordinal.{0} := {γ | γ ≤ k ∧ ∃ q' ≤ q, Good α P ρ γ (ρ γ k q')}
    have hS : S.Nonempty := ⟨k, le_rfl, q, le_rfl, by rw [I.id k hk.le]; exact hg⟩
    obtain ⟨h1, q', h2, h3⟩ := csInf_mem hS
    refine ⟨k, sInf S, hik, h1, hk, q', (I.mono i k hik hk.le _ _ h2).trans hq, h3, ?_⟩
    intro γ' hγ' t ht hg'
    obtain ⟨s, hs, hst⟩ := I.lift _ k h1 hk.le q' t ht
    have : γ' ∈ S := by
      refine ⟨hγ'.le.trans h1, s, hs.trans h2, ?_⟩
      rw [← I.comp γ' _ k hγ'.le h1 hk.le]
      exact good_anti hg' (I.mono γ' _ hγ'.le (h1.trans hk.le) _ _ hst)
    exact absurd (csInf_le' this) (not_le.2 hγ')
  have ha : ∀ γ < α, ∀ p ∈ D γ, ∀ q ≤ p, q ∈ D γ := fun γ _ p hp q hq =>
    ⟨good_anti hp.1 hq, fun γ' h r hr => hp.2 γ' h r (hr.trans hq)⟩
  refine ⟨D, ha, ?_, hc, ?_, ?_⟩
  · intro γ γ' h _ p hp q hq r hr hrp
    exact hq.2 γ h r hr (good_anti hp.1 hrp)
  · rintro p ⟨i, hi, hb⟩
    obtain ⟨k, γ, h1, h2, h3, q, h4, h5⟩ := hc i hi (ρ i α p)
    obtain ⟨s, hs, hsq⟩ := hb k h1 h3 q h4
    refine ⟨γ, h2.trans_lt h3, s, hs, ha γ (h2.trans_lt h3) _ h5 _ ?_⟩
    rw [← I.comp γ k α h2 h3.le le_rfl]
    exact I.mono γ k h2 h3.le _ _ hsq
  · intro γ hγ p hp q hq δ hδ
    have hγ1 : γ + 1 ≤ α := by rw [add_one_eq_succ]; exact (hα.succ_lt hγ).le
    have hle : γ ≤ γ + 1 := le_self_add
    -- below each condition of `P γ` under `q` there is one that is good
    have key : ∀ t ≤ q, ∃ t' ≤ t, Good α P ρ γ t' := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := I.lift γ (γ + 1) hle hγ1 p t (ht.trans hq)
      obtain ⟨u', hu', hd⟩ := hp u hu
      exact ⟨_, (I.mono γ (γ + 1) hle hγ1 _ _ hu').trans hut, hd.1⟩
    by_cases hω : δ = ω
    · exact Or.inl hω
    refine Or.inr fun k hk hkα r hr => ⟨(omega_le hα hδ.1).lt_of_ne (Ne.symm hω), ?_⟩
    intro δ' hδ' s hs hcs
    have hsq : ρ γ k s ≤ q := (I.mono γ k hk.le hkα.le s r hs).trans hr
    obtain ⟨t, ht, hg⟩ := key _ hsq
    obtain ⟨v, hv, hvt⟩ := I.lift γ k hk.le hkα.le s t ht
    rcases hg t le_rfl δ (hδ.anti (ht.trans hsq)) with h | h
    · exact hω h
    · exact (h k hk hkα v hvt).2 δ' hδ' v le_rfl (hcs.anti hv)
