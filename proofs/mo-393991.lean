import OMAStatements.S_mo_393991
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_393991 Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

lemma mem_perp (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K) (v a : V) :
    a ∈ perp Om v ↔ ∀ w, Om w v a = 0 := by
  simp [perp, Submodule.mem_iInf]

lemma finrank_pair {v a : V} (hv : v ≠ 0) (ha : a ∉ Submodule.span K {v}) :
    finrank K (Submodule.span K {v, a}) = 2 := by
  have h : LinearIndependent K ![v, a] := by
    rw [LinearIndependent.pair_iff' hv]
    intro c hc
    exact ha (Submodule.mem_span_singleton.2 ⟨c, hc⟩)
  have h2 := finrank_span_eq_card h
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h2
  exact h2

lemma iso_of_le [FiniteDimensional K V] (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K)
    (hO : ∀ w x, Om w x x = 0) {v : V} (hv : v ≠ 0) (P : Submodule K V)
    (hP : finrank K P = 2) (hvP : v ∈ P) (hle : P ≤ perp Om v) : Isotropic Om P := by
  intro w a ha b hb
  have hvb := (mem_perp Om v b).1 (hle hb) w
  have hva := (mem_perp Om v a).1 (hle ha) w
  by_cases h : a ∈ Submodule.span K {v}
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    simp [hvb]
  · have hs : Submodule.span K {v, a} = P := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact hvP
        · exact ha
      · rw [finrank_pair hv h, hP]
    rw [← hs] at hb
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hb
    have hav : Om w a v = 0 := by
      have h1 := hO w (a + v)
      simpa [hO, hva] using h1
    simp [hav, hO]

lemma finrank_perp [FiniteDimensional K V] [FiniteDimensional K W]
    (hV : finrank K V = 6) (hW : finrank K W = 5)
    (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K) (v : V) :
    finrank K (perp Om v) = finrank K (forms Om v) + 1 := by
  let f : W →ₗ[K] Dual K V := Om.flip v
  have h1 : perp Om v = (LinearMap.range f).dualCoannihilator := by
    ext a
    rw [mem_perp, Submodule.mem_dualCoannihilator]
    constructor
    · rintro h _ ⟨w, rfl⟩
      exact h w
    · intro h w
      exact h _ ⟨w, rfl⟩
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 : finrank K (forms Om v) = finrank K (LinearMap.ker f) := rfl
  rw [h1, h4]
  omega

end OMA_Helpers

open OMA.S_mo_393991 OMA_Helpers Module in
theorem OMA.solution : type_of% @OMA.S_mo_393991.main := by
  intro K V W _ _ _ _ _ _ _ hV hW Om hO v hv
  have hd := finrank_perp hV hW Om v
  have hvp : v ∈ perp Om v := (mem_perp Om v v).2 fun w => hO w v
  have hUle : ∀ U : Submodule K V, v ∈ U → Isotropic Om U → U ≤ perp Om v :=
    fun U hvU hU a ha => (mem_perp Om v a).2 fun w => hU w v hvU a ha
  refine ⟨hd, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨U, hU2, hvU, hU⟩
    have hle := Submodule.finrank_mono (hUle U hvU hU)
    have hne : forms Om v ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hd
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨w, hw0, hw⟩
  · rintro ⟨w, hw0, hw⟩
    have hne : finrank K (forms Om v) ≠ 0 := by
      intro h
      have hb : forms Om v = ⊥ := Submodule.finrank_eq_zero.1 h
      have hm : w ∈ forms Om v := hw
      rw [hb] at hm
      exact hw0 ((Submodule.mem_bot K).1 hm)
    have hex : ∃ a ∈ perp Om v, a ∉ Submodule.span K {v} := by
      by_contra hcon
      push Not at hcon
      have hle := Submodule.finrank_mono (show perp Om v ≤ Submodule.span K {v} from hcon)
      rw [finrank_span_singleton hv] at hle
      omega
    obtain ⟨a, ha, hav⟩ := hex
    have hvs : v ∈ Submodule.span K {v, a} := Submodule.subset_span (by simp)
    refine ⟨Submodule.span K {v, a}, finrank_pair hv hav, hvs,
      iso_of_le Om hO hv _ (finrank_pair hv hav) hvs ?_⟩
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hvp
    · exact ha
  · intro h1
    have h2 : finrank K (perp Om v) = 2 := by omega
    exact ⟨h2, iso_of_le Om hO hv _ h2 hvp le_rfl, fun U hU2 hvU hU =>
      Submodule.eq_of_le_of_finrank_eq (hUle U hvU hU) (by rw [hU2, h2])⟩
