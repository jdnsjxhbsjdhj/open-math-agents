import OMAStatements.S_mo_366911
import Mathlib

namespace OMA_Helpers
open TopologicalSpace

lemma part1 (X : Type) [TopologicalSpace X] :
    (∀ U : Opens X, U ⊔ Uᶜ = ⊤) ↔ ∀ U : Set X, IsOpen U → IsClosed U := by
  constructor
  · intro h U hU
    have h1 := h ⟨U, hU⟩
    have h2 : Disjoint (⟨U, hU⟩ : Opens X) (⟨U, hU⟩ : Opens X)ᶜ := disjoint_compl_right
    have h3 : Uᶜ = (((⟨U, hU⟩ : Opens X)ᶜ : Opens X) : Set X) := by
      ext x
      constructor
      · intro hx
        have hm : x ∈ (⟨U, hU⟩ : Opens X) ⊔ (⟨U, hU⟩ : Opens X)ᶜ := by rw [h1]; trivial
        rcases Opens.mem_sup.1 hm with h4 | h4
        · exact absurd h4 hx
        · exact h4
      · intro hx hxU
        have hm : x ∈ (⟨U, hU⟩ : Opens X) ⊓ (⟨U, hU⟩ : Opens X)ᶜ := ⟨hxU, hx⟩
        rw [h2.eq_bot] at hm
        exact hm
    rw [← isOpen_compl_iff, h3]
    exact Opens.isOpen _
  · intro h U
    have hV : (⟨(U : Set X)ᶜ, (h U U.isOpen).isOpen_compl⟩ : Opens X) ≤ Uᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      ext x
      simp
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ U
    · exact Opens.mem_sup.2 (Or.inl hx)
    · exact Opens.mem_sup.2 (Or.inr (hV hx))

lemma triv (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Fintype Q]
    (h : Nat.Coprime p (Fintype.card Q)) (f : Q →* Multiplicative (ZMod p)) (q : Q) :
    f q = 1 := by
  have h1 : f q ^ Fintype.card Q = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : f q ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    simp
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)
  rw [h] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

lemma card1 (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Fintype Q]
    (h : Nat.Coprime p (Fintype.card Q)) :
    Nat.card (Q →* Multiplicative (ZMod p)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun f g => MonoidHom.ext fun q => by rw [triv p Q h, triv p Q h]⟩, ⟨1⟩⟩

lemma card2 (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Fintype Q]
    (h : Nat.Coprime p (Fintype.card Q)) :
    Nat.card (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) = p := by
  have hb : Function.Bijective (fun f : Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p) =>
      f (Multiplicative.ofAdd 1, 1)) := by
    constructor
    · intro f g hfg
      ext x : 1
      obtain ⟨a, q⟩ := x
      have hx : (a, q) = ((Multiplicative.ofAdd (1 : ZMod p), (1 : Q)) ^ (a.toAdd).val) *
          (1, q) := by
        ext
        · apply Multiplicative.toAdd.injective
          simp
        · simp
      have hf := triv p Q h (f.comp (MonoidHom.inr _ _)) q
      have hg := triv p Q h (g.comp (MonoidHom.inr _ _)) q
      simp only [MonoidHom.comp_apply, MonoidHom.inr_apply] at hf hg
      rw [hx, map_mul, map_mul, map_pow, map_pow, hf, hg]
      exact congrArg (fun t => t ^ _ * 1) hfg
    · intro c
      refine ⟨(AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c.toAdd)).comp
        (MonoidHom.fst _ _), ?_⟩
      apply Multiplicative.toAdd.injective
      simp
  rw [Nat.card_eq_of_bijective _ hb]
  exact Nat.card_zmod p

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_366911.main := by
  refine ⟨fun X _ => OMA_Helpers.part1 X, ?_, ?_⟩
  · intro G _
    classical
    refine ⟨⟨⟨fun S => decide (PUnit.unit ∈ S.1), fun b => ⟨{x | b = true}, fun _ _ h => h⟩,
      ?_, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨S, hS⟩
      apply Subtype.ext
      ext ⟨⟩
      simp
    · intro b
      simp
    · rintro ⟨S, hS⟩ ⟨T, hT⟩
      simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, Bool.le_iff_imp, decide_eq_true_eq]
      exact ⟨fun h x hx => h hx, fun h hx => h hx⟩
    · intro S
      exact decide_eq_true_iff
  · intro p _ Q _ _ h
    refine ⟨OMA_Helpers.card2 p Q h, OMA_Helpers.card1 p Q h, ?_⟩
    rw [OMA_Helpers.card2 p Q h, OMA_Helpers.card1 p Q h]
    exact (Fact.out : p.Prime).one_lt.ne'
