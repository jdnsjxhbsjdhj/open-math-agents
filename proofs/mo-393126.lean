import OMAStatements.S_mo_393126
import Mathlib
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_393126.main := by
  constructor
  · intro G A _ _ φ
    have hle : commutator G ≤ φ.ker := by
      rw [commutator_eq_closure]
      rw [Subgroup.closure_le]
      rintro x ⟨a, b, rfl⟩
      change φ ⁅a, b⁆ = 1
      simp [commutatorElement_def, map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc]
    refine ⟨hle, QuotientGroup.lift (commutator G) φ hle, fun _ ↦ rfl, fun ψ hψ ↦ ?_⟩
    ext g
    exact hψ g
  · intro G M _ _ _ N hN c hc hzero
    have hright : ∀ (g n : G), n ∈ N → c (g * n) = c g := by
      intro g n hn
      rw [hc g n, hzero n hn, smul_zero, add_zero]
    have hinv : ∀ (g n : G), n ∈ N → n • c g = c g := by
      intro g n hn
      have hconj : g⁻¹ * n * g ∈ N := by
        simpa [mul_assoc] using hN.conj_mem n hn g⁻¹
      calc n • c g = c n + n • c g := by rw [hzero n hn, zero_add]
        _ = c (n * g) := (hc n g).symm
        _ = c (g * (g⁻¹ * n * g)) := by congr 1; group
        _ = c g := hright g (g⁻¹ * n * g) hconj
    have hwd : ∀ g₁ g₂ : G, (QuotientGroup.mk g₁ : G ⧸ N) = QuotientGroup.mk g₂ → c g₁ = c g₂ := by
      intro g₁ g₂ heq
      have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.eq.mp heq
      calc c g₁ = c (g₁ * (g₁⁻¹ * g₂)) := (hright g₁ (g₁⁻¹ * g₂) hmem).symm
        _ = c g₂ := by congr 1; group
    let cbar : (G ⧸ N) → M := Quotient.lift c (fun g₁ g₂ h ↦ hwd g₁ g₂ (Quotient.sound h))
    refine ⟨hinv, hright, cbar, ⟨fun g ↦ rfl, fun g₁ g₂ ↦ ?_⟩, fun d ⟨hd, _⟩ ↦ ?_⟩
    · change c (g₁ * g₂) = c g₁ + g₁ • c g₂
      exact hc g₁ g₂
    · funext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hd g
