import OMAStatements.S_mo_443960
import Mathlib

namespace OMA.P_mo_443960

open OMA.S_mo_443960

end OMA.P_mo_443960

open OMA.P_mo_443960 OMA.S_mo_443960 in
theorem OMA.solution : type_of% @OMA.S_mo_443960.main := by
  intro M _ R _ _ S _ T _ α f g m p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro u
    exact ⟨u, rfl, fun v hv => Units.ext hv⟩
  · intro u
    refine ⟨(1, u), by simp [stdLogMap], ?_⟩
    rintro ⟨n, v⟩ hv
    simp only [stdLogMap, MonoidHom.coe_mk, OneHom.coe_mk] at hv
    have hn : Multiplicative.toAdd n = 0 := by
      by_contra hne
      rw [zero_pow hne, zero_mul] at hv
      exact u.ne_zero hv.symm
    have hn1 : n = 1 := by
      have : Multiplicative.toAdd n = Multiplicative.toAdd (1 : Multiplicative ℕ) := by simpa using hn
      exact Multiplicative.toAdd.injective this
    subst hn1
    simp only [toAdd_one, pow_zero, one_mul] at hv
    exact Prod.ext rfl (Units.ext hv)
  · constructor
    · intro hu
      have hne : Multiplicative.toAdd p.1 = 0 := by
        by_contra h
        simp only [stdLogMap, MonoidHom.coe_mk, OneHom.coe_mk, zero_pow h, zero_mul] at hu
        exact not_isUnit_zero hu
      exact Multiplicative.toAdd.injective (by simpa using hne)
    · intro hp1
      simp only [stdLogMap, MonoidHom.coe_mk, OneHom.coe_mk, hp1, toAdd_one, pow_zero, one_mul]
      exact p.2.isUnit
  · constructor
    · intro h0
      simp only [stdLogMap, MonoidHom.coe_mk, OneHom.coe_mk] at h0
      by_contra hlt
      have hne : Multiplicative.toAdd p.1 = 0 := by omega
      rw [hne, pow_zero, one_mul] at h0
      exact p.2.ne_zero h0
    · intro hge
      have hne : Multiplicative.toAdd p.1 ≠ 0 := by omega
      simp [stdLogMap, zero_pow hne]
  · intro hlog
    have hunit : ∀ x : M, IsUnit (α x) ↔ IsUnit x := by
      intro x
      constructor
      · rintro ⟨u, hu⟩
        rcases hlog u with ⟨m₀, hm₀, huniq⟩
        have hx : x = m₀ := huniq x hu.symm
        rcases hlog u⁻¹ with ⟨m₁, hm₁, huniq₁⟩
        have hmul1 : α (m₀ * m₁) = 1 := by rw [map_mul, hm₀, hm₁, Units.mul_inv]
        have hm1 : m₀ * m₁ = 1 := (hlog 1).unique hmul1 (map_one α)
        have hm1' : m₁ * m₀ = 1 := by rw [mul_comm, hm1]
        rw [hx]
        exact ⟨⟨m₀, m₁, hm1, hm1'⟩, rfl⟩
      · exact fun hx => hx.map α
    refine ⟨hunit m, ?_, ?_⟩
    · intro u₁ u₂ heq
      have hval : α u₁.val = α u₂.val := congrArg Units.val heq
      have := (hlog (Units.map α u₁)).unique hval.symm rfl
      exact Units.ext this.symm
    · intro u
      rcases hlog u with ⟨m₀, hm₀, _⟩
      rcases (hunit m₀).mp ⟨u, hm₀.symm⟩ with ⟨v, hv⟩
      exact ⟨v, Units.ext (by change α v.val = u.val; rw [hv, hm₀])⟩
  · constructor
    · rintro ⟨u, rfl⟩; simp
    · intro hfst
      refine ⟨p.2⁻¹ * q.2, Prod.ext (by simpa using hfst.symm) ?_⟩
      simp
