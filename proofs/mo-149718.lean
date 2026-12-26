import OMAStatements.S_mo_149718

open OMA.S_mo_149718

namespace OMA.P149718

variable {k P V : Type} [CommRing k] [Group P] [AddCommGroup V] [Module k V]
  {N : Subgroup P} [N.Normal] {s : P ⧸ N → P}

theorem nu_mem (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (g : P) :
    g * (s (QuotientGroup.mk g))⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, mul_inv_cancel]

theorem conj_mem (γ : P ⧸ N) (n : N) : s γ * (n : P) * (s γ)⁻¹ ∈ N :=
  (inferInstance : N.Normal).conj_mem n n.2 (s γ)

theorem coc_mem (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (γ δ : P ⧸ N) :
    s γ * s δ * (s (γ * δ))⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs,
    mul_inv_cancel]

theorem sone_mem (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) : s 1 ∈ N := by
  rw [← QuotientGroup.eq_one_iff, hs]

/-- The action of `P` given by a descent datum. -/
noncomputable def A (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (g : P) : Module.End k V :=
  ρ₁ ⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ * φ (QuotientGroup.mk g)

theorem A_eq (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (g : P) (γ : P ⧸ N) (n : N) (hγ : (QuotientGroup.mk g : P ⧸ N) = γ)
    (hn : (n : P) = g * (s γ)⁻¹) : A hs ρ₁ φ g = ρ₁ n * φ γ := by
  subst hγ
  have e : (⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ : N) = n := Subtype.ext hn.symm
  show ρ₁ ⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ * φ (QuotientGroup.mk g) = _
  rw [e]

theorem A_mul (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (hφ : IsDescentDatum N s ρ₁ φ) (g h : P) :
    A hs ρ₁ φ (g * h) = A hs ρ₁ φ g * A hs ρ₁ φ h := by
  obtain ⟨γ, hγ⟩ : ∃ γ : P ⧸ N, γ = QuotientGroup.mk g := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : P ⧸ N, δ = QuotientGroup.mk h := ⟨_, rfl⟩
  have hgm : g * (s γ)⁻¹ ∈ N := by rw [hγ]; exact nu_mem hs g
  have hhm : h * (s δ)⁻¹ ∈ N := by rw [hδ]; exact nu_mem hs h
  obtain ⟨n, hn⟩ : ∃ n : N, (n : P) = g * (s γ)⁻¹ := ⟨⟨_, hgm⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : N, (m : P) = h * (s δ)⁻¹ := ⟨⟨_, hhm⟩, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : N, (m' : P) = s γ * (m : P) * (s γ)⁻¹ := ⟨⟨_, conj_mem γ m⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : N, (c : P) = s γ * s δ * (s (γ * δ))⁻¹ := ⟨⟨_, coc_mem hs γ δ⟩, rfl⟩
  have e1 : A hs ρ₁ φ g = ρ₁ n * φ γ := A_eq hs ρ₁ φ g γ n hγ.symm hn
  have e2 : A hs ρ₁ φ h = ρ₁ m * φ δ := A_eq hs ρ₁ φ h δ m hδ.symm hm
  have e3 : A hs ρ₁ φ (g * h) = ρ₁ (n * m' * c) * φ (γ * δ) :=
    A_eq hs ρ₁ φ (g * h) (γ * δ) (n * m' * c) (by rw [QuotientGroup.mk_mul, hγ, hδ]) (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hn, hm', hc, hm]
      group)
  have htw := hφ.twist γ m m' hm'
  have hco := hφ.cocycle γ δ c hc
  rw [e1, e2, e3, map_mul, map_mul]
  calc ρ₁ n * ρ₁ m' * ρ₁ c * φ (γ * δ) = ρ₁ n * (ρ₁ m' * (ρ₁ c * φ (γ * δ))) := by simp only [mul_assoc]
    _ = ρ₁ n * (ρ₁ m' * (φ γ * φ δ)) := by rw [hco]
    _ = ρ₁ n * ((ρ₁ m' * φ γ) * φ δ) := by simp only [mul_assoc]
    _ = ρ₁ n * ((φ γ * ρ₁ m) * φ δ) := by rw [htw]
    _ = ρ₁ n * φ γ * (ρ₁ m * φ δ) := by simp only [mul_assoc]

theorem A_one (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (hφ : IsDescentDatum N s ρ₁ φ) : A hs ρ₁ φ 1 = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : N, (u : P) = s 1 := ⟨⟨_, sone_mem hs⟩, rfl⟩
  have e := A_eq hs ρ₁ φ 1 1 u⁻¹ (by simp) (by rw [Subgroup.coe_inv, hu, one_mul])
  rw [e, hφ.unit u hu, ← map_mul, inv_mul_cancel, map_one]

theorem A_coe (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (hφ : IsDescentDatum N s ρ₁ φ) (n : N) : A hs ρ₁ φ (n : P) = ρ₁ n := by
  obtain ⟨u, hu⟩ : ∃ u : N, (u : P) = s 1 := ⟨⟨_, sone_mem hs⟩, rfl⟩
  have e := A_eq hs ρ₁ φ (n : P) 1 (n * u⁻¹) ((QuotientGroup.eq_one_iff _).2 n.2)
    (by rw [Subgroup.coe_mul, Subgroup.coe_inv, hu])
  rw [e, hφ.unit u hu, ← map_mul, inv_mul_cancel_right]

theorem A_section (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (γ : P ⧸ N) : A hs ρ₁ φ (s γ) = φ γ := by
  have e := A_eq hs ρ₁ φ (s γ) γ 1 (hs γ) (by rw [Subgroup.coe_one, mul_inv_cancel])
  rw [e, map_one, one_mul]

theorem decomp (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (g : P) :
    g = ((⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ : N) : P) * s (QuotientGroup.mk g) := by
  show g = g * (s (QuotientGroup.mk g))⁻¹ * s (QuotientGroup.mk g)
  rw [inv_mul_cancel_right]

theorem restrict (ρ₁ : N →* Module.End k V) (ρ : P →* Module.End k V) (h : ∀ n : N, ρ n = ρ₁ n) :
    IsDescentDatum N s ρ₁ fun γ => ρ (s γ) where
  twist γ n m hm := by
    show ρ (s γ) * ρ₁ n = ρ₁ m * ρ (s γ)
    rw [← h, ← h, ← map_mul, ← map_mul, hm]
    congr 1
    group
  cocycle γ δ m hm := by
    show ρ (s γ) * ρ (s δ) = ρ₁ m * ρ (s (γ * δ))
    rw [← h, ← map_mul, ← map_mul, hm]
    congr 1
    group
  unit m hm := by
    show ρ (s 1) = ρ₁ m
    rw [← h, hm]

theorem effective (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) (hφ : IsDescentDatum N s ρ₁ φ) :
    ∃! ρ : P →* Module.End k V, (∀ n : N, ρ n = ρ₁ n) ∧ ∀ γ, ρ (s γ) = φ γ := by
  refine ⟨{ toFun := A hs ρ₁ φ, map_one' := A_one hs ρ₁ φ hφ, map_mul' := A_mul hs ρ₁ φ hφ },
    ⟨A_coe hs ρ₁ φ hφ, A_section hs ρ₁ φ⟩, ?_⟩
  rintro ρ' ⟨h1, h2⟩
  refine MonoidHom.ext fun g => ?_
  show ρ' g = A hs ρ₁ φ g
  calc ρ' g = ρ' (((⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ : N) : P) * s (QuotientGroup.mk g)) :=
        congrArg ρ' (decomp hs g)
    _ = A hs ρ₁ φ g := by rw [map_mul, h1, h2]; rfl

theorem morphisms (hs : ∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ)
    {W : Type} [AddCommGroup W] [Module k W] (ρ : P →* Module.End k V) (σ : P →* Module.End k W)
    (f : V →ₗ[k] W) :
    (∀ (g : P) (v : V), f (ρ g v) = σ g (f v)) ↔
      ((∀ (n : N) (v : V), f (ρ n v) = σ n (f v)) ∧ ∀ (γ : P ⧸ N) (v : V), f (ρ (s γ) v) = σ (s γ) (f v)) := by
  constructor
  · intro H
    exact ⟨fun n v => H n v, fun γ v => H (s γ) v⟩
  · rintro ⟨H1, H2⟩ g v
    have e1 : ρ g = ρ ((⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ : N) : P) * ρ (s (QuotientGroup.mk g)) := by
      rw [← map_mul]; exact congrArg ρ (decomp hs g)
    have e2 : σ g = σ ((⟨g * (s (QuotientGroup.mk g))⁻¹, nu_mem hs g⟩ : N) : P) * σ (s (QuotientGroup.mk g)) := by
      rw [← map_mul]; exact congrArg σ (decomp hs g)
    rw [e1, e2, Module.End.mul_apply, Module.End.mul_apply, H1, H2]

end OMA.P149718

open OMA.P149718 in
theorem OMA.solution : type_of% @OMA.S_mo_149718.main := by
  intro k _ P _ N _ s hs
  refine ⟨⟨fun γ n => ⟨⟨_, conj_mem γ n⟩, rfl⟩, fun γ δ => ⟨⟨_, coc_mem hs γ δ⟩, rfl⟩, ⟨⟨_, sone_mem hs⟩, rfl⟩⟩, ?_⟩
  intro V _ _ ρ₁
  exact ⟨fun ρ h => restrict ρ₁ ρ h, fun φ hφ => effective hs ρ₁ φ hφ, fun W _ _ ρ σ f => morphisms hs ρ σ f⟩
