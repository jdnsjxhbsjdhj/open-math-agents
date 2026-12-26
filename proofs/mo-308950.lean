import OMAStatements.S_mo_308950

open OMA.S_mo_308950

namespace OMA.P308950

/-- The product of the classes of the entries, as a homomorphism. -/
def P (G : Type) [Group G] (d : ℕ) : (Fin d → G) →* Abelianization G where
  toFun f := ∏ i, Abelianization.of (f i)
  map_one' := by simp
  map_mul' f g := by simp [Finset.prod_mul_distrib]

theorem P_single (G : Type) [Group G] (d : ℕ) (i : Fin d) (g : G) :
    P G d (Pi.mulSingle i g) = Abelianization.of g := by
  show ∏ j, Abelianization.of ((Pi.mulSingle i g : Fin d → G) j) = Abelianization.of g
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, map_one]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem part1 (G A : Type) [Group G] [CommGroup A] (χ : G →* A) :
    ∃! χ' : Abelianization G →* A, χ = χ'.comp Abelianization.of := by
  refine ⟨Abelianization.lift χ, MonoidHom.ext fun g => rfl, ?_⟩
  intro χ' h
  have h' : χ = χ'.comp Abelianization.of := h
  apply Abelianization.hom_ext
  rw [← h']
  exact MonoidHom.ext fun g => rfl

theorem part2 (G H : Type) [Group G] [Group H] (d : ℕ) (hd : 2 ≤ d)
    (ψ : (Fin d → G) →* H) (hψ : ∀ (σ : Equiv.Perm (Fin d)) (f : Fin d → G), ψ (f ∘ σ) = ψ f) :
    ∃! χ : Abelianization G →* H, ∀ f : Fin d → G, ψ f = χ (∏ i, Abelianization.of (f i)) := by
  -- the place of the entry does not matter
  have hsw : ∀ (i j : Fin d) (g : G),
      ψ (Pi.mulSingle i g : Fin d → G) = ψ (Pi.mulSingle j g : Fin d → G) := by
    intro i j g
    have h := hψ (Equiv.swap i j) (Pi.mulSingle i g)
    have e : (Pi.mulSingle i g : Fin d → G) ∘ (Equiv.swap i j) = Pi.mulSingle j g := by
      funext k
      simp only [Function.comp_apply, Pi.mulSingle_apply]
      by_cases hk : k = j
      · rw [hk, Equiv.swap_apply_right, if_pos rfl, if_pos rfl]
      · rw [if_neg hk, if_neg]
        intro h2
        apply hk
        have h3 := congrArg (Equiv.swap i j) h2
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h3
        exact h3
    exact h.symm.trans (congrArg ψ e)
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin d, i0 ≠ i1 := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    intro h
    have h2 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  obtain ⟨χ0, hχ0⟩ : ∃ χ0 : G →* H, ∀ g : G, χ0 g = ψ (Pi.mulSingle i0 g : Fin d → G) :=
    ⟨ψ.comp (MonoidHom.mulSingle (fun _ : Fin d => G) i0), fun g => rfl⟩
  -- entries at two different places commute
  have hcomm : ∀ g h : G, χ0 g * χ0 h = χ0 h * χ0 g := by
    intro g h
    calc χ0 g * χ0 h
        = ψ (Pi.mulSingle i0 g : Fin d → G) * ψ (Pi.mulSingle i1 h : Fin d → G) := by
          rw [hχ0 g, hχ0 h, hsw i0 i1 h]
      _ = ψ ((Pi.mulSingle i0 g : Fin d → G) * (Pi.mulSingle i1 h : Fin d → G)) := (map_mul ψ _ _).symm
      _ = ψ ((Pi.mulSingle i1 h : Fin d → G) * (Pi.mulSingle i0 g : Fin d → G)) :=
          congrArg ψ (Pi.mulSingle_commute (f := fun _ : Fin d => G) h01 g h).eq
      _ = ψ (Pi.mulSingle i1 h : Fin d → G) * ψ (Pi.mulSingle i0 g : Fin d → G) := map_mul ψ _ _
      _ = χ0 h * χ0 g := by rw [hχ0 g, hχ0 h, hsw i0 i1 h]
  have hker : commutator G ≤ χ0.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    simp only [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
    rw [hcomm a b]
    group
  obtain ⟨χ, hχ⟩ : ∃ χ : Abelianization G →* H, ∀ g : G, χ (Abelianization.of g) = χ0 g :=
    ⟨QuotientGroup.lift (commutator G) χ0 hker, fun g => rfl⟩
  have hfac : ∀ f : Fin d → G, ψ f = χ (P G d f) := by
    have hh : ψ = χ.comp (P G d) := by
      refine MonoidHom.pi_ext (M := fun _ : Fin d => G) ?_
      intro i x
      show ψ (Pi.mulSingle i x : Fin d → G) = χ (P G d (Pi.mulSingle i x))
      rw [P_single, hχ, hχ0]
      exact hsw i i0 x
    intro f
    exact DFunLike.congr_fun hh f
  refine ⟨χ, hfac, ?_⟩
  intro χ' hχ'
  have hχ'2 : ∀ f : Fin d → G, ψ f = χ' (P G d f) := hχ'
  apply Abelianization.hom_ext
  apply MonoidHom.ext
  intro g
  show χ' (Abelianization.of g) = χ (Abelianization.of g)
  rw [hχ, hχ0, hχ'2 (Pi.mulSingle i0 g), P_single]

theorem part3 (G H : Type) [Group G] [Group H] (d : ℕ) (χ : Abelianization G →* H) :
    ∃ ψ : (Fin d → G) →* H, (∀ (σ : Equiv.Perm (Fin d)) (f : Fin d → G), ψ (f ∘ σ) = ψ f) ∧
      ∀ f : Fin d → G, ψ f = χ (∏ i, Abelianization.of (f i)) := by
  refine ⟨χ.comp (P G d), ?_, fun f => rfl⟩
  intro σ f
  exact congrArg χ (Equiv.prod_comp σ (fun i => Abelianization.of (f i)))

theorem part4 : ∃ ψ : (Fin 1 → Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin 3),
    (∀ (σ : Equiv.Perm (Fin 1)) (f : Fin 1 → Equiv.Perm (Fin 3)), ψ (f ∘ σ) = ψ f) ∧
    ¬ ∃ χ : Abelianization (Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin 3),
      ∀ f : Fin 1 → Equiv.Perm (Fin 3), ψ f = χ (∏ i, Abelianization.of (f i)) := by
  refine ⟨Pi.evalMonoidHom (fun _ : Fin 1 => Equiv.Perm (Fin 3)) 0, ?_, ?_⟩
  · intro σ f
    show f (σ 0) = f 0
    rw [Subsingleton.elim (σ 0) 0]
  · rintro ⟨χ, hχ⟩
    have key : ∀ a : Equiv.Perm (Fin 3), χ (Abelianization.of a) = a := by
      intro a
      have h := hχ (fun _ => a)
      have h2 : (∏ _i : Fin 1, Abelianization.of a) = Abelianization.of a := by simp
      exact (h.trans (congrArg χ h2)).symm
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
      intro h
      have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
          (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 := by rw [h]
      exact absurd h0 (by decide)
    apply hne
    calc Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
        = χ (Abelianization.of (Equiv.swap (0 : Fin 3) 1)) * χ (Abelianization.of (Equiv.swap (1 : Fin 3) 2)) := by
          rw [key, key]
      _ = χ (Abelianization.of (Equiv.swap (0 : Fin 3) 1) * Abelianization.of (Equiv.swap (1 : Fin 3) 2)) :=
          (map_mul χ _ _).symm
      _ = χ (Abelianization.of (Equiv.swap (1 : Fin 3) 2) * Abelianization.of (Equiv.swap (0 : Fin 3) 1)) :=
          congrArg χ (mul_comm _ _)
      _ = χ (Abelianization.of (Equiv.swap (1 : Fin 3) 2)) * χ (Abelianization.of (Equiv.swap (0 : Fin 3) 1)) :=
          map_mul χ _ _
      _ = Equiv.swap 1 2 * Equiv.swap 0 1 := by rw [key, key]

end OMA.P308950

theorem OMA.solution : type_of% @OMA.S_mo_308950.main :=
  ⟨OMA.P308950.part1, OMA.P308950.part2, OMA.P308950.part3, OMA.P308950.part4⟩
