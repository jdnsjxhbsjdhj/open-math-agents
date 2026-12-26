import OMAStatements.S_mo_365505

open OMA.S_mo_365505

theorem OMA.solution : type_of% @OMA.S_mo_365505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ X x
    refine Quotient.inductionOn x (fun ⟨θ, f⟩ => ?_)
    change Quotient.mk (indSetoid n X) (0 + θ, f) = Quotient.mk (indSetoid n X) (θ, f)
    rw [zero_add]
  · intro n _ X φ ψ x
    refine Quotient.inductionOn x (fun ⟨θ, f⟩ => ?_)
    change Quotient.mk (indSetoid n X) ((φ + ψ) + θ, f) =
           Quotient.mk (indSetoid n X) (φ + (ψ + θ), f)
    rw [add_assoc]
  · intro n _ X k f
    change Quotient.mk (indSetoid n X) (0, cyclicShift k f) =
           Quotient.mk (indSetoid n X) (cyclicEmbed n k + 0, f)
    apply Quotient.sound
    refine ⟨-k, ?_, ?_⟩
    · simp only [add_zero]
      have h0 : cyclicEmbed n k + cyclicEmbed n (-k) = 0 := by
        simp only [cyclicEmbed]
        rw [← QuotientAddGroup.mk_add]
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        by_cases hk : k = 0
        · subst hk; simp
        · have hpos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
          have hval : (-k).val = n - k.val := by
            rw [ZMod.neg_val, if_neg hk]
          rw [hval]
          have hle : k.val ≤ n := Nat.le_of_lt (ZMod.val_lt k)
          have hsum : (k.val : ℝ) / (n : ℝ) + ((n - k.val : ℕ) : ℝ) / (n : ℝ) = 1 := by
            rw [Nat.cast_sub hle]
            field_simp [hpos.ne']
            ring
          rw [hsum]
          exact ⟨1, by simp⟩
      exact h0.symm
    · funext i
      dsimp only [cyclicShift]
      congr 1; apply Fin.ext; dsimp only
      by_cases hk : k = 0
      · subst hk; simp [Nat.mod_eq_of_lt i.isLt]
      · have hval : (-k).val = n - k.val := by
          rw [ZMod.neg_val, if_neg hk]
        rw [hval]
        have hlt : k.val < n := ZMod.val_lt k
        have h1 : ((i.val + (n - k.val)) % n + k.val) % n =
            (i.val + (n - k.val) + k.val) % n := by simp [Nat.add_mod]
        rw [h1, show i.val + (n - k.val) + k.val = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · intro n _ X Y _ φ heq
    let Φ : IndS1 n X → Y :=
      Quotient.lift
        (fun a => a.1 +ᵥ φ a.2)
        (by
          rintro ⟨θ1, f1⟩ ⟨θ2, f2⟩ ⟨k, hθ, hf⟩
          dsimp only at hθ hf ⊢
          rw [hθ, hf, heq k f1, add_vadd])
    refine ⟨Φ, ⟨?_, ?_⟩, ?_⟩
    · intro θ x
      refine Quotient.inductionOn x (fun ⟨ψ, f⟩ => ?_)
      change (θ + ψ) +ᵥ φ f = θ +ᵥ (ψ +ᵥ φ f)
      rw [add_vadd]
    · intro f
      change (0 : AddCircle (1 : ℝ)) +ᵥ φ f = φ f
      rw [zero_vadd]
    · intro Ψ ⟨hΨeq, hΨincl⟩
      funext x
      refine Quotient.inductionOn x (fun ⟨θ, f⟩ => ?_)
      have h1 : Quotient.mk (indSetoid n X) (θ, f) = IndS1.vadd θ (IndS1.incl f) := by
        change Quotient.mk (indSetoid n X) (θ, f) = Quotient.mk (indSetoid n X) (θ + 0, f)
        rw [add_zero]
      rw [h1, hΨeq, hΨincl, ← h1]
      rfl
