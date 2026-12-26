import OMAStatements.S_mo_179590

open OMA.S_mo_179590 Ordinal

namespace OMA.P179590

theorem part1 (M : Set (Ordinal.{0} → Ordinal.{0})) (α : Ordinal.{0}) (hM : CountablyClosed M) (h0 : ω < α)
    (h : RegularIn M α) (s : ℕ → Ordinal.{0}) (hs : ∀ n, s n < α) : ∃ δ < α, ∀ n, s n < δ := by
  obtain ⟨f, hf, e⟩ := hM s
  obtain ⟨δ, h1, h2⟩ := h ω h0 f hf (by
    intro γ hγ
    obtain ⟨n, rfl⟩ := lt_omega0.1 hγ
    rw [e]; exact hs n)
  exact ⟨δ, h1, fun n => by rw [← e]; exact h2 n (natCast_lt_omega0 n)⟩

theorem countable_iio {β : Ordinal.{0}} (h : β < ω_ 1) : Countable (Set.Iio β) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0, ← Cardinal.lt_aleph_one_iff,
    ← Cardinal.lt_ord, Cardinal.ord_aleph]
  exact h

theorem regular_omega : RegularIn Set.univ ω := by
  intro β hβ f _ hf
  obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
  clear hβ
  induction n with
  | zero => exact ⟨0, omega0_pos, fun γ hγ => absurd hγ (by simp)⟩
  | succ n ih =>
    have hs : ((n + 1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal.{0}) := by
      rw [Nat.cast_succ, Ordinal.add_one_eq_succ]
    rw [hs] at hf ⊢
    obtain ⟨δ, h1, h2⟩ := ih fun γ hγ => hf γ (hγ.trans (Order.lt_succ _))
    refine ⟨max δ (Order.succ (f n)), max_lt h1 (isSuccLimit_omega0.succ_lt (hf _ (Order.lt_succ _))), fun γ hγ => ?_⟩
    rcases (Order.lt_succ_iff.1 hγ).lt_or_eq with h | rfl
    · exact (h2 γ h).trans_le (le_max_left _ _)
    · exact (Order.lt_succ _).trans_le (le_max_right _ _)

theorem regular_omega_one : RegularIn Set.univ (ω_ 1) := by
  intro β hβ f _ hf
  have := countable_iio hβ
  have h1 : ⨆ γ : Set.Iio β, Order.succ (f γ.1) < ω_ 1 :=
    Ordinal.iSup_lt_omega_one fun γ => (Cardinal.isSuccLimit_omega 1).succ_lt (hf γ.1 γ.2)
  refine ⟨_, h1, fun γ hγ => ?_⟩
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun γ : Set.Iio β => Order.succ (f γ.1)) ⟨γ, hγ⟩)

theorem part3 (M : Set (Ordinal.{0} → Ordinal.{0})) (α : Ordinal.{0}) (hM : CountablyClosed M)
    (h : RegularIn M α) (h0 : ω ≤ α) (h1 : α ≤ ω_ 1) : RegularIn Set.univ α := by
  rcases h0.eq_or_lt with rfl | h0
  · exact regular_omega
  rcases h1.eq_or_lt with rfl | h1
  · exact regular_omega_one
  exfalso
  have := countable_iio h1
  have : Nonempty (Set.Iio α) := ⟨⟨ω, h0⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (Set.Iio α)
  obtain ⟨δ, h2, h3⟩ := part1 M α hM h0 h (fun n => (s n).1) fun n => (s n).2
  obtain ⟨n, hn⟩ := hs ⟨δ, h2⟩
  have := h3 n
  rw [hn] at this
  exact lt_irrefl _ this

theorem half {P : Type} [Preorder P] {M : Set (Ordinal.{0} → Ordinal.{0})} {κ l : Ordinal.{0}} {f g : Ordinal.{0} → P}
    (hg : ∀ ζ < l, ∀ ζ' < ζ, ¬ g ζ ≤ g ζ') (h1 : ∃ h ∈ M, ∀ ξ < κ, h ξ < l ∧ f ξ ≤ g (h ξ))
    (h2 : ∃ h ∈ M, ∀ ζ < l, h ζ < κ ∧ g ζ ≤ f (h ζ)) (hl : RegularIn M l) : ¬ κ < l := by
  intro hlt
  obtain ⟨h, hM, hh⟩ := h1
  obtain ⟨k, _, hk⟩ := h2
  obtain ⟨δ, h3, h4⟩ := hl κ hlt h hM fun ξ hξ => (hh ξ hξ).1
  have h5 := hk δ h3
  exact hg δ h3 _ (h4 _ h5.1) (h5.2.trans (hh _ h5.1).2)

end OMA.P179590

open OMA.P179590 in
theorem OMA.solution : type_of% @OMA.S_mo_179590.main := by
  refine ⟨part1, fun M α h N hN n β hβ f hf => h n β hβ f (hN n hf), fun M α hM h h01 => ⟨?_, fun n => ?_⟩, ?_⟩
  · intro s
    refine ⟨fun o => s (Cardinal.toNat o.card), Set.mem_univ _, fun n => by simp⟩
  · exact part3 (M n) (α n) (hM n) (h n) (h01 n).1 (h01 n).2
  · intro P _ M κ l f g hf hg h1 h2 hκ hl
    rcases lt_trichotomy κ l with h | h | h
    · exact absurd h (half hg h1 h2 hl)
    · exact h
    · exact absurd h (half hf h2 h1 hκ)
