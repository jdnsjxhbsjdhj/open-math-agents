import OMAStatements.S_mo_251550

open OMA.S_mo_251550

private def q (P : ℕ → Bool) (x : ℕ) : Bool :=
  match x with
  | 0 => true
  | n + 1 => prefixAll P n

private theorem qPrim {P : ℕ → Bool} (hp : Primrec P) : Primrec (q P) := by
  have aux : Primrec (prefixAll P) := by
    have hstep : Primrec₂ (fun (n : ℕ) (b : Bool) => b && P (n + 1)) :=
      Primrec.and.comp Primrec.snd (hp.comp (Primrec.succ.comp Primrec.fst))
    refine (Primrec.nat_rec₁ (P 0) hstep).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (P 0) (fun k b => b && P (k + 1)) n && P (n + 1)) =
        prefixAll P (n + 1)
      rw [ih, prefixAll]
  exact (Primrec.nat_casesOn₁ true aux).of_eq (fun n => by cases n <;> rfl)

private theorem twistedSound {P : ℕ → Bool}
    (h : holdsN (.ti (twistedOmegaSucc P) (q P))) : holdsN (.pi01 P) := by
  have hall : ∀ x, q P x = true := h (by
    intro x ih
    cases x with
    | zero => rfl
    | succ n =>
      change prefixAll P n = true
      by_contra hn
      have hn' : prefixAll P (n + 1) ≠ true := by simp [prefixAll, hn]
      exact hn' (ih (n + 2) (by simp [twistedOmegaSucc, hn, hn'])))
  intro n
  cases n with
  | zero => exact hall 1
  | succ n =>
    have hn : prefixAll P (n + 1) = true := hall (n + 2)
    exact (Bool.and_eq_true_iff.mp hn).2

private theorem derivSound {T : Set OrdSent} (ht : ∀ ψ ∈ T, holdsN ψ)
    {φ : OrdSent} (h : Derives T φ) : holdsN φ := by
  induction h with
  | ax hm => exact ht _ hm
  | exfalso _ ih => exact False.elim ih
  | @ti_pullback r s P f g ran hp hg hr hm hl ho hi _ ih =>
    intro step x
    have hs : ∀ y, (∀ z, s z y → (if ran z then P (g z) else true) = true) →
        (if ran y then P (g y) else true) = true := by
      intro y hy
      by_cases hy' : ran y = true
      · obtain ⟨a, rfl⟩ := (hm y).mp hy'
        simp only [hy', if_true, hl]
        apply step
        intro b hb
        have hb' := hy (f b) ((ho b a).mp hb)
        have hbmem : ran (f b) = true := (hm _).mpr ⟨b, rfl⟩
        simpa only [hbmem, if_true, hl] using hb'
      · simp [hy']
    have hx := ih hs (f x)
    have hxmem : ran (f x) = true := (hm _).mpr ⟨x, rfl⟩
    simpa only [hxmem, if_true, hl] using hx
  | twisted_pi01 _ _ ih => exact twistedSound ih

private theorem strength (B : Set OrdSent) (r : ℕ → ℕ → Prop)
    (P : ℕ → Bool) (hp : Primrec P) : Derives (F B r) (.ti r P) :=
  .ax (Or.inr ⟨P, hp, rfl⟩)

private theorem mono (B : Set OrdSent) (r s : ℕ → ℕ → Prop)
    (f g : ℕ → ℕ) (ran : ℕ → Bool)
    (hg : Primrec g) (hr : Primrec ran)
    (hm : ∀ y, ran y = true ↔ ∃ x, f x = y)
    (hl : ∀ x, g (f x) = x)
    (ho : ∀ x y, r x y ↔ s (f x) (f y))
    (hi : ∀ x y, s y (f x) → ∃ z, f z = y)
    (φ : OrdSent) (h : Derives (F B r) φ) : Derives (F B s) φ := by
  induction h with
  | ax ha =>
    rcases ha with hb | ⟨P, hp, rfl⟩
    · exact .ax (Or.inl hb)
    · apply Derives.ti_pullback f g ran hp hg hr hm hl ho hi
      apply strength
      exact (hr.cond (hp.comp hg) (Primrec.const true)).of_eq
        (fun y => by cases hy : ran y <;> simp [hy])
  | exfalso _ ih => exact .exfalso ih
  | ti_pullback f' g' ran' hp hg' hr' hm' hl' ho' hi' _ ih =>
    exact .ti_pullback f' g' ran' hp hg' hr' hm' hl' ho' hi' ih
  | twisted_pi01 hp _ ih => exact .twisted_pi01 hp ih

private theorem omegaWf : WellFounded ordOmegaSucc := by
  have ha (n : ℕ) : Acc ordOmegaSucc (n + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      constructor
      intro y hy
      cases y with
      | zero => exact False.elim hy
      | succ m => exact ih m hy
  constructor
  intro x
  cases x with
  | zero =>
    constructor
    intro y hy
    cases y with
    | zero => exact False.elim hy
    | succ n => exact ha n
  | succ n => exact ha n

theorem OMA.solution : type_of% @OMA.S_mo_251550.main := by
  refine ⟨fun T φ ht h => derivSound ht h, ?_, strength, mono, ?_, ?_⟩
  · intro B r hb hw hd
    apply derivSound ?_ hd
    intro φ hφ
    rcases hφ with hφ | ⟨P, _, rfl⟩
    · exact hb _ hφ
    · intro step x
      exact hw.induction x step
  · intro B
    apply mono B ordOmega ordOmegaSucc Nat.succ Nat.pred (fun n => ! (n == 0))
    · exact Primrec.pred
    · exact Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))
    · intro y
      cases y <;> simp
    · intro x
      rfl
    · intro x y
      rfl
    · intro x y h
      cases y with
      | zero => exact False.elim h
      | succ z => exact ⟨z, rfl⟩
  · intro B P hp
    refine ⟨?_, ?_, ?_, .twisted_pi01 hp (strength _ _ _ (qPrim hp)), ?_⟩
    · intro a
      cases a <;> simp [twistedOmegaSucc]
    · intro a b c
      cases a <;> cases b <;> cases c <;> simp [twistedOmegaSucc]
      rename_i a b c
      cases ha : prefixAll P a <;> cases hb : prefixAll P b <;>
        cases hc : prefixAll P c <;> simp [ha, hb, hc] <;> omega
    · intro a b hab
      cases a <;> cases b <;> simp_all [twistedOmegaSucc]
      rename_i a b
      cases ha : prefixAll P a <;> cases hb : prefixAll P b <;>
        simp [ha, hb] <;> omega
    · intro h
      have ha (n : ℕ) : prefixAll P n = true := by
        induction n with
        | zero => exact h 0
        | succ n ih => simp [prefixAll, ih, h]
      have he (a b : ℕ) : twistedOmegaSucc P a b ↔ ordOmegaSucc a b := by
        cases a <;> cases b <;> simp [twistedOmegaSucc, ordOmegaSucc, ha]
      exact ⟨omegaWf.mono (fun a b hab => (he a b).mp hab), he⟩
