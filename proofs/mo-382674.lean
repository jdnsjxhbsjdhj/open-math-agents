import OMAStatements.S_mo_382674

/-!
# Genus zero descendent invariants are determined by the primary ones

Source: https://mathoverflow.net/questions/382674
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Induction on the total descendent degree d of the insertions. With at least three insertions
and d positive, the topological recursion relation writes the invariant through invariants of
smaller total degree; with d = 0 these are the primary invariants. With two, one or no
insertions and a nonzero curve class, the divisor equation for a divisor class pairing
nontrivially with the class expresses the invariant through one with one more insertion and
the same degree, and through invariants of smaller degree. In class zero these are unstable.
-/

open OMA.S_mo_382674

/-- Total descendent degree of a multiset of insertions. -/
private def dg {ι : Type} (T : Multiset (ℕ × ι)) : ℕ := (T.map Prod.fst).sum

private lemma dg_cons {ι : Type} (k : ℕ) (a : ι) (T : Multiset (ℕ × ι)) :
    dg ((k, a) ::ₘ T) = k + dg T := by
  simp [dg]

private lemma dg_cons' {ι : Type} (x : ℕ × ι) (T : Multiset (ℕ × ι)) :
    dg (x ::ₘ T) = x.1 + dg T := by
  simp [dg]

private lemma dg_add {ι : Type} (S T : Multiset (ℕ × ι)) : dg (S + T) = dg S + dg T := by
  simp [dg]

/-- At least three insertions: recursion relation or primary data. -/
private lemma step_large {ι B R : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid B]
    [Finset.HasAntidiagonal B] [Field R]
    (g : ι → ι → R) (N N' : B → Multiset (ℕ × ι) → R)
    (hT : TRR g N) (hT' : TRR g N')
    (hprim : ∀ (β : B) (T : Multiset (ℕ × ι)), 3 ≤ Multiset.card T → (∀ x ∈ T, x.1 = 0) →
      N β T = N' β T)
    (d : ℕ) (ih : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T < d → N β T = N' β T)
    (β : B) (T : Multiset (ℕ × ι)) (hd : dg T = d) (hc : 3 ≤ Multiset.card T) :
    N β T = N' β T := by
  by_cases hall : ∀ x ∈ T, x.1 = 0
  · exact hprim β T hc hall
  · obtain ⟨x, hx'⟩ := not_forall.mp hall
    obtain ⟨hx, hx0⟩ := Classical.not_imp.mp hx'
    obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons] at hc
    obtain ⟨y, T2, rfl⟩ : ∃ y T2, T1 = y ::ₘ T2 := by
      have hne : T1 ≠ 0 := by
        intro h
        rw [h] at hc
        simp at hc
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨T2, h2⟩ := Multiset.exists_cons_of_mem hy
      exact ⟨y, T2, h2⟩
    rw [Multiset.card_cons] at hc
    obtain ⟨z, S, rfl⟩ : ∃ z S, T2 = z ::ₘ S := by
      have hne : T2 ≠ 0 := by
        intro h
        rw [h] at hc
        simp at hc
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨S, h2⟩ := Multiset.exists_cons_of_mem hz
      exact ⟨z, S, h2⟩
    obtain ⟨k1, a⟩ := x
    obtain ⟨l, b⟩ := y
    obtain ⟨n, c⟩ := z
    have hk1 : k1 ≠ 0 := hx0
    obtain ⟨k, rfl⟩ : ∃ k, k1 = k + 1 := ⟨k1 - 1, by omega⟩
    rw [dg_cons, dg_cons, dg_cons] at hd
    rw [hT β k l n a b c S, hT' β k l n a b c S]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun q hq => ?_))
    rw [Multiset.mem_antidiagonal] at hq
    have hS : dg q.1 + dg q.2 = dg S := by
      rw [← dg_add, hq]
    refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
    have h1 : N p.1 ((k, a) ::ₘ (0, μ) ::ₘ q.1) = N' p.1 ((k, a) ::ₘ (0, μ) ::ₘ q.1) := by
      apply ih
      rw [dg_cons, dg_cons]
      omega
    have h2 : N p.2 ((0, ν) ::ₘ (l, b) ::ₘ (n, c) ::ₘ q.2) =
        N' p.2 ((0, ν) ::ₘ (l, b) ::ₘ (n, c) ::ₘ q.2) := by
      apply ih
      rw [dg_cons, dg_cons, dg_cons]
      omega
    rw [h1, h2]

/-- Fewer than three insertions: divisor equation, or instability in class zero. -/
private lemma step_down {ι B R : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid B]
    [Field R]
    (Dv : Set ι) (pair : ι → B → R) (m : ι → ι → ι → R) (N N' : B → Multiset (ℕ × ι) → R)
    (hpair : ∀ β : B, β ≠ 0 → ∃ D ∈ Dv, pair D β ≠ 0)
    (hD : DivisorEq Dv pair m N) (hD' : DivisorEq Dv pair m N')
    (hU : UnstableVanish N) (hU' : UnstableVanish N')
    (d : ℕ) (ih : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T < d → N β T = N' β T)
    (j : ℕ) (hj : j < 3)
    (hup : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → Multiset.card T = j + 1 →
      N β T = N' β T)
    (β : B) (T : Multiset (ℕ × ι)) (hd : dg T = d) (hc : Multiset.card T = j) :
    N β T = N' β T := by
  by_cases hβ : β = 0
  · subst hβ
    have hlt : Multiset.card T < 3 := by omega
    rw [hU T hlt, hU' T hlt]
  · obtain ⟨D, hDv, hne⟩ := hpair β hβ
    have e1 := hD D hDv β T (Or.inl hβ)
    have e2 := hD' D hDv β T (Or.inl hβ)
    have e3 : N β ((0, D) ::ₘ T) = N' β ((0, D) ::ₘ T) := by
      apply hup
      · rw [dg_cons, hd, zero_add]
      · rw [Multiset.card_cons, hc]
    have e4 : (T.map (fun x => if x.1 = 0 then (0 : R)
        else ∑ c : ι, m D x.2 c * N β ((x.1 - 1, c) ::ₘ T.erase x))).sum =
        (T.map (fun x => if x.1 = 0 then (0 : R)
        else ∑ c : ι, m D x.2 c * N' β ((x.1 - 1, c) ::ₘ T.erase x))).sum := by
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x hx => ?_))
      by_cases hx0 : x.1 = 0
      · rw [if_pos hx0, if_pos hx0]
      · rw [if_neg hx0, if_neg hx0]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have hlt : dg ((x.1 - 1, c) ::ₘ T.erase x) < d := by
          have h5 : dg (x ::ₘ T.erase x) = d := by
            rw [Multiset.cons_erase hx, hd]
          rw [dg_cons'] at h5
          rw [dg_cons]
          omega
        rw [ih β _ hlt]
    have key : pair D β * N β T = pair D β * N' β T := by
      linear_combination e3 - e1 + e2 - e4
    exact mul_left_cancel₀ hne key

theorem OMA.solution : type_of% @OMA.S_mo_382674.main := by
  intro ι B R _ _ _ _ _ g Dv pair m N N' hpair hT hD hU hT' hD' hU' hprim
  have key : ∀ d : ℕ, ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → N β T = N' β T := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
      have ih : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T < d → N β T = N' β T :=
        fun β T h => IH (dg T) h β T rfl
      have h3 : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → 3 ≤ Multiset.card T →
          N β T = N' β T :=
        fun β T hd hc => step_large g N N' hT hT' hprim d ih β T hd hc
      have h2 : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → Multiset.card T = 2 →
          N β T = N' β T :=
        fun β T hd hc => step_down Dv pair m N N' hpair hD hD' hU hU' d ih 2 (by omega)
          (fun β' T' hd' hc' => h3 β' T' hd' (by omega)) β T hd hc
      have h1 : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → Multiset.card T = 1 →
          N β T = N' β T :=
        fun β T hd hc => step_down Dv pair m N N' hpair hD hD' hU hU' d ih 1 (by omega)
          (fun β' T' hd' hc' => h2 β' T' hd' (by omega)) β T hd hc
      have h0 : ∀ (β : B) (T : Multiset (ℕ × ι)), dg T = d → Multiset.card T = 0 →
          N β T = N' β T :=
        fun β T hd hc => step_down Dv pair m N N' hpair hD hD' hU hU' d ih 0 (by omega)
          (fun β' T' hd' hc' => h1 β' T' hd' (by omega)) β T hd hc
      intro β T hd
      by_cases c3 : 3 ≤ Multiset.card T
      · exact h3 β T hd c3
      · by_cases c2 : Multiset.card T = 2
        · exact h2 β T hd c2
        · by_cases c1 : Multiset.card T = 1
          · exact h1 β T hd c1
          · exact h0 β T hd (by omega)
  intro β T
  exact key (dg T) β T rfl
