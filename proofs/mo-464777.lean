import OMAStatements.S_mo_464777
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Countable.Defs
import Mathlib.Logic.Denumerable

namespace OMA.P_mo_464777

open OMA.S_mo_464777
open scoped Cardinal

private abbrev Strat := List ℕ → ℕ

private def playI (σ : Strat) (g : ℕ → ℕ) : ℕ → ℕ
  | k =>
    if k % 2 = 0 then
      σ (List.ofFn fun i : Fin k => playI σ g i.1)
    else
      g (k / 2)

private lemma playI_even (σ : Strat) (g : ℕ → ℕ) (n : ℕ) :
    playI σ g (2 * n) = σ (List.ofFn fun i : Fin (2 * n) => playI σ g i.1) := by
  rw [playI]
  have hmod : (2 * n) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]

private lemma playI_odd (σ : Strat) (g : ℕ → ℕ) (n : ℕ) :
    playI σ g (2 * n + 1) = g n := by
  rw [playI]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private lemma playI_inj (σ : Strat) : Function.Injective (playI σ) := by
  intro g₁ g₂ h
  funext n
  have := congrFun h (2 * n + 1)
  rwa [playI_odd, playI_odd] at this

private def playII (τ : Strat) (f : ℕ → ℕ) : ℕ → ℕ
  | k =>
    if k % 2 = 0 then
      f (k / 2)
    else
      τ (List.ofFn fun i : Fin k => playII τ f i.1)

private lemma playII_even (τ : Strat) (f : ℕ → ℕ) (n : ℕ) :
    playII τ f (2 * n) = f n := by
  rw [playII]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private lemma playII_odd (τ : Strat) (f : ℕ → ℕ) (n : ℕ) :
    playII τ f (2 * n + 1) = τ (List.ofFn fun i : Fin (2 * n + 1) => playII τ f i.1) := by
  rw [playII]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]

private lemma playII_inj (τ : Strat) : Function.Injective (playII τ) := by
  intro f₁ f₂ h
  funext n
  have := congrFun h (2 * n)
  rwa [playII_even, playII_even] at this

private lemma mk_strat_eq : #(Strat) = #(ℕ → ℕ) := by
  have : Infinite (List ℕ) :=
    Infinite.of_injective (fun n : ℕ => [n]) (fun _ _ h => by simpa using h)
  have e : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)
  exact Cardinal.mk_congr (Equiv.arrowCongr e (Equiv.refl ℕ))

private lemma aleph0_le_mk_strat : ℵ₀ ≤ #(Strat) := by
  rw [mk_strat_eq]
  have h : Function.Injective (fun n : ℕ => fun _ : ℕ => n) := fun _ _ h => congrFun h 0
  calc ℵ₀ = #ℕ := Cardinal.mk_nat.symm
    _ ≤ #(ℕ → ℕ) := Cardinal.mk_le_of_injective h

private lemma exists_not_mem_of_lt {h : (ℕ → ℕ) → (ℕ → ℕ)} (hh : Function.Injective h)
    {S : Set (ℕ → ℕ)} (hS : #S < #(Strat)) : ∃ x, h x ∉ S := by
  by_contra hall
  push Not at hall
  have hle : #(ℕ → ℕ) ≤ #S :=
    Cardinal.mk_le_of_injective (f := fun x => (⟨h x, hall x⟩ : S)) fun _ _ hab =>
      hh (congrArg Subtype.val hab)
  rw [← mk_strat_eq] at hle
  exact not_lt_of_ge hle hS

lemma not_AD
    (hAD : ∀ payoff : Set (ℕ → ℕ),
      (∃ σ : List ℕ → ℕ,
        ∀ play : ℕ → ℕ,
          (∀ n, play (2 * n) =
            σ (List.ofFn fun i : Fin (2 * n) => play i)) →
          play ∈ payoff) ∨
      (∃ τ : List ℕ → ℕ,
        ∀ play : ℕ → ℕ,
          (∀ n, play (2 * n + 1) =
            τ (List.ofFn fun i : Fin (2 * n + 1) => play i)) →
          play ∉ payoff)) : False := by
  classical
  set κ : Cardinal.{0} := #Strat
  have hκ_inf : ℵ₀ ≤ κ := aleph0_le_mk_strat
  obtain ⟨r, hr_wo, hr_type⟩ := Cardinal.exists_ord_eq Strat
  have : IsWellOrder Strat r := hr_wo
  have hwf : WellFounded r := hr_wo.wf
  have hpred_lt : ∀ α : Strat, #{β : Strat // r β α} < κ := by
    intro α
    have hlt : Ordinal.typein r α < κ.ord := by
      rw [hr_type]
      exact Ordinal.typein_lt_type r α
    have hcard : (Ordinal.typein r α).card < κ := Cardinal.lt_ord.mp hlt
    simpa [Ordinal.card_typein] using hcard
  let step : ∀ α : Strat, (∀ β : Strat, r β α → (ℕ → ℕ) × (ℕ → ℕ)) → (ℕ → ℕ) × (ℕ → ℕ) :=
    fun α prev =>
      let prevX : Set (ℕ → ℕ) := Set.range fun β : {β : Strat // r β α} => (prev β.1 β.2).1
      let prevY : Set (ℕ → ℕ) := Set.range fun β : {β : Strat // r β α} => (prev β.1 β.2).2
      have hX_lt : #prevX < κ := lt_of_le_of_lt Cardinal.mk_range_le (hpred_lt α)
      have hy_ex : ∃ g, playI α g ∉ prevX := exists_not_mem_of_lt (playI_inj α) hX_lt
      let y : ℕ → ℕ := playI α (Classical.choose hy_ex)
      have hY_lt : #(insert y prevY : Set (ℕ → ℕ)) < κ := by
        have h1 : #prevY < κ := lt_of_le_of_lt Cardinal.mk_range_le (hpred_lt α)
        calc #(insert y prevY : Set (ℕ → ℕ)) ≤ #prevY + 1 := Cardinal.mk_insert_le
          _ < κ := Cardinal.add_lt_of_lt hκ_inf h1 (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ_inf)
      have hx_ex : ∃ f, playII α f ∉ (insert y prevY : Set (ℕ → ℕ)) :=
        exists_not_mem_of_lt (playII_inj α) hY_lt
      let x : ℕ → ℕ := playII α (Classical.choose hx_ex)
      (x, y)
  have hstep_spec : ∀ (α : Strat) (prev : ∀ β : Strat, r β α → (ℕ → ℕ) × (ℕ → ℕ)),
      (∃ g, (step α prev).2 = playI α g) ∧
      (∀ β (h : r β α), (step α prev).2 ≠ (prev β h).1) ∧
      (∃ f, (step α prev).1 = playII α f) ∧
      (step α prev).1 ≠ (step α prev).2 ∧
      (∀ β (h : r β α), (step α prev).1 ≠ (prev β h).2) := by
    intro α prev
    dsimp only [step]
    set prevX : Set (ℕ → ℕ) := Set.range fun β : {β : Strat // r β α} => (prev β.1 β.2).1
    set prevY : Set (ℕ → ℕ) := Set.range fun β : {β : Strat // r β α} => (prev β.1 β.2).2
    have hX_lt : #prevX < κ := lt_of_le_of_lt Cardinal.mk_range_le (hpred_lt α)
    have hy_ex : ∃ g, playI α g ∉ prevX := exists_not_mem_of_lt (playI_inj α) hX_lt
    have hy_notmem : playI α (Classical.choose hy_ex) ∉ prevX := Classical.choose_spec hy_ex
    set y : ℕ → ℕ := playI α (Classical.choose hy_ex)
    have hY_lt : #(insert y prevY : Set (ℕ → ℕ)) < κ := by
      have h1 : #prevY < κ := lt_of_le_of_lt Cardinal.mk_range_le (hpred_lt α)
      calc #(insert y prevY : Set (ℕ → ℕ)) ≤ #prevY + 1 := Cardinal.mk_insert_le
        _ < κ := Cardinal.add_lt_of_lt hκ_inf h1 (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ_inf)
    have hx_ex : ∃ f, playII α f ∉ (insert y prevY : Set (ℕ → ℕ)) :=
      exists_not_mem_of_lt (playII_inj α) hY_lt
    have hx_notmem : playII α (Classical.choose hx_ex) ∉ (insert y prevY : Set (ℕ → ℕ)) :=
      Classical.choose_spec hx_ex
    refine ⟨⟨_, rfl⟩, fun β hβα heq => hy_notmem ⟨⟨β, hβα⟩, heq.symm⟩, ⟨_, rfl⟩,
      fun heq => hx_notmem (Set.mem_insert_iff.mpr (Or.inl heq)),
      fun β hβα heq => hx_notmem (Set.mem_insert_iff.mpr (Or.inr ⟨⟨β, hβα⟩, heq.symm⟩))⟩
  let choose : Strat → (ℕ → ℕ) × (ℕ → ℕ) := hwf.fix step
  have hspec : ∀ α : Strat,
      (∃ g, (choose α).2 = playI α g) ∧
      (∀ β, r β α → (choose α).2 ≠ (choose β).1) ∧
      (∃ f, (choose α).1 = playII α f) ∧
      (choose α).1 ≠ (choose α).2 ∧
      (∀ β, r β α → (choose α).1 ≠ (choose β).2) := by
    intro α
    rw [show choose α = step α (fun β _ => choose β) from hwf.fix_eq step α]
    exact hstep_spec α (fun β _ => choose β)
  let payoff : Set (ℕ → ℕ) := Set.range fun α : Strat => (choose α).1
  rcases hAD payoff with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · obtain ⟨⟨g, hg⟩, hne_lt, _, _, _⟩ := hspec σ
    have hmem : (choose σ).2 ∈ payoff := by
      apply hσ
      intro n
      rw [hg, playI_even]
    rcases hmem with ⟨β, hβ⟩
    rcases trichotomous_of r β σ with hlt | heq | hgt
    · exact hne_lt β hlt hβ.symm
    · subst heq
      exact (hspec β).2.2.2.1 hβ
    · exact (hspec β).2.2.2.2 σ hgt hβ
  · obtain ⟨_, _, ⟨f, hf⟩, _, _⟩ := hspec τ
    have hnotmem : (choose τ).1 ∉ payoff := by
      apply hτ
      intro n
      rw [hf, playII_odd]
    exact hnotmem ⟨τ, rfl⟩

end OMA.P_mo_464777

theorem OMA.solution : type_of% @OMA.S_mo_464777.main := by
  intro S _ _ _ _
  exact False.elim (OMA.P_mo_464777.not_AD S.ADplus.2)
