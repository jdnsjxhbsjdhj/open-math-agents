import OMAStatements.S_mo_385592

/-!
Source: https://mathoverflow.net/questions/385592
Credit: @Kay0k1

Games of length omega whose payoff depends only on the set of all moves played:
a player has a winning strategy exactly when the payoff side contains every nonempty countable set
closed under some finitary function. Determinacy is therefore equivalent to a club dichotomy.
-/

open OMA.S_mo_385592

namespace OMA.P385592

variable {X : Type}

def build (g : ℕ → List X → X) : ℕ → List X
  | 0 => []
  | n + 1 => build g n ++ [g n (build g n)]

def run (g : ℕ → List X → X) (n : ℕ) : X := g n (build g n)

lemma history_run (g : ℕ → List X → X) (n : ℕ) : history (run g) n = build g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : history (run g) (n + 1) = history (run g) n ++ [run g n] := by
      simp [history, List.range_succ]
    rw [this, ih]
    rfl

lemma run_eq (g : ℕ → List X → X) (n : ℕ) : run g n = g n (history (run g) n) := by
  rw [history_run]
  rfl

lemma closing [Nonempty X] (F : List X → X) :
    ∃ σ : List X → X, ∀ (f : ℕ → X) (r : ℕ), r < 2 →
      (∀ n, f (2 * n + r) = σ (history f (2 * n + r))) →
      ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f) → F l ∈ Set.range f := by
  classical
  obtain ⟨d, hd⟩ := exists_surjective_nat (List ℕ)
  refine ⟨fun h => F ((d (Nat.unpair (h.length / 2)).1).map
    (fun i => h.getD i (Classical.arbitrary X))), ?_⟩
  intro f r hr hf l hl
  have hidx : ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f) → ∃ I : List ℕ, I.map f = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a t ih =>
      intro h
      obtain ⟨i, hi⟩ := h a (by simp)
      obtain ⟨I, hI⟩ := ih (fun x hx => h x (by simp [hx]))
      exact ⟨i :: I, by simp [hi, hI]⟩
  obtain ⟨I, hI⟩ := hidx l hl
  obtain ⟨k, hk⟩ := hd I
  set n := Nat.pair k (I.sum + 1) with hn
  have hbig : ∀ i ∈ I, i < 2 * n + r := by
    intro i hi
    have h1 : i ≤ I.sum := List.le_sum_of_mem hi
    have h2 : I.sum + 1 ≤ n := Nat.right_le_pair _ _
    omega
  refine ⟨2 * n + r, ?_⟩
  rw [hf n]
  have hlen : (history f (2 * n + r)).length / 2 = n := by
    simp [history]
    omega
  simp only [hlen]
  have hu : (Nat.unpair n).1 = k := by rw [hn, Nat.unpair_pair]
  rw [hu, hk, ← hI]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := hbig i hi
  simp [history, List.getD_eq_getElem?_getD, hi']

lemma wins_iff [Nonempty X] (B : Set (Set X)) (r : ℕ) (hr : r < 2) :
    (∃ σ : List X → X, ∀ f : ℕ → X,
      (∀ n, f (2 * n + r) = σ (history f (2 * n + r))) → Set.range f ∈ B) ↔
    ContainsClub B := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun M hMc hMn hM => ?_⟩
    obtain ⟨e, he⟩ := hMc.exists_eq_range hMn
    let g : ℕ → List X → X := fun m h => if m % 2 = r then σ h else e (m / 2)
    have hmine : ∀ n, run g (2 * n + r) = σ (history (run g) (2 * n + r)) := by
      intro n
      rw [run_eq]
      have : (2 * n + r) % 2 = r := by omega
      simp only [g, this, if_true]
    have hmem : ∀ m, run g m ∈ M := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rw [run_eq]
        by_cases h : m % 2 = r
        · simp only [g, h, if_true]
          apply hM
          intro x hx
          simp only [history, List.mem_map, List.mem_range] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          exact ih i hi
        · simp only [g, h, if_false]
          rw [he]
          exact ⟨_, rfl⟩
    have hrange : Set.range (run g) = M := by
      apply Set.Subset.antisymm
      · rintro _ ⟨m, rfl⟩
        exact hmem m
      · intro x hx
        rw [he] at hx
        obtain ⟨k, rfl⟩ := hx
        refine ⟨2 * k + (1 - r), ?_⟩
        rw [run_eq]
        have h1 : ¬ (2 * k + (1 - r)) % 2 = r := by omega
        have h2 : (2 * k + (1 - r)) / 2 = k := by omega
        simp only [g, h1, if_false, h2]
    rw [← hrange]
    exact hσ _ hmine
  · rintro ⟨F, hF⟩
    obtain ⟨σ, hσ⟩ := closing F
    refine ⟨σ, fun f hf => ?_⟩
    exact hF _ (Set.countable_range f) (Set.range_nonempty f) (hσ f r hr hf)

end OMA.P385592

theorem OMA.solution : type_of% @OMA.S_mo_385592.main := by
  intro X _ A
  have h1 : IWins A ↔ ContainsClub A := by
    have := OMA.P385592.wins_iff A 0 (by omega)
    simpa only [IWins, Nat.add_zero] using this
  have h2 : IIWins A ↔ ContainsClub Aᶜ := by
    have := OMA.P385592.wins_iff Aᶜ 1 (by omega)
    exact this
  exact ⟨h1, h2, or_congr h1 h2⟩
