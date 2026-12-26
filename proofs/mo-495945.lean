import OMAStatements.S_mo_495945
import Mathlib

/-!
# Proof of mo-495945: Gale–Stewart Determinacy and Ordinal-Ranked Long Game Determinacy
-/

universe u

namespace OMA.P_mo_495945

open OMA.S_mo_495945

/-! ### Part 1: Gale–Stewart Open and Closed Determinacy -/

section GaleStewartProof

variable {A : Type u}

lemma playFromPrefix_succ (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (k : ℕ) :
    playFromPrefix σ τ n₀ p (k + 1) =
      Fin.snoc (playFromPrefix σ τ n₀ p k)
        (if (n₀ + k) % 2 = 0 then σ (n₀ + k) (playFromPrefix σ τ n₀ p k)
         else τ (n₀ + k) (playFromPrefix σ τ n₀ p k)) := rfl

lemma playFromPrefix_stable (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ (i : ℕ) (hi₁ : i < n₀ + k₁) (hi₂ : i < n₀ + k₂),
      playFromPrefix σ τ n₀ p k₂ ⟨i, hi₂⟩ = playFromPrefix σ τ n₀ p k₁ ⟨i, hi₁⟩ := by
  intro k₁ k₂ hle
  induction k₂, hle using Nat.le_induction with
  | base =>
    intro i hi₁ hi₂
    rfl
  | succ m hm ih =>
    intro i hi₁ hi₂
    have hi_m : i < n₀ + m := by omega
    rw [playFromPrefix_succ]
    have hcast : (⟨i, hi₂⟩ : Fin (n₀ + (m + 1))) = Fin.castSucc ⟨i, hi_m⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
    exact ih i hi₁ hi_m

lemma playFrom_prefix_eq (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (k : ℕ)
    (i : ℕ) (hi : i < n₀ + k) :
    playFrom σ τ n₀ p i = playFromPrefix σ τ n₀ p k ⟨i, hi⟩ := by
  unfold playFrom
  by_cases hle : i + 1 ≤ k
  · exact (playFromPrefix_stable σ τ n₀ p hle i (by omega) hi).symm
  · exact playFromPrefix_stable σ τ n₀ p (by omega : k ≤ i + 1) i hi (by omega)

lemma playFrom_init (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (i : ℕ) (hi : i < n₀) :
    playFrom σ τ n₀ p i = p ⟨i, hi⟩ := by
  exact playFrom_prefix_eq σ τ n₀ p 0 i hi

lemma snoc_last_eq {n : ℕ} (p : Fin n → A) (x : A) :
    Fin.snoc (α := fun _ => A) p x (Fin.last n) = x := by
  simp [Fin.snoc]

lemma fin_fun_heq {n m : ℕ} (h : n = m) (f : Fin n → A) (g : Fin m → A)
    (hfg : ∀ (i : ℕ) (h1 : i < n) (h2 : i < m), f ⟨i, h1⟩ = g ⟨i, h2⟩) :
    HEq f g := by
  subst h
  exact heq_of_eq (funext fun x => hfg x.1 x.2 x.2)

lemma strategy_heq (f : Strategy A) {n m : ℕ} (h : n = m) {p : Fin n → A} {q : Fin m → A}
    (hpq : HEq p q) : f n p = f m q := by
  subst h
  cases eq_of_heq hpq
  rfl

/-- Two plays from `(n₀, p)` with strategies that agree on all prefixes of length `≥ n₀`
(for the relevant player) produce the same infinite play. -/
lemma playFrom_congr (σ₁ σ₂ τ₁ τ₂ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A)
    (hσ : ∀ n q, n₀ ≤ n → n % 2 = 0 → σ₁ n q = σ₂ n q)
    (hτ : ∀ n q, n₀ ≤ n → n % 2 ≠ 0 → τ₁ n q = τ₂ n q) :
    playFrom σ₁ τ₁ n₀ p = playFrom σ₂ τ₂ n₀ p := by
  have hpref : ∀ k, playFromPrefix σ₁ τ₁ n₀ p k = playFromPrefix σ₂ τ₂ n₀ p k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [playFromPrefix_succ, playFromPrefix_succ, ih]
      congr 1
      split_ifs with hev
      · exact hσ (n₀ + k) _ (by omega) hev
      · exact hτ (n₀ + k) _ (by omega) hev
  funext m
  unfold playFrom
  rw [hpref (m + 1)]

/-- Advancing `playFrom` by one move `(n₀, p) ↦ (n₀ + 1, Fin.snoc p a)`. -/
lemma playFrom_snoc_eq (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) :
    let a := if n₀ % 2 = 0 then σ n₀ p else τ n₀ p
    playFrom σ τ (n₀ + 1) (Fin.snoc p a) = playFrom σ τ n₀ p := by
  intro a
  have hpref : ∀ k (i : ℕ) (h1 : i < (n₀ + 1) + k) (h2 : i < n₀ + (k + 1)),
      playFromPrefix σ τ (n₀ + 1) (Fin.snoc p a) k ⟨i, h1⟩ =
        playFromPrefix σ τ n₀ p (k + 1) ⟨i, h2⟩ := by
    intro k
    induction k with
    | zero =>
      intro i h1 h2
      rfl
    | succ k ih =>
      intro i h1 h2
      have hlen : (n₀ + 1) + k = n₀ + (k + 1) := by omega
      have hprev_eq : HEq (playFromPrefix σ τ (n₀ + 1) (Fin.snoc p a) k)
          (playFromPrefix σ τ n₀ p (k + 1)) :=
        fin_fun_heq hlen _ _ ih
      rw [playFromPrefix_succ, playFromPrefix_succ]
      by_cases hi : i < (n₀ + 1) + k
      · have hi2 : i < n₀ + (k + 1) := by omega
        have hc1 : (⟨i, h1⟩ : Fin ((n₀ + 1) + (k + 1))) = Fin.castSucc ⟨i, hi⟩ := rfl
        have hc2 : (⟨i, h2⟩ : Fin (n₀ + (k + 1 + 1))) = Fin.castSucc ⟨i, hi2⟩ := rfl
        rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih i hi hi2
      · have hi_eq : i = (n₀ + 1) + k := by omega
        have hl1 : (⟨i, h1⟩ : Fin ((n₀ + 1) + (k + 1))) = Fin.last ((n₀ + 1) + k) := by
          apply Fin.ext; simp [Fin.val_last, hi_eq]
        have hl2 : (⟨i, h2⟩ : Fin (n₀ + (k + 1 + 1))) = Fin.last (n₀ + (k + 1)) := by
          apply Fin.ext; simp [Fin.val_last]; omega
        rw [hl1, hl2]
        erw [snoc_last_eq, snoc_last_eq]
        by_cases hev : ((n₀ + 1) + k) % 2 = 0
        · have hev2 : (n₀ + (k + 1)) % 2 = 0 := by omega
          rw [if_pos hev, if_pos hev2]
          exact strategy_heq σ hlen hprev_eq
        · have hev2 : ¬ ((n₀ + (k + 1)) % 2 = 0) := by omega
          rw [if_neg hev, if_neg hev2]
          exact strategy_heq τ hlen hprev_eq
  funext m
  rw [playFrom_prefix_eq σ τ (n₀ + 1) (Fin.snoc p a) (m + 1) m (by omega),
    playFrom_prefix_eq σ τ n₀ p (m + 2) m (by omega)]
  exact hpref (m + 1) m (by omega) (by omega)

/-- Winning for I from position `(n₀, p)`. -/
def HasWinIFrom (P : (ℕ → A) → Prop) (n₀ : ℕ) (p : Fin n₀ → A) : Prop :=
  ∃ σ : Strategy A, ∀ τ : Strategy A, P (playFrom σ τ n₀ p)

/-- Winning for II from position `(n₀, p)`. -/
def HasWinIIFrom (P : (ℕ → A) → Prop) (n₀ : ℕ) (p : Fin n₀ → A) : Prop :=
  ∃ τ : Strategy A, ∀ σ : Strategy A, ¬ P (playFrom σ τ n₀ p)

lemma not_both_winning (P : (ℕ → A) → Prop) :
    ¬ ((∃ σ : Strategy A, IsWinningI P σ) ∧ (∃ τ : Strategy A, IsWinningII P τ)) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  exact hτ σ (hσ τ)

lemma open_determinacy [Nonempty A] (P : (ℕ → A) → Prop) (hopen : IsOpenPayoff P) :
    IsDetermined P := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  by_cases hwinI : HasWinIFrom P 0 Fin.elim0
  · exact Or.inl hwinI
  · right
    -- If `¬ HasWinIFrom P n p` and `n % 2 = 0`, then for every move `a`, `¬ HasWinIFrom P (n + 1) (Fin.snoc p a)`.
    have h_even_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 = 0 →
        ¬ HasWinIFrom P n p → ∀ a : A, ¬ HasWinIFrom P (n + 1) (Fin.snoc p a) := by
      intro n p hev hno a ⟨σ', hσ'⟩
      apply hno
      let σ : Strategy A := fun m q =>
        if hm : m = n then a else σ' m q
      refine ⟨σ, fun τ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_pos hev] at hstep
      have hσn : σ n p = a := by simp [σ]
      rw [hσn] at hstep
      rw [← hstep]
      have hcongr : playFrom σ τ (n + 1) (Fin.snoc p a) = playFrom σ' τ (n + 1) (Fin.snoc p a) := by
        apply playFrom_congr
        · intro m q hm _
          have hne : m ≠ n := by omega
          simp [σ, hne]
        · intro _ _ _ _; rfl
      rw [hcongr]
      exact hσ' τ
    -- If `¬ HasWinIFrom P n p` and `n % 2 ≠ 0`, then there exists a move `b` with `¬ HasWinIFrom P (n + 1) (Fin.snoc p b)`.
    have h_odd_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 ≠ 0 →
        ¬ HasWinIFrom P n p → ∃ b : A, ¬ HasWinIFrom P (n + 1) (Fin.snoc p b) := by
      intro n p hodd hno
      by_contra hall
      push Not at hall
      choose σ_fam hσ_fam using hall
      let σ : Strategy A := fun m q =>
        if hm : n < m then σ_fam (q ⟨n, hm⟩) m q else a₀
      apply hno
      refine ⟨σ, fun τ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_neg hodd] at hstep
      set b := τ n p
      rw [← hstep]
      have hpref : ∀ k, playFromPrefix σ τ (n + 1) (Fin.snoc p b) k =
          playFromPrefix (σ_fam b) τ (n + 1) (Fin.snoc p b) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [playFromPrefix_succ, playFromPrefix_succ, ih]
          congr 1
          split_ifs with hev
          · have hlt : n < (n + 1) + k := by omega
            have hqn : playFromPrefix (σ_fam b) τ (n + 1) (Fin.snoc p b) k ⟨n, hlt⟩ = b := by
              have hst := playFromPrefix_stable (σ_fam b) τ (n + 1) (Fin.snoc p b)
                (Nat.zero_le k) n (by omega) hlt
              rw [hst]
              exact snoc_last_eq p b
            simp [σ, hlt, hqn]
          · rfl
      have hplay : playFrom σ τ (n + 1) (Fin.snoc p b) =
          playFrom (σ_fam b) τ (n + 1) (Fin.snoc p b) := by
        funext m; unfold playFrom; rw [hpref (m + 1)]
      rw [hplay]
      exact hσ_fam b τ
    -- Define Player II's winning strategy `τ₀`.
    let τ₀ : Strategy A := fun n p =>
      if h : n % 2 ≠ 0 ∧ ¬ HasWinIFrom P n p then
        Classical.choose (h_odd_step n p h.1 h.2)
      else a₀
    refine ⟨τ₀, fun σ hP => ?_⟩
    have hinv : ∀ n, ¬ HasWinIFrom P (0 + n) (playFromPrefix σ τ₀ 0 Fin.elim0 n) := by
      intro n
      induction n with
      | zero => exact hwinI
      | succ n ih =>
        rw [playFromPrefix_succ]
        split_ifs with hev
        · exact h_even_step (0 + n) _ hev ih _
        · have hτ : τ₀ (0 + n) (playFromPrefix σ τ₀ 0 Fin.elim0 n) =
              Classical.choose (h_odd_step (0 + n) (playFromPrefix σ τ₀ 0 Fin.elim0 n) hev ih) :=
            dif_pos ⟨hev, ih⟩
          rw [hτ]
          exact Classical.choose_spec (h_odd_step (0 + n) (playFromPrefix σ τ₀ 0 Fin.elim0 n) hev ih)
    rcases hopen (play σ τ₀) hP with ⟨N, hN⟩
    apply hinv N
    refine ⟨fun _ _ => a₀, fun τ => ?_⟩
    apply hN
    intro k hk
    rw [playFrom_init _ τ (0 + N) _ k (by omega)]
    exact (playFrom_prefix_eq σ τ₀ 0 Fin.elim0 N k (by omega)).symm

lemma closed_determinacy [Nonempty A] (P : (ℕ → A) → Prop) (hclosed : IsClosedPayoff P) :
    IsDetermined P := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  by_cases hwinII : HasWinIIFrom P 0 Fin.elim0
  · exact Or.inr hwinII
  · left
    have h_odd_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 ≠ 0 →
        ¬ HasWinIIFrom P n p → ∀ b : A, ¬ HasWinIIFrom P (n + 1) (Fin.snoc p b) := by
      intro n p hodd hno b ⟨τ', hτ'⟩
      apply hno
      let τ : Strategy A := fun m q =>
        if hm : m = n then b else τ' m q
      refine ⟨τ, fun σ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_neg hodd] at hstep
      have hτn : τ n p = b := by simp [τ]
      rw [hτn] at hstep
      rw [← hstep]
      have hcongr : playFrom σ τ (n + 1) (Fin.snoc p b) = playFrom σ τ' (n + 1) (Fin.snoc p b) := by
        apply playFrom_congr
        · intro _ _ _ _; rfl
        · intro m q hm _
          have hne : m ≠ n := by omega
          simp [τ, hne]
      rw [hcongr]
      exact hτ' σ
    have h_even_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 = 0 →
        ¬ HasWinIIFrom P n p → ∃ a : A, ¬ HasWinIIFrom P (n + 1) (Fin.snoc p a) := by
      intro n p hev hno
      by_contra hall
      push Not at hall
      choose τ_fam hτ_fam using hall
      let τ : Strategy A := fun m q =>
        if hm : n < m then τ_fam (q ⟨n, hm⟩) m q else a₀
      apply hno
      refine ⟨τ, fun σ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_pos hev] at hstep
      set a := σ n p
      rw [← hstep]
      have hpref : ∀ k, playFromPrefix σ τ (n + 1) (Fin.snoc p a) k =
          playFromPrefix σ (τ_fam a) (n + 1) (Fin.snoc p a) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [playFromPrefix_succ, playFromPrefix_succ, ih]
          congr 1
          split_ifs with hev'
          · rfl
          · have hlt : n < (n + 1) + k := by omega
            have hqn : playFromPrefix σ (τ_fam a) (n + 1) (Fin.snoc p a) k ⟨n, hlt⟩ = a := by
              have hst := playFromPrefix_stable σ (τ_fam a) (n + 1) (Fin.snoc p a)
                (Nat.zero_le k) n (by omega) hlt
              rw [hst]
              exact snoc_last_eq p a
            simp [τ, hlt, hqn]
      have hplay : playFrom σ τ (n + 1) (Fin.snoc p a) =
          playFrom σ (τ_fam a) (n + 1) (Fin.snoc p a) := by
        funext m; unfold playFrom; rw [hpref (m + 1)]
      rw [hplay]
      exact hτ_fam a σ
    let σ₀ : Strategy A := fun n p =>
      if h : n % 2 = 0 ∧ ¬ HasWinIIFrom P n p then
        Classical.choose (h_even_step n p h.1 h.2)
      else a₀
    refine ⟨σ₀, fun τ => ?_⟩
    by_contra hnotP
    have hinv : ∀ n, ¬ HasWinIIFrom P (0 + n) (playFromPrefix σ₀ τ 0 Fin.elim0 n) := by
      intro n
      induction n with
      | zero => exact hwinII
      | succ n ih =>
        rw [playFromPrefix_succ]
        split_ifs with hev
        · have hσ : σ₀ (0 + n) (playFromPrefix σ₀ τ 0 Fin.elim0 n) =
              Classical.choose (h_even_step (0 + n) (playFromPrefix σ₀ τ 0 Fin.elim0 n) hev ih) :=
            dif_pos ⟨hev, ih⟩
          rw [hσ]
          exact Classical.choose_spec (h_even_step (0 + n) (playFromPrefix σ₀ τ 0 Fin.elim0 n) hev ih)
        · exact h_odd_step (0 + n) _ hev ih _
    rcases hclosed (play σ₀ τ) hnotP with ⟨N, hN⟩
    apply hinv N
    refine ⟨fun _ _ => a₀, fun σ => ?_⟩
    apply hN
    intro k hk
    rw [playFrom_init σ _ (0 + N) _ k (by omega)]
    exact (playFrom_prefix_eq σ₀ τ 0 Fin.elim0 N k (by omega)).symm

end GaleStewartProof

/-! ### Part 2: Transfinite Ordinal-Ranked Long Game Determinacy -/

section OrdinalRankedProof

variable {Pos : Type u}

lemma winsFromI_eq (G : RankedGame Pos) (σ : Pos → Pos) (p : Pos) :
    WinsFromI G σ p ↔
      (open Classical in
      if ∃ q, G.step p q then
        if G.turnI p then
          G.step p (σ p) ∧ WinsFromI G σ (σ p)
        else
          ∀ q, G.step p q → WinsFromI G σ q
      else
        G.payoffI p) := by
  classical
  unfold WinsFromI
  rw [WellFounded.fix_eq]
  split_ifs <;> simp

lemma winsFromII_eq (G : RankedGame Pos) (τ : Pos → Pos) (p : Pos) :
    WinsFromII G τ p ↔
      (open Classical in
      if ∃ q, G.step p q then
        if G.turnI p then
          ∀ q, G.step p q → WinsFromII G τ q
        else
          G.step p (τ p) ∧ WinsFromII G τ (τ p)
      else
        ¬ G.payoffI p) := by
  classical
  unfold WinsFromII
  rw [WellFounded.fix_eq]
  split_ifs <;> simp

lemma ranked_not_both (G : RankedGame Pos) :
    ∀ p σ τ, ¬ (WinsFromI G σ p ∧ WinsFromII G τ p) := by
  classical
  intro p
  induction p using (InvImage.wf G.rank Ordinal.lt_wf).induction with
  | h p ih =>
    intro σ τ ⟨hI, hII⟩
    rw [winsFromI_eq] at hI
    rw [winsFromII_eq] at hII
    by_cases hmove : ∃ q, G.step p q
    · rw [if_pos hmove] at hI hII
      by_cases hturn : G.turnI p
      · rw [if_pos hturn] at hI hII
        exact ih (σ p) (G.rank_lt hI.1) σ τ ⟨hI.2, hII (σ p) hI.1⟩
      · rw [if_neg hturn] at hI hII
        exact ih (τ p) (G.rank_lt hII.1) σ τ ⟨hI (τ p) hII.1, hII.2⟩
    · rw [if_neg hmove] at hI hII
      exact hII hI

/-- Game value for Player I defined by well-founded recursion on `G.rank`. -/
noncomputable def ValueI (G : RankedGame Pos) : Pos → Prop :=
  WellFounded.fix (InvImage.wf G.rank Ordinal.lt_wf) fun p ih =>
    open Classical in
    if ∃ q, G.step p q then
      if G.turnI p then
        ∃ q, ∃ h : G.step p q, ih q (G.rank_lt h)
      else
        ∀ q (h : G.step p q), ih q (G.rank_lt h)
    else
      G.payoffI p

lemma valueI_eq (G : RankedGame Pos) (p : Pos) :
    ValueI G p ↔
      (open Classical in
      if ∃ q, G.step p q then
        if G.turnI p then
          ∃ q, G.step p q ∧ ValueI G q
        else
          ∀ q, G.step p q → ValueI G q
      else
        G.payoffI p) := by
  classical
  unfold ValueI
  rw [WellFounded.fix_eq]
  split_ifs <;> simp

lemma ranked_positional_determinacy (G : RankedGame Pos) :
    ∃ σ₀ τ₀ : Pos → Pos, ∀ p : Pos, WinsFromI G σ₀ p ∨ WinsFromII G τ₀ p := by
  classical
  let σ₀ : Pos → Pos := fun p =>
    if h : ∃ q, G.step p q ∧ ValueI G q then Classical.choose h else p
  let τ₀ : Pos → Pos := fun p =>
    if h : ∃ q, G.step p q ∧ ¬ ValueI G q then Classical.choose h else p
  refine ⟨σ₀, τ₀, fun p => ?_⟩
  have hI : ∀ x, ValueI G x → WinsFromI G σ₀ x := by
    intro x
    induction x using (InvImage.wf G.rank Ordinal.lt_wf).induction with
    | h x ih =>
      intro hv
      rw [valueI_eq] at hv
      rw [winsFromI_eq]
      by_cases hmove : ∃ q, G.step x q
      · rw [if_pos hmove] at hv ⊢
        by_cases hturn : G.turnI x
        · rw [if_pos hturn] at hv ⊢
          have hσ : σ₀ x = Classical.choose hv := by simp [σ₀, hv]
          have hspec := Classical.choose_spec hv
          rw [hσ]
          exact ⟨hspec.1, ih _ (G.rank_lt hspec.1) hspec.2⟩
        · rw [if_neg hturn] at hv ⊢
          exact fun q hq => ih q (G.rank_lt hq) (hv q hq)
      · rw [if_neg hmove] at hv ⊢
        exact hv
  have hII : ∀ x, ¬ ValueI G x → WinsFromII G τ₀ x := by
    intro x
    induction x using (InvImage.wf G.rank Ordinal.lt_wf).induction with
    | h x ih =>
      intro hv
      rw [valueI_eq] at hv
      rw [winsFromII_eq]
      by_cases hmove : ∃ q, G.step x q
      · rw [if_pos hmove] at hv ⊢
        by_cases hturn : G.turnI x
        · rw [if_pos hturn] at hv ⊢
          push Not at hv
          exact fun q hq => ih q (G.rank_lt hq) (hv q hq)
        · rw [if_neg hturn] at hv ⊢
          push Not at hv
          have hτ : τ₀ x = Classical.choose hv := by simp [τ₀, hv]
          have hspec := Classical.choose_spec hv
          rw [hτ]
          exact ⟨hspec.1, ih _ (G.rank_lt hspec.1) hspec.2⟩
      · rw [if_neg hmove] at hv ⊢
        exact hv
  by_cases hv : ValueI G p
  · exact Or.inl (hI p hv)
  · exact Or.inr (hII p hv)

end OrdinalRankedProof

theorem main_proof :
    (∀ (A : Type u) [Nonempty A] (P : (ℕ → A) → Prop),
      ¬ ((∃ σ : Strategy A, IsWinningI P σ) ∧ (∃ τ : Strategy A, IsWinningII P τ)) ∧
      (IsOpenPayoff P → IsDetermined P) ∧
      (IsClosedPayoff P → IsDetermined P)) ∧
    (∀ (Pos : Type u) (G : RankedGame Pos),
      (∀ p σ τ, ¬ (WinsFromI G σ p ∧ WinsFromII G τ p)) ∧
      (∃ σ₀ τ₀ : Pos → Pos, ∀ p : Pos, WinsFromI G σ₀ p ∨ WinsFromII G τ₀ p)) := by
  refine ⟨?_, ?_⟩
  · intro A _ P
    exact ⟨not_both_winning P, open_determinacy P, closed_determinacy P⟩
  · intro Pos G
    exact ⟨ranked_not_both G, ranked_positional_determinacy G⟩

end OMA.P_mo_495945

theorem OMA.solution : type_of% @OMA.S_mo_495945.main :=
  OMA.P_mo_495945.main_proof
