import OMAReductions.R_mo_390617_R1
namespace OMA.R_mo_390617_R1.Aux
open OMA.S_mo_390617
universe u

theorem term_rename : ∀ {n : ℕ} (t : Term n) {m : ℕ} (ρ : Fin n → Fin m),
    ∃ t' : Term m, ∀ (K : Type u) [CommSemiring K] (v : Fin m → K), t'.eval v = t.eval (v ∘ ρ) := by
  intro n t
  induction t with
  | var i => intro m ρ; exact ⟨.var (ρ i), fun K _ v => rfl⟩
  | zero => intro m ρ; exact ⟨.zero, fun K _ v => rfl⟩
  | one => intro m ρ; exact ⟨.one, fun K _ v => rfl⟩
  | add s t ihs iht =>
    intro m ρ
    obtain ⟨s', hs⟩ := ihs ρ
    obtain ⟨t', ht⟩ := iht ρ
    exact ⟨.add s' t', fun K _ v => by simp only [Term.eval, hs, ht]⟩
  | mul s t ihs iht =>
    intro m ρ
    obtain ⟨s', hs⟩ := ihs ρ
    obtain ⟨t', ht⟩ := iht ρ
    exact ⟨.mul s' t', fun K _ v => by simp only [Term.eval, hs, ht]⟩

theorem snoc_comp_lift {K : Type u} {n m : ℕ} (ρ : Fin n → Fin m) (v : Fin m → K) (x : K) :
    (Fin.snoc v x : Fin (m + 1) → K) ∘
      (Fin.lastCases (Fin.last m) (fun i => (ρ i).castSucc) : Fin (n + 1) → Fin (m + 1)) =
      Fin.snoc (v ∘ ρ) x := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem formula_rename : ∀ {n : ℕ} (φ : Formula n) {m : ℕ} (ρ : Fin n → Fin m),
    ∃ ψ : Formula m, ∀ (K : Type u) [CommSemiring K] [LinearOrder K] (v : Fin m → K),
      ψ.Realize v ↔ φ.Realize (v ∘ ρ) := by
  intro n φ
  induction φ with
  | falsum => intro m ρ; exact ⟨.falsum, fun K _ _ v => Iff.rfl⟩
  | equal s t =>
    intro m ρ
    obtain ⟨s', hs⟩ := term_rename.{u} s ρ
    obtain ⟨t', ht⟩ := term_rename.{u} t ρ
    exact ⟨.equal s' t', fun K _ _ v => by simp only [Formula.Realize, hs, ht]⟩
  | less s t =>
    intro m ρ
    obtain ⟨s', hs⟩ := term_rename.{u} s ρ
    obtain ⟨t', ht⟩ := term_rename.{u} t ρ
    exact ⟨.less s' t', fun K _ _ v => by simp only [Formula.Realize, hs, ht]⟩
  | imp φ ψ ihφ ihψ =>
    intro m ρ
    obtain ⟨φ', hφ⟩ := ihφ ρ
    obtain ⟨ψ', hψ⟩ := ihψ ρ
    exact ⟨.imp φ' ψ', fun K _ _ v => by simp only [Formula.Realize, hφ, hψ]⟩
  | allLt b φ ih =>
    intro m ρ
    obtain ⟨b', hb⟩ := term_rename.{u} b ρ
    obtain ⟨φ', hφ⟩ := ih (Fin.lastCases (Fin.last m) (fun i => (ρ i).castSucc))
    refine ⟨.allLt b' φ', fun K _ _ v => ?_⟩
    simp only [Formula.Realize, hb, hφ, snoc_comp_lift]
  | all φ ih =>
    intro m ρ
    obtain ⟨φ', hφ⟩ := ih (Fin.lastCases (Fin.last m) (fun i => (ρ i).castSucc))
    refine ⟨.all φ', fun K _ _ v => ?_⟩
    simp only [Formula.Realize, hφ, snoc_comp_lift]


theorem forth_step {M N : Type u} [CommSemiring M] [LinearOrder M] [CommSemiring N] [LinearOrder N]
    (homN : ∀ (n : ℕ) (a b : Fin n → N), (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ x, ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y))
    (typ : ∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b)
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) (h : ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b)
    (x : M) : ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
  obtain ⟨b', hb'⟩ := typ (n + 1) (Fin.snoc a x)
  have h1 : ∀ φ : Formula n, φ.Realize (Fin.init b') ↔ φ.Realize b := by
    intro φ
    obtain ⟨ψ, hψ⟩ := formula_rename.{u} φ (Fin.castSucc : Fin n → Fin (n + 1))
    have := hb' ψ
    rw [hψ M, hψ N, Fin.snoc_comp_castSucc] at this
    rw [← h φ]
    exact this.symm
  obtain ⟨y, hy⟩ := homN n (Fin.init b') b h1 (b' (Fin.last n))
  refine ⟨y, fun φ => ?_⟩
  rw [hb' φ, ← hy φ, Fin.snoc_init_self]

theorem H1_holds : OMA.R_mo_390617_R1.H1 := by
  intro M N _ _ _ _ hcM hcN homM homN typMN typNM
  obtain ⟨sM, hsM⟩ := hcM
  obtain ⟨sN, hsN⟩ := hcN
  have fw' : ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N) (x : M), ∃ y : N,
      (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
    intro n a b x
    by_cases h : ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b
    · obtain ⟨y, hy⟩ := forth_step homN typMN a b h x
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have bw' : ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N) (y : N), ∃ x : M,
      (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
    intro n a b y
    by_cases h : ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b
    · obtain ⟨x, hx⟩ := forth_step homM (fun n b => (typNM n b).imp fun a ha φ => (ha φ).symm) b a (fun φ => (h φ).symm) y
      exact ⟨x, fun _ φ => (hx φ).symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using fw'
  choose G hG using bw'
  obtain ⟨st, hst0, hstS⟩ : ∃ st : (k : ℕ) → (Fin k → M) × (Fin k → N),
      st 0 = (Fin.elim0, Fin.elim0) ∧ ∀ k, st (k + 1) =
        if k % 2 = 0 then
          (Fin.snoc (st k).1 (sM (k / 2)), Fin.snoc (st k).2 (F k (st k).1 (st k).2 (sM (k / 2))))
        else
          (Fin.snoc (st k).1 (G k (st k).1 (st k).2 (sN (k / 2))), Fin.snoc (st k).2 (sN (k / 2))) :=
    ⟨fun k => Nat.rec (motive := fun k => (Fin k → M) × (Fin k → N)) (Fin.elim0, Fin.elim0)
      (fun k p => if k % 2 = 0 then
          (Fin.snoc p.1 (sM (k / 2)), Fin.snoc p.2 (F k p.1 p.2 (sM (k / 2))))
        else (Fin.snoc p.1 (G k p.1 p.2 (sN (k / 2))), Fin.snoc p.2 (sN (k / 2)))) k,
      rfl, fun k => rfl⟩
  have P1 : ∀ k, ∀ φ : Formula k, φ.Realize (st k).1 ↔ φ.Realize (st k).2 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b, hb⟩ := typMN 0 (st 0).1
      have : (st 0).2 = b := Subsingleton.elim _ _
      rw [this]
      exact hb
    | succ k ih =>
      rw [hstS k]
      split_ifs
      · exact hF _ _ _ _ ih
      · exact hG _ _ _ _ ih
  have P2 : ∀ k (j : Fin k), (st (k + 1)).1 j.castSucc = (st k).1 j ∧
      (st (k + 1)).2 j.castSucc = (st k).2 j := by
    intro k j
    rw [hstS k]
    split_ifs <;> simp
  let xs : ℕ → M := fun i => (st (i + 1)).1 (Fin.last i)
  let ys : ℕ → N := fun i => (st (i + 1)).2 (Fin.last i)
  have P3 : ∀ k (j : Fin k), (st k).1 j = xs j ∧ (st k).2 j = ys j := by
    intro k
    induction k with
    | zero => intro j; exact j.elim0
    | succ k ih =>
      intro j
      induction j using Fin.lastCases with
      | last => exact ⟨rfl, rfl⟩
      | cast i =>
        rw [(P2 k i).1, (P2 k i).2]
        exact ih i
  have P3a : ∀ k, (st k).1 = fun j : Fin k => xs j := fun k => funext fun j => (P3 k j).1
  have P3b : ∀ k, (st k).2 = fun j : Fin k => ys j := fun k => funext fun j => (P3 k j).2
  have hE : ∀ k (φ : Formula k), φ.Realize (fun j : Fin k => xs j) ↔
      φ.Realize (fun j : Fin k => ys j) := by
    intro k φ
    rw [← P3a, ← P3b]
    exact P1 k φ
  have enumM : ∀ m, xs (2 * m) = sM m := by
    intro m
    show (st (2 * m + 1)).1 (Fin.last (2 * m)) = sM m
    rw [hstS]
    have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp [h1, h2]
  have enumN : ∀ m, ys (2 * m + 1) = sN m := by
    intro m
    show (st (2 * m + 1 + 1)).2 (Fin.last (2 * m + 1)) = sN m
    rw [hstS]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp [h1, h2]
  have hEq : ∀ i j, xs i = xs j ↔ ys i = ys j := by
    intro i j
    have := hE (i + j + 1) (.equal (.var ⟨i, by omega⟩) (.var ⟨j, by omega⟩))
    simpa [Formula.Realize, Term.eval] using this
  have hLt : ∀ i j, xs i < xs j ↔ ys i < ys j := by
    intro i j
    have := hE (i + j + 1) (.less (.var ⟨i, by omega⟩) (.var ⟨j, by omega⟩))
    simpa [Formula.Realize, Term.eval] using this
  have hAdd : ∀ i j l, xs i + xs j = xs l ↔ ys i + ys j = ys l := by
    intro i j l
    have := hE (i + j + l + 1)
      (.equal (.add (.var ⟨i, by omega⟩) (.var ⟨j, by omega⟩)) (.var ⟨l, by omega⟩))
    simpa [Formula.Realize, Term.eval] using this
  have hMul : ∀ i j l, xs i * xs j = xs l ↔ ys i * ys j = ys l := by
    intro i j l
    have := hE (i + j + l + 1)
      (.equal (.mul (.var ⟨i, by omega⟩) (.var ⟨j, by omega⟩)) (.var ⟨l, by omega⟩))
    simpa [Formula.Realize, Term.eval] using this
  have hZero : ∀ i, xs i = 0 ↔ ys i = 0 := by
    intro i
    have := hE (i + 1) (.equal (.var ⟨i, by omega⟩) .zero)
    simpa [Formula.Realize, Term.eval] using this
  have hOne : ∀ i, xs i = 1 ↔ ys i = 1 := by
    intro i
    have := hE (i + 1) (.equal (.var ⟨i, by omega⟩) .one)
    simpa [Formula.Realize, Term.eval] using this
  have exM : ∀ x : M, ∃ i, xs i = x := by
    intro x
    obtain ⟨m, rfl⟩ := hsM x
    exact ⟨2 * m, enumM m⟩
  choose idx hidx using exM
  let g : M → N := fun x => ys (idx x)
  have hbij : Function.Bijective g := by
    constructor
    · intro x x' h
      have := (hEq (idx x) (idx x')).2 h
      rwa [hidx, hidx] at this
    · intro y
      obtain ⟨m, rfl⟩ := hsN y
      refine ⟨xs (2 * m + 1), ?_⟩
      rw [← enumN m]
      exact (hEq _ _).1 (hidx _)
  refine ⟨Equiv.ofBijective g hbij, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hZero _).1 (hidx 0)
  · exact (hOne _).1 (hidx 1)
  · intro x y
    show ys (idx (x + y)) = ys (idx x) + ys (idx y)
    exact ((hAdd (idx x) (idx y) (idx (x + y))).1 (by rw [hidx, hidx, hidx])).symm
  · intro x y
    show ys (idx (x * y)) = ys (idx x) * ys (idx y)
    exact ((hMul (idx x) (idx y) (idx (x * y))).1 (by rw [hidx, hidx, hidx])).symm
  · intro x y
    show x < y ↔ ys (idx x) < ys (idx y)
    rw [← hLt, hidx, hidx]

end OMA.R_mo_390617_R1.Aux

theorem OMA.solution : OMA.R_mo_390617_R1.H1 := OMA.R_mo_390617_R1.Aux.H1_holds
