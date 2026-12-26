import OMAStatements.S_mo_403123

/-!
# n-fold supercompactness below an extendible cardinal is correctly computed in V_lam

Source: https://mathoverflow.net/questions/403123
Credit: @Kay0k1
-/

namespace Mo403123

open OMA.S_mo_403123 Function

/-! ### Relations defined by bounded formulas -/

/-- The relation `R` is defined in the universe by a bounded formula. -/
def D (R : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ φ, Bounded φ ∧ ∀ e, Sat Set.univ φ e ↔ R e

variable {R Q : (ℕ → ZFSet.{0}) → Prop}

lemma dMem (i j : ℕ) : D fun e => e i ∈ e j := ⟨.mem i j, trivial, fun _ => Iff.rfl⟩
lemma dEq (i j : ℕ) : D fun e => e i = e j := ⟨.eq i j, trivial, fun _ => Iff.rfl⟩

lemma dNot (h : D R) : D fun e => ¬ R e := by
  obtain ⟨φ, h1, hφ⟩ := h
  exact ⟨.neg φ, h1, fun e => not_congr (hφ e)⟩

lemma dAnd (h : D R) (h' : D Q) : D fun e => R e ∧ Q e := by
  obtain ⟨φ, h1, hφ⟩ := h
  obtain ⟨ψ, h2, hψ⟩ := h'
  exact ⟨.and φ ψ, ⟨h1, h2⟩, fun e => and_congr (hφ e) (hψ e)⟩

lemma dC (h : D R) (h' : ∀ e, R e ↔ Q e) : D Q := by
  obtain ⟨φ, h1, hφ⟩ := h
  exact ⟨φ, h1, fun e => (hφ e).trans (h' e)⟩

lemma dOr (h : D R) (h' : D Q) : D fun e => R e ∨ Q e :=
  dC (dNot (dAnd (dNot h) (dNot h'))) fun _ => by tauto

lemma dImp (h : D R) (h' : D Q) : D fun e => R e → Q e :=
  dC (dNot (dAnd h (dNot h'))) fun _ => by tauto

lemma dIff (h : D R) (h' : D Q) : D fun e => (R e ↔ Q e) :=
  dC (dAnd (dImp h h') (dImp h' h)) fun _ => by tauto

lemma dAll (i j : ℕ) (h : D R) : D fun e => ∀ x ∈ e j, R (update e i x) := by
  obtain ⟨φ, h1, hφ⟩ := h
  exact ⟨.ball i j φ, h1, fun e => forall_congr' fun x =>
    ⟨fun h hx => (hφ _).1 (h trivial hx), fun h _ hx => (hφ _).2 (h hx)⟩⟩

lemma dEx (i j : ℕ) (h : D R) : D fun e => ∃ x ∈ e j, R (update e i x) :=
  dC (dNot (dAll i j (dNot h))) fun _ => by push Not; rfl

lemma dAllS (i j : ℕ) (h : D R) : D fun e => ∀ x, x ⊆ e j → R (update e i x) := by
  obtain ⟨φ, h1, hφ⟩ := h
  exact ⟨.bsub i j φ, h1, fun e => forall_congr' fun x =>
    ⟨fun h hx => (hφ _).1 (h trivial hx), fun h _ hx => (hφ _).2 (h hx)⟩⟩

lemma dExS (i j : ℕ) (h : D R) : D fun e => ∃ x, x ⊆ e j ∧ R (update e i x) :=
  dC (dNot (dAllS i j (dNot h))) fun _ => by push Not; rfl

lemma dSub (i j : ℕ) (hj : j < 100) : D fun e => e i ⊆ e j := by
  refine dC (dAll 100 i (dMem 100 j)) fun e => ?_
  have n1 : j ≠ 100 := by omega
  simp only [update_apply, n1, if_true, if_false]
  exact Iff.rfl

/-- `x_k` is the ordered pair of `x_i` and `x_j`. -/
lemma dPairEq (k i j : ℕ) (hk : k ≤ 100) (hi : i < 100) (hj : j < 100) :
    D fun e => e k = ZFSet.pair (e i) (e j) := by
  have h1 := dAnd (dMem i 101) (dAll 103 101 (dEq 103 i))
  have h2 := dAnd (dAnd (dMem i 102) (dMem j 102)) (dAll 103 102 (dOr (dEq 103 i) (dEq 103 j)))
  have h3 := dEx 101 k (dEx 102 k
    (dAnd (dAll 103 k (dOr (dEq 103 101) (dEq 103 102))) (dAnd h1 h2)))
  refine dC h3 fun e => ?_
  have n1 : k ≠ 101 := by omega
  have n2 : i ≠ 101 := by omega
  have n3 : i ≠ 102 := by omega
  have n4 : i ≠ 103 := by omega
  have n5 : k ≠ 102 := by omega
  have n6 : j ≠ 101 := by omega
  have n7 : j ≠ 102 := by omega
  have n8 : j ≠ 103 := by omega
  simp only [update_apply, n1, n2, n3, n4, n5, n6, n7, n8, if_true, if_false, Nat.reduceEqDiff]
  constructor
  · rintro ⟨s, hs, t, ht, h4, ⟨h5, h6⟩, ⟨h7, h8⟩, h9⟩
    have es : s = {e i} := by
      ext z
      rw [ZFSet.mem_singleton]
      exact ⟨h6 z, fun h => h ▸ h5⟩
    have et : t = {e i, e j} := by
      ext z
      rw [ZFSet.mem_pair]
      refine ⟨h9 z, ?_⟩
      rintro (rfl | rfl)
      exacts [h7, h8]
    ext z
    rw [ZFSet.pair, ZFSet.mem_pair, ← es, ← et]
    refine ⟨h4 z, ?_⟩
    rintro (rfl | rfl)
    exacts [hs, ht]
  · intro h
    rw [h]
    refine ⟨{e i}, ?_, {e i, e j}, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact ZFSet.mem_pair.2 (Or.inl rfl)
    · exact ZFSet.mem_pair.2 (Or.inr rfl)
    · exact fun z hz => ZFSet.mem_pair.1 hz
    · exact ZFSet.mem_singleton.2 rfl
    · exact fun z hz => ZFSet.mem_singleton.1 hz
    · exact ZFSet.mem_pair.2 (Or.inl rfl)
    · exact ZFSet.mem_pair.2 (Or.inr rfl)
    · exact fun z hz => ZFSet.mem_pair.1 hz

/-- The ordered pair of `x_i` and `x_j` belongs to `x_k`. -/
lemma dPair (i j k : ℕ) (hi : i < 100) (hj : j < 100) :
    D fun e => ZFSet.pair (e i) (e j) ∈ e k := by
  refine dC (dEx 100 k (dPairEq 100 i j le_rfl hi hj)) fun e => ?_
  have n1 : i ≠ 100 := by omega
  have n2 : j ≠ 100 := by omega
  simp only [update_apply, n1, n2, if_true, if_false]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨_, h, rfl⟩⟩

lemma isOrd_iff (x : ZFSet.{0}) : x.IsOrdinal ↔
    (∀ a ∈ x, ∀ b ∈ a, b ∈ x) ∧ ∀ a ∈ x, ∀ b ∈ a, ∀ c ∈ b, c ∈ a :=
  ⟨fun h => ⟨fun a ha b hb => h.isTransitive a ha hb, fun _ ha _ hb _ hc => h.mem_trans' hc hb ha⟩,
    fun h => ⟨fun a ha _ hb => h.1 a ha _ hb, fun hc hb ha => h.2 _ ha _ hb _ hc⟩⟩

lemma dOrd (i : ℕ) (hi : i < 100) : D fun e => (e i).IsOrdinal := by
  refine dC (dAnd (dAll 100 i (dAll 101 100 (dMem 101 i)))
    (dAll 100 i (dAll 101 100 (dAll 102 101 (dMem 102 100))))) fun e => ?_
  have n1 : i ≠ 100 := by omega
  have n2 : i ≠ 101 := by omega
  simp only [update_apply, n1, n2, if_true, if_false, Nat.reduceEqDiff]
  exact (isOrd_iff _).symm

/-! ### Absoluteness and levels -/

/-- `W` is transitive and closed under subsets. -/
def Super (W : Set ZFSet.{0}) : Prop := (∀ x ∈ W, ∀ y ∈ x, y ∈ W) ∧ ∀ x ∈ W, ∀ y, y ⊆ x → y ∈ W

lemma super_V (a : Ordinal.{0}) : Super (V a) :=
  ⟨fun x hx y hy => ZFSet.mem_vonNeumann.2 ((ZFSet.rank_lt_of_mem hy).trans
    (ZFSet.mem_vonNeumann.1 hx)), fun _ hx _ hy => ZFSet.mem_vonNeumann_of_subset hy hx⟩

lemma upd {W : Set ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ W) (i : ℕ) {x : ZFSet.{0}}
    (hx : x ∈ W) : ∀ n, update e i x n ∈ W := by
  intro n
  rw [update_apply]
  split_ifs
  exacts [hx, he n]

lemma abs {W : Set ZFSet.{0}} (hW : Super W) (φ : Fm) (h : Bounded φ) :
    ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ W) → (Sat W φ e ↔ Sat Set.univ φ e) := by
  induction φ with
  | mem i j => exact fun _ _ => Iff.rfl
  | eq i j => exact fun _ _ => Iff.rfl
  | neg φ ih => exact fun e he => not_congr (ih h e he)
  | and φ ψ ih ih' => exact fun e he => and_congr (ih h.1 e he) (ih' h.2 e he)
  | all i φ _ => exact h.elim
  | ball i j φ ih =>
    intro e he
    constructor
    · intro h1 x _ hx
      have hxW := hW.1 _ (he j) x hx
      exact (ih h _ (upd he i hxW)).1 (h1 x hxW hx)
    · intro h1 x hxW hx
      exact (ih h _ (upd he i hxW)).2 (h1 x trivial hx)
  | bsub i j φ ih =>
    intro e he
    constructor
    · intro h1 x _ hx
      have hxW := hW.2 _ (he j) x hx
      exact (ih h _ (upd he i hxW)).1 (h1 x hxW hx)
    · intro h1 x hxW hx
      exact (ih h _ (upd he i hxW)).2 (h1 x trivial hx)

/-- An elementary embedding between levels preserves relations defined by bounded formulas. -/
lemma pres {a b : Ordinal.{0}} {f : ZFSet.{0} → ZFSet.{0}} (hf : Elementary a b f) (hR : D R)
    {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ V a) : R e ↔ R (f ∘ e) := by
  obtain ⟨φ, h1, hφ⟩ := hR
  exact ((hφ e).symm.trans (abs (super_V a) φ h1 e he).symm).trans ((hf.2 φ e he).trans
    ((abs (super_V b) φ h1 _ fun n => hf.1 _ (he n)).trans (hφ _)))

/-- The ordinals in `v` are the members of `γ`. -/
def Cap (v γ : ZFSet.{0}) : Prop := (∀ z ∈ v, z.IsOrdinal → z ∈ γ) ∧ ∀ z ∈ γ, z ∈ v

/-- `P` is the last member of the sequence `h` of levels of height `l`. -/
def Lev (h P l : ZFSet.{0}) : Prop :=
  P ∈ h ∧ (∀ v ∈ h, ∀ v' ∈ v, v' ∈ h → ∀ y, y ⊆ v' → y ∈ v) ∧
    (∀ v ∈ h, ∀ γ ∈ v, γ.IsOrdinal → ∃ v' ∈ v, v' ∈ h ∧ Cap v' γ) ∧ Cap P l

lemma dCap (i j : ℕ) (hi : i < 90) (hj : j < 90) : D fun e => Cap (e i) (e j) := by
  refine dC (dAnd (dAll 95 i (dImp (dOrd 95 (by omega)) (dMem 95 j))) (dAll 95 j (dMem 95 i)))
    fun e => ?_
  have n1 : i ≠ 95 := by omega
  have n2 : j ≠ 95 := by omega
  simp only [update_apply, n1, n2, if_true, if_false]
  exact Iff.rfl

lemma dLev : D fun e => Lev (e 2) (e 3) (e 4) := by
  refine dC (dAnd (dMem 3 2) (dAnd
    (dAll 5 2 (dAll 6 5 (dImp (dMem 6 2) (dAllS 7 6 (dMem 7 5)))))
    (dAnd (dAll 5 2 (dAll 6 5 (dImp (dOrd 6 (by omega)) (dEx 7 5 (dAnd (dMem 7 2)
      (dCap 7 6 (by omega) (by omega))))))) (dCap 3 4 (by omega) (by omega))))) fun e => ?_
  simp only [update_apply, if_true, if_false, Nat.reduceEqDiff]
  exact Iff.rfl

lemma ord_V {α β : Ordinal.{0}} : α.toZFSet ∈ ZFSet.vonNeumann β ↔ α < β := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]

lemma cap_V (α : Ordinal.{0}) : Cap (ZFSet.vonNeumann α) α.toZFSet := by
  constructor
  · intro z hz ho
    rw [← ho.toZFSet_rank_eq] at hz ⊢
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (ord_V.1 hz)
  · intro z hz
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    exact ord_V.2 hβ

/-- The sequence of the levels up to `l`. -/
noncomputable def levels (l : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.range fun α : Set.Iic l => ZFSet.vonNeumann α.1

lemma mem_levels {l : Ordinal.{0}} {v : ZFSet.{0}} :
    v ∈ levels l ↔ ∃ α ≤ l, ZFSet.vonNeumann α = v :=
  ZFSet.mem_range.trans ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, h1, h⟩ => ⟨⟨a, h1⟩, h⟩⟩

lemma lev_levels (l : Ordinal.{0}) : Lev (levels l) (ZFSet.vonNeumann l) l.toZFSet := by
  refine ⟨mem_levels.2 ⟨l, le_rfl, rfl⟩, ?_, ?_, cap_V l⟩
  · intro v _ v' hv' _ y hy
    rw [mem_levels] at *
    obtain ⟨α, -, rfl⟩ := ‹∃ α ≤ l, ZFSet.vonNeumann α = v›
    exact ZFSet.mem_vonNeumann_of_subset hy hv'
  · intro v hv γ hγ ho
    obtain ⟨α, hα, rfl⟩ := mem_levels.1 hv
    rw [← ho.toZFSet_rank_eq] at hγ ⊢
    have h1 := ord_V.1 hγ
    refine ⟨ZFSet.vonNeumann γ.rank, ?_, mem_levels.2 ⟨_, h1.le.trans hα, rfl⟩, cap_V _⟩
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact h1

lemma lev_sub {h P : ZFSet.{0}} {l : Ordinal.{0}} (H : Lev h P l.toZFSet) :
    ZFSet.vonNeumann l ⊆ P := by
  have key : ∀ β : Ordinal.{0}, ∀ v ∈ h, Cap v β.toZFSet → ZFSet.vonNeumann β ⊆ v := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro v hv hc y hy
      have h1 := ZFSet.mem_vonNeumann.1 hy
      obtain ⟨v', h2, h3, h4⟩ := H.2.2.1 v hv y.rank.toZFSet
        (hc.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 h1)) (ZFSet.isOrdinal_toZFSet _)
      refine H.2.1 v hv v' h2 h3 y fun z hz => ih _ h1 v' h3 h4 ?_
      exact ZFSet.mem_vonNeumann.2 (ZFSet.rank_lt_of_mem hz)
  exact key l P H.1 H.2.2.2

lemma levels_mem (l : Ordinal.{0}) {η : Ordinal.{0}} (hη : 2 ≤ η) : levels l ∈ V (l + η) := by
  have h1 : (levels l).rank ≤ l + 1 := by
    rw [ZFSet.rank_le_iff]
    intro v hv
    obtain ⟨α, hα, rfl⟩ := mem_levels.1 hv
    rw [ZFSet.rank_vonNeumann]
    exact Order.lt_add_one_iff.2 hα
  refine ZFSet.mem_vonNeumann.2 (h1.trans_lt ?_)
  refine lt_of_lt_of_le ?_ (add_le_add_right hη l)
  exact (add_lt_add_iff_left l).2 one_lt_two

/-! ### Reflection -/

lemma ext_limit {lam : Ordinal.{0}} (hE : Extendible lam) : Order.IsSuccLimit lam := by
  obtain ⟨b, f, hf, hfix, μ, hμ, hlt⟩ := hE 1 zero_lt_one
  have hl : lam.toZFSet ∈ V (lam + 1) := ord_V.2 (Order.lt_add_one_iff.2 le_rfl)
  rcases Ordinal.zero_or_succ_or_isSuccLimit lam with h | ⟨α, h⟩ | h
  · subst h
    exfalso
    have h1 := (pres hf (dNot (dEx 1 0 (dEq 1 1))) (e := fun _ => (0 : Ordinal.{0}).toZFSet)
      fun _ => hl).1 (by simp)
    refine h1 ⟨(0 : Ordinal.{0}).toZFSet, ?_, rfl⟩
    show _ ∈ f _
    rw [hμ]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 ((zero_le).trans_lt hlt)
  · have h' : α + 1 = lam := h
    subst h'
    exfalso
    have hα : α < α + 1 := Order.lt_add_one_iff.2 le_rfl
    have h1 := (pres hf (dAll 2 0 (dOr (dMem 2 1) (dEq 2 1)))
      (e := fun n => if n = 0 then (α + 1).toZFSet else α.toZFSet) fun n => by
        split_ifs
        · exact hl
        · exact ord_V.2 (hα.trans (Order.lt_add_one_iff.2 le_rfl))).1 (by
      simp only [update_apply, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.one_ne_ofNat]
      intro x hx
      rw [Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hx
      exact hx.symm)
    simp only [update_apply, if_true, if_false, one_ne_zero, comp_apply,
      OfNat.one_ne_ofNat, hμ, hfix α hα] at h1
    have h2 : (α + 1).toZFSet ∈ μ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2
      ((Order.lt_add_one_iff.2 le_rfl).trans hlt)
    rcases h1 _ h2 with h3 | h3
    · exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.1 h3) (not_lt.2 hα.le)
    · exact absurd (Ordinal.toZFSet_injective h3) hα.ne'
  · exact h

/-- The truth of `R` depends on finitely many variables only. -/
lemma loc (h : D R) : ∃ N, ∀ e e' : ℕ → ZFSet.{0}, (∀ n < N, e n = e' n) → (R e ↔ R e') := by
  obtain ⟨φ, -, hφ⟩ := h
  -- a bound for the variables of a formula
  let bd : Fm → ℕ := fun φ => Fm.rec (fun i j => max i j + 1) (fun i j => max i j + 1)
    (fun _ n => n) (fun _ _ n m => max n m) (fun _ _ n => n) (fun _ j _ n => max (j + 1) n)
    (fun _ j _ n => max (j + 1) n) φ
  have key : ∀ (φ : Fm) (e e' : ℕ → ZFSet.{0}), (∀ n < bd φ, e n = e' n) →
      (Sat Set.univ φ e ↔ Sat Set.univ φ e') := by
    intro φ
    have hup : ∀ (N i : ℕ) (x : ZFSet.{0}) (e e' : ℕ → ZFSet.{0}), (∀ n < N, e n = e' n) →
        ∀ n < N, update e i x n = update e' i x n := by
      intro N i x e e' h n hn
      rw [update_apply, update_apply, h n hn]
    induction φ with
    | mem i j =>
      intro e e' h
      have h1 : bd (.mem i j) = max i j + 1 := rfl
      show e i ∈ e j ↔ e' i ∈ e' j
      rw [h i (by omega), h j (by omega)]
    | eq i j =>
      intro e e' h
      have h1 : bd (.eq i j) = max i j + 1 := rfl
      show e i = e j ↔ e' i = e' j
      rw [h i (by omega), h j (by omega)]
    | neg φ ih => exact fun e e' h => not_congr (ih e e' h)
    | and φ ψ ih ih' =>
      intro e e' h
      have h1 : bd (.and φ ψ) = max (bd φ) (bd ψ) := rfl
      exact and_congr (ih e e' fun n hn => h n (by omega)) (ih' e e' fun n hn => h n (by omega))
    | all i φ ih => exact fun e e' h => forall₂_congr fun x _ => ih _ _ (hup _ _ _ _ _ h)
    | ball i j φ ih =>
      intro e e' h
      have h1 : bd (.ball i j φ) = max (j + 1) (bd φ) := rfl
      refine forall₂_congr fun x _ => ?_
      rw [h j (by omega)]
      exact imp_congr Iff.rfl (ih _ _ (hup _ _ _ _ _ fun n hn => h n (by omega)))
    | bsub i j φ ih =>
      intro e e' h
      have h1 : bd (.bsub i j φ) = max (j + 1) (bd φ) := rfl
      refine forall₂_congr fun x _ => ?_
      rw [h j (by omega)]
      exact imp_congr Iff.rfl (ih _ _ (hup _ _ _ _ _ fun n hn => h n (by omega)))
  exact ⟨bd φ, fun e e' he => by rw [← hφ, ← hφ]; exact key φ e e' he⟩

/-- The reflection principle for relations defined by bounded formulas. -/
lemma reflect {lam : Ordinal.{0}} (hE : Extendible lam) {κ : Ordinal.{0}} (hκ : κ < lam)
    (hR : D R) : (∀ γ, ∃ w, R (asg κ γ w)) ↔ ∀ γ < lam, ∃ w ∈ V lam, R (asg κ γ w) := by
  obtain ⟨N, hN⟩ := loc hR
  obtain ⟨M, hM, hM3⟩ : ∃ M, N ≤ M ∧ 3 ≤ M := ⟨max N 3, le_max_left _ _, le_max_right _ _⟩
  have m0 : ¬ 0 = M := by omega
  have m0' : ¬ M = 0 := by omega
  have m1 : ¬ M = 1 := by omega
  have m1' : ¬ 1 = M := by omega
  have m2 : ¬ M = 2 := by omega
  -- the assignment with a level in place of the variable `M`
  let g : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → ℕ → ZFSet.{0} := fun k c P n =>
    if n = M then P else if n = 0 then k else if n = 1 then c else ∅
  have hg : ∀ (γ : Ordinal.{0}) (P w c : ZFSet.{0}),
      R (update (update (g κ.toZFSet c P) 1 γ.toZFSet) 2 w) ↔ R (asg κ γ w) := by
    intro γ P w c
    refine hN _ _ fun n hn => ?_
    have h1 : n ≠ M := by omega
    simp only [update_apply, g, asg, h1, if_false]
    by_cases h2 : n = 2
    · subst h2; simp
    by_cases h3 : n = 1
    · subst h3; simp
    simp [h2, h3]
  have hg' : ∀ (γ : Ordinal.{0}) (P w : ZFSet.{0}),
      R (update (g κ.toZFSet γ.toZFSet P) 2 w) ↔ R (asg κ γ w) := by
    intro γ P w
    rw [← hg γ P w γ.toZFSet]
    refine hN _ _ fun n hn => ?_
    have h1 : n ≠ M := by omega
    simp only [update_apply, g, h1, if_false]
    by_cases h2 : n = 1
    · subst h2; simp
    · simp [h2]
  have hlim := ext_limit hE
  have h0 : (0 : Ordinal.{0}).toZFSet = ∅ := Ordinal.toZFSet_zero
  have hpos : (0 : Ordinal.{0}) < lam := (zero_le).trans_lt hκ
  -- the image of `V_lam` contains `V_μ`
  have emb : ∀ ρ : Ordinal.{0}, ∃ b f, Elementary (lam + (ρ + 2)) b f ∧
      (∀ α < lam, f α.toZFSet = α.toZFSet) ∧
      ZFSet.vonNeumann ρ ⊆ f (ZFSet.vonNeumann lam) := by
    intro ρ
    have h2 : (2 : Ordinal.{0}) ≤ ρ + 2 := le_add_self
    obtain ⟨b, f, hf, hfix, μ, hμ, hlt⟩ := hE (ρ + 2) (zero_lt_two.trans_le h2)
    refine ⟨b, f, hf, hfix, ?_⟩
    have hl : lam < lam + (ρ + 2) := lt_add_of_pos_right _ (zero_lt_two.trans_le h2)
    have h3 := (pres hf dLev (e := fun n => if n = 2 then levels lam else
      if n = 3 then ZFSet.vonNeumann lam else lam.toZFSet) fun n => by
        split_ifs
        · exact levels_mem lam h2
        · exact ZFSet.mem_vonNeumann.2 (by rwa [ZFSet.rank_vonNeumann])
        · exact ord_V.2 hl).1 (lev_levels lam)
    have h4 : Lev (f (levels lam)) (f (ZFSet.vonNeumann lam)) μ.toZFSet := by
      rw [← hμ]
      exact h3
    intro x hx
    refine lev_sub h4 (ZFSet.mem_vonNeumann.2 ((ZFSet.mem_vonNeumann.1 hx).trans_le ?_))
    exact (le_self_add.trans le_add_self).trans hlt.le
  have big : ∀ ρ α : Ordinal.{0}, α ≤ lam → α < lam + (ρ + 2) := fun ρ α h =>
    h.trans_lt (lt_add_of_pos_right _ (zero_lt_two.trans_le le_add_self))
  have hgV : ∀ ρ γ : Ordinal.{0}, γ < lam → ∀ n,
      g κ.toZFSet γ.toZFSet (ZFSet.vonNeumann lam) n ∈ V (lam + (ρ + 2)) := by
    intro ρ γ hγ n
    simp only [g]
    split_ifs
    · exact ZFSet.mem_vonNeumann.2 (by rw [ZFSet.rank_vonNeumann]; exact big ρ _ le_rfl)
    · exact ord_V.2 (big ρ _ hκ.le)
    · exact ord_V.2 (big ρ _ hγ.le)
    · rw [← h0]
      exact ord_V.2 (big ρ _ hpos.le)
  have hgf : ∀ (f : ZFSet.{0} → ZFSet.{0}), (∀ α < lam, f α.toZFSet = α.toZFSet) →
      ∀ γ < lam, f ∘ g κ.toZFSet γ.toZFSet (ZFSet.vonNeumann lam) =
        g κ.toZFSet γ.toZFSet (f (ZFSet.vonNeumann lam)) := by
    intro f hfix γ hγ
    funext n
    simp only [g, comp_apply]
    split_ifs
    · rfl
    · exact hfix _ hκ
    · exact hfix _ hγ
    · rw [← h0]
      exact hfix _ hpos
  constructor
  · intro H γ hγ
    obtain ⟨w, hw⟩ := H γ
    obtain ⟨b, f, hf, hfix, hsub⟩ := emb (w.rank + 1)
    have h1 := (pres hf (dEx 2 M hR) (hgV _ γ hγ)).2 (by
      rw [hgf f hfix γ hγ]
      refine ⟨w, ?_, (hg' _ _ _).2 hw⟩
      simp only [g, if_true]
      exact hsub (ZFSet.mem_vonNeumann.2 (Order.lt_add_one_iff.2 le_rfl)))
    obtain ⟨w', h2, h3⟩ := h1
    refine ⟨w', ?_, (hg' _ _ _).1 h3⟩
    simp only [g, if_true] at h2
    exact h2
  · intro H γ
    obtain ⟨b, f, hf, hfix, hsub⟩ := emb (γ + 1)
    have h1 := (pres hf (dAll 1 M (dImp (dOrd 1 (by omega)) (dEx 2 M hR))) (hgV _ 0 hpos)).1 (by
      intro x hx ho
      simp only [g, if_true] at hx
      simp only [update_apply, if_true] at ho
      rw [← ho.toZFSet_rank_eq] at hx ⊢
      obtain ⟨w, hw, h2⟩ := H _ (ord_V.1 hx)
      refine ⟨w, ?_, (hg _ _ _ _).2 h2⟩
      simp only [update_apply, m1, if_false, g, if_true]
      exact hw)
    rw [hgf f hfix 0 hpos] at h1
    obtain ⟨w, -, h2⟩ := h1 γ.toZFSet (by
      simp only [g, if_true]
      exact hsub (ord_V.2 (Order.lt_add_one_iff.2 le_rfl)))
      (by simp only [update_apply, if_true]; exact ZFSet.isOrdinal_toZFSet _)
    exact ⟨w, (hg _ _ _ _).1 h2⟩

/-! ### Being a witness is a bounded property -/

/-- `f` witnesses that `x ∩ γ` has order type `β`. -/
def OtpF (f x γ β : ZFSet.{0}) : Prop :=
  (∀ a ∈ x, a ∈ γ → ∃ b ∈ β, ZFSet.pair a b ∈ f) ∧
    (∀ b ∈ β, ∃ a ∈ x, a ∈ γ ∧ ZFSet.pair a b ∈ f) ∧
    ∀ a ∈ x, ∀ a' ∈ x, a ∈ γ → a' ∈ γ → ∀ b ∈ β, ∀ b' ∈ β,
      ZFSet.pair a b ∈ f → ZFSet.pair a' b' ∈ f → (a ∈ a' ↔ b ∈ b')

lemma dOtpF (i j k : ℕ) (hi : i < 20) (hj : j < 20) (hk : k < 20) :
    D fun e => ∃ f, f ⊆ e 6 ∧ OtpF f (e i) (e j) (e k) := by
  have h1 := dAll 21 i (dImp (dMem 21 j) (dEx 22 k (dPair 21 22 20 (by omega) (by omega))))
  have h2 := dAll 22 k (dEx 21 i (dAnd (dMem 21 j) (dPair 21 22 20 (by omega) (by omega))))
  have h3 := dAll 21 i (dAll 23 i (dImp (dMem 21 j) (dImp (dMem 23 j) (dAll 22 k (dAll 24 k
    (dImp (dPair 21 22 20 (by omega) (by omega)) (dImp (dPair 23 24 20 (by omega) (by omega))
      (dIff (dMem 21 23) (dMem 22 24)))))))))
  refine dC (dExS 20 6 (dAnd h1 (dAnd h2 h3))) fun e => ?_
  have hn : ∀ n, 20 ≤ n → i ≠ n ∧ j ≠ n ∧ k ≠ n := fun n h => ⟨by omega, by omega, by omega⟩
  obtain ⟨a0, b0, c0⟩ := hn 20 (by omega)
  obtain ⟨a1, b1, c1⟩ := hn 21 (by omega)
  obtain ⟨a2, b2, c2⟩ := hn 22 (by omega)
  obtain ⟨-, b3, c3⟩ := hn 23 (by omega)
  simp only [update_apply, a0, b0, c0, a1, b1, c1, a2, b2, c2, b3, c3, if_true,
    if_false, Nat.reduceEqDiff]
  exact Iff.rfl

/-- The chain condition with all order isomorphisms taken from the subsets of `q`. -/
def ChainB (q U δ : ZFSet.{0}) : ℕ → ZFSet.{0} → Prop
  | 0, γ => γ = δ
  | m + 1, γ => ∃ γ', γ' ⊆ δ ∧ γ'.IsOrdinal ∧ γ ⊆ γ' ∧
      Large U (fun x => ∃ f, f ⊆ q ∧ OtpF f x γ' γ) ∧ ChainB q U δ m γ'

lemma dChain (m : ℕ) : ∀ j < 10, j ≠ 3 → j ≠ 4 → j ≠ 6 →
    D fun e => ChainB (e 6) (e 4) (e 3) m (e j) := by
  induction m with
  | zero => exact fun j _ _ _ _ => dEq j 3
  | succ m ih =>
    intro j hj h3 h4 h6
    obtain ⟨k, hk, hjk⟩ : ∃ k, (k = 7 ∨ k = 8) ∧ j ≠ k := by
      by_cases h : j = 7
      · exact ⟨8, Or.inr rfl, by omega⟩
      · exact ⟨7, Or.inl rfl, h⟩
    refine dC (dExS k 3 (dAnd (dOrd k (by omega)) (dAnd (dSub j k (by omega)) (dAnd
      (dEx 10 4 (dAll 11 10 (dOtpF 11 k j (by omega) (by omega) (by omega))))
      (ih k (by omega) (by omega) (by omega) (by omega)))))) fun e => ?_
    have n1 : 3 ≠ k := by omega
    have n2 : 4 ≠ k := by omega
    have n3 : 6 ≠ k := by omega
    have n4 : k ≠ 10 := by omega
    have n5 : k ≠ 11 := by omega
    have n6 : j ≠ 10 := by omega
    have n7 : j ≠ 11 := by omega
    simp only [update_apply, hjk, n1, n2, n3, n4, n5, n6, n7, if_true, if_false, Nat.reduceEqDiff]
    exact Iff.rfl

/-- `P` is the power set of `δ` and `q` is the product of `δ` and `P`. -/
def Frame (δ P q : ZFSet.{0}) : Prop :=
  ((∀ x ∈ P, x ⊆ δ) ∧ ∀ x, x ⊆ δ → x ∈ P) ∧
    (∀ z ∈ q, ∃ a ∈ δ, ∃ b ∈ P, z = ZFSet.pair a b) ∧ ∀ a ∈ δ, ∀ b ∈ P, ZFSet.pair a b ∈ q

lemma dFrame : D fun e => Frame (e 3) (e 5) (e 6) := by
  refine dC (dAnd (dAnd (dAll 10 5 (dSub 10 3 (by omega))) (dAllS 10 3 (dMem 10 5)))
    (dAnd (dAll 10 6 (dEx 11 3 (dEx 12 5 (dPairEq 10 11 12 (by omega) (by omega) (by omega)))))
      (dAll 11 3 (dAll 12 5 (dPair 11 12 6 (by omega) (by omega)))))) fun e => ?_
  simp only [update_apply, if_true, if_false, Nat.reduceEqDiff]
  exact Iff.rfl

lemma frame_iff {δ P q : ZFSet.{0}} : Frame δ P q ↔ P = δ.powerset ∧ q = δ.prod δ.powerset := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain rfl : P = δ.powerset := by
      ext x
      rw [ZFSet.mem_powerset]
      exact ⟨h1 x, h2 x⟩
    refine ⟨rfl, ?_⟩
    ext z
    rw [ZFSet.mem_prod]
    refine ⟨h3 z, ?_⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    exact h4 a ha b hb
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨fun x h => ZFSet.mem_powerset.1 h, fun x h => ZFSet.mem_powerset.2 h⟩,
      fun z hz => ZFSet.mem_prod.1 hz, fun a ha b hb => ZFSet.pair_mem_prod.2 ⟨ha, hb⟩⟩

/-- The definition of a witness with all quantifiers bounded. -/
def WB (m : ℕ) (κ γ δ U P q : ZFSet.{0}) : Prop :=
  (∀ A ∈ U, A ⊆ P) ∧ (∀ A ∈ U, ∀ B, B ⊆ P → A ⊆ B → B ∈ U) ∧
  (∀ B, B ⊆ P → (B ∈ U ↔ ¬ Large U fun x => x ∉ B)) ∧
  (∀ β ∈ κ, ∀ S, S ⊆ q → (∀ ξ ∈ β, Large U fun x => ZFSet.pair ξ x ∈ S) →
    Large U fun x => ∀ ξ ∈ β, ZFSet.pair ξ x ∈ S) ∧
  (∀ S, S ⊆ q → (∀ ξ ∈ δ, Large U fun x => ZFSet.pair ξ x ∈ S) →
    Large U fun x => ∀ ξ ∈ x, ZFSet.pair ξ x ∈ S) ∧
  (∀ ξ ∈ δ, Large U fun x => ξ ∈ x) ∧
  (Large U fun x => ∃ β ∈ κ, ∃ f, f ⊆ q ∧ OtpF f x γ β) ∧ ChainB q U δ m γ

lemma dWB (m : ℕ) : D fun e => WB m (e 0) (e 1) (e 3) (e 4) (e 5) (e 6) := by
  have p : D fun e => ZFSet.pair (e 12) (e 11) ∈ e 13 := dPair 12 11 13 (by omega) (by omega)
  have h1 := dAll 10 4 (dSub 10 5 (by omega))
  have h2 := dAll 10 4 (dAllS 13 5 (dImp (dSub 10 13 (by omega)) (dMem 13 4)))
  have h3 := dAllS 13 5 (dIff (dMem 13 4) (dNot (dEx 10 4 (dAll 11 10 (dNot (dMem 11 13))))))
  have h4 := dAll 14 0 (dAllS 13 6 (dImp (dAll 12 14 (dEx 10 4 (dAll 11 10 p)))
    (dEx 10 4 (dAll 11 10 (dAll 12 14 p)))))
  have h5 := dAllS 13 6 (dImp (dAll 12 3 (dEx 10 4 (dAll 11 10 p)))
    (dEx 10 4 (dAll 11 10 (dAll 12 11 p))))
  have h6 := dAll 12 3 (dEx 10 4 (dAll 11 10 (dMem 12 11)))
  have h7 := dEx 10 4 (dAll 11 10 (dEx 14 0
    (dOtpF 11 1 14 (by omega) (by omega) (by omega))))
  refine dC (dAnd h1 (dAnd h2 (dAnd h3 (dAnd h4 (dAnd h5 (dAnd h6 (dAnd h7
    (dChain m 1 (by omega) (by omega) (by omega) (by omega))))))))) fun e => ?_
  simp only [update_apply, if_true, if_false, Nat.reduceEqDiff,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat]
  exact Iff.rfl

lemma otp_iff {δ x γ β : ZFSet.{0}} (hδ : δ.IsOrdinal) (hx : x ⊆ δ) (hβ : β ⊆ δ) :
    Otp x γ β ↔ ∃ f, f ⊆ δ.prod δ.powerset ∧ OtpF f x γ β := by
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    have key : ∀ a ∈ x, ∀ b ∈ β, ZFSet.pair a b ∈ f →
        ZFSet.pair a b ∈ ZFSet.sep (· ∈ f) (δ.prod δ.powerset) := fun a ha b hb h =>
      ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨hx ha, ZFSet.mem_powerset.2
        (hδ.isTransitive _ (hβ hb))⟩, h⟩
    refine ⟨ZFSet.sep (· ∈ f) (δ.prod δ.powerset), fun z hz => (ZFSet.mem_sep.1 hz).1, ?_, ?_, ?_⟩
    · intro a ha hγ
      obtain ⟨b, hb, h⟩ := h1 a ha hγ
      exact ⟨b, hb, key a ha b hb h⟩
    · intro b hb
      obtain ⟨a, ha, hγ, h⟩ := h2 b hb
      exact ⟨a, ha, hγ, key a ha b hb h⟩
    · intro a ha a' ha' hγ hγ' b hb b' hb' h h'
      exact h3 a ha a' ha' hγ hγ' b hb b' hb' (ZFSet.mem_sep.1 h).2 (ZFSet.mem_sep.1 h').2
  · rintro ⟨f, -, h⟩
    exact ⟨f, h⟩

lemma large_congr {U P : ZFSet.{0}} {θ θ' : ZFSet.{0} → Prop} (hU : ∀ A ∈ U, A ⊆ P)
    (h : ∀ x ∈ P, θ x ↔ θ' x) : Large U θ ↔ Large U θ' :=
  exists_congr fun _ => and_congr_right fun hA => forall₂_congr fun x hx => h x (hU _ hA hx)

lemma chain_iff {δ U : ZFSet.{0}} (hδ : δ.IsOrdinal) (hU : ∀ A ∈ U, A ⊆ δ.powerset) (m : ℕ) :
    ∀ γ, γ ⊆ δ → (Chain U δ m γ ↔ ChainB (δ.prod δ.powerset) U δ m γ) := by
  induction m with
  | zero => exact fun _ _ => Iff.rfl
  | succ m ih =>
    intro γ hγ
    refine exists_congr fun γ' => and_congr_right fun h1 => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (ih γ' h1)
    exact large_congr hU fun x hx => otp_iff hδ (ZFSet.mem_powerset.1 hx) hγ

lemma wit_iff {m : ℕ} {κ γ δ U : ZFSet.{0}} (hδ : δ.IsOrdinal) (hκ : κ ⊆ γ) (hγ : γ ⊆ δ) :
    Witness m κ γ δ U ↔ WB m κ γ δ U δ.powerset (δ.prod δ.powerset) := by
  have key : (∀ A ∈ U, A ⊆ δ.powerset) → ((Large U fun x => ∃ β ∈ κ, Otp x γ β) ↔
      Large U fun x => ∃ β ∈ κ, ∃ f, f ⊆ δ.prod δ.powerset ∧ OtpF f x γ β) := fun hU =>
    large_congr hU fun x hx => exists_congr fun β => and_congr_right fun hβ =>
      otp_iff hδ (ZFSet.mem_powerset.1 hx) (hδ.isTransitive _ (hγ (hκ hβ)))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, (key h1).1 h7, (chain_iff hδ h1 m γ hγ).1 h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, (key h1).2 h7, (chain_iff hδ h1 m γ hγ).2 h8⟩

/-- `x₂` contains an ordinal and a witness for it, provided that `x₀` is included in `x₁`. -/
def Rel (m : ℕ) (e : ℕ → ZFSet.{0}) : Prop :=
  e 0 ⊆ e 1 → ∃ δ ∈ e 2, ∃ U ∈ e 2, ∃ P ∈ e 2, ∃ q ∈ e 2,
    δ.IsOrdinal ∧ e 1 ⊆ δ ∧ Frame δ P q ∧ WB m (e 0) (e 1) δ U P q

lemma dRel (m : ℕ) : D (Rel m) := by
  refine dC (dImp (dSub 0 1 (by omega)) (dEx 3 2 (dEx 4 2 (dEx 5 2 (dEx 6 2
    (dAnd (dOrd 3 (by omega)) (dAnd (dSub 1 3 (by omega)) (dAnd dFrame (dWB m)))))))))
    fun e => ?_
  simp only [update_apply, if_true, if_false, Nat.reduceEqDiff,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat]
  exact Iff.rfl

lemma toZFSet_sub {α β : Ordinal.{0}} : α.toZFSet ⊆ β.toZFSet ↔ α ≤ β :=
  Ordinal.toZFSet_subset_toZFSet_iff

/-- The relation `Rel` for ordinals. -/
lemma rel_iff (m : ℕ) (κ γ : Ordinal.{0}) (w : ZFSet.{0}) : Rel m (asg κ γ w) ↔
    (κ ≤ γ → ∃ δ : Ordinal.{0}, ∃ U, δ.toZFSet ∈ w ∧ U ∈ w ∧ δ.toZFSet.powerset ∈ w ∧
      δ.toZFSet.prod δ.toZFSet.powerset ∈ w ∧ γ ≤ δ ∧
      Witness m κ.toZFSet γ.toZFSet δ.toZFSet U) := by
  show (κ.toZFSet ⊆ γ.toZFSet → ∃ δ ∈ w, ∃ U ∈ w, ∃ P ∈ w, ∃ q ∈ w, δ.IsOrdinal ∧
    γ.toZFSet ⊆ δ ∧ Frame δ P q ∧ WB m κ.toZFSet γ.toZFSet δ U P q) ↔ _
  rw [toZFSet_sub]
  refine forall_congr' fun hκ => ?_
  constructor
  · rintro ⟨δ, hδ, U, hU, P, hP, q, hq, ho, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := frame_iff.1 h2
    obtain ⟨d, rfl⟩ : ∃ d : Ordinal.{0}, d.toZFSet = δ := ⟨_, ho.toZFSet_rank_eq⟩
    exact ⟨d, U, hδ, hU, hP, hq, toZFSet_sub.1 h1, (wit_iff ho (toZFSet_sub.2 hκ) h1).2 h3⟩
  · rintro ⟨δ, U, hδ, hU, hP, hq, h1, h2⟩
    exact ⟨_, hδ, U, hU, _, hP, _, hq, ZFSet.isOrdinal_toZFSet _, toZFSet_sub.2 h1,
      frame_iff.2 ⟨rfl, rfl⟩, (wit_iff (ZFSet.isOrdinal_toZFSet _) (toZFSet_sub.2 hκ)
        (toZFSet_sub.2 h1)).1 h2⟩

lemma mem_four (a b c d : ZFSet.{0}) : a ∈ ({a, b, c, d} : ZFSet.{0}) ∧
    b ∈ ({a, b, c, d} : ZFSet.{0}) ∧ c ∈ ({a, b, c, d} : ZFSet.{0}) ∧
    d ∈ ({a, b, c, d} : ZFSet.{0}) := by
  simp

lemma four_V {lam : Ordinal.{0}} (hl : Order.IsSuccLimit lam) {a b c d : ZFSet.{0}}
    (ha : a ∈ V lam) (hb : b ∈ V lam) (hc : c ∈ V lam) (hd : d ∈ V lam) :
    ({a, b, c, d} : ZFSet.{0}) ∈ V lam := by
  have key : ∀ z : ZFSet.{0}, z ∈ V lam → z.rank < lam := fun z hz => ZFSet.mem_vonNeumann.1 hz
  refine ZFSet.mem_vonNeumann.2 ?_
  have h : ({a, b, c, d} : ZFSet.{0}).rank ≤
      max (max a.rank b.rank) (max c.rank d.rank) + 1 := by
    rw [ZFSet.rank_le_iff]
    intro z hz
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    refine Order.lt_add_one_iff.2 ?_
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  refine h.trans_lt (hl.add_one_lt ?_)
  exact max_lt (max_lt (key _ ha) (key _ hb)) (max_lt (key _ hc) (key _ hd))

lemma pow_V {lam : Ordinal.{0}} (hl : Order.IsSuccLimit lam) {x : ZFSet.{0}} (hx : x ∈ V lam) :
    x.powerset ∈ V lam := by
  refine ZFSet.mem_vonNeumann.2 ?_
  rw [ZFSet.rank_powerset]
  exact hl.succ_lt (ZFSet.mem_vonNeumann.1 hx)

lemma prod_V {lam : Ordinal.{0}} (hl : Order.IsSuccLimit lam) {x y : ZFSet.{0}} (hx : x ∈ V lam)
    (hy : y ∈ V lam) : x.prod y ∈ V lam := by
  have h1 : x ∪ y ∈ V lam := by
    refine ZFSet.mem_vonNeumann.2 ?_
    rw [ZFSet.rank_union]
    exact max_lt (ZFSet.mem_vonNeumann.1 hx) (ZFSet.mem_vonNeumann.1 hy)
  refine (super_V lam).2 _ (pow_V hl (pow_V hl h1)) _ fun z hz => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hz
  rw [ZFSet.mem_powerset]
  intro s hs
  rw [ZFSet.mem_powerset]
  intro t ht
  rw [ZFSet.mem_union]
  rcases ZFSet.mem_pair.1 hs with rfl | rfl
  · exact Or.inl (ZFSet.mem_singleton.1 ht ▸ ha)
  · rcases ZFSet.mem_pair.1 ht with rfl | rfl
    exacts [Or.inl ha, Or.inr hb]

lemma fold_iff {lam : Ordinal.{0}} (hE : Extendible lam) {κ : Ordinal.{0}} (hκ : κ < lam) (m : ℕ) :
    FoldSC m κ ↔ FoldSCIn lam m κ := by
  have hl := ext_limit hE
  refine and_congr_right fun _ => ?_
  have h1 : (∀ γ, κ ≤ γ → ∃ δ : Ordinal.{0}, ∃ U, γ ≤ δ ∧
      Witness m κ.toZFSet γ.toZFSet δ.toZFSet U) ↔ ∀ γ, ∃ w, Rel m (asg κ γ w) := by
    refine forall_congr' fun γ => ?_
    constructor
    · intro h
      by_cases hγ : κ ≤ γ
      · obtain ⟨δ, U, h2, h3⟩ := h hγ
        obtain ⟨i1, i2, i3, i4⟩ := mem_four δ.toZFSet U δ.toZFSet.powerset
          (δ.toZFSet.prod δ.toZFSet.powerset)
        exact ⟨_, (rel_iff m κ γ _).2 fun _ => ⟨δ, U, i1, i2, i3, i4, h2, h3⟩⟩
      · exact ⟨∅, (rel_iff m κ γ _).2 fun h => (hγ h).elim⟩
    · rintro ⟨w, hw⟩ hγ
      obtain ⟨δ, U, -, -, -, -, h2, h3⟩ := (rel_iff m κ γ w).1 hw hγ
      exact ⟨δ, U, h2, h3⟩
  have h2 : (∀ γ, κ ≤ γ → γ < lam → ∃ δ < lam, ∃ U ∈ V lam, γ ≤ δ ∧
      Witness m κ.toZFSet γ.toZFSet δ.toZFSet U) ↔
      ∀ γ < lam, ∃ w ∈ V lam, Rel m (asg κ γ w) := by
    refine forall_congr' fun γ => ?_
    constructor
    · intro h hlt
      by_cases hγ : κ ≤ γ
      · obtain ⟨δ, hδ, U, hU, h2, h3⟩ := h hγ hlt
        have j1 : δ.toZFSet ∈ V lam := ord_V.2 hδ
        obtain ⟨i1, i2, i3, i4⟩ := mem_four δ.toZFSet U δ.toZFSet.powerset
          (δ.toZFSet.prod δ.toZFSet.powerset)
        exact ⟨_, four_V hl j1 hU (pow_V hl j1) (prod_V hl j1 (pow_V hl j1)),
          (rel_iff m κ γ _).2 fun _ => ⟨δ, U, i1, i2, i3, i4, h2, h3⟩⟩
      · refine ⟨∅, ?_, (rel_iff m κ γ _).2 fun h => (hγ h).elim⟩
        rw [← Ordinal.toZFSet_zero]
        exact ord_V.2 ((zero_le).trans_lt hκ)
    · intro h hγ hlt
      obtain ⟨w, hwV, hw⟩ := h hlt
      obtain ⟨δ, U, i1, i2, -, -, h2, h3⟩ := (rel_iff m κ γ w).1 hw hγ
      exact ⟨δ, ord_V.1 ((super_V lam).1 w hwV _ i1), U, (super_V lam).1 w hwV _ i2, h2, h3⟩
  rw [h1, h2]
  exact reflect hE hκ (dRel m)

theorem result : ∀ lam : Ordinal.{0}, Extendible lam → ∀ κ < lam,
    (∀ ψ, Bounded ψ → ((∀ γ, ∃ w, Sat Set.univ ψ (asg κ γ w)) ↔
      ∀ γ < lam, ∃ w ∈ V lam, Sat (V lam) ψ (asg κ γ w))) ∧
    ∀ m, FoldSC m κ ↔ FoldSCIn lam m κ := by
  intro lam hE κ hκ
  refine ⟨fun ψ hψ => ?_, fold_iff hE hκ⟩
  refine (reflect hE hκ ⟨ψ, hψ, fun _ => Iff.rfl⟩).trans ?_
  refine forall₂_congr fun γ hγ => exists_congr fun w => and_congr_right fun hw => ?_
  refine (abs (super_V lam) ψ hψ _ fun n => ?_).symm
  simp only [asg]
  split_ifs
  · exact ord_V.2 hκ
  · exact ord_V.2 hγ
  · exact hw
  · rw [← Ordinal.toZFSet_zero]
    exact ord_V.2 ((zero_le).trans_lt hκ)

end Mo403123

theorem OMA.solution : type_of% @OMA.S_mo_403123.main := Mo403123.result
