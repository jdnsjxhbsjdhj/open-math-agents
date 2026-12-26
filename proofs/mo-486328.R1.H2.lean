import OMAReductions.R_mo_486328_R1

/-!
# Proof of mo-486328.R1.H2

We prove `OMA.R_mo_486328_R1.H2`: a single universal univariate substitution sending `var i` to
`(var 0 ^ (i + 1))!` preserves inequality of normal forms for all pairs of terms.
-/

namespace Mo486328H2

open OMA.S_mo_486328

private abbrev L := List ℕ
private abbrev T := ℕ × L
private abbrev P := List T

private def encL : L → ℕ :=
  List.rec (motive := fun _ : L => ℕ) 0 fun a _ r => Nat.pair a r + 1

private def encP : P → ℕ :=
  List.rec (motive := fun _ : P => ℕ) 0 fun t _ r => Nat.pair (Nat.pair t.1 (encL t.2)) r + 1

private def insM (a : ℕ) : L → L :=
  List.rec (motive := fun _ : L => L) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih

private def mrgM (m₁ m₂ : L) : L :=
  m₁.foldl (fun acc a => insM a acc) m₂

private def insT (t : T) (p : P) : P :=
  @ite P (t.1 = 0) (Nat.decEq t.1 0) p
    (@List.rec T (fun _ => P) [t]
      (fun (b : T) (l ih : P) =>
        @ite P (encL t.2 = encL b.2) (Nat.decEq (encL t.2) (encL b.2)) ((t.1 + b.1, b.2) :: l)
          (@ite P (encL t.2 ≤ encL b.2) (Nat.decLe (encL t.2) (encL b.2)) (t :: b :: l) (b :: ih))) p)

private def addP (p₁ p₂ : P) : P :=
  p₁.foldl (fun acc t => insT t acc) p₂

private def mulMP (t : T) (p : P) : P :=
  p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []

private def mulP (p₁ p₂ : P) : P :=
  p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []

private def factP (p : P) : P :=
  let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
  let r := p.filter fun t => !t.2.isEmpty
  List.casesOn (motive := fun _ : P => P) r [(c.factorial, [])] fun _ _ =>
    Nat.rec [(1, [2 * encP r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c

private noncomputable def normT : Term → P :=
  Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP

private def ovz : Term → Prop :=
  Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a

private noncomputable def subst (s : ℕ → Term) : Term → Term :=
  Term.rec .zero .one s (fun _ _ => .add) (fun _ _ => .mul) fun _ => .factorial

private theorem ite_pos' {α : Type} {c : Prop} {d : Decidable c} {a b : α}
    (h : c) : @ite α c d a b = a := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue _ => rfl

private theorem ite_neg' {α : Type} {c : Prop} {d : Decidable c} {a b : α}
    (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue h' => exact absurd h' h

private theorem encL_inj : Function.Injective encL := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encL] at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [encL] at h
    | cons b l₂ =>
      simp only [encL, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [h.1, ih h.2]

private theorem encP_inj : Function.Injective encP := by
  intro p₁ p₂ h
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp [encP] at h
  | cons t₁ p₁ ih =>
    cases p₂ with
    | nil => simp [encP] at h
    | cons t₂ p₂ =>
      rcases t₁ with ⟨c₁, m₁⟩
      rcases t₂ with ⟨c₂, m₂⟩
      simp only [encP, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [h.1.1, encL_inj h.1.2, ih h.2]

private theorem mem_encL_lt {x : ℕ} {l : L} (hx : x ∈ l) : x < encL l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.lt_succ_of_le (Nat.left_le_pair x (encL l))
    · exact Nat.lt_succ_of_le (le_trans (Nat.le_of_lt (ih hx)) (Nat.right_le_pair a (encL l)))

private theorem atom_lt_encP {t : T} {p : P} {a : ℕ} (ht : t ∈ p) (ha : a ∈ t.2) : a < encP p := by
  induction p with
  | nil => cases ht
  | cons b p ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · have ha' : a < encL t.2 := mem_encL_lt ha
      have h1 : encL t.2 ≤ Nat.pair t.1 (encL t.2) := Nat.right_le_pair t.1 (encL t.2)
      have h2 : Nat.pair t.1 (encL t.2) ≤ Nat.pair (Nat.pair t.1 (encL t.2)) (encP p) :=
        Nat.left_le_pair _ _
      exact Nat.lt_succ_of_le (le_trans (Nat.le_of_lt ha') (le_trans h1 h2))
    · have ha' : a < encP p := ih ht
      have h1 : encP p ≤ Nat.pair (Nat.pair b.1 (encL b.2)) (encP p) := Nat.right_le_pair _ _
      exact Nat.lt_succ_of_le (le_trans (Nat.le_of_lt ha') h1)

private noncomputable def decL (n : ℕ) : L :=
  Nat.strongRecOn (motive := fun _ => L) n fun m rec =>
    match m with
    | 0 => []
    | k + 1 => k.unpair.1 :: rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))

private noncomputable def decP (n : ℕ) : P :=
  Nat.strongRecOn (motive := fun _ => P) n fun m rec =>
    match m with
    | 0 => []
    | k + 1 =>
      ((k.unpair.1).unpair.1, decL (k.unpair.1).unpair.2) ::
        rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))

private theorem decL_zero : decL 0 = [] := by
  dsimp only [decL]; rw [Nat.strongRecOn_eq]

private theorem decL_succ (k : ℕ) : decL (k + 1) = k.unpair.1 :: decL k.unpair.2 := by
  dsimp only [decL]; rw [Nat.strongRecOn_eq]

private theorem decP_zero : decP 0 = [] := by
  dsimp only [decP]; rw [Nat.strongRecOn_eq]

private theorem decP_succ (k : ℕ) :
    decP (k + 1) = ((k.unpair.1).unpair.1, decL (k.unpair.1).unpair.2) :: decP k.unpair.2 := by
  dsimp only [decP]; rw [Nat.strongRecOn_eq]

private theorem decL_encL (l : L) : decL (encL l) = l := by
  induction l with
  | nil => exact decL_zero
  | cons a l ih =>
    change decL (Nat.pair a (encL l) + 1) = a :: l
    rw [decL_succ, Nat.unpair_pair, ih]

private theorem decP_encP (p : P) : decP (encP p) = p := by
  induction p with
  | nil => exact decP_zero
  | cons t p ih =>
    rcases t with ⟨c, m⟩
    change decP (Nat.pair (Nat.pair c (encL m)) (encP p) + 1) = (c, m) :: p
    rw [decP_succ]
    simp only [Nat.unpair_pair, decL_encL, ih]

private def CanonM (m : L) : Prop :=
  m.Pairwise (· ≤ ·)

private def CanonP (p : P) : Prop :=
  (∀ t ∈ p, t.1 ≠ 0 ∧ CanonM t.2) ∧ p.Pairwise (fun t₁ t₂ => encL t₁.2 < encL t₂.2)

private theorem insM_perm (a : ℕ) (m : L) : (insM a m).Perm (a :: m) := by
  induction m with
  | nil => simp [insM]
  | cons b l ih =>
    simp only [insM]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

private theorem insM_canon (a : ℕ) {m : L} (hm : CanonM m) : CanonM (insM a m) := by
  induction m with
  | nil => exact List.pairwise_singleton _ _
  | cons b l ih =>
    rcases List.pairwise_cons.mp hm with ⟨hb, hl⟩
    simp only [insM]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hb, hl⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact le_trans h (hb x hx)
    · refine List.pairwise_cons.mpr ⟨?_, ih hl⟩
      intro x hx
      have hp : x ∈ a :: l := (insM_perm a l).subset hx
      rcases List.mem_cons.mp hp with rfl | hx
      · omega
      · exact hb x hx

private theorem mrgM_perm (m₁ m₂ : L) : (mrgM m₁ m₂).Perm (m₁ ++ m₂) := by
  dsimp only [mrgM]
  induction m₁ generalizing m₂ with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.cons_append]
    exact (ih (insM a m₂)).trans ((List.Perm.append_left l (insM_perm a m₂)).trans List.perm_middle)

private theorem mrgM_canon {m₁ m₂ : L} (hm₂ : CanonM m₂) : CanonM (mrgM m₁ m₂) := by
  dsimp only [mrgM]
  induction m₁ generalizing m₂ with
  | nil => exact hm₂
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (insM_canon a hm₂)

private theorem mem_insT_snd {t : T} {p : P} {x : T} (hx : x ∈ insT t p) :
    x.2 = t.2 ∨ ∃ b ∈ p, x.2 = b.2 := by
  by_cases ht : t.1 = 0
  · dsimp only [insT] at hx
    rw [ite_pos' ht] at hx
    exact Or.inr ⟨x, hx, rfl⟩
  · dsimp only [insT] at hx
    rw [ite_neg' ht] at hx
    induction p with
    | nil =>
      simp only [List.mem_singleton] at hx
      exact Or.inl (congrArg Prod.snd hx)
    | cons b l ih =>
      dsimp only at hx
      by_cases heq : encL t.2 = encL b.2
      · rw [ite_pos' heq] at hx
        rcases List.mem_cons.mp hx with hxb | hx
        · rw [hxb]; exact Or.inr ⟨b, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem b hx, rfl⟩
      · rw [ite_neg' heq] at hx
        by_cases hle : encL t.2 ≤ encL b.2
        · rw [ite_pos' hle] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr ⟨x, hx, rfl⟩
        · rw [ite_neg' hle] at hx
          rcases List.mem_cons.mp hx with hxb | hx
          · rw [hxb]; exact Or.inr ⟨b, List.mem_cons_self, rfl⟩
          · rcases ih hx with h | ⟨b', hb', h⟩
            · exact Or.inl h
            · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', h⟩

private theorem insT_canon {t : T} {p : P} (hm : CanonM t.2) (hp : CanonP p) :
    CanonP (insT t p) := by
  by_cases ht : t.1 = 0
  · dsimp only [insT]; rw [ite_pos' ht]; exact hp
  · dsimp only [insT]; rw [ite_neg' ht]
    induction p with
    | nil =>
      refine ⟨fun x hx => ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton] at hx
      rw [hx]; exact ⟨ht, hm⟩
    | cons b l ih =>
      rcases hp with ⟨hmem, hpw⟩
      rcases List.pairwise_cons.mp hpw with ⟨hbpw, hlpw⟩
      have hb_ok : b.1 ≠ 0 ∧ CanonM b.2 := hmem b List.mem_cons_self
      have hl_canon : CanonP l :=
        ⟨fun x hx => hmem x (List.mem_cons_of_mem b hx), hlpw⟩
      dsimp only
      by_cases heq : encL t.2 = encL b.2
      · rw [ite_pos' heq]
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨by omega, hb_ok.2⟩
          · exact hmem x (List.mem_cons_of_mem b hx)
        · exact List.pairwise_cons.mpr ⟨hbpw, hlpw⟩
      · rw [ite_neg' heq]
        by_cases hle : encL t.2 ≤ encL b.2
        · rw [ite_pos' hle]
          have hlt : encL t.2 < encL b.2 := Nat.lt_of_le_of_ne hle heq
          constructor
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨ht, hm⟩
            · exact hmem x hx
          · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hbpw, hlpw⟩⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hlt
            · exact lt_trans hlt (hbpw x hx)
        · rw [ite_neg' hle]
          have hlt : encL b.2 < encL t.2 := Nat.lt_of_not_le hle
          rcases ih hl_canon with ⟨ihmem, ihpw⟩
          constructor
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hb_ok
            · exact ihmem x hx
          · refine List.pairwise_cons.mpr ⟨?_, ihpw⟩
            intro x hx
            have hx' : x ∈ insT t l := by dsimp only [insT]; rw [ite_neg' ht]; exact hx
            rcases mem_insT_snd hx' with h | ⟨b', hb', h⟩
            · rw [h]; exact hlt
            · rw [h]; exact hbpw b' hb'

private theorem addP_foldl_canon {acc q : P} (hacc : CanonP acc) (hq : ∀ t ∈ q, CanonM t.2) :
    CanonP (q.foldl (fun a t => insT t a) acc) := by
  induction q generalizing acc with
  | nil => exact hacc
  | cons t tl ih =>
    simp only [List.foldl_cons]
    exact ih (insT_canon (hq t List.mem_cons_self) hacc)
      fun x hx => hq x (List.mem_cons_of_mem t hx)

private theorem addP_canon {p₁ p₂ : P} (h₁ : ∀ t ∈ p₁, CanonM t.2) (h₂ : CanonP p₂) :
    CanonP (addP p₁ p₂) :=
  addP_foldl_canon h₂ h₁

private theorem mulMP_canon (t : T) {p : P} (hp : CanonP p) : CanonP (mulMP t p) := by
  dsimp only [mulMP]
  have hgen : ∀ (acc q : P), CanonP acc → (∀ b ∈ q, CanonM b.2) →
      CanonP (q.foldl (fun a b => insT (t.1 * b.1, mrgM t.2 b.2) a) acc) := by
    intro acc q hacc hq
    induction q generalizing acc with
    | nil => exact hacc
    | cons b l ih =>
      simp only [List.foldl_cons]
      exact ih _ (insT_canon (t := (t.1 * b.1, mrgM t.2 b.2))
        (mrgM_canon (hq b List.mem_cons_self)) hacc)
        fun x hx => hq x (List.mem_cons_of_mem b hx)
  exact hgen [] p ⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩ fun b hb => (hp.1 b hb).2

private theorem mulP_canon {p₁ p₂ : P} (h₁ : ∀ t ∈ p₁, CanonM t.2) (h₂ : CanonP p₂) :
    CanonP (mulP p₁ p₂) := by
  dsimp only [mulP]
  have hgen : ∀ (acc q : P), CanonP acc → (∀ t ∈ q, CanonM t.2) →
      CanonP (q.foldl (fun a t => addP a (mulMP t p₂)) acc) := by
    intro acc q hacc hq
    induction q generalizing acc with
    | nil => exact hacc
    | cons t tl ih =>
      simp only [List.foldl_cons]
      exact ih _ (addP_canon (fun x hx => (hacc.1 x hx).2) (mulMP_canon t h₂))
        fun x hx => hq x (List.mem_cons_of_mem t hx)
  exact hgen [] p₁ ⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩ h₁

private theorem filter_canon {p : P} (hp : CanonP p) (pred : T → Bool) :
    CanonP (p.filter pred) :=
  ⟨fun t ht => hp.1 t (List.mem_of_mem_filter ht), hp.2.sublist (List.filter_sublist)⟩

private def factLoop (r : P) : ℕ → P :=
  Nat.rec [(1, [2 * encP r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc)

private theorem factLoop_canon {r : P} (hr : CanonP r) (k : ℕ) : CanonP (factLoop r k) := by
  induction k with
  | zero =>
    refine ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩
    change t ∈ [(1, [2 * encP r + 1])] at ht
    rw [List.mem_singleton.mp ht]
    exact ⟨Nat.one_ne_zero, List.pairwise_singleton _ _⟩
  | succ k ih =>
    change CanonP (mulP (insT (k + 1, []) r) (factLoop r k))
    have hi : CanonP (insT (k + 1, []) r) := insT_canon (t := (k + 1, [])) List.Pairwise.nil hr
    exact mulP_canon (fun t ht => (hi.1 t ht).2) ih

private def constPart (p : P) : ℕ :=
  (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0

private def nonConstPart (p : P) : P :=
  p.filter fun t => !t.2.isEmpty

private theorem factP_of_nonConst_eq_nil {p : P} (he : nonConstPart p = []) :
    factP p = [((constPart p).factorial, [])] := by
  dsimp only [factP]
  change List.casesOn (motive := fun _ : P => P) (nonConstPart p)
      [((constPart p).factorial, [])] (fun _ _ => factLoop (nonConstPart p) (constPart p)) =
    [((constPart p).factorial, [])]
  rw [he]

private theorem factP_of_nonConst_ne_nil {p : P} (hne : nonConstPart p ≠ []) :
    factP p = factLoop (nonConstPart p) (constPart p) := by
  dsimp only [factP]
  change List.casesOn (motive := fun _ : P => P) (nonConstPart p)
      [((constPart p).factorial, [])] (fun _ _ => factLoop (nonConstPart p) (constPart p)) =
    factLoop (nonConstPart p) (constPart p)
  cases h : nonConstPart p with
  | nil => exact absurd h hne
  | cons _ _ => rfl

private theorem factP_canon {p : P} (hp : CanonP p) : CanonP (factP p) := by
  have hr : CanonP (nonConstPart p) := filter_canon hp _
  by_cases h : nonConstPart p = []
  · rw [factP_of_nonConst_eq_nil h]
    refine ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at ht
    rw [ht]
    exact ⟨Nat.factorial_ne_zero _, List.Pairwise.nil⟩
  · rw [factP_of_nonConst_ne_nil h]
    exact factLoop_canon hr (constPart p)

private theorem normT_canon (t : Term) : CanonP (normT t) := by
  induction t with
  | zero => exact ⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩
  | one =>
    refine ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩
    change t ∈ [(1, [])] at ht
    rw [List.mem_singleton.mp ht]; exact ⟨Nat.one_ne_zero, List.Pairwise.nil⟩
  | var i =>
    refine ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩
    change t ∈ [(1, [2 * i])] at ht
    rw [List.mem_singleton.mp ht]; exact ⟨Nat.one_ne_zero, List.pairwise_singleton _ _⟩
  | add l r ihl ihr => exact addP_canon (fun x hx => (ihl.1 x hx).2) ihr
  | mul l r ihl ihr => exact mulP_canon (fun x hx => (ihl.1 x hx).2) ihr
  | factorial arg ih => exact factP_canon ih

private noncomputable def toMon (m : L) : MvPolynomial ℕ ℕ :=
  (m.map MvPolynomial.X).prod

private theorem toMon_nil : toMon [] = 1 := by simp [toMon]

private theorem toMon_cons (a : ℕ) (m : L) : toMon (a :: m) = MvPolynomial.X a * toMon m := by
  simp [toMon]

private noncomputable def toPoly (p : P) : MvPolynomial ℕ ℕ :=
  (p.map fun t => MvPolynomial.C t.1 * toMon t.2).sum

private theorem toPoly_nil : toPoly [] = 0 := by simp [toPoly]

private theorem toPoly_cons (t : T) (p : P) :
    toPoly (t :: p) = MvPolynomial.C t.1 * toMon t.2 + toPoly p := rfl

private noncomputable def monFinsupp : L → (ℕ →₀ ℕ)
  | [] => 0
  | a :: m => Finsupp.single a 1 + monFinsupp m

private theorem toMon_eq_monomial (m : L) :
    toMon m = MvPolynomial.monomial (monFinsupp m) 1 := by
  induction m with
  | nil => simp [toMon, monFinsupp]
  | cons a m ih =>
    rw [toMon_cons, monFinsupp, ih,
      show (MvPolynomial.X a : MvPolynomial ℕ ℕ) = MvPolynomial.monomial (Finsupp.single a 1) 1 from rfl,
      MvPolynomial.monomial_mul, mul_one]

private theorem monFinsupp_apply (m : L) (a : ℕ) : monFinsupp m a = m.count a := by
  induction m with
  | nil => simp [monFinsupp]
  | cons b m ih =>
    simp only [monFinsupp, Finsupp.coe_add, Pi.add_apply, List.count_cons, ih]
    by_cases h : b = a
    · subst h; simp; omega
    · simp [h]

private theorem monFinsupp_inj_of_canon {m₁ m₂ : L} (h₁ : CanonM m₁) (h₂ : CanonM m₂)
    (heq : monFinsupp m₁ = monFinsupp m₂) : m₁ = m₂ := by
  have hperm : m₁.Perm m₂ := by
    rw [List.perm_iff_count]
    intro a
    rw [← monFinsupp_apply m₁ a, ← monFinsupp_apply m₂ a, heq]
  exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h₁ h₂

private theorem toPoly_coeff_lt_eq_zero {p : P} {e : L} (he : CanonM e)
    (hp : ∀ b ∈ p, CanonM b.2 ∧ encL e < encL b.2) :
    (toPoly p).coeff (monFinsupp e) = 0 := by
  induction p with
  | nil => simp [toPoly]
  | cons b l ih =>
    have hb := hp b List.mem_cons_self
    have hl := ih fun x hx => hp x (List.mem_cons_of_mem b hx)
    simp only [toPoly, List.map_cons, List.sum_cons, MvPolynomial.coeff_add, toMon_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hl ⊢
    have hne : monFinsupp b.2 ≠ monFinsupp e := fun h =>
      (Nat.ne_of_lt hb.2) (congrArg encL (monFinsupp_inj_of_canon hb.1 he h).symm)
    rw [if_neg hne, zero_add]
    exact hl

private theorem toPoly_head_coeff {t : T} {p : P} (hp : CanonP (t :: p)) :
    (toPoly (t :: p)).coeff (monFinsupp t.2) = t.1 := by
  have ht : t.1 ≠ 0 ∧ CanonM t.2 := hp.1 t List.mem_cons_self
  have hpw := (List.pairwise_cons.mp hp.2).1
  have hrest : (toPoly p).coeff (monFinsupp t.2) = 0 :=
    toPoly_coeff_lt_eq_zero ht.2 fun b hb =>
      ⟨(hp.1 b (List.mem_cons_of_mem t hb)).2, hpw b hb⟩
  rw [toPoly_cons, MvPolynomial.coeff_add, toMon_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial, if_pos rfl, hrest, add_zero]

private theorem toPoly_inj {p₁ p₂ : P} (h₁ : CanonP p₁) (h₂ : CanonP p₂)
    (heq : toPoly p₁ = toPoly p₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons t₂ q₂ =>
      have hc := toPoly_head_coeff h₂
      have ht : t₂.1 ≠ 0 := (h₂.1 t₂ List.mem_cons_self).1
      rw [← heq] at hc
      simp [toPoly] at hc
      exact absurd hc.symm ht
  | cons t₁ q₁ ih =>
    cases p₂ with
    | nil =>
      have hc := toPoly_head_coeff h₁
      have ht : t₁.1 ≠ 0 := (h₁.1 t₁ List.mem_cons_self).1
      rw [heq] at hc
      simp [toPoly] at hc
      exact absurd hc.symm ht
    | cons t₂ q₂ =>
      have hpw₁ := List.pairwise_cons.mp h₁.2
      have hpw₂ := List.pairwise_cons.mp h₂.2
      have hq₁ : CanonP q₁ := ⟨fun x hx => h₁.1 x (List.mem_cons_of_mem t₁ hx), hpw₁.2⟩
      have hq₂ : CanonP q₂ := ⟨fun x hx => h₂.1 x (List.mem_cons_of_mem t₂ hx), hpw₂.2⟩
      rcases lt_trichotomy (encL t₁.2) (encL t₂.2) with hlt | henc | hgt
      · have h0 : (toPoly (t₂ :: q₂)).coeff (monFinsupp t₁.2) = 0 :=
          toPoly_coeff_lt_eq_zero (h₁.1 t₁ List.mem_cons_self).2 fun b hb => by
            rcases List.mem_cons.mp hb with hbt | hb
            · rw [hbt]; exact ⟨(h₂.1 t₂ List.mem_cons_self).2, hlt⟩
            · exact ⟨(h₂.1 b (List.mem_cons_of_mem t₂ hb)).2, lt_trans hlt (hpw₂.1 b hb)⟩
        have hc := toPoly_head_coeff h₁
        rw [heq, h0] at hc
        exact absurd hc.symm (h₁.1 t₁ List.mem_cons_self).1
      · have hm : t₁.2 = t₂.2 := encL_inj henc
        have hc1 := toPoly_head_coeff h₁
        have hc2 := toPoly_head_coeff h₂
        rw [heq, hm] at hc1
        have hc : t₁.1 = t₂.1 := hc1.symm.trans hc2
        have ht : t₁ = t₂ := Prod.ext hc hm
        subst ht
        have heq' : MvPolynomial.C t₁.1 * toMon t₁.2 + toPoly q₁ =
            MvPolynomial.C t₁.1 * toMon t₁.2 + toPoly q₂ := heq
        rw [ih hq₁ hq₂ (add_left_cancel heq')]
      · have h0 : (toPoly (t₁ :: q₁)).coeff (monFinsupp t₂.2) = 0 :=
          toPoly_coeff_lt_eq_zero (h₂.1 t₂ List.mem_cons_self).2 fun b hb => by
            rcases List.mem_cons.mp hb with hbt | hb
            · rw [hbt]; exact ⟨(h₁.1 t₁ List.mem_cons_self).2, hgt⟩
            · exact ⟨(h₁.1 b (List.mem_cons_of_mem t₁ hb)).2, lt_trans hgt (hpw₁.1 b hb)⟩
        have hc := toPoly_head_coeff h₂
        rw [← heq, h0] at hc
        exact absurd hc.symm (h₂.1 t₂ List.mem_cons_self).1

private theorem toMon_insM (a : ℕ) (m : L) :
    toMon (insM a m) = MvPolynomial.X a * toMon m := by
  have hp : ((insM a m).map (MvPolynomial.X : ℕ → MvPolynomial ℕ ℕ)).Perm
      ((a :: m).map MvPolynomial.X) :=
    (insM_perm a m).map MvPolynomial.X
  simpa [toMon] using hp.prod_eq

private theorem toMon_mrgM (m₁ m₂ : L) :
    toMon (mrgM m₁ m₂) = toMon m₁ * toMon m₂ := by
  have hp : ((mrgM m₁ m₂).map (MvPolynomial.X : ℕ → MvPolynomial ℕ ℕ)).Perm
      ((m₁ ++ m₂).map MvPolynomial.X) :=
    (mrgM_perm m₁ m₂).map MvPolynomial.X
  simpa [toMon, List.map_append, List.prod_append] using hp.prod_eq

private theorem toPoly_insT (t : T) (p : P) :
    toPoly (insT t p) = MvPolynomial.C t.1 * toMon t.2 + toPoly p := by
  rcases t with ⟨c, m⟩
  rcases eq_or_ne c 0 with rfl | hc
  · dsimp only [insT]; rw [ite_pos' rfl, map_zero, zero_mul, zero_add]
  · dsimp only [insT]; rw [ite_neg' hc]
    induction p with
    | nil => rw [toPoly_cons, toPoly_nil]
    | cons b l ih =>
      rcases b with ⟨c', m'⟩
      dsimp only
      rcases eq_or_ne (encL m) (encL m') with heq | heq
      · rw [ite_pos' heq]
        have hm : m = m' := encL_inj heq
        subst hm
        simp only [toPoly, List.map_cons, List.sum_cons, map_add, add_mul, add_assoc]
      · rw [ite_neg' heq]
        rcases Nat.lt_or_ge (encL m') (encL m) with hlt | hle
        · rw [ite_neg' (Nat.not_le_of_gt hlt)]
          change MvPolynomial.C c' * toMon m' + toPoly _ = _
          rw [ih, toPoly_cons]; ring
        · rw [ite_pos' hle]
          rfl

private theorem toPoly_addP (p₁ p₂ : P) :
    toPoly (addP p₁ p₂) = toPoly p₁ + toPoly p₂ := by
  dsimp only [addP]
  induction p₁ generalizing p₂ with
  | nil => rw [List.foldl_nil, toPoly_nil, zero_add]
  | cons t tl ih =>
    rw [List.foldl_cons, ih (insT t p₂), toPoly_insT, toPoly_cons]
    ring

private theorem toPoly_mulMP (t : T) (p : P) :
    toPoly (mulMP t p) = MvPolynomial.C t.1 * toMon t.2 * toPoly p := by
  dsimp only [mulMP]
  have hgen : ∀ (acc q : P),
      toPoly (q.foldl (fun a b => insT (t.1 * b.1, mrgM t.2 b.2) a) acc) =
        toPoly acc + MvPolynomial.C t.1 * toMon t.2 * toPoly q := by
    intro acc q
    induction q generalizing acc with
    | nil => rw [List.foldl_nil, toPoly_nil, mul_zero, add_zero]
    | cons b l ih =>
      rw [List.foldl_cons, ih, toPoly_insT, toMon_mrgM, toPoly_cons, map_mul]
      ring
  rw [hgen [] p, toPoly_nil, zero_add]

private theorem toPoly_mulP (p₁ p₂ : P) :
    toPoly (mulP p₁ p₂) = toPoly p₁ * toPoly p₂ := by
  dsimp only [mulP]
  have hgen : ∀ (acc q : P),
      toPoly (q.foldl (fun a t => addP a (mulMP t p₂)) acc) =
        toPoly acc + toPoly q * toPoly p₂ := by
    intro acc q
    induction q generalizing acc with
    | nil => rw [List.foldl_nil, toPoly_nil, zero_mul, add_zero]
    | cons t tl ih =>
      rw [List.foldl_cons, ih, toPoly_addP, toPoly_mulMP, toPoly_cons]
      ring
  rw [hgen [] p₁, toPoly_nil, zero_add]

private def mapLWith (f : ℕ → ℕ) : L → L
  | [] => []
  | a :: m => insM (f a) (mapLWith f m)

private def mapPWith (f : ℕ → ℕ) : P → P
  | [] => []
  | t :: p => insT (t.1, mapLWith f t.2) (mapPWith f p)

private theorem mapLWith_perm (f : ℕ → ℕ) (m : L) : (mapLWith f m).Perm (m.map f) := by
  induction m with
  | nil => simp [mapLWith]
  | cons a m ih =>
    simp only [mapLWith, List.map_cons]
    exact (insM_perm (f a) (mapLWith f m)).trans (List.Perm.cons (f a) ih)

private theorem mapLWith_canon (f : ℕ → ℕ) (m : L) : CanonM (mapLWith f m) := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons a m ih => exact insM_canon (f a) ih

private theorem mapPWith_canon (f : ℕ → ℕ) (p : P) : CanonP (mapPWith f p) := by
  induction p with
  | nil => exact ⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩
  | cons t p ih => exact insT_canon (mapLWith_canon f t.2) ih

private theorem mem_mapPWith_atoms {f : ℕ → ℕ} {p : P} {t : T} {x : ℕ}
    (ht : t ∈ mapPWith f p) (hx : x ∈ t.2) : ∃ u ∈ p, ∃ a ∈ u.2, f a = x := by
  induction p generalizing t with
  | nil => cases ht
  | cons b p ih =>
    simp only [mapPWith] at ht
    rcases mem_insT_snd ht with hm | ⟨b', hb', hm⟩
    · rw [hm] at hx
      have hmem : x ∈ b.2.map f := (mapLWith_perm f b.2).subset hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
      exact ⟨b, List.mem_cons_self, a, ha, rfl⟩
    · have hx' : x ∈ b'.2 := hm ▸ hx
      obtain ⟨u, hu, a, ha, hfa⟩ := ih hb' hx'
      exact ⟨u, List.mem_cons_of_mem b hu, a, ha, hfa⟩

private theorem mapLWith_congr {f g : ℕ → ℕ} {m : L} (h : ∀ a ∈ m, f a = g a) :
    mapLWith f m = mapLWith g m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [mapLWith]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem mapPWith_congr {f g : ℕ → ℕ} {p : P} (h : ∀ t ∈ p, ∀ a ∈ t.2, f a = g a) :
    mapPWith f p = mapPWith g p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [mapPWith]
    rw [mapLWith_congr (h t List.mem_cons_self),
      ih fun x hx a ha => h x (List.mem_cons_of_mem t hx) a ha]

private theorem toMon_mapLWith (f : ℕ → ℕ) (m : L) :
    toMon (mapLWith f m) = MvPolynomial.rename f (toMon m) := by
  have hp : ((mapLWith f m).map (MvPolynomial.X : ℕ → MvPolynomial ℕ ℕ)).Perm
      ((m.map f).map MvPolynomial.X) :=
    (mapLWith_perm f m).map MvPolynomial.X
  simp only [toMon]
  rw [hp.prod_eq, List.map_map]
  clear hp
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, map_mul,
      MvPolynomial.rename_X, ih]

private theorem toPoly_mapPWith (f : ℕ → ℕ) (p : P) :
    toPoly (mapPWith f p) = MvPolynomial.rename f (toPoly p) := by
  induction p with
  | nil => rw [mapPWith, toPoly_nil, map_zero]
  | cons t p ih =>
    rw [mapPWith, toPoly_insT, toMon_mapLWith, ih, toPoly_cons, map_add, map_mul,
      MvPolynomial.rename_C]

private def xPow : ℕ → Term
  | 0 => .var 0
  | n + 1 => .mul (.var 0) (xPow n)

private def s (i : ℕ) : Term :=
  .factorial (xPow i)

private theorem ovz_xPow (n : ℕ) : ovz (xPow n) := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact ⟨rfl, ih⟩

private theorem ovz_s (i : ℕ) : ovz (s i) :=
  ovz_xPow i

private def uPoly (i : ℕ) : P :=
  [(1, List.replicate (i + 1) 0)]

private def uAtom (i : ℕ) : ℕ :=
  2 * encP (uPoly i) + 1

private theorem canonM_replicate_zero (k : ℕ) : CanonM (List.replicate k 0) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.replicate_succ]
    exact List.pairwise_cons.mpr ⟨fun x hx => by simp [List.mem_replicate.mp hx], ih⟩

private theorem uPoly_canon (i : ℕ) : CanonP (uPoly i) := by
  refine ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩
  simp only [uPoly, List.mem_singleton] at ht
  rw [ht]
  exact ⟨Nat.one_ne_zero, canonM_replicate_zero (i + 1)⟩

private theorem normT_xPow (i : ℕ) : normT (xPow i) = uPoly i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hcanon : CanonP (normT (xPow (i + 1))) := normT_canon _
    apply toPoly_inj hcanon (uPoly_canon (i + 1))
    change toPoly (mulP [(1, [0])] (normT (xPow i))) = toPoly (uPoly (i + 1))
    rw [toPoly_mulP, ih]
    simp only [uPoly, toPoly, List.sum_singleton, map_one, one_mul,
      toMon, List.replicate_succ, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      mul_one]

private theorem normT_s (i : ℕ) : normT (s i) = [(1, [uAtom i])] := by
  change factP (normT (xPow i)) = [(1, [uAtom i])]
  rw [normT_xPow i]
  dsimp only [factP, uPoly]
  rw [List.replicate_succ]
  rfl

private theorem uAtom_inj : Function.Injective uAtom := by
  intro i j h
  have henc : encP (uPoly i) = encP (uPoly j) := by unfold uAtom at h; omega
  have hp : uPoly i = uPoly j := encP_inj henc
  have hrep : List.replicate (i + 1) 0 = List.replicate (j + 1) 0 := by
    have := congrArg (fun q : P => (q.headD (0, [])).2) hp
    simpa [uPoly] using this
  have hlen := congrArg List.length hrep
  simp only [List.length_replicate] at hlen
  omega

private noncomputable def σA (a : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) a fun n rec =>
    if _ : n % 2 = 0 then uAtom (n / 2)
    else
      2 * encP (mapPWith (fun x => if h : x < n then rec x h else 0) (decP ((n - 1) / 2))) + 1

private noncomputable abbrev σP : P → P := mapPWith σA

private theorem σA_even (i : ℕ) : σA (2 * i) = uAtom i := by
  dsimp only [σA]
  rw [Nat.strongRecOn_eq]
  have h : (2 * i) % 2 = 0 := by omega
  simp [h]

private theorem σA_odd_eq (r : P) : σA (2 * encP r + 1) = 2 * encP (σP r) + 1 := by
  dsimp only [σA]
  rw [Nat.strongRecOn_eq]
  have h1 : ¬ ((2 * encP r + 1) % 2 = 0) := by omega
  simp only [h1, ↓reduceDIte]
  rw [show (2 * encP r + 1 - 1) / 2 = encP r by omega, decP_encP]
  have hmap : mapPWith (fun x => if h : x < 2 * encP r + 1 then
      Nat.strongRecOn (motive := fun _ => ℕ) x (fun n rec =>
        if _ : n % 2 = 0 then uAtom (n / 2)
        else 2 * encP (mapPWith (fun x => if h : x < n then rec x h else 0) (decP ((n - 1) / 2))) + 1)
      else 0) r = σP r := by
    apply mapPWith_congr
    intro t ht a ha
    have hlt : a < 2 * encP r + 1 := lt_trans (atom_lt_encP ht ha) (by omega)
    rw [dif_pos hlt]
    rfl
  rw [hmap]

private theorem σA_odd (a : ℕ) : σA a % 2 = 1 := by
  dsimp only [σA]
  rw [Nat.strongRecOn_eq]
  split_ifs
  · simp [uAtom]
  · omega

private theorem σP_atoms_odd (p : P) : ∀ t ∈ σP p, ∀ a ∈ t.2, a % 2 = 1 := by
  intro t ht a ha
  obtain ⟨_, _, x, _, rfl⟩ := mem_mapPWith_atoms ht ha
  exact σA_odd x

private theorem σP_addP (p₁ p₂ : P) :
    σP (addP p₁ p₂) = addP (σP p₁) (σP p₂) := by
  apply toPoly_inj (mapPWith_canon _ _) (addP_canon (fun t ht => ((mapPWith_canon _ _).1 t ht).2) (mapPWith_canon _ _))
  rw [toPoly_mapPWith, toPoly_addP, toPoly_addP, toPoly_mapPWith, toPoly_mapPWith, map_add]

private theorem σP_mulP (p₁ p₂ : P) :
    σP (mulP p₁ p₂) = mulP (σP p₁) (σP p₂) := by
  apply toPoly_inj (mapPWith_canon _ _) (mulP_canon (fun t ht => ((mapPWith_canon _ _).1 t ht).2) (mapPWith_canon _ _))
  rw [toPoly_mapPWith, toPoly_mulP, toPoly_mulP, toPoly_mapPWith, toPoly_mapPWith, map_mul]

private theorem σP_insT_const (c : ℕ) (p : P) :
    σP (insT (c, []) p) = insT (c, []) (σP p) := by
  apply toPoly_inj (mapPWith_canon _ _) (insT_canon (t := (c, [])) List.Pairwise.nil (mapPWith_canon _ _))
  rw [toPoly_mapPWith, toPoly_insT, toPoly_insT, toPoly_mapPWith]
  simp only [toMon, List.map_nil, List.prod_nil, mul_one, map_add, MvPolynomial.rename_C]

private theorem foldl_add_fst (init : ℕ) (q : P) :
    q.foldl (fun acc t => acc + t.1) init = init + (q.map Prod.fst).sum := by
  induction q generalizing init with
  | nil => simp
  | cons t q ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    omega

private theorem eval_zero_nonConst (q : P) (hq : ∀ t ∈ q, !t.2.isEmpty) :
    MvPolynomial.eval (fun _ : ℕ => 0) (toPoly q) = 0 := by
  induction q with
  | nil => simp [toPoly]
  | cons t q ih =>
    have ht : !t.2.isEmpty := hq t List.mem_cons_self
    have hq' := ih fun x hx => hq x (List.mem_cons_of_mem t hx)
    simp only [toPoly, List.map_cons, List.sum_cons, map_add, map_mul] at hq' ⊢
    rw [hq', add_zero]
    cases hm : t.2 with
    | nil => simp [hm] at ht
    | cons a m =>
      simp [toMon]

private theorem toPoly_split (p : P) :
    toPoly p = MvPolynomial.C (constPart p) + toPoly (nonConstPart p) := by
  dsimp only [constPart, nonConstPart]
  induction p with
  | nil => simp [toPoly]
  | cons t p ih =>
    rcases t with ⟨c, m⟩
    cases m with
    | nil =>
      change MvPolynomial.C c * toMon [] + toPoly p =
        MvPolynomial.C (((c, []) :: p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0) +
          toPoly (p.filter fun t => !t.2.isEmpty)
      rw [foldl_add_fst, List.map_cons, List.sum_cons, toMon_nil, mul_one, ih, foldl_add_fst]
      simp only [zero_add, map_add]
      ring
    | cons a m =>
      change MvPolynomial.C c * toMon (a :: m) + toPoly p =
        MvPolynomial.C ((p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0) +
          toPoly ((c, a :: m) :: p.filter fun t => !t.2.isEmpty)
      rw [toPoly_cons, ih]
      ring

private theorem constPart_eq_eval_zero (p : P) :
    constPart p = MvPolynomial.eval (fun _ : ℕ => 0) (toPoly p) := by
  rw [toPoly_split p, map_add, MvPolynomial.eval_C,
    eval_zero_nonConst (nonConstPart p) (fun t ht => (List.mem_filter.mp ht).2), add_zero]

private theorem constPart_σP (p : P) : constPart (σP p) = constPart p := by
  rw [constPart_eq_eval_zero, constPart_eq_eval_zero, toPoly_mapPWith, MvPolynomial.eval_rename]
  rfl

private theorem nonConstPart_σP (p : P) :
    nonConstPart (σP p) = σP (nonConstPart p) := by
  apply toPoly_inj (filter_canon (mapPWith_canon _ _) _) (mapPWith_canon _ _)
  have h1 := toPoly_split (σP p)
  have h2 := congrArg (MvPolynomial.rename σA) (toPoly_split p)
  rw [← toPoly_mapPWith, h1, constPart_σP, map_add, MvPolynomial.rename_C, ← toPoly_mapPWith] at h2
  exact add_left_cancel h2

private theorem σP_eq_nil_iff {p : P} (hp : CanonP p) : σP p = [] ↔ p = [] := by
  constructor
  · intro h
    cases p with
    | nil => rfl
    | cons t p =>
      have ht : t.1 ≠ 0 := (hp.1 t List.mem_cons_self).1
      have h0 : MvPolynomial.eval (fun _ : ℕ => (1 : ℕ)) (MvPolynomial.rename σA (toPoly (t :: p))) = 0 := by
        rw [← toPoly_mapPWith σA (t :: p)]
        change MvPolynomial.eval (fun _ : ℕ => (1 : ℕ)) (toPoly (σP (t :: p))) = 0
        rw [h]
        simp [toPoly]
      rw [MvPolynomial.eval_rename] at h0
      have hge : 1 ≤ MvPolynomial.eval (fun _ : ℕ => (1 : ℕ)) (toPoly (t :: p)) := by
        have hmon : MvPolynomial.eval (fun _ : ℕ => (1 : ℕ)) (toMon t.2) = 1 := by
          induction t.2 with
          | nil => simp [toMon]
          | cons a m ihm => simp only [toMon, List.map_cons, List.prod_cons, map_mul,
              MvPolynomial.eval_X, one_mul] at ihm ⊢; exact ihm
        simp only [toPoly, List.map_cons, List.sum_cons, map_add, map_mul,
          MvPolynomial.eval_C, hmon, mul_one]
        omega
      change MvPolynomial.eval (fun _ : ℕ => (1 : ℕ)) (toPoly (t :: p)) = 0 at h0
      omega
  · intro h; subst h; rfl

private theorem σP_factLoop (r : P) (k : ℕ) :
    σP (factLoop r k) = factLoop (σP r) k := by
  induction k with
  | zero =>
    change σP [(1, [2 * encP r + 1])] = [(1, [2 * encP (σP r) + 1])]
    apply toPoly_inj (mapPWith_canon _ _) (factLoop_canon (mapPWith_canon _ _) 0)
    change toPoly (σP [(1, [2 * encP r + 1])]) = toPoly [(1, [2 * encP (σP r) + 1])]
    rw [toPoly_mapPWith, toPoly_cons, toPoly_nil, toPoly_cons, toPoly_nil,
      add_zero, add_zero, map_mul, MvPolynomial.rename_C, map_one, one_mul, one_mul,
      toMon_cons, toMon_nil, mul_one, toMon_cons, toMon_nil, mul_one,
      MvPolynomial.rename_X, σA_odd_eq]
  | succ k ih =>
    change σP (mulP (insT (k + 1, []) r) (factLoop r k)) =
      mulP (insT (k + 1, []) (σP r)) (factLoop (σP r) k)
    rw [σP_mulP, σP_insT_const, ih]

private theorem σP_factP {p : P} (hp : CanonP p) : σP (factP p) = factP (σP p) := by
  have hrc : CanonP (nonConstPart p) := filter_canon hp _
  by_cases h : nonConstPart p = []
  · have hσ : nonConstPart (σP p) = [] := by rw [nonConstPart_σP p, h]; rfl
    rw [factP_of_nonConst_eq_nil h, factP_of_nonConst_eq_nil hσ, constPart_σP]
    apply toPoly_inj (mapPWith_canon _ _)
      ⟨fun t ht => by
        simp only [List.mem_singleton] at ht; rw [ht]
        exact ⟨Nat.factorial_ne_zero _, List.Pairwise.nil⟩,
        List.pairwise_singleton _ _⟩
    rw [toPoly_mapPWith]
    simp [toPoly, toMon]
  · have hneσ : nonConstPart (σP p) ≠ [] := by
      rw [nonConstPart_σP p]
      exact mt (σP_eq_nil_iff hrc).mp h
    rw [factP_of_nonConst_ne_nil h, factP_of_nonConst_ne_nil hneσ,
      constPart_σP, nonConstPart_σP p]
    exact σP_factLoop (nonConstPart p) (constPart p)

private theorem normT_subst (t : Term) : normT (subst s t) = σP (normT t) := by
  induction t with
  | zero => rfl
  | one =>
    apply toPoly_inj (normT_canon _) (mapPWith_canon _ _)
    rw [toPoly_mapPWith]
    simp [normT, subst, toPoly, toMon]
  | var i =>
    change normT (s i) = σP [(1, [2 * i])]
    rw [normT_s i]
    apply toPoly_inj (normT_s i ▸ normT_canon (s i)) (mapPWith_canon _ _)
    rw [toPoly_mapPWith]
    simp [toPoly, toMon, σA_even]
  | add l r ihl ihr =>
    change addP (normT (subst s l)) (normT (subst s r)) = σP (addP (normT l) (normT r))
    rw [ihl, ihr, σP_addP (normT l) (normT r)]
  | mul l r ihl ihr =>
    change mulP (normT (subst s l)) (normT (subst s r)) = σP (mulP (normT l) (normT r))
    rw [ihl, ihr, σP_mulP]
  | factorial arg ih =>
    change factP (normT (subst s arg)) = σP (factP (normT arg))
    rw [ih, σP_factP (normT_canon arg)]

private inductive ValidAtom : ℕ → Prop
  | even (i : ℕ) : ValidAtom (2 * i)
  | odd (r : P) : CanonP r → r ≠ [] → (∀ t ∈ r, ∀ a ∈ t.2, ValidAtom a) →
      ValidAtom (2 * encP r + 1)

private def ValidP (p : P) : Prop :=
  CanonP p ∧ ∀ t ∈ p, ∀ a ∈ t.2, ValidAtom a

private theorem mrgM_mem {a : ℕ} {m₁ m₂ : L} (hx : a ∈ mrgM m₁ m₂) : a ∈ m₁ ∨ a ∈ m₂ := by
  simpa [List.mem_append] using (mrgM_perm m₁ m₂).subset hx

private theorem insT_valid {t : T} {p : P} (hm : CanonM t.2)
    (ht : ∀ a ∈ t.2, ValidAtom a) (hp : ValidP p) : ValidP (insT t p) := by
  refine ⟨insT_canon hm hp.1, fun x hx a ha => ?_⟩
  rcases mem_insT_snd hx with h | ⟨b, hb, h⟩
  · exact ht a (h ▸ ha)
  · exact hp.2 b hb a (h ▸ ha)

private theorem addP_valid {p₁ p₂ : P} (h₁ : ValidP p₁) (h₂ : ValidP p₂) :
    ValidP (addP p₁ p₂) := by
  dsimp only [addP]
  have hgen : ∀ (acc q : P), ValidP acc → (∀ t ∈ q, CanonM t.2 ∧ ∀ a ∈ t.2, ValidAtom a) →
      ValidP (q.foldl (fun a t => insT t a) acc) := by
    intro acc q hacc hq
    induction q generalizing acc with
    | nil => exact hacc
    | cons t tl ih =>
      simp only [List.foldl_cons]
      have ht := hq t List.mem_cons_self
      exact ih _ (insT_valid ht.1 ht.2 hacc) fun x hx => hq x (List.mem_cons_of_mem t hx)
  exact hgen p₂ p₁ h₂ fun t ht => ⟨(h₁.1.1 t ht).2, h₁.2 t ht⟩

private theorem mulMP_valid (t : T) (htv : ∀ a ∈ t.2, ValidAtom a)
    {p : P} (hp : ValidP p) : ValidP (mulMP t p) := by
  dsimp only [mulMP]
  have hgen : ∀ (acc q : P), ValidP acc → (∀ b ∈ q, CanonM b.2 ∧ ∀ a ∈ b.2, ValidAtom a) →
      ValidP (q.foldl (fun a b => insT (t.1 * b.1, mrgM t.2 b.2) a) acc) := by
    intro acc q hacc hq
    induction q generalizing acc with
    | nil => exact hacc
    | cons b l ih =>
      simp only [List.foldl_cons]
      have hb := hq b List.mem_cons_self
      have hm : CanonM (mrgM t.2 b.2) := mrgM_canon hb.1
      have hv : ∀ a ∈ mrgM t.2 b.2, ValidAtom a := fun a ha => by
        rcases mrgM_mem ha with ha₁ | ha₂
        · exact htv a ha₁
        · exact hb.2 a ha₂
      exact ih _ (insT_valid (t := (t.1 * b.1, mrgM t.2 b.2)) hm hv hacc)
        fun x hx => hq x (List.mem_cons_of_mem b hx)
  exact hgen [] p ⟨⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩, (fun _ hx => nomatch hx)⟩
    fun b hb => ⟨(hp.1.1 b hb).2, hp.2 b hb⟩

private theorem mulP_valid {p₁ p₂ : P} (h₁ : ValidP p₁) (h₂ : ValidP p₂) :
    ValidP (mulP p₁ p₂) := by
  dsimp only [mulP]
  have hgen : ∀ (acc q : P), ValidP acc → (∀ t ∈ q, CanonM t.2 ∧ ∀ a ∈ t.2, ValidAtom a) →
      ValidP (q.foldl (fun a t => addP a (mulMP t p₂)) acc) := by
    intro acc q hacc hq
    induction q generalizing acc with
    | nil => exact hacc
    | cons t tl ih =>
      simp only [List.foldl_cons]
      have ht := hq t List.mem_cons_self
      exact ih _ (addP_valid hacc (mulMP_valid t ht.2 h₂))
        fun x hx => hq x (List.mem_cons_of_mem t hx)
  exact hgen [] p₁ ⟨⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩, (fun _ hx => nomatch hx)⟩
    fun t ht => ⟨(h₁.1.1 t ht).2, h₁.2 t ht⟩

private theorem factLoop_valid {r : P} (hr : ValidP r) (hne : r ≠ []) (k : ℕ) :
    ValidP (factLoop r k) := by
  induction k with
  | zero =>
    refine ⟨factLoop_canon hr.1 0, fun t ht a ha => ?_⟩
    change t ∈ [(1, [2 * encP r + 1])] at ht
    rw [List.mem_singleton.mp ht] at ha
    simp only [List.mem_singleton] at ha
    rw [ha]
    exact ValidAtom.odd r hr.1 hne hr.2
  | succ k ih =>
    change ValidP (mulP (insT (k + 1, []) r) (factLoop r k))
    exact mulP_valid (insT_valid (t := (k + 1, [])) List.Pairwise.nil (fun _ hx => nomatch hx) hr) ih

private theorem factP_valid {p : P} (hp : ValidP p) : ValidP (factP p) := by
  have hrc : CanonP (nonConstPart p) := filter_canon hp.1 _
  have hrv : ValidP (nonConstPart p) :=
    ⟨hrc, fun t ht => hp.2 t (List.mem_of_mem_filter ht)⟩
  by_cases h : nonConstPart p = []
  · rw [factP_of_nonConst_eq_nil h]
    refine ⟨⟨fun t ht => ?_, List.pairwise_singleton _ _⟩, fun t ht a ha => ?_⟩
    · simp only [List.mem_singleton] at ht; rw [ht]
      exact ⟨Nat.factorial_ne_zero _, List.Pairwise.nil⟩
    · simp only [List.mem_singleton] at ht; rw [ht] at ha; cases ha
  · rw [factP_of_nonConst_ne_nil h]
    exact factLoop_valid hrv h (constPart p)

private theorem normT_valid (t : Term) : ValidP (normT t) := by
  induction t with
  | zero => exact ⟨normT_canon .zero, fun _ hx => nomatch hx⟩
  | one =>
    refine ⟨normT_canon .one, fun t ht a ha => ?_⟩
    change t ∈ [(1, [])] at ht
    rw [List.mem_singleton.mp ht] at ha; cases ha
  | var i =>
    refine ⟨normT_canon (.var i), fun t ht a ha => ?_⟩
    change t ∈ [(1, [2 * i])] at ht
    rw [List.mem_singleton.mp ht] at ha
    simp only [List.mem_singleton] at ha; rw [ha]
    exact ValidAtom.even i
  | add l r ihl ihr => exact addP_valid ihl ihr
  | mul l r ihl ihr => exact mulP_valid ihl ihr
  | factorial arg ih => exact factP_valid ih

private theorem toPoly_mapPWith_inj_on {S : Set ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f S)
    {p₁ p₂ : P} (h₁ : CanonP p₁) (h₂ : CanonP p₂)
    (hs₁ : ∀ t ∈ p₁, ∀ a ∈ t.2, a ∈ S) (hs₂ : ∀ t ∈ p₂, ∀ a ∈ t.2, a ∈ S)
    (heq : mapPWith f p₁ = mapPWith f p₂) : p₁ = p₂ := by
  classical
  let g : ℕ → ℕ := fun y => if h : ∃ x ∈ S, f x = y then Classical.choose h else 0
  have hg : ∀ x ∈ S, g (f x) = x := by
    intro x hx
    have hex : ∃ x' ∈ S, f x' = f x := ⟨x, hx, rfl⟩
    dsimp only [g]
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact hf hspec.1 hx hspec.2
  have hmon : ∀ (m : L), (∀ a ∈ m, a ∈ S) →
      MvPolynomial.rename g (MvPolynomial.rename f (toMon m)) = toMon m := by
    intro m hm
    induction m with
    | nil => rw [toMon_nil, map_one, map_one]
    | cons a m ihm =>
      rw [toMon_cons, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        hg a (hm a List.mem_cons_self), ihm fun x hx => hm x (List.mem_cons_of_mem a hx)]
  have hcomp : ∀ (p : P), (∀ t ∈ p, ∀ a ∈ t.2, a ∈ S) →
      MvPolynomial.rename g (MvPolynomial.rename f (toPoly p)) = toPoly p := by
    intro p hp
    induction p with
    | nil => rw [toPoly_nil, map_zero, map_zero]
    | cons t p ihp =>
      rw [toPoly_cons, map_add, map_add, map_mul, map_mul,
        MvPolynomial.rename_C, MvPolynomial.rename_C, hmon t.2 (hp t List.mem_cons_self),
        ihp fun x hx a ha => hp x (List.mem_cons_of_mem t hx) a ha]
  apply toPoly_inj h₁ h₂
  rw [← hcomp p₁ hs₁, ← hcomp p₂ hs₂, ← toPoly_mapPWith f p₁, ← toPoly_mapPWith f p₂, heq]

private theorem σA_inj_lt : ∀ (M a b : ℕ),
    a < M → b < M → ValidAtom a → ValidAtom b → σA a = σA b → a = b := by
  intro M
  induction M with
  | zero => intro a _ ha; omega
  | succ M ih =>
    intro a b haM hbM hva hvb heq
    cases hva with
    | even i =>
      cases hvb with
      | even j =>
        rw [σA_even, σA_even] at heq
        rw [uAtom_inj heq]
      | odd r hrc hrne hrv =>
        rw [σA_even, σA_odd_eq] at heq
        have henc : encP (uPoly i) = encP (σP r) := by unfold uAtom at heq; omega
        have hp : uPoly i = σP r := encP_inj henc
        have hmem : (1, List.replicate (i + 1) 0) ∈ σP r := hp ▸ List.mem_cons_self
        have h0 : (0 : ℕ) ∈ List.replicate (i + 1) 0 := by
          rw [List.replicate_succ]; exact List.mem_cons_self
        have hmod := σP_atoms_odd r _ hmem 0 h0
        omega
    | odd r₁ hrc₁ hrne₁ hrv₁ =>
      cases hvb with
      | even j =>
        rw [σA_odd_eq, σA_even] at heq
        have henc : encP (σP r₁) = encP (uPoly j) := by unfold uAtom at heq; omega
        have hp : σP r₁ = uPoly j := encP_inj henc
        have hmem : (1, List.replicate (j + 1) 0) ∈ σP r₁ := hp.symm ▸ List.mem_cons_self
        have h0 : (0 : ℕ) ∈ List.replicate (j + 1) 0 := by
          rw [List.replicate_succ]; exact List.mem_cons_self
        have hmod := σP_atoms_odd r₁ _ hmem 0 h0
        omega
      | odd r₂ hrc₂ hrne₂ hrv₂ =>
        rw [σA_odd_eq, σA_odd_eq] at heq
        have henc : encP (σP r₁) = encP (σP r₂) := by omega
        have hp : σP r₁ = σP r₂ := encP_inj henc
        have hinj : Set.InjOn σA {x : ℕ | ValidAtom x ∧ x < M} :=
          fun x hx y hy hxy => ih x y hx.2 hy.2 hx.1 hy.1 hxy
        have hr : r₁ = r₂ := toPoly_mapPWith_inj_on hinj hrc₁ hrc₂
          (fun t ht x hx => ⟨hrv₁ t ht x hx, lt_trans (atom_lt_encP ht hx) (by omega)⟩)
          (fun t ht x hx => ⟨hrv₂ t ht x hx, lt_trans (atom_lt_encP ht hx) (by omega)⟩) hp
        rw [hr]

private theorem σA_inj_valid : Set.InjOn σA {x : ℕ | ValidAtom x} := by
  intro a ha b hb heq
  exact σA_inj_lt (max a b + 1) a b (by omega) (by omega) ha hb heq

private theorem σP_inj_valid {p₁ p₂ : P} (h₁ : ValidP p₁) (h₂ : ValidP p₂)
    (heq : σP p₁ = σP p₂) : p₁ = p₂ :=
  toPoly_mapPWith_inj_on σA_inj_valid h₁.1 h₂.1 h₁.2 h₂.2 heq

private theorem main_aux : ∀ t₁ t₂ : Term, normT t₁ ≠ normT t₂ →
    ∃ f : ℕ → Term, (∀ i, ovz (f i)) ∧ normT (subst f t₁) ≠ normT (subst f t₂) := by
  intro t₁ t₂ hne
  refine ⟨s, ovz_s, fun h => hne ?_⟩
  rw [normT_subst, normT_subst] at h
  exact σP_inj_valid (normT_valid t₁) (normT_valid t₂) h

end Mo486328H2

theorem OMA.solution : OMA.R_mo_486328_R1.H2 :=
  Mo486328H2.main_aux
