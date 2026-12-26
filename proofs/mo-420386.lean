import OMAStatements.S_mo_420386

namespace OMA.P_mo_420386

open Cardinal ZFSet OMA.S_mo_420386

universe u

abbrev L (l : Cardinal.{u}) : Type u := l.ord.ToType

/-! ### An omega-Jonsson function -/

/-- An infinite set all of whose elements have finitely many predecessors in it, in a first-order way. -/
def Om {A : Type u} [LinearOrder A] (s : Set A) : Prop :=
  (∃ x, x ∈ s) ∧ (∀ x, x ∈ s → ∃ z, z ∈ s ∧ x < z) ∧
    ∀ x, x ∈ s → (∃ z, z ∈ s ∧ z < x) → ∃ z, z ∈ s ∧ z < x ∧ ∀ w, w ∈ s → w < x → ¬ w < z → w = z

lemma om_range {A : Type u} [LinearOrder A] (e : ℕ → A) (he : StrictMono e) : Om (Set.range e) := by
  refine ⟨⟨e 0, 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n + 1, rfl⟩, he (Nat.lt_succ_self n)⟩
  · rintro _ ⟨n, rfl⟩ ⟨_, ⟨m, rfl⟩, hm⟩
    have h0 : m < n := he.lt_iff_lt.1 hm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨_, ⟨k, rfl⟩, he (Nat.lt_succ_self k), ?_⟩
    rintro _ ⟨i, rfl⟩ hi hik
    have h1 : i < k + 1 := he.lt_iff_lt.1 hi
    have h2 : ¬ i < k := fun h => hik (he h)
    rw [show i = k by omega]

/-- Distinct representatives for families of large sets. -/
lemma sdr {I X : Type u} (S : I → Set X) (h : ∀ i, #I ≤ #(S i)) :
    ∃ g : I → X, Function.Injective g ∧ ∀ i, g i ∈ S i := by
  classical
  obtain ⟨φ⟩ := Cardinal.eq.1 (mk_ord_toType (#I))
  have hex : ∀ (a : (#I).ord.ToType) (ih : ∀ b, b < a → X), ∃ x ∈ S (φ a), ∀ b (h : b < a), ih b h ≠ x := by
    intro a ih
    by_contra hcon
    push Not at hcon
    have hsub : S (φ a) ⊆ Set.range (fun b : Set.Iio a => ih b.1 b.2) := by
      intro x hx
      obtain ⟨b, hb, h2⟩ := hcon x hx
      exact ⟨⟨b, hb⟩, h2⟩
    have h1 := (h (φ a)).trans ((mk_le_mk_of_subset hsub).trans mk_range_le)
    exact absurd (mk_Iio_toType_ord_lt a) (not_lt.2 h1)
  let F : ∀ a : (#I).ord.ToType, (∀ b, b < a → X) → X := fun a ih => (hex a ih).choose
  let g : (#I).ord.ToType → X := (wellFounded_lt (α := (#I).ord.ToType)).fix F
  have hg : ∀ a, g a = F a (fun b _ => g b) := fun a =>
    (wellFounded_lt (α := (#I).ord.ToType)).fix_eq F a
  have hg1 : ∀ a, g a ∈ S (φ a) := fun a => by
    rw [hg a]; exact (hex a _).choose_spec.1
  have hg2 : ∀ a b, b < a → g b ≠ g a := fun a b hb => by
    rw [hg a]; exact (hex a fun b _ => g b).choose_spec.2 b hb
  refine ⟨fun i => g (φ.symm i), fun i j hij => ?_, fun i => by simpa using hg1 (φ.symm i)⟩
  rcases lt_trichotomy (φ.symm i) (φ.symm j) with h1 | h1 | h1
  · exact absurd hij (hg2 _ _ h1)
  · exact φ.symm.injective h1
  · exact absurd hij.symm (hg2 _ _ h1)

section
variable {l : Cardinal.{u}} (hu : ℵ₀ < l) (hl : l.IsStrongLimit) (hc : l.ord.cof = ℵ₀)
include hu hl hc

lemma cofinal_seq : ∃ c : ℕ → L l, ∀ a, ∃ n, a ≤ c n := by
  obtain ⟨ι, f, hf, hι⟩ := Ordinal.exists_lsub_cof l.ord
  rw [hc] at hι
  obtain ⟨φ⟩ := Cardinal.eq.1 (hι.trans (by simp : ℵ₀ = #(ULift.{u} ℕ)))
  have hfd : ∀ i, f i < l.ord := fun i => by
    have := Ordinal.lt_lsub f i
    rwa [hf] at this
  refine ⟨fun n => Ordinal.ToType.mk ⟨f (φ.symm ⟨n⟩), hfd _⟩, fun a => ?_⟩
  by_contra hcon
  push Not at hcon
  have : Ordinal.lsub f ≤ (Ordinal.ToType.toOrd a : Ordinal.{u}) := by
    rw [Ordinal.lsub_le_iff]
    intro i
    have h1 := hcon (φ i).down
    have h2 : (⟨f i, hfd i⟩ : Set.Iio l.ord) < Ordinal.ToType.toOrd a := by
      apply Ordinal.ToType.mk.lt_symm_apply.2
      have h3 : φ.symm ⟨(φ i).down⟩ = i := φ.symm_apply_apply i
      simp only [h3] at h1
      exact h1
    exact h2
  rw [hf] at this
  exact absurd (show (Ordinal.ToType.toOrd a : Ordinal.{u}) < l.ord from (Ordinal.ToType.toOrd a).2)
    (not_lt.2 this)

lemma no_top (a : L l) : ∃ b, a < b := by
  have h : (Ordinal.ToType.toOrd a : Ordinal.{u}) + 1 < l.ord := by
    have := (isSuccLimit_ord hu.le).succ_lt
      (show (Ordinal.ToType.toOrd a : Ordinal.{u}) < _ from (Ordinal.ToType.toOrd a).2)
    simpa using this
  refine ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd a : Ordinal.{u}) + 1, h⟩, ?_⟩
  have h3 : Ordinal.ToType.toOrd a < ⟨(Ordinal.ToType.toOrd a : Ordinal.{u}) + 1, h⟩ :=
    show (Ordinal.ToType.toOrd a : Ordinal.{u}) < _ from lt_add_one _
  exact Ordinal.ToType.mk.symm_apply_lt.1 h3

lemma step (A : Set (L l)) (hA : #A = l) (x z : L l) :
    ∃ y, x < y ∧ z ≤ y ∧ 2 ^ #(Set.Iio x) ≤ #(A ∩ Set.Ico x y : Set (L l)) := by
  obtain ⟨c, hcof⟩ := cofinal_seq hu hl hc
  by_contra hcon
  push Not at hcon
  have hν : (2 : Cardinal.{u}) ^ #(Set.Iio x) < l := hl.isStrongPrelimit (mk_Iio_toType_ord_lt x)
  have hbound : ∀ n, #(A ∩ Set.Ico x (c n) : Set (L l)) ≤ 2 ^ #(Set.Iio x) := by
    intro n
    obtain ⟨y, hy⟩ := no_top hu hl hc (max x (max z (c n)))
    have h1 := hcon y (lt_of_le_of_lt (le_max_left _ _) hy)
      ((le_max_left _ _).trans (le_max_right _ _) |>.trans hy.le)
    refine le_trans (mk_le_mk_of_subset ?_) h1.le
    rintro a ⟨h2, h3, h4⟩
    exact ⟨h2, h3, h4.trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans hy.le)⟩
  have hsub : A ⊆ Set.Iio x ∪ ⋃ n : ULift.{u} ℕ, A ∩ Set.Ico x (c n.down) := by
    intro a ha
    rcases lt_or_ge a x with h | h
    · exact Or.inl h
    · obtain ⟨b, hb⟩ := no_top hu hl hc a
      obtain ⟨n, hn⟩ := hcof b
      exact Or.inr (Set.mem_iUnion.2 ⟨⟨n⟩, ha, h, hb.trans_le hn⟩)
  have h1 : #A < l := by
    refine lt_of_le_of_lt (mk_le_mk_of_subset hsub) (lt_of_le_of_lt (mk_union_le _ _)
      (add_lt_of_lt hu.le (mk_Iio_toType_ord_lt x) ?_))
    refine lt_of_le_of_lt (mk_iUnion_le _) ?_
    refine lt_of_le_of_lt (mul_le_mul' (b := ℵ₀) (by simp) (ciSup_le' fun n => hbound n.down)) ?_
    exact mul_lt_of_lt hu.le hu hν
  exact absurd hA h1.ne

lemma many (A : Set (L l)) (hA : #A = l) : 2 ^ l ≤ #{s : Set (L l) | s ⊆ A ∧ Om s} := by
  obtain ⟨c, hcof⟩ := cofinal_seq hu hl hc
  obtain ⟨d, hd, hdc', h3⟩ : ∃ d : ℕ → L l, (∀ n, d n < d (n + 1)) ∧ (∀ n, c n ≤ d n) ∧
      ∀ n, 2 ^ #(Set.Iio (d n)) ≤ #(A ∩ Set.Ico (d n) (d (n + 1)) : Set (L l)) := by
    choose st h1 h2 h3 using step hu hl hc A hA
    refine ⟨fun n => Nat.rec (c 0) (fun n x => st x (c (n + 1))) n, fun n => h1 _ _, fun n => ?_,
      fun n => h3 _ _⟩
    cases n with
    | zero => exact le_rfl
    | succ n => exact h2 _ _
  have hdm : StrictMono d := strictMono_nat_of_lt_succ hd
  have hdc : ∀ a, ∃ n, a ≤ d n := by
    intro a
    obtain ⟨n, hn⟩ := hcof a
    exact ⟨n, hn.trans (hdc' n)⟩
  have hG : ∀ n, ∃ G : Set (Set.Iio (d n)) → L l, Function.Injective G ∧
      ∀ B, G B ∈ A ∧ d n ≤ G B ∧ G B < d (n + 1) := by
    intro n
    have := h3 n
    rw [← mk_set] at this
    obtain ⟨φ⟩ := this
    exact ⟨fun B => (φ B).1, fun B C h => φ.injective (Subtype.ext h), fun B => (φ B).2⟩
  choose G hG1 hG2 using hG
  let e : Set (L l) → ℕ → L l := fun B n => G n {a | a.1 ∈ B}
  have he : ∀ B, StrictMono (e B) := fun B => strictMono_nat_of_lt_succ fun n =>
    (hG2 n _).2.2.trans_le (hG2 (n + 1) _).2.1
  have hinj : Function.Injective fun B => (⟨Set.range (e B), by
      rintro _ ⟨n, rfl⟩; exact (hG2 n _).1, om_range _ (he B)⟩ : {s : Set (L l) | s ⊆ A ∧ Om s}) := by
    intro B C h
    have h4 : Set.range (e B) = Set.range (e C) := congrArg Subtype.val h
    have h5 : ∀ n, e B n = e C n := by
      intro n
      have : e B n ∈ Set.range (e C) := h4 ▸ ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := this
      have h6 : d m < d (n + 1) := lt_of_le_of_lt (hG2 m _).2.1 (hm ▸ (hG2 n {a | a.1 ∈ B}).2.2 : e C m < _)
      have h7 : d n < d (m + 1) := lt_of_le_of_lt (hG2 n {a | a.1 ∈ B}).2.1
        (hm ▸ (hG2 m {a | a.1 ∈ C}).2.2 : e B n < _)
      have h8 := hdm.lt_iff_lt.1 h6
      have h9 := hdm.lt_iff_lt.1 h7
      obtain rfl : m = n := by omega
      exact hm.symm
    ext a
    obtain ⟨b, hb⟩ := no_top hu hl hc a
    obtain ⟨n, hn⟩ := hdc b
    have h6 := hG1 n (h5 n)
    exact Set.ext_iff.1 h6 ⟨a, hb.trans_le hn⟩
  have := mk_le_of_injective hinj
  rwa [mk_set, mk_ord_toType] at this

lemma jonsson : ∃ F : Set (L l) → L l, ∀ A : Set (L l), #A = l → ∀ a, ∃ s ⊆ A, Om s ∧ F s = a := by
  let I := {A : Set (L l) // #A = l} × L l
  have hI : #I ≤ 2 ^ l := by
    have h1 : #{A : Set (L l) // #A = l} ≤ 2 ^ l := by
      refine (mk_subtype_le _).trans ?_
      rw [mk_set, mk_ord_toType]
    have h2 : #(L l) ≤ 2 ^ l := by rw [mk_ord_toType]; exact (cantor l).le
    rw [mk_prod, lift_id, lift_id]
    refine (mul_le_mul' h1 h2).trans ?_
    rw [mul_eq_self]
    exact hu.le.trans (cantor l).le
  obtain ⟨g, hg1, hg2⟩ := sdr (fun i : I => {s : Set (L l) | s ⊆ i.1.1 ∧ Om s})
    fun i => hI.trans (many hu hl hc i.1.1 i.1.2)
  obtain ⟨c, _⟩ := cofinal_seq hu hl hc
  have : Nonempty I := ⟨⟨⟨Set.univ, by rw [mk_univ, mk_ord_toType]⟩, c 0⟩⟩
  refine ⟨fun s => (Function.invFun g s).2, fun A hA a => ⟨g (⟨A, hA⟩, a), (hg2 (⟨A, hA⟩, a)).1,
    (hg2 (⟨A, hA⟩, a)).2, ?_⟩⟩
  exact congrArg Prod.snd (Function.leftInverse_invFun hg1 (⟨A, hA⟩, a))

end

/-! ### Formulas -/

def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def ex (i : ℕ) (p : Fm) : Fm := .neg (.all i (.neg p))
def allL (i : ℕ) (p : Fm) : Fm := .all i (imp (.mem i 1) p)
def exL (i : ℕ) (p : Fm) : Fm := ex i (.and (.mem i 1) p)

lemma sat_imp {M : Set ZFSet.{u}} {s : ℕ → ZFSet.{u}} {p q : Fm} :
    Sat M s (imp p q) ↔ (Sat M s p → Sat M s q) := by simp [imp, Sat]

lemma sat_ex {M : Set ZFSet.{u}} {s : ℕ → ZFSet.{u}} {p : Fm} {i : ℕ} :
    Sat M s (ex i p) ↔ ∃ x ∈ M, Sat M (Function.update s i x) p := by simp [ex, Sat]

/-- The element a of the well-order L l as a von Neumann ordinal. -/
noncomputable def io {l : Cardinal.{u}} (a : L l) : ZFSet.{u} :=
  (Ordinal.ToType.toOrd a : Ordinal.{u}).toZFSet

lemma io_mem {l : Cardinal.{u}} (a : L l) : io a ∈ l.ord.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.ToType.toOrd a).2

lemma io_surj {l : Cardinal.{u}} {x : ZFSet.{u}} (h : x ∈ l.ord.toZFSet) : ∃ a : L l, io a = x := by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h
  exact ⟨Ordinal.ToType.mk ⟨o, ho⟩, by simp [io]⟩

lemma io_lt {l : Cardinal.{u}} {a b : L l} : io a ∈ io b ↔ a < b := by
  unfold io
  rw [Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.ToType.mk.symm.lt_iff_lt

lemma io_inj {l : Cardinal.{u}} {a b : L l} : io a = io b ↔ a = b := by
  constructor
  · intro h
    have := Ordinal.toZFSet_injective h
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext this)
  · rintro rfl; rfl

lemma sat_allL {l : Cardinal.{u}} {M : Set ZFSet.{u}} (hM : ∀ a : L l, io a ∈ M) {s : ℕ → ZFSet.{u}}
    {p : Fm} {i : ℕ} (hi : 1 ≠ i) (hs : s 1 = l.ord.toZFSet) :
    Sat M s (allL i p) ↔ ∀ a : L l, Sat M (Function.update s i (io a)) p := by
  simp only [allL, Sat, sat_imp, Function.update_self, Function.update_of_ne hi, hs]
  exact ⟨fun h a => h _ (hM a) (io_mem a), fun h x _ hx => by obtain ⟨a, rfl⟩ := io_surj hx; exact h a⟩

lemma sat_exL {l : Cardinal.{u}} {M : Set ZFSet.{u}} (hM : ∀ a : L l, io a ∈ M) {s : ℕ → ZFSet.{u}}
    {p : Fm} {i : ℕ} (hi : 1 ≠ i) (hs : s 1 = l.ord.toZFSet) :
    Sat M s (exL i p) ↔ ∃ a : L l, Sat M (Function.update s i (io a)) p := by
  simp only [exL, Sat, sat_ex, Function.update_self, Function.update_of_ne hi, hs]
  exact ⟨fun ⟨x, _, hx, h⟩ => by obtain ⟨a, rfl⟩ := io_surj hx; exact ⟨a, h⟩,
    fun ⟨a, h⟩ => ⟨_, hM a, io_mem a, h⟩⟩

def env (a b c d : ZFSet.{u}) : ℕ → ZFSet.{u} := fun n =>
  if n = 0 then a else if n = 1 then b else if n = 2 then c else d

/-- y has a member outside l containing a: this is how y carries the value a. -/
def fV (y a : ℕ) : Fm := ex 20 (.and (.mem 20 y) (.and (.neg (.mem 20 1)) (.mem a 20)))

def fR (e a b : ℕ) : Fm := ex 21 (.and (.mem 21 e) (.and (.mem a 21) (fV 21 b)))

def fOm (y : ℕ) : Fm :=
  .and (exL 23 (.mem 23 y)) (.and (allL 23 (imp (.mem 23 y) (exL 24 (.and (.mem 24 y) (.mem 23 24)))))
    (allL 23 (imp (.mem 23 y) (imp (exL 24 (.and (.mem 24 y) (.mem 24 23)))
      (exL 24 (.and (.mem 24 y) (.and (.mem 24 23)
        (allL 25 (imp (.mem 25 y) (imp (.mem 25 23) (imp (.neg (.mem 25 24)) (.eq 25 24)))))))))))) 

/-- For all e and A: if e codes an injection of l into A, then for all c in l some y in Y carries c, and its
ordinals are in A. -/
def f1 : Fm := .all 2 (.all 3 (imp (allL 4 (exL 5 (.and (.mem 5 3) (fR 2 4 5))))
  (imp (allL 4 (allL 5 (allL 6 (imp (fR 2 4 6) (imp (fR 2 5 6) (.eq 4 5))))))
    (allL 7 (ex 8 (.and (.mem 8 0) (.and (fV 8 7) (allL 9 (imp (.mem 9 8) (.mem 9 3))))))))))

def f2 : Fm := .all 2 (imp (.mem 2 0) (.all 3 (imp (.mem 3 0) (allL 4 (allL 5 (imp (fV 2 4) (imp (fV 3 5)
  (imp (allL 6 (.and (imp (.mem 6 2) (.mem 6 3)) (imp (.mem 6 3) (.mem 6 2)))) (.eq 4 5)))))))))

def f4 : Fm := .all 2 (imp (.mem 2 0) (fOm 2))

/-- y = x_0 carries x_2, and has the same ordinals as x_3. -/
def f5 : Fm := .and (fV 0 2) (allL 6 (.and (imp (.mem 6 0) (.mem 6 3)) (imp (.mem 6 3) (.mem 6 0))))

/-- x_2 is the least element of x_0. -/
def f6 : Fm := .and (.mem 2 0) (allL 6 (imp (.mem 6 0) (.neg (.mem 6 2))))

/-- x_3 is the next element of x_0 after x_2. -/
def f7 : Fm := .and (.mem 3 0) (.and (.mem 2 3) (allL 6 (imp (.mem 6 0) (imp (.mem 2 6) (.neg (.mem 6 3))))))

section
variable {l : Cardinal.{u}} {M : Set ZFSet.{u}}

def V (l : Cardinal.{u}) (M : Set ZFSet.{u}) (y a : ZFSet.{u}) : Prop :=
  ∃ q ∈ M, q ∈ y ∧ q ∉ l.ord.toZFSet ∧ a ∈ q

def Re (l : Cardinal.{u}) (M : Set ZFSet.{u}) (e a b : ZFSet.{u}) : Prop :=
  ∃ c ∈ M, c ∈ e ∧ a ∈ c ∧ V l M c b

variable (hM : ∀ a : L l, io a ∈ M)
include hM

lemma s1 (Y c d : ZFSet.{u}) : Sat M (env Y l.ord.toZFSet c d) f1 ↔ ∀ e ∈ M, ∀ A ∈ M,
    (∀ a : L l, ∃ b : L l, io b ∈ A ∧ Re l M e (io a) (io b)) →
    (∀ a b c : L l, Re l M e (io a) (io c) → Re l M e (io b) (io c) → io a = io b) →
    ∀ a : L l, ∃ y ∈ M, y ∈ Y ∧ V l M y (io a) ∧ ∀ b : L l, io b ∈ y → io b ∈ A := by
  simp [f1, fR, fV, V, Re, Sat, sat_imp, sat_ex, sat_allL hM, sat_exL hM, Function.update_apply, env]

lemma s2 (Y c d : ZFSet.{u}) : Sat M (env Y l.ord.toZFSet c d) f2 ↔ ∀ y ∈ M, y ∈ Y → ∀ z ∈ M, z ∈ Y →
    ∀ a b : L l, V l M y (io a) → V l M z (io b) →
      (∀ c : L l, (io c ∈ y → io c ∈ z) ∧ (io c ∈ z → io c ∈ y)) → io a = io b := by
  simp [f2, fV, V, Sat, sat_imp, sat_ex, sat_allL hM, Function.update_apply, env]

lemma sOm (y c d : ZFSet.{u}) : Sat M (env y l.ord.toZFSet c d) (fOm 0) ↔ Om {a : L l | io a ∈ y} := by
  simp [fOm, Om, Sat, sat_imp, sat_allL hM, sat_exL hM, Function.update_apply, env, io_lt, io_inj]

lemma s4 (Y c d : ZFSet.{u}) : Sat M (env Y l.ord.toZFSet c d) f4 ↔ ∀ y ∈ M, y ∈ Y →
    Om {a : L l | io a ∈ y} := by
  simp [f4, fOm, Om, Sat, sat_imp, sat_allL hM, sat_exL hM, Function.update_apply, env, io_lt, io_inj]

lemma s5 (y c d : ZFSet.{u}) : Sat M (env y l.ord.toZFSet c d) f5 ↔ V l M y c ∧
    ∀ a : L l, (io a ∈ y → io a ∈ d) ∧ (io a ∈ d → io a ∈ y) := by
  simp [f5, fV, V, Sat, sat_imp, sat_ex, sat_allL hM, Function.update_apply, env]

lemma s6 (y c d : ZFSet.{u}) : Sat M (env y l.ord.toZFSet c d) f6 ↔ c ∈ y ∧
    ∀ a : L l, io a ∈ y → io a ∉ c := by
  simp [f6, Sat, sat_imp, sat_allL hM, Function.update_apply, env]

lemma s7 (y c d : ZFSet.{u}) : Sat M (env y l.ord.toZFSet c d) f7 ↔ d ∈ y ∧ c ∈ d ∧
    ∀ a : L l, io a ∈ y → c ∈ io a → io a ∉ d := by
  simp [f7, Sat, sat_imp, sat_allL hM, Function.update_apply, env]

end

/-! ### Coding sets -/

lemma om_pull {A : Type u} [LinearOrder A] {f : A → A} (hf : ∀ a b, a < b ↔ f a < f b) {s : Set A}
    (hs : ∀ b ∈ s, ∃ a, f a = b) (h : Om s) : Om {a | f a ∈ s} := by
  obtain ⟨⟨x, hx⟩, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hs x hx; exact ⟨a, hx⟩
  · intro a ha
    obtain ⟨z, hz, haz⟩ := h2 _ ha
    obtain ⟨b, rfl⟩ := hs z hz
    exact ⟨b, hz, (hf _ _).2 haz⟩
  · rintro a ha ⟨z, hz, hza⟩
    obtain ⟨p, hp, hpa, hp2⟩ := h3 _ ha ⟨_, hz, (hf _ _).1 hza⟩
    obtain ⟨b, rfl⟩ := hs p hp
    refine ⟨b, hp, (hf _ _).2 hpa, fun w hw hwa hwb => ?_⟩
    have := hp2 _ hw ((hf _ _).1 hwa) (fun h => hwb ((hf _ _).2 h))
    rcases lt_trichotomy w b with h | h | h
    · exact absurd h hwb
    · exact h
    · exact absurd this ((hf _ _).1 h).ne'

/-- A set which is not an ordinal, used as a marker. -/
def mm : ZFSet.{u} := {{∅}}

lemma mm_not (o : Ordinal.{u}) : o.toZFSet ≠ mm := by
  intro h
  have h1 : ({∅} : ZFSet.{u}) ∈ o.toZFSet := by rw [h]; exact ZFSet.mem_singleton.2 rfl
  obtain ⟨c, hc, h2⟩ := Ordinal.mem_toZFSet_iff.1 h1
  have h3 : (0 : Ordinal.{u}) < c := by
    have : (∅ : ZFSet.{u}) ∈ c.toZFSet := by rw [h2]; exact ZFSet.mem_singleton.2 rfl
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff] at this
    exact this
  have h4 : (∅ : ZFSet.{u}) ∈ o.toZFSet := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact h3.trans hc
  rw [h] at h4
  have h5 := ZFSet.mem_singleton.1 h4
  have h6 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  rw [← h5] at h6
  exact ZFSet.notMem_empty _ h6

section
variable {l : Cardinal.{u}}

noncomputable def Q (b : L l) : ZFSet.{u} := {io b, mm}

lemma Q_not (b : L l) : Q b ∉ l.ord.toZFSet := by
  intro h
  obtain ⟨a, ha⟩ := io_surj h
  have h1 : mm ∈ io a := by rw [ha]; exact ZFSet.mem_pair.2 (Or.inr rfl)
  obtain ⟨c, _, hc⟩ := Ordinal.mem_toZFSet_iff.1 h1
  exact mm_not c hc

lemma io_Q {a b : L l} : io a ∈ Q b ↔ a = b := by
  rw [Q, ZFSet.mem_pair, io_inj]
  exact ⟨fun h => h.resolve_right (mm_not _), Or.inl⟩

lemma io_ne_Q {a b : L l} : io a ≠ Q b := fun h => Q_not b (h ▸ io_mem a)

noncomputable def cc (a b : L l) : ZFSet.{u} := {io a, Q b}

lemma io_cc {a b c : L l} : io a ∈ cc b c ↔ a = b := by
  rw [cc, ZFSet.mem_pair, io_inj]
  exact ⟨fun h => h.resolve_right io_ne_Q, Or.inl⟩

lemma V_cc {M : Set ZFSet.{u}} {a b c : L l} (h : V l M (cc b c) (io a)) : a = c := by
  obtain ⟨q, _, h1, h2, h3⟩ := h
  rcases ZFSet.mem_pair.1 h1 with rfl | rfl
  · exact absurd (io_mem b) h2
  · exact io_Q.1 h3

noncomputable def Zs (s : Set (L l)) : ZFSet.{u} := ZFSet.range fun x : s => io x.1

lemma mem_Zs {s : Set (L l)} {x : ZFSet.{u}} : x ∈ Zs s ↔ ∃ a ∈ s, io a = x := by
  rw [Zs, ZFSet.mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, h, h2⟩ => ⟨⟨a, h⟩, h2⟩⟩

lemma io_Zs {s : Set (L l)} {a : L l} : io a ∈ Zs s ↔ a ∈ s := by
  rw [mem_Zs]
  exact ⟨fun ⟨b, hb, h⟩ => io_inj.1 h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- The code of the set s together with the value a. -/
noncomputable def yy (s : Set (L l)) (a : L l) : ZFSet.{u} := insert (Q a) (Zs s)

lemma io_yy {s : Set (L l)} {a b : L l} : io b ∈ yy s a ↔ b ∈ s := by
  rw [yy, ZFSet.mem_insert_iff, io_Zs]
  exact ⟨fun h => h.resolve_left io_ne_Q, Or.inr⟩

lemma V_yy {M : Set ZFSet.{u}} {s : Set (L l)} {a b : L l} (h : V l M (yy s a) (io b)) : b = a := by
  obtain ⟨q, _, h1, h2, h3⟩ := h
  rcases ZFSet.mem_insert_iff.1 h1 with rfl | h1
  · exact io_Q.1 h3
  · obtain ⟨c, _, rfl⟩ := mem_Zs.1 h1
    exact absurd (io_mem c) h2

lemma rk_io (a : L l) : rank (io a) < l.ord := by
  rw [io, Ordinal.rank_toZFSet]; exact (Ordinal.ToType.toOrd a).2

lemma rk_pair (hu : ℵ₀ < l) {x y : ZFSet.{u}} (hx : rank x < l.ord) (hy : rank y < l.ord) :
    rank ({x, y} : ZFSet.{u}) < l.ord := by
  rw [rank_pair]
  exact max_lt ((isSuccLimit_ord hu.le).succ_lt hx) ((isSuccLimit_ord hu.le).succ_lt hy)

lemma rk_mm (hu : ℵ₀ < l) : rank (mm : ZFSet.{u}) < l.ord := by
  have h := isSuccLimit_ord hu.le
  rw [mm, rank_singleton, rank_singleton, rank_empty]
  refine h.succ_lt (h.succ_lt ?_)
  rw [lt_ord, Ordinal.card_zero]; exact aleph0_pos.trans hu

lemma rk_Q (hu : ℵ₀ < l) (a : L l) : rank (Q a) < l.ord := rk_pair hu (rk_io a) (rk_mm hu)

lemma sub_Zs (s : Set (L l)) : Zs s ⊆ V_ l.ord := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_Zs.1 hx
  exact mem_vonNeumann.2 (rk_io a)

lemma sub_yy (hu : ℵ₀ < l) (s : Set (L l)) (a : L l) : yy s a ⊆ V_ l.ord := by
  intro x hx
  rcases ZFSet.mem_insert_iff.1 hx with rfl | hx
  · exact mem_vonNeumann.2 (rk_Q hu a)
  · exact sub_Zs s hx

/-- The set Y coding the function F. -/
noncomputable def YY (F : Set (L l) → L l) : ZFSet.{u} :=
  ZFSet.range fun s : {s : Set (L l) // Om s} => yy s.1 (F s.1)

lemma kunen (hu : ℵ₀ < l) (F : Set (L l) → L l)
    (hF : ∀ A : Set (L l), #A = l → ∀ a, ∃ s ⊆ A, Om s ∧ F s = a) {M : Set ZFSet.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} (h : IsEmb l.ord M j) : YY F ∉ M := by
  intro hY
  have hLM : l.ord.toZFSet ∈ M := h.contains _ (Ordinal.toZFSet_subset_vonNeumann _)
  have hio : ∀ a : L l, io a ∈ M := fun a => h.transitive _ hLM _ (io_mem a)
  have hZ : ∀ s : Set (L l), Zs s ∈ M := fun s => h.contains _ (sub_Zs s)
  have hyM : ∀ (s : Set (L l)) a, yy s a ∈ M := fun s a => h.contains _ (sub_yy hu s a)
  have hQM : ∀ a : L l, Q a ∈ M := fun a =>
    h.transitive _ (hyM ∅ a) _ (ZFSet.mem_insert_iff.2 (Or.inl rfl))
  have hVyy : ∀ (s : Set (L l)) a, V l M (yy s a) (io a) := fun s a =>
    ⟨Q a, hQM a, ZFSet.mem_insert_iff.2 (Or.inl rfl), Q_not a, io_Q.2 rfl⟩
  have hYm : ∀ s : Set (L l), Om s → yy s (F s) ∈ YY F := fun s hs =>
    ZFSet.mem_range.2 ⟨⟨s, hs⟩, rfl⟩
  have T : ∀ (p : Fm) (a c d : ZFSet.{u}), a ∈ M → c ∈ M → d ∈ M →
      (Sat M (env a l.ord.toZFSet c d) p ↔ Sat M (env (j a) l.ord.toZFSet (j c) (j d)) p) := by
    intro p a c d ha hc hd
    rw [h.elementary p _ (fun i => by unfold env; split_ifs <;> assumption)]
    have : (fun i => j (env a l.ord.toZFSet c d i)) = env (j a) l.ord.toZFSet (j c) (j d) := by
      funext i
      unfold env
      split_ifs
      · rfl
      · exact h.fixes
      · rfl
      · rfl
    rw [this]
  have Tmem : ∀ x ∈ M, ∀ y ∈ M, (x ∈ y ↔ j x ∈ j y) := fun x hx y hy => by
    simpa [Sat, env] using T (.mem 2 3) x x y hx hx hy
  -- the action of j on ordinals below l
  have hf : ∀ a : L l, ∃ b : L l, io b = j (io a) := fun a => io_surj (by
    have := (Tmem _ (hio a) _ hLM).1 (io_mem a)
    rwa [h.fixes] at this)
  choose f hf using hf
  have hfm : ∀ a b, a < b ↔ f a < f b := fun a b => by
    rw [← io_lt, ← io_lt, hf, hf]; exact Tmem _ (hio a) _ (hio b)
  obtain ⟨κ, hκ, hmin⟩ : ∃ κ, f κ ≠ κ ∧ ∀ a < κ, f a = a := by
    obtain ⟨o, ho, hne⟩ := h.moves
    have : ({a | f a ≠ a} : Set (L l)).Nonempty := by
      obtain ⟨a, ha⟩ := io_surj (Ordinal.toZFSet_mem_toZFSet_iff.2 ho)
      refine ⟨a, fun h1 => hne ?_⟩
      rw [← ha, ← hf, h1]
    obtain ⟨κ, h1, h2⟩ := WellFounded.has_min (wellFounded_lt (α := L l)) _ this
    exact ⟨κ, h1, fun a ha => by by_contra h3; exact h2 a h3 ha⟩
  have hκr : ∀ b, f b ≠ κ := by
    intro b hb
    have h1 : κ < f κ := by
      rcases lt_trichotomy κ (f κ) with h1 | h1 | h1
      · exact h1
      · exact absurd h1.symm hκ
      · have := (hfm _ _).1 h1
        rw [hmin _ h1] at this
        exact absurd this (lt_irrefl _)
    rcases lt_trichotomy b κ with h2 | h2 | h2
    · rw [hmin b h2] at hb; exact h2.ne hb
    · rw [h2] at hb; exact hκ hb
    · have := (hfm _ _).1 h2
      rw [hb] at this
      exact lt_asymm h1 this
  have hjY : j (YY F) ∈ M := h.maps _ hY
  -- properties of Y transferred to j Y
  have p1 := (s1 hio _ _ _).1 ((T f1 (YY F) _ _ hY hLM hLM).1 ((s1 hio _ _ _).2 (by
    intro e _ A _ h1 h2 a
    choose g hg1 hg2 using h1
    have hgi : Function.Injective g := fun a b hab => io_inj.1 (h2 a b (g a) (hg2 a) (hab ▸ hg2 b))
    have hA : #{b : L l | io b ∈ A} = l := by
      refine le_antisymm ((mk_subtype_le _).trans (mk_ord_toType l).le) ?_
      have : Function.Injective (fun a => (⟨g a, hg1 a⟩ : {b : L l | io b ∈ A})) :=
        fun a b hab => hgi (congrArg Subtype.val hab)
      have := mk_le_of_injective this
      rwa [mk_ord_toType] at this
    obtain ⟨s, hs, hs2, hs3⟩ := hF _ hA a
    refine ⟨yy s (F s), hyM _ _, hYm s hs2, by rw [hs3]; exact hVyy s a, fun b hb => ?_⟩
    exact hs (io_yy.1 hb))))
  have p2 := (s2 hio _ _ _).1 ((T f2 (YY F) _ _ hY hLM hLM).1 ((s2 hio _ _ _).2 (by
    intro y _ hy z _ hz a b h1 h2 h3
    obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 hy
    obtain ⟨t, rfl⟩ := ZFSet.mem_range.1 hz
    have hst : s.1 = t.1 := by
      ext c
      have := h3 c
      rw [io_yy, io_yy] at this
      exact ⟨this.1, this.2⟩
    rw [V_yy h1, V_yy h2, hst])))
  have p4 := (s4 hio _ _ _).1 ((T f4 (YY F) _ _ hY hLM hLM).1 ((s4 hio _ _ _).2 (by
    intro y _ hy
    obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 hy
    have : {a : L l | io a ∈ yy s.1 (F s.1)} = s.1 := Set.ext fun a => io_yy
    rw [this]; exact s.2)))
  -- a member of j Y carrying the critical point, with ordinals in the range of f
  have hccV : ∀ a b : L l, cc a b ∈ V_ l.ord := fun a b =>
    mem_vonNeumann.2 (rk_pair hu (rk_io a) (rk_Q hu b))
  have hccM : ∀ a b : L l, cc a b ∈ M := fun a b =>
    h.contains _ ((isTransitive_vonNeumann _).subset_of_mem (hccV a b))
  let e : ZFSet.{u} := ZFSet.range fun a : L l => cc a (f a)
  have heM : e ∈ M := h.contains _ (by
    intro x hx
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 hx
    exact hccV _ _)
  have hRe : ∀ a b : L l, Re l M e (io a) (io b) → b = f a := by
    rintro a b ⟨c, _, hc, h1, h2⟩
    obtain ⟨a', rfl⟩ := ZFSet.mem_range.1 hc
    rw [io_cc.1 h1]; exact V_cc h2
  obtain ⟨y', hy'M, hy', hy'V, hy'r⟩ := p1 e heM (Zs (Set.range f)) (hZ _)
    (fun a => ⟨f a, io_Zs.2 ⟨a, rfl⟩, cc a (f a), hccM _ _, ZFSet.mem_range.2 ⟨a, rfl⟩, io_cc.2 rfl,
      Q (f a), hQM _, ZFSet.mem_pair.2 (Or.inr rfl), Q_not _, io_Q.2 rfl⟩)
    (fun a b c h1 h2 => by
      have h3 := (hRe a c h1).symm.trans (hRe b c h2)
      rw [io_inj]
      rcases lt_trichotomy a b with h4 | h4 | h4
      · exact absurd h3 ((hfm _ _).1 h4).ne
      · exact h4
      · exact absurd h3 ((hfm _ _).1 h4).ne') κ
  set s : Set (L l) := {b | io b ∈ y'} with hs
  have hsr : ∀ b ∈ s, ∃ a, f a = b := fun b hb => io_Zs.1 (hy'r b hb)
  have hsO : Om s := p4 y' hy'M hy'
  set s' : Set (L l) := {a | f a ∈ s} with hs'
  have hs'O : Om s' := om_pull hfm hsr hsO
  -- j acts pointwise on s'
  let z := Zs s'
  have hzM : z ∈ M := hZ _
  have hjz : ∀ a, io (f a) ∈ j z ↔ a ∈ s' := fun a => by
    rw [hf, ← Tmem _ (hio a) _ hzM]; exact io_Zs
  have hzO : Om {a : L l | io a ∈ j z} := (sOm hio _ _ _).1 ((T (fOm 0) z _ _ hzM hLM hLM).1
    ((sOm hio _ _ _).2 (by
      have : {a : L l | io a ∈ z} = s' := Set.ext fun a => io_Zs
      rw [this]; exact hs'O)))
  have hzr : ∀ c : L l, io c ∈ j z → ∃ a, f a = c := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      intro hc
      by_cases h0 : ∃ w, w ∈ {a : L l | io a ∈ j z} ∧ w < c
      · obtain ⟨w, hw, hwc, hw2⟩ := hzO.2.2 c hc h0
        obtain ⟨b, rfl⟩ := ih w hwc hw
        have hb := (hjz b).1 hw
        obtain ⟨d, ⟨hd, hbd⟩, hdmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l))
          {d | d ∈ s' ∧ b < d} (hs'O.2.1 b hb)
        have h7 := (s7 hio _ _ _).1 ((T f7 z _ _ hzM (hio b) (hio d)).1 ((s7 hio _ _ _).2
          ⟨io_Zs.2 hd, io_lt.2 hbd, fun a ha hba had =>
            hdmin a ⟨io_Zs.1 ha, io_lt.1 hba⟩ (io_lt.1 had)⟩))
        rw [← hf, ← hf] at h7
        refine ⟨d, ?_⟩
        rcases lt_trichotomy (f d) c with h1 | h1 | h1
        · have h3 := hw2 (f d) h7.1 h1 (fun h => lt_asymm h ((hfm _ _).1 hbd))
          exact absurd h3 ((hfm _ _).1 hbd).ne'
        · exact h1
        · exact absurd (io_lt.2 h1) (h7.2.2 c hc (io_lt.2 hwc))
      · obtain ⟨m, hm, hmmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l)) s' hs'O.1
        have h6 := (s6 hio _ _ _).1 ((T f6 z _ _ hzM (hio m) hLM).1 ((s6 hio _ _ _).2
          ⟨io_Zs.2 hm, fun a ha ham => hmmin a (io_Zs.1 ha) (io_lt.1 ham)⟩))
        rw [← hf] at h6
        refine ⟨m, ?_⟩
        rcases lt_trichotomy (f m) c with h1 | h1 | h1
        · exact absurd ⟨f m, h6.1, h1⟩ h0
        · exact h1
        · exact absurd (io_lt.2 h1) (h6.2 c hc)
  have hzs : ∀ c : L l, io c ∈ j z ↔ c ∈ s := by
    intro c
    constructor
    · intro hc
      obtain ⟨a, rfl⟩ := hzr c hc
      exact (hjz a).1 hc
    · intro hc
      obtain ⟨a, rfl⟩ := hsr c hc
      exact (hjz a).2 hc
  -- the value of F at s' is moved to the critical point
  have hy := hYm s' hs'O
  have h5 := (s5 hio _ _ _).1 ((T f5 _ _ _ (hyM s' (F s')) (hio (F s')) hzM).1 ((s5 hio _ _ _).2
    ⟨hVyy _ _, fun a => by rw [io_yy, io_Zs]; exact ⟨id, id⟩⟩))
  rw [← hf] at h5
  have := p2 y' hy'M hy' _ (h.maps _ (hyM _ _)) ((Tmem _ (hyM _ _) _ hY).1 hy) κ (f (F s')) hy'V h5.1
    fun c => ⟨fun hc => (h5.2 c).2 ((hzs c).2 hc), fun hc => (hzs c).1 ((h5.2 c).1 hc)⟩
  exact hκr _ (io_inj.1 this).symm

end

theorem main : ∀ l : Cardinal.{u}, ℵ₀ < l → l.IsStrongLimit → l.ord.cof = ℵ₀ →
    -- one family Y of subsets of V_l avoids all models with an embedding
    (∃ Y : ZFSet.{u}, (∀ y ∈ Y, y ⊆ V_ l.ord) ∧ ¬ Icarus l.ord Y ∧
      ∀ M j, IsEmb l.ord M j → Y ∉ M) ∧
    -- hence not every subset of V_(l+1) is an Icarus set
    (¬ ∀ X : ZFSet.{u}, X ⊆ V_ (l.ord + 1) → Icarus l.ord X) ∧
    -- no model with an embedding contains all subsets of V_(l+1)
    (∀ M j, IsEmb l.ord M j → ¬ ∀ X : ZFSet.{u}, X ⊆ V_ (l.ord + 1) → X ∈ M) ∧
    -- and the universe has no embedding
    ¬ ∃ j, IsEmb l.ord Set.univ j := by
  intro l hu hl hc
  obtain ⟨F, hF⟩ := jonsson hu hl hc
  have hsub : ∀ y ∈ YY F, y ⊆ V_ l.ord := by
    intro y hy
    obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 hy
    exact sub_yy hu _ _
  have hsub2 : YY F ⊆ V_ (l.ord + 1) := by
    intro y hy
    rw [vonNeumann_add_one, ZFSet.mem_powerset]
    exact hsub y hy
  have key : ∀ M j, IsEmb l.ord M j → YY F ∉ M := fun M j h => kunen hu F hF h
  exact ⟨⟨YY F, hsub, fun ⟨M, j, h, h2⟩ => key M j h h2, key⟩,
    fun h => by obtain ⟨M, j, h1, h2⟩ := h _ hsub2; exact key M j h1 h2,
    fun M j h h2 => key M j h (h2 _ hsub2), fun ⟨j, h⟩ => key _ j h (Set.mem_univ _)⟩

end OMA.P_mo_420386

theorem OMA.solution : type_of% @OMA.S_mo_420386.main := by
  exact OMA.P_mo_420386.main
