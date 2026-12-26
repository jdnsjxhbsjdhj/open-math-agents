import OMAStatements.S_mo_379693
import Mathlib

namespace OMA_Helpers
open FirstOrder FirstOrder.Language Ordinal OMA.S_mo_379693

def Lad (g : Ordinal.{0}) (c : ℕ → Ordinal.{0}) : Prop :=
  ω < g ∧ (∀ n, ω ≤ c n ∧ c n < g) ∧ ∀ b < g, ∃ n, b ≤ c n

theorem core (L : Ordinal.{0}) (hL : ∀ s : ℕ → Ordinal.{0}, (∀ n, s n < L) → ⨆ n, s n < L)
    (c : Ordinal.{0} → ℕ → Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0})
    (hc : ∀ g, (∃ e, Lad g e) → Lad g (c g))
    (hf : ∀ a < L, f a < L) (hm : ∀ a b, a < b → b < L → f a < f b)
    (hn : ∀ n : ℕ, f n = n)
    (hl : ∀ g < L, Lad g (c g) → ∀ n, Lad (f g) (c (f g)) ∧ f (c g n) = c (f g) n) :
    ∀ a < L, f a = a := by
  have hle : ∀ a < L, a ≤ f a := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      by_contra h
      push Not at h
      have h1 := ih _ h (h.trans ha)
      exact absurd (hm _ _ h ha) (not_lt.2 h1)
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
  intro hk
  by_contra hne
  have hlt : k < f k := lt_of_le_of_ne (hle k hk) (Ne.symm hne)
  have hom : ω ≤ k := by
    by_contra h
    push Not at h
    obtain ⟨n, rfl⟩ := lt_omega0.1 h
    exact hne (hn n)
  let s : ℕ → Ordinal.{0} := fun n => f^[n] k
  have hs1 : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' f n k
  have hsL : ∀ n, s n < L := by
    intro n
    induction n with
    | zero => exact hk
    | succ n h => rw [hs1]; exact hf _ h
  have hss : ∀ n, s n < s (n + 1) := by
    intro n
    induction n with
    | zero => exact hlt
    | succ n h => rw [hs1 n, hs1 (n + 1)]; exact hm _ _ h (hsL _)
  have hks : ∀ n, k ≤ s n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n h => exact h.trans (hss n).le
  have hbd : BddAbove (Set.range s) := ⟨L, by rintro _ ⟨n, rfl⟩; exact (hsL n).le⟩
  let α := ⨆ n, s n
  have hαL : α < L := hL s hsL
  have hsα : ∀ n, s n < α := fun n => (hss n).trans_le (le_ciSup hbd (n + 1))
  have hαs : ∀ b < α, ∃ n, b < s n := fun b hb => (lt_ciSup_iff hbd).1 hb
  have hnf : ∀ n, ∀ b, k ≤ b → b < s n → b < f b := by
    intro n
    induction n with
    | zero => intro b h1 h2; exact absurd h2 (not_lt.2 h1)
    | succ n h =>
      intro b h1 h2
      rcases lt_or_ge b (s n) with h3 | h3
      · exact h b h1 h3
      · refine h2.trans_le ?_
        rw [hs1]
        rcases h3.eq_or_lt with h4 | h4
        · rw [h4]
        · exact (hm _ _ h4 (h2.trans (hsL _))).le
  have hlad : Lad α (c α) := hc α ⟨s, (hom.trans (hks 0)).trans_lt (hsα 0),
    fun n => ⟨hom.trans (hks n), hsα n⟩, fun b hb => (hαs b hb).imp fun _ h => h.le⟩
  have hfα : f α = α := by
    by_contra h
    have h1 : α < f α := lt_of_le_of_ne (hle α hαL) (Ne.symm h)
    obtain ⟨n, h2⟩ := (hl α hαL hlad 0).1.2.2 α h1
    rw [← (hl α hαL hlad n).2] at h2
    obtain ⟨m, h3⟩ := hαs _ (hlad.2.1 n).2
    have h4 := hm _ _ h3 (hsL m)
    rw [← hs1] at h4
    exact absurd (h4.trans (hsα _)) (not_lt.2 h2)
  obtain ⟨n, h1⟩ := hlad.2.2 k (hsα 0)
  have h2 := (hl α hαL hlad n).2
  rw [hfα] at h2
  obtain ⟨m, h3⟩ := hαs _ (hlad.2.1 n).2
  exact absurd h2 (hnf m _ h1 h3).ne'

def memR : setLang.Relations 2 := MemSymb.mem

def mm {β : Type} {n : ℕ} (s t : setLang.Term (β ⊕ Fin n)) : setLang.BoundedFormula β n :=
  memR.boundedFormula₂ s t

@[simp] theorem mm_real {M : ZFSet.{0}} {β : Type} {n : ℕ} (s t : setLang.Term (β ⊕ Fin n))
    (v : β → {x // x ∈ M}) (w : Fin n → {x // x ∈ M}) :
    (mm s t).Realize v w ↔ (s.realize (Sum.elim v w)).1 ∈ (t.realize (Sum.elim v w)).1 := by
  unfold mm
  rw [BoundedFormula.realize_rel₂]
  rfl

def fv {k n : ℕ} (i : Fin k) : setLang.Term (Fin k ⊕ Fin n) := Term.var (Sum.inl i)

def f1 : setLang.Formula (Fin 2) := mm (fv 0) (fv 1)
def f2 : setLang.Formula (Fin 1) :=
  BoundedFormula.all (BoundedFormula.all ((mm (&1) (&0)).imp ((mm (&0) (fv 0)).imp (mm (&1) (fv 0)))))
def f3 : setLang.Formula (Fin 1) := BoundedFormula.all (mm (&0) (fv 0)).not
def f4 : setLang.Formula (Fin 2) :=
  BoundedFormula.all ((mm (&0) (fv 1)).iff ((mm (&0) (fv 0)) ⊔ (Term.bdEqual (&0) (fv 0))))
def f5 : setLang.Formula (Fin 3) :=
  BoundedFormula.ex (mm (fv 0) (&0) ⊓ (mm (fv 1) (&0) ⊓ (mm (fv 2) (&0) ⊓
    BoundedFormula.all ((mm (&1) (&0)).imp (Term.bdEqual (&1) (fv 0) ⊔
      (Term.bdEqual (&1) (fv 1) ⊔ Term.bdEqual (&1) (fv 2)))))))

variable {M : ZFSet.{0}}
theorem r1 (v : Fin 2 → {x // x ∈ M}) : f1.Realize v ↔ (v 0).1 ∈ (v 1).1 := by
  simp [f1, Formula.Realize, fv]
theorem r2 (v : Fin 1 → {x // x ∈ M}) : f2.Realize v ↔
    ∀ y z : {x // x ∈ M}, z.1 ∈ y.1 → y.1 ∈ (v 0).1 → z.1 ∈ (v 0).1 := by
  simp only [f2, Formula.Realize, fv, BoundedFormula.realize_all, BoundedFormula.realize_imp, mm_real]
  rfl
theorem r3 (v : Fin 1 → {x // x ∈ M}) : f3.Realize v ↔
    ∀ y : {x // x ∈ M}, ¬ y.1 ∈ (v 0).1 := by
  simp only [f3, Formula.Realize, fv, BoundedFormula.realize_all, BoundedFormula.realize_not, mm_real]
  rfl
theorem r4 (v : Fin 2 → {x // x ∈ M}) : f4.Realize v ↔
    ∀ y : {x // x ∈ M}, y.1 ∈ (v 1).1 ↔ (y.1 ∈ (v 0).1 ∨ y = v 0) := by
  simp only [f4, Formula.Realize, fv, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, mm_real]
  rfl
theorem r5 (v : Fin 3 → {x // x ∈ M}) : f5.Realize v ↔
    ∃ t : {x // x ∈ M}, (v 0).1 ∈ t.1 ∧ (v 1).1 ∈ t.1 ∧ (v 2).1 ∈ t.1 ∧
      ∀ y : {x // x ∈ M}, y.1 ∈ t.1 → (y = v 0 ∨ y = v 1 ∨ y = v 2) := by
  simp only [f5, Formula.Realize, fv, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, mm_real]
  rfl

def FF : Set (Σ n : ℕ, setLang.Formula (Fin n)) := {⟨2, f1⟩, ⟨1, f2⟩, ⟨1, f3⟩, ⟨2, f4⟩, ⟨3, f5⟩}

theorem exL (d : Ordinal.{0}) : ∃ L : Ordinal.{0}, d < L ∧ ω < L ∧
    ∀ s : ℕ → Ordinal.{0}, (∀ n, s n < L) → ⨆ n, s n < L := by
  have hr : (Order.succ (max Cardinal.aleph0 d.card)).IsRegular :=
    Cardinal.isRegular_succ (le_max_left _ _)
  refine ⟨(Order.succ (max Cardinal.aleph0 d.card)).ord, ?_, ?_, ?_⟩
  · rw [Cardinal.lt_ord]
    exact Order.lt_succ_of_le (le_max_right _ _)
  · rw [Cardinal.lt_ord, card_omega0]
    exact Order.lt_succ_of_le (le_max_left _ _)
  · intro s hs
    refine Ordinal.iSup_lt_of_lt_cof ?_ hs
    rw [hr.cof_ord, Cardinal.mk_nat]
    exact Order.lt_succ_of_le (le_max_left _ _)

noncomputable def tri (n b g : Ordinal.{0}) : ZFSet.{0} := {n.toZFSet, b.toZFSet, g.toZFSet}

theorem mem_tri {n b g : Ordinal.{0}} {x : ZFSet.{0}} :
    x ∈ tri n b g ↔ x = n.toZFSet ∨ x = b.toZFSet ∨ x = g.toZFSet := by
  simp [tri]

theorem omem_tri {n b g a : Ordinal.{0}} :
    a.toZFSet ∈ tri n b g ↔ a = n ∨ a = b ∨ a = g := by
  simp [tri, toZFSet_injective.eq_iff]

theorem part1 (d : Ordinal.{0}) : ∃ M : ZFSet.{0}, M.IsTransitive ∧ d.toZFSet ∈ M ∧
    ∀ j : {x // x ∈ M} → {x // x ∈ M},
      (∀ φ ∈ FF, ∀ v, φ.2.Realize v → φ.2.Realize (j ∘ v)) →
        ∀ a ≤ d, ∀ h : a.toZFSet ∈ M, j ⟨a.toZFSet, h⟩ = ⟨a.toZFSet, h⟩ := by
  obtain ⟨L, hdL, hoL, hL⟩ := exL d
  have : ∀ g : Ordinal.{0}, ∃ c : ℕ → Ordinal.{0}, (∃ e, Lad g e) → Lad g c := by
    intro g
    by_cases h : ∃ e, Lad g e
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose c hc using this
  let M : ZFSet.{0} := L.toZFSet ∪ ZFSet.sep
    (fun t => ∃ (g : Ordinal.{0}) (n : ℕ), Lad g (c g) ∧ t = tri n (c g n) g) (ZFSet.powerset L.toZFSet)
  have hM : ∀ x, x ∈ M ↔ x ∈ L.toZFSet ∨ (x ⊆ L.toZFSet ∧
      ∃ (g : Ordinal.{0}) (n : ℕ), Lad g (c g) ∧ x = tri n (c g n) g) := by
    intro x
    simp [M, ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_powerset]
  have hnL : ∀ n : ℕ, (n : Ordinal.{0}) < L := fun n => (natCast_lt_omega0 n).trans hoL
  have hOM : ∀ a < L, a.toZFSet ∈ M := fun a ha => (hM _).2 (Or.inl (toZFSet_mem_toZFSet_iff.2 ha))
  have hMt : M.IsTransitive := by
    intro y hy z hz
    rw [hM] at hy
    rcases hy with hy | hy
    · exact (hM _).2 (Or.inl ((ZFSet.isOrdinal_toZFSet L).mem_trans hz hy))
    · exact (hM _).2 (Or.inl (hy.1 hz))
  refine ⟨M, hMt, hOM d hdL, fun j hj a had haM => ?_⟩
  have j1 : ∀ x y : {x // x ∈ M}, x.1 ∈ y.1 → (j x).1 ∈ (j y).1 := by
    intro x y h
    exact (r1 _).1 (hj ⟨2, f1⟩ (by simp [FF]) ![x, y] ((r1 _).2 h))
  have j2 : ∀ x : {x // x ∈ M}, x.1.IsTransitive → (j x).1.IsTransitive := by
    intro x h
    have := (r2 _).1 (hj ⟨1, f2⟩ (by simp [FF]) ![x] ((r2 _).2
      (fun y z hz hy => h.mem_trans hz hy)))
    intro y hy z hz
    have hyM := hMt.mem_trans hy (j x).2
    exact this ⟨y, hyM⟩ ⟨z, hMt.mem_trans hz hyM⟩ hz hy
  have j3 : ∀ x : {x // x ∈ M}, (∀ y : {x // x ∈ M}, ¬ y.1 ∈ x.1) →
      ∀ y : {x // x ∈ M}, ¬ y.1 ∈ (j x).1 := by
    intro x h
    exact (r3 _).1 (hj ⟨1, f3⟩ (by simp [FF]) ![x] ((r3 _).2 h))
  have j4 : ∀ x x' : {x // x ∈ M}, (∀ y : {x // x ∈ M}, y.1 ∈ x'.1 ↔ (y.1 ∈ x.1 ∨ y = x)) →
      ∀ y : {x // x ∈ M}, y.1 ∈ (j x').1 ↔ (y.1 ∈ (j x).1 ∨ y = j x) := by
    intro x x' h
    exact (r4 _).1 (hj ⟨2, f4⟩ (by simp [FF]) ![x, x'] ((r4 _).2 h))
  have j5 : ∀ x y z : {x // x ∈ M}, (∃ t : {x // x ∈ M}, x.1 ∈ t.1 ∧ y.1 ∈ t.1 ∧ z.1 ∈ t.1 ∧
      ∀ w : {x // x ∈ M}, w.1 ∈ t.1 → (w = x ∨ w = y ∨ w = z)) →
      (∃ t : {x // x ∈ M}, (j x).1 ∈ t.1 ∧ (j y).1 ∈ t.1 ∧ (j z).1 ∈ t.1 ∧
      ∀ w : {x // x ∈ M}, w.1 ∈ t.1 → (w = j x ∨ w = j y ∨ w = j z)) := by
    intro x y z h
    exact (r5 _).1 (hj ⟨3, f5⟩ (by simp [FF]) ![x, y, z] ((r5 _).2 h))
  have hord : ∀ x ∈ M, x.IsTransitive → ∃ b < L, x = b.toZFSet := by
    intro x hx ht
    rw [hM] at hx
    rcases hx with hx | ⟨-, g, n, hg, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hx
      exact ⟨b, hb, rfl⟩
    · exfalso
      have h1 : ((n + 1 : ℕ) : Ordinal.{0}) < c g n := (natCast_lt_omega0 _).trans_le (hg.2.1 n).1
      have h2 := ht.mem_trans (toZFSet_mem_toZFSet_iff.2 h1) (omem_tri.2 (Or.inr (Or.inl rfl)))
      rcases omem_tri.1 h2 with h | h | h
      · have := Nat.cast_injective h
        omega
      · exact h1.ne h
      · exact (h1.trans (hg.2.1 n).2).ne h
  have : ∀ a : Ordinal.{0}, ∃ b : Ordinal.{0}, ∀ h : a < L,
      b < L ∧ (j ⟨a.toZFSet, hOM a h⟩).1 = b.toZFSet := by
    intro a
    by_cases h : a < L
    · obtain ⟨b, hb, h2⟩ := hord _ (j ⟨a.toZFSet, hOM a h⟩).2
        (j2 _ (ZFSet.isOrdinal_toZFSet a).isTransitive)
      exact ⟨b, fun _ => ⟨hb, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using this
  have hfm : ∀ a b, a < b → b < L → f a < f b := by
    intro a b hab hb
    have := j1 ⟨a.toZFSet, hOM a (hab.trans hb)⟩ ⟨b.toZFSet, hOM b hb⟩
      (toZFSet_mem_toZFSet_iff.2 hab)
    rw [(hf a (hab.trans hb)).2, (hf b hb).2] at this
    exact toZFSet_mem_toZFSet_iff.1 this
  have hfn : ∀ n : ℕ, f n = n := by
    intro n
    induction n with
    | zero =>
      have h0 := hnL 0
      have := j3 ⟨_, hOM _ h0⟩ (by simp) ⟨_, hOM _ h0⟩
      rw [(hf _ h0).2, toZFSet_mem_toZFSet_iff] at this
      simpa using this
    | succ n ih =>
      have h0 := hnL n
      have h1 := hnL (n + 1)
      have h2 := j4 ⟨_, hOM _ h0⟩ ⟨_, hOM _ h1⟩ (by
        intro y
        rw [Subtype.ext_iff]
        simp only [Nat.cast_add, Nat.cast_one, toZFSet_add_one, ZFSet.mem_insert_iff]
        exact or_comm)
      have h3 : ∀ a < L, a < f ((n + 1 : ℕ) : Ordinal.{0}) ↔ a < (n : Ordinal.{0}) + 1 := by
        intro a ha
        have := h2 ⟨_, hOM a ha⟩
        rw [Subtype.ext_iff, (hf _ h0).2, (hf _ h1).2, ih] at this
        simp only [toZFSet_mem_toZFSet_iff, toZFSet_injective.eq_iff] at this
        rw [this, Order.lt_add_one_iff, le_iff_lt_or_eq]
      have h4 := h3 _ (hf _ h1).1
      have h5 := h3 _ h1
      simp only [lt_self_iff_false, false_iff, not_lt] at h4
      push_cast at h4 h5 ⊢
      simp only [lt_self_iff_false, iff_false, not_lt] at h5
      exact le_antisymm h5 h4
  have hfl : ∀ g < L, Lad g (c g) → ∀ n, Lad (f g) (c (f g)) ∧ f (c g n) = c (f g) n := by
    intro g hgL hg n
    have hbL := (hg.2.1 n).2.trans hgL
    have hbg := hfm _ _ (hg.2.1 n).2 hgL
    have hog : ω < f g := by
      by_contra h
      push Not at h
      have h1 := hfm _ _ hg.1 hgL
      obtain ⟨m, hm⟩ := lt_omega0.1 (h1.trans_le h)
      have h2 := hfm _ _ (natCast_lt_omega0 m) hoL
      rw [hfn, hm] at h2
      exact h2.false
    obtain ⟨⟨t, htM⟩, h1, h2, h3, h4⟩ := j5 ⟨_, hOM _ (hnL n)⟩ ⟨_, hOM _ hbL⟩ ⟨_, hOM _ hgL⟩
      ⟨⟨tri n (c g n) g, (hM _).2 (Or.inr ⟨by
        intro x hx
        rcases mem_tri.1 hx with rfl | rfl | rfl
        · exact toZFSet_mem_toZFSet_iff.2 (hnL n)
        · exact toZFSet_mem_toZFSet_iff.2 hbL
        · exact toZFSet_mem_toZFSet_iff.2 hgL, g, n, hg, rfl⟩)⟩,
        omem_tri.2 (Or.inl rfl), omem_tri.2 (Or.inr (Or.inl rfl)),
        omem_tri.2 (Or.inr (Or.inr rfl)), fun w hw => by
          simp only [Subtype.ext_iff]
          exact mem_tri.1 hw⟩
    rw [(hf _ (hnL n)).2, hfn] at h1
    rw [(hf _ hbL).2] at h2
    rw [(hf _ hgL).2] at h3
    have h5 : ∀ a : Ordinal.{0}, a.toZFSet ∈ t → a = n ∨ a = f (c g n) ∨ a = f g := by
      intro a ha
      have := h4 ⟨_, hMt.mem_trans ha htM⟩ ha
      simp only [Subtype.ext_iff] at this
      rw [(hf _ (hnL n)).2, (hf _ hbL).2, (hf _ hgL).2, hfn] at this
      simpa only [toZFSet_injective.eq_iff] using this
    clear h4
    rcases (hM _).1 htM with ht | ⟨-, g', n', hg', rfl⟩
    · exfalso
      obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 ht
      rw [toZFSet_mem_toZFSet_iff] at h3
      have key : ∀ m : ℕ, n < m → (m : Ordinal.{0}) = f (c g n) := by
        intro m hm
        have hmo := (natCast_lt_omega0 m).trans hog
        rcases h5 m (toZFSet_mem_toZFSet_iff.2 (hmo.trans h3)) with h | h | h
        · have := Nat.cast_injective h
          omega
        · exact h
        · exact absurd h hmo.ne
      have := Nat.cast_injective ((key (n + 1) (by omega)).trans (key (n + 2) (by omega)).symm)
      omega
    · have hb' := hg'.2.1 n'
      have hnn : n = n' := by
        rcases omem_tri.1 h1 with h | h | h
        · exact Nat.cast_injective h
        · exact absurd h ((natCast_lt_omega0 n).trans_le hb'.1).ne
        · exact absurd h ((natCast_lt_omega0 n).trans hg'.1).ne
      subst hnn
      have hgg : f g = g' := by
        rcases omem_tri.1 h3 with h | h | h
        · exact absurd h ((natCast_lt_omega0 n).trans hog).ne'
        · rcases h5 g' (omem_tri.2 (Or.inr (Or.inr rfl))) with h' | h' | h'
          · exact absurd h' ((natCast_lt_omega0 n).trans hg'.1).ne'
          · rw [← h] at hb'
            exact absurd (hb'.2.trans_le h'.le) (not_lt.2 hbg.le)
          · exact h'.symm
        · exact h
      subst hgg
      refine ⟨hg', ?_⟩
      rcases h5 (c (f g) n) (omem_tri.2 (Or.inr (Or.inl rfl))) with h | h | h
      · exact absurd h ((natCast_lt_omega0 n).trans_le hb'.1).ne'
      · exact h.symm
      · exact absurd h hb'.2.ne
  have haL := had.trans_lt hdL
  have := core L hL c f hc (fun a ha => (hf a ha).1) hfm hfn hfl a haL
  apply Subtype.ext
  rw [(hf a haL).2, this]

theorem key (d : Ordinal.{0}) : ∃ M : ZFSet.{0}, M.IsTransitive ∧ d.toZFSet ∈ M ∧
    ∀ (j : {x // x ∈ M} ↪ₑ[setLang] {x // x ∈ M}) (k : Ordinal.{0}), IsCrit j k → ¬ k < d := by
  obtain ⟨M, h1, h2, h3⟩ := part1 d
  refine ⟨M, h1, h2, fun j k hk hkd => ?_⟩
  obtain ⟨⟨h, hne⟩, -⟩ := hk
  exact hne (h3 j (fun φ _ v hv => (j.map_formula φ.2 v).2 hv) k hkd.le h)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379693.main := by
  refine ⟨⟨OMA_Helpers.FF, by simp [OMA_Helpers.FF], OMA_Helpers.part1⟩, ?_, ?_⟩
  · rintro ⟨d, hd, hB⟩
    obtain ⟨M, h1, h2, h3⟩ := OMA_Helpers.key d
    obtain ⟨j, k, hk, -, hkd⟩ := hB 0 hd M h1 h2
    exact h3 j k hk hkd
  · rintro ⟨d, hB⟩
    obtain ⟨M, h1, h2, h3⟩ := OMA_Helpers.key d
    obtain ⟨j, k, hk, -⟩ := hB Set.univ IsClub.univ M h1 h2
    exact h3 j k.1 hk k.2
