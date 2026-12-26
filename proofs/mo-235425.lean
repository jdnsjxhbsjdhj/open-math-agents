import OMAStatements.S_mo_235425

/-!
# Heights of admissible sets that contain a level of the cumulative hierarchy

Source: https://mathoverflow.net/questions/235425
Credit: @Kay0k1
-/

namespace Mo235425

open OMA.S_mo_235425
open Cardinal Ordinal ZFSet

universe u

section formulas

lemma get_succ (x : ZFSet.{u}) (l : List ZFSet.{u}) (i : ℕ) : get (x :: l) (i + 1) = get l i := rfl
lemma get_zero (x : ZFSet.{u}) (l : List ZFSet.{u}) : get (x :: l) 0 = x := rfl

def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def bex (j : ℕ) (p : Fm) : Fm := .neg (.ball j (.neg p))

lemma holds_mem (i j : ℕ) (l : List ZFSet.{u}) : holds (.mem i j) l ↔ get l i ∈ get l j := Iff.rfl
lemma holds_neg (p : Fm) (l : List ZFSet.{u}) : holds (.neg p) l ↔ ¬ holds p l := Iff.rfl
lemma holds_and (p q : Fm) (l : List ZFSet.{u}) :
    holds (.and p q) l ↔ holds p l ∧ holds q l := Iff.rfl
lemma holds_ball (j : ℕ) (p : Fm) (l : List ZFSet.{u}) :
    holds (.ball j p) l ↔ ∀ x ∈ get l j, holds p (x :: l) := Iff.rfl
lemma holds_imp (p q : Fm) (l : List ZFSet.{u}) :
    holds (imp p q) l ↔ (holds p l → holds q l) := by
  simp only [imp, holds_neg, holds_and]; tauto
lemma holds_bex (j : ℕ) (p : Fm) (l : List ZFSet.{u}) :
    holds (bex j p) l ↔ ∃ x ∈ get l j, holds p (x :: l) := by
  simp only [bex, holds_neg, holds_ball]; push Not; rfl

/-- `x_i ⊆ x_j` -/
def subF (i j : ℕ) : Fm := .ball i (.mem 0 (j + 1))
lemma holds_subF (i j : ℕ) (l : List ZFSet.{u}) : holds (subF i j) l ↔ get l i ⊆ get l j := Iff.rfl

/-- `x_k = x_i ∩ x_j` -/
def intF (k i j : ℕ) : Fm :=
  .and (.ball k (.and (.mem 0 (i + 1)) (.mem 0 (j + 1))))
    (.ball i (imp (.mem 0 (j + 1)) (.mem 0 (k + 1))))
lemma holds_intF (k i j : ℕ) (l : List ZFSet.{u}) :
    holds (intF k i j) l ↔ get l k = get l i ∩ get l j := by
  simp only [intF, holds_and, holds_ball, holds_imp, holds_mem, get_succ, get_zero]
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    rw [ZFSet.mem_inter]
    exact ⟨h1 z, fun h => h2 z h.1 h.2⟩
  · intro h
    rw [h]
    exact ⟨fun z hz => ZFSet.mem_inter.1 hz, fun z h1 h2 => ZFSet.mem_inter.2 ⟨h1, h2⟩⟩

/-- `x_k = x_i \ x_j` -/
def difF (k i j : ℕ) : Fm :=
  .and (.ball k (.and (.mem 0 (i + 1)) (.neg (.mem 0 (j + 1)))))
    (.ball i (imp (.neg (.mem 0 (j + 1))) (.mem 0 (k + 1))))
lemma holds_difF (k i j : ℕ) (l : List ZFSet.{u}) :
    holds (difF k i j) l ↔ get l k = get l i \ get l j := by
  simp only [difF, holds_and, holds_ball, holds_imp, holds_neg, holds_mem, get_succ, get_zero]
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    rw [ZFSet.mem_sdiff]
    exact ⟨h1 z, fun h => h2 z h.1 h.2⟩
  · intro h
    rw [h]
    exact ⟨fun z hz => ZFSet.mem_sdiff.1 hz, fun z h1 h2 => ZFSet.mem_sdiff.2 ⟨h1, h2⟩⟩

/-- `x_i ∩ x_k ⊄ x_j` -/
def ltF (k j i : ℕ) : Fm := bex i (.and (.mem 0 (k + 1)) (.neg (.mem 0 (j + 1))))
lemma holds_ltF (k j i : ℕ) (l : List ZFSet.{u}) :
    holds (ltF k j i) l ↔ ∃ t ∈ get l i, t ∈ get l k ∧ t ∉ get l j := by
  simp only [ltF, holds_bex, holds_and, holds_neg, holds_mem, get_succ, get_zero]

/-- `w` is the collapse of the chain `a` up to `x`, coded relative to `U`. -/
def Good (U a x w : ZFSet.{u}) : Prop :=
  (∀ J ∈ a, J ⊆ x → ∃ M ∈ w, J = M ∩ U) ∧ (∀ M ∈ w, ∃ J ∈ a, J ⊆ x ∧ J = M ∩ U) ∧
  (∀ M ∈ w, ∀ z ∈ M, z ∉ U → ∃ N ∈ w, (∃ t ∈ M, t ∈ U ∧ t ∉ N) ∧ z = N \ U) ∧
  ∀ M ∈ w, ∀ N ∈ w, (∃ t ∈ M, t ∈ U ∧ t ∉ N) → ∃ z ∈ M, z ∉ U ∧ z = N \ U

def goodF : Fm :=
  .and (.ball 2 (imp (subF 0 1) (bex 2 (intF 1 0 5))))
    (.and (.ball 1 (bex 3 (.and (subF 0 2) (intF 0 1 5))))
      (.and (.ball 1 (.ball 0 (imp (.neg (.mem 0 5)) (bex 3 (.and (ltF 6 0 2) (difF 1 0 6))))))
        (.ball 1 (.ball 2 (imp (ltF 5 0 1) (bex 1 (.and (.neg (.mem 0 6)) (difF 0 1 6))))))))

lemma holds_goodF (U a x w : ZFSet.{u}) : holds goodF [x, w, a, U] ↔ Good U a x w := by
  simp only [goodF, holds_and, holds_ball, holds_bex, holds_imp, holds_neg, holds_mem, holds_subF,
    holds_intF, holds_difF, holds_ltF]
  exact Iff.rfl

end formulas

section admissible

variable {A : ZFSet.{u}}

lemma Adm.repl (hA : Admissible A) (p : Fm) (l : List ZFSet.{u}) (hl : ∀ y ∈ l, y ∈ A) (k : ℕ)
    (ha : get l k ∈ A) (h : ∀ x ∈ get l k, ∃ y ∈ A, holds p (x :: y :: l)) 
    (huniq : ∀ x ∈ get l k, ∀ y z, holds p (x :: y :: l) → holds p (x :: z :: l) → y = z) :
    ∃ r ∈ A, ∀ y, y ∈ r ↔ ∃ x ∈ get l k, holds p (x :: y :: l) := by
  obtain ⟨b, hb, h1⟩ := hA.coll p l hl _ ha h
  obtain ⟨r, hr, h2⟩ := hA.sep (bex (k + 1) p) l hl b hb
  refine ⟨r, hr, fun y => ?_⟩
  rw [h2, holds_bex, get_succ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, hx, hy⟩ := h
  obtain ⟨z, hz, hz'⟩ := h1 x hx
  rwa [huniq x hx y z hy hz']

lemma Adm.sdiff (hA : Admissible A) {x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ A) : x \ y ∈ A := by
  obtain ⟨b, hb, h⟩ := hA.sep (.neg (.mem 0 1)) [y] (by simpa using hy) x hx
  have : b = x \ y := by
    ext z
    rw [h, ZFSet.mem_sdiff]
    exact Iff.rfl
  rwa [← this]

lemma Adm.un (hA : Admissible A) {x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ A) : x ∪ y ∈ A := by
  rw [← ZFSet.sUnion_pair]; exact hA.union _ (hA.pair _ hx _ hy)

lemma Adm.sing (hA : Admissible A) {x : ZFSet.{u}} (hx : x ∈ A) : ({x} : ZFSet.{u}) ∈ A := by
  rw [← ZFSet.pair_eq_singleton]; exact hA.pair _ hx _ hx

end admissible

section collapse

/-- The code of a set by an object that is not an ordinal. -/
def co (x : ZFSet.{u}) : ZFSet.{u} := {{x}}

lemma co_inj {x y : ZFSet.{u}} (h : co x = co y) : x = y :=
  ZFSet.singleton_injective (ZFSet.singleton_injective h)

lemma co_ne (x : ZFSet.{u}) (o : Ordinal.{u}) : co x ≠ o.toZFSet := by
  intro h
  have h1 : ({x} : ZFSet.{u}) ∈ o.toZFSet := by rw [← h]; exact ZFSet.mem_singleton.2 rfl
  have h2 : x ∈ o.toZFSet :=
    (isOrdinal_toZFSet o).isTransitive _ h1 (ZFSet.mem_singleton.2 rfl)
  rw [← h] at h2
  have h3 : x = {x} := ZFSet.mem_singleton.1 h2
  have h4 : x ∈ ({x} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  rw [← h3] at h4
  exact ZFSet.mem_irrefl x h4

variable (γ : Ordinal.{u}) (e : Ordinal.{u} → ZFSet.{u})

noncomputable def UU : ZFSet.{u} := ZFSet.sep (fun t => ∃ x, t = co x) (vonNeumann (γ + 2))

noncomputable def II (ζ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun t => ∃ ξ < ζ, t = co (e ξ)) (UU γ)

noncomputable def aa (η : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun t => ∃ ζ < η, t = II γ e ζ) (vonNeumann (γ + 3))

noncomputable def MM (ζ : Ordinal.{u}) : ZFSet.{u} := II γ e ζ ∪ ζ.toZFSet

noncomputable def WW (ζ : Ordinal.{u}) : ZFSet.{u} := ZFSet.range fun ξ : Set.Iic ζ => MM γ e ξ.1

variable {γ e}

lemma mem_WW {ζ : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ WW γ e ζ ↔ ∃ ξ ≤ ζ, y = MM γ e ξ := by
  rw [WW, ZFSet.mem_range]
  exact ⟨fun ⟨ξ, h⟩ => ⟨ξ.1, ξ.2, h.symm⟩, fun ⟨ξ, h1, h⟩ => ⟨⟨ξ, h1⟩, h.symm⟩⟩

lemma UU_sub : UU γ ⊆ vonNeumann (γ + 2) := ZFSet.sep_subset

lemma ord_notMem_UU (o : Ordinal.{u}) : o.toZFSet ∉ UU γ := by
  intro h
  obtain ⟨x, hx⟩ := (ZFSet.mem_sep.1 h).2
  exact co_ne x o hx.symm

variable {δ : Ordinal.{u}} (he : ∀ ξ < δ, e ξ ∈ vonNeumann γ)
  (hi : ∀ ξ < δ, ∀ ξ' < δ, e ξ = e ξ' → ξ = ξ')

lemma II_sub (ζ : Ordinal.{u}) : II γ e ζ ⊆ UU γ := ZFSet.sep_subset

lemma II_mem_V (ζ : Ordinal.{u}) : II γ e ζ ∈ vonNeumann (γ + 3) := by
  have : γ + 3 = (γ + 2) + 1 := by rw [add_assoc]; norm_num
  rw [this, vonNeumann_add_one, ZFSet.mem_powerset]
  exact fun z hz => UU_sub (II_sub ζ hz)

lemma UU_mem_V : UU γ ∈ vonNeumann (γ + 3) := by
  have : γ + 3 = (γ + 2) + 1 := by rw [add_assoc]; norm_num
  rw [this, vonNeumann_add_one, ZFSet.mem_powerset]
  exact UU_sub

lemma aa_mem_V (ζ : Ordinal.{u}) : aa γ e ζ ∈ vonNeumann (γ + 4) := by
  have : γ + 4 = (γ + 3) + 1 := by rw [add_assoc]; norm_num
  rw [this, vonNeumann_add_one, ZFSet.mem_powerset]
  exact ZFSet.sep_subset

lemma mem_aa {η : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ aa γ e η ↔ ∃ ζ < η, y = II γ e ζ := by
  rw [aa, ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨ζ, -, rfl⟩ := h
  exact II_mem_V ζ

include he in
lemma co_mem_UU {ξ : Ordinal.{u}} (h : ξ < δ) : co (e ξ) ∈ UU γ := by
  refine ZFSet.mem_sep.2 ⟨?_, _, rfl⟩
  rw [mem_vonNeumann, co, ZFSet.rank_singleton, ZFSet.rank_singleton]
  have h1 := mem_vonNeumann.1 (he ξ h)
  have h2 : γ + 2 = Order.succ (Order.succ γ) := by
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]
  rw [h2]
  exact Order.succ_lt_succ (Order.succ_lt_succ h1)

include he in
lemma mem_II {ζ : Ordinal.{u}} (hζ : ζ ≤ δ) {t : ZFSet.{u}} :
    t ∈ II γ e ζ ↔ ∃ ξ < ζ, t = co (e ξ) := by
  rw [II, ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨ξ, h, rfl⟩ := h
  exact co_mem_UU he (h.trans_le hζ)

include he hi in
lemma II_le {ζ ζ' : Ordinal.{u}} (h : ζ ≤ δ) (h' : ζ' ≤ δ) :
    II γ e ζ ⊆ II γ e ζ' ↔ ζ ≤ ζ' := by
  constructor
  · intro hs
    by_contra hc
    rw [not_le] at hc
    obtain ⟨ξ, h1, h2⟩ := (mem_II he h').1 (hs ((mem_II he h).2 ⟨ζ', hc, rfl⟩))
    have := hi _ (hc.trans_le h) _ (h1.trans_le h') (co_inj h2)
    exact absurd h1 (by rw [this]; exact lt_irrefl _)
  · intro hs t ht
    obtain ⟨ξ, h1, h2⟩ := (mem_II he h).1 ht
    exact (mem_II he h').2 ⟨ξ, h1.trans_le hs, h2⟩

include he hi in
lemma II_inj {ζ ζ' : Ordinal.{u}} (h : ζ ≤ δ) (h' : ζ' ≤ δ) (hh : II γ e ζ = II γ e ζ') :
    ζ = ζ' :=
  le_antisymm ((II_le he hi h h').1 (hh ▸ fun _ h => h)) ((II_le he hi h' h).1 (hh ▸ fun _ h => h))

lemma MM_inter (ζ : Ordinal.{u}) : II γ e ζ = MM γ e ζ ∩ UU γ := by
  ext t
  rw [ZFSet.mem_inter, MM, ZFSet.mem_union]
  constructor
  · exact fun h => ⟨Or.inl h, II_sub ζ h⟩
  · rintro ⟨h | h, h2⟩
    · exact h
    · obtain ⟨a, -, rfl⟩ := mem_toZFSet_iff.1 h
      exact absurd h2 (ord_notMem_UU a)

lemma MM_sdiff (ζ : Ordinal.{u}) : ζ.toZFSet = MM γ e ζ \ UU γ := by
  ext t
  rw [ZFSet.mem_sdiff, MM, ZFSet.mem_union]
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨a, -, rfl⟩ := mem_toZFSet_iff.1 h
    exact ord_notMem_UU a
  · rintro ⟨h | h, h2⟩
    · exact absurd (II_sub ζ h) h2
    · exact h

lemma split_UU (M U : ZFSet.{u}) : M = (M ∩ U) ∪ (M \ U) := by
  ext t
  rw [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto

lemma lt_iff_sub {M N U : ZFSet.{u}} : (∃ t ∈ M, t ∈ U ∧ t ∉ N) ↔ ¬ (M ∩ U ⊆ N ∩ U) := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩ h
    exact h3 (ZFSet.mem_inter.1 (h (ZFSet.mem_inter.2 ⟨h1, h2⟩))).1
  · intro h
    by_contra hc
    push Not at hc
    refine h fun t ht => ?_
    have := ZFSet.mem_inter.1 ht
    exact ZFSet.mem_inter.2 ⟨hc t this.1 this.2, this.2⟩

include he hi in
lemma good_WW {ζ η : Ordinal.{u}} (h : ζ < η) (hη : η ≤ δ) :
    Good (UU γ) (aa γ e η) (II γ e ζ) (WW γ e ζ) := by
  have hz : ∀ {ξ}, ξ ≤ ζ → ξ ≤ δ := fun h1 => h1.trans (h.le.trans hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J hJ hs
    obtain ⟨ξ, h1, rfl⟩ := mem_aa.1 hJ
    have := (II_le he hi (h1.le.trans hη) (hz le_rfl)).1 hs
    exact ⟨_, mem_WW.2 ⟨ξ, this, rfl⟩, MM_inter ξ⟩
  · intro M hM
    obtain ⟨ξ, h1, rfl⟩ := mem_WW.1 hM
    exact ⟨_, mem_aa.2 ⟨ξ, h1.trans_lt h, rfl⟩, (II_le he hi (hz h1) (hz le_rfl)).2 h1, MM_inter ξ⟩
  · intro M hM z hz1 hz2
    obtain ⟨ξ, h1, rfl⟩ := mem_WW.1 hM
    have h3 : z ∈ ξ.toZFSet := by rw [MM_sdiff (γ := γ) (e := e)]; exact ZFSet.mem_sdiff.2 ⟨hz1, hz2⟩
    obtain ⟨a, h4, rfl⟩ := mem_toZFSet_iff.1 h3
    refine ⟨_, mem_WW.2 ⟨a, h4.le.trans h1, rfl⟩, ?_, MM_sdiff a⟩
    rw [lt_iff_sub, ← MM_inter, ← MM_inter, II_le he hi (hz h1) (hz (h4.le.trans h1)), not_le]
    exact h4
  · intro M hM N hN hl
    obtain ⟨ξ, h1, rfl⟩ := mem_WW.1 hM
    obtain ⟨a, h2, rfl⟩ := mem_WW.1 hN
    rw [lt_iff_sub, ← MM_inter, ← MM_inter, II_le he hi (hz h1) (hz h2), not_le] at hl
    refine ⟨a.toZFSet, ?_, ord_notMem_UU a, MM_sdiff a⟩
    rw [MM, ZFSet.mem_union]
    exact Or.inr (toZFSet_mem_toZFSet_iff.2 hl)

include he hi in
lemma good_uniq {ζ η : Ordinal.{u}} (h : ζ < η) (hη : η ≤ δ) {w : ZFSet.{u}}
    (hw : Good (UU γ) (aa γ e η) (II γ e ζ) w) : w = WW γ e ζ := by
  have hz : ∀ {ξ}, ξ ≤ ζ → ξ ≤ δ := fun h1 => h1.trans (h.le.trans hη)
  obtain ⟨g1, g2, g3, g4⟩ := hw
  have key : ∀ M ∈ w, ∃ ξ ≤ ζ, II γ e ξ = M ∩ UU γ := by
    intro M hM
    obtain ⟨J, h1, h2, h3⟩ := g2 M hM
    obtain ⟨ξ, h4, rfl⟩ := mem_aa.1 h1
    exact ⟨ξ, (II_le he hi (h4.le.trans hη) (hz le_rfl)).1 h2, h3⟩
  have main : ∀ ξ, ξ ≤ ζ → ∀ M ∈ w, II γ e ξ = M ∩ UU γ → M = MM γ e ξ := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro h1 M hM h2
      have h5 : M \ UU γ = ξ.toZFSet := by
        ext z
        rw [ZFSet.mem_sdiff, mem_toZFSet_iff]
        constructor
        · rintro ⟨h3, h4⟩
          obtain ⟨N, hN, h6, h7⟩ := g3 M hM z h3 h4
          obtain ⟨a, ha, h8⟩ := key N hN
          rw [lt_iff_sub, ← h2, ← h8, II_le he hi (hz h1) (hz ha), not_le] at h6
          refine ⟨a, h6, ?_⟩
          rw [h7, ih a h6 ha N hN h8]
          exact MM_sdiff a
        · rintro ⟨a, ha, rfl⟩
          have ha' := ha.le.trans h1
          obtain ⟨N, hN, h8⟩ := g1 (II γ e a) (mem_aa.2 ⟨a, ha'.trans_lt h, rfl⟩)
            ((II_le he hi (hz ha') (hz le_rfl)).2 ha')
          obtain ⟨z, h9, h10, h11⟩ := g4 M hM N hN (by
            rw [lt_iff_sub, ← h2, ← h8, II_le he hi (hz h1) (hz ha'), not_le]; exact ha)
          rw [ih a ha ha' N hN h8, ← MM_sdiff] at h11
          rw [← h11]
          exact ⟨h9, h10⟩
      rw [split_UU M (UU γ), h5, ← h2]
      rfl
  ext M
  rw [mem_WW]
  constructor
  · intro hM
    obtain ⟨ξ, h1, h2⟩ := key M hM
    exact ⟨ξ, h1, main ξ h1 M hM h2⟩
  · rintro ⟨ξ, h1, rfl⟩
    obtain ⟨N, hN, h8⟩ := g1 (II γ e ξ) (mem_aa.2 ⟨ξ, h1.trans_lt h, rfl⟩)
      ((II_le he hi (hz h1) (hz le_rfl)).2 h1)
    rw [← main ξ h1 N hN h8]
    exact hN

include he hi in
lemma collapse {A : ZFSet.{u}} (hA : Admissible A) (hV : vonNeumann (γ + 4) ∈ A) :
    ∀ η, η ≤ δ → η.toZFSet ∈ A ∧ WW γ e η ∈ A := by
  have hV' : ∀ {x}, x ∈ vonNeumann (γ + 4) → x ∈ A := fun h => hA.trans _ hV h
  have h34 : γ + 3 ≤ γ + 4 := by gcongr; norm_num
  have hU : UU γ ∈ A := hV' (vonNeumann_subset_of_le h34 UU_mem_V)
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη
    have ha : aa γ e η ∈ A := hV' (aa_mem_V η)
    obtain ⟨r, hr, h1⟩ := Adm.repl hA goodF [aa γ e η, UU γ] (by simp [ha, hU]) 0 ha (by
      intro x hx
      obtain ⟨ζ, h1, rfl⟩ := mem_aa.1 hx
      exact ⟨_, (ih ζ h1 (h1.le.trans hη)).2, (holds_goodF _ _ _ _).2 (good_WW he hi h1 hη)⟩) (by
      intro x hx y z hy hz
      obtain ⟨ζ, h1, rfl⟩ := mem_aa.1 hx
      rw [good_uniq he hi h1 hη ((holds_goodF _ _ _ _).1 hy),
        good_uniq he hi h1 hη ((holds_goodF _ _ _ _).1 hz)])
    have h2 : ∀ y, y ∈ (ZFSet.sUnion r : ZFSet.{u}) ↔ ∃ ζ < η, y = MM γ e ζ := by
      intro y
      rw [ZFSet.mem_sUnion]
      constructor
      · rintro ⟨w, hw, hy⟩
        obtain ⟨x, hx, hg⟩ := (h1 w).1 hw
        obtain ⟨ζ, h3, rfl⟩ := mem_aa.1 hx
        rw [good_uniq he hi h3 hη ((holds_goodF _ _ _ _).1 hg)] at hy
        obtain ⟨ξ, h4, h5⟩ := mem_WW.1 hy
        exact ⟨ξ, h4.trans_lt h3, h5⟩
      · rintro ⟨ζ, h3, rfl⟩
        exact ⟨WW γ e ζ, (h1 _).2 ⟨_, mem_aa.2 ⟨ζ, h3, rfl⟩,
          (holds_goodF _ _ _ _).2 (good_WW he hi h3 hη)⟩, mem_WW.2 ⟨ζ, le_rfl, rfl⟩⟩
    have hW : (ZFSet.sUnion r : ZFSet.{u}) ∈ A := hA.union _ hr
    obtain ⟨s, hs, h3⟩ := Adm.repl hA (difF 1 0 3) [(ZFSet.sUnion r : ZFSet.{u}), UU γ]
      (by simp [hW, hU]) 0 hW (by
      intro x hx
      exact ⟨x \ UU γ, Adm.sdiff hA (hA.trans _ hW hx) hU, (holds_difF _ _ _ _).2 rfl⟩) (by
      intro x hx y z hy hz
      exact ((holds_difF _ _ _ _).1 hy).trans ((holds_difF _ _ _ _).1 hz).symm)
    have h4 : s = η.toZFSet := by
      ext y
      rw [h3, mem_toZFSet_iff]
      constructor
      · rintro ⟨x, hx, hy⟩
        obtain ⟨ζ, h5, rfl⟩ := (h2 x).1 hx
        exact ⟨ζ, h5, (MM_sdiff ζ).trans ((holds_difF _ _ _ _).1 hy).symm⟩
      · rintro ⟨ζ, h5, rfl⟩
        exact ⟨_, (h2 _).2 ⟨ζ, h5, rfl⟩, (holds_difF _ _ _ _).2 (MM_sdiff ζ)⟩
    rw [h4] at hs
    refine ⟨hs, ?_⟩
    have hI : II γ e η ∈ A := hV' (vonNeumann_subset_of_le h34 (II_mem_V η))
    have hM : MM γ e η ∈ A := Adm.un hA hI hs
    have h5 : WW γ e η = (ZFSet.sUnion r : ZFSet.{u}) ∪ {MM γ e η} := by
      ext y
      rw [mem_WW, ZFSet.mem_union, h2, ZFSet.mem_singleton]
      constructor
      · rintro ⟨ξ, h6, rfl⟩
        rcases h6.lt_or_eq with h6 | rfl
        · exact Or.inl ⟨ξ, h6, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨ξ, h6, rfl⟩ | rfl)
        · exact ⟨ξ, h6.le, rfl⟩
        · exact ⟨η, le_rfl, rfl⟩
    rw [h5]
    exact Adm.un hA hW (Adm.sing hA hM)

lemma exists_enum (x : ZFSet.{u}) (δ : Ordinal.{u}) (h : δ.card ≤ x.card) :
    ∃ e : Ordinal.{u} → ZFSet.{u}, (∀ ξ < δ, e ξ ∈ x) ∧
      ∀ ξ < δ, ∀ ξ' < δ, e ξ = e ξ' → ξ = ξ' := by
  have h1 : #(Set.Iio δ) ≤ #(x : Set ZFSet.{u}) := by
    rw [Cardinal.mk_Iio_ordinal]
    exact (Cardinal.lift_le.2 h).trans ZFSet.cardinalMk_coe_sort.ge
  obtain ⟨f⟩ := h1
  classical
  refine ⟨fun ξ => if h : ξ < δ then (f ⟨ξ, h⟩).1 else ∅, fun ξ hξ => ?_, fun ξ hξ ξ' hξ' hh => ?_⟩
  · simp only [hξ, dif_pos]; exact (f ⟨ξ, hξ⟩).2
  · simp only [hξ, hξ', dif_pos] at hh
    exact congrArg Subtype.val (f.injective (Subtype.ext hh))

lemma lower {γ α : Ordinal.{u}} (h : IsHeight (γ + 4) α) :
    (Order.succ (vonNeumann γ).card).ord ≤ α := by
  obtain ⟨A, hA, hh, hV⟩ := h
  by_contra hc
  rw [not_le, lt_ord, Order.lt_succ_iff] at hc
  obtain ⟨e, he, hi⟩ := exists_enum _ _ hc
  exact lt_irrefl α ((hh α).1 (collapse he hi hA hV α le_rfl).1)

end collapse

section H

/-- The sets that belong to a transitive set of size less than `θ`. -/
def H (θ : Cardinal.{u}) : Set ZFSet.{u} :=
  {x | ∃ t : ZFSet.{u}, t.IsTransitive ∧ x ∈ t ∧ t.card < θ}

lemma czlt {a : ZFSet.{u}} {κ : Cardinal.{u}} :
    #(a : Set ZFSet.{u}) < lift.{u + 1} κ ↔ a.card < κ := by
  rw [show #(a : Set ZFSet.{u}) = lift.{u + 1} a.card from ZFSet.cardinalMk_coe_sort,
    Cardinal.lift_lt]

lemma card_iUnion_lt {ι : Type (u + 1)} [Small.{u} ι] {c : Cardinal.{u}} (hc : c.IsRegular)
    (f : ι → ZFSet.{u}) (hι : #ι < lift.{u + 1} c) (hf : ∀ i, (f i).card < c) :
    (⋃ i, f i : ZFSet.{u}).card < c := by
  rw [← czlt, ZFSet.coe_iUnion]
  exact mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hc.lift hι fun i => czlt.2 (hf i))

variable {θ : Cardinal.{u}}

lemma mem_H_of (hθ : θ.IsRegular) {a : ZFSet.{u}} (h : ∀ y ∈ a, y ∈ H θ) (hc : a.card < θ) :
    a ∈ H θ := by
  have h : ∀ y : (a : Set ZFSet.{u}), ∃ t : ZFSet.{u}, t.IsTransitive ∧ y.1 ∈ t ∧ t.card < θ :=
    fun y => h y.1 y.2
  choose t h1 h2 h3 using h
  have : Small.{u} (a : Set ZFSet.{u}) := ZFSet.small_coe a
  refine ⟨insert a (ZFSet.iUnion t), ?_, ZFSet.mem_insert _ _, ?_⟩
  · intro y hy z hz
    rw [ZFSet.mem_insert_iff] at hy ⊢
    right
    rw [ZFSet.mem_iUnion]
    rcases hy with rfl | hy
    · exact ⟨⟨z, hz⟩, h2 ⟨z, hz⟩⟩
    · obtain ⟨w, hw⟩ := ZFSet.mem_iUnion.1 hy
      exact ⟨w, h1 w y hw hz⟩
  · refine ZFSet.card_insert_le.trans_lt (add_lt_of_lt hθ.1 ?_ (one_lt_aleph0.trans_le hθ.1))
    exact card_iUnion_lt hθ t (czlt.2 hc) h3

lemma H_trans {x y : ZFSet.{u}} (hx : x ∈ H θ) (hy : y ∈ x) : y ∈ H θ := by
  obtain ⟨t, h1, h2, h3⟩ := hx
  exact ⟨t, h1, h1 _ h2 hy, h3⟩

lemma H_card {x : ZFSet.{u}} (hx : x ∈ H θ) : x.card < θ := by
  obtain ⟨t, h1, h2, h3⟩ := hx
  exact (ZFSet.card_mono (h1 _ h2)).trans_lt h3

lemma tr_mem_H (hθ : θ.IsRegular) {t : ZFSet.{u}} (ht : t.IsTransitive) (hc : t.card < θ) :
    t ∈ H θ := mem_H_of hθ (fun y hy => ⟨t, ht, hy, hc⟩) hc

lemma ord_mem_H (hθ : θ.IsRegular) {o : Ordinal.{u}} (ho : o < θ.ord) : o.toZFSet ∈ H θ :=
  tr_mem_H hθ (isOrdinal_toZFSet _).isTransitive (by rw [card_toZFSet, ← lt_ord]; exact ho)

lemma lt_of_ord_mem_H {o : Ordinal.{u}} (h : o.toZFSet ∈ H θ) : o < θ.ord := by
  rw [lt_ord, ← card_toZFSet]; exact H_card h

lemma pair_mem_H (hθ : θ.IsRegular) {x y : ZFSet.{u}} (hx : x ∈ H θ) (hy : y ∈ H θ) :
    ({x, y} : ZFSet.{u}) ∈ H θ := by
  refine mem_H_of hθ (fun z hz => ?_) ?_
  · rcases ZFSet.mem_pair.1 hz with rfl | rfl <;> assumption
  · refine ZFSet.card_insert_le.trans_lt ?_
    rw [ZFSet.card_singleton]
    exact (add_lt_aleph0 one_lt_aleph0 one_lt_aleph0).trans_le hθ.1

lemma sUnion_mem_H (hθ : θ.IsRegular) {x : ZFSet.{u}} (hx : x ∈ H θ) :
    (ZFSet.sUnion x : ZFSet.{u}) ∈ H θ := by
  obtain ⟨t, h1, h2, h3⟩ := hx
  have : ∀ y ∈ (ZFSet.sUnion x : ZFSet.{u}), y ∈ t := by
    intro y hy
    obtain ⟨z, hz, hy⟩ := ZFSet.mem_sUnion.1 hy
    exact h1 _ (h1 _ h2 hz) hy
  exact mem_H_of hθ (fun y hy => ⟨t, h1, this y hy, h3⟩) ((ZFSet.card_mono this).trans_lt h3)

lemma sep_mem_H (hθ : θ.IsRegular) {x : ZFSet.{u}} (p : ZFSet.{u} → Prop) (hx : x ∈ H θ) :
    ZFSet.sep p x ∈ H θ :=
  mem_H_of hθ (fun _ hy => H_trans hx (ZFSet.sep_subset hy))
    ((ZFSet.card_mono ZFSet.sep_subset).trans_lt (H_card hx))

end H

section hull

lemma exists_en (x : ZFSet.{u}) : ∃ g : ZFSet.{u} → ZFSet.{u},
    (∀ y ∈ x, ∃ ξ < x.card.ord, g ξ.toZFSet = y) ∧ ∀ t, g t ∈ x ∨ g t = ∅ := by
  have h1 : #(Set.Iio x.card.ord) = #(x : Set ZFSet.{u}) := by
    rw [Cardinal.mk_Iio_ordinal, card_ord]
    exact ZFSet.cardinalMk_coe_sort.symm
  obtain ⟨f⟩ := Cardinal.eq.1 h1
  classical
  refine ⟨fun t => if h : t.rank < x.card.ord then (f ⟨t.rank, Set.mem_Iio.2 h⟩).1 else ∅, fun y hy => ?_,
    fun t => ?_⟩
  · refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
    have h2 : (f.symm ⟨y, hy⟩).1.toZFSet.rank = (f.symm ⟨y, hy⟩).1 := rank_toZFSet _
    have h3 : (f.symm ⟨y, hy⟩).1.toZFSet.rank < x.card.ord := by rw [h2]; exact (f.symm ⟨y, hy⟩).2
    beta_reduce
    rw [dif_pos h3]
    have h4 : (⟨(f.symm ⟨y, hy⟩).1.toZFSet.rank, h3⟩ : Set.Iio x.card.ord) = f.symm ⟨y, hy⟩ :=
      Subtype.ext h2
    rw [h4, Equiv.apply_symm_apply]
  · by_cases h : t.rank < x.card.ord
    · left; simp only [h, dif_pos]; exact (f ⟨t.rank, h⟩).2
    · right; simp only [h, dif_neg, not_false_eq_true]

noncomputable def en (x : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} := (exists_en x).choose

deriving instance Countable for Fm

/-- The operations under which the hulls are closed. -/
inductive Op : Type
  | sep (p : Fm) | coll (p : Fm) | pair | sUn | crd | enu | vb

deriving instance Countable for Op

open Classical in
noncomputable def F (θ : Cardinal.{u}) (β : Ordinal.{u}) : Op → List ZFSet.{u} → ZFSet.{u}
  | .sep p, l => ZFSet.sep (fun x => holds p (x :: l.tail)) (get l 0)
  | .coll p, l =>
    if h : ∃ b ∈ H θ, ∀ x ∈ get l 0, ∃ y ∈ b, holds p (x :: y :: l.tail) then h.choose else ∅
  | .pair, l => {get l 0, get l 1}
  | .sUn, l => ZFSet.sUnion (get l 0)
  | .crd, l => (get l 0).card.ord.toZFSet
  | .enu, l => en (get l 0) (get l 1)
  | .vb, _ => vonNeumann β

/-- The closure of `X` under the operations. -/
inductive Hull (G : Op → List ZFSet.{u} → ZFSet.{u}) (X : Set ZFSet.{u}) : ZFSet.{u} → Prop
  | base (x : ZFSet.{u}) : x ∈ X → Hull G X x
  | app (c : Op) (l : List ZFSet.{u}) : (∀ y ∈ l, Hull G X y) → Hull G X (G c l)

def LL : FirstOrder.Language.{0, 0} := ⟨fun _ => Op, fun _ => Empty⟩

lemma card_hull (G : Op → List ZFSet.{u} → ZFSet.{u}) (X : Set ZFSet.{u}) :
    #{x | Hull G X x} ≤ max ℵ₀ (#X + ℵ₀) := by
  let _ : LL.Structure ZFSet.{u} :=
    { funMap := fun {n} (f : Op) v => G f (List.ofFn v), RelMap := fun r => Empty.elim r }
  have h1 : {x | Hull G X x} ⊆ (FirstOrder.Language.Substructure.closure LL X : Set ZFSet.{u}) := by
    intro x hx
    induction hx with
    | base x h => exact FirstOrder.Language.Substructure.subset_closure h
    | app c l _ ih =>
      have := (FirstOrder.Language.Substructure.closure LL X).fun_mem
        (n := l.length) (c : LL.Functions l.length) l.get (fun i => ih _ (l.get_mem i))
      have h2 : FirstOrder.Language.Structure.funMap (L := LL) (c : LL.Functions l.length) l.get
          = G c l := by
        change G c (List.ofFn l.get) = _
        rw [List.ofFn_get]
      rwa [h2] at this
  refine (mk_le_mk_of_subset h1).trans ?_
  have h2 := FirstOrder.Language.Substructure.lift_card_closure_le (L := LL) (s := X)
  have h3 : #(Σ i, LL.Functions i) ≤ ℵ₀ := by
    have : Countable (Σ i, LL.Functions i) :=
      inferInstanceAs (Countable (Σ _ : ℕ, Op))
    exact mk_le_aleph0
  rw [Cardinal.lift_uzero, Cardinal.lift_uzero] at h2
  refine h2.trans (max_le_max le_rfl (add_le_add le_rfl ?_))
  exact (Cardinal.lift_le.2 h3).trans (by rw [lift_aleph0])

lemma hull_mono (G : Op → List ZFSet.{u} → ZFSet.{u}) {X Y : Set ZFSet.{u}} (h : X ⊆ Y)
    {x : ZFSet.{u}} (hx : Hull G X x) : Hull G Y x := by
  induction hx with
  | base x hx => exact .base x (h hx)
  | app c l _ ih => exact .app c l ih

/-- The hull of an ordinal. -/
def hl (θ : Cardinal.{u}) (β o : Ordinal.{u}) : Set ZFSet.{u} :=
  {x | Hull (F θ β) (toZFSet '' Set.Iio o) x}

variable {θ : Cardinal.{u}} {β : Ordinal.{u}}

lemma hl_mono {o o' : Ordinal.{u}} (h : o ≤ o') : hl θ β o ⊆ hl θ β o' :=
  fun _ hx => hull_mono _ (Set.image_mono (Set.Iio_subset_Iio h)) hx

lemma hl_card (o : Ordinal.{u}) :
    #(hl θ β o) ≤ lift.{u + 1} (max ℵ₀ (o.card + ℵ₀)) := by
  refine (card_hull _ _).trans ?_
  rw [Cardinal.lift_max, Cardinal.lift_add, lift_aleph0, ← Cardinal.mk_Iio_ordinal]
  exact max_le_max le_rfl (add_le_add mk_image_le le_rfl)

lemma hl_small (o : Ordinal.{u}) : Small.{u} (hl θ β o) := by
  obtain ⟨c, -, hc⟩ := Cardinal.lt_lift_iff.1
    ((hl_card (θ := θ) (β := β) o).trans_lt (Cardinal.lift_lt.2 (Order.lt_succ _)))
  rw [← Cardinal.mk_out c, ← mk_uLift] at hc
  obtain ⟨f⟩ := Cardinal.eq.1 hc
  exact ⟨c.out, ⟨f.symm.trans Equiv.ulift⟩⟩

lemma hl_lt (hu : ℵ₀ < θ) {o : Ordinal.{u}} (ho : o < θ.ord) :
    #(hl θ β o) < lift.{u + 1} θ :=
  (hl_card o).trans_lt (Cardinal.lift_lt.2
    (max_lt hu (add_lt_of_lt hu.le (lt_ord.1 ho) hu)))

lemma get_mem {S : Set ZFSet.{u}} (h0 : ∅ ∈ S) {l : List ZFSet.{u}} (hl : ∀ y ∈ l, y ∈ S) (i : ℕ) :
    get l i ∈ S := by
  change l.getD i ∅ ∈ S
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | a
  · exact h0
  · exact hl a (List.mem_of_getElem? h)

lemma F_mem_H (hθ : θ.IsRegular) (hβ : (vonNeumann β).card < θ) (c : Op) (l : List ZFSet.{u})
    (hl : ∀ y ∈ l, y ∈ H θ) : F θ β c l ∈ H θ := by
  have h0 : (∅ : ZFSet.{u}) ∈ H θ := by
    have := ord_mem_H hθ (o := 0) (by rw [lt_ord, card_zero]; exact hθ.pos)
    rwa [toZFSet_zero] at this
  have hg := get_mem h0 hl
  cases c with
  | sep p => simp only [F]; exact sep_mem_H hθ _ (hg 0)
  | coll p =>
    simp only [F]
    split_ifs with h
    · exact h.choose_spec.1
    · exact h0
  | pair => exact pair_mem_H hθ (hg 0) (hg 1)
  | sUn => exact sUnion_mem_H hθ (hg 0)
  | crd => exact ord_mem_H hθ (ord_lt_ord.2 (H_card (hg 0)))
  | enu =>
    rcases (exists_en (get l 0)).choose_spec.2 (get l 1) with h | h
    · exact H_trans (hg 0) h
    · change en (get l 0) (get l 1) ∈ H θ
      rw [en, h]; exact h0
  | vb => exact tr_mem_H hθ (isTransitive_vonNeumann β) hβ

lemma hl_sub_H (hθ : θ.IsRegular) (hβ : (vonNeumann β).card < θ) {o : Ordinal.{u}}
    (ho : o ≤ θ.ord) : hl θ β o ⊆ H θ := by
  intro x hx
  induction hx with
  | base x h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ord_mem_H hθ (lt_of_lt_of_le ha ho)
  | app c l _ ih => exact F_mem_H hθ hβ c l ih

/-- The hull of `o` has no ordinals above `o`. -/
def Clo (θ : Cardinal.{u}) (β o : Ordinal.{u}) : Prop :=
  ∀ a : Ordinal.{u}, a.toZFSet ∈ hl θ β o → a < o

lemma height_of_clo (hθ : θ.IsRegular) (hβ : (vonNeumann β).card < θ) {o : Ordinal.{u}}
    (ho : o ≤ θ.ord) (hc : Clo θ β o) : IsHeight β o := by
  have hsm := hl_small (θ := θ) (β := β) o
  set A : ZFSet.{u} := ZFSet.range (fun x : hl θ β o => x.1) with hA
  have hm : ∀ x, x ∈ A ↔ x ∈ hl θ β o := by
    intro x
    rw [hA, ZFSet.mem_range]
    exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have hF : ∀ c l, (∀ y ∈ l, y ∈ hl θ β o) → F θ β c l ∈ hl θ β o := fun c l h => .app c l h
  have htr : ∀ x ∈ hl θ β o, ∀ y ∈ x, y ∈ hl θ β o := by
    intro x hx y hy
    obtain ⟨ξ, h1, h2⟩ := (exists_en x).choose_spec.1 y hy
    have h3 : x.card.ord < o := hc _ (hF .crd [x] (by simpa using hx))
    have h4 : ξ.toZFSet ∈ hl θ β o := .base _ ⟨ξ, h1.trans h3, rfl⟩
    have h5 := hF .enu [x, ξ.toZFSet] (by simp [hx, h4])
    rw [← h2]
    exact h5
  refine ⟨A, ⟨⟨_, (hm _).2 (hF .vb [] (by simp))⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, (hm _).2 (hF .vb [] (by simp))⟩
  · intro x hx y hy
    exact (hm _).2 (htr x ((hm _).1 hx) y hy)
  · intro x hx y hy
    exact (hm _).2 (hF .pair [x, y] (by simp [(hm _).1 hx, (hm _).1 hy]))
  · intro x hx
    exact (hm _).2 (hF .sUn [x] (by simpa using (hm _).1 hx))
  · intro p l hll a ha
    refine ⟨_, (hm _).2 (hF (.sep p) (a :: l) ?_), fun x => ?_⟩
    swap
    · change x ∈ ZFSet.sep (fun x => holds p (x :: l)) a ↔ _
      exact ZFSet.mem_sep
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (hm _).1 ha
    · exact (hm _).1 (hll y hy)
  · intro p l hll a ha h
    have hal : ∀ y ∈ a :: l, y ∈ hl θ β o := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hm _).1 ha
      · exact (hm _).1 (hll y hy)
    have h1 : ∀ x : (a : Set ZFSet.{u}), ∃ y ∈ A, holds p (x.1 :: y :: l) := fun x => h x.1 x.2
    choose f hf1 hf2 using h1
    have : Small.{u} (a : Set ZFSet.{u}) := ZFSet.small_coe a
    have haH := hl_sub_H hθ hβ ho ((hm _).1 ha)
    have hb : ZFSet.range f ∈ H θ := by
      refine mem_H_of hθ (fun y hy => ?_) ?_
      · obtain ⟨x, rfl⟩ := ZFSet.mem_range.1 hy
        exact hl_sub_H hθ hβ ho ((hm _).1 (hf1 x))
      · rw [← czlt, ZFSet.coe_range]
        exact mk_range_le.trans_lt (czlt.2 (H_card haH))
    have hex : ∃ b ∈ H θ, ∀ x ∈ get (a :: l) 0, ∃ y ∈ b, holds p (x :: y :: (a :: l).tail) :=
      ⟨_, hb, fun x hx => ⟨f ⟨x, hx⟩, ZFSet.mem_range.2 ⟨_, rfl⟩, hf2 ⟨x, hx⟩⟩⟩
    refine ⟨_, (hm _).2 (hF (.coll p) (a :: l) hal), ?_⟩
    simp only [F]
    rw [dif_pos hex]
    exact hex.choose_spec.2
  · intro a
    rw [hm]
    exact ⟨hc a, fun h => .base _ ⟨a, h, rfl⟩⟩

lemma clo_top (hθ : θ.IsRegular) (hβ : (vonNeumann β).card < θ) : Clo θ β θ.ord :=
  fun _ ha => lt_of_ord_mem_H (hl_sub_H hθ hβ le_rfl ha)

lemma hl_union {T : Set Ordinal.{u}} {e : Ordinal.{u}} (hne : T.Nonempty)
    (h : ∀ a < e, ∃ b ∈ T, a < b) {x : ZFSet.{u}} (hx : x ∈ hl θ β e) :
    ∃ b ∈ T, x ∈ hl θ β b := by
  induction hx with
  | base x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := h a ha
    exact ⟨b, hb, .base _ ⟨a, hab, rfl⟩⟩
  | app c l _ ih =>
    have : ∃ b ∈ T, ∀ y ∈ l, y ∈ hl θ β b := by
      clear * - ih hne
      induction l with
      | nil => exact ⟨_, hne.some_mem, by simp⟩
      | cons a l ihl =>
        obtain ⟨b, hb, h1⟩ := ihl fun y hy => ih y (List.mem_cons_of_mem _ hy)
        obtain ⟨b', hb', h2⟩ := ih a List.mem_cons_self
        rcases le_total b b' with hh | hh
        · refine ⟨b', hb', fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact h2
          · exact hl_mono hh (h1 y hy)
        · refine ⟨b, hb, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hl_mono hh h2
          · exact h1 y hy
    obtain ⟨b, hb, h1⟩ := this
    exact ⟨b, hb, .app c l h1⟩

lemma next (hθ : θ.IsRegular) (hu : ℵ₀ < θ) (hβ : (vonNeumann β).card < θ) (o : Ordinal.{u})
    (ho : o < θ.ord) : ∃ b < θ.ord, o < b ∧ ∀ a : Ordinal.{u}, a.toZFSet ∈ hl θ β o → a < b := by
  let T : Set Ordinal.{u} := {a | a.toZFSet ∈ hl θ β o}
  have hT : ∀ a ∈ T, a < θ.ord := fun a ha => lt_of_ord_mem_H (hl_sub_H hθ hβ ho.le ha)
  have hc : #T < (Ordinal.lift.{u + 1} θ.ord).cof := by
    rw [← lift_cof, hθ.cof_ord]
    refine lt_of_le_of_lt ?_ (hl_lt (β := β) hu ho)
    exact mk_le_of_injective (f := fun a : T => (⟨a.1.toZFSet, a.2⟩ : hl θ β o))
      fun a b h => Subtype.ext (toZFSet_injective (congrArg Subtype.val h))
  have h1 := sSup_lt_of_lt_cof hc hT
  have hs := isSuccLimit_ord hθ.1
  refine ⟨max (sSup T) o + 1, hs.add_one_lt (max_lt h1 ho),
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _), fun a ha => ?_⟩
  refine lt_of_le_of_lt ((le_csSup ⟨θ.ord, fun b hb => (hT b hb).le⟩ ha).trans (le_max_left _ _))
    (lt_add_one _)

lemma club (hθ : θ.IsRegular) (hu : ℵ₀ < θ) (hβ : (vonNeumann β).card < θ) :
    ClubIn θ.ord {o | o < θ.ord ∧ Clo θ β o} := by
  refine ⟨fun a ha => ha.1, fun a ha => ?_, fun e he h0 h => ⟨he, fun a ha => ?_⟩⟩
  · choose! f h1 h2 h3 using next hθ hu hβ
    let s : ℕ → Ordinal.{u} := fun n => f^[n] a
    have hs : ∀ n, s n < θ.ord := by
      intro n
      induction n with
      | zero => exact ha
      | succ n ih => simp only [s, Function.iterate_succ', Function.comp]; exact h1 _ ih
    have hs1 : ∀ n, s (n + 1) = f (s n) := fun n => by
      simp only [s, Function.iterate_succ', Function.comp]
    have hb : BddAbove (Set.range s) := ⟨θ.ord, by rintro _ ⟨n, rfl⟩; exact (hs n).le⟩
    have hle : ∀ n, s n < ⨆ n, s n := fun n =>
      (h2 _ (hs n)).trans_le ((hs1 n).ge.trans (le_ciSup hb (n + 1)))
    refine ⟨⨆ n, s n, ⟨?_, ?_⟩, hle 0⟩
    · refine lift_iSup_lt_of_lt_cof ?_ hs
      rw [← lift_cof, hθ.cof_ord]
      simpa using hu
    · intro c hc
      obtain ⟨b, ⟨n, rfl⟩, hb'⟩ := hl_union (T := Set.range s) (Set.range_nonempty s) (fun d hd => by
        obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hd
        exact ⟨_, ⟨n, rfl⟩, hn⟩) hc
      exact (h3 _ (hs n) c hb').trans ((hs1 n).symm ▸ hle (n + 1))
  · obtain ⟨b0, hb0, -, h2⟩ := h 0 (lt_of_le_of_ne (by simp) h0.symm)
    obtain ⟨b, hb, h3⟩ := hl_union (T := {b | (b < θ.ord ∧ Clo θ β b) ∧ b < e}) ⟨b0, hb0, h2⟩
      (fun d hd => by
        obtain ⟨b, h4, h5, h6⟩ := h d hd
        exact ⟨b, ⟨h4, h6⟩, h5⟩) ha
    exact (hb.1.2 a h3).trans hb.2

lemma upper (hθ : θ.IsRegular) (hu : ℵ₀ < θ) (hβ : (vonNeumann β).card < θ) :
    IsHeight β θ.ord ∧ ∃ C, ClubIn θ.ord C ∧ ∀ α ∈ C, IsHeight β α :=
  ⟨height_of_clo hθ hβ le_rfl (clo_top hθ hβ), _, club hθ hu hβ,
    fun _ hα => height_of_clo hθ hβ hα.1.le hα.2⟩

end hull

lemma crit {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hc : (vonNeumann κ.ord).card = κ) :
    ∃ C, ClubIn (Order.succ κ).ord C ∧ ∀ α ∈ C, IsHeight κ.ord α :=
  (upper (isRegular_succ hκ) (hκ.trans_lt (Order.lt_succ κ))
    (by rw [hc]; exact Order.lt_succ κ)).2

lemma crit' {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {α : Ordinal.{u}} (hα : α < (Order.succ κ).ord)
    (h : IsHeight κ.ord α) : (vonNeumann κ.ord).card = κ := by
  have hl := isSuccLimit_ord hκ
  apply le_antisymm
  · rw [card_vonNeumann, preBeth_limit hl.isSuccPrelimit]
    refine ciSup_le' ?_
    rintro ⟨γ, hγ⟩
    have h4 : γ + 4 < κ.ord := by
      have h1 := hl.add_one_lt (hl.add_one_lt (hl.add_one_lt (hl.add_one_lt hγ)))
      have h2 : γ + 4 = γ + 1 + 1 + 1 + 1 := by simp only [add_assoc]; norm_num
      rwa [h2]
    obtain ⟨A, hA, hh, hV⟩ := h
    have h5 := (lower ⟨A, hA, hh, hA.trans _ hV (vonNeumann_mem_of_lt h4)⟩).trans_lt hα
    rw [ord_lt_ord, Order.succ_lt_succ_iff, card_vonNeumann] at h5
    exact h5.le
  · have := card_le_card_vonNeumann κ.ord
    rwa [card_ord] at this

theorem mainT :
    (∀ γ α : Ordinal.{u}, IsHeight (γ + 4) α → (Order.succ (vonNeumann γ).card).ord ≤ α) ∧
    (∀ (β : Ordinal.{u}) (θ : Cardinal.{u}), θ.IsRegular → ℵ₀ < θ → (vonNeumann β).card < θ →
      IsHeight β θ.ord ∧ ∃ C, ClubIn θ.ord C ∧ ∀ α ∈ C, IsHeight β α) ∧
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
      ((∃ α < (Order.succ κ).ord, IsHeight κ.ord α) ↔ (vonNeumann κ.ord).card = κ)) ∧
    (∀ κ : Cardinal.{u}, κ.IsInaccessible →
      ∃ C, ClubIn (Order.succ κ).ord C ∧ ∀ α ∈ C, IsHeight κ.ord α) := by
  refine ⟨fun γ α h => lower h, fun β θ h1 h2 h3 => upper h1 h2 h3, fun κ hκ => ⟨?_, fun h => ?_⟩,
    fun κ hκ => crit hκ.aleph0_lt.le (by rw [card_vonNeumann, hκ.preBeth_ord])⟩
  · rintro ⟨α, hα, h⟩
    exact crit' hκ hα h
  · obtain ⟨C, hC, h1⟩ := crit hκ h
    obtain ⟨b, hb, -⟩ := hC.2.1 0 (by
      rw [lt_ord, card_zero]
      exact (aleph0_pos.trans_le hκ).trans (Order.lt_succ κ))
    exact ⟨b, hC.1 b hb, h1 b hb⟩

end Mo235425

theorem OMA.solution : type_of% @OMA.S_mo_235425.main :=
  Mo235425.mainT
