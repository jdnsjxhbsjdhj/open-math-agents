import OMAStatements.S_mo_492388
import Mathlib

/-! Reduction to the countable-finite intersection game when a cofinal Kurepa family fails. -/

-- Credit: @bigdegenenergy
-- The countable-set game and coherent-rank construction follow Clontz and Dow.
open Set OMA.S_mo_492388

namespace OMA.R_mo_492388_R1

private abbrev Goal := type_of% @OMA.S_mo_492388.main

variable {X : Type}

private abbrev Entry (X : Type) := Set X × (X → ℕ)

private def Small (p : Entry X) : Prop :=
  ∀ n : ℕ, {x | x ∈ p.1 ∧ p.2 x ≤ n}.Finite

private def Agrees (p q : Entry X) : Prop :=
  {x | x ∈ p.1 ∧ x ∈ q.1 ∧ p.2 x ≠ q.2 x}.Finite

/-- A cofinal Kurepa family of countable sets. -/
private def TraceFamily (K : Set (Set X)) : Prop :=
  (∀ A ∈ K, Set.Countable A) ∧
  (∀ A : Set X, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
  ∀ A : Set X, A.Countable → ((fun B => A ∩ B) '' K).Countable

private def Numbered (X : Type) : Prop :=
  ∃ f : Set X → X → ℕ,
    (∀ A, Set.Countable A → Small (A, f A)) ∧
    ∀ A B, Set.Countable A → Set.Countable B → Agrees (A, f A) (B, f B)


/-- The countable-finite intersection game with access to two moves. -/
private def Deletion (X : Type) : Prop :=
  ∃ F : ℕ → Set X → Set X → Finset X,
    ∀ A : ℕ → Set X, (∀ n, (A n).Countable) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

theorem deletion_of_numbered {X : Type} (h : Numbered X) : Deletion X := by
  classical
  obtain ⟨f, hs, ha⟩ := h
  let F (n : ℕ) (A B : Set X) : Finset X :=
    if hA : A.Countable then
      if hB : B.Countable then ((hs A hA n).union (ha A B hA hB)).toFinset else ∅
    else ∅
  refine ⟨F, ?_⟩
  intro A hA x hx
  by_cases h : ∃ n, f (A n) x ≠ f (A (n + 1)) x
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    simpa only [F, dif_pos (hA n), dif_pos (hA (n + 1)), Finite.mem_toFinset]
      using (show x ∈ {y | y ∈ A n ∧ f (A n) y ≤ n} ∪
        {y | y ∈ A n ∧ y ∈ A (n + 1) ∧ f (A n) y ≠ f (A (n + 1)) y} from
        Or.inr ⟨hx n, hx (n + 1), hn⟩)
  · have he (n : ℕ) : f (A n) x = f (A 0) x := by
      induction n with
      | zero => rfl
      | succ n ih => exact (not_ne_iff.mp fun hh => h ⟨n, hh⟩).symm.trans ih
    let n := f (A 0) x
    refine ⟨n, ?_⟩
    simpa only [F, dif_pos (hA n), dif_pos (hA (n + 1)), Finite.mem_toFinset]
      using (show x ∈ {y | y ∈ A n ∧ f (A n) y ≤ n} ∪
        {y | y ∈ A n ∧ y ∈ A (n + 1) ∧ f (A n) y ≠ f (A (n + 1)) y} from
        Or.inl ⟨hx n, (he n).le⟩)



private def CoverWin {Y C : Type} (cover : C → Set (Set Y)) : Prop :=
  ∃ (first : C → Finset (Set Y)) (later : ℕ → C → C → Finset (Set Y)),
    (∀ U, ∀ V ∈ first U, V ∈ cover U) ∧
    (∀ n U W, ∀ V ∈ later n U W, V ∈ cover W) ∧
    ∀ play : ℕ → C, ∀ x : Y,
      (∃ V ∈ first (play 0), x ∈ V) ∨
        ∃ n : ℕ, ∃ V ∈ later n (play n) (play (n + 1)), x ∈ V

/-- A base choice leaves countably many points for the intersection game. -/
theorem coverWin_of_deletion {X Y C : Type} (point : X → Y) (cover : C → Set (Set Y))
    (full : ∀ U y, ∃ V ∈ cover U, y ∈ V)
    (base : ∀ U, ∃ V ∈ cover U, (point ⁻¹' Vᶜ).Countable ∧ (range point)ᶜ ⊆ V)
    (h : Deletion X) : CoverWin cover := by
  classical
  obtain ⟨F, hF⟩ := h
  choose V hVU hVc hVr using base
  choose W hWU hWx using full
  refine ⟨fun U => {V U}, fun n U T => insert (V T)
    ((F n (point ⁻¹' (V U)ᶜ) (point ⁻¹' (V T)ᶜ)).image (W T ∘ point)), ?_, ?_, ?_⟩
  · intro U Z hZ
    rw [Finset.mem_singleton.mp hZ]
    exact hVU U
  · intro n U T Z hZ
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact hVU T
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hZ
      exact hWU T _
  · intro play y
    by_cases h : ∀ n, y ∈ (V (play n))ᶜ
    · have hy : y ∈ range point := by
        by_contra hn
        exact h 0 (hVr _ hn)
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨n, hn⟩ := hF (fun n => point ⁻¹' (V (play n))ᶜ) (fun n => hVc _) x h
      exact Or.inr ⟨n, W (play (n + 1)) (point x),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn), hWx _ _⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      have hx : y ∈ V (play n) := by simpa using hn
      cases n with
      | zero => exact Or.inl ⟨_, Finset.mem_singleton_self _, hx⟩
      | succ n => exact Or.inr ⟨n, _, Finset.mem_insert_self _ _, hx⟩

/-- A test cover lets each finite reply hit only finitely many points of the input set. -/
theorem deletion_of_coverWin {X Y C : Type} (point : X → Y) (cover : C → Set (Set Y))
    (test : (A : Set X) → A.Countable → C)
    (small : ∀ A hA V, V ∈ cover (test A hA) → (A ∩ point ⁻¹' V).Finite)
    (h : CoverWin cover) : Deletion X := by
  classical
  obtain ⟨first, later, hfirst, hlater, win⟩ := h
  let select (A : Set X) (hA : A.Countable) (S : Finset (Set Y))
      (hS : ∀ V ∈ S, V ∈ cover (test A hA)) : Finset X :=
    ((S.finite_toSet.biUnion fun V hV => small A hA V (hS V hV))).toFinset
  have hit (A : Set X) (hA : A.Countable) (S : Finset (Set Y))
      (hS : ∀ V ∈ S, V ∈ cover (test A hA)) (x : X)
      (hx : x ∈ A) (V : Set Y) (hV : V ∈ S) (hxV : point x ∈ V) :
      x ∈ select A hA S hS := by
    simp only [select, Finite.mem_toFinset]
    exact mem_iUnion₂.mpr ⟨V, hV, hx, hxV⟩
  let F (n : ℕ) (A B : Set X) : Finset X :=
    if hA : A.Countable then
      if hB : B.Countable then
        select A hA (first (test A hA)) (hfirst _) ∪
        select B hB (later n (test A hA) (test B hB)) (hlater _ _ _)
      else ∅
    else ∅
  refine ⟨F, ?_⟩
  intro A hA x hx
  rcases win (fun n => test (A n) (hA n)) (point x) with ⟨V, hV, hxV⟩ | ⟨n, V, hV, hxV⟩
  · refine ⟨0, ?_⟩
    simp only [F, dif_pos (hA 0), dif_pos (hA (0 + 1)), Finset.mem_union]
    exact Or.inl (hit _ (hA 0) _ (hfirst _) _ (hx 0) V hV hxV)
  · refine ⟨n, ?_⟩
    simp only [F, dif_pos (hA n), dif_pos (hA (n + 1)), Finset.mem_union]
    exact Or.inr (hit _ (hA (n + 1)) _ (hlater _ _ _) _ (hx (n + 1)) V hV hxV)

private def CocountableOn (X : Type) :=
  {U : Set (Set X) // (∀ V ∈ U, V = ∅ ∨ Vᶜ.Countable) ∧ ⋃₀ U = univ}

theorem cocountable_of_deletion {X : Type} [Nonempty X] (h : Deletion X) :
    CoverWin (fun U : CocountableOn X => U.val) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have full (U : CocountableOn X) (x : X) : ∃ V ∈ U.val, x ∈ V := by
    have : x ∈ ⋃₀ U.val := by rw [U.property.2]; exact mem_univ _
    exact mem_sUnion.mp this
  apply coverWin_of_deletion id Subtype.val full _ h
  intro U
  obtain ⟨V, hVU, hV0⟩ := full U x₀
  have hc := (U.property.1 V hVU).resolve_left (fun h =>
    (show x₀ ∉ (∅ : Set X) from notMem_empty _) (h ▸ hV0))
  refine ⟨V, hVU, hc, ?_⟩
  simp

private def canonicalCover {X : Type} (A : Set X) (hA : A.Countable) : CocountableOn X := by
  refine ⟨{V | ∃ s : Finset X, V = Aᶜ ∪ (s : Set X)}, ?_, ?_⟩
  · rintro V ⟨s, rfl⟩
    exact Or.inr (hA.mono (by
      intro x hx
      exact not_not.mp fun h => hx (Or.inl h)))
  · apply eq_univ_of_forall
    intro x
    refine mem_sUnion.mpr ⟨Aᶜ ∪ ({x} : Set X), ?_, Or.inr rfl⟩
    exact ⟨{x}, by simp⟩

theorem finite_hits {X : Type} {A : Set X} {hA : A.Countable} {V : Set X}
    (hV : V ∈ (canonicalCover A hA).val) : (A ∩ V).Finite := by
  obtain ⟨s, rfl⟩ := hV
  exact s.finite_toSet.subset (fun x hx => hx.2.resolve_left (fun h => h hx.1))

theorem deletion_of_cocountable {X : Type}
    (h : CoverWin (fun U : CocountableOn X => U.val)) : Deletion X :=
  deletion_of_coverWin id Subtype.val canonicalCover
    (fun _ _ _ hV => finite_hits hV) h

theorem cover_of_deletion (h : Deletion ℝ) : Goal := cocountable_of_deletion h

theorem deletion_of_cover (h : Goal) : Deletion ℝ := deletion_of_cocountable h

private def OnePointCover (X : Type) :=
  {U : Set (Set (Option X)) //
    (∀ V ∈ U, none ∈ V → (some ⁻¹' Vᶜ).Countable) ∧ ⋃₀ U = univ}

private def onePointTest {X : Type} (A : Set X) (hA : A.Countable) : OnePointCover X := by
  classical
  refine ⟨{V | ∃ s : Finset X, V = (some '' A)ᶜ ∪ some '' (s : Set X)}, ?_, ?_⟩
  · rintro V ⟨s, rfl⟩ _
    apply hA.mono
    intro x hx
    have he : some x ∈ some '' A := not_not.mp fun h => hx (Or.inl h)
    obtain ⟨y, hy, hxy⟩ := he
    exact Option.some.inj hxy ▸ hy
  · apply eq_univ_of_forall
    intro y
    cases y with
    | none =>
      refine mem_sUnion.mpr ⟨(some '' A)ᶜ ∪ some '' (∅ : Set X), ⟨∅, by simp⟩, Or.inl ?_⟩
      rintro ⟨x, _, h⟩
      contradiction
    | some x =>
      refine mem_sUnion.mpr ⟨_, ⟨{x}, rfl⟩, Or.inr ⟨x, ?_, rfl⟩⟩
      change x ∈ ({x} : Finset X)
      classical
      simp

/-- The cover game on a one-point Lindelöfication is the countable-set game. -/
theorem onePoint_iff_deletion {X : Type} :
    CoverWin (fun U : OnePointCover X => U.val) ↔ Deletion X := by
  refine ⟨deletion_of_coverWin some Subtype.val onePointTest ?_, ?_⟩
  · rintro A hA V ⟨s, rfl⟩
    refine s.finite_toSet.subset ?_
    rintro x ⟨hx, h⟩
    rcases h with hn | ⟨y, hy, hxy⟩
    · exact False.elim (hn ⟨x, hx, rfl⟩)
    · exact Option.some.inj hxy ▸ hy
  · intro h
    have full (U : OnePointCover X) (x : Option X) : ∃ V ∈ U.val, x ∈ V := by
      have : x ∈ ⋃₀ U.val := by rw [U.property.2]; exact mem_univ _
      exact mem_sUnion.mp this
    refine coverWin_of_deletion some Subtype.val full ?_ h
    intro U
    obtain ⟨V, hVU, hV0⟩ := full U none
    refine ⟨V, hVU, U.property.1 V hVU hV0, ?_⟩
    rintro (_ | x) hx
    · exact hV0
    · exact False.elim (hx ⟨x, rfl⟩)

theorem cocountable_iff_onePoint {X : Type} [Nonempty X] :
    CoverWin (fun U : CocountableOn X => U.val) ↔
      CoverWin (fun U : OnePointCover X => U.val) :=
  ⟨fun h => onePoint_iff_deletion.mpr (deletion_of_cocountable h),
    fun h => cocountable_of_deletion (onePoint_iff_deletion.mp h)⟩

theorem root_iff_onePoint : Goal ↔ CoverWin (fun U : OnePointCover ℝ => U.val) :=
  cocountable_iff_onePoint

/-- A cofinal Kurepa family gives coherent finite-to-one ranks. -/
def H1 : Prop :=
  (∃ K : Set (Set ℝ),
    (∀ A ∈ K, Set.Countable A) ∧
    (∀ A : Set ℝ, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
    ∀ A : Set ℝ, A.Countable → ((fun B => A ∩ B) '' K).Countable) →
  ∃ f : Set ℝ → ℝ → ℕ,
    (∀ A, Set.Countable A → ∀ n : ℕ, {x | x ∈ A ∧ f A x ≤ n}.Finite) ∧
    ∀ A B, Set.Countable A → Set.Countable B →
      {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite

/-- The countable-finite intersection game in the case without a cofinal Kurepa family. -/
def H2 : Prop :=
  (¬ ∃ K : Set (Set ℝ),
    (∀ A ∈ K, Set.Countable A) ∧
    (∀ A : Set ℝ, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
    ∀ A : Set ℝ, A.Countable → ((fun B => A ∩ B) '' K).Countable) →
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_492388.main := by
  intro h1 h2
  classical
  by_cases h : ∃ K : Set (Set ℝ), TraceFamily K
  · exact cover_of_deletion (deletion_of_numbered (h1 h))
  · exact cover_of_deletion (h2 h)

theorem goal_iff_H2 (h1 : H1) : Goal ↔ H2 :=
  ⟨fun h _ => deletion_of_cover h, fun h2 => main h1 h2⟩


theorem traceFamily_of_aleph_one {X : Type}
    (hX : Cardinal.mk X = Cardinal.aleph 1) :
    ∃ K : Set (Set X), TraceFamily K := by
  classical
  let c : Cardinal := Cardinal.aleph 1
  let I := c.ord.ToType
  have hcard : Cardinal.mk X = Cardinal.mk I := by
    rw [Cardinal.mk_ord_toType]
    exact hX
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let segment (i : I) : Set X := e ⁻¹' Iio i
  let K := range segment
  have hsmall (i : I) : (Iio i).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    have he : (Cardinal.mk I).ord = Ordinal.type (α := I) (· < ·) := by simp [I]
    simpa [I, c] using Cardinal.mk_Iio_lt i he
  have hbound (A : Set X) (hA : A.Countable) : ∃ i, A ⊆ segment i := by
    have hcof : Order.cof I = c := by
      rw [Ordinal.cof_toType]
      exact Cardinal.isRegular_aleph_one.cof_ord
    have hcount := (Cardinal.le_aleph0_iff_set_countable).mpr (hA.image e)
    have hnc : ¬ IsCofinal (e '' A) := by
      intro hh
      have hlt := (Order.cof_le hh).trans hcount
      rw [hcof] at hlt
      exact Cardinal.aleph0_lt_aleph_one.not_ge hlt
    obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hnc
    exact ⟨i, fun x hx => hi (e x) ⟨x, hx, rfl⟩⟩
  refine ⟨K, ?_, ?_, ?_⟩
  · rintro B ⟨i, rfl⟩
    exact (hsmall i).preimage e.injective
  · intro A hA
    obtain ⟨i, hi⟩ := hbound A hA
    exact ⟨segment i, mem_range_self i, hi⟩
  · intro A hA
    obtain ⟨i, hi⟩ := hbound A hA
    refine (((hsmall i).image fun j => A ∩ segment j).insert A).mono ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rcases lt_or_ge j i with hj | hj
    · exact mem_insert_of_mem _ ⟨j, hj, rfl⟩
    · exact mem_insert_iff.mpr (Or.inl (inter_eq_left.mpr
        (hi.trans fun x hx => lt_of_lt_of_le hx hj)))

theorem goal_of_continuum_eq_aleph_one (h1 : H1)
    (h : Cardinal.continuum.{0} = Cardinal.aleph 1) : Goal := by
  obtain ⟨K, hK⟩ := traceFamily_of_aleph_one (Cardinal.mk_real.trans h)
  exact cover_of_deletion (deletion_of_numbered (h1 ⟨K, hK⟩))

end OMA.R_mo_492388_R1
