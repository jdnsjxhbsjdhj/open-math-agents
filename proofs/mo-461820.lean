import OMAStatements.S_mo_461820
import Mathlib

open CategoryTheory Simplicial SSet Opposite OMA.S_mo_461820

universe u

namespace A461820

variable {X : SSet.{u}}

/-- Restriction of a simplex along a monotone map. -/
def pull (X : SSet.{u}) {k l : ℕ} (θ : Fin (k + 1) →o Fin (l + 1)) (x : X _⦋l⦌) : X _⦋k⦌ :=
  X.map (show ⦋k⦌ ⟶ ⦋l⦌ from SimplexCategory.Hom.mk θ).op x

lemma pull_pull {j k l : ℕ} (η : Fin (j + 1) →o Fin (k + 1)) (θ : Fin (k + 1) →o Fin (l + 1))
    (x : X _⦋l⦌) : pull X η (pull X θ x) = pull X (θ.comp η) x := by
  have h := ConcreteCategory.congr_hom (X.map_comp
    (show ⦋k⦌ ⟶ ⦋l⦌ from SimplexCategory.Hom.mk θ).op
    (show ⦋j⦌ ⟶ ⦋k⦌ from SimplexCategory.Hom.mk η).op) x
  exact h.symm

/-- A monotone map as a simplex of the standard simplex. -/
abbrev sm {k n : ℕ} (β : Fin (k + 1) →o Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋k⦌ :=
  stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋k⦌) β

/-- The underlying monotone map. -/
abbrev oh {k n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋k⦌) : Fin (k + 1) →o Fin (n + 1) :=
  stdSimplex.asOrderHom x

/-- A map out of a horn. -/
def hornMap {m : ℕ} (p : Fin (m + 1)) (ψ : ∀ k, (Fin (k + 1) →o Fin (m + 1)) → X _⦋k⦌)
    (h : ∀ k l (θ : Fin (k + 1) →o Fin (l + 1)) (β : Fin (l + 1) →o Fin (m + 1)),
      Set.range β ∪ {p} ≠ Set.univ → ψ k (β.comp θ) = pull X θ (ψ l β)) :
    (Λ[m, p] : SSet.{u}) ⟶ X where
  app k := ↾fun t => ψ k.unop.len (stdSimplex.asOrderHom t.1)
  naturality K L θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    exact h _ _ θ.unop.toOrderHom (stdSimplex.asOrderHom t.1) t.2

/-- The set of vertices. -/
def im {k N : ℕ} (α : Fin (k + 1) →o Fin (N + 1)) : Finset (Fin (N + 1)) := Finset.univ.image α

lemma mem_im {k N : ℕ} {α : Fin (k + 1) →o Fin (N + 1)} {x : Fin (N + 1)} :
    x ∈ im α ↔ ∃ i, α i = x := by simp [im]

lemma im_comp {j k N : ℕ} (α : Fin (k + 1) →o Fin (N + 1)) (θ : Fin (j + 1) →o Fin (k + 1)) :
    im (α.comp θ) ⊆ im α := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_im.1 hx
  exact mem_im.2 ⟨θ i, rfl⟩

/-- A family of simplices of `X` compatible on the simplices with vertex set in `A`. -/
def Fam {N : ℕ} (A : Finset (Finset (Fin (N + 1))))
    (φ : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌) : Prop :=
  ∀ k l (θ : Fin (k + 1) →o Fin (l + 1)) (α : Fin (l + 1) →o Fin (N + 1)), im α ∈ A →
    φ k (α.comp θ) = pull X θ (φ l α)

lemma attach {N m : ℕ} {A B : Finset (Finset (Fin (N + 1)))}
    {φ : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌} (hφ : Fam A φ)
    (hAd : ∀ S ∈ A, ∀ T ⊆ S, T ∈ A) (e : Fin (m + 1) →o Fin (N + 1)) (he : StrictMono e)
    (p : Fin (m + 1))
    (h1 : ∀ k (β : Fin (k + 1) →o Fin (m + 1)),
      im (e.comp β) ∈ A ↔ Set.range β ∪ {p} ≠ Set.univ)
    (hB : ∀ S ∈ B, S ∈ A ∨ S ⊆ im e)
    (hfill : ∀ f : (Λ[m, p] : SSet.{u}) ⟶ X,
      (∀ k (t : (Λ[m, p] : SSet.{u}) _⦋k⦌), f.app _ t = φ k (e.comp (oh t.1))) →
      ∃ g : Δ[m] ⟶ X, Λ[m, p].ι ≫ g = f) :
    ∃ φ' : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌, Fam B φ' ∧
      ∀ k (α : Fin (k + 1) →o Fin (N + 1)), im α ∈ A → φ' k α = φ k α := by
  classical
  obtain ⟨g, hg⟩ := hfill (hornMap p (fun k β => φ k (e.comp β))
    (fun k l θ β hβ => hφ _ _ θ (e.comp β) ((h1 _ _).2 hβ))) (fun _ _ => rfl)
  have key : ∀ k (β : Fin (k + 1) →o Fin (m + 1)), im (e.comp β) ∈ A →
      g.app (op ⦋k⦌) (sm β) = φ k (e.comp β) := by
    intro k β hβ
    let t : (Λ[m, p] : SSet.{u}) _⦋k⦌ := ⟨sm β, (h1 _ _).1 hβ⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋k⦌)) t
  let φ' : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌ := fun k α =>
    if im α ∈ A then φ k α else
      if h : ∃ β : Fin (k + 1) →o Fin (m + 1), α = e.comp β then
        g.app (op ⦋k⦌) (sm h.choose) else φ k α
  have h2 : ∀ k (β : Fin (k + 1) →o Fin (m + 1)), φ' k (e.comp β) = g.app (op ⦋k⦌) (sm β) := by
    intro k β
    by_cases h : im (e.comp β) ∈ A
    · simp only [φ', if_pos h, key _ _ h]
    · have h' : ∃ β' : Fin (k + 1) →o Fin (m + 1), e.comp β = e.comp β' := ⟨β, rfl⟩
      have h3 : h'.choose = β := by
        ext i : 2
        exact he.injective (DFunLike.congr_fun h'.choose_spec i).symm
      simp only [φ', if_neg h, dif_pos h', h3]
  refine ⟨φ', ?_, fun k α h => by simp only [φ', if_pos h]⟩
  intro k l θ α hα
  by_cases h : im α ∈ A
  · have h' : im (α.comp θ) ∈ A := hAd _ h _ (im_comp _ _)
    simp only [φ', if_pos h, if_pos h']
    exact hφ _ _ θ α h
  · have hs := (hB _ hα).resolve_left h
    have h3 : ∀ i, ∃ j, e j = α i := fun i => mem_im.1 (hs (mem_im.2 ⟨i, rfl⟩))
    choose b hb using h3
    obtain ⟨β, rfl⟩ : ∃ β : Fin (l + 1) →o Fin (m + 1), α = e.comp β := by
      refine ⟨⟨b, fun i j hij => ?_⟩, ?_⟩
      · rw [← he.le_iff_le, hb, hb]
        exact α.monotone hij
      · ext i : 2
        exact (hb i).symm
    rw [h2, OrderHom.comp_assoc, h2]
    exact ConcreteCategory.congr_hom (g.naturality
      (show ⦋k⦌ ⟶ ⦋l⦌ from SimplexCategory.Hom.mk θ).op) _

/-- The monotone map with values `a ≤ i ≤ b`. -/
def tri {N : ℕ} (a i b : Fin (N + 1)) (h : a ≤ i) (h' : i ≤ b) : Fin (2 + 1) →o Fin (N + 1) :=
  ⟨![a, i, b], by
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · exact h
    · exact h'⟩

lemma im_tri {N : ℕ} (a i b : Fin (N + 1)) (h : a ≤ i) (h' : i ≤ b) :
    im (tri a i b h h') = {a, i, b} := by
  ext x
  rw [mem_im]
  simp only [Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton]
  simp [tri, eq_comm]

lemma toggle {N : ℕ} (B : Finset (Finset (Fin (N + 1)))) (hBd : ∀ S ∈ B, ∀ T ⊆ S, T ∈ B)
    (i : Fin (N + 1)) : ∀ (c : ℕ) (A : Finset (Finset (Fin (N + 1))))
    (φ : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌), (B \ A).card = c → A ⊆ B →
    (∀ S ∈ A, ∀ T ⊆ S, T ∈ A) → Fam A φ →
    (∀ T ∈ B, T ∉ A → (insert i T ∈ B ∧ insert i T ∉ A) ∧ T.erase i ∉ A) →
    (∀ T ∈ B, T ∉ A → i ∈ T → ∃ (a b : Fin (N + 1)) (h : a < i) (h' : i < b), a ∈ T ∧ b ∈ T ∧
      (∀ c ∈ T, c < i → c ≤ a) ∧ (∀ c ∈ T, i < c → b ≤ c) ∧ {a, i, b} ∈ A ∧
      IsThin X (φ 2 (tri a i b h.le h'.le))) →
    ∃ φ' : ∀ k, (Fin (k + 1) →o Fin (N + 1)) → X _⦋k⦌, Fam B φ' ∧
      ∀ k (α : Fin (k + 1) →o Fin (N + 1)), im α ∈ A → φ' k α = φ k α := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro A φ hc hAB hAd hφ hi hthin
  by_cases hne : (B \ A).Nonempty
  swap
  · have hBA : B ⊆ A := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      exact hne
    exact ⟨φ, fun k l θ α h => hφ k l θ α (hBA h), fun _ _ _ => rfl⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (B \ A) Finset.card hne
  obtain ⟨hTB, hTA⟩ := Finset.mem_sdiff.1 hT
  have hiT : i ∉ T := by
    intro h
    have h1 := hmin (T.erase i) (Finset.mem_sdiff.2
      ⟨hBd _ hTB _ (Finset.erase_subset _ _), (hi T hTB hTA).2⟩)
    have h2 := Finset.card_erase_lt_of_mem h
    omega
  obtain ⟨⟨hUB, hUA⟩, -⟩ := hi T hTB hTA
  set U := insert i T with hU
  have hUj : ∀ j ∈ T, U.erase j ∈ A := by
    intro j hj
    by_contra hcon
    have h1 : U.erase j ∈ B := hBd _ hUB _ (Finset.erase_subset _ _)
    have h2 := (hi _ h1 hcon).2
    have h3 : (U.erase j).erase i = T.erase j := by
      ext x
      simp only [hU, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨a, b, c | c⟩
        · exact absurd c a
        · exact ⟨b, c⟩
      · rintro ⟨b, c⟩
        exact ⟨fun h => hiT (h ▸ c), b, Or.inr c⟩
    rw [h3] at h2
    have h4 := hmin _ (Finset.mem_sdiff.2 ⟨hBd _ hTB _ (Finset.erase_subset _ _), h2⟩)
    have h5 := Finset.card_erase_lt_of_mem hj
    omega
  have hsub : ∀ S, S ⊆ U → S = U ∨ S = T ∨ S ∈ A := by
    intro S hS
    by_cases h : ∃ j ∈ T, j ∉ S
    · obtain ⟨j, hj, hjS⟩ := h
      refine Or.inr (Or.inr (hAd _ (hUj j hj) _ fun x hx => ?_))
      exact Finset.mem_erase.2 ⟨fun h => hjS (h ▸ hx), hS hx⟩
    · push Not at h
      by_cases h' : i ∈ S
      · left
        refine Finset.Subset.antisymm hS fun x hx => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h'
        · exact h x hx
      · right; left
        refine Finset.Subset.antisymm (fun x hx => ?_) h
        rcases Finset.mem_insert.1 (hS hx) with rfl | hx'
        · exact absurd hx h'
        · exact hx'
  obtain ⟨a, b, hai, hib, haU, hbU, hamax, hbmin, habA, hth⟩ :=
    hthin U hUB hUA (Finset.mem_insert_self _ _)
  -- the size of `U`
  have hcard : 3 < U.card := by
    have h1 : ({a, i, b} : Finset (Fin (N + 1))) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haU
      · exact Finset.mem_insert_self _ _
      · exact hbU
    have h2 : ({a, i, b} : Finset (Fin (N + 1))) ≠ U := fun h => hUA (h ▸ habA)
    have h3 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h1, h2⟩)
    have h4 : ({a, i, b} : Finset (Fin (N + 1))).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨a, i, b, hai.ne, (hai.trans hib).ne, hib.ne, rfl⟩
    omega
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  let e : Fin (m + 1) →o Fin (N + 1) := (U.orderEmbOfFin hm).toOrderHom
  have he : StrictMono e := (U.orderEmbOfFin hm).strictMono
  have heU : ∀ x, x ∈ U ↔ ∃ j, e j = x := by
    intro x
    have h := Finset.range_orderEmbOfFin U hm
    have h' : x ∈ Set.range (U.orderEmbOfFin hm) ↔ x ∈ U := by rw [h]; rfl
    exact h'.symm
  obtain ⟨p, hp⟩ := (heU i).1 (Finset.mem_insert_self _ _)
  have hpT : ∀ q, q ≠ p → e q ∈ T := by
    intro q hq
    rcases Finset.mem_insert.1 ((heU _).2 ⟨q, rfl⟩) with h | h
    · exact absurd (he.injective (h.trans hp.symm)) hq
    · exact h
  have hAA : A ⊆ insert T (insert U A) := fun x hx => by simp [hx]
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := attach (B := insert T (insert U A)) hφ hAd e he p (by
      intro k β
      constructor
      · intro h h'
        refine hTA (hAd _ h _ fun x hx => ?_)
        obtain ⟨j, rfl⟩ := (heU x).1 (Finset.mem_insert_of_mem hx)
        have hj : j ∈ Set.range β ∪ {p} := h' ▸ Set.mem_univ j
        rcases hj with ⟨y, rfl⟩ | hj
        · exact mem_im.2 ⟨y, rfl⟩
        · rw [Set.mem_singleton_iff.1 hj, hp] at hx
          exact absurd hx hiT
      · intro h
        obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
        rw [Set.mem_union, not_or, Set.mem_singleton_iff] at hq
        refine hAd _ (hUj (e q) (hpT q hq.2)) _ fun x hx => ?_
        obtain ⟨y, rfl⟩ := mem_im.1 hx
        exact Finset.mem_erase.2 ⟨fun h => hq.1 ⟨y, he.injective h⟩, (heU _).2 ⟨_, rfl⟩⟩) (by
      intro S hS
      have hUe : U ⊆ im e := fun x hx => mem_im.2 ((heU x).1 hx)
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact Or.inr ((Finset.subset_insert _ _).trans hUe)
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact Or.inr hUe
      · exact Or.inl hS) (by
      intro f hf
      obtain ⟨a', ha'⟩ := (heU a).1 haU
      obtain ⟨b', hb'⟩ := (heU b).1 hbU
      have ha1 : a' < p := by rw [← he.lt_iff_lt, ha', hp]; exact hai
      have hb1 : p < b' := by rw [← he.lt_iff_lt, hb', hp]; exact hib
      have ha2 : (a' : ℕ) + 1 = p := by
        by_contra hcon
        have h1 : (a' : ℕ) + 1 < p := by have := Fin.lt_def.1 ha1; omega
        let q : Fin (m + 1) := ⟨a' + 1, by omega⟩
        have h2 : e q ≤ a := hamax _ ((heU _).2 ⟨q, rfl⟩) (by
          rw [← hp]; exact he (Fin.lt_def.2 h1))
        rw [← ha', he.le_iff_le, Fin.le_def] at h2
        simp only [q] at h2
        omega
      have hb2 : (p : ℕ) + 1 = b' := by
        by_contra hcon
        have h1 : (p : ℕ) + 1 < b' := by have := Fin.lt_def.1 hb1; omega
        let q : Fin (m + 1) := ⟨p + 1, by omega⟩
        have h2 : b ≤ e q := hbmin _ ((heU _).2 ⟨q, rfl⟩) (by
          rw [← hp]; exact he (Fin.lt_def.2 (Nat.lt_succ_self _)))
        rw [← hb', he.le_iff_le, Fin.le_def] at h2
        simp only [q] at h2
        omega
      refine hth m p a' b' (by omega) ha2 hb2 f fun t h0 h1 h2 => ?_
      rw [hf]
      congr 1
      ext j : 2
      fin_cases j
      · exact (congrArg e h0).trans ha'
      · exact (congrArg e h1).trans hp
      · exact (congrArg e h2).trans hb')
  have hA₁B : insert T (insert U A) ⊆ B := by
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS
    · exact hTB
    rcases Finset.mem_insert.1 hS with rfl | hS
    · exact hUB
    · exact hAB hS
  obtain ⟨φ₂, hφ₂, hφ₂'⟩ := ih (B \ insert T (insert U A)).card (by
      rw [← hc]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hAA, fun h => ?_⟩)
      rw [← h] at hT
      exact (Finset.mem_sdiff.1 hT).2 (Finset.mem_insert_self _ _))
    (insert T (insert U A)) φ₁ rfl hA₁B (by
      intro S hS S' hS'
      have h3 : S' ⊆ U ∨ S' ∈ A := by
        rcases Finset.mem_insert.1 hS with rfl | hS
        · exact Or.inl (hS'.trans (Finset.subset_insert _ _))
        rcases Finset.mem_insert.1 hS with rfl | hS
        · exact Or.inl hS'
        · exact Or.inr (hAd _ hS _ hS')
      rcases h3 with h3 | h3
      · rcases hsub _ h3 with h | h | h <;> simp [h]
      · simp [h3]) hφ₁ (by
      intro S hS hS'
      simp only [Finset.mem_insert, not_or] at hS'
      obtain ⟨hST, hSU, hSA⟩ := hS'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hi S hS hSA
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => hiT (h ▸ Finset.mem_insert_self _ _), fun h => ?_, h2⟩
        by_cases hiS : i ∈ S
        · exact hSU ((Finset.insert_eq_of_mem hiS).symm.trans h)
        · refine hST ?_
          have h4 := congrArg (fun Z => Finset.erase Z i) h
          simpa only [hU, Finset.erase_insert hiS, Finset.erase_insert hiT] using h4
      · simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => ?_, fun h => ?_, h3⟩
        · by_cases hiS : i ∈ S
          · exact hSU (by rw [hU, ← h, Finset.insert_erase hiS])
          · exact hST ((Finset.erase_eq_of_notMem hiS).symm.trans h)
        · have h4 : i ∈ S.erase i := h ▸ Finset.mem_insert_self _ _
          exact (Finset.notMem_erase _ _) h4) (by
      intro S hS hS' hiS
      have hSA : S ∉ A := fun h => hS' (hAA h)
      obtain ⟨a, b, h, h', h1, h2, h3, h4, h5, h6⟩ := hthin S hS hSA hiS
      refine ⟨a, b, h, h', h1, h2, h3, h4, hAA h5, ?_⟩
      rw [hφ₁' _ _ (by rw [im_tri]; exact h5)]
      exact h6)
  exact ⟨φ₂, hφ₂, fun k α hα => (hφ₂' _ _ (hAA hα)).trans (hφ₁' _ _ hα)⟩

/-- All vertices from `n` on are sent to `n`. -/
def r (n : ℕ) : Fin (n + 2 + 1) →o Fin (n + 1) :=
  ⟨fun x => ⟨min x n, by omega⟩, fun x y h => by
    simp only [Fin.le_def] at h ⊢; omega⟩

/-- The vertices `0` and `1` are sent to `1`, the others to `n`. -/
def r2 (n : ℕ) : Fin (n + 2 + 1) →o Fin (n + 1) :=
  ⟨fun x => ⟨if (x : ℕ) ≤ 1 then min 1 n else n, by split <;> omega⟩, fun x y h => by
    simp only [Fin.le_def] at h ⊢; split <;> split <;> omega⟩

/-- Sets on which the first formula is used. -/
def P1 (n : ℕ) (S : Finset (Fin (n + 2 + 1))) : Prop :=
  ((∀ x ∈ S, (x : ℕ) ≠ n + 1) ∨ (∀ x ∈ S, (x : ℕ) ≠ 0)) ∧
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ ∀ x ∈ S, min (x : ℕ) n ≠ j

/-- Sets on which the second formula is used. -/
def P2 (n : ℕ) (S : Finset (Fin (n + 2 + 1))) : Prop :=
  ∀ x ∈ S, (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = n + 1

/-- The vertices `0, …, n - 1, n + 1`. -/
def e₃ (n : ℕ) : Fin (n + 1) →o Fin (n + 2 + 1) :=
  ⟨fun x => ⟨if (x : ℕ) < n then x else n + 1, by split <;> omega⟩, fun x y h => by
    simp only [Fin.le_def] at h ⊢; split <;> split <;> omega⟩

lemma e₃_val {n : ℕ} (x : Fin (n + 1)) : (e₃ n x : ℕ) = if (x : ℕ) < n then (x : ℕ) else n + 1 := rfl

/-- The vertices `0, …, n - 1, n + 2`. -/
def e₄ (n : ℕ) : Fin (n + 1) →o Fin (n + 2 + 1) :=
  ⟨fun x => ⟨if (x : ℕ) < n then x else n + 2, by split <;> omega⟩, fun x y h => by
    simp only [Fin.le_def] at h ⊢; split <;> split <;> omega⟩

lemma e₄_val {n : ℕ} (x : Fin (n + 1)) : (e₄ n x : ℕ) = if (x : ℕ) < n then (x : ℕ) else n + 2 := rfl

section Main

variable {n : ℕ} (hn : 2 < n) (f : (Λ[n, 0] : SSet.{u}) ⟶ X)

lemma const_mem (hn : 2 < n) (k : ℕ) :
    Set.range (OrderHom.const (Fin (k + 1)) (0 : Fin (n + 1))) ∪ {0} ≠ Set.univ := by
  rw [Set.ne_univ_iff_exists_notMem]
  refine ⟨⟨1, by omega⟩, ?_⟩
  rintro (⟨y, hy⟩ | h)
  · simp [Fin.ext_iff] at hy
  · simp [Fin.ext_iff] at h

open Classical in
/-- The values of `f` as a total function. -/
noncomputable def F (k : ℕ) (β : Fin (k + 1) →o Fin (n + 1)) : X _⦋k⦌ :=
  if h : Set.range β ∪ {0} ≠ Set.univ then f.app (op ⦋k⦌) ⟨sm β, h⟩
  else f.app (op ⦋k⦌) ⟨sm (OrderHom.const _ 0), const_mem hn k⟩

lemma mem_of_miss {k : ℕ} {β : Fin (k + 1) →o Fin (n + 1)} (j : Fin (n + 1)) (hj : j ≠ 0)
    (h : ∀ i, β i ≠ j) : Set.range β ∪ {0} ≠ Set.univ := by
  rw [Set.ne_univ_iff_exists_notMem]
  refine ⟨j, ?_⟩
  rintro (⟨y, hy⟩ | h')
  · exact h y hy
  · exact hj h'

lemma F_eq {k : ℕ} (β : Fin (k + 1) →o Fin (n + 1)) (h : Set.range β ∪ {0} ≠ Set.univ) :
    F hn f k β = f.app (op ⦋k⦌) ⟨sm β, h⟩ := dif_pos h

lemma F_comp {k l : ℕ} (β : Fin (l + 1) →o Fin (n + 1)) (h : Set.range β ∪ {0} ≠ Set.univ)
    (θ : Fin (k + 1) →o Fin (l + 1)) : F hn f k (β.comp θ) = pull X θ (F hn f l β) := by
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  rw [Set.mem_union, not_or, Set.mem_singleton_iff] at hj
  have h' : Set.range (β.comp θ) ∪ {0} ≠ Set.univ :=
    mem_of_miss j hj.2 fun i hi => hj.1 ⟨θ i, hi⟩
  rw [F_eq _ _ _ h, F_eq _ _ _ h']
  let t : (Λ[n, 0] : SSet.{u}) _⦋l⦌ := ⟨sm β, h⟩
  exact ConcreteCategory.congr_hom (f.naturality (show ⦋k⦌ ⟶ ⦋l⦌ from SimplexCategory.Hom.mk θ).op) t

/-- The edge with values `a ≤ b`. -/
def edg {N : ℕ} (a b : Fin (N + 1)) (h : a ≤ b) : Fin (1 + 1) →o Fin (N + 1) :=
  ⟨![a, b], by
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    exact h⟩

include hn in
lemma edg_mem (a b : Fin (n + 1)) (h : a ≤ b) : Set.range (edg a b h) ∪ {0} ≠ Set.univ := by
  obtain ⟨j, h1, h2, h3⟩ : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ j ≠ a ∧ j ≠ b := by
    by_cases h1 : 1 ≠ (a : ℕ) ∧ 1 ≠ (b : ℕ)
    · exact ⟨1, by omega, by omega, h1⟩
    by_cases h2 : 2 ≠ (a : ℕ) ∧ 2 ≠ (b : ℕ)
    · exact ⟨2, by omega, by omega, h2⟩
    exact ⟨3, by omega, by omega, by omega⟩
  refine mem_of_miss ⟨j, by omega⟩ (by simp [Fin.ext_iff]; omega) fun i hi => ?_
  have hi' := congrArg Fin.val hi
  fin_cases i
  · exact h3.1 hi'.symm
  · exact h3.2 hi'.symm

/-- `f` is constant on the simplices of the edge `{0, 1}`. -/
lemma F_edge (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1) {k : ℕ} (β β' : Fin (k + 1) →o Fin (n + 1))
    (h : ∀ i, (β i : ℕ) ≤ 1) (h' : ∀ i, (β' i : ℕ) ≤ 1) : F hn f k β = F hn f k β' := by
  let e : Fin (1 + 1) →o Fin (n + 1) := edg 0 ⟨1, by omega⟩ (Fin.zero_le _)
  have he : Set.range e ∪ {0} ≠ Set.univ := edg_mem hn _ _ _
  obtain ⟨m, hm, θ, y, hy⟩ := hf ⟨sm e, he⟩ rfl rfl
  obtain rfl : m = 0 := by omega
  have key : ∀ γ : Fin (k + 1) →o Fin (n + 1), (∀ i, (γ i : ℕ) ≤ 1) →
      F hn f k γ = pull X (OrderHom.const _ 0) y := by
    intro γ hγ
    let η : Fin (k + 1) →o Fin (1 + 1) := ⟨fun i => ⟨γ i, by have := hγ i; omega⟩,
      fun i j hij => γ.monotone hij⟩
    have h1 : γ = e.comp η := by
      ext i
      have h2 := hγ i
      have h3 : ((e.comp η) i : ℕ) = ((![0, ⟨1, by omega⟩] : Fin 2 → Fin (n + 1)) (η i) : ℕ) := rfl
      rw [h3]
      have h4 : ((η i : Fin 2) : ℕ) = γ i := rfl
      generalize η i = z at h4 ⊢
      rw [← h4]
      fin_cases z <;> rfl
    rw [h1, F_comp _ _ _ he, F_eq _ _ _ he, ← hy]
    refine (pull_pull η θ.toOrderHom y).trans ?_
    congr 1
    ext i
    have h5 : ∀ a b : Fin (0 + 1), (a : ℕ) = b := by decide
    exact h5 _ _
  rw [key β h, key β' h']

/-- `f` is left degenerate on a triangle with equal first vertices. -/
lemma F_left (β : Fin (2 + 1) →o Fin (n + 1)) (h : β 0 = β 1) :
    ∃ e : X _⦋1⦌, F hn f 2 β = X.σ 0 e := by
  have h1 : β = (edg (β 0) (β 2) (β.monotone (by decide))).comp
      (SimplexCategory.σ (n := 1) 0).toOrderHom := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg Fin.val h.symm
    · rfl
  rw [h1, F_comp _ _ _ (edg_mem hn _ _ _)]
  exact ⟨_, rfl⟩

/-- `f` is right degenerate on a triangle with equal last vertices. -/
lemma F_right (β : Fin (2 + 1) →o Fin (n + 1)) (h : β 1 = β 2) :
    ∃ e : X _⦋1⦌, F hn f 2 β = X.σ 1 e := by
  have h1 : β = (edg (β 0) (β 1) (β.monotone (by decide))).comp
      (SimplexCategory.σ (n := 1) 1).toOrderHom := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact congrArg Fin.val h.symm
  rw [h1, F_comp _ _ _ (edg_mem hn _ _ _)]
  exact ⟨_, rfl⟩

open Classical in
/-- The map on the first subcomplex. -/
noncomputable def φ₀ (k : ℕ) (α : Fin (k + 1) →o Fin (n + 2 + 1)) : X _⦋k⦌ :=
  if P2 n (im α) then F hn f k ((r2 n).comp α) else F hn f k ((r n).comp α)

lemma val_mem {k N : ℕ} (α : Fin (k + 1) →o Fin (N + 1)) (i) : α i ∈ im α := mem_im.2 ⟨i, rfl⟩

lemma φ₀_P1 (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1) {k : ℕ} (α : Fin (k + 1) →o Fin (n + 2 + 1))
    (h : P1 n (im α)) : φ₀ hn f k α = F hn f k ((r n).comp α) := by
  by_cases h2 : P2 n (im α)
  · rw [φ₀, if_pos h2]
    rcases h.1 with h1 | h1
    · have h3 : ∀ i, (α i : ℕ) ≤ 1 := fun i => by
        have := h1 _ (val_mem α i); have := h2 _ (val_mem α i); omega
      refine F_edge hn f hf _ _ (fun i => ?_) fun i => ?_
      · change (if (α i : ℕ) ≤ 1 then min 1 n else n) ≤ 1
        rw [if_pos (h3 i)]; omega
      · change min (α i : ℕ) n ≤ 1
        have := h3 i; omega
    · congr 1
      ext i
      change (if (α i : ℕ) ≤ 1 then min 1 n else n) = min (α i : ℕ) n
      have := h1 _ (val_mem α i); have := h2 _ (val_mem α i)
      split <;> omega
  · rw [φ₀, if_neg h2]

lemma P1.mono {S T : Finset (Fin (n + 2 + 1))} (h : P1 n S) (hT : T ⊆ S) : P1 n T := by
  obtain ⟨h1, j, h2, h3, h4⟩ := h
  exact ⟨h1.imp (fun h x hx => h x (hT hx)) (fun h x hx => h x (hT hx)), j, h2, h3,
    fun x hx => h4 x (hT hx)⟩

lemma P2.mono {S T : Finset (Fin (n + 2 + 1))} (h : P2 n S) (hT : T ⊆ S) : P2 n T :=
  fun x hx => h x (hT hx)

lemma P1.mem {k : ℕ} {α : Fin (k + 1) →o Fin (n + 2 + 1)} (h : P1 n (im α)) :
    Set.range ((r n).comp α) ∪ {0} ≠ Set.univ := by
  obtain ⟨-, j, h2, h3, h4⟩ := h
  refine mem_of_miss ⟨j, by omega⟩ (by simp [Fin.ext_iff]; omega) fun i hi => ?_
  exact h4 _ (val_mem α i) (congrArg Fin.val hi)

include hn in
lemma r2_mem {k : ℕ} (α : Fin (k + 1) →o Fin (n + 2 + 1)) :
    Set.range ((r2 n).comp α) ∪ {0} ≠ Set.univ := by
  refine mem_of_miss ⟨2, by omega⟩ (by simp [Fin.ext_iff]) fun i hi => ?_
  have h1 : (if (α i : ℕ) ≤ 1 then min 1 n else n) = 2 := congrArg Fin.val hi
  split at h1 <;> omega

open Classical in
/-- The first subcomplex. -/
noncomputable def A0 (n : ℕ) : Finset (Finset (Fin (n + 2 + 1))) :=
  Finset.univ.filter fun S => P1 n S ∨ P2 n S

open Classical in
/-- The second subcomplex. -/
noncomputable def A1 (n : ℕ) : Finset (Finset (Fin (n + 2 + 1))) :=
  Finset.univ.filter fun S => (P1 n S ∨ P2 n S) ∨ ∀ x ∈ S, (x : ℕ) ≤ 1 ∨ n ≤ (x : ℕ)

/-- Sets missing an inner vertex, or not reaching `n`. -/
def P3 (n : ℕ) (S : Finset (Fin (n + 2 + 1))) : Prop :=
  (∃ j, 1 ≤ j ∧ j < n ∧ ∀ x ∈ S, (x : ℕ) ≠ j) ∨ ∀ x ∈ S, (x : ℕ) < n

open Classical in
/-- The third subcomplex. -/
noncomputable def A2 (n : ℕ) : Finset (Finset (Fin (n + 2 + 1))) :=
  Finset.univ.filter fun S => P3 n S

open Classical in
/-- The fourth subcomplex. -/
noncomputable def A3 (n : ℕ) : Finset (Finset (Fin (n + 2 + 1))) :=
  Finset.univ.filter fun S => P3 n S ∨ ∀ x ∈ S, (x : ℕ) ≠ n ∧ (x : ℕ) ≠ n + 2

open Classical in
/-- The last subcomplex. -/
noncomputable def A4 (n : ℕ) : Finset (Finset (Fin (n + 2 + 1))) :=
  Finset.univ.filter fun S => P3 n S ∨ ∀ x ∈ S, (x : ℕ) ≠ n

lemma P3.mono {S T : Finset (Fin (n + 2 + 1))} (h : P3 n S) (hT : T ⊆ S) : P3 n T := by
  rcases h with ⟨j, h1, h2, h3⟩ | h
  · exact Or.inl ⟨j, h1, h2, fun x hx => h3 x (hT hx)⟩
  · exact Or.inr fun x hx => h x (hT hx)

lemma mem_A0 {S : Finset (Fin (n + 2 + 1))} : S ∈ A0 n ↔ P1 n S ∨ P2 n S := by simp [A0]
lemma mem_A1 {S : Finset (Fin (n + 2 + 1))} :
    S ∈ A1 n ↔ (P1 n S ∨ P2 n S) ∨ ∀ x ∈ S, (x : ℕ) ≤ 1 ∨ n ≤ (x : ℕ) := by simp [A1]
lemma mem_A2 {S : Finset (Fin (n + 2 + 1))} : S ∈ A2 n ↔ P3 n S := by simp [A2]
lemma mem_A3 {S : Finset (Fin (n + 2 + 1))} :
    S ∈ A3 n ↔ P3 n S ∨ ∀ x ∈ S, (x : ℕ) ≠ n ∧ (x : ℕ) ≠ n + 2 := by simp [A3]
lemma mem_A4 {S : Finset (Fin (n + 2 + 1))} :
    S ∈ A4 n ↔ P3 n S ∨ ∀ x ∈ S, (x : ℕ) ≠ n := by simp [A4]

lemma A0_down : ∀ S ∈ A0 n, ∀ T ⊆ S, T ∈ A0 n := fun S hS T hT =>
  mem_A0.2 ((mem_A0.1 hS).imp (fun h => h.mono hT) (fun h => h.mono hT))
lemma A1_down : ∀ S ∈ A1 n, ∀ T ⊆ S, T ∈ A1 n := fun S hS T hT =>
  mem_A1.2 ((mem_A1.1 hS).imp (fun h => h.imp (fun h => h.mono hT) (fun h => h.mono hT))
    fun h x hx => h x (hT hx))
lemma A2_down : ∀ S ∈ A2 n, ∀ T ⊆ S, T ∈ A2 n := fun S hS T hT =>
  mem_A2.2 ((mem_A2.1 hS).mono hT)
lemma A3_down : ∀ S ∈ A3 n, ∀ T ⊆ S, T ∈ A3 n := fun S hS T hT =>
  mem_A3.2 ((mem_A3.1 hS).imp (fun h => h.mono hT) fun h x hx => h x (hT hx))
lemma A4_down : ∀ S ∈ A4 n, ∀ T ⊆ S, T ∈ A4 n := fun S hS T hT =>
  mem_A4.2 ((mem_A4.1 hS).imp (fun h => h.mono hT) fun h x hx => h x (hT hx))

lemma fam₀ (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1) : Fam (A0 n) (φ₀ hn f) := by
  intro k l θ α hα
  by_cases h2 : P2 n (im α)
  · rw [φ₀, φ₀, if_pos h2, if_pos (h2.mono (im_comp _ _))]
    exact F_comp hn f ((r2 n).comp α) (r2_mem hn α) θ
  · have h1 := (mem_A0.1 hα).resolve_right h2
    rw [φ₀_P1 hn f hf _ (h1.mono (im_comp _ _)), φ₀_P1 hn f hf _ h1]
    exact F_comp hn f ((r n).comp α) h1.mem θ

lemma not_P1 {S : Finset (Fin (n + 2 + 1))} (h : ¬ P1 n S) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n)
    (h3 : ∀ x ∈ S, min (x : ℕ) n ≠ j) :
    (∃ x ∈ S, (x : ℕ) = n + 1) ∧ ∃ x ∈ S, (x : ℕ) = 0 := by
  constructor
  · by_contra hcon
    exact h ⟨Or.inl fun x hx h' => hcon ⟨x, hx, h'⟩, j, h1, h2, h3⟩
  · by_contra hcon
    exact h ⟨Or.inr fun x hx h' => hcon ⟨x, hx, h'⟩, j, h1, h2, h3⟩

lemma thin_of_right (hX : IsInftyTwoCategory X) (β : Fin (2 + 1) →o Fin (n + 1))
    (h : β 1 = β 2) : IsThin X (F hn f 2 β) := by
  obtain ⟨e, he⟩ := F_right hn f β h
  rw [he]
  exact hX.thin_degenerate _ (X.σ_mem_degenerate _ _)

/-- The first step: triangles are joined at the vertex `1`. -/
lemma step₁ (hX : IsInftyTwoCategory X)
    (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1)
    (hf' : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋2⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      (t.1 2 : ℕ) = n → IsThin X (f.app _ t)) :
    ∃ φ : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌, Fam (A1 n) φ ∧
      ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A0 n → φ k α = φ₀ hn f k α := by
  classical
  have key : ∀ T ∈ A1 n, T ∉ A0 n → (∀ x ∈ T, (x : ℕ) ≤ 1 ∨ n ≤ (x : ℕ)) ∧
      (∃ x ∈ T, (x : ℕ) = n + 1) ∧ (∃ x ∈ T, (x : ℕ) = 0) ∧
      ∃ x ∈ T, (x : ℕ) = n ∨ (x : ℕ) = n + 2 := by
    intro T hT hT'
    rw [mem_A0, not_or] at hT'
    have h1 := (mem_A1.1 hT).resolve_left (by rw [not_or]; exact hT')
    have h2 := not_P1 hT'.1 2 (by omega) (by omega) (fun x hx => by have := h1 x hx; omega)
    refine ⟨h1, h2.1, h2.2, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hT'.2 fun x hx => by have := h1 x hx; have := hcon x hx; omega
  have key' : ∀ T : Finset (Fin (n + 2 + 1)), (∃ x ∈ T, (x : ℕ) = n + 1) →
      (∃ x ∈ T, (x : ℕ) = 0) → (∃ x ∈ T, (x : ℕ) = n ∨ (x : ℕ) = n + 2) → T ∉ A0 n := by
    rintro T ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩ hT
    rcases mem_A0.1 hT with h | h
    · rcases h.1 with h | h
      · exact h x hx hx'
      · exact h y hy hy'
    · have := h z hz; omega
  let i : Fin (n + 2 + 1) := ⟨1, by omega⟩
  refine toggle (A1 n) A1_down i _ (A0 n) (φ₀ hn f) rfl
    (fun S hS => mem_A1.2 (Or.inl (mem_A0.1 hS))) A0_down (fam₀ hn f hf) ?_ ?_
  · intro T hT hT'
    obtain ⟨h1, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := key T hT hT'
    refine ⟨⟨mem_A1.2 (Or.inr fun w hw => ?_), key' _ ⟨x, Finset.mem_insert_of_mem hx, hx'⟩
      ⟨y, Finset.mem_insert_of_mem hy, hy'⟩ ⟨z, Finset.mem_insert_of_mem hz, hz'⟩⟩,
      key' _ ⟨x, Finset.mem_erase.2 ⟨?_, hx⟩, hx'⟩ ⟨y, Finset.mem_erase.2 ⟨?_, hy⟩, hy'⟩
        ⟨z, Finset.mem_erase.2 ⟨?_, hz⟩, hz'⟩⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inl le_rfl
      · exact h1 w hw
    all_goals
      rintro rfl
      simp only [i] at hx' hy' hz'
      omega
  · intro T hT hT' hi
    obtain ⟨h1, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := key T hT hT'
    have hyi : y < i := Fin.lt_def.2 (by simp only [i]; omega)
    by_cases hnT : ∃ w ∈ T, (w : ℕ) = n
    · obtain ⟨w, hw, hw'⟩ := hnT
      have hiw : i < w := Fin.lt_def.2 (by simp only [i]; omega)
      have hP : P1 n {y, i, w} := by
        refine ⟨Or.inl fun v hv => ?_, 2, by omega, by omega, fun v hv => ?_⟩ <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> (try simp only [i]) <;> omega
      refine ⟨y, w, hyi, hiw, hy, hw, fun c hc hci => ?_, fun c hc hci => ?_,
        mem_A0.2 (Or.inl hP), ?_⟩
      · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci; omega
      · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci
        have := h1 c hc; omega
      · rw [φ₀_P1 hn f hf _ (by rw [im_tri]; exact hP), F_eq _ _ _ (P1.mem (by rw [im_tri]; exact hP))]
        refine hf' _ ?_ ?_ ?_
        · change min (y : ℕ) n = 0; omega
        · change min 1 n = 1; omega
        · change min (w : ℕ) n = n; omega
    · push Not at hnT
      have hix : i < x := Fin.lt_def.2 (by simp only [i]; omega)
      have hP : P2 n {y, i, x} := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl hy'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hx')
      refine ⟨y, x, hyi, hix, hy, hx, fun c hc hci => ?_, fun c hc hci => ?_,
        mem_A0.2 (Or.inr hP), ?_⟩
      · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci; omega
      · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci
        have := h1 c hc; have := hnT c hc; omega
      · rw [φ₀, if_pos (by rw [im_tri]; exact hP)]
        obtain ⟨e, he⟩ := F_left hn f ((r2 n).comp (tri y i x hyi.le hix.le)) (by
          ext
          change (if (y : ℕ) ≤ 1 then min 1 n else n) = if 1 ≤ 1 then min 1 n else n
          rw [if_pos (by omega), if_pos le_rfl])
        rw [he]
        exact hX.thin_degenerate _ (X.σ_mem_degenerate _ _)

/-- The second step: simplices are joined at the vertex `n`. -/
lemma step₂ (hX : IsInftyTwoCategory X)
    (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1)
    (φ : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌) (hφ : Fam (A1 n) φ)
    (hφ' : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A0 n → φ k α = φ₀ hn f k α) :
    ∃ φ' : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌, Fam (A2 n) φ' ∧
      ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A1 n → φ' k α = φ k α := by
  classical
  have key : ∀ T ∈ A2 n, T ∉ A1 n → (∃ j, 1 ≤ j ∧ j < n ∧ ∀ x ∈ T, (x : ℕ) ≠ j) ∧
      (∃ x ∈ T, (x : ℕ) = n + 1) ∧ (∃ x ∈ T, (x : ℕ) = 0) ∧
      ∃ x ∈ T, 1 < (x : ℕ) ∧ (x : ℕ) < n := by
    intro T hT hT'
    rw [mem_A1, not_or, not_or] at hT'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT'
    push Not at h3
    rcases mem_A2.1 hT with ⟨j, hj1, hj2, hj3⟩ | h
    · have h4 := not_P1 h1 j hj1 hj2.le (fun x hx => by have := hj3 x hx; omega)
      exact ⟨⟨j, hj1, hj2, hj3⟩, h4.1, h4.2, h3⟩
    · obtain ⟨⟨x, hx, hx'⟩, -⟩ :=
        not_P1 h1 n (by omega) le_rfl (fun x hx => by have := h x hx; omega)
      have := h x hx
      omega
  have key' : ∀ T : Finset (Fin (n + 2 + 1)), (∃ x ∈ T, (x : ℕ) = n + 1) →
      (∃ x ∈ T, (x : ℕ) = 0) → (∃ x ∈ T, 1 < (x : ℕ) ∧ (x : ℕ) < n) → T ∉ A1 n := by
    rintro T ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩ hT
    rcases mem_A1.1 hT with (h | h) | h
    · rcases h.1 with h | h
      · exact h x hx hx'
      · exact h y hy hy'
    · have := h z hz; omega
    · have := h z hz; omega
  let i : Fin (n + 2 + 1) := ⟨n, by omega⟩
  refine toggle (A2 n) A2_down i _ (A1 n) φ rfl (fun S hS => ?_) A1_down hφ ?_ ?_
  · rcases mem_A1.1 hS with (⟨-, j, h1, h2, h3⟩ | h) | h
    · rcases h2.lt_or_eq with h2 | rfl
      · exact mem_A2.2 (Or.inl ⟨j, h1, h2, fun x hx h' => h3 x hx (by omega)⟩)
      · exact mem_A2.2 (Or.inr fun x hx => by have := h3 x hx; omega)
    · exact mem_A2.2 (Or.inl ⟨2, by omega, by omega, fun x hx => by have := h x hx; omega⟩)
    · exact mem_A2.2 (Or.inl ⟨2, by omega, by omega, fun x hx => by have := h x hx; omega⟩)
  · intro T hT hT'
    obtain ⟨⟨j, hj1, hj2, hj3⟩, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := key T hT hT'
    refine ⟨⟨mem_A2.2 (Or.inl ⟨j, hj1, hj2, fun w hw => ?_⟩),
      key' _ ⟨x, Finset.mem_insert_of_mem hx, hx'⟩
      ⟨y, Finset.mem_insert_of_mem hy, hy'⟩ ⟨z, Finset.mem_insert_of_mem hz, hz'⟩⟩,
      key' _ ⟨x, Finset.mem_erase.2 ⟨?_, hx⟩, hx'⟩ ⟨y, Finset.mem_erase.2 ⟨?_, hy⟩, hy'⟩
        ⟨z, Finset.mem_erase.2 ⟨?_, hz⟩, hz'⟩⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [i]; omega
      · exact hj3 w hw
    all_goals
      rintro rfl
      simp only [i] at hx' hy' hz'
      omega
  · intro T hT hT' hi
    obtain ⟨-, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := key T hT hT'
    obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (T.filter fun w => w < i) id
      ⟨z, Finset.mem_filter.2 ⟨hz, Fin.lt_def.2 (by simp only [i]; omega)⟩⟩
    obtain ⟨haT, hai⟩ := Finset.mem_filter.1 ha
    have hza : z ≤ a :=
      hamax z (Finset.mem_filter.2 ⟨hz, Fin.lt_def.2 (by simp only [i]; omega)⟩)
    have hix : i < x := Fin.lt_def.2 (by simp only [i]; omega)
    have hai' : (a : ℕ) < n := Fin.lt_def.1 hai
    have hza' : (z : ℕ) ≤ a := Fin.le_def.1 hza
    have hP : P1 n {a, i, x} := by
      refine ⟨Or.inr fun v hv => ?_, 1, by omega, by omega, fun v hv => ?_⟩ <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> (try simp only [i]) <;> omega
    refine ⟨a, x, hai, hix, haT, hx, fun c hc hci => hamax c (Finset.mem_filter.2 ⟨hc, hci⟩),
      fun c hc hci => ?_, mem_A1.2 (Or.inl (Or.inl hP)), ?_⟩
    · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci; omega
    · rw [hφ' _ _ (by rw [im_tri]; exact mem_A0.2 (Or.inl hP)),
        φ₀_P1 hn f hf _ (by rw [im_tri]; exact hP)]
      refine thin_of_right hn f hX _ ?_
      ext
      change min n n = min (x : ℕ) n
      omega

/-- The third step: the outer horn on the vertices `0, …, n - 1, n + 1` is filled. -/
lemma step₃ (hX : IsInftyTwoCategory X)
    (φ : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌) (hφ : Fam (A2 n) φ)
    (hφ' : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A0 n → φ k α = φ₀ hn f k α) :
    ∃ φ' : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌, Fam (A3 n) φ' ∧
      ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A2 n → φ' k α = φ k α := by
  refine attach hφ A2_down (e₃ n) ?_ 0 ?_ ?_ ?_
  · intro x y h
    rw [Fin.lt_def] at h ⊢
    rw [e₃_val, e₃_val]
    split <;> split <;> omega
  · intro k β
    rw [mem_A2]
    constructor
    · rintro (⟨j, h1, h2, h3⟩ | h)
      · refine mem_of_miss ⟨j, by omega⟩ (by simp [Fin.ext_iff]; omega) fun i hi => ?_
        refine h3 _ (val_mem _ i) ?_
        change (e₃ n (β i) : ℕ) = j
        rw [e₃_val, hi, if_pos h2]
      · refine mem_of_miss (Fin.last n) (by simp [Fin.ext_iff]; omega) fun i hi => ?_
        have h1 := h _ (val_mem _ i)
        change (e₃ n (β i) : ℕ) < n at h1
        rw [e₃_val, hi, Fin.val_last, if_neg (lt_irrefl _)] at h1
        omega
    · intro h
      obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
      rw [Set.mem_union, not_or, Set.mem_singleton_iff, Fin.ext_iff] at hj
      have hj' : ∀ i, (β i : ℕ) ≠ j := fun i hi => hj.1 ⟨i, Fin.ext hi⟩
      have hj0 : (j : ℕ) ≠ 0 := hj.2
      by_cases hjn : (j : ℕ) < n
      · refine Or.inl ⟨j, by omega, hjn, fun x hx => ?_⟩
        obtain ⟨i, rfl⟩ := mem_im.1 hx
        change (e₃ n (β i) : ℕ) ≠ j
        rw [e₃_val]
        have := hj' i
        split <;> omega
      · refine Or.inr fun x hx => ?_
        obtain ⟨i, rfl⟩ := mem_im.1 hx
        change (e₃ n (β i) : ℕ) < n
        have := hj' i
        rw [e₃_val, if_pos (by omega)]
        omega
  · intro S hS
    rcases mem_A3.1 hS with h | h
    · exact Or.inl (mem_A2.2 h)
    · refine Or.inr fun x hx => ?_
      have := h x hx
      by_cases hxn : (x : ℕ) < n
      · refine mem_im.2 ⟨⟨x, by omega⟩, Fin.ext ?_⟩
        rw [e₃_val, if_pos hxn]
      · refine mem_im.2 ⟨Fin.last n, Fin.ext ?_⟩
        rw [e₃_val, Fin.val_last, if_neg (lt_irrefl _)]
        omega
  · intro g hg
    refine hX.fill_left n (by omega) g fun t h0 h1 h2 => ?_
    rw [hg]
    have e0 : ((e₃ n) (oh t.1 0) : ℕ) = 0 := by
      rw [e₃_val]; have : ((oh t.1 0 : Fin (n + 1)) : ℕ) = 0 := h0
      rw [this]; split <;> omega
    have e1 : ((e₃ n) (oh t.1 1) : ℕ) = 1 := by
      rw [e₃_val]; have : ((oh t.1 1 : Fin (n + 1)) : ℕ) = 1 := h1
      rw [this]; split <;> omega
    have e2 : ((e₃ n) (oh t.1 2) : ℕ) = n + 1 := by
      rw [e₃_val]; have : ((oh t.1 2 : Fin (n + 1)) : ℕ) = n := h2
      rw [this]; split <;> omega
    have hP : P2 n (im ((e₃ n).comp (oh t.1))) := by
      intro x hx
      obtain ⟨i, rfl⟩ := mem_im.1 hx
      fin_cases i
      · exact Or.inl e0
      · exact Or.inr (Or.inl e1)
      · exact Or.inr (Or.inr e2)
    rw [hφ' _ _ (mem_A0.2 (Or.inr hP)), φ₀, if_pos hP]
    refine F_left hn f _ ?_
    ext
    change (if ((e₃ n) (oh t.1 0) : ℕ) ≤ 1 then min 1 n else n) =
      if ((e₃ n) (oh t.1 1) : ℕ) ≤ 1 then min 1 n else n
    rw [e0, e1]
    rfl

/-- The last step: simplices are joined at the vertex `n + 1`. -/
lemma step₄ (hX : IsInftyTwoCategory X)
    (hf : ∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
      f.app _ t ∈ X.degenerate 1)
    (φ : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌) (hφ : Fam (A3 n) φ)
    (hφ' : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A0 n → φ k α = φ₀ hn f k α) :
    ∃ φ' : ∀ k, (Fin (k + 1) →o Fin (n + 2 + 1)) → X _⦋k⦌, Fam (A4 n) φ' ∧
      ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), im α ∈ A3 n → φ' k α = φ k α := by
  classical
  have key : ∀ T ∈ A4 n, T ∉ A3 n → (∀ x ∈ T, (x : ℕ) ≠ n) ∧
      (∀ j, 1 ≤ j → j < n → ∃ x ∈ T, (x : ℕ) = j) ∧ ∃ x ∈ T, (x : ℕ) = n + 2 := by
    intro T hT hT'
    rw [mem_A3, not_or] at hT'
    obtain ⟨h1, h2⟩ := hT'
    have h3 := (mem_A4.1 hT).resolve_left h1
    refine ⟨h3, fun j hj1 hj2 => ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact h1 (Or.inl ⟨j, hj1, hj2, hcon⟩)
    · by_contra hcon
      push Not at hcon
      exact h2 fun x hx => ⟨h3 x hx, hcon x hx⟩
  have key' : ∀ T : Finset (Fin (n + 2 + 1)), (∀ j, 1 ≤ j → j < n → ∃ x ∈ T, (x : ℕ) = j) →
      (∃ x ∈ T, (x : ℕ) = n + 2) → T ∉ A3 n := by
    rintro T h ⟨x, hx, hx'⟩ hT
    rcases mem_A3.1 hT with (⟨j, h1, h2, h3⟩ | h') | h'
    · obtain ⟨y, hy, hy'⟩ := h j h1 h2
      exact h3 y hy hy'
    · have := h' x hx; omega
    · exact (h' x hx).2 hx'
  let i : Fin (n + 2 + 1) := ⟨n + 1, by omega⟩
  refine toggle (A4 n) A4_down i _ (A3 n) φ rfl (fun S hS => ?_) A3_down hφ ?_ ?_
  · exact mem_A4.2 ((mem_A3.1 hS).imp id fun h x hx => (h x hx).1)
  · intro T hT hT'
    obtain ⟨h1, h2, ⟨x, hx, hx'⟩⟩ := key T hT hT'
    refine ⟨⟨mem_A4.2 (Or.inr fun w hw => ?_), key' _ (fun j hj1 hj2 => ?_)
      ⟨x, Finset.mem_insert_of_mem hx, hx'⟩⟩, key' _ (fun j hj1 hj2 => ?_)
      ⟨x, Finset.mem_erase.2 ⟨?_, hx⟩, hx'⟩⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [i]; omega
      · exact h1 w hw
    · obtain ⟨y, hy, hy'⟩ := h2 j hj1 hj2
      exact ⟨y, Finset.mem_insert_of_mem hy, hy'⟩
    · obtain ⟨y, hy, hy'⟩ := h2 j hj1 hj2
      refine ⟨y, Finset.mem_erase.2 ⟨?_, hy⟩, hy'⟩
      rintro rfl
      simp only [i] at hy'
      omega
    · rintro rfl
      simp only [i] at hx'
      omega
  · intro T hT hT' hi
    obtain ⟨h1, h2, ⟨x, hx, hx'⟩⟩ := key T hT hT'
    obtain ⟨a, ha, ha'⟩ := h2 (n - 1) (by omega) (by omega)
    have hai : a < i := Fin.lt_def.2 (by simp only [i]; omega)
    have hix : i < x := Fin.lt_def.2 (by simp only [i]; omega)
    have hP : P1 n {a, i, x} := by
      refine ⟨Or.inr fun v hv => ?_, 1, by omega, by omega, fun v hv => ?_⟩ <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> (try simp only [i]) <;> omega
    have hA0 : ({a, i, x} : Finset (Fin (n + 2 + 1))) ∈ A0 n := mem_A0.2 (Or.inl hP)
    refine ⟨a, x, hai, hix, ha, hx, fun c hc hci => ?_, fun c hc hci => ?_,
      mem_A3.2 (Or.inl (Or.inl ⟨1, le_rfl, by omega, fun v hv => ?_⟩)), ?_⟩
    · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci
      have := h1 c hc; omega
    · rw [Fin.lt_def] at hci; rw [Fin.le_def]; simp only [i] at hci; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> (try simp only [i]) <;> omega
    · rw [hφ' _ _ (by rw [im_tri]; exact hA0),
        φ₀_P1 hn f hf _ (by rw [im_tri]; exact hP)]
      refine thin_of_right hn f hX _ ?_
      ext
      change min (n + 1) n = min (x : ℕ) n
      omega

lemma A0_sub_A2 (hn : 2 < n) : A0 n ⊆ A2 n := by
  intro S hS
  rcases mem_A0.1 hS with ⟨-, j, h1, h2, h3⟩ | h
  · rcases h2.lt_or_eq with h2 | rfl
    · exact mem_A2.2 (Or.inl ⟨j, h1, h2, fun x hx h' => h3 x hx (by omega)⟩)
    · exact mem_A2.2 (Or.inr fun x hx => by have := h3 x hx; omega)
  · exact mem_A2.2 (Or.inl ⟨2, by omega, by omega, fun x hx => by have := h x hx; omega⟩)

end Main

end A461820

theorem OMA.solution : type_of% @OMA.S_mo_461820.main := by
  intro X hX n hn f hf hf'
  obtain ⟨φ₁, h₁, h₁'⟩ := A461820.step₁ hn f hX hf hf'
  obtain ⟨φ₂, h₂, h₂'⟩ := A461820.step₂ hn f hX hf φ₁ h₁ h₁'
  have g₂ : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), A461820.im α ∈ A461820.A0 n →
      φ₂ k α = A461820.φ₀ hn f k α := fun k α h =>
    (h₂' k α (A461820.mem_A1.2 (Or.inl (A461820.mem_A0.1 h)))).trans (h₁' k α h)
  obtain ⟨φ₃, h₃, h₃'⟩ := A461820.step₃ hn f hX φ₂ h₂ g₂
  have g₃ : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), A461820.im α ∈ A461820.A0 n →
      φ₃ k α = A461820.φ₀ hn f k α := fun k α h =>
    (h₃' k α (A461820.A0_sub_A2 hn h)).trans (g₂ k α h)
  obtain ⟨φ₄, h₄, h₄'⟩ := A461820.step₄ hn f hX hf φ₃ h₃ g₃
  have g₄ : ∀ k (α : Fin (k + 1) →o Fin (n + 2 + 1)), A461820.im α ∈ A461820.A0 n →
      φ₄ k α = A461820.φ₀ hn f k α := fun k α h =>
    (h₄' k α (A461820.mem_A3.2 (Or.inl (A461820.mem_A2.1 (A461820.A0_sub_A2 hn h))))).trans
      (g₃ k α h)
  refine ⟨yonedaEquiv.symm (φ₄ n (A461820.e₄ n)), ?_⟩
  ext K t
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).1 t.2
  rw [Set.mem_union, not_or, Set.mem_singleton_iff, Fin.ext_iff] at hj
  have hj' : ∀ i, (stdSimplex.asOrderHom t.1 i : ℕ) ≠ j := fun i hi => hj.1 ⟨i, Fin.ext hi⟩
  have hj0 : (j : ℕ) ≠ 0 := hj.2
  have hmin : ∀ i : Fin (n + 1), min (A461820.e₄ n i : ℕ) n = i := by
    intro i
    rw [A461820.e₄_val]
    split <;> omega
  have hP : A461820.P1 n (A461820.im ((A461820.e₄ n).comp (stdSimplex.asOrderHom t.1))) := by
    refine ⟨Or.inl fun x hx => ?_, j, by omega, by omega, fun x hx => ?_⟩
    · obtain ⟨i, rfl⟩ := A461820.mem_im.1 hx
      change (A461820.e₄ n (stdSimplex.asOrderHom t.1 i) : ℕ) ≠ n + 1
      rw [A461820.e₄_val]
      split <;> omega
    · obtain ⟨i, rfl⟩ := A461820.mem_im.1 hx
      change min (A461820.e₄ n (stdSimplex.asOrderHom t.1 i) : ℕ) n ≠ j
      rw [hmin]
      exact hj' i
  have h1 := h₄ _ _ (stdSimplex.asOrderHom t.1) (A461820.e₄ n) (A461820.mem_A4.2 (Or.inr fun x hx => by
    obtain ⟨i, rfl⟩ := A461820.mem_im.1 hx
    rw [A461820.e₄_val]
    split <;> omega))
  have h2 := (g₄ _ _ (A461820.mem_A0.2 (Or.inl hP))).trans (A461820.φ₀_P1 hn f hf _ hP)
  have h3 : (A461820.r n).comp ((A461820.e₄ n).comp (stdSimplex.asOrderHom t.1)) =
      stdSimplex.asOrderHom t.1 := by
    ext i
    exact hmin _
  rw [h3, A461820.F_eq hn f _ t.2] at h2
  exact h1.symm.trans h2
