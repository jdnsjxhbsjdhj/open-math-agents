import OMAReductions.R_mo_407089_R1

/-!
Credit: @ihor-sokoliuk. Greedily remove a₀−2 maximum sets avoiding
color zero. Every zero-free set left over admits disjoint systems of
representatives in all the removed layers, using only edges of color zero.
Extension forces monochromatic near cliques with those representatives.
-/

namespace OMA.R_mo_407089_R1_H2_R1

open Finset OMA.S_mo_407089
open scoped Classical

/-- Exchange into a largest zero-free set gives a matching along zero edges. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) (c : Sym2 V → Fin (k+1)) (U S : Finset V),
    let free := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
    S ⊆ U → free S → (∀ A ⊆ U, free A → A.card ≤ S.card) →
    ∀ T ⊆ U, Disjoint T S → free T →
      ∃ f : T → V, Function.Injective f ∧ ∀ x, f x ∈ S ∧ c s(x.val,f x) = 0

/-- Residual vertex coloring problem. After removing short disjoint
zero-free layers, avoid the nonzero near cliques which have simultaneous
systems of distinct representatives in all layers. A private neighborhood
in a layer is allowed at most a₀−2 vertices. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin (m+2) → ℕ), (∀ i, 2 ≤ a i) → 4 ≤ a 0 →
    let V := Fin (ramsey a-1)
    let L := ramsey (fun j : Fin (m+1) => a j.succ) - 1
    let J := Fin (a 0-2)
    ∀ c : Sym2 V → Fin (m+2),
    let mono := fun (i : Fin (m+2)) (T : Finset V) =>
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i
    let free := fun T : Finset V => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) ≠ 0
    (∀ i (T : Finset V), T.card = a i → ¬mono i T) →
    (∀ i v, ∃ T : Finset V, v ∈ T ∧ T.card = a i-1 ∧ mono i T) →
    (∀ A S : Finset V, A.card+2 = a 0 → mono 0 A → Disjoint A S →
      (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < L) →
    ∀ B : J → Finset V, (∀ j, free (B j) ∧ (B j).card < L) →
      (∀ j k, j ≠ k → Disjoint (B j) (B k)) →
      (∀ j k, j < k → (B k).card ≤ (B j).card) →
      (∀ j (x : V), x ∈ B j → ∀ W : Finset V,
        (∀ k, k ≤ j → Disjoint W (B k)) →
        (∀ v ∈ W, ∀ u ∈ B j, c s(v,u) = 0 → u = x) → W.card+2 ≤ a 0) →
      ∃ f : V → Fin (m+2), (∀ v, f v ≠ 0) ∧
        ∀ i, i ≠ 0 → ∀ T : Finset V, T.card = a i-1 → mono i T →
          (∀ j, Disjoint T (B j)) →
          (∃ g : J × T → V, Function.Injective g ∧
            ∀ z, g z ∈ B z.1 ∧ c s(z.2.val,g z) = 0) → ¬ (∀ v ∈ T, f v = i)

lemma maximum {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (U : Finset V) :
    let free := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
    ∃ S ⊆ U, free S ∧ ∀ A ⊆ U, free A → A.card ≤ S.card := by
  intro free
  have ne : (U.powerset.filter free).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [free]⟩⟩
  obtain ⟨S, mem, big⟩ := exists_max_image _ card ne
  obtain ⟨sub, ok⟩ := mem_filter.mp mem
  exact ⟨S, mem_powerset.mp sub, ok, fun A hA good =>
    big A (mem_filter.mpr ⟨mem_powerset.mpr hA, good⟩)⟩

/-- Vertices with only one possible representative form, together with
that representative, a zero clique. The one- and two-point cases of Hall
are enough for this bound. -/
lemma private_bound {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (r : ℕ)
    (avoid : ∀ A : Finset V, A.card = r →
      ¬ (∀ v ∈ A, ∀ u ∈ A, v ≠ u → c s(v,u) = 0))
    (W S : Finset V) (x : V) (hx : x ∈ S) (apart : Disjoint W S)
    (only : ∀ v ∈ W, ∀ u ∈ S, c s(v,u) = 0 → u = x)
    (matchable : ∀ T ⊆ W, (∀ v ∈ T, ∀ u ∈ T, v ≠ u → c s(v,u) ≠ 0) →
      ∃ f : T → V, Function.Injective f ∧ ∀ v, f v ∈ S ∧ c s(v.val,f v) = 0) :
    W.card + 2 ≤ r := by
  have cross (v) (hv : v ∈ W) : c s(v,x) = 0 := by
    obtain ⟨f, _, good⟩ := matchable {v} (singleton_subset_iff.mpr hv) (by simp)
    let t : ↥({v} : Finset V) := ⟨v, by simp⟩
    have eq := only v hv (f t) (good t).1 (good t).2
    rw [← eq]
    exact (good t).2
  have pairs (v) (hv : v ∈ W) (u) (hu : u ∈ W) (ne : v ≠ u) : c s(v,u) = 0 := by
    by_contra bad
    have sub : ({v,u} : Finset V) ⊆ W := insert_subset hv (singleton_subset_iff.mpr hu)
    have free : ∀ a ∈ ({v,u} : Finset V), ∀ b ∈ ({v,u} : Finset V),
        a ≠ b → c s(a,b) ≠ 0 := by
      simp only [mem_insert, mem_singleton]
      rintro a (rfl|rfl) b (rfl|rfl) h
      · exact (h rfl).elim
      · exact bad
      · rw [Sym2.eq_swap]
        exact bad
      · exact (h rfl).elim
    obtain ⟨f, inj, good⟩ := matchable _ sub free
    have eq (z) : f z = x := only z.val (sub z.property) _ (good z).1 (good z).2
    exact ne (congrArg Subtype.val (inj ((eq ⟨v, by simp⟩).trans (eq ⟨u, by simp⟩).symm)))
  have clique : ∀ v ∈ insert x W, ∀ u ∈ insert x W, v ≠ u → c s(v,u) = 0 := by
    intro v hv u hu ne
    rcases mem_insert.mp hv with rfl | hvw
    · have hu' := (mem_insert.mp hu).resolve_left (Ne.symm ne)
      rw [Sym2.eq_swap]
      exact cross u hu'
    rcases mem_insert.mp hu with rfl | huw
    · exact cross v hvw
    exact pairs v hvw u huw ne
  by_contra! small
  have xout : x ∉ W := fun h => disjoint_left.mp apart h hx
  have enough : r ≤ (insert x W).card := by rw [card_insert_of_notMem xout]; omega
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq enough
  exact avoid A size (fun v hv u hu ne => clique v (sub hv) u (sub hu) ne)

/-- Assemble the layerwise injections into one map. Thus the union of
the layers contains at least |J|·|T| distinct zero-neighbors of T. -/
lemma assemble {J V : Type} {k : ℕ} {c : Sym2 V → Fin (k+1)} (B : J → Finset V)
    (sep : ∀ j l, j ≠ l → Disjoint (B j) (B l)) (T : Finset V)
    (maps : ∀ j, ∃ f : T → V, Function.Injective f ∧
      ∀ z, f z ∈ B j ∧ c s(z.val,f z) = 0) :
    ∃ g : J × T → V, Function.Injective g ∧
      ∀ z, g z ∈ B z.1 ∧ c s(z.2.val,g z) = 0 := by
  choose f inj good using maps
  refine ⟨fun z => f z.1 z.2, ?_, fun z => good _ _⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  change f i x = f j y at eq
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (good i x).1 (eq.symm ▸ (good j y).1)
  subst j
  rw [inj i eq]

/-- Extension forces a nonzero near clique in the remaining vertices
for every labeling by nonzero colors. -/
lemma force {k : ℕ} {V : Type} (a : Fin (k+1) → ℕ) (ha : 2 ≤ a 0)
    (c : Sym2 V → Fin (k+1))
    (extn : ∀ g : V → Fin (k+1), ∃ (i : Fin (k+1)) (T : Finset V),
      T.card = a i-1 ∧ (∀ x ∈ T, g x = i) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)
    (B : Fin (a 0-2) → Finset V)
    (free : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, x ≠ y → c s(x,y) ≠ 0)
    (f : V → Fin (k+1)) (nz : ∀ v, f v ≠ 0) :
    ∃ i, i ≠ 0 ∧ ∃ T : Finset V, T.card = a i-1 ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i) ∧
      (∀ j, Disjoint T (B j)) ∧ ∀ x ∈ T, f x = i := by
  let g := fun x => if ∃ j, x ∈ B j then (0 : Fin (k+1)) else f x
  obtain ⟨i,T,size,label,mono⟩ := extn g
  have ne : i ≠ 0 := by
    rintro rfl
    have cover (x : T) : ∃ j, x.val ∈ B j := by
      by_contra bad
      have h := label x.val x.property
      rw [show g x.val = f x.val from if_neg bad] at h
      exact nz x.val h
    choose index hi using cover
    have inj : Function.Injective index := by
      intro x y eq
      apply Subtype.ext
      by_contra diff
      exact free (index x) _ (hi x) _ (eq.symm ▸ hi y) diff
        (mono _ x.property _ y.property diff)
    have bound := Fintype.card_le_of_injective index inj
    rw [Fintype.card_coe, Fintype.card_fin] at bound
    omega
  have out (x) (hx : x ∈ T) : ¬ ∃ j, x ∈ B j := by
    intro hit
    exact ne ((label _ hx).symm.trans (if_pos hit))
  refine ⟨i, ne, T, size, mono, fun j => disjoint_left.mpr ?_, ?_⟩
  · exact fun x hx hit => out x hx ⟨j, hit⟩
  · intro x hx
    exact (show g x = f x from if_neg (out _ hx)).symm.trans (label _ hx)

theorem main : H1 → H2 → OMA.R_mo_407089_R1.H2 := by
  intro hall label m hm a ha h0 c avoid extn root short
  let V := Fin (ramsey a-1)
  let J := Fin (a 0-2)
  let L := ramsey (fun j : Fin (m+1) => a j.succ) - 1
  let free := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
  by_contra none
  have upper (A : Finset V) (h : free A) : A.card < L := by
    by_contra! large
    obtain ⟨D, sub, sz⟩ := exists_subset_card_eq large
    exact none ⟨D, sz, fun x hx y hy ne => h x (sub hx) y (sub hy) ne⟩
  have pickable (U : Finset V) : ∃ A ⊆ U, free A ∧ ∀ D ⊆ U, free D → D.card ≤ A.card :=
    maximum c U
  choose pick inside ok big using pickable
  let R : ℕ → Finset V := Nat.rec (motive := fun _ => Finset V) univ
    (fun _ U => U \ pick U)
  let B : J → Finset V := fun j => pick (R j.val)
  have step (i : ℕ) : R (i+1) = R i \ pick (R i) := rfl
  have dec : Antitone R :=
    antitone_nat_of_succ_le (fun i => by rw [step]; exact sdiff_subset)
  have freeB (j : J) : free (B j) := ok _
  have nested (j k : J) (lt : j < k) : B k ⊆ R (j.val+1) :=
    Subset.trans (inside (R k.val)) (dec (show j.val+1 ≤ k.val from lt))
  have apart (j k : J) (lt : j < k) : Disjoint (B j) (B k) := by
    apply disjoint_left.mpr
    intro x hx hy
    have sub := nested j k lt hy
    rw [step] at sub
    exact (mem_sdiff.mp sub).2 hx
  have sep (j k : J) (ne : j ≠ k) : Disjoint (B j) (B k) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact apart _ _ lt
    · exact (apart _ _ gt).symm
  have sizes (j k : J) (lt : j < k) : (B k).card ≤ (B j).card :=
    big (R j.val) (B k) (Subset.trans (inside (R k.val)) (dec (le_of_lt lt))) (freeB k)
  have untouched (T : Finset V) (i : ℕ)
      (out : ∀ j : J, j.val < i → Disjoint T (B j)) (hi : i ≤ a 0-2) : T ⊆ R i := by
    induction i with
    | zero => exact subset_univ _
    | succ i ih =>
      have sub := ih (fun j hj => out j (by omega)) (by omega)
      rw [step]
      intro v hv
      exact mem_sdiff.mpr ⟨sub hv, disjoint_left.mp
        (out ⟨i, hi⟩ (by simp)) hv⟩
  have maps (j : J) (T : Finset V) (out : ∀ k, k ≤ j → Disjoint T (B k))
      (ft : free T) :
      ∃ f : T → V, Function.Injective f ∧ ∀ z, f z ∈ B j ∧ c s(z.val,f z) = 0 := by
    have sub := untouched T j.val (fun k hk => out k (le_of_lt hk)) j.isLt.le
    exact hall (m+1) V c (R j.val) (B j) (inside _) (freeB j) (big _) T sub
      (out j le_rfl) ft
  have thin (j : J) (x : V) (hx : x ∈ B j) (W : Finset V)
      (out : ∀ k, k ≤ j → Disjoint W (B k))
      (only : ∀ v ∈ W, ∀ u ∈ B j, c s(v,u) = 0 → u = x) : W.card+2 ≤ a 0 := by
    apply private_bound c (a 0) (avoid 0) W (B j) x hx (out j le_rfl) only
    exact fun T sub => maps j T (fun k hk => (out k hk).mono_left sub)
  obtain ⟨f, nz, safe⟩ := label m hm a ha h0 c avoid root short B
    (fun j => ⟨freeB j, upper _ (freeB j)⟩) sep sizes thin
  obtain ⟨i, ne, T, size, mono, out, same⟩ :=
    force a (ha 0) c extn B freeB f nz
  have ft : free T := fun v hv u hu diff e => ne ((mono _ hv _ hu diff).symm.trans e)
  have combined := assemble (c := c) B sep T
    (fun j => maps j T (fun k _ => out k) ft)
  exact safe i ne T size mono out combined same

end OMA.R_mo_407089_R1_H2_R1
