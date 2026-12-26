import OMAReductions.R_opg_strong_colorability_R4

/-!
# A third block and a cut obstruction for the wide case

Source: https://www.openproblemgarden.org/op/strong_colorability
Credit: @MonMothma1ABY

We use the edge-minimal setup of #290051. Every block cut separating a
single conflict admits a full rectangle of crossing color pairs. This
follows by applying Hall's theorem to a permutation on the whole side.

Fix a color β absent at both endpoints. Minimize the number of edges
between the conflict color and β while preserving these absences. A
directed reachability argument produces a third holder z of the conflict
color with r ≥ 2 neighbors colored β. At least D+r−2 other colors are
available at z. Each has to be present in its block. Either every such
row sees the conflict color, or one row avoiding it has at least r
neighbors of color β as well. The two cases are the remaining questions.
-/

namespace OMA.R_opg_strong_colorability_R4_H1_R1
open Finset

section

/-- Apply Hall's theorem to recoloring a whole side of a separating
cut by one permutation of colors. Every diagonal entry except the
conflict color is allowed, so any deficient set of rows has exactly
its own nonconflict colors available in total. This extends the
single-block Hall argument of @zxcipo753 in reduction R4.
-/
lemma cut_matrix {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {p : V → V} {R : V → V → Prop} {c : V → Fin (2 * D)} {x y : V}
    (sym : ∀ i j, R i j → R j i)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (eq : c x = c y)
    (sole : ∀ u v, R u v → c u = c v → (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (bad : ¬∃ d : V → Fin (2 * D),
      (∀ i j, p i = p j → d i = d j → i = j) ∧ ∀ i j, R i j → d i ≠ d j)
    (A : Set V) (ax : p x ∈ A) (ay : p y ∉ A) :
    ∃ L : Finset (Fin (2 * D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
      ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b := by
  classical
  let crosses (a b : Fin (2 * D)) :=
    ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b
  let allowed (a : Fin (2 * D)) := univ.filter fun b => ¬ crosses a b
  have fail : ¬ ∀ L : Finset (Fin (2 * D)), L.card ≤ (L.biUnion allowed).card := by
    intro hall
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
    let d (i : V) := if p i ∈ A then f (c i) else c i
    have across (i j : V) (hi : p i ∈ A) (hj : p j ∉ A) (e : R i j)
        (same : d i = d j) : False := by
      have he : f (c i) = c j := by simpa [d, hi, hj] using same
      exact (mem_filter.mp (hf (c i))).2 ⟨i, j, hi, hj, e, rfl, he.symm⟩
    have within (i j : V) (h : p i ∈ A ↔ p j ∈ A) (e : R i j)
        (same : c i = c j) : False := by
      rcases sole i j e same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ay (h.mp ax)
      · exact ay (h.mpr ax)
    apply bad
    refine ⟨d, ?_, ?_⟩
    · intro i j hp same
      apply bc i j hp
      by_cases hj : p j ∈ A
      · exact inj (by simpa [d, hp, hj] using same)
      · simpa [d, hp, hj] using same
    intro i j e same
    by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
    · exact within i j (iff_of_true hi hj) e (inj (by simpa [d, hi, hj] using same))
    · exact across i j hi hj e same
    · exact across j i hj hi (sym i j e) same.symm
    · exact within i j (iff_of_false hi hj) e (by simpa [d, hi, hj] using same)
  push Not at fail
  obtain ⟨L,hL⟩ := fail
  have sub : L.erase (c x) ⊆ L.biUnion allowed := by
    intro a ha
    obtain ⟨ne, mem⟩ := mem_erase.mp ha
    refine mem_biUnion.mpr ⟨a, mem, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rintro ⟨i,j,_,_,e,hi,hj⟩
    rcases sole i j e (hi.trans hj.symm) with h | h
    · exact ne (hi.symm.trans (congrArg c h.1))
    · exact ne (hi.symm.trans ((congrArg c h.1).trans eq.symm))
  have le := card_le_card sub
  have hx : c x ∈ L := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at le
    omega
  have range_eq : L.erase (c x) = L.biUnion allowed := by
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hx]
    omega
  refine ⟨L, hx, ?_⟩
  intro a ha b hb
  by_contra hn
  have hmem : b ∈ L.biUnion allowed :=
    mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  rw [← range_eq] at hmem
  obtain ⟨ne, mem⟩ := mem_erase.mp hmem
  exact hb.elim (fun h => h mem) ne

end

section

/-- Orient the two-colored edges from β toward the conflict color, contracting
each block. Both endpoint blocks have no incoming edges. The cut of blocks
reachable from the first endpoint must therefore admit an entering edge,
giving a second predecessor at a reachable block. -/
lemma third_holder {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {p : V → V}
    {R : V → V → Prop} {c : V → Fin (2*D)} {x y : V} {β : Fin (2*D)}
    (sym : ∀ i j, R i j → R j i) (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (pxy : p x ≠ p y) (eq : c x = c y) (ne : β ≠ c x)
    (hx : ∀ v, R x v → c v ≠ β) (hy : ∀ v, R y v → c v ≠ β)
    (link : ∀ A : Set V, p x ∈ A → p y ∉ A → ∃ u v, p u ∈ A ∧ p v ∉ A ∧ R u v ∧
      ((c u = c x ∧ c v = β) ∨ (c u = β ∧ c v = c x))) :
    ∃ z a b, c z = c x ∧ p z ≠ p x ∧ p z ≠ p y ∧ R z a ∧ R z b ∧
      a ≠ b ∧ c a = β ∧ c b = β := by
  let E : V → V → Prop := fun i j =>
    ∃ a z, p a = i ∧ p z = j ∧ R z a ∧ c a = β ∧ c z = c x ∧ c a ≠ c z
  let A : Set V := {j | Relation.ReflTransGen E (p x) j}
  have ax : p x ∈ A := Relation.ReflTransGen.refl
  have ay : p y ∉ A := by
    intro h
    rcases Relation.ReflTransGen.cases_tail h with e | ⟨i, _, a, z, _, hz, za, ca, cz, _⟩
    · exact pxy e.symm
    · have zy := bc z y hz (cz.trans eq)
      subst z
      exact hy a za ca
  obtain ⟨u, v, au, av, uv, ⟨cu, cv⟩ | ⟨cu, cv⟩⟩ := link A ax ay
  · have ux : p u ≠ p x := by
      intro h
      exact hx v ((bc u x h cu) ▸ uv) cv
    rcases Relation.ReflTransGen.cases_tail au with e | ⟨i, ai, a, z, ha, hz, za, ca, cz, _⟩
    · exact (ux e).elim
    · have zu := bc z u hz (cz.trans cu.symm)
      subst z
      have va : v ≠ a := by
        rintro rfl
        exact av (ha.symm ▸ (show i ∈ A from ai))
      exact ⟨u, v, a, cu, ux, fun h => ay (h ▸ au), uv, za, va, cv, ca⟩
  · have e : E (p u) (p v) :=
      ⟨u, v, rfl, rfl, sym _ _ uv, cu, cv, fun h => ne (cu.symm.trans (h.trans cv))⟩
    exact (av (Relation.ReflTransGen.tail au e)).elim

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {p : V → V}
  {R : V → V → Prop} [DecidableRel R] {c : V → Fin (2*D)}
  {x y z : V} {β : Fin (2*D)}

/-- The endpoint palettes share the defect color, so their union misses
at least one of the available colors. -/
lemma common_missing {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {R : V → V → Prop} [DecidableRel R] {c : V → Fin (2*D)} {x y : V}
    (deg : ∀ i, (univ.filter (R i)).card ≤ D)
    (xy : R x y) (yx : R y x) (eq : c x = c y) :
    ∃ b : Fin (2*D), b ≠ c x ∧ (∀ v, R x v → c v ≠ b) ∧ ∀ v, R y v → c v ≠ b := by
  let X := (univ.filter (R x)).image c
  let Y := (univ.filter (R y)).image c
  have hx : c x ∈ X := mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, xy⟩, eq.symm⟩
  have hy : c x ∈ Y := mem_image_of_mem c (mem_filter.mpr ⟨mem_univ _, yx⟩)
  have pos : 0 < (X ∩ Y).card := card_pos.mpr ⟨c x, mem_inter.mpr ⟨hx,hy⟩⟩
  have sx : X.card ≤ D := card_image_le.trans (deg x)
  have sy : Y.card ≤ D := card_image_le.trans (deg y)
  have small : (X ∪ Y).card < Fintype.card (Fin (2*D)) := by
    rw [Fintype.card_fin]
    have := card_union_add_card_inter X Y
    omega
  obtain ⟨b, hb⟩ := exists_mem_notMem_of_card_lt_card (show (X ∪ Y).card < univ.card by
    rwa [card_univ])
  have out := hb.2
  refine ⟨b, ?_, ?_, ?_⟩
  · rintro rfl
    exact out (mem_union_left _ hx)
  · intro v hv he
    exact out (mem_union_left _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, he⟩))
  · intro v hv he
    exact out (mem_union_right _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, he⟩))

/-- Repetitions of β save one palette position each after the first.
We also reserve the defect color, whether or not it occurs. -/
lemma many_missing (deg : ∀ i, (univ.filter (R i)).card ≤ D)
    (h : 2 ≤ (univ.filter fun j => R z j ∧ c j = β).card) :
    D + (univ.filter fun j => R z j ∧ c j = β).card ≤
      (univ.filter fun t : Fin (2*D) => t ≠ c x ∧ ∀ i, R z i → c i ≠ t).card + 2 := by
  let N := univ.filter (R z)
  let B := univ.filter fun j => R z j ∧ c j = β
  let P := insert (c x) (insert β ((N \ B).image c))
  have sub : B ⊆ N := fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  have size : P.card ≤ (N.card - B.card) + 2 := by
    have h₁ : P.card ≤ (insert β ((N \ B).image c)).card + 1 := card_insert_le _ _
    have h₂ := card_insert_le β ((N \ B).image c)
    have h₃ : ((N \ B).image c).card ≤ N.card - B.card := by
      rw [← card_sdiff_of_subset sub]
      exact card_image_le
    omega
  have missing : Pᶜ ⊆ (univ.filter fun t : Fin (2*D) => t ≠ c x ∧ ∀ i, R z i → c i ≠ t) := by
    intro t ht
    have out := mem_compl.mp ht
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rintro rfl
      exact out (mem_insert_self _ _)
    · intro i hi he
      apply out
      apply mem_insert_of_mem
      by_cases hb : c i = β
      · exact mem_insert.mpr (.inl (he.symm.trans hb))
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩,
          fun ib => hb (mem_filter.mp ib).2.2⟩, he⟩
  have lower := card_le_card missing
  rw [card_compl, Fintype.card_fin] at lower
  have sb : B.card ≤ N.card := card_le_card sub
  have sn : N.card ≤ D := deg z
  change D + B.card ≤ _
  have hb : 2 ≤ B.card := h
  omega

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} [DecidableRel R]
  {c : V → Fin (2*D)} {x y z v : V} {β : Fin (2*D)}

-- The swap keeps the beta class fixed and transfers one contribution
-- to the count of edges between colors from z to v.
lemma low_swap (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y) (pv : p v = p z)
    (cv : c v ≠ c x) (nb : c v ≠ β) (na : c x ≠ β)
    (az : ∀ i, R z i → c i ≠ c v) (av : ∀ i, R v i → c i ≠ c x)
    (lower : (univ.filter fun i => R v i ∧ c i = β).card <
      (univ.filter fun i => R z i ∧ c i = β).card) :
    ∃ d : V → Fin (2*D), d x = c x ∧ d y = c y ∧ (∀ i, d i = β ↔ c i = β) ∧
      (∀ i j, p i = p j → d i = d j → i = j) ∧
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) ∧
      (∑ i : V, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0) <
      (∑ i : V, if c i = c x then (univ.filter fun j => R i j ∧ c j = β).card else 0) := by
  let e := Equiv.swap z v
  let d := c ∘ e
  have dz : d z = c v := by simp [d, e]
  have dv : d v = c x := by simp [d, e, cz]
  have off (i : V) (iz : p z ≠ p i) : d i = c i := by
    have nz : i ≠ z := fun h => iz (congrArg p h.symm)
    have nv : i ≠ v := fun h => iz (pv.symm.trans (congrArg p h.symm))
    simp [d, e, Equiv.swap_apply_of_ne_of_ne nz nv]
  have beta (i : V) : d i = β ↔ c i = β := by
    by_cases iz : i = z
    · simp [iz, dz, nb, cz, na]
    by_cases iv : i = v
    · simp [iv, dv, nb, na]
    simp [d, e, Equiv.swap_apply_of_ne_of_ne iz iv]
  have block (i : V) : p (e i) = p i := by
    by_cases iz : i = z
    · simp [e, iz, pv]
    by_cases iv : i = v
    · simp [e, iv, pv]
    simp [e, Equiv.swap_apply_of_ne_of_ne iz iv]
  have same (i j : V) (ij : R i j) (eq : d i = d j) : d i = c i := by
    by_cases iz : i = z
    · subst i
      exact (az j ij ((off j (sep _ _ ij)).symm.trans (eq.symm.trans dz))).elim
    by_cases iv : i = v
    · subst i
      have nj : p z ≠ p j := fun h => sep v j ij (pv.trans h)
      exact (av j ij ((off j nj).symm.trans (eq.symm.trans dv))).elim
    simp [d, e, Equiv.swap_apply_of_ne_of_ne iz iv]
  refine ⟨d, off x zx, off y zy, beta, ?_, ?_, ?_⟩
  · intro i j hp eq
    exact e.injective (bc _ _ (by rw [block, block, hp]) eq)
  · intro i j ij eq
    exact sole i j ij ((same i j ij eq).symm.trans
      (eq.trans (same j i (sym i j ij) eq.symm)))
  · let cost (i : V) := (univ.filter fun j => R i j ∧ c j = β).card
    let old (i : V) := if c i = c x then cost i else 0
    simp only [beta]
    change (∑ i, if d i = c x then cost i else 0) < ∑ i, old i
    rw [← Equiv.sum_comp e old]
    have drops : (if d v = c x then cost v else 0) < old (e v) := by
      simpa [old, cost, e, dv, cz] using lower
    apply sum_lt_sum _ ⟨v, mem_univ _, drops⟩
    intro i _
    by_cases iz : i = z
    · simp [iz, dz, cv]
    by_cases iv : i = v
    · exact iv.symm ▸ drops.le
    simp [d, old, e, Equiv.swap_apply_of_ne_of_ne iz iv]

end

/-- All replacement rows in the third block meet the conflict color. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 2 ≤ D →
    ∀ (p : V → V) (R : V → V → Prop) [DecidableRel R],
    let N := fun i => univ.filter (R i)
    let B := fun c : V → Fin (2*D) => ∀ i j, p i = p j → c i = c j → i = j
    let E := fun x y (c : V → Fin (2*D)) => B c ∧ c x = c y ∧
      ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)
    (∀ a, (univ.filter fun v => p v = a).card ≤ 2*D) →
    (∀ i j, R i j → R j i) → (∀ i j, R i j → p i ≠ p j) →
    (∀ i, (N i).card ≤ D) → (∀ x y, R x y → ∃ c, E x y c) →
    (∀ x y, R x y → ∀ c, E x y c → ∀ A : Set V, p x ∈ A → p y ∉ A →
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b) →
    ∀ x y, R x y →
    (∃ (d : V → Fin (2*D)) (S : Finset V) (T : Finset (Fin (2*D))), E x y d ∧ x ∈ S ∧ d x ∈ T ∧ S.card + T.card = 2*D+1 ∧
      (∀ i ∈ S, p i = p x ∧ T ⊆ (N i).image d) ∧ (S.erase x).image d = Tᶜ ∧ D+2 ≤ S.card) →
    ∀ c, E x y c → ∀ β, β ≠ c x → (∀ i, R x i → c i ≠ β) → (∀ i, R y i → c i ≠ β) →
    (let w := fun d : V → Fin (2*D) =>
        ∑ i : V, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0
     ∀ d, E x y d → d x = c x → (∀ i, R x i → d i ≠ β) →
       (∀ i, R y i → d i ≠ β) → w c ≤ w d) →
    ∀ z, c z = c x → p z ≠ p x → p z ≠ p y →
    let M := fun v => (univ.filter fun i => R v i ∧ c i = β).card
    let F := univ.filter fun t : Fin (2*D) => t ≠ c x ∧ ∀ i, R z i → c i ≠ t
    2 ≤ M z → D + M z ≤ F.card + 2 →
    (∀ t ∈ F, ∃ v, p v = p z ∧ c v = t ∧ ((∃ i, R v i ∧ c i = c x) ∨ M z ≤ M v)) →
    (∀ t ∈ F, ∃ v, p v = p z ∧ c v = t ∧ ∃ i, R v i ∧ c i = c x) →
    ∃ d, B d ∧ ∀ i j, R i j → d i ≠ d j

/-- Two rows in the third block have large β neighborhoods. One avoids the conflict color. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 2 ≤ D →
    ∀ (p : V → V) (R : V → V → Prop) [DecidableRel R],
    let N := fun i => univ.filter (R i)
    let B := fun c : V → Fin (2*D) => ∀ i j, p i = p j → c i = c j → i = j
    let E := fun x y (c : V → Fin (2*D)) => B c ∧ c x = c y ∧
      ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)
    (∀ a, (univ.filter fun v => p v = a).card ≤ 2*D) →
    (∀ i j, R i j → R j i) → (∀ i j, R i j → p i ≠ p j) →
    (∀ i, (N i).card ≤ D) → (∀ x y, R x y → ∃ c, E x y c) →
    (∀ x y, R x y → ∀ c, E x y c → ∀ A : Set V, p x ∈ A → p y ∉ A →
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b) →
    ∀ x y, R x y →
    (∃ (d : V → Fin (2*D)) (S : Finset V) (T : Finset (Fin (2*D))), E x y d ∧ x ∈ S ∧ d x ∈ T ∧ S.card + T.card = 2*D+1 ∧
      (∀ i ∈ S, p i = p x ∧ T ⊆ (N i).image d) ∧ (S.erase x).image d = Tᶜ ∧ D+2 ≤ S.card) →
    ∀ c, E x y c → ∀ β, β ≠ c x → (∀ i, R x i → c i ≠ β) → (∀ i, R y i → c i ≠ β) →
    (let w := fun d : V → Fin (2*D) =>
        ∑ i : V, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0
     ∀ d, E x y d → d x = c x → (∀ i, R x i → d i ≠ β) →
       (∀ i, R y i → d i ≠ β) → w c ≤ w d) →
    ∀ z, c z = c x → p z ≠ p x → p z ≠ p y →
    let M := fun v => (univ.filter fun i => R v i ∧ c i = β).card
    let F := univ.filter fun t : Fin (2*D) => t ≠ c x ∧ ∀ i, R z i → c i ≠ t
    2 ≤ M z → D + M z ≤ F.card + 2 →
    (∀ t ∈ F, ∃ v, p v = p z ∧ c v = t ∧ ((∃ i, R v i ∧ c i = c x) ∨ M z ≤ M v)) →
    (∃ v, p v = p z ∧ c v ∈ F ∧ (∀ i, R v i → c i ≠ c x) ∧ M z ≤ M v) →
    ∃ d, B d ∧ ∀ i j, R i j → d i ≠ d j

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R4.H1 := by
  classical
  intro first second V instV eqV D _hd p R fr x y xy d₀ df₀ S T _U _W rect _opp wide _hu
  let N := fun i => univ.filter (R i)
  let B := fun c : V → Fin (2*D) => ∀ i j, p i = p j → c i = c j → i = j
  let E := fun x y (c : V → Fin (2*D)) => B c ∧ c x = c y ∧
    ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  have deg : ∀ i, (N i).card ≤ D := fr.1.2.2.2
  have sym := fr.1.2.1
  have sep := fr.1.2.2.1
  have d0 : E x y d₀ := df₀
  change ∃ d, B d ∧ ∀ i j, R i j → d i ≠ d j
  by_contra bad
  have allcuts : ∀ a b, R a b → ∀ c, E a b c → ∀ A : Set V, p a ∈ A → p b ∉ A →
      ∃ L : Finset (Fin (2*D)), c a ∈ L ∧ ∀ s ∈ L, ∀ t, (t ∉ L ∨ t = c a) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = s ∧ c j = t :=
    fun a b _ c h => cut_matrix sym h.1 h.2.1 h.2.2 bad
  obtain ⟨β,hβ,hx₀,hy₀⟩ := common_missing deg xy (sym _ _ xy) d0.2.1
  let ok := fun c => E x y c ∧ c x = d₀ x ∧ (∀ i, R x i → c i ≠ β) ∧ (∀ i, R y i → c i ≠ β)
  let w := fun d : V → Fin (2*D) =>
    ∑ i : V, if d i = d₀ x then (univ.filter fun j => R i j ∧ d j = β).card else 0
  let C := univ.filter ok
  have cmem : d₀ ∈ C := mem_filter.mpr ⟨mem_univ _, d0, rfl, hx₀, hy₀⟩
  obtain ⟨c, hc, minimal⟩ := C.exists_min_image w ⟨_,cmem⟩
  obtain ⟨_,df,ex,hx,hy⟩ := mem_filter.mp hc
  have hb : β ≠ c x := by rwa [ex]
  have best : ∀ d, E x y d → d x = c x → (∀ i, R x i → d i ≠ β) →
      (∀ i, R y i → d i ≠ β) → w c ≤ w d :=
    fun d h he hx' hy' => minimal d (mem_filter.mpr ⟨mem_univ _,h,he.trans ex,hx',hy'⟩)
  have link := fr.2.2.2 x y xy c df β hb
  obtain ⟨z,a,b,cz,zx,zy,za,zb,ab,ca,cb⟩ :=
    third_holder sym df.1 (sep _ _ xy) df.2.1 hb hx hy link
  let M := fun v => (univ.filter fun i => R v i ∧ c i = β).card
  let F := univ.filter fun t : Fin (2*D) => t ≠ c x ∧ ∀ i, R z i → c i ≠ t
  have two : 2 ≤ M z := by
    have ha : a ∈ univ.filter (fun i => R z i ∧ c i = β) := mem_filter.mpr ⟨mem_univ _,za,ca⟩
    have hb' : b ∈ univ.filter (fun i => R z i ∧ c i = β) := mem_filter.mpr ⟨mem_univ _,zb,cb⟩
    exact one_lt_card.mpr ⟨a, ha, b, hb', ab⟩
  have miss : D + M z ≤ F.card + 2 := many_missing (x := x) deg two
  have hD : 2 ≤ D := two.trans ((card_le_card (show
      (univ.filter fun i => R z i ∧ c i = β) ⊆ N z from fun i hi =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)).trans (deg z))
  have available : ∀ t ∈ F, ∃ v, p v = p z ∧ c v = t := by
    intro t ht
    obtain ⟨_,htx,missing⟩ := mem_filter.mp ht
    by_contra absent
    let d := fun i => if i = z then t else c i
    have fixed (i : V) (ne : i ≠ z) : d i = c i := if_neg ne
    have only (j : V) (hj : p z = p j) (he : d z = d j) : z = j := by
      by_contra ne
      rw [fixed j (Ne.symm ne)] at he
      exact absent ⟨j,hj.symm,he.symm.trans (if_pos rfl)⟩
    have bc : B d := by
      intro i j hp he
      by_cases hi : i = z
      · subst i; exact only _ hp he
      by_cases hj : j = z
      · subst j; exact (only _ hp.symm he.symm).symm
      exact df.1 i j hp (by rwa [fixed i hi, fixed j hj] at he)
    have nonconf (j : V) (rz : R z j) : d z ≠ d j := by
      have jz : j ≠ z := fun h => sep z j rz (congrArg p h.symm)
      rw [fixed j jz]
      exact fun e => missing _ rz (e.symm.trans (if_pos rfl))
    have sole : ∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
      intro i j rij he
      by_cases hi : i = z
      · subst i; exact (nonconf _ rij he).elim
      by_cases hj : j = z
      · subst j; exact (nonconf _ (sym _ _ rij) he.symm).elim
      exact df.2.2 _ _ rij (by rwa [fixed i hi, fixed j hj] at he)
    have xd := fixed x (fun h => zx (congrArg p h.symm))
    have yd := fixed y (fun h => zy (congrArg p h.symm))
    have same (i : V) : d i = β ↔ c i = β := by
      by_cases h : i = z
      · subst i
        simp [d,cz,hb.symm,show t ≠ β from fun e => missing _ za (ca.trans e.symm)]
      rw [fixed i h]
    have low := best d ⟨bc, by rw [xd,yd,df.2.1], sole⟩ xd
      (fun i hi e => hx i hi ((same i).mp e)) (fun i hi e => hy i hi ((same i).mp e))
    apply (not_lt_of_ge low)
    unfold w
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = z
      · subst i
        simp [d,htx,← ex]
      · simp only [fixed i hi, same, le_refl]
    · refine ⟨z,mem_univ _,?_⟩
      rw [← ex, if_pos cz, if_neg (show d z ≠ c x from fun h => htx ((if_pos rfl).symm.trans h))]
      exact lt_of_lt_of_le (by decide : 0 < 2) two
  have conditions : ∀ t ∈ F, ∃ v, p v = p z ∧ c v = t ∧
      ((∃ i, R v i ∧ c i = c x) ∨ M z ≤ M v) := by
    intro t ht
    obtain ⟨v,pv,ct⟩ := available t ht
    refine ⟨v,pv,ct,?_⟩
    by_cases h : ∃ i, R v i ∧ c i = c x
    · exact Or.inl h
    right
    by_contra! lt
    subst t
    obtain ⟨_, hv, hz⟩ := mem_filter.mp ht
    obtain ⟨d,dx,dy,same,bd,sd,hcost⟩ := low_swap sym sep df.1 df.2.2 cz zx zy pv hv
      (fun e => hz a za (ca.trans e.symm)) hb.symm hz (fun i hi e => h ⟨i,hi,e⟩) lt
    apply (not_lt_of_ge (best d ⟨bd, by rw [dx,dy,df.2.1], sd⟩ dx
      (fun i hi e => hx i hi ((same i).mp e)) (fun i hi e => hy i hi ((same i).mp e))))
    unfold w
    rwa [← ex]
  have opt :
      let w' := fun d : V → Fin (2*D) =>
        ∑ i : V, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0
      ∀ d, E x y d → d x = c x → (∀ i, R x i → d i ≠ β) →
       (∀ i, R y i → d i ≠ β) → w' c ≤ w' d := by
    intro w' d he hdx ha hb'
    unfold w'
    rw [ex]
    exact best d he hdx ha hb'
  have wide' : ∃ (d : V → Fin (2*D)) (S : Finset V) (T : Finset (Fin (2*D))), E x y d ∧ x ∈ S ∧
      d x ∈ T ∧ S.card + T.card = 2*D+1 ∧ (∀ i ∈ S, p i = p x ∧ T ⊆ (N i).image d) ∧
      (S.erase x).image d = Tᶜ ∧ D+2 ≤ S.card :=
    ⟨d₀,S,T,d0,rect.1,rect.2.1,rect.2.2.1,rect.2.2.2.1,rect.2.2.2.2,wide⟩
  by_cases ha : ∀ t ∈ F, ∃ v, p v = p z ∧ c v = t ∧ ∃ i, R v i ∧ c i = c x
  · exact bad (first V D hD p R fr.1.1 sym sep deg fr.2.2.1 allcuts x y xy wide'
      c df β hb hx hy opt z cz zx zy two miss conditions ha)
  push Not at ha
  obtain ⟨t,ht,hno⟩ := ha
  obtain ⟨v,pv,hv,hh⟩ := conditions t ht
  have no := hno v pv hv
  have large : M z ≤ M v := hh.resolve_left (fun ⟨i,hi,ci⟩ => no _ hi ci)
  exact bad (second V D hD p R fr.1.1 sym sep deg fr.2.2.1 allcuts x y xy wide'
    c df β hb hx hy opt z cz zx zy two miss conditions ⟨v,pv,hv.symm ▸ ht,no,large⟩)

end OMA.R_opg_strong_colorability_R4_H1_R1
