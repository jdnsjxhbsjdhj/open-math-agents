import OMAStatements.S_mo_450394

/-!
# Boundedness of stable maps and curve classes of nonprojective varieties

Source: https://mathoverflow.net/questions/450394
Credit: @Kay0k1
-/

namespace Mo450394

open OMA.S_mo_450394 Finset Classical

section

variable {S Λ : Type} [AddCommGroup Λ] (cls : S → Λ)

lemma sum_valence {n : ℕ} (t : StableType S n) :
    ∑ v, (#{e | (t.ends e).1 = v} + #{e | (t.ends e).2 = v} + #{i | t.leg i = v}) =
      2 * Fintype.card t.E + n := by
  rw [sum_add_distrib, sum_add_distrib,
    ← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := fun e => (t.ends e).1)
      (fun _ _ => by simp),
    ← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := fun e => (t.ends e).2)
      (fun _ _ => by simp),
    ← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := t.leg) (fun _ _ => by simp)]
  rw [card_univ, card_univ, Fintype.card_fin]
  ring

lemma size_le {n : ℕ} (t : StableType S n) :
    (t.size : ℤ) ≤ 2 * t.totalGenus - 2 + n + 4 * ((∑ v, imageDegree (t.image v) : ℕ) : ℤ) := by
  have h1 : ∀ v : t.V, (3 : ℤ) ≤ 2 * (t.genus v : ℤ) + ((#{e | (t.ends e).1 = v} +
      #{e | (t.ends e).2 = v} + #{i | t.leg i = v} : ℕ) : ℤ) + 3 * (imageDegree (t.image v) : ℤ) := by
    intro v
    rcases hv : t.image v with _ | ⟨s, d⟩
    · have := t.stable v hv
      simp only [imageDegree]
      omega
    · have := d.pos
      simp only [imageDegree]
      omega
  have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset t.V)) => h1 v
  have h3 : ∑ v, ((#{e | (t.ends e).1 = v} + #{e | (t.ends e).2 = v} + #{i | t.leg i = v} : ℕ) : ℤ) =
      2 * Fintype.card t.E + n := by
    exact_mod_cast sum_valence t
  rw [sum_const, card_univ, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h3,
    nsmul_eq_mul] at h2
  rw [StableType.size, StableType.totalGenus]
  push_cast at h2 ⊢
  linarith

lemma degree_le {n : ℕ} (H : Λ →+ ℤ) (hH : ∀ s, 0 < H (cls s)) (t : StableType S n) :
    ((∑ v, imageDegree (t.image v) : ℕ) : ℤ) ≤ H (t.totalClass cls) := by
  rw [StableType.totalClass, map_sum, Nat.cast_sum]
  refine sum_le_sum fun v _ => ?_
  rcases t.image v with _ | ⟨s, d⟩
  · simp [imageDegree, imageClass]
  · simp only [imageDegree, imageClass, map_nsmul, nsmul_eq_mul]
    have h1 := hH s
    have h2 : (0 : ℤ) ≤ (d : ℕ) := Int.natCast_nonneg _
    nlinarith

/-- A contracted component of genus `g` with all marked points, joined to components indexed by `L`. -/
def star (g n : ℕ) (L : Type) [Fintype L] (hL : 3 ≤ Fintype.card L) (c : L → S × ℕ+) :
    StableType S n where
  V := Option L
  E := L
  finV := inferInstance
  finE := inferInstance
  ends e := (none, some e)
  genus v := v.elim g fun _ => 0
  leg _ := none
  image v := v.elim none fun l => some (c l)
  conn := by
    have h : ∀ v : Option L, Relation.EqvGen
        (fun a b => ∃ e : L, ((none, some e) : Option L × Option L) = (a, b)) none v := by
      intro v
      rcases v with _ | l
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨l, rfl⟩
    exact fun v w => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h v)) (h w)
  stable := by
    intro v hv
    rcases v with _ | l
    · refine le_trans hL (le_trans ?_ (Nat.le_add_left _ _))
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [← card_univ]
      exact card_le_card fun x _ => by simp
    · simp at hv

lemma sum_support (Z : S →₀ ℕ) : ∑ s : Z.support, Z s • cls s = cycleClass cls Z := by
  rw [cycleClass, Finsupp.sum]
  exact sum_coe_sort Z.support fun s => Z s • cls s

/-- The component mapped onto a curve of the cycle `Z` with its multiplicity. -/
def leaf (Z : S →₀ ℕ) (s : Z.support) : S × ℕ+ :=
  (s, ⟨Z s, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 s.2)⟩)

lemma unbounded (Z : S →₀ ℕ) (hZ : Z ≠ 0) (h0 : cycleClass cls Z = 0) (g n : ℕ) (W : S →₀ ℕ) :
    ¬ Bounded cls g n (cycleClass cls W) := by
  rintro ⟨N, hN⟩
  have hc : 0 < Fintype.card Z.support := by
    rw [Fintype.card_coe, card_pos]
    exact Finsupp.support_nonempty_iff.2 hZ
  have hL : N + 3 ≤ Fintype.card ((Fin (N + 3) × Z.support) ⊕ W.support) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have h := hN (star g n ((Fin (N + 3) × Z.support) ⊕ W.support) (by omega)
    (Sum.elim (fun p => leaf Z p.2) (leaf W))) ?_ ?_
  · have h1 : N + 3 ≤ (star (S := S) g n ((Fin (N + 3) × Z.support) ⊕ W.support) (by omega)
        (Sum.elim (fun p => leaf Z p.2) (leaf W))).size := by
      refine le_trans ?_ (Nat.le_add_right _ _)
      change _ ≤ Fintype.card (Option ((Fin (N + 3) × Z.support) ⊕ W.support))
      rw [Fintype.card_option]
      omega
    omega
  · change ∑ v : Option ((Fin (N + 3) × Z.support) ⊕ W.support), ((v.elim g fun _ => 0 : ℕ) : ℤ) +
      Fintype.card ((Fin (N + 3) × Z.support) ⊕ W.support) -
      Fintype.card (Option ((Fin (N + 3) × Z.support) ⊕ W.support)) + 1 = g
    rw [Fintype.sum_option, Fintype.card_option]
    simp
    ring
  · change ∑ v : Option ((Fin (N + 3) × Z.support) ⊕ W.support), imageClass cls
      (v.elim none fun l => some (Sum.elim (fun p => leaf Z p.2) (leaf W) l)) = _
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∀ (Y : S →₀ ℕ) (s : Y.support), imageClass cls (some (leaf Y s)) = Y s • cls s :=
      fun _ _ => rfl
    simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, h1, sum_support, h0, sum_const_zero, zero_add]
    simp [imageClass]

/-- The image cycle of one component. -/
noncomputable def imageCycle : Option (S × ℕ+) → S →₀ ℕ
  | none => 0
  | some (s, d) => Finsupp.single s (d : ℕ)

lemma cycleClass_sum {ι : Type} (s : Finset ι) (f : ι → S →₀ ℕ) :
    cycleClass cls (∑ i ∈ s, f i) = ∑ i ∈ s, cycleClass cls (f i) := by
  have h : ∀ Z, cycleClass cls Z = Finsupp.liftAddHom (fun s => (multiplesHom Λ (cls s))) Z := by
    intro Z
    simp only [cycleClass, Finsupp.liftAddHom_apply]
    rfl
  simp only [h, map_sum]

lemma cycleClass_add (a b : S →₀ ℕ) :
    cycleClass cls (a + b) = cycleClass cls a + cycleClass cls b := by
  have h := cycleClass_sum cls (univ : Finset Bool) fun i => if i then a else b
  simpa using h

lemma cycleClass_image (o : Option (S × ℕ+)) : cycleClass cls (imageCycle o) = imageClass cls o := by
  rcases o with _ | ⟨s, d⟩
  · simp [imageCycle, imageClass, cycleClass]
  · simp [imageCycle, imageClass, cycleClass]

lemma degree_image (o : Option (S × ℕ+)) : (imageCycle o).degree = imageDegree o := by
  rcases o with _ | ⟨s, d⟩
  · simp [imageCycle, imageDegree]
  · simp [imageCycle, imageDegree]

lemma bounded [Finite S] (h : ∀ Z : S →₀ ℕ, cycleClass cls Z = 0 → Z = 0) (g n : ℕ) (β : Λ) :
    Bounded cls g n β := by
  have hanti : IsAntichain (· ≤ ·) {Z : S →₀ ℕ | cycleClass cls Z = β} := by
    intro a ha b hb hab hle
    apply hab
    obtain ⟨c, rfl⟩ := exists_add_of_le hle
    have h1 : cycleClass cls (a + c) = β := hb
    rw [cycleClass_add, show cycleClass cls a = β from ha, add_eq_left] at h1
    rw [h c h1, add_zero]
  have hfin : {Z : S →₀ ℕ | cycleClass cls Z = β}.Finite :=
    hanti.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  obtain ⟨B, hB⟩ := (hfin.image Finsupp.degree).bddAbove
  refine ⟨2 * g + n + 4 * B, fun t hg ht => ?_⟩
  have h1 : (∑ v, imageDegree (t.image v)) ≤ B := by
    apply hB
    refine ⟨∑ v, imageCycle (t.image v), ?_, ?_⟩
    · change cycleClass cls _ = β
      rw [cycleClass_sum, ← ht]
      exact sum_congr rfl fun v _ => cycleClass_image cls _
    · rw [map_sum]
      exact sum_congr rfl fun v _ => degree_image _
  have h2 := size_le t
  rw [hg] at h2
  omega

end

end Mo450394

open OMA.S_mo_450394 Mo450394 in
theorem OMA.solution : type_of% @OMA.S_mo_450394.main := by
  intro S Λ _ cls
  refine ⟨fun H hH n t => ?_, unbounded cls, fun _ => ⟨fun h Z hZ => ?_, bounded cls⟩⟩
  · have h1 := size_le t
    have h2 := degree_le cls H hH t
    linarith
  · by_contra hne
    exact unbounded cls Z hne hZ 0 0 0 (h 0 0 _)
