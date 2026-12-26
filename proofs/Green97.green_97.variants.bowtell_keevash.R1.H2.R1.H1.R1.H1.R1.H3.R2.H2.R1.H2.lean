import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2

open Finset
open scoped BigOperators

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma mul_two_inj {n : ℕ} (hodd : Odd n) :
    Function.Injective (fun x : ZMod n ↦ (2 : ZMod n) * x) := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  intro x y h
  have h' := congrArg (fun z ↦ i2 * z) h
  linear_combination h' - x * hi2 + y * hi2

private lemma exists_avoid_list {n : ℕ} [NeZero n]
    (l : List (Finset (ZMod n) × (ZMod n → ZMod n)))
    (hinj : ∀ p ∈ l, Function.Injective p.2)
    (hcard : (l.map fun p ↦ p.1.card).sum < n) :
    ∃ x : ZMod n, ∀ p ∈ l, p.2 x ∉ p.1 := by
  classical
  let bad : Finset (ZMod n) :=
    l.foldr (fun p acc ↦ (univ.filter fun x : ZMod n ↦ p.2 x ∈ p.1) ∪ acc) ∅
  have hbad_le : bad.card ≤ (l.map fun p ↦ p.1.card).sum := by
    induction l with
    | nil => simp [bad]
    | cons hd tl ih =>
      simp only [bad, List.foldr_cons, List.map_cons, List.sum_cons]
      have hhd : (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).card ≤ hd.1.card := by
        have hsub : (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).image hd.2 ⊆ hd.1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        calc (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).card
            = ((univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).image hd.2).card :=
              (Finset.card_image_of_injective _ (hinj hd (List.mem_cons_self ..))).symm
          _ ≤ hd.1.card := Finset.card_le_card hsub
      have htl := ih (fun p hp ↦ hinj p (List.mem_cons_of_mem _ hp)) (by simp at hcard; omega)
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hhd htl)
  have hne : (univ \ bad : Finset (ZMod n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  rcases hne with ⟨x, hx⟩
  have hx_not : x ∉ bad := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, ?_⟩
  have hmem : ∀ (xs : List (Finset (ZMod n) × (ZMod n → ZMod n))),
      x ∉ xs.foldr (fun p acc ↦ (univ.filter fun y : ZMod n ↦ p.2 y ∈ p.1) ∪ acc) ∅ →
      ∀ p ∈ xs, p.2 x ∉ p.1 := by
    intro xs
    induction xs with
    | nil => intro _ p hp; cases hp
    | cons hd tl ih =>
      intro hnot p hp
      simp only [List.foldr_cons, Finset.mem_union, not_or, Finset.mem_filter,
        Finset.mem_univ, true_and] at hnot
      rcases List.mem_cons.mp hp with rfl | hptl
      · exact hnot.1
      · exact ih hnot.2 p hptl
  exact hmem l hx_not

private def zmodFinEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private def dmZ {n : ℕ} (p : ZMod n × ZMod n) : ZMod n := p.2 - p.1
private def dpZ {n : ℕ} (p : ZMod n × ZMod n) : ZMod n := p.2 + p.1

private def partSum {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) : α :=
  ∑ p ∈ univ.filter (fun p ↦ proj p = v), g p

private lemma partSum_fst {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (r : ZMod n) :
    partSum g Prod.fst r = ∑ c : ZMod n, g (r, c) := by
  unfold partSum
  refine Finset.sum_nbij Prod.snd ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.trans hb.symm) h
  · intro c _
    refine ⟨(r, c), ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases p with ⟨r', c'⟩
    simp only at hp ⊢
    rw [hp]

private lemma partSum_snd {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (c : ZMod n) :
    partSum g Prod.snd c = ∑ r : ZMod n, g (r, c) := by
  unfold partSum
  refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext h (ha.trans hb.symm)
  · intro r _
    refine ⟨(r, c), ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases p with ⟨r', c'⟩
    simp only at hp ⊢
    rw [hp]

private lemma partSum_comp_equiv {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α)
    (e : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n))
    (proj1 proj2 : ZMod n × ZMod n → ZMod n)
    (f : ZMod n ≃ ZMod n)
    (hcomm : ∀ p, proj2 (e p) = f (proj1 p))
    (v : ZMod n) :
    partSum (g ∘ e) proj1 v = partSum g proj2 (f v) := by
  unfold partSum
  refine Finset.sum_nbij (fun p ↦ e p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hcomm, hp]
  · intro a _ b _ h; exact e.injective h
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    apply f.injective
    rw [← hcomm, e.apply_symm_apply, hq]
  · intro _ _; rfl

private def negWt (x : ℤ) : ℕ := (-x).toNat
private def posWt (x : ℤ) : ℕ := x.toNat

private def negDeg {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) : ℕ :=
  partSum (fun p ↦ negWt (φ p)) proj v

private def partViol {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (FK : Finset (ZMod n)) : ℕ :=
  ∑ v : ZMod n, if v ∈ FK then negDeg φ proj v else negDeg φ proj v - 1

private def totalViol {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) : ℕ :=
  partViol φ Prod.fst (FR ∪ KR) + partViol φ Prod.snd (FC ∪ KC) +
  partViol φ dmZ (FM ∪ KM) + partViol φ dpZ (FP ∪ KP)

private def norm1Z {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ) : ℕ :=
  ∑ p : ZMod n × ZMod n, (φ p).natAbs

private lemma partViol_le_norm1 {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (FK : Finset (ZMod n)) :
    partViol φ proj FK ≤ norm1Z φ := by
  calc partViol φ proj FK
      ≤ ∑ v : ZMod n, negDeg φ proj v := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs <;> omega
    _ = ∑ p : ZMod n × ZMod n, negWt (φ p) := by
        unfold negDeg partSum
        rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ norm1Z φ := by
        unfold norm1Z negWt
        apply Finset.sum_le_sum
        intro p _
        omega

private lemma totalViol_le_four_norm1 {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) :
    totalViol φ FR FC FM FP KR KC KM KP ≤ 4 * norm1Z φ := by
  unfold totalViol
  have h1 := partViol_le_norm1 φ Prod.fst (FR ∪ KR)
  have h2 := partViol_le_norm1 φ Prod.snd (FC ∪ KC)
  have h3 := partViol_le_norm1 φ dmZ (FM ∪ KM)
  have h4 := partViol_le_norm1 φ dpZ (FP ∪ KP)
  omega

private lemma partViol_comp_equiv {n : ℕ} [NeZero n]
    (φ : ZMod n × ZMod n → ℤ)
    (e : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n))
    (proj1 proj2 : ZMod n × ZMod n → ZMod n)
    (f : ZMod n ≃ ZMod n)
    (hcomm : ∀ p, proj2 (e p) = f (proj1 p))
    (FK : Finset (ZMod n)) :
    partViol (φ ∘ e) proj1 (FK.map f.symm.toEmbedding) = partViol φ proj2 FK := by
  unfold partViol
  refine Fintype.sum_equiv f _ _ ?_
  intro v
  have hnd : negDeg (φ ∘ e) proj1 v = negDeg φ proj2 (f v) :=
    partSum_comp_equiv (fun p ↦ negWt (φ p)) e proj1 proj2 f hcomm v
  have hmem : v ∈ FK.map f.symm.toEmbedding ↔ f v ∈ FK := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨f v, hv, f.symm_apply_apply v⟩
  rw [hnd]
  by_cases hv : f v ∈ FK
  · rw [if_pos (hmem.mpr hv), if_pos hv]
  · rw [if_neg (mt hmem.mp hv), if_neg hv]

private def dipoleRowPos {n : ℕ} (r c1 c2 y z : ZMod n) : Fin 5 → ZMod n × ZMod n
  | ⟨0, _⟩ => (r + 2 * y - 2 * z, c1)
  | ⟨1, _⟩ => (r + y, c1 + y)
  | ⟨2, _⟩ => (r - z, c1 + z)
  | ⟨3, _⟩ => (r + y - 2 * z, c2 + y)
  | ⟨4, _⟩ => (r + 2 * y - z, c2 + z)

private def dipoleRowNeg {n : ℕ} (r c1 c2 y z : ZMod n) : Fin 5 → ZMod n × ZMod n
  | ⟨0, _⟩ => (r + 2 * y - 2 * z, c2)
  | ⟨1, _⟩ => (r + y, c2 + y)
  | ⟨2, _⟩ => (r - z, c2 + z)
  | ⟨3, _⟩ => (r + y - 2 * z, c1 + y)
  | ⟨4, _⟩ => (r + 2 * y - z, c1 + z)

private def edgeZ {n : ℕ} (p0 : ZMod n × ZMod n) : ZMod n × ZMod n → ℤ :=
  fun p ↦ if p = p0 then 1 else 0

private def dipoleRowFn {n : ℕ} (r c1 c2 y z : ZMod n) : ZMod n × ZMod n → ℤ :=
  fun p ↦ (∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
    ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p

private lemma partSum_edgeZ {n : ℕ} [NeZero n] (p0 : ZMod n × ZMod n)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) :
    partSum (edgeZ p0) proj v = if v = proj p0 then 1 else 0 := by
  unfold partSum edgeZ
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v = proj p0 <;> simp [hv, Ne.symm]

private def eqOne {n : ℕ} (a b : ZMod n) : ℤ := if a = b then 1 else 0

private lemma partSum_edgeZ_eqOne {n : ℕ} [NeZero n] (p0 : ZMod n × ZMod n)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) :
    partSum (edgeZ p0) proj v = eqOne v (proj p0) := by
  exact partSum_edgeZ p0 proj v

private lemma dipoleRow_coord_sums {n : ℕ} [NeZero n] (r c1 c2 y z : ZMod n) :
    (∀ x : ZMod n, partSum (dipoleRowFn r c1 c2 y z) Prod.fst x = 0) ∧
    (∀ c : ZMod n, partSum (dipoleRowFn r c1 c2 y z) Prod.snd c =
      (if c = c1 then 1 else 0) - (if c = c2 then 1 else 0)) ∧
    (∀ m : ZMod n, partSum (dipoleRowFn r c1 c2 y z) dmZ m =
      (if m = c1 - r then 1 else 0) - (if m = c2 - r then 1 else 0)) ∧
    (∀ u : ZMod n, partSum (dipoleRowFn r c1 c2 y z) dpZ u =
      (if u = c1 + r then 1 else 0) - (if u = c2 + r then 1 else 0)) := by
  have hgen : ∀ (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n),
      partSum (dipoleRowFn r c1 c2 y z) proj v =
      (∑ i : Fin 5, eqOne v (proj (dipoleRowPos r c1 c2 y z i))) -
      (∑ i : Fin 5, eqOne v (proj (dipoleRowNeg r c1 c2 y z i))) := by
    intro proj v
    unfold partSum dipoleRowFn
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ partSum_edgeZ_eqOne _ proj v
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ partSum_edgeZ_eqOne _ proj v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg]
    ring
  · intro c
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg]
    change _ = eqOne c c1 - eqOne c c2
    ring
  · intro m
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg, dmZ]
    change _ = eqOne m (c1 - r) - eqOne m (c2 - r)
    have e0 : eqOne m (c1 - (r + 2 * y - 2 * z)) = eqOne m (c1 + z - (r + 2 * y - z)) :=
      congrArg (eqOne m) (by ring)
    have e1 : eqOne m (c1 + y - (r + y)) = eqOne m (c1 - r) := congrArg (eqOne m) (by ring)
    have e2 : eqOne m (c1 + z - (r - z)) = eqOne m (c1 + y - (r + y - 2 * z)) :=
      congrArg (eqOne m) (by ring)
    have e3 : eqOne m (c2 + y - (r + y - 2 * z)) = eqOne m (c2 + z - (r - z)) :=
      congrArg (eqOne m) (by ring)
    have e4 : eqOne m (c2 + z - (r + 2 * y - z)) = eqOne m (c2 - (r + 2 * y - 2 * z)) :=
      congrArg (eqOne m) (by ring)
    have e5 : eqOne m (c2 + y - (r + y)) = eqOne m (c2 - r) := congrArg (eqOne m) (by ring)
    rw [e0, e1, e2, e3, e4, e5]; ring
  · intro u
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg, dpZ]
    change _ = eqOne u (c1 + r) - eqOne u (c2 + r)
    have e0 : eqOne u (c1 + (r + 2 * y - 2 * z)) = eqOne u (c1 + y + (r + y - 2 * z)) :=
      congrArg (eqOne u) (by ring)
    have e1 : eqOne u (c1 + y + (r + y)) = eqOne u (c1 + z + (r + 2 * y - z)) :=
      congrArg (eqOne u) (by ring)
    have e2 : eqOne u (c1 + z + (r - z)) = eqOne u (c1 + r) := congrArg (eqOne u) (by ring)
    have e3 : eqOne u (c2 + y + (r + y - 2 * z)) = eqOne u (c2 + (r + 2 * y - 2 * z)) :=
      congrArg (eqOne u) (by ring)
    have e4 : eqOne u (c2 + z + (r + 2 * y - z)) = eqOne u (c2 + y + (r + y)) :=
      congrArg (eqOne u) (by ring)
    have e5 : eqOne u (c2 + z + (r - z)) = eqOne u (c2 + r) := congrArg (eqOne u) (by ring)
    rw [e0, e1, e2, e3, e4, e5]; ring

private lemma dipoleRow_norm1_le {n : ℕ} [NeZero n] (r c1 c2 y z : ZMod n) :
    norm1Z (dipoleRowFn r c1 c2 y z) ≤ 10 := by
  unfold norm1Z dipoleRowFn
  have hle : ∀ p : ZMod n × ZMod n,
      ((∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
        ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs ≤
      (∑ i : Fin 5, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
      (∑ i : Fin 5, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs) := by
    intro p
    have h1 : ∀ (a b : ℤ), (a - b).natAbs ≤ a.natAbs + b.natAbs := fun a b ↦ by omega
    have h2 : ∀ (f : Fin 5 → ℤ), (∑ i : Fin 5, f i).natAbs ≤ ∑ i : Fin 5, (f i).natAbs := by
      intro f
      exact Int.natAbs_sum_le univ f
    exact le_trans (h1 _ _) (Nat.add_le_add (h2 _) (h2 _))
  calc ∑ p, ((∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
          ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs
      ≤ ∑ p, ((∑ i : Fin 5, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
          (∑ i : Fin 5, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs)) :=
        Finset.sum_le_sum fun p _ ↦ hle p
    _ = (∑ i : Fin 5, ∑ p : ZMod n × ZMod n, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
        (∑ i : Fin 5, ∑ p : ZMod n × ZMod n, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm]
    _ = 10 := by
        have hed : ∀ q : ZMod n × ZMod n, ∑ p : ZMod n × ZMod n, (edgeZ q p).natAbs = 1 := by
          intro q
          have : ∀ p : ZMod n × ZMod n, (edgeZ q p).natAbs = if p = q then 1 else 0 := by
            intro p; unfold edgeZ; split_ifs <;> simp
          simp [this]
        simp [hed]

set_option maxHeartbeats 600000 in
private lemma step_row {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ Prod.fst (FR ∪ KR)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  classical
  -- Find a row r with positive violation
  have hex_r : ∃ r : ZMod n, 0 < (if r ∈ FR ∪ KR then negDeg φ Prod.fst r else negDeg φ Prod.fst r - 1) := by
    by_contra hall
    push Not at hall
    have hzero : partViol φ Prod.fst (FR ∪ KR) = 0 := by
      unfold partViol
      exact Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hall r)
    omega
  rcases hex_r with ⟨r, hr_viol⟩
  have hr_nd : 0 < negDeg φ Prod.fst r := by split_ifs at hr_viol <;> omega
  -- Find c1 with φ (r, c1) < 0
  have hex_c1 : ∃ c1 : ZMod n, φ (r, c1) < 0 := by
    by_contra hall
    push Not at hall
    have hzero : negDeg φ Prod.fst r = 0 := by
      unfold negDeg
      rw [partSum_fst]
      exact Finset.sum_eq_zero fun c _ ↦ by unfold negWt; have := hall c; omega
    omega
  rcases hex_c1 with ⟨c1, hc1⟩
  -- Find c2 with φ (r, c2) > 0
  have hex_c2 : ∃ c2 : ZMod n, 0 < φ (r, c2) := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ c : ZMod n, φ (r, c) < 0 := by
      have hle : ∑ c : ZMod n, φ (r, c) ≤ φ (r, c1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)]
        have hrest : ∑ c ∈ univ.erase c1, φ (r, c) ≤ 0 :=
          Finset.sum_nonpos fun c _ ↦ hall c
        omega
      omega
    have hr_sum := hR r
    rw [partSum_fst] at hr_sum
    split_ifs at hr_sum <;> omega
  rcases hex_c2 with ⟨c2, hc2⟩
  have hc12 : c1 ≠ c2 := fun h ↦ by subst h; omega
  -- Define used vertex sets
  let supp : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ φ p ≠ 0
  have hsupp_le : supp.card ≤ norm1Z φ := by
    calc supp.card
        = ∑ p ∈ supp, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ supp, (φ p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          have hne : φ p ≠ 0 := (Finset.mem_filter.mp hp).2
          omega
      _ ≤ ∑ p : ZMod n × ZMod n, (φ p).natAbs :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  let UR : Finset (ZMod n) := FR ∪ KR ∪ supp.image Prod.fst
  let UC : Finset (ZMod n) := FC ∪ KC ∪ supp.image Prod.snd
  let UM : Finset (ZMod n) := FM ∪ KM ∪ supp.image dmZ
  let UP : Finset (ZMod n) := FP ∪ KP ∪ supp.image dpZ
  have hUR_card : UR.card ≤ FR.card + KR.card + norm1Z φ := by
    calc UR.card ≤ (FR ∪ KR).card + (supp.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ FR.card + KR.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FR.card + KR.card + norm1Z φ := by omega
  have hUC_card : UC.card ≤ FC.card + KC.card + norm1Z φ := by
    calc UC.card ≤ (FC ∪ KC).card + (supp.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ FC.card + KC.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FC.card + KC.card + norm1Z φ := by omega
  have hUM_card : UM.card ≤ FM.card + KM.card + norm1Z φ := by
    calc UM.card ≤ (FM ∪ KM).card + (supp.image dmZ).card := Finset.card_union_le _ _
      _ ≤ FM.card + KM.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FM.card + KM.card + norm1Z φ := by omega
  have hUP_card : UP.card ≤ FP.card + KP.card + norm1Z φ := by
    calc UP.card ≤ (FP ∪ KP).card + (supp.image dpZ).card := Finset.card_union_le _ _
      _ ≤ FP.card + KP.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FP.card + KP.card + norm1Z φ := by omega
  have hr_in_UR : r ∈ UR := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hc1_in_UC : c1 ∈ UC := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hm1_in_UM : c1 - r ∈ UM := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hp1_in_UP : c1 + r ∈ UP := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have h2inj := mul_two_inj hodd
  have hadd_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a + x) := fun a x y h ↦ by linear_combination h
  have hsub_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a - x) := fun a x y h ↦ by linear_combination -h
  have ha2p_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a + 2 * x) := fun a x y h ↦
    h2inj (by linear_combination h)
  have ha2m_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a - 2 * x) := fun a x y h ↦
    h2inj (by linear_combination -h)
  -- Pick y
  let bad2y : Finset (ZMod n) := {0, c1 - c2, c2 - c1}
  have hbad2y_card : bad2y.card ≤ 3 := by
    calc bad2y.card ≤ ({c1 - c2, c2 - c1} : Finset (ZMod n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c2 - c1} : Finset (ZMod n)).card + 1 + 1 := by
          have := Finset.card_insert_le (c1 - c2) ({c2 - c1} : Finset (ZMod n)); omega
      _ ≤ 3 := by simp
  let ly : List (Finset (ZMod n) × (ZMod n → ZMod n)) :=
    [ (UR, fun y ↦ r + y),
      (UC, fun y ↦ c1 + y),
      (UC, fun y ↦ c2 + y),
      (UP, fun y ↦ (c1 + r) + 2 * y),
      (UP, fun y ↦ (c2 + r) + 2 * y),
      (bad2y, fun y ↦ 2 * y) ]
  have hly_inj : ∀ p ∈ ly, Function.Injective p.2 := by
    intro p hp
    simp only [ly, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hadd_inj r
    · exact hadd_inj c1
    · exact hadd_inj c2
    · exact ha2p_inj (c1 + r)
    · exact ha2p_inj (c2 + r)
    · exact h2inj
  have hly_card : (ly.map fun p ↦ p.1.card).sum < n := by
    simp only [ly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rcases exists_avoid_list ly hly_inj hly_card with ⟨y, hy⟩
  have hyR1 : r + y ∉ UR := hy (UR, fun y ↦ r + y) (by simp [ly])
  have hyC1 : c1 + y ∉ UC := hy (UC, fun y ↦ c1 + y) (by simp [ly])
  have hyC2 : c2 + y ∉ UC := hy (UC, fun y ↦ c2 + y) (by simp [ly])
  have hyP1 : c1 + r + 2 * y ∉ UP := hy (UP, fun y ↦ (c1 + r) + 2 * y) (by simp [ly])
  have hyP2 : c2 + r + 2 * y ∉ UP := hy (UP, fun y ↦ (c2 + r) + 2 * y) (by simp [ly])
  have hy2 : 2 * y ∉ bad2y := hy (bad2y, fun y ↦ 2 * y) (by simp [ly])
  have h2y_ne0 : 2 * y ≠ 0 := fun h ↦ hy2 (by simp [bad2y, h])
  have hy_ne0 : y ≠ 0 := fun h ↦ h2y_ne0 (by rw [h]; ring)
  have h2y_ne12 : 2 * y ≠ c1 - c2 := fun h ↦ hy2 (by simp [bad2y, h])
  have h2y_ne21 : 2 * y ≠ c2 - c1 := fun h ↦ hy2 (by simp [bad2y, h])
  -- Pick z
  let bad1z : Finset (ZMod n) := {0, y, -y, 2 * y, c2 - c1 + y, c1 - c2 + y}
  have hbad1z_card : bad1z.card ≤ 6 := by
    have h1 := Finset.card_insert_le (0 : ZMod n) {y, -y, 2 * y, c2 - c1 + y, c1 - c2 + y}
    have h2 := Finset.card_insert_le y {-y, 2 * y, c2 - c1 + y, c1 - c2 + y}
    have h3 := Finset.card_insert_le (-y) {2 * y, c2 - c1 + y, c1 - c2 + y}
    have h4 := Finset.card_insert_le (2 * y) {c2 - c1 + y, c1 - c2 + y}
    have h5 := Finset.card_insert_le (c2 - c1 + y) ({c1 - c2 + y} : Finset (ZMod n))
    simp only [Finset.card_singleton] at h5
    dsimp only [bad1z]; omega
  let bad2z : Finset (ZMod n) := {0, y, c1 - c2, c2 - c1}
  have hbad2z_card : bad2z.card ≤ 4 := by
    have h1 := Finset.card_insert_le (0 : ZMod n) {y, c1 - c2, c2 - c1}
    have h2 := Finset.card_insert_le y {c1 - c2, c2 - c1}
    have h3 := Finset.card_insert_le (c1 - c2) ({c2 - c1} : Finset (ZMod n))
    simp only [Finset.card_singleton] at h3
    dsimp only [bad2z]; omega
  let lz : List (Finset (ZMod n) × (ZMod n → ZMod n)) :=
    [ (UR, fun z ↦ (r + 2 * y) - 2 * z),
      (UR, fun z ↦ r - z),
      (UR, fun z ↦ (r + y) - 2 * z),
      (UR, fun z ↦ (r + 2 * y) - z),
      (UC, fun z ↦ c1 + z),
      (UC, fun z ↦ c2 + z),
      (UM, fun z ↦ (c1 - r - 2 * y) + 2 * z),
      (UM, fun z ↦ (c1 - r) + 2 * z),
      (UM, fun z ↦ (c2 - r) + 2 * z),
      (UM, fun z ↦ (c2 - r - 2 * y) + 2 * z),
      (UP, fun z ↦ (c1 + r + 2 * y) - 2 * z),
      (UP, fun z ↦ (c2 + r + 2 * y) - 2 * z),
      (bad1z, id),
      (bad2z, fun z ↦ 2 * z) ]
  have hlz_inj : ∀ p ∈ lz, Function.Injective p.2 := by
    intro p hp
    simp only [lz, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha2m_inj _
    · exact hsub_inj _
    · exact ha2m_inj _
    · exact hsub_inj _
    · exact hadd_inj _
    · exact hadd_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2m_inj _
    · exact ha2m_inj _
    · exact Function.injective_id
    · exact h2inj
  have hlz_card : (lz.map fun p ↦ p.1.card).sum < n := by
    simp only [lz, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rcases exists_avoid_list lz hlz_inj hlz_card with ⟨z, hz⟩
  have hzR0 : r + 2 * y - 2 * z ∉ UR := hz (UR, fun z ↦ (r + 2 * y) - 2 * z) (by simp [lz])
  have hzR2 : r - z ∉ UR := hz (UR, fun z ↦ r - z) (by simp [lz])
  have hzR3 : r + y - 2 * z ∉ UR := hz (UR, fun z ↦ (r + y) - 2 * z) (by simp [lz])
  have hzR4 : r + 2 * y - z ∉ UR := hz (UR, fun z ↦ (r + 2 * y) - z) (by simp [lz])
  have hzC2 : c1 + z ∉ UC := hz (UC, fun z ↦ c1 + z) (by simp [lz])
  have hzC4 : c2 + z ∉ UC := hz (UC, fun z ↦ c2 + z) (by simp [lz])
  have hzM0 : c1 - r - 2 * y + 2 * z ∉ UM := hz (UM, fun z ↦ (c1 - r - 2 * y) + 2 * z) (by simp [lz])
  have hzM2 : c1 - r + 2 * z ∉ UM := hz (UM, fun z ↦ (c1 - r) + 2 * z) (by simp [lz])
  have hzM3 : c2 - r + 2 * z ∉ UM := hz (UM, fun z ↦ (c2 - r) + 2 * z) (by simp [lz])
  have hzM4 : c2 - r - 2 * y + 2 * z ∉ UM := hz (UM, fun z ↦ (c2 - r - 2 * y) + 2 * z) (by simp [lz])
  have hzP0 : c1 + r + 2 * y - 2 * z ∉ UP := hz (UP, fun z ↦ (c1 + r + 2 * y) - 2 * z) (by simp [lz])
  have hzP3 : c2 + r + 2 * y - 2 * z ∉ UP := hz (UP, fun z ↦ (c2 + r + 2 * y) - 2 * z) (by simp [lz])
  have hz1 : z ∉ bad1z := hz (bad1z, id) (by simp [lz])
  have hz2 : 2 * z ∉ bad2z := hz (bad2z, fun z ↦ 2 * z) (by simp [lz])
  have hz_ne0 : z ≠ 0 := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ney : z ≠ y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_neny : z ≠ -y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne2y : z ≠ 2 * y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne21y : z ≠ c2 - c1 + y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne12y : z ≠ c1 - c2 + y := fun h ↦ hz1 (by simp [bad1z, h])
  have h2z_ne0 : 2 * z ≠ 0 := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ney : 2 * z ≠ y := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ne12 : 2 * z ≠ c1 - c2 := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ne21 : 2 * z ≠ c2 - c1 := fun h ↦ hz2 (by simp [bad2z, h])
  -- Abbreviations for the 5 positive and 5 negative dipole edges
  let ep := dipoleRowPos r c1 c2 y z
  let en := dipoleRowNeg r c1 c2 y z
  -- Check fresh membership and pairwise distinctness of ep coordinates
  have hep_R_not : ∀ i : Fin 5, (ep i).1 ∉ UR := by
    intro i; fin_cases i
    · exact hzR0
    · exact hyR1
    · exact hzR2
    · exact hzR3
    · exact hzR4
  have hep_R_inj : Function.Injective (fun i : Fin 5 ↦ (ep i).1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos] at hij
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = y) h2z_ney
    · exact absurd (by linear_combination -hij : z = 2 * y) hz_ne2y
    · exact absurd (by linear_combination hij : y = 0) hy_ne0
    · exact absurd (by linear_combination -hij : z = 0) hz_ne0
    · exact absurd (by linear_combination hij : 2 * z = y) h2z_ney
    · rfl
    · exact absurd (by linear_combination hij : z = -y) hz_neny
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination hij : z = y) hz_ney
    · exact absurd (by linear_combination hij : z = 2 * y) hz_ne2y
    · exact absurd (by linear_combination -hij : z = -y) hz_neny
    · rfl
    · exact absurd (by linear_combination hij : z = y) hz_ney
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : y = 0) hy_ne0
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination -hij : z = y) hz_ney
    · rfl
    · exact absurd (by linear_combination -hij : z = -y) hz_neny
    · exact absurd (by linear_combination hij : z = 0) hz_ne0
    · exact absurd (by linear_combination -hij : z = y) hz_ney
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination hij : z = -y) hz_neny
    · rfl
  have hep_C_not : ∀ i : Fin 5, i ≠ 0 → (ep i).2 ∉ UC := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact hyC1
    · exact hzC2
    · exact hyC2
    · exact hzC4
  have hep_C_inj : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (ep i).2 = (ep j).2 → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne12y (by linear_combination -hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination hij)
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne21y (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne21y (by linear_combination -hij)
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination -hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne12y (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination hij)
    · rfl
  have hep_M_not : ∀ i : Fin 5, i ≠ 1 → dmZ (ep i) ∉ UM := by
    intro i hi; fin_cases i
    · exact (by convert hzM0 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact absurd rfl hi
    · exact (by convert hzM2 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact (by convert hzM3 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact (by convert hzM4 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
  have hep_M_inj : ∀ i j : Fin 5, i ≠ 1 → j ≠ 1 → dmZ (ep i) = dmZ (ep j) → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos, dmZ] at hij
    · rfl
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : 2 * y = c1 - c2) h2y_ne12
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd rfl hj
    · rfl
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd (by linear_combination hij : 2 * y = c2 - c1) h2y_ne21
    · exact absurd (by linear_combination hij : 2 * y = c1 - c2) h2y_ne12
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · rfl
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : 2 * y = c2 - c1) h2y_ne21
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · rfl
  have hep_P_not : ∀ i : Fin 5, i ≠ 2 → dpZ (ep i) ∉ UP := by
    intro i hi; fin_cases i
    · exact (by convert hzP0 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact (by convert hyP1 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact absurd rfl hi
    · exact (by convert hzP3 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact (by convert hyP2 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
  have hep_P_inj : ∀ i j : Fin 5, i ≠ 2 → j ≠ 2 → dpZ (ep i) = dpZ (ep j) → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos, dpZ] at hij
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd (by linear_combination -hij : 2 * z = c1 - c2) h2z_ne12
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · rfl
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : 2 * z = c2 - c1) h2z_ne21
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd (by linear_combination -hij : 2 * z = c2 - c1) h2z_ne21
    · exact absurd rfl hj
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination hij : 2 * z = c1 - c2) h2z_ne12
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · rfl
  -- Define φ'
  let φ' : ZMod n × ZMod n → ℤ :=
    fun p ↦ φ p + edgeZ (r, c1) p - edgeZ (r, c2) p - dipoleRowFn r c1 c2 y z p
  have hsums := dipoleRow_coord_sums r c1 c2 y z
  -- Verify boundary of φ'
  have hR' : ∀ x, partSum φ' Prod.fst x = if x ∈ KR then 1 else 0 := by
    intro x
    have hlin : partSum φ' Prod.fst x =
        partSum φ Prod.fst x + partSum (edgeZ (r, c1)) Prod.fst x -
        partSum (edgeZ (r, c2)) Prod.fst x - partSum (dipoleRowFn r c1 c2 y z) Prod.fst x := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hR x, partSum_edgeZ, partSum_edgeZ, hsums.1 x]
    simp only [add_sub_cancel_right, sub_zero]
  have hC' : ∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0 := by
    intro c
    have hlin : partSum φ' Prod.snd c =
        partSum φ Prod.snd c + partSum (edgeZ (r, c1)) Prod.snd c -
        partSum (edgeZ (r, c2)) Prod.snd c - partSum (dipoleRowFn r c1 c2 y z) Prod.snd c := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hC c, partSum_edgeZ, partSum_edgeZ, hsums.2.1 c]
    by_cases h1 : c = c1 <;> by_cases h2 : c = c2 <;> simp [h1, h2]
  have hM' : ∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0 := by
    intro m
    have hlin : partSum φ' dmZ m =
        partSum φ dmZ m + partSum (edgeZ (r, c1)) dmZ m -
        partSum (edgeZ (r, c2)) dmZ m - partSum (dipoleRowFn r c1 c2 y z) dmZ m := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hM m, partSum_edgeZ, partSum_edgeZ, hsums.2.2.1 m]
    by_cases h1 : m = c1 - r <;> by_cases h2 : m = c2 - r <;> simp [dmZ, h1, h2]
  have hP' : ∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0 := by
    intro u
    have hlin : partSum φ' dpZ u =
        partSum φ dpZ u + partSum (edgeZ (r, c1)) dpZ u -
        partSum (edgeZ (r, c2)) dpZ u - partSum (dipoleRowFn r c1 c2 y z) dpZ u := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hP u, partSum_edgeZ, partSum_edgeZ, hsums.2.2.2 u]
    by_cases h1 : u = c1 + r <;> by_cases h2 : u = c2 + r <;> simp [dpZ, h1, h2]
  -- Helper: en i has same first coord as ep i, so neither hits row r, and ep i ≠ en j
  have hen_fst : ∀ i : Fin 5, (en i).1 = (ep i).1 := by
    intro i; fin_cases i <;> rfl
  have hep_ne_r : ∀ i : Fin 5, (ep i).1 ≠ r := fun i h ↦ hep_R_not i (h ▸ hr_in_UR)
  have hen_ne_r : ∀ i : Fin 5, (en i).1 ≠ r := fun i h ↦ hep_ne_r i (hen_fst i ▸ h)
  have hep_ne_en : ∀ i j : Fin 5, ep i ≠ en j := by
    intro i j hij
    have hf : (ep i).1 = (ep j).1 := by rw [← hen_fst j]; exact congrArg Prod.fst hij
    have hij' : i = j := hep_R_inj hf
    subst hij'
    have hs := congrArg Prod.snd hij
    fin_cases i <;> simp only [ep, en, dipoleRowPos, dipoleRowNeg] at hs
    · exact hc12 hs
    · exact hc12 (by linear_combination hs)
    · exact hc12 (by linear_combination hs)
    · exact hc12 (by linear_combination -hs)
    · exact hc12 (by linear_combination -hs)
  have hdip_rc1 : dipoleRowFn r c1 c2 y z (r, c1) = 0 := by
    unfold dipoleRowFn edgeZ
    have h1 : ∀ i : Fin 5, (if (r, c1) = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hep_ne_r i (congrArg Prod.fst h).symm)
    have h2 : ∀ i : Fin 5, (if (r, c1) = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hen_ne_r i (congrArg Prod.fst h).symm)
    simp [h1, h2]
  have hdip_rc2 : dipoleRowFn r c1 c2 y z (r, c2) = 0 := by
    unfold dipoleRowFn edgeZ
    have h1 : ∀ i : Fin 5, (if (r, c2) = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hep_ne_r i (congrArg Prod.fst h).symm)
    have h2 : ∀ i : Fin 5, (if (r, c2) = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hen_ne_r i (congrArg Prod.fst h).symm)
    simp [h1, h2]
  have hφ'_rc1 : φ' (r, c1) = φ (r, c1) + 1 := by
    have hne : (r, c1) ≠ (r, c2) := fun h ↦ hc12 (congrArg Prod.snd h)
    simp [φ', edgeZ, hne, hdip_rc1]
  have hφ'_rc2 : φ' (r, c2) = φ (r, c2) - 1 := by
    have hne : (r, c2) ≠ (r, c1) := fun h ↦ hc12 (congrArg Prod.snd h).symm
    simp [φ', edgeZ, hne, hdip_rc2]
  -- Norm bound: norm1Z φ' ≤ norm1Z φ + 8
  have hnorm' : norm1Z φ' ≤ norm1Z φ + 8 := by
    have hpt : ∀ p : ZMod n × ZMod n,
        (φ' p).natAbs + (if p = (r, c1) then 1 else 0) + (if p = (r, c2) then 1 else 0) ≤
        (φ p).natAbs + (dipoleRowFn r c1 c2 y z p).natAbs := by
      intro p
      by_cases h1 : p = (r, c1)
      · subst h1
        have hne : (r, c1) ≠ (r, c2) := fun h ↦ hc12 (congrArg Prod.snd h)
        rw [if_pos rfl, if_neg hne, hφ'_rc1, hdip_rc1]
        omega
      · by_cases h2 : p = (r, c2)
        · subst h2
          rw [if_neg h1, if_pos rfl, hφ'_rc2, hdip_rc2]
          omega
        · rw [if_neg h1, if_neg h2]
          have hval : φ' p = φ p - dipoleRowFn r c1 c2 y z p := by
            simp [φ', edgeZ, h1, h2]
          rw [hval]
          omega
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset (ZMod n × ZMod n))) ↦ hpt p
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hd10 := dipoleRow_norm1_le r c1 c2 y z
    unfold norm1Z at hd10 ⊢
    omega
  -- Pointwise negWt inequality
  have hneg_pt : ∀ p : ZMod n × ZMod n,
      negWt (φ' p) + (if p = (r, c1) then 1 else 0) ≤
      negWt (φ p) + ∑ i : Fin 5, (if p = ep i then 1 else 0) := by
    intro p
    by_cases h1 : p = (r, c1)
    · subst h1
      rw [if_pos rfl, hφ'_rc1]
      unfold negWt
      omega
    · by_cases h2 : p = (r, c2)
      · subst h2
        rw [if_neg h1, hφ'_rc2]
        unfold negWt
        omega
      · by_cases h3 : ∃ k : Fin 5, p = ep k
        · rcases h3 with ⟨k, rfl⟩
          rw [if_neg h1]
          have hφ0 : φ (ep k) = 0 := by
            by_contra hne
            have hmem : (ep k).1 ∈ UR := Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨ep k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
            exact hep_R_not k hmem
          have hdipk : dipoleRowFn r c1 c2 y z (ep k) = 1 := by
            unfold dipoleRowFn edgeZ
            have hp : ∑ i : Fin 5, (if ep k = ep i then (1 : ℤ) else 0) = 1 := by
              have : ∀ i : Fin 5, (if ep k = ep i then (1 : ℤ) else 0) = if i = k then 1 else 0 := by
                intro i
                by_cases hik : i = k
                · subst hik; simp
                · rw [if_neg (fun h ↦ hik (hep_R_inj (congrArg Prod.fst h)).symm), if_neg hik]
              simp [this]
            have hn : ∑ i : Fin 5, (if ep k = en i then (1 : ℤ) else 0) = 0 := by
              have : ∀ i : Fin 5, (if ep k = en i then (1 : ℤ) else 0) = 0 := fun i ↦
                if_neg (hep_ne_en k i)
              simp [this]
            rw [hp, hn]; ring
          have hval : φ' (ep k) = -1 := by
            simp [φ', edgeZ, h1, h2, hφ0, hdipk]
          have hsum1 : ∑ i : Fin 5, (if ep k = ep i then (1 : ℕ) else 0) ≥ 1 := by
            calc 1 = (if ep k = ep k then 1 else 0) := by simp
              _ ≤ ∑ i : Fin 5, (if ep k = ep i then 1 else 0) :=
                Finset.single_le_sum (f := fun i : Fin 5 ↦ if ep k = ep i then (1 : ℕ) else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          rw [hval]; unfold negWt; omega
        · push Not at h3
          rw [if_neg h1]
          have hdip_le : dipoleRowFn r c1 c2 y z p ≤ 0 := by
            unfold dipoleRowFn edgeZ
            have hp : ∑ i : Fin 5, (if p = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ if_neg (h3 i)
            have hn : 0 ≤ ∑ i : Fin 5, (if p = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) :=
              Finset.sum_nonneg fun i _ ↦ by split_ifs <;> omega
            omega
          have hge : φ p ≤ φ' p := by
            have : φ' p = φ p - dipoleRowFn r c1 c2 y z p := by simp [φ', edgeZ, h1, h2]
            omega
          unfold negWt; omega
  -- Helper: summing hneg_pt over a fiber of proj
  have hneg_fiber : ∀ (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n),
      negDeg φ' proj v + (if proj (r, c1) = v then 1 else 0) ≤
      negDeg φ proj v + ∑ i : Fin 5, (if proj (ep i) = v then 1 else 0) := by
    intro proj v
    unfold negDeg partSum
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ univ.filter (fun p ↦ proj p = v)) ↦ hneg_pt p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hL : ∑ p ∈ univ.filter (fun p ↦ proj p = v), (if p = (r, c1) then (1 : ℕ) else 0) =
        if proj (r, c1) = v then 1 else 0 := by
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    have hR_sum : ∑ p ∈ univ.filter (fun p ↦ proj p = v), ∑ i : Fin 5, (if p = ep i then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (if proj (ep i) = v then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hL, hR_sum] at hsum
    exact hsum
  -- Violation decrease in R
  have hviol_R : partViol φ' Prod.fst (FR ∪ KR) + 1 ≤ partViol φ Prod.fst (FR ∪ KR) := by
    unfold partViol
    have hle_all : ∀ v : ZMod n,
        (if v ∈ FR ∪ KR then negDeg φ' Prod.fst v else negDeg φ' Prod.fst v - 1) +
        (if v = r then 1 else 0) ≤
        (if v ∈ FR ∪ KR then negDeg φ Prod.fst v else negDeg φ Prod.fst v - 1) := by
      intro v
      have hfib := hneg_fiber Prod.fst v
      by_cases hvr : v = r
      · subst hvr
        have hzero : ∑ i : Fin 5, (if (ep i).1 = v then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ if_neg (hep_ne_r i)
        rw [if_pos rfl, hzero, add_zero] at hfib
        rw [if_pos rfl]
        split_ifs at hr_viol ⊢ <;> omega
      · rw [if_neg hvr, add_zero]
        by_cases hex : ∃ k : Fin 5, (ep k).1 = v
        · rcases hex with ⟨k, rfl⟩
          have hnotUR : (ep k).1 ∉ UR := hep_R_not k
          have hnotFK : (ep k).1 ∉ FR ∪ KR := fun h ↦ hnotUR (Finset.mem_union_left _ h)
          have hnd0 : negDeg φ Prod.fst (ep k).1 = 0 := by
            unfold negDeg partSum
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpf : p.1 = (ep k).1 := (Finset.mem_filter.mp hp).2
            have hp0 : φ p = 0 := by
              by_contra hne
              have : (ep k).1 ∈ UR := Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hpf⟩)
              exact hnotUR this
            simp [negWt, hp0]
          have hsum1 : ∑ i : Fin 5, (if (ep i).1 = (ep k).1 then (1 : ℕ) else 0) = 1 := by
            have : ∀ i : Fin 5, (if (ep i).1 = (ep k).1 then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
              intro i; by_cases hik : i = k
              · subst hik; simp
              · rw [if_neg (fun h ↦ hik (hep_R_inj h)), if_neg hik]
            simp [this]
          rw [hnd0, hsum1] at hfib
          rw [if_neg hnotFK, if_neg hnotFK]
          omega
        · push Not at hex
          have hzero : ∑ i : Fin 5, (if (ep i).1 = v then (1 : ℕ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ if_neg (hex i)
          rw [hzero, add_zero] at hfib
          split_ifs <;> omega
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset (ZMod n))) ↦ hle_all v
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  -- Generic non-increase for C, M, P
  have hviol_other : ∀ (proj : ZMod n × ZMod n → ZMod n) (FK U : Finset (ZMod n)) (k0 : Fin 5),
      FK ⊆ U →
      (∀ p, φ p ≠ 0 → proj p ∈ U) →
      proj (ep k0) = proj (r, c1) →
      proj (r, c1) ∈ U →
      (∀ i : Fin 5, i ≠ k0 → proj (ep i) ∉ U) →
      (∀ i j : Fin 5, i ≠ k0 → j ≠ k0 → proj (ep i) = proj (ep j) → i = j) →
      partViol φ' proj FK ≤ partViol φ proj FK := by
    intro proj FK U k0 hFKU hsuppU hk0 hrc1U hnotU hinjU
    unfold partViol
    apply Finset.sum_le_sum
    intro v _
    have hfib := hneg_fiber proj v
    by_cases hv0 : proj (r, c1) = v
    · have hsum1 : ∑ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = 1 := by
        have : ∀ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = if i = k0 then 1 else 0 := by
          intro i; by_cases hik : i = k0
          · subst hik; rw [if_pos (hk0.trans hv0), if_pos rfl]
          · rw [if_neg (fun h : proj (ep i) = v ↦ hnotU i hik (h.symm ▸ hv0 ▸ hrc1U)), if_neg hik]
        simp [this]
      rw [if_pos hv0, hsum1] at hfib
      split_ifs <;> omega
    · rw [if_neg hv0, add_zero] at hfib
      by_cases hex : ∃ k : Fin 5, k ≠ k0 ∧ proj (ep k) = v
      · rcases hex with ⟨k, hkk0, rfl⟩
        have hnotU_k : proj (ep k) ∉ U := hnotU k hkk0
        have hnotFK : proj (ep k) ∉ FK := fun h ↦ hnotU_k (hFKU h)
        have hnd0 : negDeg φ proj (proj (ep k)) = 0 := by
          unfold negDeg partSum
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpf : proj p = proj (ep k) := (Finset.mem_filter.mp hp).2
          have hp0 : φ p = 0 := by
            by_contra hne
            exact hnotU_k (hpf ▸ hsuppU p hne)
          simp [negWt, hp0]
        have hsum1 : ∑ i : Fin 5, (if proj (ep i) = proj (ep k) then (1 : ℕ) else 0) = 1 := by
          have : ∀ i : Fin 5, (if proj (ep i) = proj (ep k) then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
            intro i; by_cases hik : i = k
            · subst hik; simp
            · rw [if_neg ?_, if_neg hik]
              intro heq
              by_cases hik0 : i = k0
              · subst hik0; exact hnotU_k (heq ▸ hk0.symm ▸ hrc1U)
              · exact hik (hinjU i k hik0 hkk0 heq)
          simp [this]
        rw [hnd0, hsum1] at hfib
        rw [if_neg hnotFK, if_neg hnotFK]
        omega
      · push Not at hex
        have hzero : ∑ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ if_neg ?_
          intro heq
          by_cases hik0 : i = k0
          · subst hik0; exact hv0 (hk0.symm.trans heq)
          · exact hex i hik0 heq
        rw [hzero, add_zero] at hfib
        split_ifs <;> omega
  have hviol_C : partViol φ' Prod.snd (FC ∪ KC) ≤ partViol φ Prod.snd (FC ∪ KC) :=
    hviol_other Prod.snd (FC ∪ KC) UC 0 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      rfl hc1_in_UC hep_C_not hep_C_inj
  have hviol_M : partViol φ' dmZ (FM ∪ KM) ≤ partViol φ dmZ (FM ∪ KM) :=
    hviol_other dmZ (FM ∪ KM) UM 1 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      (by simp [ep, dipoleRowPos, dmZ]) hm1_in_UM hep_M_not hep_M_inj
  have hviol_P : partViol φ' dpZ (FP ∪ KP) ≤ partViol φ dpZ (FP ∪ KP) :=
    hviol_other dpZ (FP ∪ KP) UP 2 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      (by simp [ep, dipoleRowPos, dpZ]) hp1_in_UP hep_P_not hep_P_inj
  refine ⟨φ', hR', hC', hM', hP', hnorm', ?_⟩
  unfold totalViol
  omega

-- Symmetry equivalences: swapRC and diagT
private def swapRCEquiv (n : ℕ) : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
  Equiv.prodComm (ZMod n) (ZMod n)

private def negEquiv (n : ℕ) : ZMod n ≃ ZMod n := Equiv.neg (ZMod n)

private def diagTEquiv (n : ℕ) (i2 : ZMod n) (hi2 : (2 : ZMod n) * i2 = 1) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun p := ((p.2 - p.1) * i2, (p.2 + p.1) * i2)
  invFun q := (q.2 - q.1, q.2 + q.1)
  left_inv p := by
    ext
    · linear_combination p.1 * hi2
    · linear_combination p.2 * hi2
  right_inv q := by
    ext
    · linear_combination q.1 * hi2
    · linear_combination q.2 * hi2

private def mulInv2Equiv (n : ℕ) (i2 : ZMod n) (hi2 : (2 : ZMod n) * i2 = 1) :
    ZMod n ≃ ZMod n where
  toFun x := x * i2
  invFun y := 2 * y
  left_inv x := by linear_combination x * hi2
  right_inv y := by linear_combination y * hi2

private lemma step_col {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ Prod.snd (FC ∪ KC)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  let e := swapRCEquiv n
  let nf := negEquiv n
  let ψ := φ ∘ e
  let FM' := FM.map nf.symm.toEmbedding
  let KM' := KM.map nf.symm.toEmbedding
  have h1 : ∀ p, (e p).2 = p.1 := fun _ ↦ rfl
  have h2 : ∀ p, (e p).1 = p.2 := fun _ ↦ rfl
  have h3 : ∀ p, dmZ (e p) = nf (dmZ p) := fun p ↦ by simp [e, swapRCEquiv, nf, negEquiv, dmZ]
  have h4 : ∀ p, dpZ (e p) = dpZ p := fun p ↦ by simp [e, swapRCEquiv, dpZ, add_comm]
  have hmem_nf : ∀ (S : Finset (ZMod n)) (x : ZMod n), x ∈ S.map nf.symm.toEmbedding ↔ nf x ∈ S := by
    intro S x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hx; exact ⟨nf x, hx, nf.symm_apply_apply x⟩
  have hψR : ∀ r, partSum ψ Prod.fst r = if r ∈ KC then 1 else 0 := fun r ↦ by
    rw [partSum_comp_equiv φ e Prod.fst Prod.snd (Equiv.refl _) h1 r]; exact hC r
  have hψC : ∀ c, partSum ψ Prod.snd c = if c ∈ KR then 1 else 0 := fun c ↦ by
    rw [partSum_comp_equiv φ e Prod.snd Prod.fst (Equiv.refl _) h2 c]; exact hR c
  have hψM : ∀ m, partSum ψ dmZ m = if m ∈ KM' then 1 else 0 := fun m ↦ by
    rw [partSum_comp_equiv φ e dmZ dmZ nf h3 m, hM (nf m)]
    by_cases hm : nf m ∈ KM
    · rw [if_pos hm, if_pos ((hmem_nf KM m).mpr hm)]
    · rw [if_neg hm, if_neg (mt (hmem_nf KM m).mp hm)]
  have hψP : ∀ u, partSum ψ dpZ u = if u ∈ KP then 1 else 0 := fun u ↦ by
    rw [partSum_comp_equiv φ e dpZ dpZ (Equiv.refl _) h4 u]; exact hP u
  have hnorm_ψ : norm1Z ψ = norm1Z φ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hroom_ψ : 4 * (FC.card + FR.card + FM'.card + FP.card +
      KC.card + KR.card + KM'.card + KP.card) + 12 * norm1Z ψ + 20 < n := by
    have hFM' : FM'.card = FM.card := Finset.card_map _
    have hKM' : KM'.card = KM.card := Finset.card_map _
    omega
  have hviol_ψ : 0 < partViol ψ Prod.fst (FC ∪ KC) := by
    have heq := partViol_comp_equiv φ e Prod.fst Prod.snd (Equiv.refl _) h1 (FC ∪ KC)
    have hmap : (FC ∪ KC).map (Equiv.refl (ZMod n)).symm.toEmbedding = FC ∪ KC := by
      ext x; simp
    rw [hmap] at heq
    rw [show ψ = φ ∘ e from rfl, heq]; exact hviol
  rcases step_row hodd FC FR FM' FP KC KR KM' KP ψ hψR hψC hψM hψP hroom_ψ hviol_ψ with
    ⟨ψ', hψ'R, hψ'C, hψ'M, hψ'P, hnorm', htv'⟩
  let φ' := ψ' ∘ e.symm
  have hφ'_comp : φ' ∘ e = ψ' := by funext p; simp [φ']
  refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have := partSum_comp_equiv φ' e Prod.snd Prod.fst (Equiv.refl _) h2 r
    rw [hφ'_comp, hψ'C r] at this; exact this.symm
  · intro c
    have := partSum_comp_equiv φ' e Prod.fst Prod.snd (Equiv.refl _) h1 c
    rw [hφ'_comp, hψ'R c] at this; exact this.symm
  · intro m
    have := partSum_comp_equiv φ' e dmZ dmZ nf h3 (nf.symm m)
    rw [hφ'_comp, hψ'M, nf.apply_symm_apply] at this
    rw [← this]
    by_cases hm : m ∈ KM
    · rw [if_pos hm, if_pos ((hmem_nf KM (nf.symm m)).mpr (by simpa using hm))]
    · rw [if_neg hm, if_neg (mt (hmem_nf KM (nf.symm m)).mp (by simpa using hm))]
  · intro u
    have := partSum_comp_equiv φ' e dpZ dpZ (Equiv.refl _) h4 u
    rw [hφ'_comp, hψ'P u] at this; exact this.symm
  · have h1' : norm1Z ψ' = norm1Z φ' := Fintype.sum_equiv e _ _ (fun p ↦ by simp [φ'])
    omega
  · have htv_eq : ∀ (g : ZMod n × ZMod n → ℤ),
        totalViol (g ∘ e) FC FR FM' FP KC KR KM' KP = totalViol g FR FC FM FP KR KC KM KP := by
      intro g
      unfold totalViol
      have e1 : partViol (g ∘ e) Prod.fst (FC ∪ KC) = partViol g Prod.snd (FC ∪ KC) := by
        simpa using partViol_comp_equiv g e Prod.fst Prod.snd (Equiv.refl _) h1 (FC ∪ KC)
      have e2 : partViol (g ∘ e) Prod.snd (FR ∪ KR) = partViol g Prod.fst (FR ∪ KR) := by
        simpa using partViol_comp_equiv g e Prod.snd Prod.fst (Equiv.refl _) h2 (FR ∪ KR)
      have e3 : partViol (g ∘ e) dmZ (FM' ∪ KM') = partViol g dmZ (FM ∪ KM) := by
        have hmap : FM' ∪ KM' = (FM ∪ KM).map nf.symm.toEmbedding := by
          ext x; simp [FM', KM']
        rw [hmap]
        exact partViol_comp_equiv g e dmZ dmZ nf h3 (FM ∪ KM)
      have e4 : partViol (g ∘ e) dpZ (FP ∪ KP) = partViol g dpZ (FP ∪ KP) := by
        simpa using partViol_comp_equiv g e dpZ dpZ (Equiv.refl _) h4 (FP ∪ KP)
      omega
    have hL := htv_eq φ'
    rw [hφ'_comp] at hL
    have hR_eq := htv_eq φ
    rw [← hL, ← hR_eq]; exact htv'

private lemma step_diag {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ dmZ (FM ∪ KM) ∨ 0 < partViol φ dpZ (FP ∪ KP)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  let e := diagTEquiv n i2 hi2
  let f2 := mulInv2Equiv n i2 hi2
  let ψ := φ ∘ e
  let FR' := FR.map f2.symm.toEmbedding
  let KR' := KR.map f2.symm.toEmbedding
  let FC' := FC.map f2.symm.toEmbedding
  let KC' := KC.map f2.symm.toEmbedding
  have h1 : ∀ p, dmZ (e p) = p.1 := fun p ↦ by simp [e, diagTEquiv, dmZ]; linear_combination p.1 * hi2
  have h2 : ∀ p, dpZ (e p) = p.2 := fun p ↦ by simp [e, diagTEquiv, dpZ]; linear_combination p.2 * hi2
  have h3 : ∀ p, (e p).1 = f2 (dmZ p) := fun p ↦ rfl
  have h4 : ∀ p, (e p).2 = f2 (dpZ p) := fun p ↦ rfl
  have hmem_f2 : ∀ (S : Finset (ZMod n)) (x : ZMod n), x ∈ S.map f2.symm.toEmbedding ↔ f2 x ∈ S := by
    intro S x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hx; exact ⟨f2 x, hx, f2.symm_apply_apply x⟩
  have hψR : ∀ r, partSum ψ Prod.fst r = if r ∈ KM then 1 else 0 := fun r ↦ by
    rw [partSum_comp_equiv φ e Prod.fst dmZ (Equiv.refl _) h1 r]; exact hM r
  have hψC : ∀ c, partSum ψ Prod.snd c = if c ∈ KP then 1 else 0 := fun c ↦ by
    rw [partSum_comp_equiv φ e Prod.snd dpZ (Equiv.refl _) h2 c]; exact hP c
  have hψM : ∀ m, partSum ψ dmZ m = if m ∈ KR' then 1 else 0 := fun m ↦ by
    rw [partSum_comp_equiv φ e dmZ Prod.fst f2 h3 m, hR (f2 m)]
    by_cases hm : f2 m ∈ KR
    · rw [if_pos hm, if_pos ((hmem_f2 KR m).mpr hm)]
    · rw [if_neg hm, if_neg (mt (hmem_f2 KR m).mp hm)]
  have hψP : ∀ u, partSum ψ dpZ u = if u ∈ KC' then 1 else 0 := fun u ↦ by
    rw [partSum_comp_equiv φ e dpZ Prod.snd f2 h4 u, hC (f2 u)]
    by_cases hu : f2 u ∈ KC
    · rw [if_pos hu, if_pos ((hmem_f2 KC u).mpr hu)]
    · rw [if_neg hu, if_neg (mt (hmem_f2 KC u).mp hu)]
  have hnorm_ψ : norm1Z ψ = norm1Z φ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hroom_ψ : 4 * (FM.card + FP.card + FR'.card + FC'.card +
      KM.card + KP.card + KR'.card + KC'.card) + 12 * norm1Z ψ + 20 < n := by
    have hFR' : FR'.card = FR.card := Finset.card_map _
    have hFC' : FC'.card = FC.card := Finset.card_map _
    have hKR' : KR'.card = KR.card := Finset.card_map _
    have hKC' : KC'.card = KC.card := Finset.card_map _
    omega
  have hstep : ∃ ψ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum ψ' Prod.fst r = if r ∈ KM then 1 else 0) ∧
      (∀ c, partSum ψ' Prod.snd c = if c ∈ KP then 1 else 0) ∧
      (∀ m, partSum ψ' dmZ m = if m ∈ KR' then 1 else 0) ∧
      (∀ u, partSum ψ' dpZ u = if u ∈ KC' then 1 else 0) ∧
      norm1Z ψ' ≤ norm1Z ψ + 8 ∧
      totalViol ψ' FM FP FR' FC' KM KP KR' KC' + 1 ≤ totalViol ψ FM FP FR' FC' KM KP KR' KC' := by
    rcases hviol with hvM | hvP
    · have hψv : 0 < partViol ψ Prod.fst (FM ∪ KM) := by
        have heq := partViol_comp_equiv φ e Prod.fst dmZ (Equiv.refl _) h1 (FM ∪ KM)
        have hmap : (FM ∪ KM).map (Equiv.refl (ZMod n)).symm.toEmbedding = FM ∪ KM := by ext x; simp
        rw [hmap] at heq; rw [show ψ = φ ∘ e from rfl, heq]; exact hvM
      exact step_row hodd FM FP FR' FC' KM KP KR' KC' ψ hψR hψC hψM hψP hroom_ψ hψv
    · have hψv : 0 < partViol ψ Prod.snd (FP ∪ KP) := by
        have heq := partViol_comp_equiv φ e Prod.snd dpZ (Equiv.refl _) h2 (FP ∪ KP)
        have hmap : (FP ∪ KP).map (Equiv.refl (ZMod n)).symm.toEmbedding = FP ∪ KP := by ext x; simp
        rw [hmap] at heq; rw [show ψ = φ ∘ e from rfl, heq]; exact hvP
      exact step_col hodd FM FP FR' FC' KM KP KR' KC' ψ hψR hψC hψM hψP hroom_ψ hψv
  rcases hstep with ⟨ψ', hψ'R, hψ'C, hψ'M, hψ'P, hnorm', htv'⟩
  let φ' := ψ' ∘ e.symm
  have hφ'_comp : φ' ∘ e = ψ' := by funext p; simp [φ']
  refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have := partSum_comp_equiv φ' e dmZ Prod.fst f2 h3 (f2.symm r)
    rw [hφ'_comp, hψ'M, f2.apply_symm_apply] at this
    rw [← this]
    by_cases hr : r ∈ KR
    · rw [if_pos hr, if_pos ((hmem_f2 KR (f2.symm r)).mpr (by simpa using hr))]
    · rw [if_neg hr, if_neg (mt (hmem_f2 KR (f2.symm r)).mp (by simpa using hr))]
  · intro c
    have := partSum_comp_equiv φ' e dpZ Prod.snd f2 h4 (f2.symm c)
    rw [hφ'_comp, hψ'P, f2.apply_symm_apply] at this
    rw [← this]
    by_cases hc : c ∈ KC
    · rw [if_pos hc, if_pos ((hmem_f2 KC (f2.symm c)).mpr (by simpa using hc))]
    · rw [if_neg hc, if_neg (mt (hmem_f2 KC (f2.symm c)).mp (by simpa using hc))]
  · intro m
    have := partSum_comp_equiv φ' e Prod.fst dmZ (Equiv.refl _) h1 m
    rw [hφ'_comp, hψ'R m] at this; exact this.symm
  · intro u
    have := partSum_comp_equiv φ' e Prod.snd dpZ (Equiv.refl _) h2 u
    rw [hφ'_comp, hψ'C u] at this; exact this.symm
  · have h1' : norm1Z ψ' = norm1Z φ' := Fintype.sum_equiv e _ _ (fun p ↦ by simp [φ'])
    omega
  · have htv_eq : ∀ (g : ZMod n × ZMod n → ℤ),
        totalViol (g ∘ e) FM FP FR' FC' KM KP KR' KC' = totalViol g FR FC FM FP KR KC KM KP := by
      intro g
      unfold totalViol
      have e1 : partViol (g ∘ e) Prod.fst (FM ∪ KM) = partViol g dmZ (FM ∪ KM) := by
        simpa using partViol_comp_equiv g e Prod.fst dmZ (Equiv.refl _) h1 (FM ∪ KM)
      have e2 : partViol (g ∘ e) Prod.snd (FP ∪ KP) = partViol g dpZ (FP ∪ KP) := by
        simpa using partViol_comp_equiv g e Prod.snd dpZ (Equiv.refl _) h2 (FP ∪ KP)
      have e3 : partViol (g ∘ e) dmZ (FR' ∪ KR') = partViol g Prod.fst (FR ∪ KR) := by
        have hmap : FR' ∪ KR' = (FR ∪ KR).map f2.symm.toEmbedding := by
          ext x; simp [FR', KR']
        rw [hmap]
        exact partViol_comp_equiv g e dmZ Prod.fst f2 h3 (FR ∪ KR)
      have e4 : partViol (g ∘ e) dpZ (FC' ∪ KC') = partViol g Prod.snd (FC ∪ KC) := by
        have hmap : FC' ∪ KC' = (FC ∪ KC).map f2.symm.toEmbedding := by
          ext x; simp [FC', KC']
        rw [hmap]
        exact partViol_comp_equiv g e dpZ Prod.snd f2 h4 (FC ∪ KC)
      omega
    have hL := htv_eq φ'
    rw [hφ'_comp] at hL
    have hR_eq := htv_eq φ
    rw [← hL, ← hR_eq]; exact htv'

private lemma elim_violations {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) (N : ℕ)
    (hroomN : 40 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n) :
    ∀ k : ℕ, ∀ φ : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0) →
      (∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0) →
      (∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0) →
      (∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0) →
      totalViol φ FR FC FM FP KR KC KM KP ≤ k →
      norm1Z φ + 8 * k ≤ 33 * N →
      ∃ φ' : ZMod n × ZMod n → ℤ,
        (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
        (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
        (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
        (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
        totalViol φ' FR FC FM FP KR KC KM KP = 0 ∧
        norm1Z φ' ≤ 33 * N := by
  intro k
  induction k with
  | zero =>
    intro φ hR hC hM hP hv hn
    exact ⟨φ, hR, hC, hM, hP, Nat.eq_zero_of_le_zero hv, by omega⟩
  | succ k ih =>
    intro φ hR hC hM hP hv hn
    by_cases h0 : totalViol φ FR FC FM FP KR KC KM KP = 0
    · exact ⟨φ, hR, hC, hM, hP, h0, by omega⟩
    · have hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
          KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n := by omega
      have hstep : ∃ φ1 : ZMod n × ZMod n → ℤ,
          (∀ r, partSum φ1 Prod.fst r = if r ∈ KR then 1 else 0) ∧
          (∀ c, partSum φ1 Prod.snd c = if c ∈ KC then 1 else 0) ∧
          (∀ m, partSum φ1 dmZ m = if m ∈ KM then 1 else 0) ∧
          (∀ u, partSum φ1 dpZ u = if u ∈ KP then 1 else 0) ∧
          norm1Z φ1 ≤ norm1Z φ + 8 ∧
          totalViol φ1 FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
        by_cases h1 : 0 < partViol φ Prod.fst (FR ∪ KR)
        · exact step_row hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h1
        · by_cases h2 : 0 < partViol φ Prod.snd (FC ∪ KC)
          · exact step_col hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h2
          · have h34 : 0 < partViol φ dmZ (FM ∪ KM) ∨ 0 < partViol φ dpZ (FP ∪ KP) := by
              unfold totalViol at h0; omega
            exact step_diag hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h34
      rcases hstep with ⟨φ1, hR1, hC1, hM1, hP1, hn1, hv1⟩
      exact ih φ1 hR1 hC1 hM1 hP1 (by omega) (by omega)

-- Extract M0 and M1 matchings from a zero-violation φ'
private lemma extract_matchings_Z {n : ℕ} [NeZero n]
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) (N : ℕ)
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hv0 : totalViol φ FR FC FM FP KR KC KM KP = 0)
    (hnorm : norm1Z φ ≤ 33 * N) :
    ∃ (WR WC WM WP : Finset (ZMod n)) (M0 M1 : Finset (ZMod n × ZMod n)),
      WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
      Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) ∧
      M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dmZ = WM ∧ M0.image dpZ = WP ∧
      (∀ p ∈ M1, ∀ q ∈ M1, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) ∧
      M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
      M1.image dmZ = WM ∪ KM ∧ M1.image dpZ = WP ∪ KP := by
  classical
  have hpart0 : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      partViol φ proj (F ∪ K) = 0 →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) ∧ (∀ v, negDeg φ proj v ≤ 1) := by
    intro proj F K hp0
    have hzero : ∀ v : ZMod n, (if v ∈ F ∪ K then negDeg φ proj v else negDeg φ proj v - 1) = 0 := by
      intro v
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans (le_of_eq hp0))
    constructor
    · intro v hv; have := hzero v; rw [if_pos hv] at this; exact this
    · intro v; have := hzero v; split_ifs at this <;> omega
  have hR0 : partViol φ Prod.fst (FR ∪ KR) = 0 := by unfold totalViol at hv0; omega
  have hC0 : partViol φ Prod.snd (FC ∪ KC) = 0 := by unfold totalViol at hv0; omega
  have hM0_v : partViol φ dmZ (FM ∪ KM) = 0 := by unfold totalViol at hv0; omega
  have hP0 : partViol φ dpZ (FP ∪ KP) = 0 := by unfold totalViol at hv0; omega
  have hndR := hpart0 Prod.fst FR KR hR0
  have hndC := hpart0 Prod.snd FC KC hC0
  have hndM := hpart0 dmZ FM KM hM0_v
  have hndP := hpart0 dpZ FP KP hP0
  -- Relate posDeg and negDeg
  have hpart_bal : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v, partSum φ proj v = if v ∈ K then 1 else 0) →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      ∀ v, partSum (fun p ↦ posWt (φ p)) proj v =
        negDeg φ proj v + (if v ∈ K then 1 else 0) := by
    intro proj F K hsum _ _ v
    have hcast : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) - ((negDeg φ proj v : ℕ) : ℤ) =
        partSum φ proj v := by
      unfold negDeg partSum
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      unfold posWt negWt; omega
    have hK := hsum v
    rw [← hcast] at hK
    by_cases hv : v ∈ K
    · rw [if_pos hv] at hK ⊢
      have hz : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) = ((negDeg φ proj v + 1 : ℕ) : ℤ) := by
        push_cast; linear_combination hK
      exact Int.ofNat.inj hz
    · rw [if_neg hv] at hK ⊢
      have hz : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) = ((negDeg φ proj v : ℕ) : ℤ) := by
        linear_combination hK
      rw [add_zero]; exact Int.ofNat.inj hz
  -- Define M0 and M1
  let M0 : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ φ p < 0
  let M1 : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ 0 < φ p
  -- Generic matching + image lemma for M0 and M1
  have hM0_prop : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → proj p ≠ proj q) ∧
      Disjoint (M0.image proj) (F ∪ K) ∧
      (∀ v, v ∈ M0.image proj ↔ negDeg φ proj v = 1) := by
    intro proj F K hFK hle1
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq hpq hproj
      have hp_neg : 1 ≤ negWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
      have hq_neg : 1 ≤ negWt (φ q) := by
        have := (Finset.mem_filter.mp hq).2; unfold negWt; omega
      have h2 : 2 ≤ negDeg φ proj (proj p) := by
        unfold negDeg partSum
        have hsub : ({p, q} : Finset (ZMod n × ZMod n)) ⊆ univ.filter (fun x ↦ proj x = proj p) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hproj]
        calc 2 ≤ negWt (φ p) + negWt (φ q) := by omega
          _ = ∑ x ∈ ({p, q} : Finset (ZMod n × ZMod n)), negWt (φ x) := by
              rw [Finset.sum_pair hpq]
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
              Finset.sum_le_sum_of_subset hsub
      have := hle1 (proj p); omega
    · rw [Finset.disjoint_left]
      intro v hv hvFK
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      have hp_neg : 1 ≤ negWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
      have h1 : 1 ≤ negDeg φ proj (proj p) := by
        unfold negDeg partSum
        calc 1 ≤ negWt (φ p) := hp_neg
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
            Finset.single_le_sum (f := fun x ↦ negWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
      have := hFK (proj p) hvFK; omega
    · intro v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        have hp_neg : 1 ≤ negWt (φ p) := by
          have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
        have h1 : 1 ≤ negDeg φ proj (proj p) := by
          unfold negDeg partSum
          calc 1 ≤ negWt (φ p) := hp_neg
            _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
              Finset.single_le_sum (f := fun x ↦ negWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        have := hle1 (proj p); omega
      · intro h1
        have hex : ∃ p ∈ univ.filter (fun x ↦ proj x = v), 0 < negWt (φ p) := by
          by_contra hall
          push Not at hall
          have h0 : negDeg φ proj v = 0 := by
            unfold negDeg partSum
            exact Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero (hall p hp)
          omega
        rcases hex with ⟨p, hp, hpos⟩
        refine Finset.mem_image.mpr ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
        simp only [M0, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold negWt at hpos; omega
  have hM1_prop : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v, partSum φ proj v = if v ∈ K then 1 else 0) →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      (∀ p ∈ M1, ∀ q ∈ M1, p ≠ q → proj p ≠ proj q) ∧
      M1.image proj = M0.image proj ∪ K := by
    intro proj F K hsum hFK hle1
    have hbal := hpart_bal proj F K hsum hFK hle1
    have hpos_le1 : ∀ v, partSum (fun p ↦ posWt (φ p)) proj v ≤ 1 := by
      intro v
      have hb := hbal v
      by_cases hv : v ∈ K
      · have h0 := hFK v (Finset.mem_union_right _ hv); rw [if_pos hv, h0] at hb; omega
      · have h1 := hle1 v; rw [if_neg hv] at hb; omega
    have hM0_char := (hM0_prop proj F K hFK hle1).2.2
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq hproj
      have hp_pos : 1 ≤ posWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold posWt; omega
      have hq_pos : 1 ≤ posWt (φ q) := by
        have := (Finset.mem_filter.mp hq).2; unfold posWt; omega
      have h2 : 2 ≤ partSum (fun x ↦ posWt (φ x)) proj (proj p) := by
        unfold partSum
        have hsub : ({p, q} : Finset (ZMod n × ZMod n)) ⊆ univ.filter (fun x ↦ proj x = proj p) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hproj]
        calc 2 ≤ posWt (φ p) + posWt (φ q) := by omega
          _ = ∑ x ∈ ({p, q} : Finset (ZMod n × ZMod n)), posWt (φ x) := by
              rw [Finset.sum_pair hpq]
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), posWt (φ x) :=
              Finset.sum_le_sum_of_subset hsub
      have := hpos_le1 (proj p); omega
    · ext v
      rw [Finset.mem_union, hM0_char v]
      have hb := hbal v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        have hp_pos : 1 ≤ posWt (φ p) := by
          have := (Finset.mem_filter.mp hp).2; unfold posWt; omega
        have h1 : 1 ≤ partSum (fun x ↦ posWt (φ x)) proj (proj p) := by
          unfold partSum
          calc 1 ≤ posWt (φ p) := hp_pos
            _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), posWt (φ x) :=
              Finset.single_le_sum (f := fun x ↦ posWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        by_cases hvK : proj p ∈ K
        · exact Or.inr hvK
        · rw [if_neg hvK] at hb
          have := hle1 (proj p)
          exact Or.inl (by omega)
      · intro hv
        have hpos1 : 1 ≤ partSum (fun x ↦ posWt (φ x)) proj v := by
          rcases hv with hnd1 | hvK
          · rw [hnd1] at hb; split_ifs at hb <;> omega
          · rw [if_pos hvK] at hb; omega
        have hex : ∃ p ∈ univ.filter (fun x ↦ proj x = v), 0 < posWt (φ p) := by
          by_contra hall
          push Not at hall
          have h0 : partSum (fun x ↦ posWt (φ x)) proj v = 0 := by
            unfold partSum
            exact Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero (hall p hp)
          omega
        rcases hex with ⟨p, hp, hpos⟩
        refine Finset.mem_image.mpr ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
        simp only [M1, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold posWt at hpos; omega
  have hM0R := hM0_prop Prod.fst FR KR hndR.1 hndR.2
  have hM0C := hM0_prop Prod.snd FC KC hndC.1 hndC.2
  have hM0M := hM0_prop dmZ FM KM hndM.1 hndM.2
  have hM0P := hM0_prop dpZ FP KP hndP.1 hndP.2
  have hM1R := hM1_prop Prod.fst FR KR hR hndR.1 hndR.2
  have hM1C := hM1_prop Prod.snd FC KC hC hndC.1 hndC.2
  have hM1M := hM1_prop dmZ FM KM hM hndM.1 hndM.2
  have hM1P := hM1_prop dpZ FP KP hP hndP.1 hndP.2
  have hcard_eq : ∀ (proj : ZMod n × ZMod n → ZMod n),
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → proj p ≠ proj q) → (M0.image proj).card = M0.card := by
    intro proj hinj
    exact Finset.card_image_of_injOn fun p hp q hq h ↦ by
      by_contra hne; exact hinj p hp q hq hne h
  have hM0_card_le : M0.card ≤ 33 * N := by
    calc M0.card = ∑ p ∈ M0, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ M0, (φ p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          have := (Finset.mem_filter.mp hp).2
          omega
      _ ≤ norm1Z φ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ 33 * N := hnorm
  refine ⟨M0.image Prod.fst, M0.image Prod.snd, M0.image dmZ, M0.image dpZ, M0, M1,
    ?_, ?_, ?_, ?_, hM0R.2.1, hM0C.2.1, hM0M.2.1, hM0P.2.1,
    fun p hp q hq hne ↦ ⟨hM0R.1 p hp q hq hne, hM0C.1 p hp q hq hne,
      hM0M.1 p hp q hq hne, hM0P.1 p hp q hq hne⟩,
    rfl, rfl, rfl, rfl,
    fun p hp q hq hne ↦ ⟨hM1R.1 p hp q hq hne, hM1C.1 p hp q hq hne,
      hM1M.1 p hp q hq hne, hM1P.1 p hp q hq hne⟩,
    hM1R.2, hM1C.2, hM1M.2, hM1P.2⟩
  · rw [hcard_eq Prod.fst hM0R.1]; exact hM0_card_le
  · rw [hcard_eq Prod.snd hM0C.1, hcard_eq Prod.fst hM0R.1]
  · rw [hcard_eq dmZ hM0M.1, hcard_eq Prod.fst hM0R.1]
  · rw [hcard_eq dpZ hM0P.1, hcard_eq Prod.fst hM0R.1]

-- Final H2 theorem matching H2Spec verbatim
theorem dipole_elim_H2 :
    ∀ (n N : ℕ) (FR FC KR KC : Finset (Fin n)) (FM FP KM KP : Finset (ZMod n)) (φ : Fin n × Fin n → ℤ),
      let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
      let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
      let isM (M : Finset (Fin n × Fin n)) :=
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
      Odd n →
      (∀ r, ∑ c, φ (r, c) = if r ∈ KR then 1 else 0) →
      (∀ c, ∑ r, φ (r, c) = if c ∈ KC then 1 else 0) →
      (∀ m, ∑ p ∈ univ.filter (fun p ↦ dm p = m), φ p = if m ∈ KM then 1 else 0) →
      (∀ u, ∑ p ∈ univ.filter (fun p ↦ dp p = u), φ p = if u ∈ KP then 1 else 0) →
      ∑ p, (φ p).natAbs ≤ N →
      40 * (FR.card + FC.card + FM.card + FP.card + KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n →
      ∃ (WR WC : Finset (Fin n)) (WM WP : Finset (ZMod n)) (M0 M1 : Finset (Fin n × Fin n)),
        WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
        Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
        isM M0 ∧ M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dm = WM ∧ M0.image dp = WP ∧
        isM M1 ∧ M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
        M1.image dm = WM ∪ KM ∧ M1.image dp = WP ∪ KP := by
  intro n N FR FC KR KC FM FP KM KP φ dm dp isM hodd hR hC hM hP hnorm hroom
  have : NeZero n := ⟨by rcases hodd with ⟨t, rfl⟩; omega⟩
  let eqF := zmodFinEquiv n
  let eqP : (Fin n × Fin n) ≃ (ZMod n × ZMod n) := Equiv.prodCongr eqF eqF
  let φZ : ZMod n × ZMod n → ℤ := fun p ↦ φ (eqP.symm p)
  let FRZ := FR.map eqF.toEmbedding
  let FCZ := FC.map eqF.toEmbedding
  let KRZ := KR.map eqF.toEmbedding
  let KCZ := KC.map eqF.toEmbedding
  have hdm_eq : ∀ p : Fin n × Fin n, dmZ (eqP p) = dm p := fun _ ↦ rfl
  have hdp_eq : ∀ p : Fin n × Fin n, dpZ (eqP p) = dp p := fun _ ↦ rfl
  have hRZ : ∀ r, partSum φZ Prod.fst r = if r ∈ KRZ then 1 else 0 := by
    intro r
    rw [partSum_fst]
    have hsum : ∑ c : ZMod n, φZ (r, c) = ∑ c : Fin n, φ (eqF.symm r, c) := by
      refine (Fintype.sum_equiv eqF _ _ ?_).symm
      intro c; simp [φZ, eqP]
    rw [hsum, hR (eqF.symm r)]
    have hmem : eqF.symm r ∈ KR ↔ r ∈ KRZ := by
      simp only [KRZ, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨eqF.symm r, h, eqF.apply_symm_apply r⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    by_cases hr : r ∈ KRZ
    · rw [if_pos (hmem.mpr hr), if_pos hr]
    · rw [if_neg (mt hmem.mp hr), if_neg hr]
  have hCZ : ∀ c, partSum φZ Prod.snd c = if c ∈ KCZ then 1 else 0 := by
    intro c
    rw [partSum_snd]
    have hsum : ∑ r : ZMod n, φZ (r, c) = ∑ r : Fin n, φ (r, eqF.symm c) := by
      refine (Fintype.sum_equiv eqF _ _ ?_).symm
      intro r; simp [φZ, eqP]
    rw [hsum, hC (eqF.symm c)]
    have hmem : eqF.symm c ∈ KC ↔ c ∈ KCZ := by
      simp only [KCZ, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨eqF.symm c, h, eqF.apply_symm_apply c⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    by_cases hc : c ∈ KCZ
    · rw [if_pos (hmem.mpr hc), if_pos hc]
    · rw [if_neg (mt hmem.mp hc), if_neg hc]
  have hMZ : ∀ m, partSum φZ dmZ m = if m ∈ KM then 1 else 0 := by
    intro m
    unfold partSum
    have hsum : ∑ p ∈ univ.filter (fun p ↦ dmZ p = m), φZ p =
        ∑ q ∈ univ.filter (fun q ↦ dm q = m), φ q := by
      refine Finset.sum_nbij (fun p ↦ eqP.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hdm_eq, eqP.apply_symm_apply, hp]
      · intro a _ b _ h; exact eqP.symm.injective h
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨eqP q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdm_eq, hq]⟩), eqP.symm_apply_apply q⟩
      · intro _ _; rfl
    rw [hsum, hM m]
  have hPZ : ∀ u, partSum φZ dpZ u = if u ∈ KP then 1 else 0 := by
    intro u
    unfold partSum
    have hsum : ∑ p ∈ univ.filter (fun p ↦ dpZ p = u), φZ p =
        ∑ q ∈ univ.filter (fun q ↦ dp q = u), φ q := by
      refine Finset.sum_nbij (fun p ↦ eqP.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hdp_eq, eqP.apply_symm_apply, hp]
      · intro a _ b _ h; exact eqP.symm.injective h
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨eqP q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdp_eq, hq]⟩), eqP.symm_apply_apply q⟩
      · intro _ _; rfl
    rw [hsum, hP u]
  have hnormZ : norm1Z φZ ≤ N := by
    have heq : norm1Z φZ = ∑ p : Fin n × Fin n, (φ p).natAbs :=
      (Fintype.sum_equiv eqP _ _ (fun p ↦ by simp [φZ])).symm
    omega
  have hroomZ : 40 * (FRZ.card + FCZ.card + FM.card + FP.card +
      KRZ.card + KCZ.card + KM.card + KP.card + 33 * N) + 200 < n := by
    have h1 : FRZ.card = FR.card := Finset.card_map _
    have h2 : FCZ.card = FC.card := Finset.card_map _
    have h3 : KRZ.card = KR.card := Finset.card_map _
    have h4 : KCZ.card = KC.card := Finset.card_map _
    omega
  have htv_le : totalViol φZ FRZ FCZ FM FP KRZ KCZ KM KP ≤ 4 * N := by
    have := totalViol_le_four_norm1 φZ FRZ FCZ FM FP KRZ KCZ KM KP; omega
  rcases elim_violations hodd FRZ FCZ FM FP KRZ KCZ KM KP N hroomZ (4 * N) φZ
      hRZ hCZ hMZ hPZ htv_le (by omega) with ⟨φZ', hRZ', hCZ', hMZ', hPZ', hv0', hnorm'⟩
  rcases extract_matchings_Z FRZ FCZ FM FP KRZ KCZ KM KP N φZ' hRZ' hCZ' hMZ' hPZ' hv0' hnorm' with
    ⟨WRZ, WCZ, WM, WP, M0Z, M1Z, hWRc, hWCc, hWMc, hWPc,
     hdisR, hdisC, hdisM, hdisP,
     hM0_m, hM0R, hM0C, hM0M, hM0P,
     hM1_m, hM1R, hM1C, hM1M, hM1P⟩
  let WR := WRZ.map eqF.symm.toEmbedding
  let WC := WCZ.map eqF.symm.toEmbedding
  let M0 := M0Z.map eqP.symm.toEmbedding
  let M1 := M1Z.map eqP.symm.toEmbedding
  have himg_fst : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image Prod.fst = (S.image Prod.fst).map eqF.symm.toEmbedding := by
    intro S; ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, rfl⟩
  have himg_snd : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image Prod.snd = (S.image Prod.snd).map eqF.symm.toEmbedding := by
    intro S; ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q.2, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨c, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, rfl⟩
  have himg_dm : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image dm = S.image dmZ := by
    intro S; ext m
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [← hdm_eq, eqP.apply_symm_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, by rw [← hdm_eq, eqP.apply_symm_apply]⟩
  have himg_dp : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image dp = S.image dpZ := by
    intro S; ext u
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [← hdp_eq, eqP.apply_symm_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, by rw [← hdp_eq, eqP.apply_symm_apply]⟩
  have hpull_isM : ∀ S : Finset (ZMod n × ZMod n),
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) →
      isM (S.map eqP.symm.toEmbedding) := by
    intro S hS p hp q hq hpq
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    have hne' : p' ≠ q' := fun h ↦ hpq (by rw [h])
    have h4 := hS p' hp' q' hq' hne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h4.1 (eqF.symm.injective h)
    · intro h; exact h4.2.1 (eqF.symm.injective h)
    · intro h; exact h4.2.2.1 (by rw [← eqP.apply_symm_apply p', ← eqP.apply_symm_apply q', hdm_eq, hdm_eq]; exact h)
    · intro h; exact h4.2.2.2 (by rw [← eqP.apply_symm_apply p', ← eqP.apply_symm_apply q', hdp_eq, hdp_eq]; exact h)
  have hmap_union : ∀ (A : Finset (ZMod n)) (B : Finset (Fin n)),
      (A ∪ B.map eqF.toEmbedding).map eqF.symm.toEmbedding = A.map eqF.symm.toEmbedding ∪ B := by
    intro A B; ext x
    simp only [Finset.mem_map, Finset.mem_union, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨z, hz | ⟨y, hy, rfl⟩, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr (by simpa using hy)
    · rintro (⟨z, hz, rfl⟩ | hx)
      · exact ⟨z, Or.inl hz, rfl⟩
      · exact ⟨eqF x, Or.inr ⟨x, hx, rfl⟩, eqF.symm_apply_apply x⟩
  refine ⟨WR, WC, WM, WP, M0, M1, ?_, ?_, ?_, ?_, ?_, ?_, hdisM, hdisP,
    hpull_isM M0Z hM0_m, ?_, ?_, ?_, ?_,
    hpull_isM M1Z hM1_m, ?_, ?_, ?_, ?_⟩
  · simpa [WR] using hWRc
  · simp [WR, WC, hWCc]
  · simp [WR, hWMc]
  · simp [WR, hWPc]
  · rw [Finset.disjoint_left]
    intro x hx hxFK
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hzFK : z ∈ FRZ ∪ KRZ := by
      rcases Finset.mem_union.mp hxFK with h | h
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
    exact Finset.disjoint_left.mp hdisR hz hzFK
  · rw [Finset.disjoint_left]
    intro x hx hxFK
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hzFK : z ∈ FCZ ∪ KCZ := by
      rcases Finset.mem_union.mp hxFK with h | h
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
    exact Finset.disjoint_left.mp hdisC hz hzFK
  · rw [himg_fst, hM0R]
  · rw [himg_snd, hM0C]
  · rw [himg_dm, hM0M]
  · rw [himg_dp, hM0P]
  · rw [himg_fst, hM1R]; exact hmap_union WRZ KR
  · rw [himg_snd, hM1C]; exact hmap_union WCZ KC
  · rw [himg_dm, hM1M]
  · rw [himg_dp, hM1P]

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2


theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2.dipole_elim_H2
