import OMAStatements.S_mo_412763

open OMA.S_mo_412763

namespace DayStreetProof

/-! ### Helper lemmas on `Δ₊` morphisms -/

private lemma tau_eq_unique {k : ℕ} (f : DeltaHom k 1) : f = tau k := by
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim _ _

private lemma tau_one_eq_id : tau 1 = (OrderHom.id : DeltaHom 1 1) := by
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim _ _

private lemma zero_hom_unique {n : ℕ} (f g : DeltaHom 0 n) : f = g := by
  ext i
  exact Fin.elim0 i

private lemma deltaHom_zero_cod {m : ℕ} (f : DeltaHom m 0) : m = 0 := by
  cases m with
  | zero => rfl
  | succ k => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ k⟩)

private lemma deltaTensor_apply_val {m₁ n₁ m₂ n₂ : ℕ}
    (f : DeltaHom m₁ n₁) (g : DeltaHom m₂ n₂) (i : Fin (m₁ + m₂)) :
    (deltaTensor f g i).val =
      if h : i.val < m₁ then (f ⟨i.val, h⟩).val
      else n₁ + (g ⟨i.val - m₁, by omega⟩).val := by
  by_cases h : i.val < m₁
  · simp only [dif_pos h]
    exact congrArg Fin.val (dif_pos h)
  · simp only [dif_neg h]
    exact congrArg Fin.val (dif_neg h)

private lemma deltaTensor_id (m n : ℕ) :
    deltaTensor (OrderHom.id : DeltaHom m m) (OrderHom.id : DeltaHom n n) =
      (OrderHom.id : DeltaHom (m + n) (m + n)) := by
  ext i
  rw [deltaTensor_apply_val]
  split_ifs with h
  · rfl
  · change m + (i.val - m) = i.val
    omega

private lemma deltaTensor_comp {l₁ m₁ n₁ l₂ m₂ n₂ : ℕ}
    (f₁ : DeltaHom l₁ m₁) (g₁ : DeltaHom m₁ n₁)
    (f₂ : DeltaHom l₂ m₂) (g₂ : DeltaHom m₂ n₂) :
    (deltaTensor g₁ g₂).comp (deltaTensor f₁ f₂) =
      deltaTensor (g₁.comp f₁) (g₂.comp f₂) := by
  ext i
  change (deltaTensor g₁ g₂ (deltaTensor f₁ f₂ i)).val = (deltaTensor (g₁.comp f₁) (g₂.comp f₂) i).val
  rw [deltaTensor_apply_val]
  conv_rhs => rw [deltaTensor_apply_val]
  by_cases h1 : i.val < l₁
  · have hval : (deltaTensor f₁ f₂ i).val = (f₁ ⟨i.val, h1⟩).val := by
      rw [deltaTensor_apply_val, dif_pos h1]
    have h2 : (deltaTensor f₁ f₂ i).val < m₁ := hval ▸ (f₁ ⟨i.val, h1⟩).isLt
    rw [dif_pos h2, dif_pos h1]
    have hfin : (⟨(deltaTensor f₁ f₂ i).val, h2⟩ : Fin m₁) = f₁ ⟨i.val, h1⟩ := Fin.ext hval
    rw [hfin]
    rfl
  · have hval : (deltaTensor f₁ f₂ i).val = m₁ + (f₂ ⟨i.val - l₁, by omega⟩).val := by
      rw [deltaTensor_apply_val, dif_neg h1]
    have h2 : ¬ ((deltaTensor f₁ f₂ i).val < m₁) := by omega
    rw [dif_neg h2, dif_neg h1]
    have hfin : (⟨(deltaTensor f₁ f₂ i).val - m₁, by omega⟩ : Fin m₂) = f₂ ⟨i.val - l₁, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]
    rfl

/-- Cast a `DeltaHom` across equal source/target sizes. -/
private def castDelta {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : DeltaHom m₁ n₁) : DeltaHom m₂ n₂ :=
  hm ▸ hn ▸ f

private lemma castDelta_apply {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : DeltaHom m₁ n₁) (i : Fin m₂) :
    (castDelta hm hn f i).val = (f ⟨i.val, hm ▸ i.isLt⟩).val := by
  subst hm; subst hn; rfl

private lemma map_castDelta_functor (C : StrictMonCat) (F : StrictMonDeltaFunctor C)
    {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : DeltaHom m₁ n₁) :
    F.map (castDelta hm hn f) = F.map f := by
  subst hm; subst hn; rfl

private lemma map_castDelta_pseudo (K : StrictMon2Cat) (F : StrictMonDeltaPseudofunctor K)
    {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : DeltaHom m₁ n₁) :
    F.map (castDelta hm hn f) = F.map f := by
  subst hm; subst hn; rfl

/-- Number of elements of `Fin m` mapped by `f : Fin m →o Fin (n + 1)` into `{0, ..., n - 1}`. -/
private def splitIdx {m n : ℕ} (f : DeltaHom m (n + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (f i).val < n)).card

private lemma splitIdx_le {m n : ℕ} (f : DeltaHom m (n + 1)) : splitIdx f ≤ m := by
  unfold splitIdx
  calc
    (Finset.univ.filter (fun i : Fin m => (f i).val < n)).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m

private lemma splitIdx_lt_iff {m n : ℕ} (f : DeltaHom m (n + 1)) (i : Fin m) :
    (f i).val < n ↔ i.val < splitIdx f := by
  set S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => (f j).val < n)
  have hdown : ∀ a b : Fin m, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt (f.monotone hab) hb
  have hmem_iff : ∀ j : Fin m, j ∈ S ↔ j.val < S.card := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun a : Fin m => a.val ≤ j.val) ⊆ S := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hdown a j ha hj
      have hcard : (Finset.univ.filter (fun a : Fin m => a.val ≤ j.val)).card = j.val + 1 := by
        have hbij : (Finset.univ.filter (fun a : Fin m => a.val ≤ j.val)).card =
            (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr (by omega)
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro b hb
            have hblt : b < j.val + 1 := Finset.mem_range.mp hb
            exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
    · intro hj
      by_contra hj_not
      have hsub : S ⊆ Finset.univ.filter (fun a : Fin m => a.val < j.val) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hja : j ≤ a := Nat.le_of_not_lt hge
        exact hj_not (hdown j a hja ha)
      have hcard : (Finset.univ.filter (fun a : Fin m => a.val < j.val)).card = j.val := by
        have hbij : (Finset.univ.filter (fun a : Fin m => a.val < j.val)).card =
            (Finset.range j.val).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro b hb
            have hblt : b < j.val := Finset.mem_range.mp hb
            exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hblt, rfl⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
  simpa [S, splitIdx] using hmem_iff i

/-- Prefix restriction of `f : Fin m →o Fin (n + 1)` to its first `splitIdx f` inputs. -/
private def prefixMap {m n : ℕ} (f : DeltaHom m (n + 1)) : DeltaHom (splitIdx f) n where
  toFun i :=
    let j : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (splitIdx_le f)⟩
    ⟨(f j).val, (splitIdx_lt_iff f j).mpr i.isLt⟩
  monotone' a b hab := by
    exact f.monotone (show (⟨a.val, _⟩ : Fin m) ≤ ⟨b.val, _⟩ from hab)

private lemma split_decomp {m n : ℕ} (f : DeltaHom m (n + 1)) :
    f = castDelta (Nat.add_sub_of_le (splitIdx_le f)) rfl
      (deltaTensor (prefixMap f) (tau (m - splitIdx f))) := by
  ext i
  rw [castDelta_apply, deltaTensor_apply_val]
  by_cases hi : i.val < splitIdx f
  · rw [dif_pos hi]
    rfl
  · rw [dif_neg hi]
    have hge : ¬ (f i).val < n := mt (splitIdx_lt_iff f i).mp hi
    have hlt : (f i).val < n + 1 := (f i).isLt
    change (f i).val = n + 0
    omega

/-! ### Part 1: Strict monoidal category `C` -/

private def objPow (C : StrictMonCat) (A : C.Obj) : ℕ → C.Obj
  | 0 => C.unit
  | n + 1 => C.tensorObj (objPow C A n) A

private lemma objPow_one (C : StrictMonCat) (A : C.Obj) : objPow C A 1 = A := by
  simp [objPow, C.unit_tensor]

private lemma objPow_add (C : StrictMonCat) (A : C.Obj) (m n : ℕ) :
    objPow C A (m + n) = C.tensorObj (objPow C A m) (objPow C A n) := by
  induction n with
  | zero => simp [objPow, C.tensor_unit]
  | succ k ih => rw [← Nat.add_assoc, objPow, ih, objPow, C.tensor_assoc]

private def foldMul (C : StrictMonCat) (M : MonoidObj C) : ℕ → C.Mor
  | 0 => M.one
  | 1 => C.id M.carrier
  | k + 2 => C.comp (C.tensorMor (foldMul C M (k + 1)) (C.id M.carrier)) M.mul

private lemma dom_cod_foldMul (C : StrictMonCat) (M : MonoidObj C) (k : ℕ) :
    C.dom (foldMul C M k) = objPow C M.carrier k ∧ C.cod (foldMul C M k) = M.carrier := by
  match k with
  | 0 => exact ⟨M.dom_one, M.cod_one⟩
  | 1 =>
    simp [foldMul, objPow, C.dom_id, C.cod_id, C.unit_tensor]
  | k + 2 =>
    rcases dom_cod_foldMul C M (k + 1) with ⟨hdom, hcod⟩
    have hcd : C.cod (C.tensorMor (foldMul C M (k + 1)) (C.id M.carrier)) = C.dom M.mul := by
      rw [C.cod_tensor, hcod, C.cod_id, M.dom_mul]
    refine ⟨?_, ?_⟩
    · simp only [foldMul]
      rw [C.dom_comp _ _ hcd, C.dom_tensor, hdom, C.dom_id]
      rfl
    · simp only [foldMul]
      rw [C.cod_comp _ _ hcd, M.cod_mul]

private lemma foldMul_two (C : StrictMonCat) (M : MonoidObj C) :
    foldMul C M 2 = M.mul := by
  simp only [foldMul]
  rw [C.tensor_id, ← M.dom_mul, C.id_comp]

private lemma foldMul_add (C : StrictMonCat) (M : MonoidObj C) (a b : ℕ) :
    C.comp (C.tensorMor (foldMul C M a) (foldMul C M b)) M.mul = foldMul C M (a + b) := by
  induction b with
  | zero =>
    simp only [foldMul, Nat.add_zero]
    have hcod_a := (dom_cod_foldMul C M a).2
    have h1 : C.tensorMor (foldMul C M a) M.one =
        C.comp (C.tensorMor (foldMul C M a) (C.id C.unit))
          (C.tensorMor (C.id M.carrier) M.one) := by
      rw [C.tensor_comp _ _ _ _ (by rw [hcod_a, C.dom_id]) (by rw [C.cod_id, M.dom_one]),
        ← hcod_a, C.comp_id, ← M.dom_one, C.id_comp]
    rw [h1, C.comp_assoc _ _ _
      (by rw [C.cod_tensor, hcod_a, C.cod_id, C.dom_tensor, C.dom_id, M.dom_one])
      (by rw [C.cod_tensor, C.cod_id, M.cod_one, M.dom_mul]),
      M.mul_one, C.tensor_unit_mor, ← hcod_a, C.comp_id]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [foldMul]
      cases a with
      | zero =>
        simp only [foldMul]
        exact M.one_mul
      | succ a' =>
        rfl
    | succ j =>
      have hcod_a := (dom_cod_foldMul C M a).2
      have hcod_j := (dom_cod_foldMul C M (j + 1)).2
      have hstep : foldMul C M (j + 2) =
          C.comp (C.tensorMor (foldMul C M (j + 1)) (C.id M.carrier)) M.mul := rfl
      rw [hstep]
      have hcd_j : C.cod (C.tensorMor (foldMul C M (j + 1)) (C.id M.carrier)) = C.dom M.mul := by
        rw [C.cod_tensor, hcod_j, C.cod_id, M.dom_mul]
      have hsplit : C.tensorMor (foldMul C M a)
          (C.comp (C.tensorMor (foldMul C M (j + 1)) (C.id M.carrier)) M.mul) =
          C.comp (C.tensorMor (foldMul C M a) (C.tensorMor (foldMul C M (j + 1)) (C.id M.carrier)))
            (C.tensorMor (C.id M.carrier) M.mul) := by
        rw [C.tensor_comp _ _ _ _ (by rw [hcod_a, C.dom_id]) hcd_j,
          ← hcod_a, C.comp_id]
      rw [hsplit, C.comp_assoc _ _ _
        (by rw [C.cod_tensor, hcod_a, hcd_j, C.dom_tensor, C.dom_id])
        (by rw [C.cod_tensor, C.cod_id, M.cod_mul, M.dom_mul]),
        ← M.mul_assoc,
        ← C.comp_assoc _ _ _
          (by rw [C.cod_tensor, hcod_a, C.cod_tensor, hcod_j, C.cod_id, C.dom_tensor, M.dom_mul,
            C.dom_id, C.tensor_assoc])
          (by rw [C.cod_tensor, M.cod_mul, C.cod_id, M.dom_mul]),
        ← C.tensor_mor_assoc,
        C.tensor_comp _ _ _ _
          (by rw [C.cod_tensor, hcod_a, hcod_j, M.dom_mul])
          (by rw [C.cod_id, C.dom_id]),
        ih, show C.comp (C.id M.carrier) (C.id M.carrier) = C.id M.carrier from by
          have h := C.id_comp (C.id M.carrier); rw [C.dom_id] at h; exact h]
      have hadd : a + (j + 1) + 1 = a + (j + 2) := by omega
      cases hq : a + (j + 1) with
      | zero => omega
      | succ p =>
        have hp : a + (j + 2) = p + 2 := by omega
        rw [hp]
        rfl

/-- Build a strict monoidal morphism assignment `Δ₊ → C` from a monoid object `M`. -/
private def mapOfMonoid (C : StrictMonCat) (M : MonoidObj C) :
    {m n : ℕ} → DeltaHom m n → C.Mor
  | _, 0, _ => C.id C.unit
  | m, _ + 1, f =>
    C.tensorMor (mapOfMonoid C M (prefixMap f)) (foldMul C M (m - splitIdx f))

private lemma dom_cod_mapOfMonoid (C : StrictMonCat) (M : MonoidObj C)
    {m n : ℕ} (f : DeltaHom m n) :
    C.dom (mapOfMonoid C M f) = objPow C M.carrier m ∧
    C.cod (mapOfMonoid C M f) = objPow C M.carrier n := by
  induction n generalizing m with
  | zero =>
    have hm := deltaHom_zero_cod f
    subst hm
    simp [mapOfMonoid, objPow, C.dom_id, C.cod_id]
  | succ k ih =>
    rcases ih (prefixMap f) with ⟨hd1, hc1⟩
    rcases dom_cod_foldMul C M (m - splitIdx f) with ⟨hd2, hc2⟩
    refine ⟨?_, ?_⟩
    · simp only [mapOfMonoid]
      rw [C.dom_tensor, hd1, hd2, ← objPow_add, Nat.add_sub_of_le (splitIdx_le f)]
    · simp only [mapOfMonoid]
      rw [C.cod_tensor, hc1, hc2, objPow]

private lemma mapOfMonoid_castDelta (C : StrictMonCat) (M : MonoidObj C)
    {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : DeltaHom m₁ n₁) :
    mapOfMonoid C M (castDelta hm hn f) = mapOfMonoid C M f := by
  subst hm; subst hn; rfl

private lemma mapOfMonoid_tau (C : StrictMonCat) (M : MonoidObj C) (k : ℕ) :
    mapOfMonoid C M (tau k) = foldMul C M k := by
  have hs : splitIdx (tau k) = 0 := by
    unfold splitIdx
    simp [tau]
  simp only [mapOfMonoid]
  rw [hs, Nat.sub_zero, C.unit_tensor_mor]

private lemma mapOfMonoid_id (C : StrictMonCat) (M : MonoidObj C) (n : ℕ) :
    mapOfMonoid C M (OrderHom.id : DeltaHom n n) = C.id (objPow C M.carrier n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : splitIdx (OrderHom.id : DeltaHom (k + 1) (k + 1)) = k := by
      simp only [splitIdx, OrderHom.id_coe, id_eq]
      have hbij : (Finset.univ.filter (fun i : Fin (k + 1) => i.val < k)).card =
          (Finset.range k).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha; simp at ha; exact Finset.mem_range.mpr ha
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro b hb; exact ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
            by simp [Finset.mem_range.mp hb], rfl⟩
      rw [hbij, Finset.card_range]
    have hpre : prefixMap (OrderHom.id : DeltaHom (k + 1) (k + 1)) =
        castDelta hs.symm rfl (OrderHom.id : DeltaHom k k) := by
      ext i
      rw [castDelta_apply]
      rfl
    simp only [mapOfMonoid]
    rw [hpre, mapOfMonoid_castDelta, ih, hs, Nat.add_sub_cancel_left]
    simp only [foldMul]
    rw [C.tensor_id, objPow]

private lemma mapOfMonoid_tensor (C : StrictMonCat) (M : MonoidObj C)
    {m₁ n₁ m₂ n₂ : ℕ} (f : DeltaHom m₁ n₁) (g : DeltaHom m₂ n₂) :
    mapOfMonoid C M (deltaTensor f g) = C.tensorMor (mapOfMonoid C M f) (mapOfMonoid C M g) := by
  induction n₂ generalizing m₂ with
  | zero =>
    have hm₂ := deltaHom_zero_cod g
    subst hm₂
    have heq : deltaTensor f g = castDelta (Nat.add_zero m₁).symm (Nat.add_zero n₁).symm f := by
      ext i
      rw [castDelta_apply, deltaTensor_apply_val]
      have hi : i.val < m₁ := by omega
      rw [dif_pos hi]
    rw [heq, mapOfMonoid_castDelta]
    simp only [mapOfMonoid, C.tensor_unit_mor]
  | succ k ih =>
    let fg : DeltaHom (m₁ + m₂) ((n₁ + k) + 1) := @deltaTensor m₁ n₁ m₂ (k + 1) f g
    have hfg_val : ∀ i : Fin (m₁ + m₂), (fg i).val =
        if h : i.val < m₁ then (f ⟨i.val, h⟩).val
        else n₁ + (g ⟨i.val - m₁, by omega⟩).val := fun i => deltaTensor_apply_val f g i
    have hs : splitIdx fg = m₁ + splitIdx g := by
      have hlt : ∀ i : Fin (m₁ + m₂),
          (fg i).val < n₁ + k ↔ i.val < m₁ + splitIdx g := by
        intro i
        rw [hfg_val i]
        by_cases hi : i.val < m₁
        · rw [dif_pos hi]
          have hf := (f ⟨i.val, hi⟩).isLt
          constructor <;> intro _ <;> omega
        · rw [dif_neg hi]
          have hg : (g ⟨i.val - m₁, by omega⟩).val < k ↔ i.val - m₁ < splitIdx g :=
            splitIdx_lt_iff g ⟨i.val - m₁, by omega⟩
          constructor
          · intro h; have : (g ⟨i.val - m₁, by omega⟩).val < k := by omega
            have := hg.mp this; omega
          · intro h; have : i.val - m₁ < splitIdx g := by omega
            have := hg.mpr this; omega
      have hcard : splitIdx fg =
          (Finset.univ.filter (fun i : Fin (m₁ + m₂) => i.val < m₁ + splitIdx g)).card := by
        unfold splitIdx
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt i
      rw [hcard]
      have hle : m₁ + splitIdx g ≤ m₁ + m₂ := Nat.add_le_add_left (splitIdx_le g) m₁
      have hbij : (Finset.univ.filter (fun i : Fin (m₁ + m₂) => i.val < m₁ + splitIdx g)).card =
          (Finset.range (m₁ + splitIdx g)).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha; simp at ha; exact Finset.mem_range.mpr ha
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro b hb; exact ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
            by simp [Finset.mem_range.mp hb], rfl⟩
      rw [hbij, Finset.card_range]
    have hpre : prefixMap fg = castDelta hs.symm rfl (deltaTensor f (prefixMap g)) := by
      ext i
      rw [castDelta_apply, deltaTensor_apply_val]
      change (fg ⟨i.val, Nat.lt_of_lt_of_le i.isLt (splitIdx_le fg)⟩).val = _
      rw [hfg_val]
      by_cases hi : i.val < m₁
      · rw [dif_pos hi, dif_pos hi]
      · rw [dif_neg hi, dif_neg hi]
        rfl
    have hsub : m₁ + m₂ - splitIdx fg = m₂ - splitIdx g := by
      rw [hs]; omega
    change C.tensorMor (mapOfMonoid C M (prefixMap fg)) (foldMul C M (m₁ + m₂ - splitIdx fg)) = _
    rw [hpre, mapOfMonoid_castDelta, ih (prefixMap g), hsub, C.tensor_mor_assoc]
    rfl

private lemma comp_mapOfMonoid_foldMul (C : StrictMonCat) (M : MonoidObj C)
    {l m : ℕ} (f : DeltaHom l m) :
    C.comp (mapOfMonoid C M f) (foldMul C M m) = foldMul C M l := by
  induction m generalizing l with
  | zero =>
    have hl := deltaHom_zero_cod f
    subst hl
    simp only [mapOfMonoid, foldMul]
    rw [← M.dom_one, C.id_comp]
  | succ k ih =>
    have hdecomp := split_decomp f
    set m₁ := splitIdx f
    set m₂ := l - m₁
    have hadd : m₁ + m₂ = l := Nat.add_sub_of_le (splitIdx_le f)
    rw [hdecomp, mapOfMonoid_castDelta, mapOfMonoid_tensor, mapOfMonoid_tau]
    cases k with
    | zero =>
      have hm₁ : splitIdx f = 0 := deltaHom_zero_cod (prefixMap f)
      have hml : l - splitIdx f = l := by omega
      simp only [mapOfMonoid, foldMul]
      rw [C.unit_tensor_mor, hml, ← (dom_cod_foldMul C M l).2, C.comp_id]
    | succ k' =>
      have hfold : foldMul C M (k' + 2) =
          C.comp (C.tensorMor (foldMul C M (k' + 1)) (C.id M.carrier)) M.mul := rfl
      rw [hfold, ← C.comp_assoc _ _ _
        (by
          rw [C.cod_tensor, (dom_cod_mapOfMonoid C M (prefixMap f)).2,
            (dom_cod_foldMul C M m₂).2, C.dom_tensor,
            (dom_cod_foldMul C M (k' + 1)).1, C.dom_id])
        (by rw [C.cod_tensor, (dom_cod_foldMul C M (k' + 1)).2, C.cod_id, M.dom_mul]),
        C.tensor_comp _ _ _ _
          (by rw [(dom_cod_mapOfMonoid C M (prefixMap f)).2, (dom_cod_foldMul C M (k' + 1)).1])
          (by rw [(dom_cod_foldMul C M m₂).2, C.dom_id]),
        ih (prefixMap f), ← (dom_cod_foldMul C M m₂).2, C.comp_id, foldMul_add, hadd]

private lemma mapOfMonoid_comp (C : StrictMonCat) (M : MonoidObj C)
    {l m n : ℕ} (f : DeltaHom l m) (g : DeltaHom m n) :
    mapOfMonoid C M (g.comp f) = C.comp (mapOfMonoid C M f) (mapOfMonoid C M g) := by
  induction n generalizing l m with
  | zero =>
    have hm := deltaHom_zero_cod g
    subst hm
    have hl := deltaHom_zero_cod f
    subst hl
    simp only [mapOfMonoid]
    have h := C.id_comp (C.id C.unit)
    rw [C.dom_id] at h
    exact h.symm
  | succ k ih =>
    -- Split `g` into `g₁ ⊕ tau r` where `m = m₁ + r`
    set m₁ := splitIdx g
    set r := m - m₁
    have hm_eq : m₁ + r = m := Nat.add_sub_of_le (splitIdx_le g)
    -- Split `f` at the threshold `m₁`: inputs mapping to `< m₁` vs `≥ m₁`
    set l₁ := (Finset.univ.filter (fun i : Fin l => (f i).val < m₁)).card
    set l₂ := l - l₁
    have hl₁_le : l₁ ≤ l := by
      calc l₁ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_filter_le _ _
        _ = l := Fintype.card_fin l
    have hl_eq : l₁ + l₂ = l := Nat.add_sub_of_le hl₁_le
    -- Observe: `(g (f i)).val < k ↔ (f i).val < m₁`
    have hsplit_gf : splitIdx (g.comp f) = l₁ := by
      unfold splitIdx
      congr 1
      ext i
      simp [splitIdx_lt_iff g (f i), m₁]
    have hlt_f : ∀ i : Fin l, (f i).val < m₁ ↔ i.val < l₁ := by
      intro i
      simpa [hsplit_gf, m₁, splitIdx_lt_iff g (f i)] using splitIdx_lt_iff (g.comp f) i
    let f₁ : DeltaHom l₁ m₁ :=
      { toFun := fun i =>
          let j : Fin l := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl₁_le⟩
          ⟨(f j).val, (hlt_f j).mpr i.isLt⟩
        monotone' := fun a b hab => f.monotone (show (⟨a.val, _⟩ : Fin l) ≤ ⟨b.val, _⟩ from hab) }
    let f₂ : DeltaHom l₂ r :=
      { toFun := fun i =>
          let j : Fin l := ⟨l₁ + i.val, by omega⟩
          have hge : m₁ ≤ (f j).val := Nat.le_of_not_lt (mt (hlt_f j).mp (by dsimp [j]; omega))
          ⟨(f j).val - m₁, by have := (f j).isLt; have := hm_eq; omega⟩
        monotone' := fun a b hab => by
          have hle : (f ⟨l₁ + a.val, by omega⟩).val ≤ (f ⟨l₁ + b.val, by omega⟩).val :=
            f.monotone (show (⟨l₁ + a.val, _⟩ : Fin l) ≤ ⟨l₁ + b.val, _⟩ from
              Nat.add_le_add_left hab l₁)
          exact Nat.sub_le_sub_right hle m₁ }
    have hf_decomp : f = castDelta hl_eq hm_eq (deltaTensor f₁ f₂) := by
      ext i
      rw [castDelta_apply, deltaTensor_apply_val]
      by_cases hi : i.val < l₁
      · rw [dif_pos hi]
        rfl
      · rw [dif_neg hi]
        have hge : m₁ ≤ (f i).val := Nat.le_of_not_lt (mt (hlt_f i).mp hi)
        have hidx : l₁ + (i.val - l₁) = i.val := by omega
        have hfin : (⟨l₁ + (i.val - l₁), by omega⟩ : Fin l) = i := Fin.ext hidx
        change (f i).val = m₁ + ((f ⟨l₁ + (i.val - l₁), by omega⟩).val - m₁)
        rw [hfin]
        omega
    have hgf_pre : prefixMap (g.comp f) = castDelta hsplit_gf.symm rfl ((prefixMap g).comp f₁) := by
      ext i
      rw [castDelta_apply]
      rfl
    have hgf_sub : l - splitIdx (g.comp f) = l₂ := by rw [hsplit_gf]
    have hg_decomp := split_decomp g
    calc
      mapOfMonoid C M (g.comp f)
          = C.tensorMor (mapOfMonoid C M (prefixMap (g.comp f)))
              (foldMul C M (l - splitIdx (g.comp f))) := rfl
      _ = C.tensorMor (mapOfMonoid C M ((prefixMap g).comp f₁)) (foldMul C M l₂) := by
            rw [hgf_pre, mapOfMonoid_castDelta, hgf_sub]
      _ = C.tensorMor (C.comp (mapOfMonoid C M f₁) (mapOfMonoid C M (prefixMap g)))
            (C.comp (mapOfMonoid C M f₂) (foldMul C M r)) := by
            rw [ih f₁ (prefixMap g), comp_mapOfMonoid_foldMul C M f₂]
      _ = C.comp (C.tensorMor (mapOfMonoid C M f₁) (mapOfMonoid C M f₂))
            (C.tensorMor (mapOfMonoid C M (prefixMap g)) (foldMul C M r)) := by
            rw [← C.tensor_comp _ _ _ _
              (by rw [(dom_cod_mapOfMonoid C M f₁).2, (dom_cod_mapOfMonoid C M (prefixMap g)).1])
              (by rw [(dom_cod_mapOfMonoid C M f₂).2, (dom_cod_foldMul C M r).1])]
      _ = C.comp (mapOfMonoid C M f) (mapOfMonoid C M g) := by
            have hmf : mapOfMonoid C M f = C.tensorMor (mapOfMonoid C M f₁) (mapOfMonoid C M f₂) := by
              rw [hf_decomp, mapOfMonoid_castDelta, mapOfMonoid_tensor]
            have hmg : mapOfMonoid C M g =
                C.tensorMor (mapOfMonoid C M (prefixMap g)) (foldMul C M r) := rfl
            rw [hmf, hmg]

private def functorOfMonoid (C : StrictMonCat) (M : MonoidObj C) : StrictMonDeltaFunctor C where
  obj := objPow C M.carrier
  obj_zero := rfl
  obj_add := objPow_add C M.carrier
  map := mapOfMonoid C M
  dom_map := fun f => (dom_cod_mapOfMonoid C M f).1
  cod_map := fun f => (dom_cod_mapOfMonoid C M f).2
  map_id := mapOfMonoid_id C M
  map_comp := mapOfMonoid_comp C M
  map_tensor := mapOfMonoid_tensor C M

private def monoidOfFunctor (C : StrictMonCat) (F : StrictMonDeltaFunctor C) : MonoidObj C where
  carrier := F.obj 1
  mul := F.map (tau 2)
  one := F.map (tau 0)
  dom_mul := by rw [F.dom_map, show (2 : ℕ) = 1 + 1 from rfl, F.obj_add]
  cod_mul := F.cod_map (tau 2)
  dom_one := by rw [F.dom_map, F.obj_zero]
  cod_one := F.cod_map (tau 0)
  mul_assoc := by
    have hL : (tau 2).comp (deltaTensor (tau 2) (OrderHom.id : DeltaHom 1 1)) = tau 3 :=
      tau_eq_unique _
    have hR : (tau 2).comp (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 2)) = tau 3 :=
      tau_eq_unique _
    rw [← F.map_id 1, ← F.map_tensor, ← F.map_tensor, ← F.map_comp, ← F.map_comp, hL, hR]
  one_mul := by
    have h : (tau 2).comp (deltaTensor (tau 0) (OrderHom.id : DeltaHom 1 1)) =
        castDelta (Nat.zero_add 1).symm rfl (OrderHom.id : DeltaHom 1 1) := by
      apply OrderHom.ext; funext i; exact Subsingleton.elim _ _
    rw [← F.map_id 1, ← F.map_tensor, ← F.map_comp, h, map_castDelta_functor]
  mul_one := by
    have h : (tau 2).comp (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 0)) =
        castDelta (Nat.add_zero 1).symm rfl (OrderHom.id : DeltaHom 1 1) := by
      apply OrderHom.ext; funext i; exact Subsingleton.elim _ _
    rw [← F.map_id 1, ← F.map_tensor, ← F.map_comp, h, map_castDelta_functor]

private lemma functor_ext (C : StrictMonCat) (F G : StrictMonDeltaFunctor C)
    (hobj : ∀ n, F.obj n = G.obj n)
    (hmap : ∀ {m n} (f : DeltaHom m n), F.map f = G.map f) : F = G := by
  cases F with
  | mk objF _ _ mapF _ _ _ _ _ =>
  cases G with
  | mk objG _ _ mapG _ _ _ _ _ =>
  have hobj' : objF = objG := funext hobj
  have hmap' : @mapF = @mapG := by
    funext m n f
    exact hmap f
  subst hobj'
  subst hmap'
  rfl

private lemma monoid_ext (C : StrictMonCat) (M N : MonoidObj C)
    (hc : M.carrier = N.carrier) (hm : M.mul = N.mul) (ho : M.one = N.one) : M = N := by
  cases M; cases N
  simp only at hc hm ho
  subst hc; subst hm; subst ho
  rfl

private lemma foldMul_monoidOfFunctor (C : StrictMonCat) (F : StrictMonDeltaFunctor C) :
    ∀ k : ℕ, foldMul C (monoidOfFunctor C F) k = F.map (tau k)
  | 0 => rfl
  | 1 => by
    simp only [foldMul, monoidOfFunctor]
    rw [← F.map_id 1, tau_one_eq_id]
  | k + 2 => by
    have ih := foldMul_monoidOfFunctor C F (k + 1)
    simp only [foldMul]
    rw [ih]
    dsimp [monoidOfFunctor]
    rw [← F.map_id 1, ← F.map_tensor, ← F.map_comp]
    congr 1

private def deltaFunctorEquiv (C : StrictMonCat) : StrictMonDeltaFunctor C ≃ MonoidObj C where
  toFun := monoidOfFunctor C
  invFun := functorOfMonoid C
  left_inv := fun F => by
    apply functor_ext C
    · intro n
      induction n with
      | zero => exact F.obj_zero.symm
      | succ k ih =>
        change C.tensorObj ((functorOfMonoid C (monoidOfFunctor C F)).obj k) (F.obj 1) = F.obj (k + 1)
        rw [ih, ← F.obj_add]
    · intro m n f
      induction n generalizing m with
      | zero =>
        have hm := deltaHom_zero_cod f
        subst hm
        have hf : f = (OrderHom.id : DeltaHom 0 0) := zero_hom_unique _ _
        rw [hf, F.map_id 0, F.obj_zero]
        rfl
      | succ k ih =>
        change C.tensorMor ((functorOfMonoid C (monoidOfFunctor C F)).map (prefixMap f))
            (foldMul C (monoidOfFunctor C F) (m - splitIdx f)) = F.map f
        rw [ih (prefixMap f), foldMul_monoidOfFunctor C F (m - splitIdx f), ← F.map_tensor]
        have hdecomp := split_decomp f
        conv_rhs => rw [hdecomp]
        rw [map_castDelta_functor]
  right_inv := fun M => by
    apply monoid_ext C
    · exact objPow_one C M.carrier
    · dsimp [monoidOfFunctor, functorOfMonoid]
      rw [mapOfMonoid_tau, foldMul_two]
    · dsimp [monoidOfFunctor, functorOfMonoid]
      rw [mapOfMonoid_tau]
      rfl

/-! ### Part 2: Strict monoidal pseudofunctor `Δ₊ → K` → Pseudomonoid in `K` -/

private lemma id2_vcomp_of_src (K : StrictMon2Cat) {f : K.Mor} {α : K.Two} (h : K.src α = f) :
    K.vcomp (K.id2 f) α = α := by
  subst h
  exact K.id2_vcomp α

private def twoIsoSymm (K : StrictMon2Cat) {f g : K.Mor} (e : TwoIso K f g) : TwoIso K g f where
  hom := e.inv
  inv := e.hom
  src_hom := e.src_inv
  tgt_hom := e.tgt_inv
  src_inv := e.src_hom
  tgt_inv := e.tgt_hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def twoIsoTrans (K : StrictMon2Cat) {f g h : K.Mor}
    (e₁ : TwoIso K f g) (e₂ : TwoIso K g h) : TwoIso K f h where
  hom := K.vcomp e₁.hom e₂.hom
  inv := K.vcomp e₂.inv e₁.inv
  src_hom := by rw [K.src_vcomp _ _ (by rw [e₁.tgt_hom, e₂.src_hom]), e₁.src_hom]
  tgt_hom := by rw [K.tgt_vcomp _ _ (by rw [e₁.tgt_hom, e₂.src_hom]), e₂.tgt_hom]
  src_inv := by rw [K.src_vcomp _ _ (by rw [e₂.tgt_inv, e₁.src_inv]), e₂.src_inv]
  tgt_inv := by rw [K.tgt_vcomp _ _ (by rw [e₂.tgt_inv, e₁.src_inv]), e₁.tgt_inv]
  hom_inv := by
    calc
      K.vcomp (K.vcomp e₁.hom e₂.hom) (K.vcomp e₂.inv e₁.inv)
          = K.vcomp e₁.hom (K.vcomp e₂.hom (K.vcomp e₂.inv e₁.inv)) :=
            K.vcomp_assoc _ _ _ (by rw [e₁.tgt_hom, e₂.src_hom])
              (by rw [e₂.tgt_hom, K.src_vcomp _ _ (by rw [e₂.tgt_inv, e₁.src_inv]), e₂.src_inv])
      _ = K.vcomp e₁.hom (K.vcomp (K.vcomp e₂.hom e₂.inv) e₁.inv) := by
            congr 1
            exact (K.vcomp_assoc _ _ _ (by rw [e₂.tgt_hom, e₂.src_inv])
              (by rw [e₂.tgt_inv, e₁.src_inv])).symm
      _ = K.vcomp e₁.hom (K.vcomp (K.id2 g) e₁.inv) := by rw [e₂.hom_inv]
      _ = K.vcomp e₁.hom e₁.inv := by rw [id2_vcomp_of_src K e₁.src_inv]
      _ = K.id2 f := e₁.hom_inv
  inv_hom := by
    calc
      K.vcomp (K.vcomp e₂.inv e₁.inv) (K.vcomp e₁.hom e₂.hom)
          = K.vcomp e₂.inv (K.vcomp e₁.inv (K.vcomp e₁.hom e₂.hom)) :=
            K.vcomp_assoc _ _ _ (by rw [e₂.tgt_inv, e₁.src_inv])
              (by rw [e₁.tgt_inv, K.src_vcomp _ _ (by rw [e₁.tgt_hom, e₂.src_hom]), e₁.src_hom])
      _ = K.vcomp e₂.inv (K.vcomp (K.vcomp e₁.inv e₁.hom) e₂.hom) := by
            congr 1
            exact (K.vcomp_assoc _ _ _ (by rw [e₁.tgt_inv, e₁.src_hom])
              (by rw [e₁.tgt_hom, e₂.src_hom])).symm
      _ = K.vcomp e₂.inv (K.vcomp (K.id2 g) e₂.hom) := by rw [e₁.inv_hom]
      _ = K.vcomp e₂.inv e₂.hom := by rw [id2_vcomp_of_src K e₂.src_hom]
      _ = K.id2 h := e₂.inv_hom

private lemma vcomp_cancel_right (K : StrictMon2Cat) {f g h : K.Mor}
    (α β : K.Two) (e : TwoIso K g h)
    (_hsrcα : K.src α = f) (htgtα : K.tgt α = g)
    (_hsrcβ : K.src β = f) (htgtβ : K.tgt β = g)
    (heq : K.vcomp α e.hom = K.vcomp β e.hom) : α = β := by
  have hα : K.vcomp α (K.id2 g) = α := by rw [← htgtα, K.vcomp_id2]
  have hβ : K.vcomp β (K.id2 g) = β := by rw [← htgtβ, K.vcomp_id2]
  calc
    α = K.vcomp α (K.id2 g) := hα.symm
    _ = K.vcomp α (K.vcomp e.hom e.inv) := by rw [e.hom_inv]
    _ = K.vcomp (K.vcomp α e.hom) e.inv :=
          (K.vcomp_assoc _ _ _ (by rw [htgtα, e.src_hom]) (by rw [e.tgt_hom, e.src_inv])).symm
    _ = K.vcomp (K.vcomp β e.hom) e.inv := by rw [heq]
    _ = K.vcomp β (K.vcomp e.hom e.inv) :=
          K.vcomp_assoc _ _ _ (by rw [htgtβ, e.src_hom]) (by rw [e.tgt_hom, e.src_inv])
    _ = K.vcomp β (K.id2 g) := by rw [e.hom_inv]
    _ = β := hβ

/-- Shorthand `c(f, g)` for the compositor 2-cell of `F`. -/
private abbrev cmp (K : StrictMon2Cat) (F : StrictMonDeltaPseudofunctor K)
    {l m n : ℕ} (f : DeltaHom l m) (g : DeltaHom m n) : K.Two :=
  (F.compositor f g).hom

/-- Canonical 2-isomorphism `F(f) ; F(g) ; F(h) ⇒ F(h ∘ g ∘ f)`. -/
private def tripleComp (K : StrictMon2Cat) (F : StrictMonDeltaPseudofunctor K)
    {k l m n : ℕ} (f : DeltaHom k l) (g : DeltaHom l m) (h : DeltaHom m n) :
    TwoIso K (K.comp1 (F.map f) (K.comp1 (F.map g) (F.map h))) (F.map (h.comp (g.comp f))) :=
  let e1 : TwoIso K (K.comp1 (F.map f) (K.comp1 (F.map g) (F.map h)))
      (K.comp1 (F.map f) (F.map (h.comp g))) :=
    { hom := K.whiskerL (F.map f) (F.compositor g h).hom
      inv := K.whiskerL (F.map f) (F.compositor g h).inv
      src_hom := by
        rw [K.src_whiskerL _ _ (by rw [F.cod_map, (F.compositor g h).src_hom,
          K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.dom_map]),
          (F.compositor g h).src_hom]
      tgt_hom := by
        rw [K.tgt_whiskerL _ _ (by rw [F.cod_map, (F.compositor g h).src_hom,
          K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.dom_map]),
          (F.compositor g h).tgt_hom]
      src_inv := by
        rw [K.src_whiskerL _ _ (by rw [F.cod_map, (F.compositor g h).src_inv, F.dom_map]),
          (F.compositor g h).src_inv]
      tgt_inv := by
        rw [K.tgt_whiskerL _ _ (by rw [F.cod_map, (F.compositor g h).src_inv, F.dom_map]),
          (F.compositor g h).tgt_inv]
      hom_inv := by
        rw [← K.whiskerL_vcomp _ _ _ (by rw [F.cod_map, (F.compositor g h).src_hom,
          K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.dom_map])
          (by rw [(F.compositor g h).tgt_hom, (F.compositor g h).src_inv]),
          (F.compositor g h).hom_inv,
          K.whiskerL_id2 _ _ (by rw [F.cod_map, K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]),
            F.dom_map])]
      inv_hom := by
        rw [← K.whiskerL_vcomp _ _ _ (by rw [F.cod_map, (F.compositor g h).src_inv, F.dom_map])
          (by rw [(F.compositor g h).tgt_inv, (F.compositor g h).src_hom]),
          (F.compositor g h).inv_hom,
          K.whiskerL_id2 _ _ (by rw [F.cod_map, F.dom_map])] }
  twoIsoTrans K e1 (F.compositor f (h.comp g))

private lemma pseudomonoidOfPseudofunctor (K : StrictMon2Cat)
    (F : StrictMonDeltaPseudofunctor K) :
    ∃ M : Pseudomonoid K,
      M.carrier = F.obj 1 ∧
      M.mul = F.map (tau 2) ∧
      M.one = F.map (tau 0) := by
  let A := F.obj 1
  let μ := F.map (tau 2)
  let η := F.map (tau 0)
  let i := K.id1 A
  have hi_eq : F.map (OrderHom.id : DeltaHom 1 1) = i := F.map_id 1
  have hi_dom : K.dom i = A := K.dom_id1 A
  have hi_cod : K.cod i = A := K.cod_id1 A
  have hi_comp : K.comp1 i i = i := by
    have h := K.id1_comp1 i; rw [hi_dom] at h; exact h
  have hid2_vcomp : ∀ f : K.Mor, K.vcomp (K.id2 f) (K.id2 f) = K.id2 f := fun f => by
    have h := K.id2_vcomp (K.id2 f); rw [K.src_id2] at h; exact h
  have hdom_μ : K.dom μ = K.tensorObj A A := by
    rw [F.dom_map, show (2 : ℕ) = 1 + 1 from rfl, F.obj_add]
  have hcod_μ : K.cod μ = A := F.cod_map (tau 2)
  have hdom_η : K.dom η = K.unit := by rw [F.dom_map, F.obj_zero]
  have hcod_η : K.cod η = A := F.cod_map (tau 0)
  -- Simplicial morphisms for associator and unitors
  let mL : DeltaHom 3 2 := deltaTensor (tau 2) (OrderHom.id : DeltaHom 1 1)
  let mR : DeltaHom 3 2 := deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 2)
  let lU_in : DeltaHom 1 2 := castDelta (Nat.zero_add 1) rfl
    (deltaTensor (tau 0) (OrderHom.id : DeltaHom 1 1))
  let rU_in : DeltaHom 1 2 := castDelta (Nat.add_zero 1) rfl
    (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 0))
  have hmL_map : F.map mL = K.tensor1 μ i := by
    dsimp only [mL]; rw [F.map_tensor, hi_eq]
  have hmR_map : F.map mR = K.tensor1 i μ := by
    dsimp only [mR]; rw [F.map_tensor, hi_eq]
  have hlU_map : F.map lU_in = K.tensor1 η i := by
    dsimp only [lU_in]; rw [map_castDelta_pseudo, F.map_tensor, hi_eq]
  have hrU_map : F.map rU_in = K.tensor1 i η := by
    dsimp only [rU_in]; rw [map_castDelta_pseudo, F.map_tensor, hi_eq]
  have hmL_comp : (tau 2).comp mL = tau 3 := tau_eq_unique _
  have hmR_comp : (tau 2).comp mR = tau 3 := tau_eq_unique _
  have hlU_comp : (tau 2).comp lU_in = (OrderHom.id : DeltaHom 1 1) := by
    apply OrderHom.ext; funext x; exact Subsingleton.elim _ _
  have hrU_comp : (tau 2).comp rU_in = (OrderHom.id : DeltaHom 1 1) := by
    apply OrderHom.ext; funext x; exact Subsingleton.elim _ _
  -- Build α, λ, ρ
  let cL : TwoIso K (K.comp1 (K.tensor1 μ i) μ) (F.map (tau 3)) :=
    { hom := (F.compositor mL (tau 2)).hom
      inv := (F.compositor mL (tau 2)).inv
      src_hom := by rw [(F.compositor mL (tau 2)).src_hom, hmL_map]
      tgt_hom := by rw [(F.compositor mL (tau 2)).tgt_hom, hmL_comp]
      src_inv := by rw [(F.compositor mL (tau 2)).src_inv, hmL_comp]
      tgt_inv := by rw [(F.compositor mL (tau 2)).tgt_inv, hmL_map]
      hom_inv := by rw [(F.compositor mL (tau 2)).hom_inv, hmL_map]
      inv_hom := by rw [(F.compositor mL (tau 2)).inv_hom, hmL_comp] }
  let cR : TwoIso K (K.comp1 (K.tensor1 i μ) μ) (F.map (tau 3)) :=
    { hom := (F.compositor mR (tau 2)).hom
      inv := (F.compositor mR (tau 2)).inv
      src_hom := by rw [(F.compositor mR (tau 2)).src_hom, hmR_map]
      tgt_hom := by rw [(F.compositor mR (tau 2)).tgt_hom, hmR_comp]
      src_inv := by rw [(F.compositor mR (tau 2)).src_inv, hmR_comp]
      tgt_inv := by rw [(F.compositor mR (tau 2)).tgt_inv, hmR_map]
      hom_inv := by rw [(F.compositor mR (tau 2)).hom_inv, hmR_map]
      inv_hom := by rw [(F.compositor mR (tau 2)).inv_hom, hmR_comp] }
  let α : TwoIso K (K.comp1 (K.tensor1 μ i) μ) (K.comp1 (K.tensor1 i μ) μ) :=
    twoIsoTrans K cL (twoIsoSymm K cR)
  let lU : TwoIso K (K.comp1 (K.tensor1 η i) μ) i :=
    { hom := (F.compositor lU_in (tau 2)).hom
      inv := (F.compositor lU_in (tau 2)).inv
      src_hom := by rw [(F.compositor lU_in (tau 2)).src_hom, hlU_map]
      tgt_hom := by rw [(F.compositor lU_in (tau 2)).tgt_hom, hlU_comp, hi_eq]
      src_inv := by rw [(F.compositor lU_in (tau 2)).src_inv, hlU_comp, hi_eq]
      tgt_inv := by rw [(F.compositor lU_in (tau 2)).tgt_inv, hlU_map]
      hom_inv := by rw [(F.compositor lU_in (tau 2)).hom_inv, hlU_map]
      inv_hom := by rw [(F.compositor lU_in (tau 2)).inv_hom, hlU_comp, hi_eq] }
  let rU : TwoIso K (K.comp1 (K.tensor1 i η) μ) i :=
    { hom := (F.compositor rU_in (tau 2)).hom
      inv := (F.compositor rU_in (tau 2)).inv
      src_hom := by rw [(F.compositor rU_in (tau 2)).src_hom, hrU_map]
      tgt_hom := by rw [(F.compositor rU_in (tau 2)).tgt_hom, hrU_comp, hi_eq]
      src_inv := by rw [(F.compositor rU_in (tau 2)).src_inv, hrU_comp, hi_eq]
      tgt_inv := by rw [(F.compositor rU_in (tau 2)).tgt_inv, hrU_map]
      hom_inv := by rw [(F.compositor rU_in (tau 2)).hom_inv, hrU_map]
      inv_hom := by rw [(F.compositor rU_in (tau 2)).inv_hom, hrU_comp, hi_eq] }
  -- Helper: key assoc_coh cancellation identity for any `f : DeltaHom k 3`
  have hwhisker_α : ∀ {k : ℕ} (f : DeltaHom k 3),
      K.vcomp (K.whiskerL (F.map f) α.hom)
        (tripleComp K F f mR (tau 2)).hom =
      (tripleComp K F f mL (tau 2)).hom := by
    intro k f
    dsimp only [α, twoIsoTrans, twoIsoSymm, cL, cR, tripleComp]
    have hcod_f : K.cod (F.map f) = K.dom (K.comp1 (F.map mL) μ) := by
      rw [K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
    have hcod_f' : K.cod (F.map f) = K.dom (F.map (tau 3)) := by
      rw [F.cod_map, F.dom_map]
    have hsrc_cL : K.src (F.compositor mL (tau 2)).hom = K.comp1 (F.map mL) μ :=
      (F.compositor mL (tau 2)).src_hom
    have htgt_cL : K.tgt (F.compositor mL (tau 2)).hom = F.map (tau 3) := by
      rw [(F.compositor mL (tau 2)).tgt_hom, hmL_comp]
    have hsrc_cRi : K.src (F.compositor mR (tau 2)).inv = F.map (tau 3) := by
      rw [(F.compositor mR (tau 2)).src_inv, hmR_comp]
    have htgt_cRi : K.tgt (F.compositor mR (tau 2)).inv = K.comp1 (F.map mR) μ :=
      (F.compositor mR (tau 2)).tgt_inv
    have hsrc_cR : K.src (F.compositor mR (tau 2)).hom = K.comp1 (F.map mR) μ :=
      (F.compositor mR (tau 2)).src_hom
    have htgt_cR : K.tgt (F.compositor mR (tau 2)).hom = F.map (tau 3) := by
      rw [(F.compositor mR (tau 2)).tgt_hom, hmR_comp]
    have hcomp_eq : (F.compositor f ((tau 2).comp mR)).hom = (F.compositor f ((tau 2).comp mL)).hom := by
      rw [hmR_comp, hmL_comp]
    have hcod_fR : K.cod (F.map f) = K.dom (K.comp1 (F.map mR) μ) := by
      rw [K.dom_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
    calc
      K.vcomp (K.whiskerL (F.map f) (K.vcomp (F.compositor mL (tau 2)).hom (F.compositor mR (tau 2)).inv))
          (K.vcomp (K.whiskerL (F.map f) (F.compositor mR (tau 2)).hom) (F.compositor f ((tau 2).comp mR)).hom)
          = K.vcomp (K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
              (K.whiskerL (F.map f) (F.compositor mR (tau 2)).inv))
            (K.vcomp (K.whiskerL (F.map f) (F.compositor mR (tau 2)).hom)
              (F.compositor f ((tau 2).comp mR)).hom) := by
            rw [K.whiskerL_vcomp _ _ _ (by rw [hsrc_cL]; exact hcod_f) (by rw [htgt_cL, hsrc_cRi])]
      _ = K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
            (K.vcomp (K.whiskerL (F.map f) (F.compositor mR (tau 2)).inv)
              (K.vcomp (K.whiskerL (F.map f) (F.compositor mR (tau 2)).hom)
                (F.compositor f ((tau 2).comp mR)).hom)) :=
            K.vcomp_assoc _ _ _
              (by rw [K.tgt_whiskerL _ _ (by rw [hsrc_cL]; exact hcod_f),
                K.src_whiskerL _ _ (by rw [hsrc_cRi]; exact hcod_f'), htgt_cL, hsrc_cRi])
              (by rw [K.tgt_whiskerL _ _ (by rw [hsrc_cRi]; exact hcod_f'),
                K.src_vcomp _ _ (by rw [K.tgt_whiskerL _ _ (by rw [hsrc_cR]; exact hcod_fR),
                  (F.compositor mR (tau 2)).tgt_hom, (F.compositor f ((tau 2).comp mR)).src_hom]),
                K.src_whiskerL _ _ (by rw [hsrc_cR]; exact hcod_fR), htgt_cRi, hsrc_cR])
      _ = K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
            (K.vcomp (K.vcomp (K.whiskerL (F.map f) (F.compositor mR (tau 2)).inv)
                (K.whiskerL (F.map f) (F.compositor mR (tau 2)).hom))
              (F.compositor f ((tau 2).comp mR)).hom) := by
            congr 1
            exact (K.vcomp_assoc _ _ _
              (by rw [K.tgt_whiskerL _ _ (by rw [hsrc_cRi]; exact hcod_f'),
                K.src_whiskerL _ _ (by rw [hsrc_cR]; exact hcod_fR), htgt_cRi, hsrc_cR])
              (by rw [K.tgt_whiskerL _ _ (by rw [hsrc_cR]; exact hcod_fR),
                (F.compositor mR (tau 2)).tgt_hom, (F.compositor f ((tau 2).comp mR)).src_hom])).symm
      _ = K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
            (K.vcomp (K.whiskerL (F.map f) (K.vcomp (F.compositor mR (tau 2)).inv (F.compositor mR (tau 2)).hom))
              (F.compositor f ((tau 2).comp mR)).hom) := by
            rw [← K.whiskerL_vcomp _ _ _ (by rw [hsrc_cRi]; exact hcod_f') (by rw [htgt_cRi, hsrc_cR])]
      _ = K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
            (K.vcomp (K.id2 (K.comp1 (F.map f) (F.map ((tau 2).comp mR))))
              (F.compositor f ((tau 2).comp mR)).hom) := by
            rw [(F.compositor mR (tau 2)).inv_hom, K.whiskerL_id2 _ _ (by rw [F.cod_map, F.dom_map])]
      _ = K.vcomp (K.whiskerL (F.map f) (F.compositor mL (tau 2)).hom)
            (F.compositor f ((tau 2).comp mL)).hom := by
            rw [id2_vcomp_of_src K (F.compositor f ((tau 2).comp mR)).src_hom, hcomp_eq]
  -- Helper: tensor-with-id compositor reduction
  have hcompositor_tensor_idR : ∀ {a b c : ℕ} (f : DeltaHom a b) (g : DeltaHom b c),
      K.tensor2 (F.compositor f g).hom (K.id2 i) =
        (F.compositor (deltaTensor f (OrderHom.id : DeltaHom 1 1))
          (deltaTensor g (OrderHom.id : DeltaHom 1 1))).hom := by
    intro a b c f g
    have h1 := F.tensor_compositor f g (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)
    rw [F.left_unit_coh (OrderHom.id : DeltaHom 1 1), hi_eq] at h1
    exact h1
  have hcompositor_tensor_idL : ∀ {a b c : ℕ} (f : DeltaHom a b) (g : DeltaHom b c),
      K.tensor2 (K.id2 i) (F.compositor f g).hom =
        (F.compositor (deltaTensor (OrderHom.id : DeltaHom 1 1) f)
          (deltaTensor (OrderHom.id : DeltaHom 1 1) g)).hom := by
    intro a b c f g
    have h1 := F.tensor_compositor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1) f g
    rw [F.left_unit_coh (OrderHom.id : DeltaHom 1 1), hi_eq] at h1
    exact h1
  -- Build the Pseudomonoid structure and prove pentagon & triangle!
  refine ⟨{
    carrier := A
    mul := μ
    one := η
    dom_mul := hdom_μ
    cod_mul := hcod_μ
    dom_one := hdom_η
    cod_one := hcod_η
    assoc := α
    leftUnit := lU
    rightUnit := rU
    pentagon := by
      -- All 5 vertices compose to `tau 4 : DeltaHom 4 1`!
      let v1_f : DeltaHom 4 3 := deltaTensor (deltaTensor (tau 2) (OrderHom.id : DeltaHom 1 1)) (OrderHom.id : DeltaHom 1 1)
      let v2_f : DeltaHom 4 3 := deltaTensor (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 2)) (OrderHom.id : DeltaHom 1 1)
      let v4_f : DeltaHom 4 3 := deltaTensor (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)) (tau 2)
      have hv1_map : F.map v1_f = K.tensor1 (K.tensor1 μ i) i := by
        dsimp only [v1_f]; rw [F.map_tensor, F.map_tensor, hi_eq]
      have hv2_map : F.map v2_f = K.tensor1 (K.tensor1 i μ) i := by
        dsimp only [v2_f]; rw [F.map_tensor, F.map_tensor, hi_eq]
      have hv4_map : F.map v4_f = K.tensor1 (K.tensor1 i i) μ := by
        dsimp only [v4_f]; rw [F.map_tensor, F.map_tensor, hi_eq]
      -- Useful 1-cell domain/codomain facts
      have hcd_mL : K.cod (K.tensor1 μ i) = K.dom μ := by rw [K.cod_tensor1, hcod_μ, hi_cod, hdom_μ]
      have hcd_mR : K.cod (K.tensor1 i μ) = K.dom μ := by rw [K.cod_tensor1, hi_cod, hcod_μ, hdom_μ]
      have hdom_mL : K.dom (K.tensor1 μ i) = K.tensorObj (K.tensorObj A A) A := by
        rw [K.dom_tensor1, hdom_μ, hi_dom]
      have hdom_mR : K.dom (K.tensor1 i μ) = K.tensorObj A (K.tensorObj A A) := by
        rw [K.dom_tensor1, hi_dom, hdom_μ]
      have hcod_v1 : K.cod (K.tensor1 (K.tensor1 μ i) i) = K.dom (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.dom_comp1 _ _ hcd_mL, K.cod_tensor1, K.cod_tensor1, hcod_μ, hi_cod, hdom_mL]
      have hcod_v2 : K.cod (K.tensor1 (K.tensor1 i μ) i) = K.dom (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.dom_comp1 _ _ hcd_mL, K.cod_tensor1, K.cod_tensor1, hi_cod, hcod_μ, hdom_mL]
      have hcod_v4 : K.cod (K.tensor1 (K.tensor1 i i) μ) = K.dom (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.dom_comp1 _ _ hcd_mL, K.cod_tensor1, K.cod_tensor1, hi_cod, hcod_μ, hdom_mL]
      have hcod_v1_mR : K.cod (K.tensor1 (K.tensor1 μ i) i) = K.dom (K.tensor1 i μ) := by
        rw [K.cod_tensor1, K.cod_tensor1, hcod_μ, hi_cod, hdom_mR, K.tensor_assoc]
      have hcod_v2_mR : K.cod (K.tensor1 (K.tensor1 i μ) i) = K.dom (K.tensor1 i μ) := by
        rw [K.cod_tensor1, K.cod_tensor1, hi_cod, hcod_μ, hdom_mR, K.tensor_assoc]
      have hcod_v4_mR : K.cod (K.tensor1 (K.tensor1 i i) μ) = K.dom (K.tensor1 i μ) := by
        rw [K.cod_tensor1, K.cod_tensor1, hi_cod, hcod_μ, hdom_mR, K.tensor_assoc]
      -- Vertex 1-cell equalities (reassociating `(a ∘ b) ⊗ i` and `i ⊗ (a ∘ b)`)
      have hV1_eq : K.comp1 (K.tensor1 (K.comp1 (K.tensor1 μ i) μ) i) μ =
          K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.comp1 (K.tensor1 μ i) μ) := by
        calc
          K.comp1 (K.tensor1 (K.comp1 (K.tensor1 μ i) μ) i) μ
              = K.comp1 (K.tensor1 (K.comp1 (K.tensor1 μ i) μ) (K.comp1 i i)) μ := by rw [hi_comp]
          _ = K.comp1 (K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.tensor1 μ i)) μ := by
                rw [← K.tensor1_comp _ _ _ _ hcd_mL (by rw [hi_cod, hi_dom])]
          _ = K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.comp1 (K.tensor1 μ i) μ) :=
                K.comp1_assoc _ _ _ (by rw [K.cod_tensor1, K.cod_tensor1, hcod_μ, hi_cod, hdom_mL]) hcd_mL
      have hV2_eq : K.comp1 (K.tensor1 (K.comp1 (K.tensor1 i μ) μ) i) μ =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 μ i) μ) := by
        calc
          K.comp1 (K.tensor1 (K.comp1 (K.tensor1 i μ) μ) i) μ
              = K.comp1 (K.tensor1 (K.comp1 (K.tensor1 i μ) μ) (K.comp1 i i)) μ := by rw [hi_comp]
          _ = K.comp1 (K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.tensor1 μ i)) μ := by
                rw [← K.tensor1_comp _ _ _ _ hcd_mR (by rw [hi_cod, hi_dom])]
          _ = K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 μ i) μ) :=
                K.comp1_assoc _ _ _ (by rw [K.cod_tensor1, K.cod_tensor1, hi_cod, hcod_μ, hdom_mL]) hcd_mL
      have hV3_eq : K.comp1 (K.tensor1 i (K.comp1 (K.tensor1 μ i) μ)) μ =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 i μ) μ) := by
        calc
          K.comp1 (K.tensor1 i (K.comp1 (K.tensor1 μ i) μ)) μ
              = K.comp1 (K.tensor1 (K.comp1 i i) (K.comp1 (K.tensor1 μ i) μ)) μ := by rw [hi_comp]
          _ = K.comp1 (K.comp1 (K.tensor1 i (K.tensor1 μ i)) (K.tensor1 i μ)) μ := by
                rw [← K.tensor1_comp _ _ _ _ (by rw [hi_cod, hi_dom]) hcd_mL]
          _ = K.comp1 (K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.tensor1 i μ)) μ := by
                rw [K.tensor1_assoc]
          _ = K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 i μ) μ) :=
                K.comp1_assoc _ _ _ hcod_v2_mR hcd_mR
      have hV5_eq : K.comp1 (K.tensor1 i (K.comp1 (K.tensor1 i μ) μ)) μ =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) := by
        calc
          K.comp1 (K.tensor1 i (K.comp1 (K.tensor1 i μ) μ)) μ
              = K.comp1 (K.tensor1 (K.comp1 i i) (K.comp1 (K.tensor1 i μ) μ)) μ := by rw [hi_comp]
          _ = K.comp1 (K.comp1 (K.tensor1 i (K.tensor1 i μ)) (K.tensor1 i μ)) μ := by
                rw [← K.tensor1_comp _ _ _ _ (by rw [hi_cod, hi_dom]) hcd_mR]
          _ = K.comp1 (K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.tensor1 i μ)) μ := by
                rw [K.tensor1_assoc]
          _ = K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) :=
                K.comp1_assoc _ _ _ hcod_v4_mR hcd_mR
      have hV4_eq_V1R : K.comp1 (F.map v1_f) (K.comp1 (F.map mR) μ) =
          K.comp1 (F.map v4_f) (K.comp1 (F.map mL) μ) := by
        rw [← K.comp1_assoc _ _ _ (by rw [F.cod_map, F.dom_map]) (by rw [F.cod_map, F.dom_map]),
          ← K.comp1_assoc _ _ _ (by rw [F.cod_map, F.dom_map]) (by rw [F.cod_map, F.dom_map])]
        congr 1
        rw [hv1_map, hmR_map, hv4_map, hmL_map]
        calc
          K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.tensor1 i μ)
              = K.comp1 (K.tensor1 μ (K.tensor1 i i)) (K.tensor1 i μ) := by rw [K.tensor1_assoc]
          _ = K.tensor1 (K.comp1 μ i) (K.comp1 (K.tensor1 i i) μ) :=
                K.tensor1_comp _ _ _ _ (by rw [hcod_μ, hi_dom])
                  (by rw [K.cod_tensor1, hi_cod, hdom_μ])
          _ = K.tensor1 μ μ := by
                have h1 : K.comp1 μ i = μ := by
                  change K.comp1 μ (K.id1 A) = μ; rw [← hcod_μ, K.comp1_id1]
                have h2 : K.comp1 (K.tensor1 i i) μ = μ := by
                  rw [show K.tensor1 i i = K.id1 (K.tensorObj A A) from K.tensor1_id A A,
                    ← hdom_μ, K.id1_comp1]
                rw [h1, h2]
          _ = K.tensor1 (K.comp1 (K.tensor1 i i) μ) (K.comp1 μ i) := by
                have h1 : K.comp1 μ i = μ := by
                  change K.comp1 μ (K.id1 A) = μ; rw [← hcod_μ, K.comp1_id1]
                have h2 : K.comp1 (K.tensor1 i i) μ = μ := by
                  rw [show K.tensor1 i i = K.id1 (K.tensorObj A A) from K.tensor1_id A A,
                    ← hdom_μ, K.id1_comp1]
                rw [h1, h2]
          _ = K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.tensor1 μ i) :=
                (K.tensor1_comp _ _ _ _
                  (by rw [K.cod_tensor1, hi_cod, hdom_μ]) (by rw [hcod_μ, hi_dom])).symm
      -- Edge R2 (from V4 to V5)
      have hedge_R2 : K.vcomp (K.whiskerL (K.tensor1 (K.tensor1 i i) μ) α.hom)
          (tripleComp K F v4_f mR (tau 2)).hom = (tripleComp K F v4_f mL (tau 2)).hom := by
        rw [← hv4_map]; exact hwhisker_α v4_f
      -- Edge R1 (from V1 to V4) via `mR ∘ v1_f = μ ⊗ μ = mL ∘ v4_f`
      have hmRv1_eq_mLv4 : mR.comp v1_f = mL.comp v4_f := by
        ext x; fin_cases x <;> rfl
      have hΦ1R_eq_Φ4L : (tripleComp K F v1_f mR (tau 2)).hom =
          (tripleComp K F v4_f mL (tau 2)).hom := by
        dsimp only [tripleComp, twoIsoTrans]
        rw [← F.assoc_coh v1_f mR (tau 2), ← F.assoc_coh v4_f mL (tau 2)]
        have hc14 : (F.compositor v1_f mR).hom = (F.compositor v4_f mL).hom := by
          have hid2_tau2 : (F.compositor (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)) (tau 2)).hom =
              K.id2 (F.map (tau 2)) := by
            rw [deltaTensor_id 1 1, F.left_unit_coh (tau 2)]
          have h1 : K.tensor2 (F.compositor (tau 2) (OrderHom.id : DeltaHom 1 1)).hom
              (F.compositor (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)) (tau 2)).hom =
              (F.compositor
                (deltaTensor (tau 2) (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)))
                (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 2))).hom :=
            F.tensor_compositor _ _ _ _
          rw [F.right_unit_coh (tau 2), hid2_tau2, K.tensor2_id] at h1
          have h2 : K.tensor2
              (F.compositor (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)) (tau 2)).hom
              (F.compositor (tau 2) (OrderHom.id : DeltaHom 1 1)).hom =
              (F.compositor v4_f mL).hom :=
            F.tensor_compositor _ _ _ _
          rw [hid2_tau2, F.right_unit_coh (tau 2), K.tensor2_id] at h2
          have hv1_eq : v1_f = deltaTensor (tau 2)
              (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)) := by
            ext x; fin_cases x <;> rfl
          have hv1_cmp : (F.compositor v1_f mR).hom =
              (F.compositor
                (deltaTensor (tau 2) (deltaTensor (OrderHom.id : DeltaHom 1 1) (OrderHom.id : DeltaHom 1 1)))
                (deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 2))).hom := by
            have hcast : ∀ {a b c : ℕ} (f₁ f₂ : DeltaHom a b) (g : DeltaHom b c),
                f₁ = f₂ → (F.compositor f₁ g).hom = (F.compositor f₂ g).hom := by
              intro a b c f₁ f₂ g hf; subst hf; rfl
            exact hcast _ _ _ hv1_eq
          exact hv1_cmp.trans (h1.symm.trans h2)
        rw [hc14, hmRv1_eq_mLv4]
      have hedge_R1 : K.vcomp (K.whiskerL (K.tensor1 (K.tensor1 μ i) i) α.hom)
          (tripleComp K F v4_f mL (tau 2)).hom = (tripleComp K F v1_f mL (tau 2)).hom := by
        rw [← hΦ1R_eq_Φ4L, ← hv1_map]
        exact hwhisker_α v1_f
      -- Edge L2 (from V2 to V3)
      have hedge_L2 : K.vcomp (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom)
          (tripleComp K F v2_f mR (tau 2)).hom = (tripleComp K F v2_f mL (tau 2)).hom := by
        rw [← hv2_map]; exact hwhisker_α v2_f
      -- Edge L1 (from V1 to V2)
      have hedge_L1 : K.vcomp (K.whiskerR (K.tensor2 α.hom (K.id2 i)) μ)
          (tripleComp K F v2_f mL (tau 2)).hom = (tripleComp K F v1_f mL (tau 2)).hom := by
        dsimp only [α, twoIsoTrans, twoIsoSymm, cL, cR, tripleComp]
        rw [← F.assoc_coh v2_f mL (tau 2), ← F.assoc_coh v1_f mL (tau 2)]
        have hcL_t : K.tensor2 (F.compositor mL (tau 2)).hom (K.id2 i) =
            (F.compositor v1_f mL).hom := hcompositor_tensor_idR mL (tau 2)
        have hcR_t : K.tensor2 (F.compositor mR (tau 2)).hom (K.id2 i) =
            (F.compositor v2_f mL).hom := hcompositor_tensor_idR mR (tau 2)
        have hcomp_12 : mL.comp v1_f = mL.comp v2_f := by ext x; fin_cases x <;> rfl
        have hcomp_t2 : mL.comp v2_f = deltaTensor (tau 3) (OrderHom.id : DeltaHom 1 1) := by
          ext x; fin_cases x <;> rfl
        have hcomp_t1 : mL.comp v1_f = deltaTensor (tau 3) (OrderHom.id : DeltaHom 1 1) :=
          hcomp_12.trans hcomp_t2
        have hinv_t : K.vcomp (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i))
            (F.compositor v2_f mL).hom = K.id2 (F.map (mL.comp v2_f)) := by
          rw [← hcR_t, K.tensor2_vcomp _ _ _ _
            (by rw [(F.compositor mR (tau 2)).tgt_inv, (F.compositor mR (tau 2)).src_hom])
            (by rw [K.tgt_id2, K.src_id2]),
            (F.compositor mR (tau 2)).inv_hom, hid2_vcomp, K.tensor2_id, hmR_comp, ← hi_eq,
            ← F.map_tensor, hcomp_t2]
        have hsplit_t : K.tensor2 (K.vcomp (F.compositor mL (tau 2)).hom (F.compositor mR (tau 2)).inv) (K.id2 i) =
            K.vcomp (F.compositor v1_f mL).hom (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) := by
          rw [← hcL_t, K.tensor2_vcomp _ _ _ _
            (by rw [(F.compositor mL (tau 2)).tgt_hom, (F.compositor mR (tau 2)).src_inv, hmL_comp, hmR_comp])
            (by rw [K.tgt_id2, K.src_id2]),
            hid2_vcomp]
        have hcod_v1mL : K.cod (K.src (F.compositor v1_f mL).hom) = K.dom μ := by
          rw [(F.compositor v1_f mL).src_hom, K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
        have hcod_v2mL : K.cod (K.src (F.compositor v2_f mL).hom) = K.dom μ := by
          rw [(F.compositor v2_f mL).src_hom, K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
        have hcod_invR : K.cod (K.src (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i))) = K.dom μ := by
          rw [K.src_tensor2, K.cod_tensor1, (F.compositor mR (tau 2)).src_inv, K.src_id2, F.cod_map, hi_cod, hdom_μ]
        have htgt_v1_eq : K.tgt (F.compositor v1_f mL).hom =
            K.src (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) := by
          rw [(F.compositor v1_f mL).tgt_hom, K.src_tensor2, (F.compositor mR (tau 2)).src_inv,
            K.src_id2, hmR_comp, ← hi_eq, ← F.map_tensor, hcomp_t1]
        have htgt_invR_eq : K.tgt (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) =
            K.src (F.compositor v2_f mL).hom := by
          rw [K.tgt_tensor2, (F.compositor mR (tau 2)).tgt_inv, K.tgt_id2, (F.compositor v2_f mL).src_hom,
            hv2_map, hmL_map, hmR_map]
          calc
            K.tensor1 (K.comp1 (K.tensor1 i μ) μ) i
                = K.tensor1 (K.comp1 (K.tensor1 i μ) μ) (K.comp1 i i) := by rw [hi_comp]
            _ = K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.tensor1 μ i) :=
                  (K.tensor1_comp _ _ _ _ hcd_mR (by rw [hi_cod, hi_dom])).symm
        calc
          K.vcomp (K.whiskerR (K.tensor2 (K.vcomp (F.compositor mL (tau 2)).hom (F.compositor mR (tau 2)).inv) (K.id2 i)) μ)
              (K.vcomp (K.whiskerR (F.compositor v2_f mL).hom μ) (F.compositor (mL.comp v2_f) (tau 2)).hom)
              = K.vcomp (K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                  (K.whiskerR (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) μ))
                (K.vcomp (K.whiskerR (F.compositor v2_f mL).hom μ) (F.compositor (mL.comp v2_f) (tau 2)).hom) := by
                rw [hsplit_t, K.whiskerR_vcomp _ _ _ hcod_v1mL htgt_v1_eq]
          _ = K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                (K.vcomp (K.whiskerR (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) μ)
                  (K.vcomp (K.whiskerR (F.compositor v2_f mL).hom μ) (F.compositor (mL.comp v2_f) (tau 2)).hom)) :=
                K.vcomp_assoc _ _ _
                  (by rw [K.tgt_whiskerR _ _ hcod_v1mL, K.src_whiskerR _ _ hcod_invR, htgt_v1_eq])
                  (by rw [K.tgt_whiskerR _ _ hcod_invR,
                    K.src_vcomp _ _ (by rw [K.tgt_whiskerR _ _ hcod_v2mL, (F.compositor v2_f mL).tgt_hom,
                      (F.compositor (mL.comp v2_f) (tau 2)).src_hom]),
                    K.src_whiskerR _ _ hcod_v2mL, htgt_invR_eq])
          _ = K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                (K.vcomp (K.vcomp (K.whiskerR (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i)) μ)
                    (K.whiskerR (F.compositor v2_f mL).hom μ))
                  (F.compositor (mL.comp v2_f) (tau 2)).hom) := by
                congr 1
                exact (K.vcomp_assoc _ _ _
                  (by rw [K.tgt_whiskerR _ _ hcod_invR, K.src_whiskerR _ _ hcod_v2mL, htgt_invR_eq])
                  (by rw [K.tgt_whiskerR _ _ hcod_v2mL, (F.compositor v2_f mL).tgt_hom,
                    (F.compositor (mL.comp v2_f) (tau 2)).src_hom])).symm
          _ = K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                (K.vcomp (K.whiskerR (K.vcomp (K.tensor2 (F.compositor mR (tau 2)).inv (K.id2 i))
                    (F.compositor v2_f mL).hom) μ)
                  (F.compositor (mL.comp v2_f) (tau 2)).hom) := by
                rw [← K.whiskerR_vcomp _ _ _ hcod_invR htgt_invR_eq]
          _ = K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                (K.vcomp (K.id2 (K.comp1 (F.map (mL.comp v2_f)) μ))
                  (F.compositor (mL.comp v2_f) (tau 2)).hom) := by
                rw [hinv_t, K.whiskerR_id2 _ _ (by rw [F.cod_map, F.dom_map])]
          _ = K.vcomp (K.whiskerR (F.compositor v1_f mL).hom μ)
                (F.compositor (mL.comp v1_f) (tau 2)).hom := by
                rw [id2_vcomp_of_src K (F.compositor (mL.comp v2_f) (tau 2)).src_hom]
                congr 1
                rw [hcomp_12]
      -- Edge L3 (from V3 to V5)
      have hedge_L3 : K.vcomp (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ)
          (tripleComp K F v4_f mR (tau 2)).hom = (tripleComp K F v2_f mR (tau 2)).hom := by
        dsimp only [α, twoIsoTrans, twoIsoSymm, cL, cR, tripleComp]
        rw [← F.assoc_coh v4_f mR (tau 2), ← F.assoc_coh v2_f mR (tau 2)]
        have hv2_eq_t : v2_f = deltaTensor (OrderHom.id : DeltaHom 1 1) mL := by
          ext x; fin_cases x <;> rfl
        have hv4_eq_t : v4_f = deltaTensor (OrderHom.id : DeltaHom 1 1) mR := by
          ext x; fin_cases x <;> rfl
        have hcL_t : K.tensor2 (K.id2 i) (F.compositor mL (tau 2)).hom =
            (F.compositor v2_f mR).hom := by
          rw [hv2_eq_t]; exact hcompositor_tensor_idL mL (tau 2)
        have hcR_t : K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).hom =
            (F.compositor v4_f mR).hom := by
          rw [hv4_eq_t]; exact hcompositor_tensor_idL mR (tau 2)
        have hcomp_24 : mR.comp v2_f = mR.comp v4_f := by ext x; fin_cases x <;> rfl
        have hcomp_t4 : mR.comp v4_f = deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 3) := by
          ext x; fin_cases x <;> rfl
        have hcomp_t2 : mR.comp v2_f = deltaTensor (OrderHom.id : DeltaHom 1 1) (tau 3) :=
          hcomp_24.trans hcomp_t4
        have hinv_t : K.vcomp (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv)
            (F.compositor v4_f mR).hom = K.id2 (F.map (mR.comp v4_f)) := by
          rw [← hcR_t, K.tensor2_vcomp _ _ _ _
            (by rw [K.tgt_id2, K.src_id2])
            (by rw [(F.compositor mR (tau 2)).tgt_inv, (F.compositor mR (tau 2)).src_hom]),
            hid2_vcomp, (F.compositor mR (tau 2)).inv_hom, K.tensor2_id, hmR_comp, ← hi_eq,
            ← F.map_tensor, hcomp_t4]
        have hsplit_t : K.tensor2 (K.id2 i) (K.vcomp (F.compositor mL (tau 2)).hom (F.compositor mR (tau 2)).inv) =
            K.vcomp (F.compositor v2_f mR).hom (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) := by
          rw [← hcL_t, K.tensor2_vcomp _ _ _ _
            (by rw [K.tgt_id2, K.src_id2])
            (by rw [(F.compositor mL (tau 2)).tgt_hom, (F.compositor mR (tau 2)).src_inv, hmL_comp, hmR_comp]),
            hid2_vcomp]
        have hcod_v2mR : K.cod (K.src (F.compositor v2_f mR).hom) = K.dom μ := by
          rw [(F.compositor v2_f mR).src_hom, K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
        have hcod_v4mR : K.cod (K.src (F.compositor v4_f mR).hom) = K.dom μ := by
          rw [(F.compositor v4_f mR).src_hom, K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]
        have hcod_invL : K.cod (K.src (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv)) = K.dom μ := by
          rw [K.src_tensor2, K.cod_tensor1, K.src_id2, (F.compositor mR (tau 2)).src_inv, hi_cod, F.cod_map, hdom_μ]
        have htgt_v2_eq : K.tgt (F.compositor v2_f mR).hom =
            K.src (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) := by
          rw [(F.compositor v2_f mR).tgt_hom, K.src_tensor2, K.src_id2,
            (F.compositor mR (tau 2)).src_inv, hmR_comp, ← hi_eq, ← F.map_tensor, hcomp_t2]
        have htgt_invL_eq : K.tgt (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) =
            K.src (F.compositor v4_f mR).hom := by
          rw [K.tgt_tensor2, K.tgt_id2, (F.compositor mR (tau 2)).tgt_inv, (F.compositor v4_f mR).src_hom,
            hv4_map, hmR_map]
          calc
            K.tensor1 i (K.comp1 (K.tensor1 i μ) μ)
                = K.tensor1 (K.comp1 i i) (K.comp1 (K.tensor1 i μ) μ) := by rw [hi_comp]
            _ = K.comp1 (K.tensor1 i (K.tensor1 i μ)) (K.tensor1 i μ) :=
                  (K.tensor1_comp _ _ _ _ (by rw [hi_cod, hi_dom]) hcd_mR).symm
            _ = K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.tensor1 i μ) := by rw [K.tensor1_assoc]
        calc
          K.vcomp (K.whiskerR (K.tensor2 (K.id2 i) (K.vcomp (F.compositor mL (tau 2)).hom (F.compositor mR (tau 2)).inv)) μ)
              (K.vcomp (K.whiskerR (F.compositor v4_f mR).hom μ) (F.compositor (mR.comp v4_f) (tau 2)).hom)
              = K.vcomp (K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                  (K.whiskerR (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) μ))
                (K.vcomp (K.whiskerR (F.compositor v4_f mR).hom μ) (F.compositor (mR.comp v4_f) (tau 2)).hom) := by
                rw [hsplit_t, K.whiskerR_vcomp _ _ _ hcod_v2mR htgt_v2_eq]
          _ = K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                (K.vcomp (K.whiskerR (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) μ)
                  (K.vcomp (K.whiskerR (F.compositor v4_f mR).hom μ) (F.compositor (mR.comp v4_f) (tau 2)).hom)) :=
                K.vcomp_assoc _ _ _
                  (by rw [K.tgt_whiskerR _ _ hcod_v2mR, K.src_whiskerR _ _ hcod_invL, htgt_v2_eq])
                  (by rw [K.tgt_whiskerR _ _ hcod_invL,
                    K.src_vcomp _ _ (by rw [K.tgt_whiskerR _ _ hcod_v4mR, (F.compositor v4_f mR).tgt_hom,
                      (F.compositor (mR.comp v4_f) (tau 2)).src_hom]),
                    K.src_whiskerR _ _ hcod_v4mR, htgt_invL_eq])
          _ = K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                (K.vcomp (K.vcomp (K.whiskerR (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv) μ)
                    (K.whiskerR (F.compositor v4_f mR).hom μ))
                  (F.compositor (mR.comp v4_f) (tau 2)).hom) := by
                congr 1
                exact (K.vcomp_assoc _ _ _
                  (by rw [K.tgt_whiskerR _ _ hcod_invL, K.src_whiskerR _ _ hcod_v4mR, htgt_invL_eq])
                  (by rw [K.tgt_whiskerR _ _ hcod_v4mR, (F.compositor v4_f mR).tgt_hom,
                    (F.compositor (mR.comp v4_f) (tau 2)).src_hom])).symm
          _ = K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                (K.vcomp (K.whiskerR (K.vcomp (K.tensor2 (K.id2 i) (F.compositor mR (tau 2)).inv)
                    (F.compositor v4_f mR).hom) μ)
                  (F.compositor (mR.comp v4_f) (tau 2)).hom) := by
                rw [← K.whiskerR_vcomp _ _ _ hcod_invL htgt_invL_eq]
          _ = K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                (K.vcomp (K.id2 (K.comp1 (F.map (mR.comp v4_f)) μ))
                  (F.compositor (mR.comp v4_f) (tau 2)).hom) := by
                rw [hinv_t, K.whiskerR_id2 _ _ (by rw [F.cod_map, F.dom_map])]
          _ = K.vcomp (K.whiskerR (F.compositor v2_f mR).hom μ)
                (F.compositor (mR.comp v2_f) (tau 2)).hom := by
                rw [id2_vcomp_of_src K (F.compositor (mR.comp v4_f) (tau 2)).src_hom]
                congr 1
                rw [hcomp_24]
      -- Sources & targets of the 5 pentagon edges
      have hcod_L1 : K.cod (K.src (K.tensor2 α.hom (K.id2 i))) = K.dom μ := by
        rw [K.src_tensor2, α.src_hom, K.src_id2, K.cod_tensor1, K.cod_comp1 _ _ hcd_mL, hcod_μ, hi_cod, hdom_μ]
      have hcod_L3 : K.cod (K.src (K.tensor2 (K.id2 i) α.hom)) = K.dom μ := by
        rw [K.src_tensor2, K.src_id2, α.src_hom, K.cod_tensor1, hi_cod, K.cod_comp1 _ _ hcd_mL, hcod_μ, hdom_μ]
      have hsrc_L1 : K.src (K.whiskerR (K.tensor2 α.hom (K.id2 i)) μ) =
          K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.src_whiskerR _ _ hcod_L1, K.src_tensor2, α.src_hom, K.src_id2, hV1_eq]
      have htgt_L1 : K.tgt (K.whiskerR (K.tensor2 α.hom (K.id2 i)) μ) =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.tgt_whiskerR _ _ hcod_L1, K.tgt_tensor2, α.tgt_hom, K.tgt_id2, hV2_eq]
      have hsrc_L2 : K.src (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.src_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v2), α.src_hom]
      have htgt_L2 : K.tgt (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [K.tgt_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v2), α.tgt_hom]
      have hsrc_L3 : K.src (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ) =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [K.src_whiskerR _ _ hcod_L3, K.src_tensor2, K.src_id2, α.src_hom, hV3_eq]
      have htgt_L3 : K.tgt (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ) =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [K.tgt_whiskerR _ _ hcod_L3, K.tgt_tensor2, K.tgt_id2, α.tgt_hom, hV5_eq]
      have hsrc_R1 : K.src (K.whiskerL (K.tensor1 (K.tensor1 μ i) i) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 μ i) i) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.src_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v1), α.src_hom]
      have htgt_R1 : K.tgt (K.whiskerL (K.tensor1 (K.tensor1 μ i) i) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.tgt_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v1), α.tgt_hom,
          ← hv1_map, ← hmR_map, hV4_eq_V1R, hv4_map, hmL_map]
      have hsrc_R2 : K.src (K.whiskerL (K.tensor1 (K.tensor1 i i) μ) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.src_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v4), α.src_hom]
      have htgt_R2 : K.tgt (K.whiskerL (K.tensor1 (K.tensor1 i i) μ) α.hom) =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [K.tgt_whiskerL _ _ (by rw [α.src_hom]; exact hcod_v4), α.tgt_hom]
      -- Telescope both sides against the invertible 2-cell `e5 = tripleComp v4_f mR (tau 2)`!
      let e5 := tripleComp K F v4_f mR (tau 2)
      have he5_src : K.src e5.hom = K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [e5.src_hom, hv4_map, hmR_map]
      have hL23_src : K.src (K.vcomp (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom)
          (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ)) =
          K.comp1 (K.tensor1 (K.tensor1 i μ) i) (K.comp1 (K.tensor1 μ i) μ) := by
        rw [K.src_vcomp _ _ (htgt_L2.trans hsrc_L3.symm), hsrc_L2]
      have hL23_tgt : K.tgt (K.vcomp (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom)
          (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ)) =
          K.comp1 (K.tensor1 (K.tensor1 i i) μ) (K.comp1 (K.tensor1 i μ) μ) := by
        rw [K.tgt_vcomp _ _ (htgt_L2.trans hsrc_L3.symm), htgt_L3]
      have hlhs_comp : K.vcomp
          (K.vcomp
            (K.whiskerR (K.tensor2 α.hom (K.id2 i)) μ)
            (K.vcomp
              (K.whiskerL (K.tensor1 (K.tensor1 i μ) i) α.hom)
              (K.whiskerR (K.tensor2 (K.id2 i) α.hom) μ)))
          e5.hom = (tripleComp K F v1_f mL (tau 2)).hom := by
        rw [K.vcomp_assoc _ _ _ (htgt_L1.trans hL23_src.symm) (hL23_tgt.trans he5_src.symm),
          K.vcomp_assoc _ _ _ (htgt_L2.trans hsrc_L3.symm) (htgt_L3.trans he5_src.symm),
          hedge_L3, hedge_L2, hedge_L1]
      have hrhs_comp : K.vcomp
          (K.vcomp
            (K.whiskerL (K.tensor1 (K.tensor1 μ i) i) α.hom)
            (K.whiskerL (K.tensor1 (K.tensor1 i i) μ) α.hom))
          e5.hom = (tripleComp K F v1_f mL (tau 2)).hom := by
        rw [K.vcomp_assoc _ _ _ (htgt_R1.trans hsrc_R2.symm) (htgt_R2.trans he5_src.symm),
          hedge_R2, hedge_R1]
      exact vcomp_cancel_right K _ _ e5
        (by rw [K.src_vcomp _ _ (htgt_L1.trans hL23_src.symm), hsrc_L1])
        (by rw [K.tgt_vcomp _ _ (htgt_L1.trans hL23_src.symm), hL23_tgt, ← hv4_map, ← hmR_map])
        (by rw [K.src_vcomp _ _ (htgt_R1.trans hsrc_R2.symm), hsrc_R1])
        (by rw [K.tgt_vcomp _ _ (htgt_R1.trans hsrc_R2.symm), htgt_R2, ← hv4_map, ← hmR_map])
        (hlhs_comp.trans hrhs_comp.symm)
    triangle := by
      dsimp only
      let tri_f : DeltaHom 2 3 := deltaTensor rU_in (OrderHom.id : DeltaHom 1 1)
      have htri_f_eq : tri_f = deltaTensor (OrderHom.id : DeltaHom 1 1) lU_in := by
        ext x; fin_cases x <;> rfl
      have htri_map : F.map tri_f = K.tensor1 (K.tensor1 i η) i := by
        dsimp only [tri_f]; rw [F.map_tensor, hrU_map, hi_eq]
      have htri_mL : mL.comp tri_f = (OrderHom.id : DeltaHom 2 2) := by
        ext x; fin_cases x <;> rfl
      have htri_mR : mR.comp tri_f = (OrderHom.id : DeltaHom 2 2) := by
        ext x; fin_cases x <;> rfl
      have hR_side : K.whiskerR (K.tensor2 rU.hom (K.id2 i)) μ =
          (tripleComp K F tri_f mL (tau 2)).hom := by
        dsimp only [rU, tripleComp, twoIsoTrans]
        rw [hcompositor_tensor_idR rU_in (tau 2)]
        have h_assoc := F.assoc_coh tri_f mL (tau 2)
        have h_unit : (F.compositor (mL.comp tri_f) (tau 2)).hom = K.id2 μ := by
          rw [htri_mL, F.left_unit_coh (tau 2)]
        have htgt_eq : K.tgt (K.whiskerR (F.compositor tri_f mL).hom μ) = μ := by
          rw [K.tgt_whiskerR _ _ (by rw [(F.compositor tri_f mL).src_hom,
            K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]),
            (F.compositor tri_f mL).tgt_hom, htri_mL, F.map_id 2, ← F.dom_map (tau 2), K.id1_comp1]
        rw [h_unit, ← htgt_eq, K.vcomp_id2] at h_assoc
        exact h_assoc
      have hL_side : K.whiskerR (K.tensor2 (K.id2 i) lU.hom) μ =
          (tripleComp K F tri_f mR (tau 2)).hom := by
        dsimp only [lU, tripleComp, twoIsoTrans]
        rw [hcompositor_tensor_idL lU_in (tau 2), ← htri_f_eq]
        have h_assoc := F.assoc_coh tri_f mR (tau 2)
        have h_unit : (F.compositor (mR.comp tri_f) (tau 2)).hom = K.id2 μ := by
          rw [htri_mR, F.left_unit_coh (tau 2)]
        have htgt_eq : K.tgt (K.whiskerR (F.compositor tri_f mR).hom μ) = μ := by
          rw [K.tgt_whiskerR _ _ (by rw [(F.compositor tri_f mR).src_hom,
            K.cod_comp1 _ _ (by rw [F.cod_map, F.dom_map]), F.cod_map, F.dom_map]),
            (F.compositor tri_f mR).tgt_hom, htri_mR, F.map_id 2, ← F.dom_map (tau 2), K.id1_comp1]
        rw [h_unit, ← htgt_eq, K.vcomp_id2] at h_assoc
        exact h_assoc
      rw [hL_side, hR_side, ← htri_map]
      exact hwhisker_α tri_f
  }, rfl, rfl, rfl⟩

end DayStreetProof

open DayStreetProof

theorem OMA.solution : type_of% @OMA.S_mo_412763.main := by
  refine ⟨?_, ?_⟩
  · intro C
    refine ⟨deltaFunctorEquiv C, fun F => ⟨rfl, rfl, rfl⟩⟩
  · exact pseudomonoidOfPseudofunctor
