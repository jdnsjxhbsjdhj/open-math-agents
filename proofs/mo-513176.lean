import OMAStatements.S_mo_513176
import Mathlib

namespace OMA.P_mo_513176

open OMA.S_mo_513176

/-! ## Part 1: Simplicial identity and singular cochain complex -/

private lemma succAbove_comm_le {q : ℕ} (j i' : Fin (q + 2)) (hji : j ≤ i') (r : Fin (q + 1)) :
    j.castSucc.succAbove (i'.succAbove r) = i'.succ.succAbove (j.succAbove r) := by
  ext
  have hjle : j.1 ≤ i'.1 := hji
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma face_comp_face {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2)) (hij : j.castSucc < i) :
    (simplexFace i).comp (simplexFace j) =
      (simplexFace j.castSucc).comp
        (simplexFace (i.pred (fun h => by rw [h] at hij; exact (Fin.not_lt_zero _) hij))) := by
  set i' : Fin (q + 2) := i.pred (fun h => by rw [h] at hij; exact (Fin.not_lt_zero _) hij)
  have hi_eq : i'.succ = i := Fin.succ_pred _ _
  have hji' : j ≤ i' := by
    have : i'.1 + 1 = i.1 := by simpa using congrArg Fin.val hi_eq
    have : j.1 < i.1 := hij
    exact Fin.le_def.mpr (by omega)
  have hj_eq : i.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt i j hij
  have hi'_eq : j.castSucc.succAbove i' = i := by
    rw [← hi_eq]
    exact Fin.succAbove_of_le_castSucc j.castSucc i' (Fin.le_def.mpr hji')
  ext t k
  change i.insertNth (α := fun _ => ℝ) 0 (j.insertNth (α := fun _ => ℝ) 0 t.1) k =
    j.castSucc.insertNth (α := fun _ => ℝ) 0 (i'.insertNth (α := fun _ => ℝ) 0 t.1) k
  refine Fin.succAboveCases j.castSucc ?_ ?_ k
  · rw [Fin.insertNth_apply_same, ← hj_eq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · intro m
    rw [Fin.insertNth_apply_succAbove]
    refine Fin.succAboveCases i' ?_ ?_ m
    · rw [Fin.insertNth_apply_same, hi'_eq, Fin.insertNth_apply_same]
    · intro r
      rw [Fin.insertNth_apply_succAbove, ← hi_eq, succAbove_comm_le j i' hji' r,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma singCobound_sq {X : Type u} [TopologicalSpace X] (q : ℕ) (γ : SingCochain X q) :
    singCobound X (q + 1) (singCobound X q γ) = 0 := by
  funext σ
  change ∑ i : Fin (q + 3), (-1 : ℚ) ^ (i : ℕ) *
    (∑ j : Fin (q + 2), (-1 : ℚ) ^ (j : ℕ) * γ ((σ.comp (simplexFace i)).comp (simplexFace j))) = 0
  simp_rw [Finset.mul_sum, ← mul_assoc, ← pow_add, ContinuousMap.comp_assoc]
  rw [← Finset.sum_product']
  let S₁ : Finset (Fin (q + 3) × Fin (q + 2)) := Finset.univ.filter fun p => p.2.castSucc < p.1
  let S₂ : Finset (Fin (q + 3) × Fin (q + 2)) := Finset.univ.filter fun p => p.1 ≤ p.2.castSucc
  have hpart : (Finset.univ : Finset (Fin (q + 3) × Fin (q + 2))) = S₁ ∪ S₂ := by
    ext p; simp [S₁, S₂, lt_or_ge]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp2 hp1
  rw [Finset.univ_product_univ, hpart, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ S₁, (-1 : ℚ) ^ (p.1.1 + p.2.1) * γ (σ.comp ((simplexFace p.1).comp (simplexFace p.2))) =
      - ∑ p ∈ S₂, (-1 : ℚ) ^ (p.1.1 + p.2.1) * γ (σ.comp ((simplexFace p.1).comp (simplexFace p.2))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun p => (p.2.castSucc,
        if h : p.1 = 0 then p.2 else p.1.pred h)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hp0 : p.1 ≠ 0 := fun h => by rw [h] at hp; exact Fin.not_lt_zero _ hp
      rw [dif_neg hp0]
      have hval : (p.1.pred hp0).1 + 1 = p.1.1 := congrArg Fin.val (Fin.succ_pred p.1 hp0)
      have : p.2.1 < p.1.1 := hp
      exact Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    · intro p hp q' hq heq
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hp0 : p.1 ≠ 0 := fun h => by rw [h] at hp; exact Fin.not_lt_zero _ hp
      have hq0 : q'.1 ≠ 0 := fun h => by rw [h] at hq; exact Fin.not_lt_zero _ hq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [dif_neg hp0, dif_neg hq0] at h2
      have hp2 : p.2 = q'.2 := Fin.castSucc_injective _ h1
      have hp1 : p.1 = q'.1 := by
        have := congrArg Fin.succ h2
        rwa [Fin.succ_pred, Fin.succ_pred] at this
      exact Prod.ext hp1 hp2
    · intro q' hq
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt : q'.1 ≠ Fin.last (q + 2) := by
        intro h; rw [h] at hq
        have : q + 2 ≤ q'.2.1 := hq
        omega
      refine ⟨(q'.2.succ, q'.1.castPred hlt), ?_, ?_⟩
      · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have : q'.1.1 ≤ q'.2.1 := hq
        exact Fin.lt_def.mpr (by change q'.1.1 < q'.2.1 + 1; omega)
      · refine Prod.ext ?_ ?_
        · exact Fin.ext rfl
        · dsimp only
          rw [dif_neg (Fin.succ_ne_zero q'.2)]
          simp
    · intro p hp
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp0 : p.1 ≠ 0 := fun h => by rw [h] at hp; exact Fin.not_lt_zero _ hp
      have hval : (p.1.pred hp0).1 + 1 = p.1.1 := congrArg Fin.val (Fin.succ_pred p.1 hp0)
      dsimp only
      rw [dif_neg hp0, face_comp_face p.1 p.2 hp]
      have hpow : (-1 : ℚ) ^ (p.1.1 + p.2.1) =
          -((-1 : ℚ) ^ (p.2.castSucc.1 + (p.1.pred hp0).1)) := by
        have hadd : p.1.1 + p.2.1 = (p.2.castSucc.1 + (p.1.pred hp0).1) + 1 := by
          simp only [Fin.val_castSucc]; omega
        rw [hadd, pow_succ]; ring
      rw [hpow, neg_mul]
  linarith

/-! ## Part 2: Filtered cochain complexes & spectral sequence comparison -/

private lemma filtClamp_mono {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {n : ℕ}
    {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    {p₁ p₂ : ℤ} (m : ℤ) (hp : p₁ ≤ p₂) :
    filtClamp (n := n) F p₁ m ≤ filtClamp (n := n) F p₂ m := by
  unfold filtClamp
  by_cases h1 : p₁ ≤ 0
  · rw [if_pos h1]; exact bot_le
  · rw [if_neg h1]
    rw [if_neg (show ¬ p₂ ≤ 0 by omega)]
    by_cases h4 : (n : ℤ) ≤ p₂
    · rw [if_pos h4]; exact le_top
    · rw [if_neg h4, if_neg (show ¬ (n : ℤ) ≤ p₁ by omega)]
      exact hmono m (Int.toNat_le_toNat hp)

private lemma filtClamp_d {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1))
    (p m : ℤ) {x : K m} (hx : x ∈ filtClamp (n := n) F p m) :
    d m x ∈ filtClamp (n := n) F p (m + 1) := by
  unfold filtClamp at hx ⊢
  split_ifs at hx ⊢ with h1 h2
  · rw [AddSubgroup.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _
  · trivial
  · exact hdF p.toNat m x hx

private lemma filtClamp_map {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)} {G : ℕ → ∀ m, AddSubgroup (L m)}
    {φ : ∀ m, K m →+ L m} (hφF : ∀ p m x, x ∈ F p m → φ m x ∈ G p m)
    (p m : ℤ) {x : K m} (hx : x ∈ filtClamp (n := n) F p m) :
    φ m x ∈ filtClamp (n := n) G p m := by
  unfold filtClamp at hx ⊢
  split_ifs at hx ⊢ with h1 h2
  · rw [AddSubgroup.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _
  · trivial
  · exact hφF p.toNat m x hx

private lemma d_dPrev {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    (m : ℤ) (y : K (m - 1)) : d m (dPrev d m y) = 0 := by
  have heq : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
      d m₂ (idxCast h z) = idxCast (congrArg (· + 1) h) (d m₁ z) := by
    intro m₁ m₂ h z; subst h; rfl
  change d m (idxCast (show m - 1 + 1 = m by omega) (d (m - 1) y)) = 0
  rw [heq (m - 1 + 1) m (show m - 1 + 1 = m by omega) (d (m - 1) y), hdd (m - 1) y, map_zero]

private lemma φ_dPrev {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    {dK : ∀ m, K m →+ K (m + 1)} {dL : ∀ m, L m →+ L (m + 1)}
    {φ : ∀ m, K m →+ L m} (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x))
    (m : ℤ) (y : K (m - 1)) : φ m (dPrev dK m y) = dPrev dL m (φ (m - 1) y) := by
  have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
      φ m₂ (idxCast h z) = idxCast h (φ m₁ z) := by
    intro m₁ m₂ h z; subst h; rfl
  change φ m (idxCast (show m - 1 + 1 = m by omega) (dK (m - 1) y)) =
    idxCast (show m - 1 + 1 = m by omega) (dL (m - 1) (φ (m - 1) y))
  rw [hcast (m - 1 + 1) m (by omega), hφd]

private lemma ssZ_zero_eq {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (p m : ℤ) :
    ssZ (n := n) d F 0 p m = filtClamp (n := n) F p m := by
  ext x
  change (x ∈ filtClamp (n := n) F p m ∧ d m x ∈ filtClamp (n := n) F (p - (0 : ℕ)) (m + 1)) ↔ _
  simp only [Nat.cast_zero, sub_zero]
  exact ⟨And.left, fun hx => ⟨hx, filtClamp_d hdF p m hx⟩⟩

private lemma ssB_le_ssZ {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)} (r : ℕ) (p m : ℤ) :
    ssB (n := n) d F r p m ≤ ssZ (n := n) d F r p m := by
  unfold ssB
  split_ifs with hr
  · exact bot_le
  · intro x hx
    obtain ⟨hxF, y, -, rfl⟩ := hx
    exact ⟨hxF, by rw [d_dPrev hdd]; exact zero_mem _⟩

private lemma ssD_le_ssZ {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ) :
    ssD (n := n) d F r p m ≤ ssZ (n := n) d F r p m := by
  unfold ssD
  refine sup_le ?_ (ssB_le_ssZ hdd r p m)
  split_ifs with hr
  · subst hr; rw [ssZ_zero_eq hdF]; exact filtClamp_mono hmono m (by omega)
  · intro x hx
    refine ⟨filtClamp_mono hmono m (by omega) hx.1, ?_⟩
    have heq : (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
    rw [← heq]; exact hx.2

private lemma d_mem_ssZ_shift {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)} (r : ℕ) (p m : ℤ)
    {x : K m} (hx : x ∈ ssZ (n := n) d F r p m) :
    d m x ∈ ssZ (n := n) d F r (p - r) (m + 1) :=
  ⟨hx.2, by rw [hdd]; exact zero_mem _⟩

private lemma d_mem_ssD_shift {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ)
    {x : K m} (hx : x ∈ ssD (n := n) d F r p m) :
    d m x ∈ ssD (n := n) d F r (p - r) (m + 1) := by
  unfold ssD at hx ⊢
  rw [AddSubgroup.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [map_add]
  refine add_mem ?_ ?_
  · split_ifs at ha with hr
    · subst hr
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte]
      exact AddSubgroup.mem_sup_left (filtClamp_d hdF (p - 1) m ha)
    · rw [if_neg hr]
      have hd_mem : d m a ∈ filtClamp (n := n) F (p - r) (m + 1) := by
        have h := ha.2
        have heq : (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
        rwa [heq] at h
      have hcast_eq : ∃ y : K (m + 1 - 1),
          y ∈ filtClamp (n := n) F ((p - r) + r - 1) (m + 1 - 1) ∧
          dPrev d (m + 1) y = d m a := by
        refine ⟨idxCast (show m = m + 1 - 1 by omega) a, ?_, ?_⟩
        · have heq : (p - (r : ℤ)) + (r : ℤ) - 1 = p - 1 := by omega
          rw [heq]
          have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F (p - 1) m₁ →
                idxCast h z ∈ filtClamp (n := n) F (p - 1) m₂ := by
            intro m₁ m₂ h z hz; subst h; exact hz
          exact hcast m (m + 1 - 1) (by omega) a ha.1
        · have hdp : ∀ (k₁ k₂ : ℤ) (h : k₁ = k₂) (z : K k₁),
              idxCast (K := K) (congrArg (· + 1) h.symm)
                (d k₂ (idxCast (K := K) h z)) = d k₁ z := by
            intro k₁ k₂ h z; subst h; rfl
          exact hdp m (m + 1 - 1) (by omega) a
      refine AddSubgroup.mem_sup_right ?_
      unfold ssB; rw [if_neg hr]
      exact ⟨hd_mem, hcast_eq⟩
  · have hb0 : d m b = 0 := by
      unfold ssB at hb
      split_ifs at hb with hr
      · rw [AddSubgroup.mem_bot] at hb; rw [hb, map_zero]
      · obtain ⟨-, y, -, rfl⟩ := hb; exact d_dPrev hdd m y
    rw [hb0]; exact zero_mem _

private noncomputable def ssDr {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ) :
    ssE (n := n) d F r p m →+ ssE (n := n) d F r (p - r) (m + 1) :=
  QuotientAddGroup.lift ((ssD (n := n) d F r p m).addSubgroupOf (ssZ (n := n) d F r p m))
    ((QuotientAddGroup.mk' ((ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf
      (ssZ (n := n) d F r (p - r) (m + 1)))).comp
      (AddMonoidHom.mk' (fun x : ssZ (n := n) d F r p m =>
        (⟨d m x.1, d_mem_ssZ_shift hdd r p m x.2⟩ : ssZ (n := n) d F r (p - r) (m + 1)))
        (fun x y => Subtype.ext (map_add (d m) x.1 y.1))))
    (fun x hx => by
      change QuotientAddGroup.mk (s := (ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf _)
        ⟨d m x.1, d_mem_ssZ_shift hdd r p m x.2⟩ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact d_mem_ssD_shift hdd hdF r p m hx)

private lemma φ_mem_ssZ {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    {dK : ∀ m, K m →+ K (m + 1)} {dL : ∀ m, L m →+ L (m + 1)} {n : ℕ}
    {F : ℕ → ∀ m, AddSubgroup (K m)} {G : ℕ → ∀ m, AddSubgroup (L m)}
    {φ : ∀ m, K m →+ L m}
    (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x))
    (hφF : ∀ p m x, x ∈ F p m → φ m x ∈ G p m)
    (r : ℕ) (p m : ℤ) {x : K m} (hx : x ∈ ssZ (n := n) dK F r p m) :
    φ m x ∈ ssZ (n := n) dL G r p m :=
  ⟨filtClamp_map hφF p m hx.1, by rw [← hφd]; exact filtClamp_map hφF (p - r) (m + 1) hx.2⟩

private lemma φ_mem_ssD {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    {dK : ∀ m, K m →+ K (m + 1)} {dL : ∀ m, L m →+ L (m + 1)} {n : ℕ}
    {F : ℕ → ∀ m, AddSubgroup (K m)} {G : ℕ → ∀ m, AddSubgroup (L m)}
    {φ : ∀ m, K m →+ L m}
    (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x))
    (hφF : ∀ p m x, x ∈ F p m → φ m x ∈ G p m)
    (r : ℕ) (p m : ℤ) {x : K m} (hx : x ∈ ssD (n := n) dK F r p m) :
    φ m x ∈ ssD (n := n) dL G r p m := by
  unfold ssD at hx ⊢
  rw [AddSubgroup.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [map_add]
  refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
  · split_ifs at ha ⊢ with hr
    · exact filtClamp_map hφF (p - 1) m ha
    · exact φ_mem_ssZ hφd hφF (r - 1) (p - 1) m ha
  · unfold ssB at hb ⊢
    split_ifs at hb ⊢ with hr
    · rw [AddSubgroup.mem_bot] at hb; rw [hb, map_zero]; exact zero_mem _
    · obtain ⟨hbF, y, hy, rfl⟩ := hb
      exact ⟨filtClamp_map hφF p m hbF, φ (m - 1) y, filtClamp_map hφF (p + r - 1) (m - 1) hy,
        (φ_dPrev hφd m y).symm⟩

private noncomputable def ssPhi {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    (dK : ∀ m, K m →+ K (m + 1)) (dL : ∀ m, L m →+ L (m + 1)) {n : ℕ}
    (F : ℕ → ∀ m, AddSubgroup (K m)) (G : ℕ → ∀ m, AddSubgroup (L m))
    (φ : ∀ m, K m →+ L m)
    (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x))
    (hφF : ∀ p m x, x ∈ F p m → φ m x ∈ G p m)
    (r : ℕ) (p m : ℤ) :
    ssE (n := n) dK F r p m →+ ssE (n := n) dL G r p m :=
  QuotientAddGroup.lift ((ssD (n := n) dK F r p m).addSubgroupOf (ssZ (n := n) dK F r p m))
    ((QuotientAddGroup.mk' ((ssD (n := n) dL G r p m).addSubgroupOf
      (ssZ (n := n) dL G r p m))).comp
      (AddMonoidHom.mk' (fun x : ssZ (n := n) dK F r p m =>
        (⟨φ m x.1, φ_mem_ssZ hφd hφF r p m x.2⟩ : ssZ (n := n) dL G r p m))
        (fun x y => Subtype.ext (map_add (φ m) x.1 y.1))))
    (fun x hx => by
      change QuotientAddGroup.mk (s := (ssD (n := n) dL G r p m).addSubgroupOf _)
        ⟨φ m x.1, φ_mem_ssZ hφd hφF r p m x.2⟩ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact φ_mem_ssD hφd hφF r p m hx)

private lemma cast_ssE_mk {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (r : ℕ) {p₁ p₂ m₁ m₂ : ℤ} (hp : p₁ = p₂) (hm : m₁ = m₂)
    (x : ssZ (n := n) d F r p₁ m₁) :
    ssECast (n := n) d F r hp hm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨idxCast hm x.1, by subst hp; subst hm; exact x.2⟩ := by
  subst hp; subst hm; rfl

private lemma thirdIso_map {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ) :
    let dOut := ssDr d hdd F hdF r p m
    let dIn := (ssECast (n := n) d F r (show (p + r) - r = p by omega)
      (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp (ssDr d hdd F hdF r (p + r) (m - 1))
    ∃ e : ssE (n := n) d F (r + 1) p m ≃+ (dOut.ker ⧸ dIn.range.addSubgroupOf dOut.ker),
      ∀ (z : ssZ (n := n) d F (r + 1) p m),
        e (QuotientAddGroup.mk z) =
          QuotientAddGroup.mk ⟨QuotientAddGroup.mk ⟨z.1,
            ⟨z.2.1, filtClamp_mono hmono (m + 1) (by omega) z.2.2⟩⟩, by
            rw [AddMonoidHom.mem_ker]
            change QuotientAddGroup.mk (s := (ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf _)
              ⟨d m z.1, _⟩ = 0
            rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
            unfold ssD; refine AddSubgroup.mem_sup_left ?_
            split_ifs with hr
            · subst hr
              have heq : p - ((1 : ℕ) : ℤ) = (p - (0 : ℕ)) - 1 := by omega
              rw [← heq]; exact z.2.2
            · have heq : p - ((r + 1 : ℕ) : ℤ) = (p - (r : ℤ)) - 1 := by omega
              exact ⟨by rw [← heq]; exact z.2.2, by rw [hdd]; exact zero_mem _⟩⟩ := by
  intro dOut dIn
  have hZ : ssZ (n := n) d F (r + 1) p m ≤ ssZ (n := n) d F r p m := fun x hx =>
    ⟨hx.1, filtClamp_mono hmono (m + 1) (by omega) hx.2⟩
  have hD₂ := ssD_le_ssZ (n := n) hdd hmono hdF (r + 1) p m
  have hinter : ssZ (n := n) d F (r + 1) p m ⊓ (ssD (n := n) d F r p m ⊔ ssD (n := n) d F (r + 1) p m) =
      ssD (n := n) d F (r + 1) p m := by
    apply le_antisymm
    · intro x ⟨hxZ, hxU⟩
      have hB_le : ssB (n := n) d F r p m ≤ ssB (n := n) d F (r + 1) p m := by
        unfold ssB
        by_cases hr : r = 0
        · subst hr; simp
        · simp only [hr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          intro y ⟨hy1, z, hz, hzy⟩
          exact ⟨hy1, z, filtClamp_mono hmono (m - 1) (by omega) hz, hzy⟩
      have hU_le : ssD (n := n) d F r p m ⊔ ssD (n := n) d F (r + 1) p m ≤
          (if r = 0 then filtClamp (n := n) F (p - 1) m else ssZ (n := n) d F (r - 1) (p - 1) m) ⊔
          ssB (n := n) d F (r + 1) p m := by
        unfold ssD
        refine sup_le (sup_le le_sup_left (hB_le.trans le_sup_right)) ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        refine sup_le ?_ le_sup_right
        split_ifs with hr
        · subst hr
          exact le_trans (show ssZ (n := n) d F 0 (p - 1) m ≤ filtClamp (n := n) F (p - 1) m
            from fun _ hy => hy.1) le_sup_left
        · exact le_trans (show ssZ (n := n) d F r (p - 1) m ≤ ssZ (n := n) d F (r - 1) (p - 1) m
            from fun _ hy => ⟨hy.1, filtClamp_mono hmono (m + 1) (by omega) hy.2⟩) le_sup_left
      have hx' := hU_le hxU
      rw [AddSubgroup.mem_sup] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx'
      have hbZ : b ∈ ssZ (n := n) d F (r + 1) p m := ssB_le_ssZ hdd (r + 1) p m hb
      have haZ : a ∈ ssZ (n := n) d F (r + 1) p m := by
        have hsub := (ssZ (n := n) d F (r + 1) p m).sub_mem hxZ hbZ
        rwa [add_sub_cancel_right] at hsub
      have haZ' : a ∈ ssZ (n := n) d F r (p - 1) m := by
        have haF : a ∈ filtClamp (n := n) F (p - 1) m := by
          split_ifs at ha with hr
          · exact ha
          · exact ha.1
        have heq : (p - 1) - (r : ℤ) = p - ((r + 1 : ℕ) : ℤ) := by omega
        exact ⟨haF, by rw [heq]; exact haZ.2⟩
      unfold ssD
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact add_mem (AddSubgroup.mem_sup_left haZ') (AddSubgroup.mem_sup_right hb)
    · exact le_inf hD₂ le_sup_right
  have hker_mem : ∀ x : ssZ (n := n) d F r p m,
      QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _) x ∈ dOut.ker ↔
        x.1 ∈ ssZ (n := n) d F (r + 1) p m ⊔ ssD (n := n) d F r p m := by
    intro x; rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (s := (ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf _)
      ⟨d m x.1, _⟩ = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · intro hdx
      change d m x.1 ∈ ssD (n := n) d F r (p - r) (m + 1) at hdx
      unfold ssD at hdx; rw [AddSubgroup.mem_sup] at hdx
      obtain ⟨a, ha, b, hb, hab⟩ := hdx
      by_cases hr : r = 0
      · subst hr; unfold ssB at hb; simp only [↓reduceIte, AddSubgroup.mem_bot] at hb
        rw [hb, add_zero] at hab
        have hx1 : x.1 ∈ ssZ (n := n) d F 1 p m := by
          refine ⟨x.2.1, ?_⟩; rw [← hab]; simp only [↓reduceIte] at ha
          rw [show p - ((1 : ℕ) : ℤ) = p - 1 by omega]; simpa using ha
        exact AddSubgroup.mem_sup_left hx1
      · unfold ssB at hb; rw [if_neg hr] at hb
        obtain ⟨-, y, hy, rfl⟩ := hb
        let y' : K m := idxCast (show m + 1 - 1 = m by omega) y
        have hdy : d m y' = dPrev d (m + 1) y := by
          change d m (idxCast (show m + 1 - 1 = m by omega) y) =
            idxCast (show m + 1 - 1 + 1 = m + 1 by omega) (d (m + 1 - 1) y)
          have hgen : ∀ (k₁ k₂ : ℤ) (h : k₁ = k₂) (z : K k₁),
              d k₂ (idxCast h z) = idxCast (congrArg (· + 1) h) (d k₁ z) := by
            intro k₁ k₂ h z; subst h; rfl
          exact hgen (m + 1 - 1) m (by omega) y
        have hy'F : y' ∈ filtClamp (n := n) F (p - 1) m := by
          rw [show (p - (r : ℤ)) + (r : ℤ) - 1 = p - 1 by omega] at hy
          have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F (p - 1) m₁ → idxCast h z ∈ filtClamp (n := n) F (p - 1) m₂ := by
            intro m₁ m₂ h z hz; subst h; exact hz
          exact hcast (m + 1 - 1) m (by omega) y hy
        have haF : a ∈ filtClamp (n := n) F (p - ((r + 1 : ℕ) : ℤ)) (m + 1) := by
          rw [if_neg hr] at ha
          rw [show (p - (r : ℤ)) - 1 = p - ((r + 1 : ℕ) : ℤ) by omega] at *
          exact ha.1
        have hxb : x.1 - y' ∈ ssZ (n := n) d F (r + 1) p m := by
          refine ⟨sub_mem x.2.1 (filtClamp_mono hmono m (by omega) hy'F), ?_⟩
          rw [map_sub, hdy, show d m x.1 - dPrev d (m + 1) y = a by rw [← hab]; abel]
          exact haF
        have hyD : y' ∈ ssD (n := n) d F r p m := by
          unfold ssD; rw [if_neg hr]
          refine AddSubgroup.mem_sup_left ⟨hy'F, ?_⟩
          rw [hdy, show dPrev d (m + 1) y = d m x.1 - a by rw [← hab]; abel,
            show (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) by omega]
          exact sub_mem x.2.2 (filtClamp_mono hmono (m + 1) (by omega) haF)
        rw [show x.1 = (x.1 - y') + y' by abel]
        exact add_mem (AddSubgroup.mem_sup_left hxb) (AddSubgroup.mem_sup_right hyD)
    · intro hx; change d m x.1 ∈ ssD (n := n) d F r (p - r) (m + 1)
      rw [AddSubgroup.mem_sup] at hx
      obtain ⟨z, hz, w, hw, hzw⟩ := hx
      rw [← hzw, map_add]
      refine add_mem ?_ (d_mem_ssD_shift hdd hdF r p m hw)
      unfold ssD; refine AddSubgroup.mem_sup_left ?_
      split_ifs with hr
      · subst hr; exact (show p - ((0 + 1 : ℕ) : ℤ) = p - (0 : ℕ) - 1 by omega) ▸ hz.2
      · exact ⟨(show p - ((r + 1 : ℕ) : ℤ) = p - (r : ℕ) - 1 by omega) ▸ hz.2,
          by rw [hdd]; exact zero_mem _⟩
  have him_mem : ∀ x : ssZ (n := n) d F r p m,
      QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _) x ∈ dIn.range ↔
        x.1 ∈ ssD (n := n) d F (r + 1) p m ⊔ ssD (n := n) d F r p m := by
    intro x; constructor
    · rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hcast := cast_ssE_mk (d := d) (F := F) r
        (show (p + r) - r = p by omega) (show m - 1 + 1 = m by omega)
        ⟨d (m - 1) y.1, d_mem_ssZ_shift hdd r (p + r) (m - 1) y.2⟩
      change ssECast (n := n) d F r _ _ (QuotientAddGroup.mk ⟨d (m - 1) y.1, _⟩) =
        QuotientAddGroup.mk x at hq
      rw [hcast, QuotientAddGroup.eq] at hq
      have hdiff : -dPrev d m y.1 + x.1 ∈ ssD (n := n) d F r p m := hq
      have hdyB : dPrev d m y.1 ∈ ssB (n := n) d F (r + 1) p m := by
        unfold ssB; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hdpF : dPrev d m y.1 ∈ filtClamp (n := n) F p m := by
          have hcast' : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F ((p + r) - r) m₁ →
                idxCast h z ∈ filtClamp (n := n) F p m₂ := by
            intro m₁ m₂ h z hz; subst h; rwa [← show (p + (r : ℤ)) - (r : ℤ) = p by omega]
          exact hcast' (m - 1 + 1) m (by omega) (d (m - 1) y.1) y.2.2
        exact ⟨hdpF, y.1, by rw [show p + ((r + 1 : ℕ) : ℤ) - 1 = p + (r : ℤ) by omega]; exact y.2.1, rfl⟩
      rw [show x.1 = dPrev d m y.1 + (-dPrev d m y.1 + x.1) by abel]
      exact add_mem (AddSubgroup.mem_sup_left (by unfold ssD; exact AddSubgroup.mem_sup_right hdyB))
        (AddSubgroup.mem_sup_right hdiff)
    · intro hx; rw [AddSubgroup.mem_sup] at hx
      obtain ⟨w₂, hw₂, w₁, hw₁, hwsum⟩ := hx
      have hsplit : ∃ b ∈ ssB (n := n) d F (r + 1) p m, ∃ d₁ ∈ ssD (n := n) d F r p m, x.1 = b + d₁ := by
        unfold ssD at hw₂
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hw₂
        rw [AddSubgroup.mem_sup] at hw₂
        obtain ⟨a, ha, b, hb, rfl⟩ := hw₂
        have haD : a ∈ ssD (n := n) d F r p m := by
          unfold ssD; refine AddSubgroup.mem_sup_left ?_
          split_ifs with hr
          · subst hr; exact ha.1
          · exact ⟨ha.1, filtClamp_mono hmono (m + 1) (by omega) ha.2⟩
        exact ⟨b, hb, a + w₁, add_mem haD hw₁, by rw [← hwsum]; abel⟩
      obtain ⟨b, hb, d₁, hd₁, hxbd⟩ := hsplit
      unfold ssB at hb; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb
      obtain ⟨hbF, y, hy, rfl⟩ := hb
      rw [show p + ((r + 1 : ℕ) : ℤ) - 1 = p + (r : ℤ) by omega] at hy
      have hyZ : y ∈ ssZ (n := n) d F r (p + r) (m - 1) := by
        refine ⟨hy, ?_⟩
        have hcast' : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
            idxCast h z ∈ filtClamp (n := n) F p m₂ →
              z ∈ filtClamp (n := n) F ((p + r) - r) m₁ := by
          intro m₁ m₂ h z hz; subst h; rwa [show (p + (r : ℤ)) - (r : ℤ) = p by omega]
        exact hcast' (m - 1 + 1) m (by omega) (d (m - 1) y) hbF
      refine ⟨QuotientAddGroup.mk ⟨y, hyZ⟩, ?_⟩
      change ssECast (n := n) d F r _ _ (QuotientAddGroup.mk ⟨d (m - 1) y, _⟩) = QuotientAddGroup.mk x
      rw [cast_ssE_mk, QuotientAddGroup.eq]
      change -dPrev d m y + x.1 ∈ ssD (n := n) d F r p m
      rw [show -dPrev d m y + x.1 = d₁ by rw [hxbd]; abel]; exact hd₁
  let ψ : ssZ (n := n) d F (r + 1) p m →+ (dOut.ker ⧸ dIn.range.addSubgroupOf dOut.ker) :=
    (QuotientAddGroup.mk' (dIn.range.addSubgroupOf dOut.ker)).comp
      (AddMonoidHom.mk' (fun z => ⟨QuotientAddGroup.mk ⟨z.1, hZ z.2⟩,
        (hker_mem ⟨z.1, hZ z.2⟩).mpr (AddSubgroup.mem_sup_left z.2)⟩) (fun _ _ => Subtype.ext rfl))
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hxmem := (hker_mem x).mp hc
    rw [AddSubgroup.mem_sup] at hxmem
    obtain ⟨z, hz, d₁, hd₁, hsum⟩ := hxmem
    refine ⟨⟨z, hz⟩, ?_⟩
    change QuotientAddGroup.mk (s := dIn.range.addSubgroupOf dOut.ker)
      ⟨QuotientAddGroup.mk ⟨z, hZ hz⟩, _⟩ =
      QuotientAddGroup.mk (s := dIn.range.addSubgroupOf dOut.ker) ⟨QuotientAddGroup.mk x, hc⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    change QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _)
      (⟨-z, neg_mem (hZ hz)⟩ + x) ∈ dIn.range
    rw [him_mem]
    change -z + x.1 ∈ ssD (n := n) d F (r + 1) p m ⊔ ssD (n := n) d F r p m
    rw [show -z + x.1 = d₁ by rw [← hsum]; abel]
    exact AddSubgroup.mem_sup_right hd₁
  have hker : ψ.ker = (ssD (n := n) d F (r + 1) p m).addSubgroupOf (ssZ (n := n) d F (r + 1) p m) := by
    ext x; rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (s := dIn.range.addSubgroupOf dOut.ker)
      ⟨QuotientAddGroup.mk ⟨x.1, hZ x.2⟩, _⟩ = 0 ↔ x.1 ∈ ssD (n := n) d F (r + 1) p m
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _)
      ⟨x.1, hZ x.2⟩ ∈ dIn.range ↔ x.1 ∈ ssD (n := n) d F (r + 1) p m
    rw [him_mem]
    exact ⟨fun hx => by
        have hmem : x.1 ∈ ssZ (n := n) d F (r + 1) p m ⊓
            (ssD (n := n) d F r p m ⊔ ssD (n := n) d F (r + 1) p m) :=
          ⟨x.2, by rw [sup_comm]; exact hx⟩
        rwa [hinter] at hmem,
      fun hx => AddSubgroup.mem_sup_left hx⟩
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj), fun z => rfl⟩

private lemma conv_iso_map {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    {r : ℕ} (hr : n ≤ r) {p m : ℤ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    let gr := (filtClamp (n := n) F p m).addSubgroupOf (d m).ker ⧸
      (((filtClamp (n := n) F (p - 1) m).addSubgroupOf (d m).ker ⊔
        (dPrev d m).range.addSubgroupOf (d m).ker).addSubgroupOf
        ((filtClamp (n := n) F p m).addSubgroupOf (d m).ker))
    ∃ e : ssE (n := n) d F r p m ≃+ gr,
      ∀ (x : ssZ (n := n) d F r p m),
        e (QuotientAddGroup.mk x) =
          QuotientAddGroup.mk ⟨⟨x.1, by
            have := x.2.2
            simp [filtClamp, show p - (r : ℤ) ≤ 0 by omega] at this; exact this⟩, x.2.1⟩ := by
  intro gr
  have hZ_eq : ssZ (n := n) d F r p m = filtClamp (n := n) F p m ⊓ (d m).ker := by
    ext x
    change (x ∈ filtClamp (n := n) F p m ∧ d m x ∈ filtClamp (n := n) F (p - r) (m + 1)) ↔
      (x ∈ filtClamp (n := n) F p m ∧ d m x = 0)
    simp [filtClamp, show p - (r : ℤ) ≤ 0 by omega]
  have hD_eq : ssD (n := n) d F r p m =
      (filtClamp (n := n) F (p - 1) m ⊓ (d m).ker) ⊔
      (filtClamp (n := n) F p m ⊓ (dPrev d m).range) := by
    unfold ssD ssB
    have hr0 : r ≠ 0 := by omega
    rw [if_neg hr0, if_neg hr0]
    congr 1
    · ext x
      change (x ∈ filtClamp (n := n) F (p - 1) m ∧
        d m x ∈ filtClamp (n := n) F ((p - 1) - ((r - 1 : ℕ) : ℤ)) (m + 1)) ↔
        (x ∈ filtClamp (n := n) F (p - 1) m ∧ d m x = 0)
      simp [filtClamp, show (p - 1) - ((r - 1 : ℕ) : ℤ) ≤ 0 by omega]
    · congr 1
      have htop : filtClamp (n := n) F (p + r - 1) (m - 1) = ⊤ := by
        unfold filtClamp; rw [if_neg (by omega), if_pos (by omega)]
      rw [htop, ← AddMonoidHom.range_eq_map]
  let φ : ssZ (n := n) d F r p m →+ gr :=
    (QuotientAddGroup.mk' _).comp
      (AddMonoidHom.mk' (fun x =>
        have hx := (SetLike.ext_iff.mp hZ_eq x.1).mp x.2
        ⟨⟨x.1, hx.2⟩, hx.1⟩) (fun _ _ => rfl))
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨⟨⟨x, hxker⟩, hxF⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨⟨x, (SetLike.ext_iff.mp hZ_eq x).mpr ⟨hxF, hxker⟩⟩, rfl⟩
  have hker : φ.ker = (ssD (n := n) d F r p m).addSubgroupOf (ssZ (n := n) d F r p m) := by
    ext x; rw [AddMonoidHom.mem_ker]
    have hx := (SetLike.ext_iff.mp hZ_eq x.1).mp x.2
    change QuotientAddGroup.mk (s := (((filtClamp (n := n) F (p - 1) m).addSubgroupOf (d m).ker ⊔
      (dPrev d m).range.addSubgroupOf (d m).ker).addSubgroupOf _))
      ⟨⟨x.1, hx.2⟩, hx.1⟩ = 0 ↔ x.1 ∈ ssD (n := n) d F r p m
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, hD_eq]
    rw [AddSubgroup.mem_sup, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨⟨a, ha⟩, haF, ⟨b, hb⟩, hbR, hab⟩
      have hsum : a + b = x.1 := congrArg Subtype.val hab
      refine ⟨a, ⟨haF, ha⟩, b, ⟨?_, hbR⟩, hsum⟩
      rw [show b = x.1 - a by rw [← hsum]; abel]
      exact (filtClamp (n := n) F p m).sub_mem hx.1 (filtClamp_mono hmono m (by omega) haF)
    · rintro ⟨a, ⟨haF, haK⟩, b, ⟨_, hbR⟩, hsum⟩
      have hbK : b ∈ (d m).ker := by obtain ⟨y, rfl⟩ := hbR; exact d_dPrev hdd m y
      exact ⟨⟨a, haK⟩, haF, ⟨b, hbK⟩, hbR, Subtype.ext hsum⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj), fun _ => rfl⟩

set_option maxHeartbeats 800000 in
private lemma ssPhi_bijective_succ {K L : ℤ → Type u} [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    (dK : ∀ m, K m →+ K (m + 1)) (dL : ∀ m, L m →+ L (m + 1))
    (hdK : ∀ m x, dK (m + 1) (dK m x) = 0) (hdL : ∀ m y, dL (m + 1) (dL m y) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m)) (G : ℕ → ∀ m, AddSubgroup (L m))
    (hmonoF : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    (hmonoG : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → G p₁ m ≤ G p₂ m)
    (hdKF : ∀ p m x, x ∈ F p m → dK m x ∈ F p (m + 1))
    (hdLG : ∀ p m y, y ∈ G p m → dL m y ∈ G p (m + 1))
    (φ : ∀ m, K m →+ L m)
    (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x))
    (hφF : ∀ p m x, x ∈ F p m → φ m x ∈ G p m)
    (r : ℕ) (hbij : ∀ p m, Function.Bijective (ssPhi (n := n) dK dL F G φ hφd hφF r p m)) :
    ∀ p m, Function.Bijective (ssPhi (n := n) dK dL F G φ hφd hφF (r + 1) p m) := by
  intro p m
  obtain ⟨eK, heK⟩ := thirdIso_map dK hdK F hmonoF hdKF r p m
  obtain ⟨eL, heL⟩ := thirdIso_map dL hdL G hmonoG hdLG r p m
  have hcomm_dr : ∀ (p' m' : ℤ) (x : ssE (n := n) dK F r p' m'),
      ssPhi dK dL F G φ hφd hφF r (p' - r) (m' + 1) (ssDr dK hdK F hdKF r p' m' x) =
        ssDr dL hdL G hdLG r p' m' (ssPhi dK dL F G φ hφd hφF r p' m' x) := by
    intro p' m' x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : dK m' z.1 ∈ ssZ (n := n) dK F r (p' - r) (m' + 1) :=
      d_mem_ssZ_shift hdK r p' m' z.2
    have h2 : dL m' (φ m' z.1) ∈ ssZ (n := n) dL G r (p' - r) (m' + 1) :=
      d_mem_ssZ_shift hdL r p' m' ⟨filtClamp_map hφF _ _ z.2.1, by rw [← hφd]; exact filtClamp_map hφF _ _ z.2.2⟩
    have h3 : φ (m' + 1) (dK m' z.1) ∈ ssZ (n := n) dL G r (p' - r) (m' + 1) :=
      ⟨filtClamp_map hφF _ _ h1.1, by rw [← hφd]; exact filtClamp_map hφF _ _ h1.2⟩
    change QuotientAddGroup.mk (s := (ssD (n := n) dL G r (p' - r) (m' + 1)).addSubgroupOf _)
        ⟨φ (m' + 1) (dK m' z.1), h3⟩ =
      QuotientAddGroup.mk (s := (ssD (n := n) dL G r (p' - r) (m' + 1)).addSubgroupOf _)
        ⟨dL m' (φ m' z.1), h2⟩
    exact congrArg QuotientAddGroup.mk (Subtype.ext (hφd m' z.1))
  have hcomm_cast : ∀ {p₁ p₂ m₁ m₂ : ℤ} (hp : p₁ = p₂) (hm : m₁ = m₂) (x : ssE (n := n) dK F r p₁ m₁),
      ssPhi dK dL F G φ hφd hφF r p₂ m₂ (ssECast dK F r hp hm x) =
        ssECast dL G r hp hm (ssPhi dK dL F G φ hφd hφF r p₁ m₁ x) := by
    intro p₁ p₂ m₁ m₂ hp hm x; subst hp; subst hm; rfl
  let dOutK := ssDr (n := n) dK hdK F hdKF r p m
  let dOutL := ssDr (n := n) dL hdL G hdLG r p m
  let dInK := (ssECast (n := n) dK F r (show (p + r) - r = p by omega)
    (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp (ssDr (n := n) dK hdK F hdKF r (p + r) (m - 1))
  let dInL := (ssECast (n := n) dL G r (show (p + r) - r = p by omega)
    (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp (ssDr (n := n) dL hdL G hdLG r (p + r) (m - 1))
  let hHom : (dOutK.ker ⧸ dInK.range.addSubgroupOf dOutK.ker) →+
      (dOutL.ker ⧸ dInL.range.addSubgroupOf dOutL.ker) :=
    QuotientAddGroup.lift (dInK.range.addSubgroupOf dOutK.ker)
      ((QuotientAddGroup.mk' (dInL.range.addSubgroupOf dOutL.ker)).comp
        (AddMonoidHom.mk' (fun x : dOutK.ker =>
          ⟨ssPhi dK dL F G φ hφd hφF r p m x.1, by
            rw [AddMonoidHom.mem_ker, ← hcomm_dr, x.2, map_zero]⟩)
          (fun x y => Subtype.ext (map_add _ x.1 y.1))))
      (fun x hx => by
        rw [AddSubgroup.mem_addSubgroupOf] at hx
        change QuotientAddGroup.mk (s := dInL.range.addSubgroupOf dOutL.ker) ⟨_, _⟩ = 0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        obtain ⟨q, hq⟩ := hx
        refine ⟨ssPhi dK dL F G φ hφd hφF r (p + r) (m - 1) q, ?_⟩
        change ssECast dL G r _ _ (ssDr dL hdL G hdLG r (p + r) (m - 1) (ssPhi dK dL F G φ hφd hφF r (p + r) (m - 1) q)) =
          ssPhi dK dL F G φ hφd hφF r p m x.1
        rw [← hcomm_dr, ← hcomm_cast]
        exact congrArg (ssPhi dK dL F G φ hφd hφF r p m) hq)
  have hsq : ∀ x : ssE (n := n) dK F (r + 1) p m,
      eL (ssPhi dK dL F G φ hφd hφF (r + 1) p m x) = hHom (eK x) := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    change eL (QuotientAddGroup.mk ⟨φ m z.1, _⟩) = hHom (eK (QuotientAddGroup.mk z))
    rw [heL, heK]
    rfl
  have hHom_bij : Function.Bijective hHom := by
    constructor
    · intro a b hab
      obtain ⟨⟨xa, hxa⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨⟨xb, hxb⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq]
      change QuotientAddGroup.mk (s := dInL.range.addSubgroupOf dOutL.ker)
        ⟨ssPhi dK dL F G φ hφd hφF r p m xa, _⟩ =
        QuotientAddGroup.mk ⟨ssPhi dK dL F G φ hφd hφF r p m xb, _⟩ at hab
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hab
      obtain ⟨qL, hqL⟩ := hab
      obtain ⟨qK, rfl⟩ := (hbij (p + r) (m - 1)).2 qL
      rw [AddSubgroup.mem_addSubgroupOf]
      refine ⟨qK, ?_⟩
      apply (hbij p m).1
      have h1 : ssPhi dK dL F G φ hφd hφF r p m (dInK qK) =
          dInL (ssPhi dK dL F G φ hφd hφF r (p + r) (m - 1) qK) := by
        change ssPhi _ _ _ _ _ _ _ r p m (ssECast _ _ r _ _ (ssDr _ _ _ _ r _ _ qK)) =
          ssECast _ _ r _ _ (ssDr _ _ _ _ r _ _ (ssPhi _ _ _ _ _ _ _ r _ _ qK))
        rw [hcomm_cast, hcomm_dr]
      exact h1.trans (hqL.trans (by
        change -ssPhi dK dL F G φ hφd hφF r p m xa + ssPhi dK dL F G φ hφd hφF r p m xb =
          ssPhi dK dL F G φ hφd hφF r p m (-xa + xb)
        rw [map_add, map_neg]))
    · intro b
      obtain ⟨⟨yb, hyb⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨xb, rfl⟩ := (hbij p m).2 yb
      have hxb : xb ∈ dOutK.ker := by
        rw [AddMonoidHom.mem_ker]
        apply (hbij (p - r) (m + 1)).1
        rw [map_zero, hcomm_dr]; exact hyb
      exact ⟨QuotientAddGroup.mk ⟨xb, hxb⟩, rfl⟩
  have hcomp_eq : (ssPhi dK dL F G φ hφd hφF (r + 1) p m : _ → _) =
      fun x => eL.symm (hHom (eK x)) := funext fun x => by
    apply eL.injective; rw [eL.apply_symm_apply]; exact hsq x
  rw [hcomp_eq]
  exact eL.symm.bijective.comp (hHom_bij.comp eK.bijective)

private noncomputable def cohomPhi {K L : ℤ → Type u}
    [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)]
    (dK : ∀ m, K m →+ K (m + 1)) (dL : ∀ m, L m →+ L (m + 1))
    (φ : ∀ m, K m →+ L m) (hφd : ∀ m x, φ (m + 1) (dK m x) = dL m (φ m x)) (m : ℤ) :
    ((dK m).ker ⧸ (dPrev dK m).range.addSubgroupOf (dK m).ker) →+
      ((dL m).ker ⧸ (dPrev dL m).range.addSubgroupOf (dL m).ker) :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp
      (AddMonoidHom.mk' (fun x : (dK m).ker =>
        (⟨φ m x.1, by rw [AddMonoidHom.mem_ker, ← hφd, x.2, map_zero]⟩ : (dL m).ker))
        (fun _ _ => Subtype.ext (map_add _ _ _))))
    (fun x hx => by
      rw [AddSubgroup.mem_addSubgroupOf] at hx
      obtain ⟨y, hy⟩ := hx
      change QuotientAddGroup.mk _ = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact ⟨φ (m - 1) y, by change dPrev dL m (φ (m - 1) y) = φ m x.1; rw [← φ_dPrev hφd, hy]⟩)

end OMA.P_mo_513176

theorem OMA.solution : type_of% @OMA.S_mo_513176.main := by
  refine ⟨?_, ?_⟩
  · intro X B _ f n Bfilt hB0 hBn hmono
    refine ⟨OMA.P_mo_513176.singCobound_sq, ?_, ?_⟩
    · intro q
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext γ; simp only [OMA.S_mo_513176.singFilt, AddSubgroup.mem_mk, AddSubgroup.mem_bot,
          Nat.sub_zero, hBn, Set.preimage_univ, Set.subset_univ, forall_true_left]
        exact ⟨fun h => funext fun σ => h σ, fun h σ => by rw [h]; rfl⟩
      · ext γ; simp only [OMA.S_mo_513176.singFilt, AddSubgroup.mem_mk, AddSubgroup.mem_top,
          Nat.sub_self, hB0, Set.preimage_empty, Set.subset_empty_iff, iff_true]
        intro σ hσ
        have ht0 : stdSimplex ℝ (Fin (q + 1)) :=
          ⟨Pi.single 0 1, fun i => by by_cases h : i = 0 <;> simp [h],
            by simp⟩
        have hmem : σ ht0 ∈ Set.range σ := ⟨ht0, rfl⟩
        rw [hσ] at hmem; exact hmem.elim
      · intro i₁ i₂ hi γ hγ σ hσ
        exact hγ σ (hσ.trans (Set.preimage_mono (hmono (Nat.sub_le_sub_left hi n))))
      · intro i γ hγ σ hσ
        change ∑ j : Fin (q + 2), (-1 : ℚ) ^ (j : ℕ) * γ (σ.comp (OMA.S_mo_513176.simplexFace j)) = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        have hsub : Set.range (σ.comp (OMA.S_mo_513176.simplexFace j)) ⊆ f ⁻¹' Bfilt (n - i) :=
          (Set.range_comp_subset_range (OMA.S_mo_513176.simplexFace j) σ).trans hσ
        rw [hγ _ hsub, mul_zero]
    · intro i q hi
      let D := { σ : C(stdSimplex ℝ (Fin (q + 1)), X) //
        Set.range σ ⊆ f ⁻¹' Bfilt (n - i) ∧ ¬ Set.range σ ⊆ f ⁻¹' Bfilt (n - i - 1) }
      let res : OMA.S_mo_513176.singFilt f n Bfilt (i + 1) q →+ (D → ℚ) :=
        AddMonoidHom.mk' (fun γ d => γ.1 d.1) (fun _ _ => rfl)
      have hsurj : Function.Surjective res := by
        intro ψ
        classical
        let γ : OMA.S_mo_513176.SingCochain X q := fun σ =>
          if h : Set.range σ ⊆ f ⁻¹' Bfilt (n - i) ∧ ¬ Set.range σ ⊆ f ⁻¹' Bfilt (n - i - 1)
          then ψ ⟨σ, h⟩ else 0
        refine ⟨⟨γ, fun σ hσ => ?_⟩, funext fun d => ?_⟩
        · change (if h : _ then ψ ⟨σ, h⟩ else 0) = 0
          rw [dif_neg (fun h => h.2 (by rwa [show n - (i + 1) = n - i - 1 by omega] at hσ))]
        · change (if h : _ then ψ ⟨d.1, h⟩ else 0) = ψ d
          rw [dif_pos d.2]
      have hker : res.ker = (OMA.S_mo_513176.singFilt f n Bfilt i q).addSubgroupOf
          (OMA.S_mo_513176.singFilt f n Bfilt (i + 1) q) := by
        ext γ
        rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
        constructor
        · intro h σ hσ
          by_cases h' : Set.range σ ⊆ f ⁻¹' Bfilt (n - i - 1)
          · exact γ.2 σ (by rwa [show n - (i + 1) = n - i - 1 by omega])
          · exact congrFun h ⟨σ, hσ, h'⟩
        · intro h
          funext d; exact h d.1 d.2.1
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective res hsurj)⟩
  · intro K L _ _ dK dL hdK hdL n F G hF0 hFn hmonoF hdKF hG0 hGn hmonoG hdLG φ hφd hφF
    refine ⟨fun r p m => OMA.P_mo_513176.ssDr dK hdK F hdKF r p m,
      fun r p m => OMA.P_mo_513176.ssDr dL hdL G hdLG r p m,
      fun r p m => OMA.P_mo_513176.ssPhi dK dL F G φ hφd hφF r p m,
      fun m => OMA.P_mo_513176.cohomPhi dK dL φ hφd m,
      ?_, ?_⟩
    · intro r p m x
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h1 : dK m z.1 ∈ OMA.S_mo_513176.ssZ (n := n) dK F r (p - r) (m + 1) :=
        OMA.P_mo_513176.d_mem_ssZ_shift hdK r p m z.2
      have h2 : dL m (φ m z.1) ∈ OMA.S_mo_513176.ssZ (n := n) dL G r (p - r) (m + 1) :=
        OMA.P_mo_513176.d_mem_ssZ_shift hdL r p m
          ⟨OMA.P_mo_513176.filtClamp_map hφF _ _ z.2.1, by rw [← hφd]; exact OMA.P_mo_513176.filtClamp_map hφF _ _ z.2.2⟩
      have h3 : φ (m + 1) (dK m z.1) ∈ OMA.S_mo_513176.ssZ (n := n) dL G r (p - r) (m + 1) :=
        ⟨OMA.P_mo_513176.filtClamp_map hφF _ _ h1.1, by rw [← hφd]; exact OMA.P_mo_513176.filtClamp_map hφF _ _ h1.2⟩
      change QuotientAddGroup.mk (s := (OMA.S_mo_513176.ssD (n := n) dL G r (p - r) (m + 1)).addSubgroupOf _)
          ⟨φ (m + 1) (dK m z.1), h3⟩ =
        QuotientAddGroup.mk (s := (OMA.S_mo_513176.ssD (n := n) dL G r (p - r) (m + 1)).addSubgroupOf _)
          ⟨dL m (φ m z.1), h2⟩
      exact congrArg QuotientAddGroup.mk (Subtype.ext (hφd m z.1))
    · intro r₀ hr₀
      have hbij_all : ∀ r : ℕ, r₀ ≤ r → ∀ p m,
          Function.Bijective (OMA.P_mo_513176.ssPhi (n := n) dK dL F G φ hφd hφF r p m) := by
        intro r hr
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
        induction k with
        | zero => simpa using hr₀
        | succ k ih =>
          rw [← Nat.add_assoc]
          exact OMA.P_mo_513176.ssPhi_bijective_succ dK dL hdK hdL F G hmonoF hmonoG hdKF hdLG
            φ hφd hφF (r₀ + k) (ih (by omega))
      let grK (p m : ℤ) := (OMA.S_mo_513176.filtClamp (n := n) F p m).addSubgroupOf (dK m).ker ⧸
        (((OMA.S_mo_513176.filtClamp (n := n) F (p - 1) m).addSubgroupOf (dK m).ker ⊔
          (OMA.S_mo_513176.dPrev dK m).range.addSubgroupOf (dK m).ker).addSubgroupOf
          ((OMA.S_mo_513176.filtClamp (n := n) F p m).addSubgroupOf (dK m).ker))
      let grL (p m : ℤ) := (OMA.S_mo_513176.filtClamp (n := n) G p m).addSubgroupOf (dL m).ker ⧸
        (((OMA.S_mo_513176.filtClamp (n := n) G (p - 1) m).addSubgroupOf (dL m).ker ⊔
          (OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf (dL m).ker).addSubgroupOf
          ((OMA.S_mo_513176.filtClamp (n := n) G p m).addSubgroupOf (dL m).ker))
      let grPhi (p m : ℤ) : grK p m →+ grL p m :=
        QuotientAddGroup.lift _
          ((QuotientAddGroup.mk' _).comp
            (AddMonoidHom.mk' (fun x : (OMA.S_mo_513176.filtClamp (n := n) F p m).addSubgroupOf (dK m).ker =>
              ⟨⟨φ m x.1.1, by rw [AddMonoidHom.mem_ker, ← hφd, x.1.2, map_zero]⟩,
                OMA.P_mo_513176.filtClamp_map hφF p m x.2⟩)
              (fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _)))))
          (fun x hx => by
            rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_sup] at hx
            change QuotientAddGroup.mk (s := _) _ = 0
            rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_sup]
            obtain ⟨⟨a, ha⟩, haF, ⟨b, hb⟩, hbR, hab⟩ := hx
            refine ⟨⟨φ m a, by rw [AddMonoidHom.mem_ker, ← hφd, ha, map_zero]⟩,
              OMA.P_mo_513176.filtClamp_map hφF (p - 1) m haF,
              ⟨φ m b, by rw [AddMonoidHom.mem_ker, ← hφd, hb, map_zero]⟩,
              ?_, Subtype.ext (by
                have hval : a + b = x.1.1 := congrArg Subtype.val hab
                change φ m a + φ m b = φ m x.1.1
                rw [← map_add, hval])⟩
            obtain ⟨y, hy⟩ := hbR
            exact ⟨φ (m - 1) y, by change OMA.S_mo_513176.dPrev dL m (φ (m - 1) y) = φ m b; rw [← OMA.P_mo_513176.φ_dPrev hφd, hy]; rfl⟩)
      have hgr_bij : ∀ p m : ℤ, 1 ≤ p → p ≤ n → Function.Bijective (grPhi p m) := by
        intro p m hp1 hpn
        let R := max r₀ n
        obtain ⟨eK, heK⟩ := OMA.P_mo_513176.conv_iso_map dK hdK F hmonoF (le_max_right r₀ n) hp1 hpn
        obtain ⟨eL, heL⟩ := OMA.P_mo_513176.conv_iso_map dL hdL G hmonoG (le_max_right r₀ n) hp1 hpn
        have hsq : ∀ x, eL (OMA.P_mo_513176.ssPhi dK dL F G φ hφd hφF R p m x) = grPhi p m (eK x) := by
          intro x; obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
          change eL (QuotientAddGroup.mk ⟨φ m z.1, _⟩) = grPhi p m (eK (QuotientAddGroup.mk z))
          rw [heL, heK]; rfl
        have hcomp : (grPhi p m : _ → _) = fun y => eL (OMA.P_mo_513176.ssPhi dK dL F G φ hφd hφF R p m (eK.symm y)) :=
          funext fun y => by
            have := hsq (eK.symm y)
            rw [eK.apply_symm_apply] at this
            exact this.symm
        rw [hcomp]
        exact eL.bijective.comp ((hbij_all R (le_max_left r₀ n) p m).comp eK.symm.bijective)
      refine ⟨hbij_all, ?_, fun p m hp1 hpn => ⟨AddEquiv.ofBijective (grPhi p m) (hgr_bij p m hp1 hpn)⟩⟩
      intro m
      let HK (p : ℕ) : AddSubgroup (OMA.S_mo_513176.Cohom dK m) :=
        ((OMA.S_mo_513176.filtClamp (n := n) F p m).addSubgroupOf (dK m).ker).map
          (QuotientAddGroup.mk' ((OMA.S_mo_513176.dPrev dK m).range.addSubgroupOf (dK m).ker))
      let HL (p : ℕ) : AddSubgroup (OMA.S_mo_513176.Cohom dL m) :=
        ((OMA.S_mo_513176.filtClamp (n := n) G p m).addSubgroupOf (dL m).ker).map
          (QuotientAddGroup.mk' ((OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf (dL m).ker))
      let φH := OMA.P_mo_513176.cohomPhi dK dL φ hφd m
      have hind : ∀ p : ℕ, p ≤ n →
          (∀ c ∈ HK p, φH c = 0 → c = 0) ∧
          (∀ c ∈ HL p, ∃ c' ∈ HK p, φH c' = c) := by
        intro p
        induction p with
        | zero =>
          intro _
          have hHK0 : HK 0 = ⊥ := by
            ext c; simp [HK, OMA.S_mo_513176.filtClamp]
          have hHL0 : HL 0 = ⊥ := by
            ext c; simp [HL, OMA.S_mo_513176.filtClamp]
          rw [hHK0, hHL0]
          exact ⟨fun c hc _ => hc, fun c hc => ⟨0, zero_mem _, by rw [hc, map_zero]⟩⟩
        | succ p ih =>
          intro hp
          obtain ⟨hinj, hsurj⟩ := ih (by omega)
          have hbijp := hgr_bij (p + 1 : ℤ) m (by omega) (by omega)
          have hp_eq : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
          constructor
          · intro c hc hφc
            obtain ⟨⟨x, hxK⟩, hxF, rfl⟩ := hc
            have hxF' : (⟨x, hxK⟩ : (dK m).ker) ∈ (OMA.S_mo_513176.filtClamp (n := n) F ((p : ℤ) + 1) m).addSubgroupOf (dK m).ker := by
              rw [AddSubgroup.mem_addSubgroupOf, ← hp_eq]; exact hxF
            have hgr0 : grPhi ((p : ℤ) + 1) m
                (QuotientAddGroup.mk ⟨⟨x, hxK⟩, hxF'⟩) = 0 := by
              have hφxK : φ m x ∈ (dL m).ker := by rw [AddMonoidHom.mem_ker, ← hφd, hxK, map_zero]
              have hφxF : (⟨φ m x, hφxK⟩ : (dL m).ker) ∈ (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker :=
                OMA.P_mo_513176.filtClamp_map hφF ((p : ℤ) + 1) m hxF'
              change QuotientAddGroup.mk
                (s := (((OMA.S_mo_513176.filtClamp (n := n) G (((p : ℤ) + 1) - 1) m).addSubgroupOf (dL m).ker ⊔
                  (OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf (dL m).ker).addSubgroupOf _))
                (⟨⟨φ m x, hφxK⟩, hφxF⟩ : (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker) = 0
              change QuotientAddGroup.mk (s := (OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf _)
                ⟨φ m x, hφxK⟩ = 0 at hφc
              rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hφc
              rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
              exact AddSubgroup.mem_sup_right hφc
            have hgrK0 : QuotientAddGroup.mk (s := (((OMA.S_mo_513176.filtClamp (n := n) F (((p : ℤ) + 1) - 1) m).addSubgroupOf (dK m).ker ⊔
                (OMA.S_mo_513176.dPrev dK m).range.addSubgroupOf (dK m).ker).addSubgroupOf _))
                (⟨⟨x, hxK⟩, hxF'⟩ : (OMA.S_mo_513176.filtClamp (n := n) F ((p : ℤ) + 1) m).addSubgroupOf (dK m).ker) = 0 :=
              hbijp.1 (by rwa [map_zero])
            rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_sup] at hgrK0
            obtain ⟨⟨a, haK⟩, haF, ⟨b, hbK⟩, hbR, hab⟩ := hgrK0
            have heq_c : (QuotientAddGroup.mk' ((OMA.S_mo_513176.dPrev dK m).range.addSubgroupOf (dK m).ker))
                ⟨x, hxK⟩ = QuotientAddGroup.mk ⟨a, haK⟩ := by
              change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
              rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
              have : -x + a = -b := by
                have hval : a + b = x := congrArg (fun z : (dK m).ker => z.1) hab
                rw [← hval]; abel
              change -x + a ∈ (OMA.S_mo_513176.dPrev dK m).range
              rw [this]; exact neg_mem hbR
            have hφa : φH (QuotientAddGroup.mk ⟨a, haK⟩) = 0 := by
              rw [← heq_c]; exact hφc
            rw [heq_c]
            exact hinj _ ⟨⟨a, haK⟩, by simpa using haF, rfl⟩ hφa
          · intro c hc
            obtain ⟨⟨y, hyK⟩, hyF, rfl⟩ := hc
            have hyF' : (⟨y, hyK⟩ : (dL m).ker) ∈ (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker := by
              rw [AddSubgroup.mem_addSubgroupOf, ← hp_eq]; exact hyF
            obtain ⟨qK, hqK⟩ := hbijp.2 (QuotientAddGroup.mk (⟨⟨y, hyK⟩, hyF'⟩ : (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker))
            obtain ⟨⟨⟨x, hxK⟩, hxF⟩, rfl⟩ := QuotientAddGroup.mk_surjective qK
            have hφxK : φ m x ∈ (dL m).ker := by rw [AddMonoidHom.mem_ker, ← hφd, hxK, map_zero]
            have hφxF : (⟨φ m x, hφxK⟩ : (dL m).ker) ∈ (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker :=
              OMA.P_mo_513176.filtClamp_map hφF ((p : ℤ) + 1) m hxF
            change QuotientAddGroup.mk (⟨⟨φ m x, hφxK⟩, hφxF⟩ : (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker) =
              QuotientAddGroup.mk (⟨⟨y, hyK⟩, hyF'⟩ : (OMA.S_mo_513176.filtClamp (n := n) G ((p : ℤ) + 1) m).addSubgroupOf (dL m).ker) at hqK
            rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_sup] at hqK
            obtain ⟨⟨a, haK⟩, haF, ⟨b, hbK⟩, hbR, hab⟩ := hqK
            have ha_mem : QuotientAddGroup.mk (s := (OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf (dL m).ker)
                ⟨a, haK⟩ ∈ HL p := ⟨⟨a, haK⟩, by simpa using haF, rfl⟩
            obtain ⟨c', hc', hφc'⟩ := hsurj _ ha_mem
            have hx_mem : QuotientAddGroup.mk (s := (OMA.S_mo_513176.dPrev dK m).range.addSubgroupOf (dK m).ker)
                ⟨x, hxK⟩ ∈ HK (p + 1) := ⟨⟨x, hxK⟩, by rwa [hp_eq], rfl⟩
            have hc'_mem : c' ∈ HK (p + 1) := by
              obtain ⟨⟨w, hwK⟩, hwF, rfl⟩ := hc'
              exact ⟨⟨w, hwK⟩, OMA.P_mo_513176.filtClamp_mono hmonoF m (by omega) hwF, rfl⟩
            refine ⟨QuotientAddGroup.mk ⟨x, hxK⟩ + c', add_mem hx_mem hc'_mem, ?_⟩
            rw [map_add, hφc']
            change QuotientAddGroup.mk (s := (OMA.S_mo_513176.dPrev dL m).range.addSubgroupOf (dL m).ker)
              ⟨φ m x + a, _⟩ = QuotientAddGroup.mk ⟨y, hyK⟩
            rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
            have : -(φ m x + a) + y = b := by
              have hval : a + b = -φ m x + y := congrArg (fun z : (dL m).ker => z.1) hab
              calc -(φ m x + a) + y = (-φ m x + y) - a := by abel
                _ = (a + b) - a := by rw [← hval]
                _ = b := by abel
            change -(φ m x + a) + y ∈ (OMA.S_mo_513176.dPrev dL m).range
            rw [this]; exact hbR
      obtain ⟨hinj_n, hsurj_n⟩ := hind n le_rfl
      have hHKn : HK n = ⊤ := by
        ext c; simp only [AddSubgroup.mem_top, iff_true]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
        refine ⟨x, ?_, rfl⟩
        simp only [OMA.S_mo_513176.filtClamp, Nat.cast_le, le_rfl, ↓reduceIte, Nat.cast_nonpos]
        by_cases hn0 : n = 0
        · rw [if_pos hn0]; change x.1 ∈ (⊥ : AddSubgroup (K m))
          rw [← hF0 m, ← hn0, hFn m]; exact trivial
        · rw [if_neg hn0]; change x.1 ∈ (⊤ : AddSubgroup (K m)); exact trivial
      have hHLn : HL n = ⊤ := by
        ext c; simp only [AddSubgroup.mem_top, iff_true]
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
        refine ⟨y, ?_, rfl⟩
        simp only [OMA.S_mo_513176.filtClamp, Nat.cast_le, le_rfl, ↓reduceIte, Nat.cast_nonpos]
        by_cases hn0 : n = 0
        · rw [if_pos hn0]; change y.1 ∈ (⊥ : AddSubgroup (L m))
          rw [← hG0 m, ← hn0, hGn m]; exact trivial
        · rw [if_neg hn0]; change y.1 ∈ (⊤ : AddSubgroup (L m)); exact trivial
      rw [hHKn] at hinj_n; rw [hHLn] at hsurj_n
      exact ⟨fun c₁ c₂ h => sub_eq_zero.mp (hinj_n (c₁ - c₂) trivial (by rw [map_sub, h, sub_self])),
        fun c => let ⟨c', _, hc'⟩ := hsurj_n c trivial; ⟨c', hc'⟩⟩
