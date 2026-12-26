import OMAStatements.S_mo_314980

open OMA.S_mo_314980

namespace OMA.P314980

section General
variable (X : OMA.S_mo_314980.SSet)

theorem bd_single (n : ℕ) (x : X.X (n + 1)) (r : ℤ) :
    X.bd n (Finsupp.single x r) = ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i • Finsupp.single (X.d i x) r := by
  unfold OMA.S_mo_314980.SSet.bd
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem bd_bd (n : ℕ) (c : X.Chain (n + 2)) : X.bd n (X.bd (n + 1) c) = 0 := by
  have h : (X.bd n).comp (X.bd (n + 1)) = 0 := by
    refine Finsupp.lhom_ext fun x r => ?_
    rw [LinearMap.comp_apply, bd_single, map_sum, LinearMap.zero_apply]
    simp_rw [map_smul, bd_single, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product']
    refine Finset.sum_involution
      (fun p _ => if p.2 < p.1 then (p.2, p.1 - 1) else (p.2 + 1, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      simp only at hp ⊢
      split_ifs with h
      · simp only
        rw [X.d_d i j x h (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, ← add_smul]
        rw [show (-1 : ℤ) ^ (k + 1) * (-1) ^ i + (-1) ^ i * (-1) ^ k = 0 by ring, zero_smul]
      · simp only
        rw [X.d_d j (i + 1) x (by omega) (by omega), Nat.add_sub_cancel, ← add_smul]
        rw [show (-1 : ℤ) ^ j * (-1) ^ i + (-1) ^ (i + 1) * (-1) ^ j = 0 by ring, zero_smul]
    · rintro ⟨j, i⟩ hp _ h
      simp only at h
      split_ifs at h with h1
      · have h2 := congrArg Prod.fst h; simp only at h2; omega
      · have h2 := congrArg Prod.fst h; simp only at h2; omega
    · rintro ⟨j, i⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      simp only at hp ⊢
      split_ifs with h <;> rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] <;> simp only <;> omega
    · rintro ⟨j, i⟩ hp
      simp only
      by_cases h : i < j
      · simp only [if_pos h]
        rw [if_neg (by omega)]
        ext <;> simp only <;> omega
      · simp only [if_neg h]
        rw [if_pos (by omega)]
        ext <;> simp only <;> omega
  exact LinearMap.congr_fun h c

theorem single_D {n : ℕ} {y : X.X n} (h : X.Degenerate n y) (r : ℤ) : Finsupp.single y r ∈ X.D n := by
  have h1 : Finsupp.single y (1 : ℤ) ∈ X.D n := Submodule.subset_span ⟨y, h, rfl⟩
  have h2 := (X.D n).smul_mem r h1
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h2

theorem bd_D (n : ℕ) : X.D (n + 1) ≤ (X.D n).comap (X.bd n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨j, hj, y, rfl⟩, rfl⟩
  show X.bd n _ ∈ X.D n
  rw [bd_single]
  have m1 : j ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
  have m2 : j + 1 ∈ (Finset.range (n + 2)).erase j := Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2, X.d_s_self j y hj, X.d_s_succ j y hj, ← add_assoc,
    ← add_smul, show (-1 : ℤ) ^ j + (-1) ^ (j + 1) = 0 by ring, zero_smul, zero_add]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (single_D X ?_ 1)
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hi
  cases n with
  | zero => omega
  | succ n =>
    rcases lt_or_gt_of_ne hi.2.1 with h | h
    · rw [X.d_s_lt i j y h (by omega)]
      exact ⟨j - 1, by omega, _, rfl⟩
    · rw [X.d_s_gt i j y (by omega) (by omega)]
      exact ⟨j, by omega, _, rfl⟩

theorem b_le_z (n : ℕ) : X.boundaries n ≤ X.cycles n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    refine sup_le ?_ (bd_D X n)
    rintro _ ⟨c, rfl⟩
    show X.bd n _ ∈ X.D n
    rw [bd_bd]
    exact Submodule.zero_mem _

theorem mem_D_iff {n : ℕ} (c : X.Chain n) : c ∈ X.D n ↔ ∀ y, ¬ X.Degenerate n y → c y = 0 := by
  classical
  constructor
  · intro h y hy
    have h1 : X.D n ≤ LinearMap.ker (Finsupp.lapply (R := ℤ) (M := ℤ) y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      show (Finsupp.single z (1 : ℤ)) y = 0
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; exact hy hz
    exact h1 h
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun y hy => single_D X ?_ _
    by_contra hn
    exact (Finsupp.mem_support_iff.1 hy) (h y hn)

theorem basis (n : ℕ) : Nonempty ((X.Chain n ⧸ X.D n) ≃ₗ[ℤ] ({y : X.X n // ¬ X.Degenerate n y} →₀ ℤ)) := by
  classical
  let f : X.Chain n →ₗ[ℤ] ({y : X.X n // ¬ X.Degenerate n y} →₀ ℤ) :=
    Finsupp.lcomapDomain (Subtype.val) Subtype.val_injective
  have hk : LinearMap.ker f = X.D n := by
    ext c
    rw [mem_D_iff, LinearMap.mem_ker]
    constructor
    · intro h y hy
      exact DFunLike.congr_fun h (⟨y, hy⟩ : {y : X.X n // ¬ X.Degenerate n y})
    · intro h
      ext y
      exact h y.1 y.2
  have hs : Function.Surjective f := by
    intro g
    refine ⟨Finsupp.mapDomain Subtype.val g, ?_⟩
    ext y
    exact Finsupp.mapDomain_apply Subtype.val_injective g y
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)⟩

/-- a way to compute homology -/
theorem compute {n : ℕ} {V : Type} [AddCommGroup V] [Module ℤ V] (f : X.Chain n →ₗ[ℤ] V)
    (h1 : ∀ c ∈ X.boundaries n, f c = 0) (h2 : ∀ c ∈ X.cycles n, f c = 0 → c ∈ X.boundaries n)
    (h3 : ∀ v, ∃ c ∈ X.cycles n, f c = v) : Nonempty (X.H n ≃ₗ[ℤ] V) := by
  let g : X.cycles n →ₗ[ℤ] V := f.comp (X.cycles n).subtype
  have hk : LinearMap.ker g = (X.boundaries n).submoduleOf (X.cycles n) := by
    ext c
    exact ⟨fun h => h2 c.1 c.2 h, fun h => h1 c.1 h⟩
  have hs : Function.Surjective g := fun v => by
    obtain ⟨c, hc, hv⟩ := h3 v
    exact ⟨⟨c, hc⟩, hv⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (g.quotKerEquivOfSurjective hs)⟩

end General

/-! ### the circle -/

theorem d_val {n : ℕ} (i : ℕ) (c : Circle (n + 1)) : (Circle.d i c).1 =
    if (if i < c.1 then c.1 - 1 else c.1) ≤ n then (if i < c.1 then c.1 - 1 else c.1) else 0 := by
  unfold Circle.d
  by_cases h : (if i < c.1 then c.1 - 1 else c.1) ≤ n
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

theorem s_val {n : ℕ} (i : ℕ) (c : Circle n) : (Circle.s i c).1 = if i < c.1 then c.1 + 1 else c.1 := rfl

theorem c_dd {n : ℕ} (i j : ℕ) (x : Circle (n + 2)) (h : i < j) (h' : j ≤ n + 2) :
    Circle.d i (Circle.d j x) = Circle.d (j - 1) (Circle.d i x) := by
  apply Subtype.ext
  have := x.2
  simp only [d_val]
  split_ifs <;> omega

theorem c_ds_lt {n : ℕ} (i j : ℕ) (x : Circle (n + 1)) (h : i < j) (h' : j ≤ n + 1) :
    Circle.d i (Circle.s j x) = Circle.s (j - 1) (Circle.d i x) := by
  apply Subtype.ext
  have := x.2
  simp only [d_val, s_val]
  split_ifs <;> omega

theorem c_ds_self {n : ℕ} (j : ℕ) (x : Circle n) (h : j ≤ n) : Circle.d j (Circle.s j x) = x := by
  apply Subtype.ext
  have := x.2
  simp only [d_val, s_val]
  split_ifs <;> omega

theorem c_ds_succ {n : ℕ} (j : ℕ) (x : Circle n) (h : j ≤ n) : Circle.d (j + 1) (Circle.s j x) = x := by
  apply Subtype.ext
  have := x.2
  simp only [d_val, s_val]
  split_ifs <;> omega

theorem c_ds_gt {n : ℕ} (i j : ℕ) (x : Circle (n + 1)) (h : j + 1 < i) (h' : i ≤ n + 2) :
    Circle.d i (Circle.s j x) = Circle.s j (Circle.d (i - 1) x) := by
  apply Subtype.ext
  have := x.2
  simp only [d_val, s_val]
  split_ifs <;> omega

theorem c_ss {n : ℕ} (i j : ℕ) (x : Circle n) (h : i ≤ j) (h' : j ≤ n) :
    Circle.s i (Circle.s j x) = Circle.s (j + 1) (Circle.s i x) := by
  apply Subtype.ext
  have := x.2
  simp only [s_val]
  split_ifs <;> omega

/-- the torus -/
def T : OMA.S_mo_314980.SSet where
  X n := Circle n × Circle n
  d i x := (Circle.d i x.1, Circle.d i x.2)
  s i x := (Circle.s i x.1, Circle.s i x.2)
  d_d i j x h h' := Prod.ext (c_dd i j x.1 h h') (c_dd i j x.2 h h')
  d_s_lt i j x h h' := Prod.ext (c_ds_lt i j x.1 h h') (c_ds_lt i j x.2 h h')
  d_s_self j x h := Prod.ext (c_ds_self j x.1 h) (c_ds_self j x.2 h)
  d_s_succ j x h := Prod.ext (c_ds_succ j x.1 h) (c_ds_succ j x.2 h)
  d_s_gt i j x h h' := Prod.ext (c_ds_gt i j x.1 h h') (c_ds_gt i j x.2 h h')
  s_s i j x h h' := Prod.ext (c_ss i j x.1 h h') (c_ss i j x.2 h h')

/-- the simplex with given numbers of zeros -/
def mk {n : ℕ} (a b : ℕ) (ha : a ≤ n := by omega) (hb : b ≤ n := by omega) : T.X n := (⟨a, ha⟩, ⟨b, hb⟩)

theorem mk_eta {n : ℕ} (x : T.X n) : x = mk x.1.1 x.2.1 x.1.2 x.2.2 := rfl

theorem mk_inj {n a b a' b' : ℕ} {ha : a ≤ n} {hb : b ≤ n} {ha' : a' ≤ n} {hb' : b' ≤ n} :
    mk a b ha hb = mk a' b' ha' hb' ↔ a = a' ∧ b = b' := by
  unfold mk
  constructor
  · intro h
    exact ⟨congrArg (fun p : Circle n × Circle n => p.1.1) h, congrArg (fun p : Circle n × Circle n => p.2.1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- a simplex is degenerate if one of the n steps is not used by the two numbers -/
theorem deg_of {n : ℕ} (x : T.X (n + 1)) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n + 1) (h3 : x.1.1 ≠ t) (h4 : x.2.1 ≠ t) :
    T.Degenerate (n + 1) x := by
  have hx := x.1.2
  have hy := x.2.2
  refine ⟨t - 1, by omega, mk (if x.1.1 < t then x.1.1 else x.1.1 - 1) (if x.2.1 < t then x.2.1 else x.2.1 - 1)
    (by split_ifs <;> omega) (by split_ifs <;> omega), ?_⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (if t - 1 < (if x.1.1 < t then x.1.1 else x.1.1 - 1) then (if x.1.1 < t then x.1.1 else x.1.1 - 1) + 1
      else (if x.1.1 < t then x.1.1 else x.1.1 - 1)) = x.1.1
    split_ifs <;> omega
  · show (if t - 1 < (if x.2.1 < t then x.2.1 else x.2.1 - 1) then (if x.2.1 < t then x.2.1 else x.2.1 - 1) + 1
      else (if x.2.1 < t then x.2.1 else x.2.1 - 1)) = x.2.1
    split_ifs <;> omega

theorem deg_iff {n : ℕ} (x : T.X (n + 1)) :
    T.Degenerate (n + 1) x ↔ ∃ t, 1 ≤ t ∧ t ≤ n + 1 ∧ x.1.1 ≠ t ∧ x.2.1 ≠ t := by
  constructor
  · rintro ⟨j, hj, y, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
    · show (if j < y.1.1 then y.1.1 + 1 else y.1.1) ≠ j + 1
      split_ifs <;> omega
    · show (if j < y.2.1 then y.2.1 + 1 else y.2.1) ≠ j + 1
      split_ifs <;> omega
  · rintro ⟨t, h1, h2, h3, h4⟩
    exact deg_of x t h1 h2 h3 h4

theorem deg_high (n : ℕ) (hn : 3 ≤ n) (y : T.X n) : T.Degenerate n y := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [deg_iff]
  by_cases h1 : y.1.1 ≠ 1 ∧ y.2.1 ≠ 1
  · exact ⟨1, by omega, by omega, h1.1, h1.2⟩
  · by_cases h2 : y.1.1 ≠ 2 ∧ y.2.1 ≠ 2
    · exact ⟨2, by omega, by omega, h2.1, h2.2⟩
    · exact ⟨3, by omega, by omega, by omega, by omega⟩

theorem nd1 (y : T.X 1) : ¬ T.Degenerate 1 y ↔ y = mk 1 0 ∨ y = mk 0 1 ∨ y = mk 1 1 := by
  have h1 := y.1.2
  have h2 := y.2.2
  rw [deg_iff, mk_eta y, mk_inj, mk_inj, mk_inj]
  constructor
  · intro h
    by_contra hn
    exact h ⟨1, by omega, by omega, by show y.1.1 ≠ 1; omega, by show y.2.1 ≠ 1; omega⟩
  · rintro h ⟨t, h3, h4, h5, h6⟩
    change y.1.1 ≠ t at h5
    change y.2.1 ≠ t at h6
    omega

theorem nd2 (y : T.X 2) : ¬ T.Degenerate 2 y ↔ y = mk 1 2 ∨ y = mk 2 1 := by
  have h1 := y.1.2
  have h2 := y.2.2
  rw [deg_iff, mk_eta y, mk_inj, mk_inj]
  constructor
  · intro h
    by_contra hn
    by_cases h3 : y.1.1 ≠ 1 ∧ y.2.1 ≠ 1
    · exact h ⟨1, by omega, by omega, h3.1, h3.2⟩
    · exact h ⟨2, by omega, by omega, by show y.1.1 ≠ 2; omega, by show y.2.1 ≠ 2; omega⟩
  · rintro h ⟨t, h3, h4, h5, h6⟩
    change y.1.1 ≠ t at h5
    change y.2.1 ≠ t at h6
    omega

theorem card0 : Nat.card {y : T.X 0 // ¬ T.Degenerate 0 y} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨mk 0 0, id⟩⟩
  have h1 := a.1.1.2
  have h2 := a.1.2.2
  have h3 := b.1.1.2
  have h4 := b.1.2.2
  rw [mk_eta a.1, mk_eta b.1, mk_inj]
  omega

theorem card1 : Nat.card {y : T.X 1 // ¬ T.Degenerate 1 y} = 3 := by
  classical
  have h : {y : T.X 1 | ¬ T.Degenerate 1 y} = (({mk 1 0, mk 0 1, mk 1 1} : Finset (T.X 1)) : Set (T.X 1)) := by
    ext y
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact nd1 y
  have h2 : Nat.card {y : T.X 1 // ¬ T.Degenerate 1 y} = Set.ncard {y : T.X 1 | ¬ T.Degenerate 1 y} := rfl
  rw [h2, h, Set.ncard_coe_finset, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, mk_inj] <;> omega

theorem card2 : Nat.card {y : T.X 2 // ¬ T.Degenerate 2 y} = 2 := by
  classical
  have h : {y : T.X 2 | ¬ T.Degenerate 2 y} = (({mk 1 2, mk 2 1} : Finset (T.X 2)) : Set (T.X 2)) := by
    ext y
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact nd2 y
  have h2 : Nat.card {y : T.X 2 // ¬ T.Degenerate 2 y} = Set.ncard {y : T.X 2 | ¬ T.Degenerate 2 y} := rfl
  rw [h2, h, Set.ncard_coe_finset, Finset.card_eq_two]
  refine ⟨_, _, ?_, rfl⟩
  rw [Ne, mk_inj]; omega

/-! ### homology of the torus -/

theorem bd1 (y : T.X 1) (r : ℤ) : T.bd 0 (Finsupp.single y r) = 0 := by
  rw [bd_single, Finset.sum_range_succ, Finset.sum_range_one]
  have h : T.d 1 y = T.d 0 y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (Nat.le_zero.1 (T.d 1 y).1.2).trans (Nat.le_zero.1 (T.d 0 y).1.2).symm
    · exact (Nat.le_zero.1 (T.d 1 y).2.2).trans (Nat.le_zero.1 (T.d 0 y).2.2).symm
  rw [h, pow_zero, pow_one, ← add_smul]
  norm_num

theorem bd1_zero : T.bd 0 = 0 := Finsupp.lhom_ext fun y r => bd1 y r

theorem bd2 (y : T.X 2) (r : ℤ) : T.bd 1 (Finsupp.single y r) =
    Finsupp.single (T.d 0 y) r - Finsupp.single (T.d 1 y) r + Finsupp.single (T.d 2 y) r := by
  rw [bd_single, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  abel

theorem bd_s (r : ℤ) : T.bd 1 (Finsupp.single (mk 1 2) r) =
    Finsupp.single (mk 0 1) r - Finsupp.single (mk 1 1) r + Finsupp.single (mk 1 0) r := bd2 _ r

theorem bd_t (r : ℤ) : T.bd 1 (Finsupp.single (mk 2 1) r) =
    Finsupp.single (mk 1 0) r - Finsupp.single (mk 1 1) r + Finsupp.single (mk 0 1) r := bd2 _ r

theorem H0 : Nonempty (T.H 0 ≃ₗ[ℤ] ℤ) := by
  refine compute T (Finsupp.lapply (mk 0 0)) ?_ ?_ ?_
  · intro c hc
    have h : T.boundaries 0 ≤ ⊥ := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rw [bd1_zero, LinearMap.range_zero]
      · rintro _ ⟨y, hy, -⟩; exact hy.elim
    rw [(Submodule.mem_bot ℤ).1 (h hc), map_zero]
  · intro c _ hc
    have : c = 0 := by
      ext y
      have h : y = mk 0 0 := by
        have h1 := y.1.2
        have h2 := y.2.2
        rw [mk_eta y, mk_inj]; omega
      rw [h]; exact hc
    rw [this]; exact Submodule.zero_mem _
  · intro v
    exact ⟨Finsupp.single (mk 0 0) v, trivial, Finsupp.single_eq_same⟩

/-- the two winding numbers of an edge -/
noncomputable def wind : T.Chain 1 →ₗ[ℤ] ℤ × ℤ :=
  Finsupp.lsum ℤ fun y => LinearMap.toSpanSingleton ℤ (ℤ × ℤ) ((y.1.1 : ℤ), (y.2.1 : ℤ))

theorem wind_single (y : T.X 1) (r : ℤ) : wind (Finsupp.single y r) = (r * (y.1.1 : ℤ), r * (y.2.1 : ℤ)) := by
  unfold wind
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  rfl

theorem circle_cocycle (c : Circle 2) : ((Circle.d 0 c).1 : ℤ) - (Circle.d 1 c).1 + (Circle.d 2 c).1 = 0 := by
  have := c.2
  simp only [d_val]
  split_ifs <;> omega

theorem wind_bd (y : T.X 2) (r : ℤ) : wind (T.bd 1 (Finsupp.single y r)) = 0 := by
  rw [bd2, map_add, map_sub, wind_single, wind_single, wind_single]
  have h1 := circle_cocycle y.1
  have h2 := circle_cocycle y.2
  refine Prod.ext ?_ ?_
  · show r * ((Circle.d 0 y.1).1 : ℤ) - r * (Circle.d 1 y.1).1 + r * (Circle.d 2 y.1).1 = 0
    linear_combination r * h1
  · show r * ((Circle.d 0 y.2).1 : ℤ) - r * (Circle.d 1 y.2).1 + r * (Circle.d 2 y.2).1 = 0
    linear_combination r * h2

theorem H1 : Nonempty (T.H 1 ≃ₗ[ℤ] ℤ × ℤ) := by
  refine compute T wind ?_ ?_ ?_
  · have h : T.boundaries 1 ≤ LinearMap.ker wind := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rw [LinearMap.range_le_ker_iff]
        exact Finsupp.lhom_ext fun y r => wind_bd y r
      · rintro _ ⟨y, hy, rfl⟩
        have h1 := y.1.2
        have h2 := y.2.2
        rw [deg_iff] at hy
        obtain ⟨t, h3, h4, h5, h6⟩ := hy
        show wind _ = 0
        rw [wind_single, show y.1.1 = 0 by omega, show y.2.1 = 0 by omega]
        simp
    exact fun c hc => h hc
  · have key : ∀ c : T.Chain 1, c - Finsupp.single (mk 1 0) (wind c).1 - Finsupp.single (mk 0 1) (wind c).2 ∈
        T.boundaries 1 := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' h h' =>
        have := Submodule.add_mem _ h h'
        rw [map_add, Prod.fst_add, Prod.snd_add, Finsupp.single_add, Finsupp.single_add]
        convert this using 1
        abel
      | single y r =>
        rw [wind_single]
        by_cases hy : T.Degenerate 1 y
        · have h1 := y.1.2
          have h2 := y.2.2
          have hy' := (deg_iff y).1 hy
          obtain ⟨t, h3, h4, h5, h6⟩ := hy'
          rw [show y.1.1 = 0 by omega, show y.2.1 = 0 by omega]
          simp only [Nat.cast_zero, mul_zero, Finsupp.single_zero, sub_zero]
          exact Submodule.mem_sup_right (single_D T hy r)
        · rcases (nd1 y).1 hy with rfl | rfl | rfl
          · show Finsupp.single (mk 1 0) r - Finsupp.single (mk 1 0) (r * ((1 : ℕ) : ℤ)) -
              Finsupp.single (mk 0 1) (r * ((0 : ℕ) : ℤ)) ∈ T.boundaries 1
            rw [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Finsupp.single_zero, sub_self, sub_zero]
            exact Submodule.zero_mem _
          · show Finsupp.single (mk 0 1) r - Finsupp.single (mk 1 0) (r * ((0 : ℕ) : ℤ)) -
              Finsupp.single (mk 0 1) (r * ((1 : ℕ) : ℤ)) ∈ T.boundaries 1
            rw [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Finsupp.single_zero, sub_zero, sub_self]
            exact Submodule.zero_mem _
          · refine Submodule.mem_sup_left ⟨-Finsupp.single (mk 1 2) r, ?_⟩
            rw [map_neg, bd_s]
            simp only [mk, Nat.cast_one, mul_one]
            abel
    intro c _ hc
    have := key c
    rw [hc] at this
    simpa using this
  · intro v
    refine ⟨Finsupp.single (mk 1 0) v.1 + Finsupp.single (mk 0 1) v.2, ?_, ?_⟩
    · show T.bd 0 _ ∈ T.D 0
      rw [bd1_zero]; exact Submodule.zero_mem _
    · rw [map_add, wind_single, wind_single]
      simp [mk]

theorem H2 : Nonempty (T.H 2 ≃ₗ[ℤ] ℤ) := by
  classical
  have hs : ¬ T.Degenerate 2 (mk 1 2) := (nd2 _).2 (Or.inl rfl)
  have hne : (mk 2 1 : T.X 2) ≠ mk 1 2 := by rw [Ne, mk_inj]; omega
  refine compute T (Finsupp.lapply (mk 1 2)) ?_ ?_ ?_
  · have h : T.boundaries 2 ≤ T.D 2 := by
      refine sup_le ?_ le_rfl
      rintro _ ⟨c, rfl⟩
      refine bd_D T 2 ?_
      rw [mem_D_iff]
      exact fun y hy => absurd (deg_high 3 le_rfl y) hy
    exact fun c hc => (mem_D_iff T c).1 (h hc) _ hs
  · intro c hc h0
    refine Submodule.mem_sup_right ((mem_D_iff T c).2 fun y hy => ?_)
    have key : ∀ c : T.Chain 2, (T.bd 1 c) (mk 1 1) = -(c (mk 1 2) + c (mk 2 1)) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' h h' => rw [map_add, Finsupp.add_apply, h, h', Finsupp.add_apply, Finsupp.add_apply]; ring
      | single y r =>
        by_cases hy : T.Degenerate 2 y
        · have h1 : T.bd 1 (Finsupp.single y r) ∈ T.D 1 := bd_D T 1 (single_D T hy r)
          rw [(mem_D_iff T _).1 h1 _ ((nd1 _).2 (Or.inr (Or.inr rfl)))]
          have h2 := (mem_D_iff T _).1 (single_D T hy r)
          rw [h2 _ hs, h2 _ ((nd2 _).2 (Or.inr rfl))]
          simp
        · have e1 : (mk 0 1 : T.X 1) ≠ mk 1 1 := by rw [Ne, mk_inj]; omega
          have e2 : (mk 1 0 : T.X 1) ≠ mk 1 1 := by rw [Ne, mk_inj]; omega
          rcases (nd2 y).1 hy with rfl | rfl
          · rw [bd_s]
            simp [Finsupp.single_apply, e1, e2, hne.symm]
          · rw [bd_t]
            simp [Finsupp.single_apply, e1, e2, hne]
    have h1 : (T.bd 1 c) (mk 1 1) = 0 := (mem_D_iff T _).1 hc _ ((nd1 _).2 (Or.inr (Or.inr rfl)))
    rw [key] at h1
    have h0' : c (mk 1 2) = 0 := h0
    rcases (nd2 y).1 hy with rfl | rfl
    · exact h0'
    · linarith
  · intro v
    refine ⟨Finsupp.single (mk 1 2) v - Finsupp.single (mk 2 1) v, ?_, ?_⟩
    · show T.bd 1 _ ∈ T.D 1
      rw [map_sub, bd_s, bd_t]
      convert Submodule.zero_mem _ using 1
      abel
    · show (Finsupp.single (mk 1 2) v - Finsupp.single (mk 2 1) v : T.Chain 2) (mk 1 2) = v
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne, sub_zero]

theorem Hhigh (n : ℕ) (hn : 3 ≤ n) : Subsingleton (T.H n) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro c _
  refine Submodule.mem_sup_right (((mem_D_iff T c.1).2 fun y hy => absurd (deg_high n hn y) hy))

end OMA.P314980

open OMA.P314980 in
theorem OMA.solution : type_of% @OMA.S_mo_314980.main :=
  ⟨fun X n => ⟨bd_bd X n, fun c hc => bd_D X n hc, b_le_z X n, basis X n⟩,
    T, fun _ => Equiv.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, card0, card1, card2, deg_high, H0, H1, H2, Hhigh⟩
