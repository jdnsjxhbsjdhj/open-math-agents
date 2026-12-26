import OMAStatements.S_mo_168645

open OMA.S_mo_168645 Matrix Filter Topology

namespace OMA.P_mo_168645

abbrev G := GL (Fin 2) ℤ_[2]
abbrev M := Matrix (Fin 2) (Fin 2) ℤ_[2]
noncomputable abbrev r (n : ℕ) := @PadicInt.toZModPow 2 _ n
noncomputable abbrev rm (n : ℕ) := (r n).mapMatrix (m := Fin 2)

lemma red_iff (n : ℕ) (a b : G) : redPow n a = redPow n b ↔ rm n a.val = rm n b.val :=
  Units.ext_iff

lemma lower {m n : ℕ} (hm : m ≤ n) {a b : G} (h : redPow n a = redPow n b) :
    redPow m a = redPow m b := by
  apply (red_iff m a b).2
  ext i j
  change r m (a.val i j) = r m (b.val i j)
  rw [← PadicInt.cast_toZModPow m n hm, ← PadicInt.cast_toZModPow m n hm]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n)) => ZMod.cast (A i j))
    ((red_iff n a b).1 h)

lemma scalar_zero (n : ℕ) : r n ((2 : ℤ_[2]) ^ n) = 0 := by
  simpa only [map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ n)

lemma diff_div (n : ℕ) (x y : ℤ_[2]) :
    r n x = r n y ↔ (2 : ℤ_[2]) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  rfl

lemma mat_diff (n : ℕ) {A B : M} (h : rm n A = rm n B) :
    ∃ X : M, A = B + (2 : ℤ_[2]) ^ n • X := by
  have hd i j := (diff_div n (A i j) (B i j)).1 (congrArg (fun F => F i j) h)
  choose X hX using hd
  refine ⟨X, ?_⟩
  ext i j
  exact (sub_eq_iff_eq_add'.mp (hX i j))

lemma map_smul_entry (n : ℕ) (c : ℤ_[2]) (X : M) :
    rm n (c • X) = r n c • rm n X := by
  ext i j
  exact map_mul (r n) _ _

lemma matrix_unit {A : M} (h : IsUnit (rm 1 A).det) : IsUnit A.det := by
  by_contra hu
  have hd : (2 : ℤ_[2]) ∣ A.det := by
    have hnorm := PadicInt.not_isUnit_iff.mp hu
    exact PadicInt.norm_lt_one_iff_dvd _ |>.mp hnorm
  have hz : r 1 A.det = 0 := by simpa using (diff_div 1 A.det 0).2 (by simpa using hd)
  have hh : IsUnit (r 1 A.det : ZMod 2) := (RingHom.map_det (r 1) A).symm ▸ h
  letI : Nontrivial (ZMod (2 ^ 1)) := (inferInstance : Nontrivial (ZMod 2))
  exact hh.ne_zero hz

lemma rm_near (n : ℕ) (X : M) : rm n (1 + (2 : ℤ_[2]) ^ n • X) = 1 := by
  rw [map_add, map_one, map_smul_entry, scalar_zero, zero_smul, add_zero]

lemma mk_near (n : ℕ) (hn : 1 ≤ n) (X : M) :
    ∃ a : G, a.val = 1 + (2 : ℤ_[2]) ^ n • X ∧ a ∈ Gamma 1 := by
  have hz : r 1 ((2 : ℤ_[2]) ^ n) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, map_mul, scalar_zero, zero_mul]
  have hm : rm 1 (1 + (2 : ℤ_[2]) ^ n • X) = 1 := by
    rw [map_add, map_one, map_smul_entry, hz, zero_smul, add_zero]
  let a : G := Matrix.GeneralLinearGroup.mk'' _ (matrix_unit (by rw [hm, det_one]; exact isUnit_one))
  refine ⟨a, rfl, ?_⟩
  change redPow 1 a = 1
  rw [← map_one (redPow 1), red_iff, Units.val_one, map_one]
  exact hm

lemma lift_one (H : Subgroup G) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ g ∈ Gamma 1, ∃ a ∈ H, redPow (m + 1) a = redPow (m + 1) g) :
    ∀ g ∈ Gamma 1, ∃ a ∈ H, redPow (m + 2) a = redPow (m + 2) g := by
  intro g hg
  obtain ⟨a, ha, har⟩ := h g hg
  let b := a⁻¹ * g
  have hb : redPow (m + 1) b = redPow (m + 1) 1 := by simp [b, har]
  obtain ⟨X, hX⟩ := mat_diff (m + 1) ((red_iff _ b 1).1 hb)
  obtain ⟨c, hc, hcG⟩ := mk_near m (by omega) X
  obtain ⟨d, hd, hdr⟩ := h c hcG
  obtain ⟨Y, hY⟩ := mat_diff (m + 1) ((red_iff _ d c).1 hdr)
  let t : ZMod (2 ^ (m + 2)) := r (m + 2) ((2 : ℤ_[2]) ^ m)
  have ht : t * t = 0 := by
    dsimp [t]
    rw [← map_mul, ← pow_add, show m + m = (m + 2) + (m - 2) by omega,
      pow_add (2 : ℤ_[2]) (m + 2) (m - 2), map_mul, scalar_zero, zero_mul]
  have hs : r (m + 2) ((2 : ℤ_[2]) ^ (m + 1)) = t * 2 := by
    rw [pow_succ (2 : ℤ_[2]) m, map_mul, map_ofNat]
  have hz : t * (t * 2) = 0 := by rw [← mul_assoc, ht, zero_mul]
  have hz' : (t * 2) * (t * 2) = 0 := by
    calc
      _ = 2 * (t * (t * 2)) := by ring
      _ = _ := by rw [hz, mul_zero]
  have hh : redPow (m + 2) (d ^ 2) = redPow (m + 2) b := by
    apply (red_iff _ _ _).2
    rw [Units.val_pow_eq_pow_val, map_pow, hY, hc, hX]
    simp only [Units.val_one, map_add, map_one, map_smul_entry, hs]
    simp only [show r (m + 2) ((2 : ℤ_[2]) ^ m) = t from rfl]
    simp only [pow_two, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, ht, hz, hz', show (t * 2) * t = 0 by rw [mul_comm, hz],
      zero_smul, add_zero, zero_add]
    have hx : (t * 2) • rm (m + 2) X = t • rm (m + 2) X + t • rm (m + 2) X := by
      rw [mul_two, add_smul]
    have hzero : (t * 2) • rm (m + 2) Y + (t * 2) • rm (m + 2) Y = 0 := by
      rw [← add_smul, ← mul_two, mul_assoc]
      have h4 : t * (2 * 2) = 0 := by
        dsimp [t]
        rw [← map_ofNat (r (m + 2)) 2, ← map_mul, ← map_mul, ← mul_assoc, ← pow_succ (2 : ℤ_[2]) m, ← pow_succ (2 : ℤ_[2]) (m + 1), scalar_zero]
      rw [h4, zero_smul]
    calc
      _ = 1 + (t • rm (m + 2) X + t • rm (m + 2) X) +
          ((t * 2) • rm (m + 2) Y + (t * 2) • rm (m + 2) Y) := by abel
      _ = _ := by rw [hzero, add_zero, hx]
  refine ⟨a * d ^ 2, H.mul_mem ha (H.pow_mem hd _), ?_⟩
  rw [map_mul, hh, ← map_mul, show a * b = g by simp [b]]

lemma norm_diff (n : ℕ) (x y : ℤ_[2]) :
    r n x = r n y ↔ dist x y ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  change r n x = r n y ↔ ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, diff_div]
  rfl

lemma seq_val {f : ℕ → G} {g : G} {N : ℕ}
    (hf : ∀ n, redPow (n + N) (f n) = redPow (n + N) g) :
    Tendsto (fun n => (f n).val) atTop (𝓝 g.val) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh := (red_iff k (f n) g).1 (lower (show k ≤ n + N by omega) (hf n))
  exact lt_of_le_of_lt ((norm_diff k _ _).1 (congrArg (fun A => A i j) hh)) hk

lemma lift_closed (H : Subgroup G) (hsub : H ≤ Gamma 1) (hclosed : IsClosed (H : Set G))
    (h : ∀ g ∈ Gamma 1, ∃ a ∈ H, redPow 3 a = redPow 3 g) : H = Gamma 1 := by
  have hall : ∀ n ≥ 3, ∀ g ∈ Gamma 1, ∃ a ∈ H, redPow n a = redPow n g := by
    refine Nat.le_induction h ?_
    intro n hn hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact lift_one H m (by omega) hi
  refine le_antisymm hsub (fun g hg => ?_)
  choose f hmem hf using fun n : ℕ => hall (n + 3) (by omega) g hg
  apply hclosed.mem_of_tendsto (f := f) (b := atTop) _ (Eventually.of_forall hmem)
  apply Units.isInducing_embedProduct.tendsto_nhds_iff.2
  exact (seq_val (N := 3) hf).prodMk_nhds (MulOpposite.continuous_op.tendsto _ |>.comp
    (seq_val (N := 3) (f := fun n => (f n)⁻¹) (g := g⁻¹) (fun n => by simp [hf n])))

lemma level_one_index : (Gamma 1).index = 6 := by
  have hsurj : Function.Surjective (redPow 1) := by
    intro g
    let A : M := fun i j => ((g.val i j).val : ℤ_[2])
    have ha : rm 1 A = g.val := by
      ext i j
      change r 1 ((g.val i j).val : ℤ_[2]) = g.val i j
      rw [map_natCast, ZMod.natCast_zmod_val]
    exact ⟨Matrix.GeneralLinearGroup.mk'' _ (matrix_unit (ha.symm ▸ Matrix.isUnits_det_units g)),
      Units.ext ha⟩
  rw [Gamma, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Nat.card_congr Subgroup.topEquiv.toEquiv]
  change Nat.card (GL (Fin 2) (ZMod 2)) = 6
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  decide

lemma fiber_closed {T : Type*} [TopologicalSpace T] {f : T → ℤ_[2]} (hf : Continuous f)
    (n : ℕ) (z : ZMod (2 ^ n)) : IsClosed {x | r n (f x) = z} := by
  letI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by decide)⟩
  have hz : r n (z.val : ℤ_[2]) = z := by rw [map_natCast, ZMod.natCast_zmod_val]
  have he : {x | r n (f x) = z} = f ⁻¹' Metric.closedBall (z.val : ℤ_[2]) (2 ^ (-(n : ℤ))) := by
    ext x
    change r n (f x) = z ↔ dist (f x) (z.val : ℤ_[2]) ≤ (2 : ℝ) ^ (-(n : ℤ))
    rw [← norm_diff, hz]
  rw [he]
  exact Metric.isClosed_closedBall.preimage hf

lemma gamma_closed : IsClosed (Gamma 1 : Set G) := by
  have he : (Gamma 1 : Set G) =
      ⋂ i : Fin 2, ⋂ j : Fin 2, {g : G | r 1 (g.val i j) = (1 : Matrix _ _ (ZMod 2)) i j} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    change redPow 1 g = 1 ↔ _
    rw [← (redPow 1).map_one, red_iff, Units.val_one, map_one]
    exact Matrix.ext_iff.symm
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => fiber_closed (by fun_prop) 1 _

noncomputable def D : G →* (ZMod 8)ˣ :=
  (Units.map (r 3).toMonoidHom).comp Matrix.GeneralLinearGroup.det

lemma Dval (g : G) : (D g).val = r 3 g.val.det := rfl

def signs : Subgroup (ZMod 8)ˣ where
  carrier := {x | x = 1 ∨ x = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

lemma sharp : ∃ K : Subgroup G, K < Gamma 1 ∧ IsClosed (K : Set G) ∧
    (∀ g ∈ Gamma 1, ∃ k ∈ K, redPow 2 k = redPow 2 g) := by
  let K := Gamma 1 ⊓ signs.comap D
  have hk (g : G) : g ∈ K ↔ g ∈ Gamma 1 ∧ ((D g).val = 1 ∨ (D g).val = -1) := by
    change (_ ∧ (D g = 1 ∨ D g = -1)) ↔ _
    rw [Units.ext_iff, Units.ext_iff]
    rfl
  obtain ⟨a, ha, haG⟩ := mk_near 2 (by decide) (diagonal ![1, 0])
  have ha4 : redPow 2 a = 1 := by
    rw [← map_one (redPow 2), red_iff, ha, rm_near, Units.val_one, map_one]
  have ha8 : (D a).val = 5 := by
    rw [Dval, ha, Matrix.det_fin_two]
    norm_num [Matrix.one_apply, Matrix.diagonal_apply, map_ofNat]
  refine ⟨K, lt_of_le_of_ne inf_le_left ?_, ?_, ?_⟩
  · intro he
    have hka : a ∈ K := he.symm ▸ haG
    have hd := (hk a).1 hka |>.2
    rw [ha8] at hd
    exact (by decide : ¬ ((5 : ZMod 8) = 1 ∨ (5 : ZMod 8) = -1)) hd
  · have he : (K : Set G) = (Gamma 1 : Set G) ∩
        ({g | r 3 g.val.det = 1} ∪ {g | r 3 g.val.det = -1}) := by
      ext g
      exact hk g
    rw [he]
    exact gamma_closed.inter ((fiber_closed (by fun_prop) 3 1).union
      (fiber_closed (by fun_prop) 3 (-1)))
  · intro g hg
    have hu : (D g).val * (D g).inv = 1 := (D g).val_inv
    have cases : ∀ x y : ZMod 8, x * y = 1 →
        (x = 1 ∨ x = -1) ∨ (5 * x = 1 ∨ 5 * x = -1) := by decide +kernel
    rcases cases _ _ hu with hx | hx
    · exact ⟨g, (hk g).2 ⟨hg, hx⟩, rfl⟩
    · refine ⟨a * g, (hk _).2 ⟨(Gamma 1).mul_mem haG hg, ?_⟩, ?_⟩
      · simpa only [map_mul, Units.val_mul, ha8] using hx
      · rw [map_mul, ha4, one_mul]

lemma det_sq (a : G) : r 3 (a ^ 2).val.det = 1 := by
  have hh : ∀ x y : ZMod 8, x * y = 1 → x ^ 2 = 1 := by decide +kernel
  rw [← Dval, map_pow, Units.val_pow_eq_pow_val]
  exact hh _ _ (D a).val_inv

lemma det_comm (a b : G) : r 3 (a * b * a⁻¹ * b⁻¹).val.det = 1 := by
  rw [← Dval, map_mul, map_mul, map_mul, map_inv, map_inv]
  simp [mul_right_comm (D a) (D b) (D a)⁻¹]

end OMA.P_mo_168645

open OMA.P_mo_168645

theorem OMA.solution : type_of% @OMA.S_mo_168645.main :=
  ⟨level_one_index, lift_closed, sharp, fun a _ => det_sq a, fun a _ b _ => det_comm a b⟩
