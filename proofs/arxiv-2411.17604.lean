import OMAStatements.S_arxiv_2411_17604

namespace OMA.P_arxiv_2411_17604

open OMA.S_arxiv_2411_17604

/-- Exact division of a functional by an integer. -/
lemma exists_div {L : Type} [AddCommGroup L] (f : L →ₗ[ℤ] ℤ) {d : ℤ} (hd : d ≠ 0) (h : ∀ x, d ∣ f x) :
    ∃ b : L →ₗ[ℤ] ℤ, ∀ x, f x = d * b x := by
  choose b hb using h
  refine ⟨{ toFun := b, map_add' := ?_, map_smul' := ?_ }, hb⟩
  · intro x y
    refine mul_left_cancel₀ hd ?_
    rw [← hb, map_add, hb, hb]; ring
  · intro r x
    refine mul_left_cancel₀ hd ?_
    rw [← hb, map_smul, hb]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

theorem split_exists (N : ℕ) : ∀ (g : ℕ) (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (om : L →ₗ[ℤ] L →ₗ[ℤ] ℤ), (∀ x, om x x = 0) → Module.finrank ℤ L ≤ 2 * g →
    ∃ H : AddSubgroup L, H.index ∣ N ^ g ∧ ∀ x ∈ H, ∀ y ∈ H, (N : ℤ) ∣ om x y := by
  intro g
  induction g with
  | zero =>
    intro L _ _ _ om hom hr
    have h0 : Module.finrank ℤ L = 0 := by omega
    have : Subsingleton L := Module.finrank_zero_iff.1 h0
    refine ⟨⊤, by simp, fun x _ y _ => ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  | succ g ih =>
    intro L _ _ _ om hom hr
    by_cases hz : ∀ x y, om x y = 0
    · exact ⟨⊤, by simp, fun x _ y _ => by rw [hz]; exact dvd_zero _⟩
    push Not at hz
    have hal : ∀ x y, om y x = -om x y := by
      intro x y
      have h := hom (x + y)
      simp only [map_add, LinearMap.add_apply, hom] at h
      linarith
    have hex : ∃ d : ℕ, 0 < d ∧ ∃ v w, om v w = d := by
      obtain ⟨x, y, hxy⟩ := hz
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(om y x).toNat, by rw [hal x y]; omega, y, x, by rw [hal x y]; omega⟩
      · exact ⟨(om x y).toNat, by omega, x, y, by omega⟩
    classical
    obtain ⟨hd, v, w, hvw⟩ := Nat.find_spec hex
    have hmin : ∀ x y, 0 ≤ om x y → om x y < (Nat.find hex : ℤ) → om x y = 0 := by
      intro x y h1 h2
      by_contra h3
      exact Nat.find_min hex (m := (om x y).toNat) (by omega) ⟨by omega, x, y, by omega⟩
    generalize Nat.find hex = d at *
    have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
    have d1 : ∀ x, (d : ℤ) ∣ om v x := by
      intro x
      have e : om v (x - (om v x / d) • w) = om v x % d := by
        rw [map_sub, map_smul, hvw, smul_eq_mul, Int.emod_def]; ring
      have h := hmin v (x - (om v x / d) • w) (by rw [e]; exact Int.emod_nonneg _ hd0.ne') (by rw [e]; exact Int.emod_lt_of_pos _ hd0)
      rw [e] at h
      exact Int.dvd_of_emod_eq_zero h
    have d2 : ∀ x, (d : ℤ) ∣ om w x := by
      intro x
      have e : om (x - (om x w / d) • v) w = om x w % d := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hvw, smul_eq_mul, Int.emod_def]; ring
      have h := hmin (x - (om x w / d) • v) w (by rw [e]; exact Int.emod_nonneg _ hd0.ne') (by rw [e]; exact Int.emod_lt_of_pos _ hd0)
      rw [e] at h
      rw [hal x w]
      exact (dvd_neg).2 (Int.dvd_of_emod_eq_zero h)
    obtain ⟨b, hb⟩ := exists_div (om v) hd0.ne' d1
    obtain ⟨a, ha⟩ := exists_div (om w) hd0.ne' d2
    have hwv : om w v = -d := by rw [hal v w, hvw]
    have bw : b w = 1 := by
      have := hb w; rw [hvw] at this
      exact mul_left_cancel₀ hd0.ne' (by linarith)
    have bv : b v = 0 := by
      have := hb v; rw [hom] at this
      exact mul_left_cancel₀ hd0.ne' (by linarith)
    have aw : a w = 0 := by
      have := ha w; rw [hom] at this
      exact mul_left_cancel₀ hd0.ne' (by linarith)
    have av : a v = -1 := by
      have := ha v; rw [hwv] at this
      exact mul_left_cancel₀ hd0.ne' (by linarith)
    let P : Submodule ℤ L := LinearMap.ker a ⊓ LinearMap.ker b
    let pr0 : L →ₗ[ℤ] L := LinearMap.id + a.smulRight v - b.smulRight w
    have pr0_apply : ∀ x, pr0 x = x + a x • v - b x • w := fun x => rfl
    have hpr : ∀ x, pr0 x ∈ P := by
      intro x
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker, pr0_apply, map_sub, map_add, map_smul, map_smul, av, aw]; simp
      · rw [LinearMap.mem_ker, pr0_apply, map_sub, map_add, map_smul, map_smul, bv, bw]; simp
    let pr : L →ₗ[ℤ] P := pr0.codRestrict P hpr
    have pr_apply : ∀ x, ((pr x : P) : L) = x + a x • v - b x • w := fun x => rfl
    have hPa : ∀ p : P, a p = 0 := fun p => (Submodule.mem_inf.1 p.2).1
    have hPb : ∀ p : P, b p = 0 := fun p => (Submodule.mem_inf.1 p.2).2
    have hrk : Module.finrank ℤ P ≤ 2 * g := by
      let j : (P × (ℤ × ℤ)) →ₗ[ℤ] L :=
        P.subtype.coprod ((LinearMap.toSpanSingleton ℤ L v).coprod (LinearMap.toSpanSingleton ℤ L w))
      have hj : ∀ p, j p = (p.1 : L) + (p.2.1 • v + p.2.2 • w) := fun p => rfl
      have hinj : Function.Injective j := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨p, m, n⟩ h
        rw [hj] at h
        simp only at h
        have h1 := congrArg a h
        have h2 := congrArg b h
        simp only [map_add, map_smul, hPa, hPb, av, aw, bv, bw, map_zero, smul_eq_mul] at h1 h2
        have h3 : m = 0 := by linarith
        have h4 : n = 0 := by linarith
        subst h3 h4
        simp only [zero_smul, add_zero] at h
        have h5 : p = 0 := Subtype.ext h
        rw [h5]; rfl
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1
      omega
    obtain ⟨H', hi, hs⟩ := ih P ((om.compl₁₂ P.subtype P.subtype)) (fun x => hom x) hrk
    let ph : L →+ ℤ × P := (b.toAddMonoidHom).prod pr.toAddMonoidHom
    have ph_apply : ∀ x, ph x = (b x, pr x) := fun x => rfl
    have hsurj : Function.Surjective ph := by
      rintro ⟨k, p⟩
      refine ⟨(p : L) + k • w, ?_⟩
      have e1 : b ((p : L) + k • w) = k := by rw [map_add, map_smul, hPb, bw]; simp
      have e2 : a ((p : L) + k • w) = 0 := by rw [map_add, map_smul, hPa, aw]; simp
      rw [ph_apply, e1]
      refine Prod.ext rfl (Subtype.ext ?_)
      change ((pr ((p : L) + k • w) : P) : L) = p
      rw [pr_apply, e1, e2]
      simp
    refine ⟨((AddSubgroup.zmultiples (N : ℤ)).prod H').comap ph, ?_, ?_⟩
    · rw [AddSubgroup.index_comap_of_surjective _ hsurj, AddSubgroup.index_prod, Int.index_zmultiples, Int.natAbs_natCast, pow_succ']
      exact Nat.mul_dvd_mul_left _ hi
    · intro x hx y hy
      obtain ⟨hx1, hx2⟩ := AddSubgroup.mem_prod.1 (AddSubgroup.mem_comap.1 hx)
      obtain ⟨hy1, hy2⟩ := AddSubgroup.mem_prod.1 (AddSubgroup.mem_comap.1 hy)
      have k1 : (N : ℤ) ∣ b x := Int.mem_zmultiples_iff.1 hx1
      have k2 : (N : ℤ) ∣ b y := Int.mem_zmultiples_iff.1 hy1
      have k3 : (N : ℤ) ∣ om (pr x : P) (pr y : P) := hs _ hx2 _ hy2
      have e : om x y = om (pr x : P) (pr y : P) + d * (b x * a y - a x * b y) := by
        rw [pr_apply, pr_apply]
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hom,
          hvw, hwv, hal v x, hal w x, ha, hb]
        ring
      rw [e]
      exact dvd_add k3 (Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_right k1 _) (Dvd.dvd.mul_left k2 _)) _)

/-- The standard symplectic form. -/
def std (g : ℕ) : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)))
    (fun x x' y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma std_apply (g : ℕ) (x y : Lat g) : std g x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := rfl

lemma std_mat (g : ℕ) : LinearMap.toMatrix₂ (Pi.basisFun ℤ (Fin g ⊕ Fin g)) (Pi.basisFun ℤ (Fin g ⊕ Fin g)) (std g)
    = (Matrix.J (Fin g) ℤ).transpose := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, std_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Pi.single_apply, Matrix.one_apply, Finset.sum_ite_eq, eq_comm]

theorem sharp (g N : ℕ) (H : AddSubgroup (Lat g)) (h : Splits (std g) N H) : N ^ g ∣ H.index := by
  by_cases h0 : H.index = 0
  · rw [h0]; exact dvd_zero _
  let b := Pi.basisFun ℤ (Fin g ⊕ Fin g)
  let S : Submodule ℤ (Lat g) := AddSubgroup.toIntSubmodule H
  have hmem : ∀ x : Lat g, H.index • x ∈ S := fun x => AddSubgroup.nsmul_index_mem H x
  let mu : Lat g →ₗ[ℤ] S := ((H.index : ℤ) • LinearMap.id).codRestrict S (fun x => by
    have := hmem x
    rw [← natCast_zsmul] at this
    exact this)
  have hmu : Function.Injective mu := by
    intro x y hxy
    have h1 : (H.index : ℤ) • x = (H.index : ℤ) • y := congrArg Subtype.val hxy
    funext i
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    exact mul_left_cancel₀ (by exact_mod_cast h0) h2
  have hr : Module.finrank ℤ S = Fintype.card (Fin g ⊕ Fin g) := by
    refine le_antisymm ?_ ?_
    · have := Submodule.finrank_le S
      rwa [Module.finrank_fintype_fun_eq_card] at this
    · have := LinearMap.finrank_le_finrank_of_injective hmu
      rwa [Module.finrank_fintype_fun_eq_card] at this
  let c : Module.Basis (Fin g ⊕ Fin g) ℤ S :=
    (Module.finBasisOfFinrankEq ℤ S hr).reindex (Fintype.equivFin (Fin g ⊕ Fin g)).symm
  have hidx : H.index = (b.det (fun i => (c i : Lat g))).natAbs := AddSubgroup.index_eq_natAbs_det b H c
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, A = LinearMap.toMatrix c b S.subtype := ⟨_, rfl⟩
  have hdet : b.det (fun i => (c i : Lat g)) = A.det := by
    rw [Module.Basis.det_apply, hA]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
    rfl
  have hcong := LinearMap.toMatrix₂_compl₁₂ b b c c (std g) S.subtype S.subtype
  rw [std_mat, ← hA] at hcong
  have hdiv : ∀ i j, ∃ k : ℤ, LinearMap.toMatrix₂ c c ((std g).compl₁₂ S.subtype S.subtype) i j = N * k := by
    intro i j
    rw [LinearMap.toMatrix₂_apply]
    exact h _ (c i).2 _ (c j).2
  choose C hC using hdiv
  have hCm : LinearMap.toMatrix₂ c c ((std g).compl₁₂ S.subtype S.subtype) = (N : ℤ) • Matrix.of C := by
    ext i j
    rw [hC]; rfl
  rw [hCm] at hcong
  have h3 := congrArg Matrix.det hcong
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at h3
  have hJ : (Matrix.J (Fin g) ℤ).det * (Matrix.J (Fin g) ℤ).det = 1 := Matrix.J_det_mul_J_det _ _
  have h4 : (Matrix.J (Fin g) ℤ).det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ hJ)
  have h5 := congrArg Int.natAbs h3
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h4, mul_one, Fintype.card_sum, Fintype.card_fin] at h5
  rw [hidx, hdet]
  refine (Nat.pow_dvd_pow_iff (two_ne_zero)).1 ⟨(Matrix.of C).det.natAbs, ?_⟩
  rw [pow_two A.det.natAbs, ← h5, ← pow_mul, mul_two]

end OMA.P_arxiv_2411_17604

open OMA.P_arxiv_2411_17604 OMA.S_arxiv_2411_17604

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17604.main := by
  intro g N hN
  refine ⟨fun om hom => ?_, std g, std_apply g, fun x => ?_, fun H h => sharp g N H h⟩
  · refine split_exists N g (Lat g) om hom ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [std_apply]
    exact Finset.sum_eq_zero fun i _ => by ring
