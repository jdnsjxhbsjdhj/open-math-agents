import OMAStatements.S_mo_365394

open OMA.S_mo_365394

namespace OMA.P_mo_365394

/-- Perfectness passes to surjective images. -/
lemma perfect_of_surj {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hA : commutator A = ⊤) : commutator B = ⊤ := by
  have h1 : (commutator A).map f = commutator B := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr hf]
  rw [← h1, hA, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf]

section SL2

variable {K : Type} [Field K]

def up (x : K) : G K := ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two_of]⟩
def lo (x : K) : G K := ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two_of]⟩
def dg (t : K) (ht : t ≠ 0) : G K := ⟨!![t, 0; 0, t⁻¹], by simp [Matrix.det_fin_two_of, ht]⟩
def w : G K := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

lemma coe_up (x : K) : (up x : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1] := rfl
lemma coe_lo (x : K) : (lo x : Matrix (Fin 2) (Fin 2) K) = !![1, 0; x, 1] := rfl
lemma coe_dg (t : K) (ht : t ≠ 0) : (dg t ht : Matrix (Fin 2) (Fin 2) K) = !![t, 0; 0, t⁻¹] :=
  rfl
lemma coe_w : ((w : G K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] := rfl

lemma up_mul (x y : K) : up x * up y = up (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_up, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma lo_mul (x y : K) : lo x * lo y = lo (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_lo, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma up_zero : up (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_up]

lemma lo_zero : lo (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_lo]

lemma up_inv (x : K) : (up x)⁻¹ = up (-x) := by
  rw [inv_eq_iff_mul_eq_one, up_mul, add_neg_cancel, up_zero]

lemma lo_inv (x : K) : (lo x)⁻¹ = lo (-x) := by
  rw [inv_eq_iff_mul_eq_one, lo_mul, add_neg_cancel, lo_zero]

lemma dg_up (t : K) (ht : t ≠ 0) (y : K) : dg t ht * up y = up (t ^ 2 * y) * dg t ht := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_up, coe_dg, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma dg_lo (t : K) (ht : t ≠ 0) (y : K) : dg t ht * lo y = lo (y / t ^ 2) * dg t ht := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_lo, coe_dg, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma up_mem (t : K) (ht : t ≠ 0) (ht2 : t ^ 2 ≠ 1) (x : K) : up x ∈ commutator (G K) := by
  have hne : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht2
  have key : dg t ht * up (x / (t ^ 2 - 1)) * (dg t ht)⁻¹ * (up (x / (t ^ 2 - 1)))⁻¹ =
      up x := by
    rw [dg_up, mul_assoc, mul_assoc, mul_inv_cancel_left, up_inv,
      up_mul]
    congr 1
    field_simp
    ring
  rw [← key, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (dg t ht)) (Subgroup.mem_top _)

lemma lo_mem (t : K) (ht : t ≠ 0) (ht2 : t ^ 2 ≠ 1) (x : K) : lo x ∈ commutator (G K) := by
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht2)
  have key : dg t ht * lo (x * t ^ 2 / (1 - t ^ 2)) * (dg t ht)⁻¹ *
      (lo (x * t ^ 2 / (1 - t ^ 2)))⁻¹ = lo x := by
    rw [dg_lo, mul_assoc, mul_assoc, mul_inv_cancel_left, lo_inv,
      lo_mul]
    congr 1
    field_simp
    ring
  rw [← key, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (dg t ht)) (Subgroup.mem_top _)

lemma decomp_c (M : G K) (p q : K) (hc : (M : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hp : p * (M : Matrix (Fin 2) (Fin 2) K) 1 0 = (M : Matrix (Fin 2) (Fin 2) K) 0 0 - 1)
    (hq : (M : Matrix (Fin 2) (Fin 2) K) 1 0 * q = (M : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) :
    M = up p * lo ((M : Matrix (Fin 2) (Fin 2) K) 1 0) * up q := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) K).det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet
  have h01 : (M : Matrix (Fin 2) (Fin 2) K) 0 1 =
      (1 + p * (M : Matrix (Fin 2) (Fin 2) K) 1 0) * q + p := by
    apply mul_left_cancel₀ hc
    linear_combination -hdet - (M : Matrix (Fin 2) (Fin 2) K) 0 0 * hq -
      (M : Matrix (Fin 2) (Fin 2) K) 1 1 * hp -
      (p * (M : Matrix (Fin 2) (Fin 2) K) 1 0 - (M : Matrix (Fin 2) (Fin 2) K) 0 0 + 1) * hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_up, coe_lo, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination -hp
    | linear_combination hp
    | linear_combination h01
    | linear_combination -h01
    | linear_combination -hq

lemma perfect_SL (t : K) (ht : t ≠ 0) (ht2 : t ^ 2 ≠ 1) : commutator (G K) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have gen : ∀ N : G K, (N : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 → N ∈ commutator (G K) := by
    intro N hN
    have hp : ((N : Matrix (Fin 2) (Fin 2) K) 0 0 - 1) / (N : Matrix (Fin 2) (Fin 2) K) 1 0 *
        (N : Matrix (Fin 2) (Fin 2) K) 1 0 = (N : Matrix (Fin 2) (Fin 2) K) 0 0 - 1 := by
      field_simp
    have hq : (N : Matrix (Fin 2) (Fin 2) K) 1 0 *
        (((N : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) / (N : Matrix (Fin 2) (Fin 2) K) 1 0) =
        (N : Matrix (Fin 2) (Fin 2) K) 1 1 - 1 := by
      field_simp
    rw [decomp_c N _ _ hN hp hq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (up_mem t ht ht2 _) (lo_mem t ht ht2 _))
      (up_mem t ht ht2 _)
  by_cases hc : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have hdet : (M : Matrix (Fin 2) (Fin 2) K).det = 1 := M.2
    rw [Matrix.det_fin_two, hc] at hdet
    have hd : (M : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
      intro h; rw [h] at hdet; simp at hdet
    have hN : ((M * lo 1 : G K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul, coe_lo, Matrix.mul_apply, Fin.sum_univ_two, hc]
        using hd
    have : M = (M * lo 1) * lo (-1) := by
      rw [mul_assoc, lo_mul, add_neg_cancel, lo_zero, mul_one]
    rw [this]
    exact Subgroup.mul_mem _ (gen _ hN) (lo_mem t ht ht2 _)
  · exact gen M hc

lemma sq_one_entries (h2 : (2 : K) ≠ 0) (g : G K) (hg : g * g = 1) :
    (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 = (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) K).det = 1 := g.2
  rw [Matrix.det_fin_two] at hdet
  have e : ∀ i j, ((g * g : G K) : Matrix (Fin 2) (Fin 2) K) i j =
      ((1 : G K) : Matrix (Fin 2) (Fin 2) K) i j := fun i j => by rw [hg]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  set a := (g : Matrix (Fin 2) (Fin 2) K) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) K) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) K) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) K) 1 1
  have htr : a + d ≠ 0 := by
    intro htr
    apply h2
    linear_combination -e00 - hdet + a * htr
  have hb : b = 0 := by
    have : b * (a + d) = 0 := by linear_combination e01
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h htr
  have hc : c = 0 := by
    have : c * (a + d) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h htr
  have h1 : a * a = 1 := by
    linear_combination e00 - c * hb
  have h3 : a * d = 1 := by linear_combination hdet + c * hb
  have had : a = d := by
    have : a * (a - d) = 0 := by linear_combination h1 - h3
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at h1; simp at h1
    · linear_combination h
  exact ⟨hb, hc, had⟩

lemma sq_one_central (h2 : (2 : K) ≠ 0) (g : G K) (hg : g * g = 1) :
    g ∈ Subgroup.center (G K) := by
  obtain ⟨hb, hc, had⟩ := sq_one_entries h2 g hg
  rw [Subgroup.mem_center_iff]
  intro h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, had] <;>
    ring

lemma ww_central (h2 : (2 : K) ≠ 0) : (w * w : G K) ∈ Subgroup.center (G K) := by
  apply sq_one_central h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_w, Matrix.mul_apply, Fin.sum_univ_two]

lemma ww_ne (h2 : (2 : K) ≠ 0) : (w * w : G K) ≠ 1 := by
  intro h
  have e1 : ((w * w : G K) : Matrix (Fin 2) (Fin 2) K) 0 0 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_w, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : ((1 : G K) : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 := by simp
  rw [h, e2] at e1
  apply h2
  linear_combination e1

lemma w_not_central (t : K) (ht : t ≠ 0) (ht2 : t ^ 2 ≠ 1) :
    (w : G K) ∉ Subgroup.center (G K) := by
  intro hw
  rw [Subgroup.mem_center_iff] at hw
  have h0 := hw (dg t ht)
  have e1 : ((dg t ht * w : G K) : Matrix (Fin 2) (Fin 2) K) 0 1 = t := by
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_w, coe_dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : ((w * dg t ht : G K) : Matrix (Fin 2) (Fin 2) K) 0 1 = t⁻¹ := by
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_w, coe_dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0, e2] at e1
  apply ht2
  have : t * t = 1 := by
    calc t * t = t * t⁻¹ := by rw [e1]
      _ = 1 := mul_inv_cancel₀ ht
  rw [sq]; exact this

end SL2

lemma sl2_part (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (t : K) (ht : t ≠ 0) (ht2 : t ^ 2 ≠ 1) :
    commutator (G K) = ⊤ ∧
      commutator (G K ⧸ Subgroup.center (G K)) = ⊤ ∧
      IsCentralExt (QuotientGroup.mk' (Subgroup.center (G K))) ∧
      Subgroup.center (G K) ≠ ⊥ ∧
      ¬ IsUniversalCentralExt (MonoidHom.id (G K ⧸ Subgroup.center (G K))) := by
  have hP := perfect_SL t ht ht2
  have hext : IsCentralExt (QuotientGroup.mk' (Subgroup.center (G K))) :=
    ⟨QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).le⟩
  refine ⟨hP, perfect_of_surj _ (QuotientGroup.mk'_surjective _) hP, hext, ?_, ?_⟩
  · intro hbot
    have := ww_central (K := K) h2
    rw [hbot, Subgroup.mem_bot] at this
    exact ww_ne h2 this
  · rintro ⟨-, huniv⟩
    obtain ⟨s, hs, -⟩ := huniv (G K) (QuotientGroup.mk' (Subgroup.center (G K))) hext
    have hq : QuotientGroup.mk' (Subgroup.center (G K)) (w : G K) *
        QuotientGroup.mk' (Subgroup.center (G K)) (w : G K) = 1 := by
      rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ww_central h2
    have hsq : s (QuotientGroup.mk' (Subgroup.center (G K)) (w : G K)) *
        s (QuotientGroup.mk' (Subgroup.center (G K)) (w : G K)) = 1 := by
      rw [← map_mul, hq, map_one]
    have hcen := sq_one_central h2 _ hsq
    have hsq' : QuotientGroup.mk' (Subgroup.center (G K))
        (s (QuotientGroup.mk' (Subgroup.center (G K)) (w : G K))) =
        QuotientGroup.mk' (Subgroup.center (G K)) (w : G K) :=
      DFunLike.congr_fun hs _
    have h1 : QuotientGroup.mk' (Subgroup.center (G K))
        (s (QuotientGroup.mk' (Subgroup.center (G K)) (w : G K))) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hcen
    have h3 : QuotientGroup.mk' (Subgroup.center (G K)) (w : G K) = 1 := hsq'.symm.trans h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h3
    exact w_not_central t ht ht2 h3



/-- The source of a universal central extension is perfect. -/
lemma perfect_source {E P : Type} [Group E] [Group P] (u : E →* P)
    (hu : IsUniversalCentralExt u) : commutator E = ⊤ := by
  obtain ⟨⟨hs, hk⟩, huniv⟩ := hu
  have hφ : IsCentralExt (u.comp (MonoidHom.fst E (Abelianization E))) := by
    refine ⟨fun p => ?_, fun x hx => ?_⟩
    · obtain ⟨e, rfl⟩ := hs p
      exact ⟨(e, 1), rfl⟩
    · have hx1 : u x.1 = 1 := hx
      have hc : x.1 ∈ Subgroup.center E := hk hx1
      rw [Subgroup.mem_center_iff] at hc ⊢
      intro g
      exact Prod.ext (hc g.1) (mul_comm _ _)
  obtain ⟨h, -, hh⟩ := huniv (E × Abelianization E) _ hφ
  have e1 : MonoidHom.prod (MonoidHom.id E) (1 : E →* Abelianization E) = h :=
    hh _ (by
      show (u.comp (MonoidHom.fst E (Abelianization E))).comp
        (MonoidHom.prod (MonoidHom.id E) 1) = u
      ext e; rfl)
  have e2 : MonoidHom.prod (MonoidHom.id E) (Abelianization.of : E →* Abelianization E) = h :=
    hh _ (by
      show (u.comp (MonoidHom.fst E (Abelianization E))).comp
        (MonoidHom.prod (MonoidHom.id E) Abelianization.of) = u
      ext e; rfl)
  rw [eq_top_iff]
  intro e _
  have h3 : (1 : Abelianization E) = Abelianization.of e :=
    congrArg (fun k : E →* E × Abelianization E => (k e).2) (e1.trans e2.symm)
  rw [← Abelianization.ker_of]
  exact MonoidHom.mem_ker.mpr h3.symm

/-- For x with central image, the commutator with x is central. -/
lemma comm_central {X E : Type} [Group X] [Group E] (ψ : X →* E)
    (hψ : ψ.ker ≤ Subgroup.center X) (x : X) (hx : ψ x ∈ Subgroup.center E) (y : X) :
    x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center X := by
  apply hψ
  rw [MonoidHom.mem_ker]
  simp only [map_mul, map_inv]
  rw [Subgroup.mem_center_iff] at hx
  rw [← hx (ψ y)]
  group

/-- Composite of a central extension of a perfect group with a central extension. -/
lemma comp_central {X E P : Type} [Group X] [Group E] [Group P] (u : E →* P) (ψ : X →* E)
    (hu : IsCentralExt u) (hψ : IsCentralExt ψ) (hE : commutator E = ⊤) :
    IsCentralExt (u.comp ψ) := by
  refine ⟨hu.1.comp hψ.1, fun x hx => ?_⟩
  have hx' : ψ x ∈ Subgroup.center E := hu.2 hx
  have hcc : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center X := comm_central ψ hψ.2 x hx'
  let f : X →* X :=
    { toFun := fun y => x * y * x⁻¹ * y⁻¹
      map_one' := by group
      map_mul' := by
        intro a b
        have hb := hcc b
        rw [Subgroup.mem_center_iff] at hb
        show x * (a * b) * x⁻¹ * (a * b)⁻¹ =
          (x * a * x⁻¹ * a⁻¹) * (x * b * x⁻¹ * b⁻¹)
        have key : x * (a * b) * x⁻¹ * (a * b)⁻¹ =
            x * a * x⁻¹ * (x * b * x⁻¹ * b⁻¹) * a⁻¹ := by group
        rw [key, hb (x * a * x⁻¹), hb (x * a * x⁻¹ * a⁻¹)]
        group }
  have hfv : ∀ y, f y = x * y * x⁻¹ * y⁻¹ := fun y => rfl
  have hcomm : commutator X ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
    have hc1 := hcc g₁
    rw [← hfv, Subgroup.mem_center_iff] at hc1
    rw [← hc1 (f g₂)]
    group
  have hf : ∀ y, f y = 1 := by
    intro y
    have hy : ψ y ∈ (commutator X).map ψ := by
      have h1 : (commutator X).map ψ = commutator E := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.mpr hψ.1]
      rw [h1, hE]; exact Subgroup.mem_top _
    obtain ⟨c, hc, hcy⟩ := hy
    have hk : c⁻¹ * y ∈ Subgroup.center X := hψ.2 (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hcy, inv_mul_cancel])
    have hfc : f c = 1 := MonoidHom.mem_ker.mp (hcomm hc)
    have hfk : f (c⁻¹ * y) = 1 := by
      rw [hfv]
      rw [Subgroup.mem_center_iff] at hk
      rw [hk x]
      group
    have : y = c * (c⁻¹ * y) := by group
    rw [this, map_mul, hfc, hfk, one_mul]
  rw [Subgroup.mem_center_iff]
  intro y
  have h3 : x * y * x⁻¹ * y⁻¹ = 1 := by rw [← hfv]; exact hf y
  have h2 : x * y = y * x := by
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h3, one_mul]
  exact h2.symm

/-- Uniqueness up to isomorphism. -/
lemma uniq {E E' P : Type} [Group E] [Group E'] [Group P] (u : E →* P) (u' : E' →* P)
    (hu : IsUniversalCentralExt u) (hu' : IsUniversalCentralExt u') :
    ∃! e : E →* E', u'.comp e = u ∧ Function.Bijective e := by
  obtain ⟨a, ha, hauniq⟩ := hu.2 E' u' hu'.1
  obtain ⟨b, hb, -⟩ := hu'.2 E u hu.1
  obtain ⟨k, -, hk⟩ := hu.2 E u hu.1
  obtain ⟨k', -, hk'⟩ := hu'.2 E' u' hu'.1
  have hba : b.comp a = MonoidHom.id E := by
    rw [hk (b.comp a) (by show u.comp (b.comp a) = u; rw [← MonoidHom.comp_assoc, hb, ha]),
      hk (MonoidHom.id E) (MonoidHom.comp_id u)]
  have hab : a.comp b = MonoidHom.id E' := by
    rw [hk' (a.comp b) (by show u'.comp (a.comp b) = u'; rw [← MonoidHom.comp_assoc, ha, hb]),
      hk' (MonoidHom.id E') (MonoidHom.comp_id u')]
  refine ⟨a, ⟨ha, ?_⟩, fun e he => hauniq e he.1⟩
  constructor
  · intro x y hxy
    have h0 := congrArg b hxy
    have h1 : b (a x) = x := DFunLike.congr_fun hba x
    have h2 : b (a y) = y := DFunLike.congr_fun hba y
    exact h1.symm.trans (h0.trans h2)
  · intro y
    exact ⟨b y, DFunLike.congr_fun hab y⟩


/-- Idempotence. -/
lemma idem {E P : Type} [Group E] [Group P] (u : E →* P) (hu : IsUniversalCentralExt u) :
    IsUniversalCentralExt (MonoidHom.id E) := by
  have hE := perfect_source u hu
  refine ⟨⟨fun e => ⟨e, rfl⟩, fun e he => ?_⟩, ?_⟩
  · have : e = 1 := MonoidHom.mem_ker.mp he
    rw [this]; exact Subgroup.one_mem _
  intro X _ ψ hψ
  have hc := comp_central u ψ hu.1 hψ hE
  obtain ⟨h, hh, huniq⟩ := hu.2 X (u.comp ψ) hc
  obtain ⟨k, -, hkuniq⟩ := hu.2 E u hu.1
  have hid : MonoidHom.id E = k := hkuniq _ (MonoidHom.comp_id u)
  have hψh : ψ.comp h = k := hkuniq _ (by
    show u.comp (ψ.comp h) = u
    rw [← MonoidHom.comp_assoc]; exact hh)
  refine ⟨h, hψh.trans hid.symm, fun h' hh' => ?_⟩
  apply huniq
  show (u.comp ψ).comp h' = u
  rw [MonoidHom.comp_assoc, hh']
  exact MonoidHom.comp_id u

end OMA.P_mo_365394

open OMA.P_mo_365394 in
theorem OMA.solution : type_of% @OMA.S_mo_365394.main := by
  refine ⟨fun E P _ _ u hu => ⟨perfect_source u hu, perfect_of_surj u hu.1.1 (perfect_source u hu)⟩,
    fun E P _ _ u hu => idem u hu, fun E E' P _ _ _ u u' hu hu' => uniq u u' hu hu', ?_⟩
  rintro K _ h2 ⟨t, ht, ht2⟩
  exact sl2_part K h2 t ht ht2
