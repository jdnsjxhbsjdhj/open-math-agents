import OMAStatements.S_mo_433350
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_433350

lemma even_deg {n k : ℕ} {u : F} (hu : u ∈ fdeg n k) (hk : k % 2 = 0) : u.2 = 0 := by
  ext i
  by_contra h
  have := hu.2 i h
  omega

lemma odd_deg {n k : ℕ} {u : F} (hu : u ∈ fdeg n k) (hk : k % 2 = 1) : u.1 = 0 := by
  ext i
  by_contra h
  have := hu.1 i h
  omega

lemma fmul_ap (u v : F) : fmul u v = (u.1 * v.1, u.1 * v.2 + u.2 * v.1) := rfl
lemma fd_ap (n : ℕ) (c : ℚ) (u : F) : fd n c u = (c • (u.2 * X ^ (n + 1)), 0) := rfl

lemma mon1 (n i : ℕ) (r : ℚ) : ((monomial i r, 0) : F) ∈ fdeg n (2 * i) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_contra h
    apply hj
    exact coeff_monomial_of_ne r (by omega)
  · simp at hj

lemma mon2 (n i : ℕ) (r : ℚ) : ((0, monomial i r) : F) ∈ fdeg n (2 * i + (2 * n + 1)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp at hj
  · by_contra h
    apply hj
    exact coeff_monomial_of_ne r (by omega)

lemma coeff_mul_ne {p q : ℚ[X]} {m : ℕ} (h : (p * q).coeff m ≠ 0) :
    ∃ i j, i + j = m ∧ p.coeff i ≠ 0 ∧ q.coeff j ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, by simpa using hx, left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

def van (n k : ℕ) : Submodule ℚ F where
  carrier := {u | (∀ i, 2 * i = k → u.1.coeff i = 0) ∧ ∀ i, 2 * i + (2 * n + 1) = k → u.2.coeff i = 0}
  add_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun i hi => by simp [h1 i hi, h3 i hi], fun i hi => by simp [h2 i hi, h4 i hi]⟩
  zero_mem' := by constructor <;> intro i hi <;> simp
  smul_mem' := by
    rintro c u ⟨h1, h2⟩
    exact ⟨fun i hi => by simp [h1 i hi], fun i hi => by simp [h2 i hi]⟩

lemma indep (n : ℕ) : iSupIndep (fdeg n) := by
  intro k
  have h : (⨆ j, ⨆ (_ : j ≠ k), fdeg n j) ≤ van n k := by
    refine iSup_le fun j => iSup_le fun hj u hu => ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra h
      exact hj ((hu.1 i h).symm.trans hi)
    · by_contra h
      exact hj ((hu.2 i h).symm.trans hi)
  refine Disjoint.mono_right h ?_
  rw [Submodule.disjoint_def]
  intro u hu hv
  refine Prod.ext ?_ ?_
  · ext i
    by_contra h
    exact h (hv.1 i (hu.1 i h))
  · ext i
    by_contra h
    exact h (hv.2 i (hu.2 i h))

lemma span (n : ℕ) : ⨆ k, fdeg n k = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have h1 : ((a, 0) : F) ∈ ⨆ k, fdeg n k := by
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial i r => exact Submodule.mem_iSup_of_mem _ (mon1 n i r)
  have h2 : ((0, b) : F) ∈ ⨆ k, fdeg n k := by
    induction b using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial i r => exact Submodule.mem_iSup_of_mem _ (mon2 n i r)
  simpa using add_mem h1 h2

lemma mul_deg (n i j : ℕ) (u : F) (hu : u ∈ fdeg n i) (v : F) (hv : v ∈ fdeg n j) :
    fmul u v ∈ fdeg n (i + j) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := coeff_mul_ne hm
    have := hu.1 a ha
    have := hv.1 b hb
    omega
  · rw [fmul_ap] at hm
    by_cases h : (u.1 * v.2).coeff m = 0
    · have h' : (u.2 * v.1).coeff m ≠ 0 := fun h' => hm (by simp [h, h'])
      obtain ⟨a, b, hab, ha, hb⟩ := coeff_mul_ne h'
      have := hu.2 a ha
      have := hv.1 b hb
      omega
    · obtain ⟨a, b, hab, ha, hb⟩ := coeff_mul_ne h
      have := hu.1 a ha
      have := hv.2 b hb
      omega

lemma comm (n i j : ℕ) (u : F) (hu : u ∈ fdeg n i) (v : F) (hv : v ∈ fdeg n j) :
    fmul u v = (-1 : ℚ) ^ (i * j) • fmul v u := by
  rw [fmul_ap, fmul_ap]
  by_cases h : Even (i * j)
  · rw [h.neg_one_pow, one_smul]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rw [Nat.not_even_iff_odd, Nat.odd_mul] at h
    rw [odd_deg hu (Nat.odd_iff.1 h.1), odd_deg hv (Nat.odd_iff.1 h.2)]
    simp

lemma d_deg (n : ℕ) (c : ℚ) (i : ℕ) (u : F) (hu : u ∈ fdeg n i) : fd n c u ∈ fdeg n (i + 1) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have h : (u.2 * X ^ (n + 1)).coeff m ≠ 0 := fun h => hm (by simp [fd_ap, h])
    obtain ⟨a, b, hab, ha, hb⟩ := coeff_mul_ne h
    have := hu.2 a ha
    rw [coeff_X_pow] at hb
    have : b = n + 1 := by
      by_contra h
      simp [h] at hb
    omega
  · simp [fd_ap] at hm

lemma leibniz (n : ℕ) (c : ℚ) (i : ℕ) (u : F) (hu : u ∈ fdeg n i) (v : F) :
    fd n c (fmul u v) = fmul (fd n c u) v + (-1 : ℚ) ^ i • fmul u (fd n c v) := by
  simp only [fmul_ap, fd_ap]
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, even_deg hu (Nat.even_iff.1 h)]
    refine Prod.ext ?_ ?_ <;> simp [mul_assoc]
  · rw [h.neg_one_pow, odd_deg hu (Nat.odd_iff.1 h)]
    refine Prod.ext ?_ ?_ <;> simp [smul_eq_C_mul] <;> ring

lemma one_deg (n : ℕ) : ((1, 0) : F) ∈ fdeg n 0 := mon1 n 0 1

lemma one_mul' (u : F) : fmul (1, 0) u = u := by simp [fmul_ap]

lemma assoc (u v w : F) : fmul (fmul u v) w = fmul u (fmul v w) := by
  simp only [fmul_ap]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

lemma d_d (n : ℕ) (c : ℚ) (u : F) : fd n c (fd n c u) = 0 := by simp [fd_ap]

lemma cdga (n : ℕ) (c : ℚ) : IsCDGA (Sul n c) where
  indep := indep n
  span := span n
  mul_deg := mul_deg n
  one_deg := one_deg n
  one_mul := one_mul'
  assoc := assoc
  comm := comm n
  d_deg := d_deg n c
  d_d := d_d n c
  leibniz := leibniz n c

lemma mem_pos (n : ℕ) (p : ℚ[X]) :
    ((X * p, 0) : F) ∈ (⨆ k, fdeg n (k + 1) : Submodule ℚ F) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [mul_add] using add_mem hp hq
  | monomial i r =>
    rw [X_mul_monomial]
    exact Submodule.mem_iSup_of_mem (2 * i + 1) (mon1 n (i + 1) r)

lemma e2 (m : ℕ) (c : ℚ) (u : F) :
    fd (m + 1) c u = fmul (X * 1, 0) (X * (X ^ m * (c • u.2)), 0) := by
  simp only [fd_ap, fmul_ap]
  refine Prod.ext ?_ ?_ <;> simp [smul_eq_C_mul] <;> ring

lemma e3 (m : ℕ) (c : ℚ) (u : F) :
    fd (m + 2) c u = fmul (fmul (X * 1, 0) (X * 1, 0)) (X * (X ^ m * (c • u.2)), 0) := by
  simp only [fd_ap, fmul_ap]
  refine Prod.ext ?_ ?_ <;> simp [smul_eq_C_mul] <;> ring

lemma d2 (n : ℕ) (hn : 1 ≤ n) (c : ℚ) (u : F) : (Sul n c).d u ∈ pos2 (Sul n c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Submodule.subset_span ⟨_, mem_pos _ _, _, mem_pos _ _, e2 m c u⟩

lemma d3 (n : ℕ) (hn : 2 ≤ n) (c : ℚ) (u : F) : (Sul n c).d u ∈ pos3 (Sul n c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Submodule.subset_span
    ⟨_, mem_pos _ _, _, mem_pos _ _, _, mem_pos _ _, e3 m c u⟩

def Coh (k : ℕ) (S : DGA) : Prop := ∃ u ∈ S.deg k, S.d u = 0 ∧ ¬ ∃ v, S.d v = u

lemma coh_iff (k : ℕ) (S T : DGA) (h : QIso S T) : Coh k S ↔ Coh k T := by
  obtain ⟨f, -, -, hdeg, hd, hi, hs⟩ := h
  constructor
  · rintro ⟨u, hu, hu0, hn⟩
    exact ⟨f u, hdeg k u hu, by rw [← hd, hu0, map_zero], fun h => hn (hi k u hu hu0 h)⟩
  · rintro ⟨w, hw, hw0, hn⟩
    obtain ⟨u, hu, hu0, v, hv⟩ := hs k w hw hw0
    refine ⟨u, hu, hu0, ?_⟩
    rintro ⟨v', rfl⟩
    exact hn ⟨v + f v', by rw [map_add, ← hv, ← hd, sub_add_cancel]⟩

lemma coh_equiv (k : ℕ) (S T : DGA) (h : Equivalent S T) : Coh k S ↔ Coh k T := by
  induction h with
  | rel _ _ h => exact coh_iff k _ _ h
  | refl _ => exact Iff.rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

lemma coh0 (n : ℕ) : Coh (2 * (n + 1)) (Sul n 0) := by
  have h0 : ∀ v : F, fd n 0 v = 0 := fun v => by simp [fd_ap]
  refine ⟨((monomial (n + 1) 1, 0) : F), mon1 n (n + 1) 1, h0 _, ?_⟩
  rintro ⟨v, hv⟩
  have h1 : ((monomial (n + 1) 1, 0) : F) = 0 := hv.symm.trans (h0 v)
  have h2 := congrArg Prod.fst h1
  simp at h2

lemma ec (n : ℕ) (c : ℚ) (hc : c ≠ 0) (u : F) (hu : u ∈ fdeg n (2 * (n + 1))) :
    fd n c (0, C (c⁻¹ * u.1.coeff (n + 1))) = u := by
  rw [fd_ap]
  refine Prod.ext ?_ (even_deg hu (by omega)).symm
  ext i
  simp only [coeff_smul, coeff_C_mul, coeff_X_pow, smul_eq_mul]
  by_cases hi : i = n + 1
  · subst hi
    simp [hc]
  · have : u.1.coeff i = 0 := by
      by_contra h
      have := hu.1 i h
      omega
    simp [hi, this]

lemma cohc (n : ℕ) (c : ℚ) (hc : c ≠ 0) : ¬ Coh (2 * (n + 1)) (Sul n c) := by
  rintro ⟨u, hu, -, h⟩
  exact h ⟨_, ec n c hc u hu⟩

noncomputable def resc (r : ℚ) : F →ₗ[ℚ] F := LinearMap.prodMap LinearMap.id (r • LinearMap.id)

lemma resc_ap (r : ℚ) (u : F) : resc r u = (u.1, r • u.2) := rfl

lemma resc_deg (n k : ℕ) (r : ℚ) (u : F) (hu : u ∈ fdeg n k) : resc r u ∈ fdeg n k :=
  ⟨hu.1, fun i hi => hu.2 i fun h => hi (by simp [resc_ap, h])⟩

lemma resc_one (r : ℚ) : resc r (1, 0) = (1, 0) := by simp [resc_ap]

lemma resc_mul (r : ℚ) (u v : F) : resc r (fmul u v) = fmul (resc r u) (resc r v) := by
  simp [resc_ap, fmul_ap]

lemma resc_d (n : ℕ) (c c' : ℚ) (h : c' ≠ 0) (u : F) :
    resc (c / c') (fd n c u) = fd n c' (resc (c / c') u) := by
  simp only [resc_ap, fd_ap]
  refine Prod.ext ?_ (by simp)
  simp only [smul_mul_assoc, smul_smul]
  rw [mul_div_cancel₀ _ h]

lemma resc_resc (c c' : ℚ) (h : c ≠ 0) (h' : c' ≠ 0) (u : F) :
    resc (c / c') (resc (c' / c) u) = u := by
  simp only [resc_ap, smul_smul]
  rw [div_mul_div_cancel₀ h', div_self h, one_smul]

lemma inj (n : ℕ) (c c' : ℚ) (h : c ≠ 0) (h' : c' ≠ 0) (u w : F)
    (hw : fd n c' w = resc (c / c') u) : fd n c (resc (c' / c) w) = u := by
  rw [← resc_d n c' c h, hw, resc_resc c' c h' h]

lemma cocyc (n : ℕ) (c c' : ℚ) (h : c ≠ 0) (w : F)
    (hw : fd n c' w = 0) : fd n c (resc (c' / c) w) = 0 := by
  rw [← resc_d n c' c h, hw, map_zero]

lemma surj (n : ℕ) (c c' : ℚ) (h : c ≠ 0) (h' : c' ≠ 0) (w : F) :
    w - resc (c / c') (resc (c' / c) w) = fd n c' 0 := by
  rw [resc_resc c c' h h', sub_self, map_zero]

lemma qiso (n : ℕ) (c c' : ℚ) (h : c ≠ 0) (h' : c' ≠ 0) : QIso (Sul n c) (Sul n c') :=
  ⟨resc (c / c'), resc_one _, resc_mul _, fun k => resc_deg n k _, resc_d n c c' h',
    fun _ u _ _ ⟨w, hw⟩ => ⟨resc (c' / c) w, inj n c c' h h' u w hw⟩,
    fun k w hw hw0 => ⟨resc (c' / c) w, resc_deg n k _ w hw, cocyc n c c' h w hw0,
      (0 : F), surj n c c' h h' w⟩⟩

lemma pos_dvd (n : ℕ) (u : F) (hu : u ∈ (⨆ k, fdeg n (k + 1) : Submodule ℚ F)) : X ∣ u.1 := by
  have h : (⨆ k, fdeg n (k + 1) : Submodule ℚ F) ≤
      LinearMap.ker ((lcoeff ℚ 0).comp (LinearMap.fst ℚ ℚ[X] ℚ[X])) := by
    refine iSup_le fun k u hu => ?_
    change u.1.coeff 0 = 0
    by_contra h
    have := hu.1 0 h
    omega
  exact X_dvd_iff.2 (h hu)

lemma triple (n : ℕ) (u v t : F) (hu : u ∈ (⨆ k, fdeg n (k + 1) : Submodule ℚ F))
    (hv : v ∈ (⨆ k, fdeg n (k + 1) : Submodule ℚ F))
    (ht : t ∈ (⨆ k, fdeg n (k + 1) : Submodule ℚ F)) : (u.1 * v.1 * t.1).coeff 2 = 0 := by
  have : X ^ 3 ∣ u.1 * v.1 * t.1 := by
    have := mul_dvd_mul (mul_dvd_mul (pos_dvd n u hu) (pos_dvd n v hv)) (pos_dvd n t ht)
    convert this using 1
    ring
  exact X_pow_dvd_iff.1 this 2 (by norm_num)

lemma not3 (c : ℚ) (hc : c ≠ 0) : (Sul 1 c).d ((0, 1) : F) ∉ pos3 (Sul 1 c) := by
  intro h
  have hle : pos3 (Sul 1 c) ≤
      (LinearMap.ker ((lcoeff ℚ 2).comp (LinearMap.fst ℚ ℚ[X] ℚ[X])) : Submodule ℚ F) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨u, hu, v, hv, t, ht, rfl⟩
    exact triple 1 u v t hu hv ht
  have h2 : (c • ((1 : ℚ[X]) * X ^ (1 + 1))).coeff 2 = 0 := hle h
  simp at h2
  exact hc h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_433350.main := by
  refine ⟨OMA_Helpers.cdga,
    fun n hn c hc => ⟨OMA_Helpers.d3 n hn 0, OMA_Helpers.d3 n hn c, fun h => ?_⟩,
    fun n hn c => ⟨OMA_Helpers.d2 n hn c, fun c' h h' => OMA_Helpers.qiso n c c' h h'⟩,
    fun c hc => ⟨_, OMA_Helpers.not3 c hc⟩⟩
  exact OMA_Helpers.cohc n c hc ((OMA_Helpers.coh_equiv _ _ _ h).1 (OMA_Helpers.coh0 n))
