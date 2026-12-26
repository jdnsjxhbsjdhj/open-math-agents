import OMAStatements.S_mo_219015

open OMA.S_mo_219015

namespace OMA.P_mo_219015

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem conv_iff (c : ℤ → WittVector p k) :
    c ∈ Conv p k ↔ ∀ N : ℕ, {n : ℤ | ¬ (p : WittVector p k) ^ N ∣ c n}.Finite := Iff.rfl
theorem over_iff (c : ℤ → WittVector p k) : c ∈ Over p k ↔
    ∃ A C : ℕ, ∀ (N : ℕ) (n : ℤ), A * N + C ≤ n.natAbs → (p : WittVector p k) ^ N ∣ c n := Iff.rfl

theorem p_ne : (p : WittVector p k) ≠ 0 := (WittVector.irreducible p).ne_zero

theorem unit_int {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) : IsUnit (z : WittVector p k) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change constantCoeff (z : WittVector p k) ≠ 0
  rw [map_intCast]
  intro h
  exact hz ((CharP.intCast_eq_zero_iff k p z).1 h)

theorem sep {x : WittVector p k} (h : ∀ m : ℕ, ∃ t, m ≤ t ∧ (p : WittVector p k) ^ t ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (WittVector.irreducible p (k := k)).not_isUnit hx
  obtain ⟨t, ht, hd⟩ := h (n + 1)
  exact hn ((pow_dvd_pow _ ht).trans hd)

/-- Independent classes. -/
noncomputable def fam (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (j : ℕ) (n : ℤ) : WittVector p k :=
  if n = (p : ℤ) ^ (2 * (Nat.log p n.natAbs / 2)) ∧ (Nat.unpair (Nat.log p n.natAbs / 2)).1 = j
    then (p : WittVector p k) ^ (Nat.log p n.natAbs / 2) else 0

theorem fam_val (j t : ℕ) : fam p k j ((p : ℤ) ^ (2 * t)) =
    if (Nat.unpair t).1 = j then (p : WittVector p k) ^ t else 0 := by
  have h : Nat.log p ((p : ℤ) ^ (2 * t)).natAbs / 2 = t := by
    rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.log_pow hp.out.one_lt]; omega
  unfold fam
  rw [h]; simp

theorem fam_conv (j : ℕ) : fam p k j ∈ Conv p k := by
  rw [conv_iff]
  intro N
  refine ((Finset.range N).image fun t => (p : ℤ) ^ (2 * t)).finite_toSet.subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq, fam] at hn
  split_ifs at hn with h
  · simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨_, ?_, h.1.symm⟩
    by_contra hlt
    exact hn (pow_dvd_pow _ (not_lt.1 hlt))
  · exact absurd (dvd_zero _) hn

theorem indep : LinearIndependent (WittVector p k)
    fun j : ℕ => (Submodule.Quotient.mk ⟨fam p k j, fam_conv j⟩ : H1 p k (Conv p k)) := by
  rw [linearIndependent_iff']
  intro s a h i hi
  have h1 : (Submodule.Quotient.mk (∑ j ∈ s, a j • (⟨fam p k j, fam_conv j⟩ : Conv p k)) : H1 p k (Conv p k)) = 0 := by
    rw [← h]
    change Submodule.mkQ _ _ = _
    rw [map_sum]; rfl
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
  obtain ⟨c, -, hc⟩ := h1
  apply sep
  intro m
  refine ⟨Nat.pair i m, Nat.right_le_pair i m, ?_⟩
  have h2 := congrFun hc ((p : ℤ) ^ (2 * Nat.pair i m))
  have h3 : ((Conv p k).subtype (∑ j ∈ s, a j • (⟨fam p k j, fam_conv j⟩ : Conv p k)))
      ((p : ℤ) ^ (2 * Nat.pair i m)) = a i * (p : WittVector p k) ^ Nat.pair i m := by
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [fam_val]
    · intro b _ hb
      have : ¬ i = b := fun h => hb h.symm
      simp [fam_val, this]
    · intro h; exact absurd hi h
  rw [h3] at h2
  change (((p : ℤ) ^ (2 * Nat.pair i m) : ℤ) : WittVector p k) * c _ = _ at h2
  push_cast at h2
  have h4 : (p : WittVector p k) ^ Nat.pair i m * ((p : WittVector p k) ^ Nat.pair i m * c ((p : ℤ) ^ (2 * Nat.pair i m)))
      = (p : WittVector p k) ^ Nat.pair i m * a i := by
    rw [mul_comm _ (a i), ← h2, two_mul, pow_add]; ring
  exact ⟨_, (mul_left_cancel₀ (pow_ne_zero _ p_ne) h4).symm⟩

theorem sq_le (v : ℕ) : v ^ 2 ≤ 2 ^ v + 1 := by
  rcases Nat.lt_or_ge v 4 with h | h
  · interval_cases v <;> norm_num
  · have : v ^ 2 ≤ 2 ^ v := by
      induction v, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ 2]; nlinarith
    omega

theorem torsion (c : ℤ → WittVector p k) (hc : c ∈ Over p k) (h0 : c 0 = 0) :
    ∃ m : ℕ, ∃ c' ∈ Over p k, theta p k c' = (p : WittVector p k) ^ m • c := by
  obtain ⟨A₀, C, hA⟩ := (over_iff c).1 hc
  obtain ⟨A, hA1, hA⟩ : ∃ A, 1 ≤ A ∧ ∀ (N : ℕ) (n : ℤ), A * N + C ≤ n.natAbs → (p : WittVector p k) ^ N ∣ c n :=
    ⟨A₀ + 1, by omega, fun N n h => hA N n (by nlinarith)⟩
  let m := C + 1 + A ^ 2
  have key : ∀ n : ℤ, n ≠ 0 → ∃ y : WittVector p k, (n : WittVector p k) * y = (p : WittVector p k) ^ m * c n ∧
      ∀ N : ℕ, 2 * A * N ≤ n.natAbs → (p : WittVector p k) ^ N ∣ y := by
    intro n hn
    obtain ⟨v, u, hu, hnu⟩ : ∃ (v : ℕ) (u : ℤ), ¬ (p : ℤ) ∣ u ∧ n = (p : ℤ) ^ v * u := by
      have hfin : FiniteMultiplicity (p : ℤ) n :=
        Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.out.ne_one, hn⟩
      obtain ⟨u, h1, h2⟩ := hfin.exists_eq_pow_mul_and_not_dvd
      exact ⟨_, u, h2, h1⟩
    have hv : 2 ^ v ≤ n.natAbs := by
      have h1 : p ^ v ≤ n.natAbs := by
        apply Nat.le_of_dvd (Int.natAbs_pos.2 hn)
        rw [hnu, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact dvd_mul_right _ _
      exact (Nat.pow_le_pow_left hp.out.two_le v).trans h1
    have hdiv : ∀ N : ℕ, 2 * A * N ≤ n.natAbs → (p : WittVector p k) ^ (N + v) ∣ (p : WittVector p k) ^ m * c n := by
      intro N hN
      rcases Nat.le_total (N + v) m with h | h
      · exact Dvd.dvd.mul_right (pow_dvd_pow _ h) _
      · obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le h
        rw [hM, pow_add]
        apply mul_dvd_mul_left
        apply hA
        have h1 := sq_le v
        have h2 : A * (N + v) = A * m + A * M := by rw [hM, mul_add]
        have h3 : m ≤ A * m := Nat.le_mul_of_pos_left m hA1
        have h4 : 2 * (A * v) ≤ v ^ 2 + A ^ 2 := by nlinarith [sq_nonneg ((A : ℤ) - v), two_mul_le_add_sq A v]
        have h5 : A * (N + v) = A * N + A * v := mul_add _ _ _
        have h6 : 2 * A * N = 2 * (A * N) := by ring
        have h7 : m = C + 1 + A ^ 2 := rfl
        omega
    obtain ⟨w, hw⟩ := (unit_int (k := k) hu)
    obtain ⟨z, hz⟩ := hdiv 0 (by omega)
    rw [zero_add] at hz
    have hn' : (n : WittVector p k) = (p : WittVector p k) ^ v * w := by rw [hnu, hw]; push_cast; ring
    refine ⟨(↑w⁻¹ : WittVector p k) * z, ?_, fun N hN => ?_⟩
    · rw [hn', hz, mul_assoc, Units.mul_inv_cancel_left]
    · have h1 := hdiv N hN
      rw [hz, add_comm, pow_add] at h1
      exact Dvd.dvd.mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ p_ne)).1 h1) _
  choose! y hy1 hy2 using key
  refine ⟨m, fun n => if n = 0 then 0 else y n, (over_iff _).2 ⟨2 * A, 0, fun N n h => ?_⟩, ?_⟩
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]; exact hy2 n hn N (by omega)
  · funext n
    change (n : WittVector p k) * (if n = 0 then 0 else y n) = (p : WittVector p k) ^ m * c n
    by_cases hn : n = 0
    · simp [hn, h0]
    · rw [if_neg hn, hy1 n hn]

theorem frob_dvd {N : ℕ} {x : WittVector p k} (h : (p : WittVector p k) ^ N ∣ x) :
    (p : WittVector p k) ^ N ∣ frobenius x := by
  obtain ⟨y, rfl⟩ := h
  rw [map_mul, map_pow, map_natCast]; exact dvd_mul_right _ _

/-- The semilinear map on functions. -/
noncomputable def F0 (c : ℤ → WittVector p k) (n : ℤ) : WittVector p k :=
  if (p : ℤ) ∣ n then frobenius (c (n / p)) else 0

theorem F0_div {c : ℤ → WittVector p k} {N : ℕ} {n : ℤ} (h : ¬ (p : WittVector p k) ^ N ∣ F0 c n) :
    ∃ m : ℤ, n = p * m ∧ ¬ (p : WittVector p k) ^ N ∣ c m := by
  unfold F0 at h
  split_ifs at h with hd
  · obtain ⟨m, rfl⟩ := hd
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [Int.mul_ediv_cancel_left _ hp0] at h
    exact ⟨m, rfl, fun h' => h (frob_dvd h')⟩
  · exact absurd (dvd_zero _) h

theorem F0_conv {c : ℤ → WittVector p k} (h : c ∈ Conv p k) : F0 c ∈ Conv p k := by
  rw [conv_iff] at h ⊢
  intro N
  refine ((h N).image fun m => (p : ℤ) * m).subset fun n hn => ?_
  obtain ⟨m, rfl, hm⟩ := F0_div hn
  exact ⟨m, hm, rfl⟩

theorem F0_over {c : ℤ → WittVector p k} (h : c ∈ Over p k) : F0 c ∈ Over p k := by
  rw [over_iff] at h ⊢
  obtain ⟨A, C, h⟩ := h
  refine ⟨p * A, p * C, fun N n hn => ?_⟩
  by_contra hd
  obtain ⟨m, rfl, hm⟩ := F0_div hd
  apply hm
  apply h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hp.out.pos

theorem Frob_eq (c : ℤ → WittVector p k) : Frob p k c = (p : WittVector p k) • F0 c := by
  funext n
  change (if (p : ℤ) ∣ n then (p : WittVector p k) * frobenius (c (n / p)) else 0) = (p : WittVector p k) * F0 c n
  unfold F0; split_ifs <;> simp

theorem Frob_theta (c : ℤ → WittVector p k) : Frob p k (theta p k c) = theta p k (F0 c) := by
  funext n
  change (if (p : ℤ) ∣ n then (p : WittVector p k) * frobenius (((n / p : ℤ) : WittVector p k) * c (n / p)) else 0)
    = (n : WittVector p k) * F0 c n
  unfold F0
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [Int.mul_ediv_cancel_left _ hp0, map_mul, map_intCast]; push_cast; ring
  · simp

theorem structure_H (S : Submodule (WittVector p k) (ℤ → WittVector p k)) (hS : ∀ c ∈ S, F0 c ∈ S) :
    ∃ (res : H1 p k S →ₗ[WittVector p k] WittVector p k)
      (Φ : H1 p k S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] H1 p k S),
      (∀ c : S, res (Submodule.Quotient.mk c) = c.1 0) ∧
      (∀ c c' : S, c'.1 = Frob p k c.1 → Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk c') ∧
      (∀ x, res (Φ x) = p * frobenius (res x)) := by
  have hF : ∀ c : S, (Frob p k).comp S.subtype c ∈ S := fun c => by
    change Frob p k c.1 ∈ S
    rw [Frob_eq]; exact S.smul_mem _ (hS _ c.2)
  let res : H1 p k S →ₗ[WittVector p k] WittVector p k :=
    Submodule.liftQ _ ((LinearMap.proj 0).comp S.subtype) (by
      rintro x ⟨c, -, hc⟩
      rw [LinearMap.mem_ker]
      have := congrFun hc 0
      change x.1 0 = 0
      change ((0 : ℤ) : WittVector p k) * c 0 = x.1 0 at this
      rw [← this]; simp)
  let Φ : H1 p k S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] H1 p k S :=
    Submodule.mapQ _ _ (((Frob p k).comp S.subtype).codRestrict S hF) (by
      rintro x ⟨c, hc, hx⟩
      refine ⟨F0 c, hS c hc, ?_⟩
      rw [← Frob_theta, hx]; rfl)
  refine ⟨res, Φ, fun c => rfl, fun c c' h => ?_, fun x => ?_⟩
  · change Submodule.Quotient.mk _ = _
    congr 1
    exact Subtype.ext h.symm
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Frob p k c.1 0 = p * frobenius (c.1 0)
    change (if (p : ℤ) ∣ 0 then (p : WittVector p k) * frobenius (c.1 (0 / p)) else 0) = _
    simp

theorem one_mem_over : (Pi.single 0 1 : ℤ → WittVector p k) ∈ Over p k := by
  refine (over_iff _).2 ⟨0, 1, fun N n h => ?_⟩
  have : n ≠ 0 := by rintro rfl; simp at h
  rw [Pi.single_eq_of_ne this]; exact dvd_zero _

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    -- crystalline cohomology of the multiplicative group has infinite rank, already modulo torsion
    (∃ f : ℕ → H1 p k (Conv p k), LinearIndependent (WittVector p k) f) ∧
    -- in both versions the residue is a map to the Dieudonne module W(k), with Frobenius p σ
    (∀ S : Submodule (WittVector p k) (ℤ → WittVector p k), S = Conv p k ∨ S = Over p k →
      ∃ (res : H1 p k S →ₗ[WittVector p k] WittVector p k)
        (Φ : H1 p k S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] H1 p k S),
        (∀ c : S, res (Submodule.Quotient.mk c) = c.1 0) ∧
        (∀ c c' : S, c'.1 = Frob p k c.1 → Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk c') ∧
        (∀ x, res (Φ x) = p * frobenius (res x)) ∧ Function.Surjective res ∧
        -- for overconvergent forms its kernel is torsion, so it is an isomorphism after inverting p
        (S = Over p k → ∀ x, res x = 0 → ∃ m : ℕ, (p : WittVector p k) ^ m • x = 0)) := by
  intro p _ k _ _ _
  refine ⟨⟨_, indep⟩, fun S hS => ?_⟩
  have hF : ∀ c ∈ S, F0 c ∈ S := by
    rcases hS with rfl | rfl
    · exact fun c hc => F0_conv hc
    · exact fun c hc => F0_over hc
  have h1 : (Pi.single 0 1 : ℤ → WittVector p k) ∈ S := by
    rcases hS with rfl | rfl
    · rw [conv_iff]
      intro N
      refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
      by_contra h
      apply hn
      rw [Pi.single_eq_of_ne h]; exact dvd_zero _
    · exact one_mem_over
  obtain ⟨res, Φ, a1, a2, a3⟩ := structure_H S hF
  refine ⟨res, Φ, a1, a2, a3, fun y => ⟨y • Submodule.Quotient.mk ⟨_, h1⟩, ?_⟩, ?_⟩
  · rw [map_smul, a1]; simp
  · rintro rfl x hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [a1] at hx
    obtain ⟨m, c', hc', h⟩ := torsion c.1 c.2 hx
    refine ⟨m, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨c', hc', h⟩

end OMA.P_mo_219015

theorem OMA.solution : type_of% @OMA.S_mo_219015.main := by
  exact OMA.P_mo_219015.main
