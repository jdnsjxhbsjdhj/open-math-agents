import OMAStatements.S_mo_196060

open OMA.S_mo_196060

namespace OMA.P196060

theorem le_sq (b : ℤ) : b ≤ b ^ 2 := by
  rcases le_or_gt b 0 with h | h
  · nlinarith [sq_nonneg b]
  · nlinarith

theorem mem_sphere (N x y : ℤ) : (x, y) ∈ sphere N ↔ x ^ 2 + y ^ 2 = N := by
  simp only [sphere, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := le_sq x
    have h2 := le_sq (-x)
    have h3 := le_sq y
    have h4 := le_sq (-y)
    have h5 := sq_nonneg x
    have h6 := sq_nonneg y
    rw [neg_sq] at h2 h4
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, h⟩

theorem sphere25 : sphere 25 = {(5,0), (-5,0), (0,5), (0,-5), (3,4), (-4,3), (-3,-4), (4,-3),
    (3,-4), (4,3), (-3,4), (-4,-3)} := by
  ext ⟨x, y⟩
  rw [mem_sphere]
  constructor
  · intro h
    have hx : x ^ 2 ≤ 25 := by nlinarith [sq_nonneg y]
    have hy : y ^ 2 ≤ 25 := by nlinarith [sq_nonneg x]
    have hx1 : x ≤ 5 := by nlinarith
    have hx2 : -5 ≤ x := by nlinarith
    have hy1 : y ≤ 5 := by nlinarith
    have hy2 : -5 ≤ y := by nlinarith
    interval_cases x <;> interval_cases y <;> first | decide | (exfalso; revert h; decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem sphere1 : sphere 1 = {(1,0), (-1,0), (0,1), (0,-1)} := by
  ext ⟨x, y⟩
  rw [mem_sphere]
  constructor
  · intro h
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hx1 : x ≤ 1 := by nlinarith
    have hx2 : -1 ≤ x := by nlinarith
    have hy1 : y ≤ 1 := by nlinarith
    have hy2 : -1 ≤ y := by nlinarith
    interval_cases x <;> interval_cases y <;> first | decide | (exfalso; revert h; decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem card25 : (sphere 25).card = 12 := by
  rw [sphere25]
  decide

theorem card1 : (sphere 1).card = 4 := by
  rw [sphere1]
  decide

theorem sum25 (F : ℤ × ℤ → ℝ) : ∑ v ∈ sphere 25, F v =
    F (5,0) + F (-5,0) + F (0,5) + F (0,-5) + F (3,4) + F (-4,3) + F (-3,-4) + F (4,-3) +
    F (3,-4) + F (4,3) + F (-3,4) + F (-4,-3) := by
  have hval : (sphere 25).val = (([(5,0), (-5,0), (0,5), (0,-5), (3,4), (-4,3), (-3,-4), (4,-3),
      (3,-4), (4,3), (-3,4), (-4,-3)] : List (ℤ × ℤ)) : Multiset (ℤ × ℤ)) := by
    rw [sphere25]
    decide
  rw [Finset.sum_eq_multiset_sum, hval, Multiset.map_coe, Multiset.sum_coe]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem sum1 (F : ℤ × ℤ → ℝ) : ∑ v ∈ sphere 1, F v = F (1,0) + F (-1,0) + F (0,1) + F (0,-1) := by
  have hval : (sphere 1).val = (([(1,0), (-1,0), (0,1), (0,-1)] : List (ℤ × ℤ)) : Multiset (ℤ × ℤ)) := by
    rw [sphere1]
    decide
  rw [Finset.sum_eq_multiset_sum, hval, Multiset.map_coe, Multiset.sum_coe]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem rot (ρ : GaussianInt → ℝ) (hU : ∀ n : GaussianInt, ρ ((⟨0, 1⟩ : GaussianInt) * n) = ρ n)
    (x y : ℤ) : ρ ⟨-y, x⟩ = ρ ⟨x, y⟩ := by
  have h := hU ⟨x, y⟩
  have e : ((⟨0, 1⟩ : GaussianInt) * ⟨x, y⟩) = ⟨-y, x⟩ := by
    ext <;> simp
  rw [e] at h
  exact h

theorem prime5 (q : GaussianInt) (h : (Zsqrtd.norm q).natAbs = 5) : Prime q := by
  have hirr : Irreducible q := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun x y hxy => ?_⟩
    · have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
      omega
    · have h1 : (Zsqrtd.norm x).natAbs * (Zsqrtd.norm y).natAbs = 5 := by
        rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hxy, h]
      have h2 : (Zsqrtd.norm x).natAbs ∣ 5 := Dvd.intro _ h1
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h2 with h3 | h3
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h3)
      · right
        rw [h3] at h1
        exact Zsqrtd.norm_eq_one_iff.mp (by omega)
  first
  | exact hirr.prime
  | exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  | exact irreducible_iff_prime.mp hirr

theorem vals (ρ : GaussianInt → ℝ) (h : IsHecke ρ) :
    ρ ⟨5, 0⟩ = ρ ⟨2, 1⟩ * ρ ⟨2, -1⟩ ∧ ρ ⟨3, 4⟩ = ρ ⟨2, 1⟩ ^ 2 - 1 ∧
      ρ ⟨3, -4⟩ = ρ ⟨2, -1⟩ ^ 2 - 1 := by
  obtain ⟨h1, hU, hM, hP⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have hc : IsCoprime (⟨2, 1⟩ : GaussianInt) ⟨2, -1⟩ := ⟨⟨1, -1⟩, ⟨-1, 0⟩, by decide⟩
    have e : ((⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩) = ⟨5, 0⟩ := by decide
    rw [← e]
    exact hM _ _ hc
  · have e : ((⟨2, 1⟩ : GaussianInt) ^ 2) = ⟨3, 4⟩ := by rw [sq]; decide
    rw [← e]
    exact hP _ (prime5 _ (by decide))
  · have e : ((⟨2, -1⟩ : GaussianInt) ^ 2) = ⟨3, -4⟩ := by rw [sq]; decide
    rw [← e]
    exact hP _ (prime5 _ (by decide))

theorem var1 (ρ : GaussianInt → ℝ) (h : IsHecke ρ) : variance ρ 1 = 0 := by
  obtain ⟨h1, hU, hM, hP⟩ := h
  have r := rot ρ hU
  have a1 := r 1 0
  rw [neg_zero] at a1
  have a2 := r 0 1
  have a3 := r (-1) 0
  rw [neg_zero] at a3
  unfold variance mean
  rw [card1, sum1, sum1]
  dsimp only
  rw [a3, a2, a1]
  simp only [Nat.cast_ofNat]
  ring

theorem var25 (ρ : GaussianInt → ℝ) (h : IsHecke ρ) :
    variance ρ 25 = ((ρ ⟨2, 1⟩ * ρ ⟨2, -1⟩ - ρ ⟨2, 1⟩ ^ 2 + 1) ^ 2 +
      (ρ ⟨2, 1⟩ * ρ ⟨2, -1⟩ - ρ ⟨2, -1⟩ ^ 2 + 1) ^ 2 + (ρ ⟨2, 1⟩ ^ 2 - ρ ⟨2, -1⟩ ^ 2) ^ 2) / 9 := by
  obtain ⟨v5, v34, v3m4⟩ := vals ρ h
  obtain ⟨h1, hU, hM, hP⟩ := h
  have r := rot ρ hU
  have a1 := r 5 0
  rw [neg_zero] at a1
  have a2 := r 0 5
  have a3 := r (-5) 0
  rw [neg_zero] at a3
  have b1 := r 3 4
  have b2 := r (-4) 3
  have b3 := r (-3) (-4)
  rw [neg_neg] at b3
  have c1 := r 3 (-4)
  rw [neg_neg] at c1
  have c2 := r 4 3
  have c3 := r (-3) 4
  unfold variance mean
  rw [card25, sum25, sum25]
  dsimp only
  rw [a3, a2, a1, b3, b2, b1, c3, c2, c1, v5, v34, v3m4]
  simp only [Nat.cast_ofNat]
  ring

end OMA.P196060

theorem OMA.solution : type_of% @OMA.S_mo_196060.main := by
  refine ⟨?_, ?_⟩
  · intro N n
    rw [OMA.P196060.mem_sphere, Zsqrtd.norm_def]
    constructor <;> intro h <;> linarith
  · intro ρ h
    have hv := OMA.P196060.var25 ρ h
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ρ ⟨2, 1⟩ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ρ ⟨2, -1⟩ := ⟨_, rfl⟩
    rw [← ha, ← hb] at hv
    rw [← ha, ← hb]
    refine ⟨OMA.P196060.var1 ρ h, hv, ?_, ?_⟩
    · rw [hv]
      constructor
      · intro h0
        have s1 := sq_nonneg (a * b - a ^ 2 + 1)
        have s2 := sq_nonneg (a * b - b ^ 2 + 1)
        have s3 := sq_nonneg (a ^ 2 - b ^ 2)
        have h1 : (a * b - a ^ 2 + 1) ^ 2 = 0 := by linarith
        have h3 : (a ^ 2 - b ^ 2) ^ 2 = 0 := by linarith
        have e1 : a * b - a ^ 2 + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
        have e3 : a ^ 2 - b ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
        have h4 : (a - b) * (a + b) = 0 := by linarith
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exfalso
          have h6 : a = b := sub_eq_zero.mp h5
          rw [h6] at e1
          linarith
        · have h6 : b = -a := by linarith
          rw [h6] at e1
          exact ⟨h5, by linarith⟩
      · rintro ⟨h5, h6⟩
        have h7 : b = -a := by linarith
        have e1 : a * b - a ^ 2 + 1 = 0 := by rw [h7]; linarith
        have e2 : a * b - b ^ 2 + 1 = 0 := by rw [h7]; linarith
        have e3 : a ^ 2 - b ^ 2 = 0 := by rw [h7]; ring
        rw [e1, e2, e3]
        norm_num
    · intro hab
      rw [hv, hab]
      ring
