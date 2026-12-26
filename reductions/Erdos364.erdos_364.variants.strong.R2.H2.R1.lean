import OMAReductions.R_Erdos364_erdos_364_variants_strong_R2

/-!
Let the larger two factors be v²s and z²t with s and t squarefree.
Removing (vz)² from the cubic gives q² = Xst. The two integers stz and
stv then approximate q√s and q√t from above. The squarefree parts divide
products of gaps, so both radicands and both errors multiplied by q are
polynomially bounded in the span.

The first step is proved below. The second asks for uniformity as the
two radicands vary. A separate bound for each fixed pair would not suffice.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R2_H2_R1

/-- The squarefree part of a factor divides the product of its two
distances to the other factors. -/
def H1 : Prop :=
  ∀ x y z s u Y : ℕ, 0 < u → Squarefree s → u ^ 2 * s = x →
    Y ^ 2 = x * y * z → s ∣ Nat.dist x y * Nat.dist x z

/-- A uniform simultaneous approximation bound for distinct squarefree
radicands. Both rational approximations from above have error at most N/q². -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ N s t q p r : ℕ,
    1 < s → 1 < t → s ≤ N → t ≤ N → Squarefree s → Squarefree t → s ≠ t →
    0 < q →
    (q : ℝ) * (p - q * Real.sqrt s) ∈ Set.Icc (0 : ℝ) N →
    (q : ℝ) * (r - q * Real.sqrt t) ∈ Set.Icc (0 : ℝ) N →
    q ≤ N ^ k

private theorem strip_square {u Y m : ℕ} (hu : 0 < u) (he : Y ^ 2 = u ^ 2 * m) :
    ∃ q : ℕ, q ^ 2 = m := by
  have hd : u ∣ Y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨m, he⟩
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hu.ne') ?_⟩
  rw [← mul_pow, ← hq, he]

theorem squarefree_part_dvd_distances : H1 := by
  intro x y z s u Y hu hs hux he
  have hx : s ∣ x := hux ▸ dvd_mul_left s (u ^ 2)
  obtain ⟨v, hv⟩ := strip_square hu (m := s * (y * z)) (Y := Y) (by
    rw [he, ← hux]
    ring)
  have hsv : s ∣ v := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨y * z, hv⟩
  have hyz : s ∣ y * z := by
    apply hs.dvd_of_squarefree_of_mul_dvd_mul_right
    rw [← hv, sq]
    exact mul_dvd_mul hsv hsv
  have hdist {a b : ℕ} (ha : s ∣ a) (hb : s ∣ b) : s ∣ Nat.dist a b :=
    dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)
  rw [← Nat.dist_mul_left]
  apply hdist (hx.mul_left _)
  rw [← Nat.dist_mul_right]
  exact hdist (hx.mul_right _) hyz

/-- Rationalize the error, using q ≤ p + q√s in the denominator. -/
private theorem approximation {s q p D N : ℕ} (hs : 1 < s)
    (he : p ^ 2 = q ^ 2 * s + D) (hD : D ≤ N) :
    (q : ℝ) * (p - q * Real.sqrt s) ∈ Set.Icc (0 : ℝ) N := by
  have hsq : (p : ℝ) ^ 2 = (q * Real.sqrt s) ^ 2 + D := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    exact_mod_cast he
  have hle : (q : ℝ) * Real.sqrt s ≤ p := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg p)
    rw [hsq]
    exact le_add_of_nonneg_right (Nat.cast_nonneg D)
  have hroot : (1 : ℝ) ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast hs.le)
  have hq : (q : ℝ) ≤ p + q * Real.sqrt s :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) hroot).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg p))
  refine ⟨mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hle), ?_⟩
  calc
    _ ≤ ((p : ℝ) + q * Real.sqrt s) * (p - q * Real.sqrt s) :=
      mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hle)
    _ = D := by nlinarith only [hsq]
    _ ≤ N := by exact_mod_cast hD

private theorem radicand_bound {X a b s v Y : ℕ} (hpart : H1)
    (ha : 0 < a) (hne : a ≠ b)
    (hv : 0 < v) (hs : Squarefree s) (he : v ^ 2 * s = X + a)
    (hY : Y ^ 2 = X * (X + a) * (X + b)) :
    s ≤ (max a b) ^ 2 := by
  have hd := hpart (X + a) X (X + b) s v Y hv hs he (by rw [hY, mul_comm X (X + a)])
  rw [Nat.dist_add_add_left, Nat.dist_eq_sub_of_le_right (by omega : X ≤ X + a),
    Nat.add_sub_cancel_left] at hd
  apply (Nat.le_of_dvd (Nat.mul_pos ha (Nat.dist_pos_of_ne hne)) hd).trans
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (by unfold Nat.dist; omega)

private theorem error_bound {s t a b : ℕ} (hs : s ≤ b ^ 2) (ht : t ≤ b ^ 2)
    (ha : a ≤ b) : s * (s * t) * a ≤ b ^ 7 := by
  calc
    _ ≤ b ^ 2 * (b ^ 2 * b ^ 2) * b :=
      Nat.mul_le_mul (Nat.mul_le_mul hs (Nat.mul_le_mul hs ht)) ha
    _ = b ^ 7 := by ring

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R2.H2 := by
  intro hpart happ
  obtain ⟨k, hk, happ⟩ := happ
  refine ⟨7 * k * 2, 1, by positivity, ?_⟩
  intro d X Y h w hd _ hX hh hhw _ _ _ hns hY
  let a := d * h
  let b := d * w
  have ha : 0 < a := Nat.mul_pos hd hh
  have hab : a < b := Nat.mul_lt_mul_of_pos_left hhw hd
  have hb := ha.trans hab
  change Y ^ 2 = X * (X + a) * (X + b) at hY
  obtain ⟨s, v, hs, hv, hvS, hsf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < X + a by omega)
  obtain ⟨t, z, ht, hz, hzT, htf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < X + b by omega)
  have hs1 : 1 < s := by
    by_contra! hle
    have he : s = 1 := by omega
    rw [he, mul_one] at hvS
    exact hns (.inr (.inl ⟨v, by rw [← hvS, sq]⟩))
  have ht1 : 1 < t := by
    by_contra! hle
    have he : t = 1 := by omega
    rw [he, mul_one] at hzT
    exact hns (.inr (.inr ⟨z, by rw [← hzT, sq]⟩))
  have hsB : s ≤ b ^ 2 := by
    simpa only [max_eq_right hab.le] using radicand_bound hpart ha hab.ne hv hsf hvS hY
  have htB : t ≤ b ^ 2 := by
    have hY' : Y ^ 2 = X * (X + b) * (X + a) := by rw [hY, mul_right_comm]
    simpa only [max_eq_left hab.le] using radicand_bound hpart hb hab.ne' hz htf hzT hY'
  obtain ⟨q, hq⟩ := strip_square (Nat.mul_pos hv hz) (Y := Y) (m := X * (s * t)) (by
    rw [hY, ← hvS, ← hzT]
    ring)
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨u, hu⟩ := strip_square hs (Y := q) (m := X) (by rw [hq]; ring)
    exact hns (.inl ⟨u, by rw [← hu, sq]⟩)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by
    intro h
    have : 0 < q ^ 2 := hq.symm ▸ Nat.mul_pos hX (Nat.mul_pos hs ht)
    simp [h] at this)
  have hp : (s * t * z) ^ 2 = q ^ 2 * s + s * (s * t) * b := by
    rw [hq, mul_pow]
    calc
      _ = s * (s * t) * (z ^ 2 * t) := by ring
      _ = _ := by rw [hzT]; ring
  have hr : (s * t * v) ^ 2 = q ^ 2 * t + t * (t * s) * a := by
    rw [hq, mul_pow]
    calc
      _ = t * (t * s) * (v ^ 2 * s) := by ring
      _ = _ := by rw [hvS]; ring
  have h27 : b ^ 2 ≤ b ^ 7 := pow_le_pow_right₀ hb (by decide)
  have hqB := happ (b ^ 7) s t q (s * t * z) (s * t * v) hs1 ht1
    (hsB.trans h27) (htB.trans h27) hsf htf hst hqpos
    (approximation hs1 hp (error_bound hsB htB le_rfl))
    (approximation ht1 hr (error_bound htB hsB hab.le))
  calc
    X ≤ X * (s * t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs ht)
    _ = q ^ 2 := hq.symm
    _ ≤ ((b ^ 7) ^ k) ^ 2 := Nat.pow_le_pow_left hqB 2
    _ = 1 * (d * w) ^ (7 * k * 2) := by rw [one_mul, pow_mul, pow_mul]

end OMA.R_Erdos364_erdos_364_variants_strong_R2_H2_R1
