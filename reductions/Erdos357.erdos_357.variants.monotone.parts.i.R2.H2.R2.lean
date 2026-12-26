import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2

-- Reduction Erdos357.erdos_357.variants.monotone.parts.i.R2.H2.R2 of step Erdos357.erdos_357.variants.monotone.parts.i.R2.H2
-- Credit: @Genbox

/-!
For any fixed accuracy, localize to a long window in a strip about a line.
The possible slopes b/J form a finite mesh independent of the window length.

For H1 start with slope bound (b+1)/J. A point above the strip leaves a
suffix with slope below b/J, and a point below leaves such a prefix.
Monotonicity forces the chosen piece to have length at least L/J.
Descend on b. In particular D = J^(M*J) suffices.

H2 only needs one precision for each slope bound. The height constant C
may be much larger, since the window need not start near zero.
-/

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R2

open Finset

/-- Finite subdivision lemma. The vertical error is at most (M+1)L/J. -/
def H1 : Prop :=
  ∀ M J : ℕ, 1 ≤ J → ∃ D : ℕ, 1 ≤ D ∧
    ∀ K : ℕ, 1 ≤ K → ∀ f : ℕ → ℕ, Monotone f → f (D * K) ≤ M * (D * K) →
      ∃ s L b : ℕ, K ≤ L ∧ s + L ≤ D * K ∧ b ≤ M * J ∧ ∀ i < L,
        J * f (s + i) ≤ J * f s + b * i + (M + 1) * L ∧
        J * f s + b * i ≤ J * f (s + i) + (M + 1) * L

/-- Collision problem for strictly increasing sequences within L/Q of a progression. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ Q : ℕ, 1 ≤ Q ∧
    let J := (M + 1) * Q
    ∀ C : ℕ, ∃ B : ℕ, ∀ L ≥ B, ∀ a : Fin L → ℕ, StrictMono a →
      (∀ i, 1 ≤ a i ∧ a i ≤ C * L) →
      (∃ x b : ℕ, b ≤ M * J ∧ ∀ i : Fin L,
        J * a i ≤ J * x + b * i.val + (M + 1) * L ∧
        J * x + b * i.val ≤ J * a i + (M + 1) * L) →
      ∃ u v w z : Fin L, u ≤ v ∧ w ≤ z ∧ (u ≠ w ∨ v ≠ z) ∧
        (∑ i ∈ Icc u v, a i) = ∑ i ∈ Icc w z, a i

private lemma translate {k L s : ℕ} (e : Fin L → Fin k)
    (he : ∀ i, (e i).val = s + i.val) (a : Fin k → ℕ) (u v : Fin L) :
    (∑ i ∈ Icc u v, a (e i)) = ∑ i ∈ Icc (e u) (e v), a i := by
  refine sum_bij (fun i _ => e i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [mem_Icc, Fin.le_def, he] at hi ⊢
    omega
  · intro i _ j _ hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    rw [he, he] at h
    omega
  · intro j hj
    simp only [mem_Icc, Fin.le_def, he] at hj
    refine ⟨⟨j.val - s, by omega⟩, ?_, ?_⟩
    · simp only [mem_Icc, Fin.le_def]
      omega
    · apply Fin.ext
      rw [he]
      simp only
      omega

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2.H2 := by
  intro window collide M hM
  obtain ⟨Q, hQ, hc⟩ := collide (2 * M) (by omega)
  let J := (2 * M + 1) * Q
  obtain ⟨D, hD, hw⟩ := window (2 * M) J (by change 0 < (2 * M + 1) * Q; positivity)
  obtain ⟨B, hb⟩ := hc (2 * M * D)
  refine ⟨M * (D * (B + 1)), ?_⟩
  intro n hn k hk a ha bounds
  by_contra no
  have strict : StrictMono a := by
    intro i j hij
    refine lt_of_le_of_ne (ha hij.le) fun eq => no ?_
    exact ⟨i, i, j, j, le_rfl, le_rfl, Or.inl hij.ne, by simpa using eq⟩
  have large := Nat.lt_of_mul_lt_mul_left (hn.trans_lt hk)
  let K := (k - 1) / D
  have hK : B + 1 ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by
    rw [mul_comm]; omega)
  have cut : D * K ≤ k - 1 := Nat.mul_div_le _ _
  have top : k ≤ 2 * (D * K) := by
    have t : k - 1 < (K + 1) * D := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mp
      (show (k - 1) / D < K + 1 from Nat.lt_succ_self _)
    rw [add_mul, one_mul, mul_comm K] at t
    have := Nat.mul_le_mul_left D (show 1 ≤ K by omega)
    rw [mul_one] at this
    omega
  have height : n ≤ 2 * M * (D * K) :=
    hk.le.trans ((Nat.mul_le_mul_left M top).trans_eq (by ring))
  let p : ℕ → Fin k := fun i => ⟨min i (k - 1), by omega⟩
  have hp : Monotone p := fun _ _ h => min_le_min_right _ h
  obtain ⟨s, L, b, len, fit, slope, strip⟩ :=
    hw K (by omega) (a ∘ p) (ha.comp hp) ((bounds _).2.trans height)
  let e : Fin L → Fin k := fun i => p (s + i.val)
  have he (i : Fin L) : (e i).val = s + i.val := min_eq_left (by omega)
  have inc : StrictMono e := by
    intro i j hij
    rw [Fin.lt_def, he, he]
    exact Nat.add_lt_add_left hij s
  have cap : n ≤ 2 * M * D * L := by
    rw [mul_assoc (2 * M) D L]
    exact height.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D len))
  obtain ⟨u, v, w, z, uv, wz, diff, eq⟩ := hb L (by omega) (a ∘ e)
    (strict.comp inc) (fun i => ⟨(bounds _).1, (bounds _).2.trans cap⟩)
    ⟨a (p s), b, slope, fun i => strip i.val i.isLt⟩
  refine no ⟨e u, e v, e w, e z, inc.monotone uv, inc.monotone wz,
    diff.imp (fun h => inc.injective.ne h) (fun h => inc.injective.ne h), ?_⟩
  rw [← translate e he, ← translate e he]
  exact eq

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R2
