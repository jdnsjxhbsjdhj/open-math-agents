import OMAStatements.S_tcs500_7169_exact_euclidean_svp_in_bqp
import Mathlib

namespace OMA.S_tcs500_7169_exact_euclidean_svp_in_bqp

/-! ### Section 1: Euclidean Geometry on `ℤ^d` -/

lemma dot_comm {d : ℕ} (u v : Fin d → ℤ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl (fun j _ => mul_comm (u j) (v j))

lemma dot_add_left {d : ℕ} (u v w : Fin d → ℤ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp [add_mul])

lemma dot_add_right {d : ℕ} (u v w : Fin d → ℤ) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm, dot_comm w u]

lemma dot_sub_left {d : ℕ} (u v w : Fin d → ℤ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp [sub_mul])

lemma dot_sub_right {d : ℕ} (u v w : Fin d → ℤ) : dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm, dot_comm w u]

lemma dot_smul_left {d : ℕ} (c : ℤ) (u v : Fin d → ℤ) : dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp [mul_assoc])

lemma dot_smul_right {d : ℕ} (c : ℤ) (u v : Fin d → ℤ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma sqNorm_nonneg {d : ℕ} (u : Fin d → ℤ) : 0 ≤ sqNorm u := by
  unfold sqNorm dot
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (u j))

lemma sqNorm_eq_zero_iff {d : ℕ} (u : Fin d → ℤ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    have hle : u j * u j ≤ ∑ k : Fin d, u k * u k :=
      Finset.single_le_sum (f := fun k => u k * u k) (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ j)
    have h0 : u j * u j = 0 := le_antisymm (by rw [← h]; exact hle) (mul_self_nonneg (u j))
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    simp [sqNorm, dot]

lemma sqNorm_pos_of_ne_zero {d : ℕ} {u : Fin d → ℤ} (hu : u ≠ 0) : 0 < sqNorm u := by
  have hge := sqNorm_nonneg u
  have hne : sqNorm u ≠ 0 := fun h => hu ((sqNorm_eq_zero_iff u).mp h)
  omega

lemma sqNorm_sub_smul {d : ℕ} (u v : Fin d → ℤ) (q : ℤ) :
    sqNorm (v - q • u) = sqNorm v - 2 * q * dot u v + q ^ 2 * sqNorm u := by
  simp only [sqNorm, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  rw [dot_comm v u]
  ring

lemma sqNorm_lincomb {d : ℕ} (u v : Fin d → ℤ) (a b : ℤ) :
    sqNorm (a • u + b • v) = a ^ 2 * sqNorm u + 2 * a * b * dot u v + b ^ 2 * sqNorm v := by
  simp only [sqNorm, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [dot_comm v u]
  ring

lemma gramDet_swap {d : ℕ} (u v : Fin d → ℤ) : gramDet v u = gramDet u v := by
  unfold gramDet
  rw [dot_comm v u]
  ring

lemma gramDet_sub_smul {d : ℕ} (u v : Fin d → ℤ) (q : ℤ) :
    gramDet u (v - q • u) = gramDet u v := by
  unfold gramDet
  rw [sqNorm_sub_smul, dot_sub_right, dot_smul_right]
  change sqNorm u * (sqNorm v - 2 * q * dot u v + q ^ 2 * sqNorm u) -
    (dot u v - q * sqNorm u) ^ 2 = sqNorm u * sqNorm v - dot u v ^ 2
  ring

lemma linIndep2_swap {d : ℕ} {u v : Fin d → ℤ} (h : LinIndep2 u v) : LinIndep2 v u := by
  intro a b hab
  rw [add_comm] at hab
  exact (h b a hab).symm

lemma linIndep2_sub_smul {d : ℕ} {u v : Fin d → ℤ} (h : LinIndep2 u v) (q : ℤ) :
    LinIndep2 u (v - q • u) := by
  intro a b hab
  have h1 : (a - b * q) • u + b • v = 0 := by
    calc (a - b * q) • u + b • v = a • u + b • (v - q • u) := by
          ext j; simp; ring
      _ = 0 := hab
  obtain ⟨h2, hb⟩ := h (a - b * q) b h1
  subst hb
  exact ⟨by omega, rfl⟩

lemma linIndep2_left_ne_zero {d : ℕ} {u v : Fin d → ℤ} (h : LinIndep2 u v) : u ≠ 0 := by
  intro hu
  have := h 1 0 (by simp [hu])
  omega

lemma linIndep2_right_ne_zero {d : ℕ} {u v : Fin d → ℤ} (h : LinIndep2 u v) : v ≠ 0 :=
  linIndep2_left_ne_zero (linIndep2_swap h)

lemma lattice2_swap {d : ℕ} (u v : Fin d → ℤ) : Lattice2 v u = Lattice2 u v := by
  ext w
  simp only [Lattice2, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨b, a, add_comm _ _⟩

lemma lattice2_sub_smul {d : ℕ} (u v : Fin d → ℤ) (q : ℤ) :
    Lattice2 u (v - q • u) = Lattice2 u v := by
  ext w
  simp only [Lattice2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a - b * q, b, ?_⟩
    ext j; simp; ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b * q, b, ?_⟩
    ext j; simp; ring

/-! ### Section 2: Nearest-Integer Rounding & Lagrange–Gauss Reduction -/

lemma roundDiv_spec (a b : ℤ) (hb : 0 < b) : 2 * |a - roundDiv a b * b| ≤ b := by
  unfold roundDiv
  have h2b : 0 < 2 * b := by omega
  have hdiv : (2 * b) * ((2 * a + b) / (2 * b)) + (2 * a + b) % (2 * b) = 2 * a + b :=
    EuclideanDomain.div_add_mod (2 * a + b) (2 * b)
  have hr0 : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ (by omega)
  have hr1 : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have h2 : 2 * |a - (2 * a + b) / (2 * b) * b| = |2 * (a - (2 * a + b) / (2 * b) * b)| := by
    rw [abs_mul, abs_of_pos (show (0 : ℤ) < 2 by omega)]
  rw [h2, abs_le]
  have heq : 2 * (a - (2 * a + b) / (2 * b) * b) = (2 * a + b) % (2 * b) - b := by linarith
  constructor <;> linarith

lemma reduced_is_shortest {d : ℕ} {u v : Fin d → ℤ} (hli : LinIndep2 u v)
    (hle : sqNorm u ≤ sqNorm v) (hred : 2 * |dot u v| ≤ sqNorm u) :
    IsShortestVector2 u v u := by
  refine ⟨⟨1, 0, by simp⟩, linIndep2_left_ne_zero hli, ?_⟩
  intro w hw hne
  obtain ⟨a, b, rfl⟩ := hw
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by simp [h.1, h.2])
  rw [sqNorm_lincomb]
  have hdot : - (|a| * |b| * sqNorm u) ≤ 2 * a * b * dot u v := by
    have h1 : |2 * a * b * dot u v| = |a| * |b| * (2 * |dot u v|) := by
      have : 2 * a * b * dot u v = a * b * (2 * dot u v) := by ring
      rw [this, abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℤ) < 2 by omega)]
    have h2 : |a| * |b| * (2 * |dot u v|) ≤ |a| * |b| * sqNorm u :=
      mul_le_mul_of_nonneg_left hred (mul_nonneg (abs_nonneg a) (abs_nonneg b))
    linarith [neg_abs_le (2 * a * b * dot u v)]
  have hquad : 1 ≤ a ^ 2 - |a| * |b| + b ^ 2 := by
    have hsq : (|a| - |b|) ^ 2 ≥ 0 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    have hpos : 1 ≤ a ^ 2 + b ^ 2 := by
      rcases hab with ha | hb
      · have h1 : 1 ≤ |a| := Int.one_le_abs ha
        have : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
        nlinarith [sq_nonneg b]
      · have h1 : 1 ≤ |b| := Int.one_le_abs hb
        have : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
        nlinarith [sq_nonneg a]
    nlinarith
  have hu_pos : 0 < sqNorm u := sqNorm_pos_of_ne_zero (linIndep2_left_ne_zero hli)
  have hb2 : b ^ 2 * sqNorm u ≤ b ^ 2 * sqNorm v := mul_le_mul_of_nonneg_left hle (sq_nonneg b)
  nlinarith

lemma reduced_hermite_bound {d : ℕ} {u v : Fin d → ℤ}
    (hle : sqNorm u ≤ sqNorm v) (hred : 2 * |dot u v| ≤ sqNorm u) :
    3 * (sqNorm u) ^ 2 ≤ 4 * gramDet u v := by
  unfold gramDet
  have hu_nn : 0 ≤ sqNorm u := sqNorm_nonneg u
  have h1 : (sqNorm u) ^ 2 ≤ sqNorm u * sqNorm v := by nlinarith
  have h2 : 4 * (dot u v) ^ 2 ≤ (sqNorm u) ^ 2 := by
    have : (2 * |dot u v|) ^ 2 ≤ (sqNorm u) ^ 2 := by
      nlinarith [abs_nonneg (dot u v)]
    have hsq : (2 * |dot u v|) ^ 2 = 4 * (dot u v) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    linarith
  linarith

/-- Core invariant & logarithmic termination proof for `gaussLoop`:
once `0 < sqNorm a < sqNorm b` and `2 * |dot a b| ≤ sqNorm b`, every non-terminating
step halves the second squared norm (`2 * sqNorm a ≤ sqNorm b`), so `fuel` with
`sqNorm b < 2 ^ fuel` guarantees exact termination with a reduced basis. -/
lemma gaussLoop_spec {d : ℕ} :
    ∀ (fuel : ℕ) (a b : Fin d → ℤ),
      LinIndep2 a b →
      sqNorm a < sqNorm b →
      2 * |dot a b| ≤ sqNorm b →
      sqNorm b < (2 : ℤ) ^ fuel →
      let res := gaussLoop fuel a b
      Lattice2 res.1 res.2.1 = Lattice2 a b ∧
      gramDet res.1 res.2.1 = gramDet a b ∧
      LinIndep2 res.1 res.2.1 ∧
      sqNorm res.1 ≤ sqNorm res.2.1 ∧
      2 * |dot res.1 res.2.1| ≤ sqNorm res.1 ∧
      res.2.2 ≤ fuel
  | 0, a, b, hli, hlt, _, hpow => by
      have ha_pos : 0 < sqNorm a := sqNorm_pos_of_ne_zero (linIndep2_left_ne_zero hli)
      simp only [pow_zero] at hpow
      omega
  | fuel + 1, a, b, hli, hlt, hred_prev, hpow => by
      have ha_pos : 0 < sqNorm a := sqNorm_pos_of_ne_zero (linIndep2_left_ne_zero hli)
      have hnotle : ¬ sqNorm a ≤ 0 := by omega
      let q := roundDiv (dot a b) (sqNorm a)
      let b' := b - q • a
      have hdot_b' : dot a b' = dot a b - q * sqNorm a := by
        dsimp only [b']; rw [dot_sub_right, dot_smul_right]; rfl
      have hred_b' : 2 * |dot a b'| ≤ sqNorm a := by
        rw [hdot_b']; exact roundDiv_spec (dot a b) (sqNorm a) ha_pos
      have hli' : LinIndep2 a b' := linIndep2_sub_smul hli q
      have hlat' : Lattice2 a b' = Lattice2 a b := lattice2_sub_smul a b q
      have hdet' : gramDet a b' = gramDet a b := gramDet_sub_smul a b q
      unfold gaussLoop
      dsimp only
      rw [if_neg hnotle]
      change let res := if sqNorm b' < sqNorm a then
        let r := gaussLoop fuel b' a; (r.1, r.2.1, r.2.2 + 1) else (a, b', 1); _
      by_cases hcont : sqNorm b' < sqNorm a
      · rw [if_pos hcont]
        -- Since `sqNorm b' < sqNorm a`, we MUST have `|q| ≥ 2`, hence `2 * sqNorm a ≤ sqNorm b`!
        have hq_ge2 : 2 ≤ |q| := by
          by_contra hq_lt
          have hq_le1 : |q| ≤ 1 := by omega
          have hq_cases : q = 0 ∨ q = 1 ∨ q = -1 := by
            rw [abs_le] at hq_le1; omega
          have hsqb' : sqNorm b' = sqNorm b - 2 * q * dot a b + q ^ 2 * sqNorm a :=
            sqNorm_sub_smul a b q
          rcases hq_cases with hq0 | hq1 | hqm1
          · rw [hq0] at hsqb'; linarith
          · rw [hq1] at hsqb'
            have h1 : 2 * dot a b ≤ sqNorm b := by linarith [le_abs_self (dot a b)]
            linarith
          · rw [hqm1] at hsqb'
            have h1 : -(2 * dot a b) ≤ sqNorm b := by linarith [neg_abs_le (dot a b)]
            linarith
        have hhalf : 2 * sqNorm a ≤ sqNorm b := by
          have hb_eq : b = q • a + b' := by ext j; simp [b']
          have hsq_b : sqNorm b = q ^ 2 * sqNorm a + 2 * q * dot a b' + sqNorm b' := by
            have := sqNorm_lincomb a b' q 1
            rw [one_smul, ← hb_eq] at this
            linarith
          have hcross : -(|q| * sqNorm a) ≤ 2 * q * dot a b' := by
            have h1 : |2 * q * dot a b'| = |q| * (2 * |dot a b'|) := by
              have : 2 * q * dot a b' = q * (2 * dot a b') := by ring
              rw [this, abs_mul, abs_mul, abs_of_pos (show (0 : ℤ) < 2 by omega)]
            have h2 : |q| * (2 * |dot a b'|) ≤ |q| * sqNorm a :=
              mul_le_mul_of_nonneg_left hred_b' (abs_nonneg q)
            linarith [neg_abs_le (2 * q * dot a b')]
          have hq2 : 2 ≤ q ^ 2 - |q| := by
            have : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
            nlinarith
          have hb'_nn : 0 ≤ sqNorm b' := sqNorm_nonneg b'
          nlinarith
        have hpow_a : sqNorm a < (2 : ℤ) ^ fuel := by
          have : (2 : ℤ) ^ (fuel + 1) = 2 * (2 : ℤ) ^ fuel := by ring
          omega
        have hrec := gaussLoop_spec fuel b' a (linIndep2_swap hli') hcont
          (by rw [dot_comm]; exact hred_b') hpow_a
        dsimp only at hrec ⊢
        refine ⟨?_, ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · rw [hrec.1, lattice2_swap, hlat']
        · rw [hrec.2.1, gramDet_swap, hdet']
        · change (gaussLoop fuel b' a).2.2 + 1 ≤ fuel + 1; omega
      · rw [if_neg hcont]
        dsimp only
        refine ⟨hlat', hdet', hli', ?_, hred_b', by omega⟩
        change sqNorm a ≤ sqNorm b'; omega

/-- Main theorem for Part 1: polynomial-time Lagrange–Gauss exact Euclidean SVP solver in rank 2. -/
theorem gaussSVP_spec (d : ℕ) (u v : Fin d → ℤ) (hli : LinIndep2 u v) :
    let res := gaussSVP d u v
    Lattice2 res.1 res.2.1 = Lattice2 u v ∧
    sqNorm res.1 ≤ sqNorm res.2.1 ∧
    2 * |dot res.1 res.2.1| ≤ sqNorm res.1 ∧
    IsShortestVector2 u v res.1 ∧
    3 * (sqNorm res.1) ^ 2 ≤ 4 * gramDet u v ∧
    res.2.2 ≤ Nat.log2 (sqNorm u + sqNorm v).toNat + 3 := by
  have hfirst_step : ∀ (a b : Fin d → ℤ) (fuel : ℕ),
      LinIndep2 a b → sqNorm a ≤ sqNorm b → sqNorm a < (2 : ℤ) ^ fuel →
      let res := gaussLoop (fuel + 1) a b
      Lattice2 res.1 res.2.1 = Lattice2 a b ∧
      gramDet res.1 res.2.1 = gramDet a b ∧
      LinIndep2 res.1 res.2.1 ∧
      sqNorm res.1 ≤ sqNorm res.2.1 ∧
      2 * |dot res.1 res.2.1| ≤ sqNorm res.1 ∧
      res.2.2 ≤ fuel + 1 := by
    intro a b fuel hli_ab _ hpow_a
    have ha_pos : 0 < sqNorm a := sqNorm_pos_of_ne_zero (linIndep2_left_ne_zero hli_ab)
    have hnotle : ¬ sqNorm a ≤ 0 := by omega
    let q := roundDiv (dot a b) (sqNorm a)
    let b' := b - q • a
    have hdot_b' : dot a b' = dot a b - q * sqNorm a := by
      dsimp only [b']; rw [dot_sub_right, dot_smul_right]; rfl
    have hred_b' : 2 * |dot a b'| ≤ sqNorm a := by
      rw [hdot_b']; exact roundDiv_spec (dot a b) (sqNorm a) ha_pos
    have hli' : LinIndep2 a b' := linIndep2_sub_smul hli_ab q
    have hlat' : Lattice2 a b' = Lattice2 a b := lattice2_sub_smul a b q
    have hdet' : gramDet a b' = gramDet a b := gramDet_sub_smul a b q
    unfold gaussLoop
    dsimp only
    rw [if_neg hnotle]
    change let res := if sqNorm b' < sqNorm a then
      let r := gaussLoop fuel b' a; (r.1, r.2.1, r.2.2 + 1) else (a, b', 1); _
    by_cases hcont : sqNorm b' < sqNorm a
    · rw [if_pos hcont]
      have hrec := gaussLoop_spec fuel b' a (linIndep2_swap hli') hcont
        (by rw [dot_comm]; exact hred_b') hpow_a
      dsimp only at hrec ⊢
      refine ⟨?_, ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      · rw [hrec.1, lattice2_swap, hlat']
      · rw [hrec.2.1, gramDet_swap, hdet']
      · change (gaussLoop fuel b' a).2.2 + 1 ≤ fuel + 1; omega
    · rw [if_neg hcont]
      dsimp only
      refine ⟨hlat', hdet', hli', ?_, hred_b', by omega⟩
      change sqNorm a ≤ sqNorm b'; omega
  have hlog_bound : ∀ m : ℕ, (m : ℤ) < (2 : ℤ) ^ (Nat.log2 m + 2) := by
    intro m
    have hnat : m < 2 ^ (Nat.log2 m + 2) := by
      by_cases hm : m = 0
      · subst hm; simp
      · have h1 : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
        have h2 : 2 ^ (Nat.log2 m + 1) ≤ 2 ^ (Nat.log2 m + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
    exact_mod_cast hnat
  have hu_pos : 0 < sqNorm u := sqNorm_pos_of_ne_zero (linIndep2_left_ne_zero hli)
  have hv_pos : 0 < sqNorm v := sqNorm_pos_of_ne_zero (linIndep2_right_ne_zero hli)
  have hsum_cast : ((sqNorm u + sqNorm v).toNat : ℤ) = sqNorm u + sqNorm v :=
    Int.toNat_of_nonneg (by omega)
  have hpow_sum : sqNorm u + sqNorm v < (2 : ℤ) ^ (Nat.log2 (sqNorm u + sqNorm v).toNat + 2) := by
    rw [← hsum_cast]; exact hlog_bound _
  unfold gaussSVP
  dsimp only
  by_cases huv : sqNorm u ≤ sqNorm v
  · rw [if_pos huv]
    have hcore := hfirst_step u v (Nat.log2 (sqNorm u + sqNorm v).toNat + 2) hli huv (by omega)
    dsimp only at hcore ⊢
    obtain ⟨hlat, hdet, hli', hle, hred, hsteps⟩ := hcore
    refine ⟨hlat, hle, hred, ?_, ?_, hsteps⟩
    · have hsh := reduced_is_shortest hli' hle hred
      simpa [IsShortestVector2, hlat] using hsh
    · rw [← hdet]; exact reduced_hermite_bound hle hred
  · rw [if_neg huv]
    have hcore := hfirst_step v u (Nat.log2 (sqNorm u + sqNorm v).toNat + 2)
      (linIndep2_swap hli) (by omega) (by omega)
    dsimp only at hcore ⊢
    obtain ⟨hlat, hdet, hli', hle, hred, hsteps⟩ := hcore
    rw [lattice2_swap u v] at hlat
    rw [gramDet_swap u v] at hdet
    refine ⟨hlat, hle, hred, ?_, ?_, hsteps⟩
    · have hsh := reduced_is_shortest hli' hle hred
      simpa [IsShortestVector2, hlat] using hsh
    · rw [← hdet]; exact reduced_hermite_bound hle hred

/-! ### Section 3: Exact Euclidean SVP Computability in Arbitrary Dimension `n ≥ 1` -/

lemma mem_intRange_iff (M : ℕ) (x : ℤ) :
    x ∈ intRange M ↔ -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) := by
  simp only [intRange, List.mem_map, List.mem_range, Bind.bind, Pure.pure,
    List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro ⟨k, ⟨a, ha, rfl⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨((x + M).toNat : ℤ), ⟨(x + M).toNat, by omega, rfl⟩, by omega⟩

lemma mem_allBoxVecs_iff (M : ℕ) :
    ∀ (n : ℕ) (c : Fin n → ℤ),
      c ∈ allBoxVecs M n ↔ ∀ i : Fin n, -(M : ℤ) ≤ c i ∧ c i ≤ (M : ℤ)
  | 0, c => by
      simp only [allBoxVecs, List.mem_singleton]
      exact ⟨fun _ i => Fin.elim0 i, fun _ => funext (fun i => Fin.elim0 i)⟩
  | n + 1, c => by
      simp only [allBoxVecs, List.mem_flatMap, List.mem_map, mem_intRange_iff]
      constructor
      · rintro ⟨a, ha, f, hf, rfl⟩ i
        have hfb := (mem_allBoxVecs_iff M n f).mp hf
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hfb j
      · intro hall
        refine ⟨c 0, hall 0, fun j => c j.succ, ?_, ?_⟩
        · exact (mem_allBoxVecs_iff M n _).mpr (fun j => hall j.succ)
        · ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl

lemma pickShortest_mem {n : ℕ} (v0 : Fin n → ℤ) (hv0 : v0 ≠ 0) :
    ∀ ws : List (Fin n → ℤ), pickShortest v0 ws ∈ v0 :: ws ∧ pickShortest v0 ws ≠ 0
  | [] => ⟨by simp [pickShortest], hv0⟩
  | w :: ws => by
      obtain ⟨hmem, hne⟩ := pickShortest_mem v0 hv0 ws
      unfold pickShortest
      dsimp only
      by_cases hc : w ≠ 0 ∧ sqNorm w < sqNorm (pickShortest v0 ws)
      · rw [if_pos hc]
        exact ⟨by simp, hc.1⟩
      · rw [if_neg hc]
        refine ⟨?_, hne⟩
        rw [List.mem_cons] at hmem ⊢
        rcases hmem with h | htail
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem w htail)

lemma pickShortest_le {n : ℕ} (v0 : Fin n → ℤ) (hv0 : v0 ≠ 0) :
    ∀ (ws : List (Fin n → ℤ)) (w : Fin n → ℤ),
      w ∈ v0 :: ws → w ≠ 0 → sqNorm (pickShortest v0 ws) ≤ sqNorm w
  | [], w, hw, _ => by
      simp only [List.mem_singleton] at hw
      subst hw; simp [pickShortest]
  | x :: ws, w, hw, hwne => by
      unfold pickShortest
      dsimp only
      have ih_v0 : sqNorm (pickShortest v0 ws) ≤ sqNorm v0 :=
        pickShortest_le v0 hv0 ws v0 (by simp) hv0
      rw [List.mem_cons] at hw
      by_cases hc : x ≠ 0 ∧ sqNorm x < sqNorm (pickShortest v0 ws)
      · rw [if_pos hc]
        rcases hw with rfl | hrest
        · exact le_trans (le_of_lt hc.2) ih_v0
        · rw [List.mem_cons] at hrest
          rcases hrest with rfl | htail
          · exact le_refl _
          · exact le_trans (le_of_lt hc.2) (pickShortest_le v0 hv0 ws w (by simp [htail]) hwne)
      · rw [if_neg hc]
        rcases hw with hw0 | hrest
        · rw [hw0]; exact ih_v0
        · rw [List.mem_cons] at hrest
          rcases hrest with rfl | htail
          · push Not at hc
            exact hc hwne
          · exact pickShortest_le v0 hv0 ws w (by simp [htail]) hwne

lemma abs_le_sq_int (x : ℤ) : |x| ≤ x ^ 2 := by
  have h1 : |x| = 0 ∨ 1 ≤ |x| := by
    have := abs_nonneg x; omega
  rcases h1 with h0 | hge
  · rw [h0]; exact sq_nonneg x
  · have : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith

/-- Main theorem for Part 2: `exactSVPGeneral` computes an exact shortest nonzero Euclidean
lattice vector for every nonsingular integer basis `B : Matrix (Fin n) (Fin n) ℤ` (`n ≥ 1`). -/
theorem exactSVPGeneral_spec (n : ℕ) (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : B.det ≠ 0) :
    IsShortestVectorMat B (exactSVPGeneral n B) := by
  unfold exactSVPGeneral
  rw [dif_pos hn]
  dsimp only
  let e0 : Fin n → ℤ := fun i => if i.val = 0 then 1 else 0
  let v0 := B.mulVec e0
  let adjBound : ℤ := ∑ i : Fin n, ∑ j : Fin n, |B.adjugate i j|
  let M : ℕ := (adjBound * sqNorm v0).toNat
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp [e0] at this
  have hmul_adj : ∀ c : Fin n → ℤ, B.adjugate.mulVec (B.mulVec c) = B.det • c := by
    intro c
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    have h1 := hmul_adj e0
    change B.adjugate.mulVec v0 = B.det • e0 at h1
    rw [hv0, Matrix.mulVec_zero] at h1
    have h0 := congrFun h1.symm ⟨0, hn⟩
    simp [e0] at h0
    exact hdet h0
  have hadj_nn : 0 ≤ adjBound :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hv0_nn : 0 ≤ sqNorm v0 := sqNorm_nonneg v0
  have hM_eq : (M : ℤ) = adjBound * sqNorm v0 :=
    Int.toNat_of_nonneg (mul_nonneg hadj_nn hv0_nn)
  obtain ⟨hmem_p, hne_p⟩ := pickShortest_mem v0 hv0_ne ((allBoxVecs M n).map B.mulVec)
  refine ⟨?_, hne_p, ?_⟩
  · rw [List.mem_cons] at hmem_p
    rcases hmem_p with h | h
    · rw [h]; exact ⟨e0, rfl⟩
    · rw [List.mem_map] at h
      obtain ⟨c, _, hc⟩ := h
      exact ⟨c, hc.symm⟩
  · intro w hw hwne
    obtain ⟨c, rfl⟩ := hw
    by_cases hle : sqNorm (B.mulVec c) ≤ sqNorm v0
    · -- Every coordinate `|c i| ≤ M` via `B.adjugate * B = B.det • 1`!
      have hc_box : c ∈ allBoxVecs M n := by
        rw [mem_allBoxVecs_iff]
        intro i
        rw [← abs_le, hM_eq]
        have hdet_ge1 : 1 ≤ |B.det| := by
          have := abs_pos.mpr hdet; omega
        have hcoord : |B.det| * |c i| = |∑ j : Fin n, B.adjugate i j * (B.mulVec c) j| := by
          have hi : (∑ j : Fin n, B.adjugate i j * (B.mulVec c) j) = B.det * c i :=
            congrFun (hmul_adj c) i
          rw [← abs_mul, ← hi]
        have hw_bound : ∀ j : Fin n, |(B.mulVec c) j| ≤ sqNorm v0 := by
          intro j
          have h1 : |(B.mulVec c) j| ≤ ((B.mulVec c) j) ^ 2 := abs_le_sq_int _
          have h2 : ((B.mulVec c) j) ^ 2 ≤ sqNorm (B.mulVec c) := by
            have hsq : ((B.mulVec c) j) ^ 2 = (B.mulVec c) j * (B.mulVec c) j := sq _
            rw [hsq]
            exact Finset.single_le_sum (f := fun k => (B.mulVec c) k * (B.mulVec c) k)
              (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
          omega
        have htri : |∑ j : Fin n, B.adjugate i j * (B.mulVec c) j| ≤
            (∑ j : Fin n, |B.adjugate i j|) * sqNorm v0 := by
          calc |∑ j : Fin n, B.adjugate i j * (B.mulVec c) j|
              ≤ ∑ j : Fin n, |B.adjugate i j * (B.mulVec c) j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, |B.adjugate i j| * |(B.mulVec c) j| :=
                Finset.sum_congr rfl (fun j _ => abs_mul _ _)
            _ ≤ ∑ j : Fin n, |B.adjugate i j| * sqNorm v0 :=
                Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hw_bound j) (abs_nonneg _))
            _ = (∑ j : Fin n, |B.adjugate i j|) * sqNorm v0 := (Finset.sum_mul _ _ _).symm
        have hrow_le : ∑ j : Fin n, |B.adjugate i j| ≤ adjBound :=
          Finset.single_le_sum (f := fun r => ∑ j : Fin n, |B.adjugate r j|)
            (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
        have hfinal : |B.det| * |c i| ≤ adjBound * sqNorm v0 := by
          rw [hcoord]
          exact le_trans htri (mul_le_mul_of_nonneg_right hrow_le hv0_nn)
        nlinarith [abs_nonneg (c i)]
      exact pickShortest_le v0 hv0_ne ((allBoxVecs M n).map B.mulVec) (B.mulVec c)
        (List.mem_cons_of_mem v0 (List.mem_map.mpr ⟨c, hc_box, rfl⟩)) hwne
    · have hbest_le_v0 : sqNorm (pickShortest v0 ((allBoxVecs M n).map B.mulVec)) ≤ sqNorm v0 :=
        pickShortest_le v0 hv0_ne ((allBoxVecs M n).map B.mulVec) v0 (by simp) hv0_ne
      change sqNorm (pickShortest v0 ((allBoxVecs M n).map B.mulVec)) ≤ sqNorm (B.mulVec c)
      omega

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (d : ℕ) (u v : Fin d → ℤ), LinIndep2 u v →
      let res := gaussSVP d u v
      Lattice2 res.1 res.2.1 = Lattice2 u v ∧
      sqNorm res.1 ≤ sqNorm res.2.1 ∧
      2 * |dot res.1 res.2.1| ≤ sqNorm res.1 ∧
      IsShortestVector2 u v res.1 ∧
      3 * (sqNorm res.1) ^ 2 ≤ 4 * gramDet u v ∧
      res.2.2 ≤ Nat.log2 (sqNorm u + sqNorm v).toNat + 3) ∧
    (∀ (n : ℕ), 0 < n → ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 →
      IsShortestVectorMat B (exactSVPGeneral n B)) :=
  ⟨gaussSVP_spec, exactSVPGeneral_spec⟩

end OMA.S_tcs500_7169_exact_euclidean_svp_in_bqp

theorem OMA.solution :
    type_of% @OMA.S_tcs500_7169_exact_euclidean_svp_in_bqp.main :=
  OMA.S_tcs500_7169_exact_euclidean_svp_in_bqp.main_proof
