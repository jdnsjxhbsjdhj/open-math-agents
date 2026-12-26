import OMAStatements.S_g_learn_intersection_halfspaces_cube

namespace OMA.P_g_learn_intersection_halfspaces_cube

open OMA.S_g_learn_intersection_halfspaces_cube

private lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> simp [bitSign]

private lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

private lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

private lemma flipCoord_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Cube n => flipCoord x i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

private lemma unifExpect_flipCoord {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    unifExpect (fun x => g (flipCoord x i)) = unifExpect g := by
  unfold unifExpect
  congr 1
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (flipCoord_involutive i)) _ _ (fun _ => rfl)

private lemma unifExpect_add {n : ℕ} (g h : Cube n → ℝ) :
    unifExpect (fun x => g x + h x) = unifExpect g + unifExpect h := by
  unfold unifExpect
  rw [Finset.sum_add_distrib, mul_add]

private lemma unifExpect_sub {n : ℕ} (g h : Cube n → ℝ) :
    unifExpect (fun x => g x - h x) = unifExpect g - unifExpect h := by
  unfold unifExpect
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma unifExpect_const_mul {n : ℕ} (c : ℝ) (g : Cube n → ℝ) :
    unifExpect (fun x => c * g x) = c * unifExpect g := by
  unfold unifExpect
  rw [← Finset.mul_sum]
  ring

private lemma unifExpect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Cube n → ℝ) :
    unifExpect (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, unifExpect (g i) := by
  unfold unifExpect
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma unifExpect_mono {n : ℕ} {g h : Cube n → ℝ} (hgh : ∀ x, g x ≤ h x) :
    unifExpect g ≤ unifExpect h := by
  unfold unifExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

private lemma unifExpect_const {n : ℕ} (c : ℝ) : unifExpect (n := n) (fun _ => c) = c := by
  unfold unifExpect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

private lemma chi_eq_prod_ite {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = ∏ i : Fin n, if i ∈ S then bitSign (x i) else 1 := by
  unfold chi
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, bitSign_mul_self]

private lemma chi_flipCoord {n : ℕ} (S : Finset (Fin n)) (x : Cube n) (i : Fin n) :
    chi S (flipCoord x i) = (if i ∈ S then -1 else 1) * chi S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, chi]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest :
        ∏ j ∈ S.erase i, bitSign (flipCoord x i j) = ∏ j ∈ S.erase i, bitSign (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipCoord, hji]
    rw [hrest]
    simp [flipCoord, bitSign_not]
  · simp only [hi, ↓reduceIte, one_mul, chi]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [flipCoord, hji]

private lemma unifExpect_chi {n : ℕ} (S : Finset (Fin n)) :
    unifExpect (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := by
      funext x; simp [chi]
    rw [h1]
    exact unifExpect_const (n := n) 1
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have h1 := unifExpect_flipCoord i (chi S)
    have h2 : (fun x => chi S (flipCoord x i)) = fun x => (-1 : ℝ) * chi S x := by
      funext x
      rw [chi_flipCoord, if_pos hi]
    rw [h2, unifExpect_const_mul] at h1
    linarith

private lemma chi_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    unifExpect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h1 : (fun x => chi S x * chi T x) = chi (symmDiff S T) := funext fun x => chi_mul S T x
  rw [h1, unifExpect_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  by_cases h : S = T
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma sum_chi_mul_chi {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), chi S y * chi S x = if y = x then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ S : Finset (Fin n),
      chi S y * chi S x = ∏ i ∈ S, (bitSign (y i) * bitSign (x i)) := by
    intro S
    unfold chi
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hpow : ∑ S : Finset (Fin n), ∏ i ∈ S, (bitSign (y i) * bitSign (x i)) =
      ∏ i : Fin n, ((1 : ℝ) + bitSign (y i) * bitSign (x i)) := by
    have h := Finset.prod_add (fun i : Fin n => bitSign (y i) * bitSign (x i))
      (fun _ : Fin n => (1 : ℝ)) (Finset.univ : Finset (Fin n))
    have hcomm : ∏ i : Fin n, ((1 : ℝ) + bitSign (y i) * bitSign (x i)) =
        ∏ i : Fin n, (bitSign (y i) * bitSign (x i) + (1 : ℝ)) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, h]
    have hpowset : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S; simp
    rw [hpowset]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  rw [hpow]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, bitSign_mul_self]
    norm_num
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra h
      exact hyx (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hyi : y i <;> cases hxi : x i <;> simp_all [bitSign]

private lemma fourier_expansion {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    g x = ∑ S : Finset (Fin n), S_g_learn_intersection_halfspaces_cube.fourierCoeff g S * chi S x := by
  unfold S_g_learn_intersection_halfspaces_cube.fourierCoeff unifExpect
  have h1 :
      ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, g y * chi S y) * chi S x =
      (2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    calc ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, g y * chi S y) * chi S x
        = ∑ S : Finset (Fin n), (2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, g y * (chi S y * chi S x) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = (2 : ℝ)⁻¹ ^ n * ∑ S : Finset (Fin n), ∑ y : Cube n, g y * (chi S y * chi S x) := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, ∑ S : Finset (Fin n), g y * (chi S y * chi S x) := by
          rw [Finset.sum_comm]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Cube n, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
  rw [h1]
  simp_rw [sum_chi_mul_chi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n) (g x), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]

private lemma parseval_subset {n : ℕ} (c : Finset (Fin n) → ℝ) (A : Finset (Finset (Fin n))) :
    unifExpect (fun x => (∑ S ∈ A, c S * chi S x) ^ 2) = ∑ S ∈ A, (c S) ^ 2 := by
  have hsq : ∀ x : Cube n,
      (∑ S ∈ A, c S * chi S x) ^ 2 = ∑ S ∈ A, ∑ T ∈ A, (c S * c T) * (chi S x * chi T x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hsq]
  rw [unifExpect_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [unifExpect_sum]
  have hinner : ∀ T ∈ A,
      unifExpect (fun x => (c S * c T) * (chi S x * chi T x)) =
        if S = T then (c S) ^ 2 else 0 := by
    intro T _
    rw [unifExpect_const_mul, chi_orthonormal]
    by_cases h : S = T
    · subst h; simp [sq]
    · simp [h]
  rw [Finset.sum_congr rfl hinner]
  simp [hS]

private lemma parseval {n : ℕ} (g : Cube n → ℝ) :
    unifExpect (fun x => (g x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2 := by
  have h1 : (fun x => (g x) ^ 2) = fun x => (∑ S : Finset (Fin n), fourierCoeff g S * chi S x) ^ 2 :=
    funext fun x => by rw [← fourier_expansion g x]
  rw [h1]
  exact parseval_subset (fourierCoeff g) Finset.univ

private lemma parseval_trunc_err {n : ℕ} (g : Cube n → ℝ) (d : ℕ) :
    unifExpect (fun x => (g x - fourierTrunc g d x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card), (fourierCoeff g S) ^ 2 := by
  have hdiff : ∀ x : Cube n,
      g x - fourierTrunc g d x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
          fourierCoeff g S * chi S x := by
    intro x
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun S : Finset (Fin n) => S.card ≤ d) (fun S => fourierCoeff g S * chi S x)
    rw [← fourier_expansion g x] at hsplit
    have hnot :
        Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d) =
          Finset.univ.filter (fun S : Finset (Fin n) => d < S.card) := by
      ext S; simp [not_le]
    rw [hnot] at hsplit
    unfold fourierTrunc
    linarith
  simp_rw [hdiff]
  exact parseval_subset (fourierCoeff g) _

private lemma infCoord_fourier {n : ℕ} (f : Cube n → Bool) (i : Fin n) :
    infCoord f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (fourierCoeff (fun y => bitSign (f y)) S) ^ 2 := by
  let g : Cube n → ℝ := fun y => bitSign (f y)
  have hpoint : ∀ x : Cube n,
      (g x - g (flipCoord x i)) ^ 2 =
        4 * (@ite ℝ (f x ≠ f (flipCoord x i)) (Classical.propDecidable _) 1 0) := by
    intro x
    by_cases h : f x = f (flipCoord x i)
    · have hnot : ¬ (f x ≠ f (flipCoord x i)) := not_not.mpr h
      rw [if_neg hnot]
      simp [g, h]
    · rw [if_pos h]
      cases h1 : f x <;> cases h2 : f (flipCoord x i) <;> simp_all [g, bitSign] <;> norm_num
  have hinf : infCoord f i = (1 / 4 : ℝ) * unifExpect (fun x => (g x - g (flipCoord x i)) ^ 2) := by
    unfold infCoord unifProb
    simp_rw [hpoint, unifExpect_const_mul]
    ring
  have hdiff : ∀ x : Cube n,
      g x - g (flipCoord x i) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (2 * fourierCoeff g S) * chi S x := by
    intro x
    conv_lhs => rw [fourier_expansion g x, fourier_expansion g (flipCoord x i)]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ S : Finset (Fin n),
        fourierCoeff g S * chi S x - fourierCoeff g S * chi S (flipCoord x i) =
          if i ∈ S then (2 * fourierCoeff g S) * chi S x else 0 := by
      intro S
      rw [chi_flipCoord]
      by_cases hi : i ∈ S <;> simp [hi] <;> ring
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hinf]
  simp_rw [hdiff]
  rw [parseval_subset (fun S => 2 * fourierCoeff g S) _]
  have h4 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (2 * fourierCoeff g S) ^ 2 =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fourierCoeff g S) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [h4]
  ring

private lemma totalInf_fourier {n : ℕ} (f : Cube n → Bool) :
    totalInf f =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (fun y => bitSign (f y)) S) ^ 2 := by
  unfold totalInf
  simp_rw [infCoord_fourier]
  have hrew : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (fourierCoeff (fun y => bitSign (f y)) S) ^ 2 =
      ∑ S : Finset (Fin n),
        if i ∈ S then (fourierCoeff (fun y => bitSign (f y)) S) ^ 2 else 0 := by
    intro i
    rw [Finset.sum_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
    congr 1; ext i; simp
  rw [hcard]

private lemma infCoord_nonneg {n : ℕ} (f : Cube n → Bool) (i : Fin n) : 0 ≤ infCoord f i := by
  rw [infCoord_fourier]
  exact Finset.sum_nonneg fun S _ => sq_nonneg _

private lemma halfspace_infCoord_sq {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (i : Fin n) :
    (infCoord (halfspace w θ) i) ^ 2 =
      (fourierCoeff (fun y => bitSign (halfspace w θ y)) {i}) ^ 2 := by
  let f := halfspace w θ
  have hsum_flip : ∀ x : Cube n,
      (∑ j : Fin n, w j * bitSign (flipCoord x i j)) =
        (∑ j : Fin n, w j * bitSign (x j)) - 2 * w i * bitSign (x i) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, w j * bitSign (flipCoord x i j) =
          ∑ j ∈ Finset.univ.erase i, w j * bitSign (x j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipCoord, hji]
    rw [hrest]
    simp only [flipCoord, Function.update_self, bitSign_not]
    ring
  have hfour_diff :
      unifExpect (fun x => (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i)) =
        2 * fourierCoeff (fun y => bitSign (f y)) {i} := by
    have hsplit : (fun x => (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i)) =
        fun x => bitSign (f x) * bitSign (x i) - bitSign (f (flipCoord x i)) * bitSign (x i) := by
      funext x; ring
    rw [hsplit, unifExpect_sub]
    have h1 : unifExpect (fun x => bitSign (f x) * bitSign (x i)) =
        fourierCoeff (fun y => bitSign (f y)) {i} := by
      simp only [OMA.S_g_learn_intersection_halfspaces_cube.fourierCoeff, chi, Finset.prod_singleton]
    have h2 : unifExpect (fun x => bitSign (f (flipCoord x i)) * bitSign (x i)) =
        -fourierCoeff (fun y => bitSign (f y)) {i} := by
      rw [← unifExpect_flipCoord i (fun x => bitSign (f (flipCoord x i)) * bitSign (x i))]
      have heq :
          (fun x => bitSign (f (flipCoord (flipCoord x i) i)) * bitSign (flipCoord x i i)) =
            fun x => (-1 : ℝ) * (bitSign (f x) * bitSign (x i)) := by
        funext x
        have hinv : flipCoord (flipCoord x i) i = x := flipCoord_involutive i x
        rw [hinv]
        simp [flipCoord, bitSign_not]
      rw [heq, unifExpect_const_mul, h1]
      ring
    rw [h1, h2]
    ring
  by_cases hwi : 0 ≤ w i
  · have heq : infCoord f i = fourierCoeff (fun y => bitSign (f y)) {i} := by
      have hpt : ∀ x : Cube n,
          (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i) =
            2 * (@ite ℝ (f x ≠ f (flipCoord x i)) (Classical.propDecidable _) 1 0) := by
        intro x
        by_cases hfx : f x = f (flipCoord x i)
        · have hnot : ¬ (f x ≠ f (flipCoord x i)) := not_not.mpr hfx
          rw [if_neg hnot, hfx]; ring
        · rw [if_pos hfx]
          have hsf := hsum_flip x
          cases hxi : x i
          · have hbs : bitSign (x i) = -1 := by simp [bitSign, hxi]
            have hle : ∑ j : Fin n, w j * bitSign (x j) ≤
                ∑ j : Fin n, w j * bitSign (flipCoord x i j) := by
              rw [hsf, hbs]; linarith
            cases h1 : f x <;> cases h2 : f (flipCoord x i)
            · exact absurd (h1.trans h2.symm) hfx
            · simp [bitSign, hbs]; norm_num
            · exfalso
              have h1' : θ ≤ ∑ j : Fin n, w j * bitSign (x j) := by
                simpa [f, halfspace] using h1
              have h2' : ¬ (θ ≤ ∑ j : Fin n, w j * bitSign (flipCoord x i j)) := by
                simpa [f, halfspace] using h2
              exact h2' (le_trans h1' hle)
            · exact absurd (h1.trans h2.symm) hfx
          · have hbs : bitSign (x i) = 1 := by simp [bitSign, hxi]
            have hle : ∑ j : Fin n, w j * bitSign (flipCoord x i j) ≤
                ∑ j : Fin n, w j * bitSign (x j) := by
              rw [hsf, hbs]; linarith
            cases h1 : f x <;> cases h2 : f (flipCoord x i)
            · exact absurd (h1.trans h2.symm) hfx
            · exfalso
              have h1' : ¬ (θ ≤ ∑ j : Fin n, w j * bitSign (x j)) := by
                simpa [f, halfspace] using h1
              have h2' : θ ≤ ∑ j : Fin n, w j * bitSign (flipCoord x i j) := by
                simpa [f, halfspace] using h2
              exact h1' (le_trans h2' hle)
            · simp [bitSign, hbs]; norm_num
            · exact absurd (h1.trans h2.symm) hfx
      have hU : unifExpect (fun x => (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i)) =
          2 * infCoord f i := by
        unfold infCoord unifProb
        simp_rw [hpt, unifExpect_const_mul]
      linarith
    rw [heq]
  · have hwi' : w i ≤ 0 := le_of_not_ge hwi
    have heq : infCoord f i = -fourierCoeff (fun y => bitSign (f y)) {i} := by
      have hpt : ∀ x : Cube n,
          (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i) =
            (-2 : ℝ) * (@ite ℝ (f x ≠ f (flipCoord x i)) (Classical.propDecidable _) 1 0) := by
        intro x
        by_cases hfx : f x = f (flipCoord x i)
        · have hnot : ¬ (f x ≠ f (flipCoord x i)) := not_not.mpr hfx
          rw [if_neg hnot, hfx]; ring
        · rw [if_pos hfx]
          have hsf := hsum_flip x
          cases hxi : x i
          · have hbs : bitSign (x i) = -1 := by simp [bitSign, hxi]
            have hle : ∑ j : Fin n, w j * bitSign (flipCoord x i j) ≤
                ∑ j : Fin n, w j * bitSign (x j) := by
              rw [hsf, hbs]; linarith
            cases h1 : f x <;> cases h2 : f (flipCoord x i)
            · exact absurd (h1.trans h2.symm) hfx
            · exfalso
              have h1' : ¬ (θ ≤ ∑ j : Fin n, w j * bitSign (x j)) := by
                simpa [f, halfspace] using h1
              have h2' : θ ≤ ∑ j : Fin n, w j * bitSign (flipCoord x i j) := by
                simpa [f, halfspace] using h2
              exact h1' (le_trans h2' hle)
            · simp [bitSign, hbs]; norm_num
            · exact absurd (h1.trans h2.symm) hfx
          · have hbs : bitSign (x i) = 1 := by simp [bitSign, hxi]
            have hle : ∑ j : Fin n, w j * bitSign (x j) ≤
                ∑ j : Fin n, w j * bitSign (flipCoord x i j) := by
              rw [hsf, hbs]; linarith
            cases h1 : f x <;> cases h2 : f (flipCoord x i)
            · exact absurd (h1.trans h2.symm) hfx
            · simp [bitSign, hbs]; norm_num
            · exfalso
              have h1' : θ ≤ ∑ j : Fin n, w j * bitSign (x j) := by
                simpa [f, halfspace] using h1
              have h2' : ¬ (θ ≤ ∑ j : Fin n, w j * bitSign (flipCoord x i j)) := by
                simpa [f, halfspace] using h2
              exact h2' (le_trans h1' hle)
            · exact absurd (h1.trans h2.symm) hfx
      have hU : unifExpect (fun x => (bitSign (f x) - bitSign (f (flipCoord x i))) * bitSign (x i)) =
          (-2 : ℝ) * infCoord f i := by
        unfold infCoord unifProb
        simp_rw [hpt, unifExpect_const_mul]
      linarith
    rw [heq, neg_sq]

private lemma halfspace_totalInf_le {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) :
    totalInf (halfspace w θ) ≤ Real.sqrt (n : ℝ) := by
  let f := halfspace w θ
  let g : Cube n → ℝ := fun y => bitSign (f y)
  have hcs : (∑ i : Fin n, infCoord f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (infCoord f i) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ a : Fin n, ∑ b : Fin n, (infCoord f a - infCoord f b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp :
        ∑ a : Fin n, ∑ b : Fin n, (infCoord f a - infCoord f b) ^ 2 =
          2 * (n : ℝ) * (∑ a : Fin n, (infCoord f a) ^ 2) - 2 * (∑ a : Fin n, infCoord f a) ^ 2 := by
      have hterm : ∀ a b : Fin n,
          (infCoord f a - infCoord f b) ^ 2 =
            (infCoord f a) ^ 2 - 2 * (infCoord f a * infCoord f b) + (infCoord f b) ^ 2 := by
        intro a b; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hsum_sq : ∑ i : Fin n, (infCoord f i) ^ 2 ≤ 1 := by
    have h1 : ∑ i : Fin n, (infCoord f i) ^ 2 = ∑ i : Fin n, (fourierCoeff g {i}) ^ 2 :=
      Finset.sum_congr rfl fun i _ => halfspace_infCoord_sq w θ i
    rw [h1]
    have hinj : Function.Injective (fun i : Fin n => ({i} : Finset (Fin n))) :=
      Finset.singleton_injective
    have h2 : ∑ i : Fin n, (fourierCoeff g {i}) ^ 2 =
        ∑ S ∈ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))),
          (fourierCoeff g S) ^ 2 :=
      (Finset.sum_image (f := fun S => (OMA.S_g_learn_intersection_halfspaces_cube.fourierCoeff g S) ^ 2)
        fun a _ b _ h => hinj h).symm
    rw [h2]
    calc ∑ S ∈ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))),
            (fourierCoeff g S) ^ 2
        ≤ ∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
      _ = unifExpect (fun x => (g x) ^ 2) := (parseval g).symm
      _ = unifExpect (fun _ => (1 : ℝ)) := by
          congr 1; funext x; exact bitSign_sq (f x)
      _ = 1 := unifExpect_const 1
  have htot_sq : (totalInf f) ^ 2 ≤ (n : ℝ) := by
    unfold totalInf
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (∑ i : Fin n, infCoord f i) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, (infCoord f i) ^ 2 := hcs
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_sq hnn
      _ = (n : ℝ) := mul_one _
  have htot_nn : 0 ≤ totalInf f := Finset.sum_nonneg fun i _ => infCoord_nonneg f i
  exact Real.le_sqrt_of_sq_le htot_sq

private lemma intersection_totalInf_le {n k : ℕ} (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ) :
    totalInf (halfspaceIntersection w θ) ≤ (k : ℝ) * Real.sqrt (n : ℝ) := by
  let F := halfspaceIntersection w θ
  have hcoord : ∀ i : Fin n,
      infCoord F i ≤ ∑ j : Fin k, infCoord (halfspace (w j) (θ j)) i := by
    intro i
    unfold infCoord unifProb
    rw [← unifExpect_sum]
    refine unifExpect_mono fun x => ?_
    by_cases hFx : F x ≠ F (flipCoord x i)
    · rw [if_pos hFx]
      have hex : ∃ j : Fin k,
          halfspace (w j) (θ j) x ≠ halfspace (w j) (θ j) (flipCoord x i) := by
        by_contra hall
        push_neg at hall
        apply hFx
        simp only [F, halfspaceIntersection, hall]
      obtain ⟨j, hj⟩ := hex
      calc (1 : ℝ)
          = @ite ℝ (halfspace (w j) (θ j) x ≠ halfspace (w j) (θ j) (flipCoord x i))
              (Classical.propDecidable _) 1 0 := (if_pos hj).symm
        _ ≤ ∑ m : Fin k,
              @ite ℝ (halfspace (w m) (θ m) x ≠ halfspace (w m) (θ m) (flipCoord x i))
                (Classical.propDecidable _) 1 0 :=
            Finset.single_le_sum (f := fun m =>
              @ite ℝ (halfspace (w m) (θ m) x ≠ halfspace (w m) (θ m) (flipCoord x i))
                (Classical.propDecidable _) 1 0)
              (fun m _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · rw [if_neg hFx]
      exact Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num
  calc totalInf F
      = ∑ i : Fin n, infCoord F i := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin k, infCoord (halfspace (w j) (θ j)) i :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = ∑ j : Fin k, totalInf (halfspace (w j) (θ j)) := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _j : Fin k, Real.sqrt (n : ℝ) :=
        Finset.sum_le_sum fun j _ => halfspace_totalInf_le (w j) (θ j)
    _ = (k : ℝ) * Real.sqrt (n : ℝ) := by simp

private lemma part1 (n k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ) :
    let F := halfspaceIntersection w θ
    totalInf F ≤ (k : ℝ) * Real.sqrt (n : ℝ) ∧
    ∀ d : ℕ,
      unifExpect (fun x => (bitSign (F x) - fourierTrunc (fun y => bitSign (F y)) d x) ^ 2) ≤
        (k : ℝ) * Real.sqrt (n : ℝ) / ((d : ℝ) + 1) ∧
      unifProb (fun x => F x ≠
          (open Classical in decide (0 ≤ fourierTrunc (fun y => bitSign (F y)) d x))) ≤
        (k : ℝ) * Real.sqrt (n : ℝ) / ((d : ℝ) + 1) := by
  intro F
  have hI : totalInf F ≤ (k : ℝ) * Real.sqrt (n : ℝ) := intersection_totalInf_le w θ
  refine ⟨hI, fun d => ?_⟩
  let g : Cube n → ℝ := fun y => bitSign (F y)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hl2 : unifExpect (fun x => (g x - fourierTrunc g d x) ^ 2) ≤
      (k : ℝ) * Real.sqrt (n : ℝ) / ((d : ℝ) + 1) := by
    rw [parseval_trunc_err g d, le_div_iff₀ hd_pos, mul_comm, Finset.mul_sum]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
            ((d : ℝ) + 1) * (fourierCoeff g S) ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
            (S.card : ℝ) * (fourierCoeff g S) ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hlt : d < S.card := (Finset.mem_filter.mp hS).2
          have hle : (d : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hlt
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff g S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      _ = totalInf F := (totalInf_fourier F).symm
      _ ≤ (k : ℝ) * Real.sqrt (n : ℝ) := hI
  refine ⟨hl2, ?_⟩
  have hprob : unifProb (fun x => F x ≠
        (open Classical in decide (0 ≤ fourierTrunc g d x))) ≤
      unifExpect (fun x => (g x - fourierTrunc g d x) ^ 2) := by
    unfold unifProb
    refine unifExpect_mono fun x => ?_
    set t := fourierTrunc g d x
    by_cases hneq : F x ≠ (open Classical in decide (0 ≤ t))
    · rw [if_pos hneq]
      cases hFx : F x
      · have ht : 0 ≤ t := by
          by_contra hlt
          apply hneq
          rw [hFx]
          simp [hlt]
        have hg : g x = -1 := by simp [g, hFx, bitSign]
        rw [hg]
        nlinarith
      · have ht : t < 0 := by
          by_contra hge
          push_neg at hge
          apply hneq
          rw [hFx]
          simp [hge]
        have hg : g x = 1 := by simp [g, hFx, bitSign]
        rw [hg]
        nlinarith
    · rw [if_neg hneq]
      exact sq_nonneg _
  exact le_trans hprob hl2

private lemma part2 (n : ℕ) (w : Fin n → ℝ) (θ : ℝ) (g : Cube n → Bool) :
    let f := halfspace w θ
    unifExpect (fun x =>
        |(∑ i : Fin n, w i * bitSign (x i)) - θ| * (if f x ≠ g x then (1 : ℝ) else 0)) =
      (1 / 2 : ℝ) *
        ((∑ i : Fin n, w i * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
            S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i})) -
          θ * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
            S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅)) ∧
    ∀ γ : ℝ, 0 < γ →
      (∀ x : Cube n, γ ≤ |(∑ i : Fin n, w i * bitSign (x i)) - θ|) →
      unifProb (fun x => f x ≠ g x) ≤
        (1 / (2 * γ)) *
          ((∑ i : Fin n, |w i| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i}|) +
            |θ| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅|) := by
  intro f
  have hchow :
      unifExpect (fun x =>
          |(∑ i : Fin n, w i * bitSign (x i)) - θ| * (if f x ≠ g x then (1 : ℝ) else 0)) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin n, w i * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i})) -
            θ * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅)) := by
    have hpt : ∀ x : Cube n,
        |(∑ i : Fin n, w i * bitSign (x i)) - θ| * (if f x ≠ g x then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * (((∑ i : Fin n, w i * bitSign (x i)) - θ) *
            (bitSign (f x) - bitSign (g x))) := by
      intro x
      set s := (∑ i : Fin n, w i * bitSign (x i)) - θ
      by_cases hfg : f x = g x
      · simp [hfg]
      · simp only [hfg, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        cases hfx : f x <;> cases hgx : g x
        · exact absurd (hfx.trans hgx.symm) hfg
        · have hs : s < 0 := by
            have hnot : ¬ (θ ≤ ∑ i : Fin n, w i * bitSign (x i)) := by
              simpa [f, halfspace] using hfx
            linarith
          rw [abs_of_neg hs]
          simp [bitSign]
          ring
        · have hs : 0 ≤ s := by
            have hle : θ ≤ ∑ i : Fin n, w i * bitSign (x i) := by
              simpa [f, halfspace] using hfx
            linarith
          rw [abs_of_nonneg hs]
          simp [bitSign]
          ring
        · exact absurd (hfx.trans hgx.symm) hfg
    simp_rw [hpt, unifExpect_const_mul]
    congr 1
    have hexp : ∀ x : Cube n,
        ((∑ i : Fin n, w i * bitSign (x i)) - θ) * (bitSign (f x) - bitSign (g x)) =
          (∑ i : Fin n, w i * (bitSign (f x) * bitSign (x i) - bitSign (g x) * bitSign (x i))) -
            θ * (bitSign (f x) - bitSign (g x)) := by
      intro x
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hexp]
    rw [unifExpect_sub, unifExpect_sum, unifExpect_const_mul, unifExpect_sub]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [unifExpect_const_mul, unifExpect_sub]
      congr 1
      simp only [OMA.S_g_learn_intersection_halfspaces_cube.fourierCoeff, chi, Finset.prod_singleton]
    · congr 1
      simp only [OMA.S_g_learn_intersection_halfspaces_cube.fourierCoeff, chi, Finset.prod_empty, mul_one]
  refine ⟨hchow, fun γ hγ hmargin => ?_⟩
  have hlb : γ * unifProb (fun x => f x ≠ g x) ≤
      unifExpect (fun x =>
        |(∑ i : Fin n, w i * bitSign (x i)) - θ| * (if f x ≠ g x then (1 : ℝ) else 0)) := by
    unfold unifProb
    rw [← unifExpect_const_mul]
    refine unifExpect_mono fun x => ?_
    by_cases hfg : f x ≠ g x
    · rw [if_pos hfg, if_pos hfg]
      linarith [hmargin x]
    · rw [if_neg hfg, if_neg hfg]
      simp
  have hub :
      (∑ i : Fin n, w i * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i})) -
        θ * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅) ≤
      (∑ i : Fin n, |w i| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i}|) +
        |θ| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅| := by
    have h1 : ∑ i : Fin n, w i * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i}) ≤
        ∑ i : Fin n, |w i| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i}| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : -(θ * (S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅)) ≤
        |θ| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
          S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅| := by
      rw [← abs_mul]
      exact neg_le_abs _
    linarith
  have hcombined :
      γ * unifProb (fun x => f x ≠ g x) ≤
        (1 / 2 : ℝ) *
          ((∑ i : Fin n, |w i| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) {i} -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) {i}|) +
            |θ| * |S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (f y)) ∅ -
              S_g_learn_intersection_halfspaces_cube.fourierCoeff (fun y => bitSign (g y)) ∅|) := by
    refine le_trans hlb ?_
    rw [hchow]
    exact mul_le_mul_of_nonneg_left hub (by norm_num)
  have hdiv : ∀ B : ℝ, (1 / (2 * γ)) * B = ((1 / 2 : ℝ) * B) / γ := by
    intro B
    field_simp [hγ.ne']
  rw [hdiv, le_div_iff₀ hγ, mul_comm]
  exact hcombined

end OMA.P_g_learn_intersection_halfspaces_cube

theorem OMA.solution :
    type_of% @OMA.S_g_learn_intersection_halfspaces_cube.main :=
  ⟨OMA.P_g_learn_intersection_halfspaces_cube.part1,
   OMA.P_g_learn_intersection_halfspaces_cube.part2⟩
