import OMAStatements.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia

namespace OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia

private lemma dot_comm {m : ℕ} (u v : Fin m → ℚ) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma normSq_nonneg {m : ℕ} (u : Fin m → ℚ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma normSq_pos_of_ne_zero {m : ℕ} {u : Fin m → ℚ} (hu : u ≠ 0) : 0 < normSq u := by
  have hne : ∃ i : Fin m, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  unfold normSq dot
  have hpos : 0 < u i₀ * u i₀ := mul_self_pos.mpr hi₀
  have hle : u i₀ * u i₀ ≤ ∑ i : Fin m, u i * u i :=
    Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ i₀)
  linarith

private lemma dot_sub_mul {m : ℕ} (u v : Fin m → ℚ) (c : ℚ) :
    dot u (fun i => v i - c * u i) = dot u v - c * normSq u := by
  unfold dot normSq
  calc
    ∑ i : Fin m, u i * (v i - c * u i)
        = ∑ i : Fin m, (u i * v i - c * (u i * u i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = (∑ i : Fin m, u i * v i) - ∑ i : Fin m, c * (u i * u i) := by rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin m, u i * v i) - c * ∑ i : Fin m, u i * u i := by rw [Finset.mul_sum]

private lemma normSq_lincomb {m : ℕ} (u v : Fin m → ℚ) (a b : ℚ) :
    normSq (fun i => a * u i + b * v i) =
      a ^ 2 * normSq u + 2 * a * b * dot u v + b ^ 2 * normSq v := by
  unfold normSq dot
  calc
    ∑ i : Fin m, (a * u i + b * v i) * (a * u i + b * v i)
        = ∑ i : Fin m, (a ^ 2 * (u i * u i) + 2 * a * b * (u i * v i) + b ^ 2 * (v i * v i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = (∑ i : Fin m, a ^ 2 * (u i * u i)) + (∑ i : Fin m, 2 * a * b * (u i * v i)) +
        (∑ i : Fin m, b ^ 2 * (v i * v i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = a ^ 2 * (∑ i : Fin m, u i * u i) + 2 * a * b * (∑ i : Fin m, u i * v i) +
        b ^ 2 * (∑ i : Fin m, v i * v i) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

private lemma normSq_sub_mul {m : ℕ} (u v : Fin m → ℚ) (c : ℚ) :
    normSq (fun i => v i - c * u i) = normSq v - 2 * c * dot u v + c ^ 2 * normSq u := by
  have h := normSq_lincomb u v (-c) 1
  have heq : (fun i => (-c) * u i + 1 * v i) = (fun i => v i - c * u i) := by
    funext i
    ring
  rw [heq] at h
  linarith

private lemma round_dot_bound {m : ℕ} {u : Fin m → ℚ} (v : Fin m → ℚ) (hu : 0 < normSq u) :
    let q : ℤ := ⌊dot u v / normSq u + 1 / 2⌋
    2 * |dot u (fun i => v i - (q : ℚ) * u i)| ≤ normSq u := by
  intro q
  rw [dot_sub_mul]
  have h1 : (q : ℚ) ≤ dot u v / normSq u + 1 / 2 := Int.floor_le _
  have h2 : dot u v / normSq u + 1 / 2 < (q : ℚ) + 1 := Int.lt_floor_add_one _
  have habs : |dot u v / normSq u - (q : ℚ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hmul : |dot u v / normSq u - (q : ℚ)| * normSq u ≤ (1 / 2) * normSq u :=
    mul_le_mul_of_nonneg_right habs (le_of_lt hu)
  have hrewrite : |dot u v / normSq u - (q : ℚ)| * normSq u = |dot u v - (q : ℚ) * normSq u| := by
    calc |dot u v / normSq u - (q : ℚ)| * normSq u
        = |dot u v / normSq u - (q : ℚ)| * |normSq u| := by rw [abs_of_pos hu]
      _ = |(dot u v / normSq u - (q : ℚ)) * normSq u| := (abs_mul _ _).symm
      _ = |dot u v - (q : ℚ) * normSq u| := by congr 1; field_simp [ne_of_gt hu]
  rw [hrewrite] at hmul
  linarith

private lemma lattice_normSq_lower_bound {m : ℕ} {b₁ b₂ v : Fin m → ℚ} {D : ℕ}
    (hD₁ : ∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₁ i = (z : ℚ))
    (hD₂ : ∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₂ i = (z : ℚ))
    (hv : inLattice b₁ b₂ v) (hv0 : v ≠ 0) (hDpos : 1 ≤ D) :
    1 ≤ (D : ℚ) ^ 2 * normSq v := by
  rcases hv with ⟨x, y, hxy⟩
  have hne : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  rcases hD₁ i₀ with ⟨z₁, hz₁⟩
  rcases hD₂ i₀ with ⟨z₂, hz₂⟩
  have hD0 : (D : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < D).ne'
  let z : ℤ := x * z₁ + y * z₂
  have hzv : (D : ℚ) * v i₀ = (z : ℚ) := by
    rw [hxy i₀]
    push_cast [z]
    calc
      (D : ℚ) * ((x : ℚ) * b₁ i₀ + (y : ℚ) * b₂ i₀)
          = (x : ℚ) * ((D : ℚ) * b₁ i₀) + (y : ℚ) * ((D : ℚ) * b₂ i₀) := by ring
      _ = (x : ℚ) * (z₁ : ℚ) + (y : ℚ) * (z₂ : ℚ) := by rw [hz₁, hz₂]
  have hz0 : z ≠ 0 := by
    intro h0
    have : (D : ℚ) * v i₀ = 0 := by
      rw [hzv, h0]
      simp
    rcases mul_eq_zero.mp this with hD' | hv'
    · exact hD0 hD'
    · exact hi₀ hv'
  have hzsq : (1 : ℤ) ≤ z * z := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    nlinarith [sq_abs z]
  have hzsqQ : (1 : ℚ) ≤ (z : ℚ) * (z : ℚ) := by
    exact_mod_cast hzsq
  have hterm : (1 : ℚ) ≤ (D : ℚ) ^ 2 * (v i₀ * v i₀) := by
    have hsq : (D : ℚ) ^ 2 * (v i₀ * v i₀) = ((D : ℚ) * v i₀) * ((D : ℚ) * v i₀) := by ring
    rw [hsq, hzv]
    exact hzsqQ
  have hsum : v i₀ * v i₀ ≤ normSq v := by
    unfold normSq dot
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i₀)
  have hDsq : 0 ≤ (D : ℚ) ^ 2 := sq_nonneg _
  nlinarith

private def SameLattice {m : ℕ} (b₁ b₂ u v : Fin m → ℚ) : Prop :=
  ∀ w : Fin m → ℚ, inLattice u v w ↔ inLattice b₁ b₂ w

private lemma sameLattice_refl {m : ℕ} (b₁ b₂ : Fin m → ℚ) : SameLattice b₁ b₂ b₁ b₂ :=
  fun _ => Iff.rfl

private lemma sameLattice_swap {m : ℕ} {b₁ b₂ u v : Fin m → ℚ} (h : SameLattice b₁ b₂ u v) :
    SameLattice b₁ b₂ v u := by
  intro w
  rw [← h w]
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨y, x, fun i => by rw [hxy i]; ring⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨y, x, fun i => by rw [hxy i]; ring⟩

private lemma sameLattice_sub_mul {m : ℕ} {b₁ b₂ u v : Fin m → ℚ} (q : ℤ)
    (h : SameLattice b₁ b₂ u v) :
    SameLattice b₁ b₂ u (fun i => v i - (q : ℚ) * u i) := by
  intro w
  rw [← h w]
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨x - y * q, y, fun i => ?_⟩
    rw [hxy i]
    push_cast
    ring
  · rintro ⟨x, y, hxy⟩
    refine ⟨x + y * q, y, fun i => ?_⟩
    rw [hxy i]
    push_cast
    ring

private def LinIndep {m : ℕ} (u v : Fin m → ℚ) : Prop :=
  ∀ c₁ c₂ : ℚ, (∀ i : Fin m, c₁ * u i + c₂ * v i = 0) → c₁ = 0 ∧ c₂ = 0

private lemma linIndep_swap {m : ℕ} {u v : Fin m → ℚ} (h : LinIndep u v) : LinIndep v u := by
  intro c₁ c₂ hc
  have h' := h c₂ c₁ (fun i => by linarith [hc i])
  exact ⟨h'.2, h'.1⟩

private lemma linIndep_sub_mul {m : ℕ} {u v : Fin m → ℚ} (q : ℤ) (h : LinIndep u v) :
    LinIndep u (fun i => v i - (q : ℚ) * u i) := by
  intro c₁ c₂ hc
  have h' := h (c₁ - c₂ * (q : ℚ)) c₂ (fun i => by linarith [hc i])
  exact ⟨by rw [h'.2] at h'; linarith [h'.1], h'.2⟩

private lemma fst_ne_zero_of_linIndep {m : ℕ} {u v : Fin m → ℚ} (h : LinIndep u v) : u ≠ 0 := by
  intro hu
  have := h 1 0 (fun i => by simp [hu])
  norm_num at this

private lemma snd_ne_zero_of_linIndep {m : ℕ} {u v : Fin m → ℚ} (h : LinIndep u v) : v ≠ 0 :=
  fst_ne_zero_of_linIndep (linIndep_swap h)

private lemma gauss_shortest {m : ℕ} {b₁ b₂ u v : Fin m → ℚ}
    (hsame : SameLattice b₁ b₂ u v)
    (hind : LinIndep u v)
    (hle : normSq u ≤ normSq v)
    (hred : 2 * |dot u v| ≤ normSq u) :
    isShortestNonzero b₁ b₂ u := by
  have hu_in : inLattice b₁ b₂ u := (hsame u).mp ⟨1, 0, fun i => by simp⟩
  have hu_ne : u ≠ 0 := fst_ne_zero_of_linIndep hind
  refine ⟨hu_in, hu_ne, ?_⟩
  intro w hw hw0
  rcases (hsame w).mpr hw with ⟨x, y, hxy⟩
  have hw_eq : w = fun i => (x : ℚ) * u i + (y : ℚ) * v i := funext hxy
  rw [hw_eq, normSq_lincomb]
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hw0
    funext i
    simp [hxy i, h.1, h.2]
  have hu_nonneg : 0 ≤ normSq u := normSq_nonneg u
  have habs_prod : -(2 * |(x : ℚ)| * |(y : ℚ)| * |dot u v|) ≤ 2 * (x : ℚ) * (y : ℚ) * dot u v := by
    have h1 : -( |(x : ℚ) * (y : ℚ) * dot u v| ) ≤ (x : ℚ) * (y : ℚ) * dot u v :=
      neg_abs_le _
    rw [abs_mul, abs_mul] at h1
    linarith
  have hxy_bound : 2 * |(x : ℚ)| * |(y : ℚ)| * |dot u v| ≤ |(x : ℚ)| * |(y : ℚ)| * normSq u := by
    have hnonneg : 0 ≤ |(x : ℚ)| * |(y : ℚ)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hquad :
      (x : ℚ) ^ 2 * normSq u + 2 * (x : ℚ) * (y : ℚ) * dot u v + (y : ℚ) ^ 2 * normSq v
        ≥ ((x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2) * normSq u := by
    have hysq : (y : ℚ) ^ 2 * normSq u ≤ (y : ℚ) ^ 2 * normSq v :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    nlinarith
  have hcoeff : (1 : ℚ) ≤ (x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2 := by
    have hxsq : (x : ℚ) ^ 2 = |(x : ℚ)| ^ 2 := (sq_abs _).symm
    have hysq : (y : ℚ) ^ 2 = |(y : ℚ)| ^ 2 := (sq_abs _).symm
    rw [hxsq, hysq]
    by_cases hx0 : x = 0
    · rcases hxy_ne with h1 | hy0
      · exact (h1 hx0).elim
      · have hy1 : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
        have hy1Q : (1 : ℚ) ≤ |(y : ℚ)| := by exact_mod_cast hy1
        simp [hx0]
        nlinarith
    · by_cases hy0 : y = 0
      · have hx1 : (1 : ℤ) ≤ |x| := Int.one_le_abs hx0
        have hx1Q : (1 : ℚ) ≤ |(x : ℚ)| := by exact_mod_cast hx1
        simp [hy0]
        nlinarith
      · have hx1 : (1 : ℤ) ≤ |x| := Int.one_le_abs hx0
        have hy1 : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
        have hx1Q : (1 : ℚ) ≤ |(x : ℚ)| := by exact_mod_cast hx1
        have hy1Q : (1 : ℚ) ≤ |(y : ℚ)| := by exact_mod_cast hy1
        nlinarith [sq_nonneg (|(x : ℚ)| - |(y : ℚ)|)]
  nlinarith

private lemma contraction_factor {m : ℕ} {a b : Fin m → ℚ}
    (ha_pos : 0 < normSq a)
    (hred_ab : 2 * |dot a b| ≤ normSq b)
    (hlt_ab : normSq a < normSq b) :
    let q : ℤ := ⌊dot a b / normSq a + 1 / 2⌋
    let v' : Fin m → ℚ := fun i => b i - (q : ℚ) * a i
    normSq v' < normSq a → 3 * normSq a ≤ normSq b := by
  intro q v' hlt_v'
  have hred_av' : 2 * |dot a v'| ≤ normSq a := round_dot_bound b ha_pos
  have hq0 : q ≠ 0 := by
    intro h0
    have hv' : v' = b := by
      funext i
      simp [v', h0]
    rw [hv'] at hlt_v'
    linarith
  have hq1 : q ≠ 1 := by
    intro h1
    have hnorm : normSq v' = normSq b - 2 * dot a b + normSq a := by
      have h := normSq_sub_mul a b (q : ℚ)
      simp only [v', h1, Int.cast_one] at h ⊢
      linarith
    have hab : 2 * dot a b ≤ normSq b := by linarith [le_abs_self (dot a b)]
    linarith
  have hqm1 : q ≠ -1 := by
    intro hm1
    have hnorm : normSq v' = normSq b + 2 * dot a b + normSq a := by
      have h := normSq_sub_mul a b (q : ℚ)
      simp only [v', hm1, Int.cast_neg, Int.cast_one] at h ⊢
      linarith
    have hab : -(2 * dot a b) ≤ normSq b := by linarith [neg_le_abs (dot a b)]
    linarith
  have hq_ge2 : (2 : ℤ) ≤ |q| := by
    rcases le_or_gt 0 q with hq | hq
    · rw [abs_of_nonneg hq]; omega
    · rw [abs_of_neg hq]; omega
  have hq_ge2Q : (2 : ℚ) ≤ |(q : ℚ)| := by exact_mod_cast hq_ge2
  have hdot_v' : dot a v' = dot a b - (q : ℚ) * normSq a := dot_sub_mul a b (q : ℚ)
  rw [hdot_v'] at hred_av'
  have htri : |(q : ℚ)| * normSq a - |dot a b| ≤ |dot a b - (q : ℚ) * normSq a| := by
    have h1 : |(q : ℚ) * normSq a| - |dot a b| ≤ |(q : ℚ) * normSq a - dot a b| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos ha_pos, abs_sub_comm] at h1
    exact h1
  nlinarith

private lemma gaussReduce_invariant {m : ℕ} {b₁ b₂ : Fin m → ℚ} {D : ℕ}
    (hDpos : 1 ≤ D)
    (hD₁ : ∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₁ i = (z : ℚ))
    (hD₂ : ∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₂ i = (z : ℚ)) :
    ∀ k : ℕ, ∀ a b : Fin m → ℚ,
      SameLattice b₁ b₂ a b →
      LinIndep a b →
      2 * |dot a b| ≤ normSq b →
      normSq a < normSq b →
      (D : ℚ) ^ 2 * normSq b < (3 : ℚ) ^ (k + 1) →
      let res := gaussReduce (k + 1) a b
      SameLattice b₁ b₂ res.1 res.2 ∧
      LinIndep res.1 res.2 ∧
      normSq res.1 ≤ normSq res.2 ∧
      2 * |dot res.1 res.2| ≤ normSq res.1 := by
  intro k
  induction k with
  | zero =>
    intro a b hsame hind hred_ab hlt_ab hbound
    simp only [gaussReduce]
    set q : ℤ := ⌊dot a b / normSq a + 1 / 2⌋
    set v' : Fin m → ℚ := fun i => b i - (q : ℚ) * a i
    have ha_ne : a ≠ 0 := fst_ne_zero_of_linIndep hind
    have ha_pos : 0 < normSq a := normSq_pos_of_ne_zero ha_ne
    have hred_av' : 2 * |dot a v'| ≤ normSq a := round_dot_bound b ha_pos
    by_cases hle : normSq a ≤ normSq v'
    · rw [if_pos hle]
      exact ⟨sameLattice_sub_mul q hsame, linIndep_sub_mul q hind, hle, hred_av'⟩
    · exfalso
      have hlt_v' : normSq v' < normSq a := lt_of_not_ge hle
      have h3 : 3 * normSq a ≤ normSq b := contraction_factor ha_pos hred_ab hlt_ab hlt_v'
      have ha_in : inLattice b₁ b₂ a := (hsame a).mp ⟨1, 0, fun i => by simp⟩
      have hlb : 1 ≤ (D : ℚ) ^ 2 * normSq a := lattice_normSq_lower_bound hD₁ hD₂ ha_in ha_ne hDpos
      have hDsq : 0 ≤ (D : ℚ) ^ 2 := sq_nonneg _
      have h3' : 3 * ((D : ℚ) ^ 2 * normSq a) ≤ (D : ℚ) ^ 2 * normSq b := by nlinarith
      norm_num at hbound
      linarith
  | succ k ih =>
    intro a b hsame hind hred_ab hlt_ab hbound
    simp only [gaussReduce]
    set q : ℤ := ⌊dot a b / normSq a + 1 / 2⌋
    set v' : Fin m → ℚ := fun i => b i - (q : ℚ) * a i
    have ha_ne : a ≠ 0 := fst_ne_zero_of_linIndep hind
    have ha_pos : 0 < normSq a := normSq_pos_of_ne_zero ha_ne
    have hred_av' : 2 * |dot a v'| ≤ normSq a := round_dot_bound b ha_pos
    by_cases hle : normSq a ≤ normSq v'
    · rw [if_pos hle]
      exact ⟨sameLattice_sub_mul q hsame, linIndep_sub_mul q hind, hle, hred_av'⟩
    · rw [if_neg hle]
      have hlt_v' : normSq v' < normSq a := lt_of_not_ge hle
      have h3 : 3 * normSq a ≤ normSq b := contraction_factor ha_pos hred_ab hlt_ab hlt_v'
      have hbound' : (D : ℚ) ^ 2 * normSq a < (3 : ℚ) ^ (k + 1) := by
        have hDsq : 0 ≤ (D : ℚ) ^ 2 := sq_nonneg _
        have hpow : (3 : ℚ) ^ (k + 1 + 1) = 3 * (3 : ℚ) ^ (k + 1) := by ring
        nlinarith
      have hred_v'a : 2 * |dot v' a| ≤ normSq a := by
        rw [dot_comm]
        exact hred_av'
      exact ih v' a (sameLattice_swap (sameLattice_sub_mul q hsame))
        (linIndep_swap (linIndep_sub_mul q hind)) hred_v'a hlt_v' hbound'

end OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia

open OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia in
theorem OMA.solution :
    type_of% @OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia.main := by
  intro m b₁ b₂ D K hind hDpos hD₁ hD₂ hbound
  have hb₁_ne : b₁ ≠ 0 := fst_ne_zero_of_linIndep hind
  have hb₁_pos : 0 < normSq b₁ := normSq_pos_of_ne_zero hb₁_ne
  have hlb : 1 ≤ (D : ℚ) ^ 2 * normSq b₁ :=
    lattice_normSq_lower_bound hD₁ hD₂ ⟨1, 0, fun i => by simp⟩ hb₁_ne hDpos
  have hKpos : 1 ≤ K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0] at hbound
    norm_num at hbound
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [gaussReduce]
  set q₀ : ℤ := ⌊dot b₁ b₂ / normSq b₁ + 1 / 2⌋
  set v₁ : Fin m → ℚ := fun i => b₂ i - (q₀ : ℚ) * b₁ i
  have hred₁ : 2 * |dot b₁ v₁| ≤ normSq b₁ := round_dot_bound b₂ hb₁_pos
  by_cases hle : normSq b₁ ≤ normSq v₁
  · simp only [hle, ↓reduceIte]
    exact gauss_shortest (sameLattice_sub_mul q₀ (sameLattice_refl b₁ b₂))
      (linIndep_sub_mul q₀ hind) hle hred₁
  · simp only [hle, ↓reduceIte]
    have hlt : normSq v₁ < normSq b₁ := lt_of_not_ge hle
    have hred₁' : 2 * |dot v₁ b₁| ≤ normSq b₁ := by
      rw [dot_comm]
      exact hred₁
    have hinv := gaussReduce_invariant hDpos hD₁ hD₂ k v₁ b₁
      (sameLattice_swap (sameLattice_sub_mul q₀ (sameLattice_refl b₁ b₂)))
      (linIndep_swap (linIndep_sub_mul q₀ hind))
      hred₁' hlt hbound
    exact gauss_shortest hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
