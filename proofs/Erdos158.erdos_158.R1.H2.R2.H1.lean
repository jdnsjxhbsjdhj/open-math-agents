import OMAReductions.R_Erdos158_erdos_158_R1_H2_R2

/-! A weighted prefix estimate for the number of close pairs. -/
open Set Real Filter

namespace CloseCount

private def pairs (A : Set ℕ) (D n : ℕ) :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 < n ∧ p.2 < p.1 + D}

private lemma step (A : Set ℕ) (D n : ℕ) :
    ∃ b : ℝ, ((A ∩ Iio (n+D)).ncard : ℝ) = (A ∩ Iio n).ncard + b ∧
      4 * (pairs A D n).ncard + b^2 ≤ 4 * ((pairs A D (n+D)).ncard : ℝ) + 1 := by
  let B := A ∩ Ico n (n+D)
  let Q := {p : ℕ × ℕ | p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2}
  have fb : B.Finite := (finite_Ico _ _).subset inter_subset_right
  have fq : Q.Finite := (fb.prod fb).subset fun _ h => ⟨h.1,h.2.1⟩
  have fp (m : ℕ) : (pairs A D m).Finite :=
    ((finite_Iio m).prod (finite_Iio m)).subset fun _ h =>
      ⟨h.2.2.1.trans h.2.2.2.1, h.2.2.2.1⟩
  refine ⟨B.ncard, ?_, ?_⟩
  · have e : A ∩ Iio (n+D) = (A ∩ Iio n) ∪ B := by
      ext x
      simp only [B, mem_inter_iff, mem_Iio, mem_union, mem_Ico]
      grind
    have d : Disjoint (A ∩ Iio n) B :=
      disjoint_left.mpr fun _ h k => (not_lt_of_ge k.2.1) h.2
    rw [e, ncard_union_eq d ((finite_Iio n).subset inter_subset_right) fb, Nat.cast_add]
  have sub : pairs A D n ∪ Q ⊆ pairs A D (n+D) := by
    rintro ⟨x,y⟩ (h|h)
    · exact ⟨h.1,h.2.1,h.2.2.1,lt_of_lt_of_le h.2.2.2.1 (Nat.le_add_right _ _),h.2.2.2.2⟩
    · exact ⟨h.1.1,h.2.1.1,h.2.2,h.2.1.2.2,
        lt_of_lt_of_le h.2.1.2.2 (Nat.add_le_add_right h.1.2.1 D)⟩
  have d : Disjoint (pairs A D n) Q :=
    disjoint_left.mpr fun _ h k => (not_lt_of_ge k.2.1.2.1) h.2.2.2.1
  have hp := ncard_le_ncard sub (fp _)
  rw [ncard_union_eq d (fp _) fq] at hp
  let T := Prod.swap '' Q
  let U := (fun x => (x,x)) '' B
  have cover : B ×ˢ B ⊆ Q ∪ T ∪ U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rcases lt_trichotomy x y with h|rfl|h
    · exact Or.inl (Or.inl ⟨hx,hy,h⟩)
    · exact Or.inr ⟨x,hx,rfl⟩
    · exact Or.inl (Or.inr ⟨(y,x),⟨hy,hx,h⟩,rfl⟩)
  have ht : T.ncard ≤ Q.ncard := ncard_image_le fq
  have hu : U.ncard ≤ B.ncard := ncard_image_le fb
  have hb := (ncard_le_ncard cover ((fq.union (fq.image _)).union (fb.image _))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add ((ncard_union_le _ _).trans
      (Nat.add_le_add_left ht _)) hu))
  rw [ncard_prod] at hb
  have h1 : (B.ncard : ℝ) * B.ncard ≤ Q.ncard + Q.ncard + (B.ncard : ℝ) := by exact_mod_cast hb
  have h2 : ((pairs A D n).ncard : ℝ) + Q.ncard ≤ (pairs A D (n+D)).ncard := by exact_mod_cast hp
  nlinarith [sq_nonneg ((B.ncard : ℝ) - 1)]

private lemma advance (K x y S b : ℝ) (hk : 0 < K) (hx : 0 < x) (hy : 0 < y)
    (he : y^2 = x^2 + 1) (hs : 2*K*x ≤ S) :
    2*K*(S+b)/y + K^2/y^2 ≤ 2*K*S/x + b^2 := by
  have hxy : x ≤ y := by nlinarith
  have h : 2*K^2/y^2 ≤ 2*K*S/x - 2*K*S/y := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hy.le (sub_nonneg.mpr hxy)),
      mul_le_mul_of_nonneg_left (show 1 ≤ 2*y*(y-x) by nlinarith [sq_nonneg (y-x)])
        (mul_nonneg hk.le hx.le)]
  have hb : 2*K*b/y ≤ b^2 + K^2/y^2 := by
    field_simp
    nlinarith [sq_nonneg (b*y-K)]
  rw [mul_add, add_div]
  rw [mul_div_assoc] at h
  linarith

private lemma logStep (t : ℝ) (ht : 1 ≤ t) :
    log (t+1) - log t ≤ 2/(t+1) := by
  have h : 0 < t := by linarith
  rw [← log_div (by positivity) h.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith

private lemma estimate (A : Set ℕ) (D : ℕ) (K : ℝ) (hk : 0 < K)
    (hs : ∀ i : ℕ, 1 ≤ i → i ≤ D → 2*K*√(i : ℝ) ≤ (A ∩ Iio (i*D)).ncard)
    (i : ℕ) (hi : 1 ≤ i) (hd : i ≤ D) :
    2*K*((A ∩ Iio (i*D)).ncard : ℝ)/√(i : ℝ) + K^2/2 * log i ≤
      4*((pairs A D (i*D)).ncard : ℝ) + i + K^2 := by
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨b,hb,hp⟩ := step A D 0
    simp at hb
    rw [zero_add] at hp
    simp only [one_mul, Nat.cast_one, sqrt_one, div_one, log_one, mul_zero, add_zero]
    rw [hb]
    nlinarith [sq_nonneg (K-b), Nat.cast_nonneg (α := ℝ) (pairs A D 0).ncard]
  | succ i hi ih =>
    have hid : i ≤ D := by omega
    obtain ⟨b,hb,hp⟩ := step A D (i*D)
    have ht : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have ht' : (0 : ℝ) < i := by linarith
    have ha := advance K √(i : ℝ) √((i : ℝ)+1) _ b hk (by positivity) (by positivity)
      (by rw [sq_sqrt (by positivity), sq_sqrt ht'.le]) (hs i hi hid)
    rw [sq_sqrt (by positivity)] at ha
    have hl := mul_le_mul_of_nonneg_left (logStep i ht) (sq_nonneg K)
    rw [← mul_div_assoc, mul_comm (K^2) 2, mul_div_assoc] at hl
    rw [Nat.succ_mul, hb, Nat.cast_succ]
    linarith only [ha, hl, hp, ih hid]

end CloseCount

open CloseCount

theorem OMA.solution : OMA.R_Erdos158_erdos_158_R1_H2_R2.H1 := by
  intro c hc
  refine ⟨c^2/64, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (ht.eventually (eventually_ge_atTop ((1+c^2/4)/(c^2/16))))
  refine ⟨max 1 m, ?_⟩
  intro D hD A hA
  obtain ⟨hd,hmD⟩ := max_le_iff.mp hD
  have hd' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from hd)
  let K := c * √(D : ℝ) / 2
  have hk : 0 < K := by unfold K; positivity
  have hs (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ D) :
      2*K*√(i : ℝ) ≤ (A ∩ Iio (i*D)).ncard := by
    have h := hA i hi hid
    have hi' : 0 < i := hi
    rw [neg_div, Real.rpow_neg (by positivity), ← sqrt_eq_rpow, ← div_eq_mul_inv] at h
    have h' := (le_div_iff₀ (by positivity : 0 < √((i*D : ℕ) : ℝ))).mp h
    rw [Nat.cast_mul, sqrt_mul (by positivity)] at h'
    unfold K
    linarith
  have h := estimate A D K hk hs D hd le_rfl
  have hk2 : K^2 = c^2 * D / 4 := by
    unfold K
    rw [div_pow, mul_pow, sq_sqrt hd'.le]
    ring
  rw [hk2] at h
  have hu := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < c^2/16)).mp (hm D hmD)) hd'.le
  rw [sq D]
  change c^2/64 * D * log D ≤ ((pairs A D (D*D)).ncard : ℝ)
  linarith only [hu, h, show 0 ≤ 2*K*((A ∩ Iio (D*D)).ncard : ℝ)/√(D : ℝ) by positivity]
