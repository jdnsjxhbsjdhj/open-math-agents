import OMAReductions.R_Erdos483_erdos_483_R2

-- Reduction Erdos483.erdos_483.R2.H1.R1 of step Erdos483.erdos_483.R2.H1
-- Credit: @Falcury

namespace OMA.R_Erdos483_erdos_483_R2_H1_R1

/-
Averaging translates of independent sets allows avoiding a color class
at the cost of the reciprocal of its independence ratio. Here we permit
arbitrary signed vectors instead of indicator functions. Autocorrelations
can vanish through cancellation. Centering, multiplying and minimizing
the retained palette give a simultaneous obstruction for every subpalette.
-/
open Erdos483 Finset

section
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma corr_shift (a : G → ℝ) (x y : G) :
    (∑ t, a (t + (x-y)) * a t) = ∑ t, a (t+x) * a (t+y) := by
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun t => a (t+(x-y)) * a t)]
  refine sum_congr rfl fun t _ => ?_
  change a (t+y+(x-y)) * a (t+y) = _
  rw [show t+y+(x-y)=t+x by abel]

lemma corr_mass (f a : G → ℝ) :
    (∑ d, f d * ∑ t, a (t+d) * a t) =
      ∑ x, ∑ y, f (x-y) * a x * a y := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (f := fun x y => f (x-y) * a x * a y)]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun x => f (x-y) * a x * a y)]
  refine sum_congr rfl fun x _ => ?_
  change f x * (a (y+x) * a y) = f (y+x-y) * a (y+x) * a y
  rw [show y+x-y=x by abel,mul_assoc]

lemma corr_pos (f a : G → ℝ)
    (hp : ∀ b : G → ℝ, 0 ≤ ∑ x, ∑ y, f (x-y) * b x * b y)
    (b : G → ℝ) :
    0 ≤ ∑ x, ∑ y, (f (x-y) * ∑ t, a (t + (x-y)) * a t) * b x * b y := by
  have eq (x y : G) :
      (f (x-y) * ∑ t, a (t + (x-y)) * a t) * b x * b y =
      ∑ t, f (x-y) * (a (t+x) * b x) * (a (t+y) * b y) := by
    rw [corr_shift, mul_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [eq]
  have h (x : G) : (∑ y, ∑ t, f (x-y) * (a (t+x) * b x) * (a (t+y) * b y)) =
      ∑ t, ∑ y, f (x-y) * (a (t+x) * b x) * (a (t+y) * b y) := sum_comm
  simp_rw [h]
  rw [sum_comm]
  exact sum_nonneg fun t _ => hp (fun x => a (t+x) * b x)

/-- Testing the quadratic form on a centered vector bounds the loss of
mass under multiplication by its autocorrelation. -/
lemma corr_bound (f a : G → ℝ)
    (hp : ∀ b : G → ℝ, 0 ≤ ∑ x, ∑ y, f (x-y) * b x * b y) :
    (∑ x, f x) * (∑ x, a x)^2 ≤
      (Fintype.card G : ℝ) * ∑ d, f d * ∑ t, a (t+d) * a t := by
  let m := (Fintype.card G : ℝ)
  let s := ∑ x, a x
  have hm : 0 < m := by unfold m; positivity
  have row (x : G) : (∑ y, f (x-y)) = ∑ z, f z :=
    (Equiv.subLeft x).sum_comp f
  have col (y : G) : (∑ x, f (x-y)) = ∑ z, f z :=
    (Equiv.subRight y).sum_comp f
  have first : (∑ x, ∑ y, f (x-y) * a x) = (∑ z, f z) * s := by
    simp_rw [← sum_mul, row]
    exact (mul_sum _ _ _).symm
  have second : (∑ x, ∑ y, f (x-y) * a y) = (∑ z, f z) * s := by
    rw [sum_comm]
    simp_rw [← sum_mul, col]
    exact (mul_sum _ _ _).symm
  have total : (∑ x, ∑ y, f (x-y)) = m * ∑ z, f z := by
    simp only [row,sum_const,card_univ,nsmul_eq_mul,m]
  have eq (x y : G) : f (x-y) * (m * a x - s) * (m * a y - s) =
      m^2 * (f (x-y) * a x * a y) - (m*s) * (f (x-y) * a x) -
      (m*s) * (f (x-y) * a y) + s^2 * f (x-y) := by ring
  have z := hp (fun x => m * a x - s)
  simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at z
  rw [first,second,total] at z
  rw [corr_mass]
  apply le_of_mul_le_mul_left _ hm
  change m * ((∑ x, f x) * s^2) ≤ m * (m * _)
  linarith only [z]

end

/-- A retained palette can be made expensive for *all* signed
autocorrelation tests simultaneously. The function f is a certificate
that the omitted colors have been removed at low cost. -/
lemma extract {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}
    (c : G → Fin k) (D : ℕ) (hd : 2 ≤ D) :
    ∃ (P : Finset (Fin k)) (f : G → ℝ), 0 < f 0 ∧
      (∀ x, x ≠ 0 → c x ∉ P → f x = 0) ∧
      (∀ b : G → ℝ, 0 ≤ ∑ x, ∑ y, f (x-y) * b x * b y) ∧
      (Fintype.card G : ℝ) * f 0 ≤ (D : ℝ)^(k-P.card) * ∑ x, f x ∧
      ∀ T : Finset (Fin k), T ⊆ P → T.Nonempty → ∀ a : G → ℝ,
        0 < (∑ x, a x * a x) →
        (∀ x, x ≠ 0 → c x ∈ T → (∑ t, a (t+x) * a t) = 0) →
        (D : ℝ)^T.card * (∑ x, a x)^2 < (Fintype.card G : ℝ) * ∑ x, a x * a x := by
  classical
  let m := (Fintype.card G : ℝ)
  let good := fun (P : Finset (Fin k)) (f : G → ℝ) =>
    0 < f 0 ∧ (∀ x, x ≠ 0 → c x ∉ P → f x = 0) ∧
    (∀ b : G → ℝ, 0 ≤ ∑ x, ∑ y, f (x-y) * b x * b y) ∧
    m * f 0 ≤ (D:ℝ)^(k-P.card) * ∑ x, f x
  let S := (univ : Finset (Finset (Fin k))).filter (fun P => ∃ f, good P f)
  have st : univ ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun _ => 1, by norm_num, by simp, ?_, ?_⟩
    · intro b
      simp only [one_mul,← mul_sum,← sum_mul]
      exact mul_self_nonneg _
    · simp [m]
  obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image S Finset.card ⟨_,st⟩
  obtain ⟨f,hf,hz,hp,hb⟩ := (mem_filter.mp hP).2
  refine ⟨P,f,hf,hz,hp,hb,?_⟩
  intro T ts nt a ha van
  by_contra! h
  let g := fun d => f d * ∑ t, a (t+d) * a t
  have g0 : g 0 = f 0 * ∑ x, a x * a x := by simp [g]
  have hm : 0 < m := by unfold m; positivity
  have hd' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have sm : 0 < ∑ x, f x := by
    by_contra! he
    exact (not_lt.mpr ((hb.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he))))
      (mul_pos hm hf)
  have new : P \ T ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,g,?_,?_,corr_pos f a hp,?_⟩
    · rw [g0]; exact mul_pos hf ha
    · intro x hx ho
      by_cases ct : c x ∈ T
      · simp [g,van x hx ct]
      have cp : c x ∉ P := fun hi => ho (mem_sdiff.mpr ⟨hi,ct⟩)
      simp [g,hz x hx cp]
    · have ck : P.card ≤ k := by simpa using card_le_univ P
      have exp : k - (P \ T).card = k - P.card + T.card := by
        rw [card_sdiff_of_subset ts]
        have := card_le_card ts
        omega
      rw [g0,exp,pow_add]
      have cb : (∑ x, f x) * (∑ x, a x)^2 ≤ m * ∑ d, g d := corr_bound f a hp
      apply le_of_mul_le_mul_left _ hm
      calc
        _ = (m * f 0) * (m * ∑ x, a x * a x) := by ring
        _ ≤ ((D:ℝ)^(k-P.card) * ∑ x, f x) *
            ((D:ℝ)^T.card * (∑ x, a x)^2) :=
          mul_le_mul hb h (mul_pos hm ha).le (by positivity)
        _ = ((D:ℝ)^(k-P.card) * (D:ℝ)^T.card) *
            ((∑ x, f x) * (∑ x, a x)^2) := by ring
        _ ≤ ((D:ℝ)^(k-P.card) * (D:ℝ)^T.card) * (m * ∑ d, g d) :=
          mul_le_mul_of_nonneg_left cb (by positivity)
        _ = _ := by ring
  have ineq := hmin _ new
  rw [card_sdiff_of_subset ts] at ineq
  have := card_le_card ts
  have := card_pos.mpr nt
  omega

/-- Lift the interval to a symmetric cyclic coloring. A suggested map uses
the original colors on both 1,...,N and their negatives. Give the middle
third N+1,...,2N a single fresh color. The value at zero is irrelevant. -/
def H1 : Prop :=
  ∀ k N : ℕ, 0 < k → 0 < N → ¬ Forces k N →
    ∃ c : ZMod (3*N+1) → Fin (k+1), (∀ x, c (-x) = c x) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → c x = c y → c y ≠ c (x+y)

/-- The remaining cyclic spectral estimate. The retained palette P is
expensive for every real autocorrelation test, even allowing cancellations.
For indicators, the last premise bounds the size of every set avoiding T
in its nonzero differences by strictly less than |G| / D^|T|. The function
f witnesses cheap removal of the complementary palette. -/
def H2 : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∀ (N k : ℕ), 0 < N → 0 < k →
    let G := ZMod (3*N+1)
    ∀ c : G → Fin k, (∀ x, c (-x) = c x) →
      (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → c x = c y → c y ≠ c (x+y)) →
      ∀ (P : Finset (Fin k)) (f : G → ℝ), P.Nonempty → 0 < f 0 →
      (∀ x, x ≠ 0 → c x ∉ P → f x = 0) →
      (∀ b : G → ℝ, 0 ≤ ∑ x, ∑ y, f (x-y) * b x * b y) →
      (Fintype.card G : ℝ) * f 0 ≤ (D : ℝ)^(k-P.card) * (∑ x, f x) →
      (∀ T : Finset (Fin k), T ⊆ P → T.Nonempty → ∀ a : G → ℝ,
        0 < (∑ x, a x * a x) →
        (∀ x, x ≠ 0 → c x ∈ T → (∑ t, a (t+x) * a t) = 0) →
        (D : ℝ)^T.card * (∑ x, a x)^2 < (Fintype.card G : ℝ) * ∑ x, a x * a x) →
      (∑ x, f x) ≤ (D : ℝ)^k * f 0

theorem main : H1 → H2 → OMA.R_Erdos483_erdos_483_R2.H1 := by
  intro lift bound
  obtain ⟨D,hd,h⟩ := bound
  have hd1 : (1:ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  refine ⟨(D:ℝ)^5,by positivity,?_⟩
  intro k hk _
  let N := D^(4*k)
  have hn : 0 < N := by unfold N; positivity
  refine ⟨N,?_,?_⟩
  · unfold N
    rw [Nat.cast_pow,← pow_mul]
    exact pow_lt_pow_right₀ hd1 (by omega)
  by_contra fail
  obtain ⟨c,cs,free⟩ := lift k N (by omega) hn fail
  obtain ⟨P,f,hf,hz,hp,mass,hard⟩ := extract c D hd
  have small : (∑ x, f x) ≤ (D:ℝ)^(k+1) * f 0 := by
    rcases P.eq_empty_or_nonempty with hP|hP
    · have eq : (∑ x, f x) = f 0 := by
        apply Fintype.sum_eq_single 0
        intro x hx
        exact hz x hx (by simp [hP])
      rw [eq]
      exact le_mul_of_one_le_left hf.le (one_le_pow₀ hd1.le)
    exact h N (k+1) hn (by omega) c cs free P f hP hf hz hp mass hard
  have le : (Fintype.card (ZMod (3*N+1)) : ℝ) ≤ (N:ℝ) := by
    apply le_of_mul_le_mul_right _ hf
    calc
      _ ≤ _ := mass
      _ ≤ (D:ℝ)^(k+1-P.card) * ((D:ℝ)^(k+1) * f 0) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_add]
        apply mul_le_mul_of_nonneg_right _ hf.le
        unfold N
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ hd1.le (by omega)
  rw [ZMod.card] at le
  have : 3*N+1 ≤ N := by exact_mod_cast le
  omega

end OMA.R_Erdos483_erdos_483_R2_H1_R1
