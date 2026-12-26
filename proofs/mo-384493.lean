import OMAStatements.S_mo_384493
import Mathlib

namespace Mo384493Helpers
open OMA.S_mo_384493 Polynomial

variable {S : Set Pt} {f g : Pt → ℂ}

lemma reg_const (c : ℂ) : IsRegular S (fun _ => c) :=
  ⟨⟨MvPolynomial.C c, 1, fun z _ => by simp⟩, fun _ _ _ _ _ _ => rfl⟩

lemma reg_add (hf : IsRegular S f) (hg : IsRegular S g) : IsRegular S (fun z => f z + g z) := by
  obtain ⟨⟨A, B, h⟩, h'⟩ := hf
  obtain ⟨⟨A2, B2, k⟩, k'⟩ := hg
  refine ⟨⟨A * B2 + B * A2, B * B2, fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h z hz
    obtain ⟨k1, k2⟩ := k z hz
    refine ⟨by simpa using ⟨h1, k1⟩, ?_⟩
    simp only [h2, k2, map_add, map_mul]
    exact div_add_div _ _ h1 k1
  · simp only [h' z hz s t hs ht, k' z hz s t hs ht]

lemma reg_mul (hf : IsRegular S f) (hg : IsRegular S g) : IsRegular S (fun z => f z * g z) := by
  obtain ⟨⟨A, B, h⟩, h'⟩ := hf
  obtain ⟨⟨A2, B2, k⟩, k'⟩ := hg
  refine ⟨⟨A * A2, B * B2, fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h z hz
    obtain ⟨k1, k2⟩ := k z hz
    refine ⟨by simpa using ⟨h1, k1⟩, ?_⟩
    simp only [h2, k2, map_mul]
    exact div_mul_div_comm _ _ _ _
  · simp only [h' z hz s t hs ht, k' z hz s t hs ht]

lemma reg_neg (hf : IsRegular S f) : IsRegular S (fun z => -f z) := by
  simpa using reg_mul (reg_const (-1)) hf

lemma reg_inv (hf : IsRegular S f) (h0 : ∀ z ∈ S, f z ≠ 0) : IsRegular S (fun z => (f z)⁻¹) := by
  obtain ⟨⟨A, B, h⟩, h'⟩ := hf
  refine ⟨⟨B, A, fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h z hz
    have := h0 z hz
    refine ⟨fun h3 => this (by rw [h2, h3, zero_div]), ?_⟩
    simp only [h2, inv_div]
  · simp only [h' z hz s t hs ht]

lemma reg_pow (hf : IsRegular S f) (n : ℕ) : IsRegular S (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using reg_const (S := S) 1
  | succ n ih => simpa only [pow_succ] using reg_mul ih hf

lemma reg_zpow (hf : IsRegular S f) (h0 : ∀ z ∈ S, f z ≠ 0) (a : ℤ) :
    IsRegular S (fun z => f z ^ a) := by
  cases a with
  | ofNat n => simpa using reg_pow hf n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact reg_inv (reg_pow hf _) fun z hz => pow_ne_zero _ (h0 z hz)

lemma reg_poly (hf : IsRegular S f) (Q : ℂ[X]) : IsRegular S (fun z => Q.eval (f z)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using reg_add hp hq
  | monomial n c => simpa only [eval_monomial] using reg_mul (reg_const c) (reg_pow hf n)

lemma reg_ax (h : ∀ z ∈ S, z.1 0 ≠ 0) : IsRegular S ax := by
  refine ⟨⟨MvPolynomial.X (Sum.inl 1), MvPolynomial.X (Sum.inl 0), fun z hz => ?_⟩,
    fun z hz s t hs ht => ?_⟩
  · simpa [ax] using h z hz
  · simp [ax, mul_div_mul_left _ _ hs]

lemma reg_y (i j : Fin 2) (h : ∀ z ∈ S, z.2 i ≠ 0) : IsRegular S (fun z => z.2 j / z.2 i) := by
  refine ⟨⟨MvPolynomial.X (Sum.inr j), MvPolynomial.X (Sum.inr i), fun z hz => ?_⟩,
    fun z hz s t hs ht => ?_⟩
  · simpa using h z hz
  · simp [mul_div_mul_left _ _ ht]

variable {N : ℕ} (D : Data N)

lemma reg_tw (a : ℤ) (h : ∀ z ∈ S, z.1 0 ≠ 0) (h1 : ∀ z ∈ S, z.1 1 - D.p 0 * z.1 0 ≠ 0) :
    IsRegular S (D.tw a) := by
  have : IsRegular S (fun z => z.1 0 / (z.1 1 - D.p 0 * z.1 0)) := by
    refine ⟨⟨MvPolynomial.X (Sum.inl 0), MvPolynomial.X (Sum.inl 1) -
      MvPolynomial.C (D.p 0) * MvPolynomial.X (Sum.inl 0), fun z hz => ?_⟩,
      fun z hz s t hs ht => ?_⟩
    · simpa using h1 z hz
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [show s * z.1 1 - D.p 0 * (s * z.1 0) = s * (z.1 1 - D.p 0 * z.1 0) by ring,
        mul_div_mul_left _ _ hs]
  exact reg_zpow this (fun z hz => div_ne_zero (h z hz) (h1 z hz)) a

lemma reg_sig (i : Fin 2) (h : ∀ z ∈ S, z.1 0 ≠ 0) (hy : ∀ z ∈ S, z.2 i ≠ 0) :
    IsRegular S (D.sig i) := by
  have : D.sig i = fun z => D.u.eval (ax z) * (z.2 1 / z.2 i) +
      -(D.r.eval (ax z) * (z.2 0 / z.2 i)) := by
    funext z; simp only [Data.sig]; ring
  rw [this]
  exact reg_add (reg_mul (reg_poly (reg_ax h) _) (reg_y _ _ hy))
    (reg_neg (reg_mul (reg_poly (reg_ax h) _) (reg_y _ _ hy)))

lemma P_eval (x : ℂ) : D.P.eval x = ∏ i, (x - D.p i) := by
  simp [Data.P, eval_prod]

lemma P_ne {z : Pt} (h : z.1 0 ≠ 0) (h1 : ∀ j, z.1 1 - D.p j * z.1 0 ≠ 0) :
    D.P.eval (ax z) ≠ 0 := by
  rw [P_eval, Finset.prod_ne_zero_iff]
  intro j _ hj
  apply h1 j
  simp only [ax] at hj
  field_simp at hj
  linear_combination hj

lemma dP_ne (i : Fin (N + 1)) : D.P.derivative.eval (D.p i) ≠ 0 := by
  have hs : D.P.Separable := by
    unfold Data.P
    exact separable_prod_X_sub_C_iff.2 D.p_inj
  have h0 : D.P.eval (D.p i) = 0 := by
    rw [P_eval]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  exact hs.eval₂_derivative_ne_zero (RingHom.id ℂ) h0

lemma u_eval (i : Fin (N + 1)) :
    D.u.eval (D.p i) = (D.P.derivative.eval (D.p i) * D.rho i)⁻¹ :=
  Lagrange.eval_interpolate_at_node _ D.p_inj.injOn (Finset.mem_univ i)

lemma r_eval (i : Fin (N + 1)) : D.r.eval (D.p i) = D.u.eval (D.p i) * D.q i :=
  Lagrange.eval_interpolate_at_node _ D.p_inj.injOn (Finset.mem_univ i)

lemma u_ne (i : Fin (N + 1)) : D.u.eval (D.p i) ≠ 0 := by
  rw [u_eval]; exact inv_ne_zero (mul_ne_zero (dP_ne D i) (D.rho_ne i))

lemma mem0 (i : Fin 2) (z : Pt) (h : z ∈ D.chart (0, i)) : z.1 0 ≠ 0 ∧ z.2 i ≠ 0 := by
  simp [Data.chart] at h; exact ⟨h.2.2, h.2.1⟩

lemma mem1 (i : Fin 2) (z : Pt) (h : z ∈ D.chart (1, i)) :
    (∀ j, z.1 1 - D.p j * z.1 0 ≠ 0) ∧ z.2 i ≠ 0 := by
  simp only [Data.chart, Set.mem_ofPred_eq, one_ne_zero, if_false] at h; exact ⟨h.2.2, h.2.1⟩

lemma tw_ne (a : ℤ) {z : Pt} (h : z.1 0 ≠ 0) (h1 : ∀ j, z.1 1 - D.p j * z.1 0 ≠ 0) :
    D.tw a z ≠ 0 := zpow_ne_zero _ (div_ne_zero h (h1 0))

lemma sig_ch (i j : Fin 2) {z : Pt} (hj : z.2 j ≠ 0) :
    D.sig i z = z.2 j / z.2 i * D.sig j z := by
  simp only [Data.sig]
  by_cases hi : z.2 i = 0
  · simp [hi]
  · field_simp

lemma t_same (a : ℤ) (k i j : Fin 2) (z : Pt) :
    D.trans a (k, i) (k, j) z = !![1, 0; 0, z.2 j / z.2 i] := by simp [Data.trans]

lemma t_10 (a : ℤ) (i j : Fin 2) (z : Pt) : D.trans a (1, i) (0, j) z =
    !![(D.P.eval (ax z))⁻¹, 0; -(D.tw a z * (z.2 j / z.2 i) * D.sig j z),
      D.tw a z * (z.2 j / z.2 i) * D.P.eval (ax z)] := by simp [Data.trans]

lemma t_01 (a : ℤ) (i j : Fin 2) (z : Pt) : D.trans a (0, i) (1, j) z =
    !![D.P.eval (ax z), 0; D.sig i z,
      (D.tw a z)⁻¹ * (z.2 j / z.2 i) * (D.P.eval (ax z))⁻¹] := by simp [Data.trans]

lemma s_0 (i : Fin 2) (z : Pt) : D.sec (0, i) z = ![D.P.eval (ax z), D.sig i z] := by
  simp [Data.sec]
lemma s_1 (i : Fin 2) (z : Pt) : D.sec (1, i) z = ![1, 0] := by simp [Data.sec]

lemma fin2 (k : Fin 2) : k = 0 ∨ k = 1 := by omega

lemma reg_mat {F : Pt → Matrix (Fin 2) (Fin 2) ℂ} {A B C E : Pt → ℂ}
    (h : ∀ z, F z = !![A z, B z; C z, E z]) (hA : IsRegular S A) (hB : IsRegular S B)
    (hC : IsRegular S C) (hE : IsRegular S E) (i j : Fin 2) : IsRegular S (fun z => F z i j) := by
  simp only [h]
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simpa

lemma trans_reg (a : ℤ) (al be : Fin 2 × Fin 2) (i j : Fin 2) :
    IsRegular (D.chart al ∩ D.chart be) fun z => D.trans a al be z i j := by
  obtain ⟨k, m⟩ := al
  obtain ⟨l, n⟩ := be
  have hm : ∀ z ∈ D.chart (k, m) ∩ D.chart (l, n), z.2 m ≠ 0 := fun z hz => hz.1.2.1
  have hn : ∀ z ∈ D.chart (k, m) ∩ D.chart (l, n), z.2 n ≠ 0 := fun z hz => hz.2.2.1
  by_cases hkl : k = l
  · subst hkl
    exact reg_mat (t_same D a k m n) (reg_const _) (reg_const _) (reg_const _) (reg_y _ _ hm) i j
  have key : ∀ z ∈ D.chart (k, m) ∩ D.chart (l, n),
      z.1 0 ≠ 0 ∧ ∀ j, z.1 1 - D.p j * z.1 0 ≠ 0 := by
    rintro z ⟨h1, h2⟩
    rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl
    · exact absurd rfl hkl
    · exact ⟨(mem0 D _ z h1).1, (mem1 D _ z h2).1⟩
    · exact ⟨(mem0 D _ z h2).1, (mem1 D _ z h1).1⟩
    · exact absurd rfl hkl
  have h0 := fun z hz => (key z hz).1
  have hP := reg_poly (reg_ax h0) D.P
  have hPi := reg_inv hP fun z hz => P_ne D (key z hz).1 (key z hz).2
  have ht := reg_tw D a h0 fun z hz => (key z hz).2 0
  have hti := reg_inv ht fun z hz => tw_ne D a (key z hz).1 (key z hz).2
  rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl
  · exact absurd rfl hkl
  · exact reg_mat (t_01 D a m n) hP (reg_const _) (reg_sig D _ h0 hm)
      (reg_mul (reg_mul hti (reg_y _ _ hm)) hPi) i j
  · exact reg_mat (t_10 D a m n) hPi (reg_const _)
      (reg_neg (reg_mul (reg_mul ht (reg_y _ _ hm)) (reg_sig D _ h0 hn)))
      (reg_mul (reg_mul ht (reg_y _ _ hm)) hP) i j
  · exact absurd rfl hkl

lemma cocycle (a : ℤ) (al be ga : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al)
    (h2 : z ∈ D.chart be) (h3 : z ∈ D.chart ga) :
    D.trans a al be z * D.trans a be ga z = D.trans a al ga z := by
  obtain ⟨k, m⟩ := al
  obtain ⟨l, n⟩ := be
  obtain ⟨o, w⟩ := ga
  have hm : z.2 m ≠ 0 := h1.2.1
  have hn : z.2 n ≠ 0 := h2.2.1
  have hw : z.2 w ≠ 0 := h3.2.1
  have e1 := sig_ch D m n hn
  have e2 := sig_ch D n w hw
  have key : z.1 0 ≠ 0 → (∀ j, z.1 1 - D.p j * z.1 0 ≠ 0) →
    D.P.eval (ax z) ≠ 0 ∧ D.tw a z ≠ 0 := fun h h' => ⟨P_ne D h h', tw_ne D a h h'⟩
  have ext2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A 0 0 = B 0 0 → A 0 1 = B 0 1 →
      A 1 0 = B 1 0 → A 1 1 = B 1 1 → A = B := by
    intro A B h1 h2 h3 h4
    ext i j
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> assumption
  by_cases hs : k = l ∧ l = o
  · obtain ⟨rfl, rfl⟩ := hs
    simp only [t_same, Matrix.mul_fin_two]
    apply ext2 <;> simp
    field_simp
  have hq : z.1 0 ≠ 0 ∧ ∀ j, z.1 1 - D.p j * z.1 0 ≠ 0 := by
    rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl <;>
      rcases fin2 o with rfl | rfl
    · simp at hs
    · exact ⟨(mem0 D _ z h1).1, (mem1 D _ z h3).1⟩
    · exact ⟨(mem0 D _ z h1).1, (mem1 D _ z h2).1⟩
    · exact ⟨(mem0 D _ z h1).1, (mem1 D _ z h2).1⟩
    · exact ⟨(mem0 D _ z h2).1, (mem1 D _ z h1).1⟩
    · exact ⟨(mem0 D _ z h2).1, (mem1 D _ z h1).1⟩
    · exact ⟨(mem0 D _ z h3).1, (mem1 D _ z h1).1⟩
    · simp at hs
  obtain ⟨hP, ht⟩ := key hq.1 hq.2
  rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl <;>
    rcases fin2 o with rfl | rfl <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hs
    | (simp only [t_same, t_10, t_01, Matrix.mul_fin_two, e1, e2]
       apply ext2 <;> (simp; try field_simp; try ring))

lemma det_eq (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al)
    (h2 : z ∈ D.chart be) : (D.trans a al be z).det = D.lineTrans a al be z := by
  obtain ⟨k, m⟩ := al
  obtain ⟨l, n⟩ := be
  have hm : z.2 m ≠ 0 := h1.2.1
  rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl
  · have := zpow_ne_zero a (mem0 D _ z h1).1
    simp only [t_same, Matrix.det_fin_two_of, Data.lineTrans, if_true]
    field_simp
    ring
  · have h := (mem0 D _ z h1).1
    have h' := (mem1 D _ z h2).1
    have hP := P_ne D h h'
    have ha := zpow_ne_zero a h
    have hb := zpow_ne_zero a (h' 0)
    simp only [t_01, Matrix.det_fin_two_of, Data.lineTrans, if_true, one_ne_zero, if_false,
      Data.tw, div_zpow]
    generalize (z.1 1 - D.p 0 * z.1 0) ^ a = b at *
    generalize z.1 0 ^ a = c at *
    field_simp
    ring
  · have h := (mem0 D _ z h2).1
    have h' := (mem1 D _ z h1).1
    have hP := P_ne D h h'
    have ha := zpow_ne_zero a h
    have hb := zpow_ne_zero a (h' 0)
    simp only [t_10, Matrix.det_fin_two_of, Data.lineTrans, if_true, one_ne_zero, if_false,
      Data.tw, div_zpow]
    generalize (z.1 1 - D.p 0 * z.1 0) ^ a = b at *
    generalize z.1 0 ^ a = c at *
    field_simp
    ring
  · have := zpow_ne_zero a ((mem1 D _ z h1).1 0)
    simp only [t_same, Matrix.det_fin_two_of, Data.lineTrans, one_ne_zero, if_false]
    generalize (z.1 1 - D.p 0 * z.1 0) ^ a = b at *
    field_simp
    ring

lemma sec_reg (al : Fin 2 × Fin 2) (i : Fin 2) :
    IsRegular (D.chart al) fun z => D.sec al z i := by
  obtain ⟨k, m⟩ := al
  rcases fin2 k with rfl | rfl
  · have h0 := fun z hz => (mem0 D m z hz).1
    simp only [s_0]
    rcases fin2 i with rfl | rfl
    · simpa using reg_poly (reg_ax h0) D.P
    · simpa using reg_sig D m h0 fun z hz => (mem0 D m z hz).2
  · simp only [s_1]
    exact reg_const _

lemma sec_comp (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al)
    (h2 : z ∈ D.chart be) : (D.trans a al be z).mulVec (D.sec be z) = D.sec al z := by
  obtain ⟨k, m⟩ := al
  obtain ⟨l, n⟩ := be
  have hn : z.2 n ≠ 0 := h2.2.1
  rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl
  · ext i
    rcases fin2 i with rfl | rfl <;>
      simp [t_same, s_0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sig_ch D m n hn]
  · ext i
    rcases fin2 i with rfl | rfl <;>
      simp [t_01, s_0, s_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hP := P_ne D (mem0 D _ z h2).1 (mem1 D _ z h1).1
    ext i
    rcases fin2 i with rfl | rfl
    · simp [t_10, s_0, s_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
    · simp [t_10, s_0, s_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · ext i
    rcases fin2 i with rfl | rfl <;>
      simp [t_same, s_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma sec_zero (al : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al) : D.sec al z = 0 ↔
      ∃ i, z.1 1 = D.p i * z.1 0 ∧ z.2 1 = D.q i * z.2 0 := by
  obtain ⟨k, m⟩ := al
  rcases fin2 k with rfl | rfl
  · obtain ⟨h0, hm⟩ := mem0 D _ z h1
    have hs : ∀ i, ax z = D.p i → (D.sig m z = 0 ↔ z.2 1 = D.q i * z.2 0) := by
      intro i hi
      have hu := u_ne D i
      simp only [Data.sig, hi, r_eval, div_eq_zero_iff, hm, or_false]
      rw [show D.u.eval (D.p i) * z.2 1 - D.u.eval (D.p i) * D.q i * z.2 0 =
        D.u.eval (D.p i) * (z.2 1 - D.q i * z.2 0) by ring, mul_eq_zero, sub_eq_zero]
      simp [hu]
    have hv : D.sec (0, m) z = 0 ↔ D.P.eval (ax z) = 0 ∧ D.sig m z = 0 := by
      rw [s_0]; simp
    rw [hv, P_eval, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨⟨i, _, hi⟩, h⟩
      have hi := sub_eq_zero.1 hi
      exact ⟨i, (div_eq_iff h0).1 hi, (hs i hi).1 h⟩
    · rintro ⟨i, hi, h⟩
      have hi : ax z = D.p i := (div_eq_iff h0).2 hi
      exact ⟨⟨i, Finset.mem_univ _, sub_eq_zero.2 hi⟩, (hs i hi).2 h⟩
  · constructor
    · intro h
      rw [s_1] at h
      simpa using congrFun h 0
    · rintro ⟨i, hi, _⟩
      exact absurd (sub_eq_zero.2 hi) ((mem1 D _ z h1).1 i)

lemma resid (i : Fin (N + 1)) : ∃ fx fy gx gy : ℂ,
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 0) fx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 0) fy (D.q i) ∧
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 1) gx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 1) gy (D.q i) ∧
      fx * gy - fy * gx ≠ 0 ∧ (fx * gy - fy * gx)⁻¹ = D.rho i := by
  have h1 := dP_ne D i
  have h2 := D.rho_ne i
  refine ⟨D.P.derivative.eval (D.p i), 0,
    D.u.derivative.eval (D.p i) * D.q i - D.r.derivative.eval (D.p i), D.u.eval (D.p i),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s_0, ax] using D.P.hasDerivAt (D.p i)
  · simpa [s_0, ax] using hasDerivAt_const (D.q i) (D.P.eval (D.p i))
  · simpa [s_0, ax, Data.sig] using
      ((D.u.hasDerivAt (D.p i)).mul_const (D.q i)).fun_sub (D.r.hasDerivAt (D.p i))
  · simpa [s_0, ax, Data.sig] using
      ((hasDerivAt_id (D.q i)).const_mul (D.u.eval (D.p i))).sub_const (D.r.eval (D.p i))
  · simpa using ⟨h1, u_ne D i⟩
  · rw [u_eval]; field_simp; ring

end Mo384493Helpers

open Mo384493Helpers OMA.S_mo_384493 in
theorem OMA.solution : type_of% @OMA.S_mo_384493.main := by
  intro N D a
  refine ⟨?_, trans_reg D a, ?_, cocycle D a, det_eq D a, sec_reg D, sec_comp D a, sec_zero D,
    resid D⟩
  · intro z h1 h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
    by_cases h : z.1 0 = 0
    · refine ⟨(1, i), h1, hi, ?_⟩
      simp only [one_ne_zero, if_false, h, mul_zero, sub_zero]
      intro _ h3
      apply h1
      ext k
      rcases fin2 k with rfl | rfl <;> assumption
    · exact ⟨(0, i), h1, hi, by simpa using h⟩
  · rintro ⟨k, m⟩ z hz
    rw [t_same, div_self hz.2.1, Matrix.one_fin_two]
