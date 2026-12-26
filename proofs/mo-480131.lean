import OMAStatements.S_mo_480131

namespace OMA.P_mo_480131

open OMA.S_mo_480131 LaurentPolynomial

lemma smul_T (a : ℂ) (n : ℤ) : (C a * T n : P) = a • T n := (smul_eq_C_mul a _).symm

lemma pind {p : P → Prop} (hT : ∀ n, p (T n)) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (a : ℂ) x, p x → p (a • x)) (x : P) : p x := by
  induction x using LaurentPolynomial.induction_on' with
  | add f g h1 h2 => exact ha _ _ h1 h2
  | C_mul_T n a => rw [smul_T]; exact hs _ _ (hT n)

lemma pext {N : Type*} [AddCommMonoid N] [Module ℂ N] {f g : P →ₗ[ℂ] N}
    (h : ∀ n, f (T n) = g (T n)) : f = g := by
  refine LinearMap.ext (pind h (fun x y h1 h2 => ?_) (fun a x h1 => ?_))
  · rw [map_add, map_add, h1, h2]
  · rw [map_smul, map_smul, h1]

/-- The linear map with given values on the powers. -/
noncomputable def lin {N : Type*} [AddCommMonoid N] [Module ℂ N] (u : ℤ → N) : P →ₗ[ℂ] N :=
  (Finsupp.lsum ℂ fun n : ℤ => LinearMap.toSpanSingleton ℂ N (u n)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

lemma lin_T {N : Type*} [AddCommMonoid N] [Module ℂ N] (u : ℤ → N) (n : ℤ) : lin u (T n) = u n := by
  have : (AddMonoidAlgebra.coeffLinearEquiv ℂ) (T n : P) = Finsupp.single n (1 : ℂ) := rfl
  simp only [lin, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  simp

lemma dz_T (n : ℤ) : dz (T n) = (n : ℂ) • T (n - 1) := lin_T _ n
lemma hardy_T (n : ℤ) : hardy (T n) = if 0 ≤ n then T n else 0 := lin_T _ n

noncomputable def euL : P →ₗ[ℂ] P := lin fun n => (n : ℂ) • T n

lemma euL_T (n : ℤ) : euL (T n) = (n : ℂ) • T n := lin_T _ n

noncomputable def eu : Witt := Derivation.mk' euL (by
  intro a b
  induction a using pind with
  | hT m =>
    induction b using pind with
    | hT n =>
      rw [← T_add, euL_T, euL_T, euL_T]
      simp only [smul_eq_mul, mul_smul_comm, ← T_add, add_comm n m, ← add_smul]
      push_cast; ring_nf
    | ha x y h1 h2 => rw [mul_add, map_add, h1, h2, map_add]; simp only [smul_eq_mul]; ring
    | hs c x h => rw [mul_smul_comm, map_smul, h, map_smul]; simp only [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  | ha x y h1 h2 => rw [add_mul, map_add, h1, h2, map_add]; simp only [smul_eq_mul]; ring
  | hs c x h => rw [smul_mul_assoc, map_smul, h, map_smul]; simp only [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_add])

lemma eu_T (n : ℤ) : eu (T n) = (n : ℂ) • T n := euL_T n

lemma Dsm (D : Witt) (c : ℂ) (f : P) : D (c • f) = c • D f := D.map_smul c f
lemma Alie (D D' E : Witt) : ⁅D + D', E⁆ = ⁅D, E⁆ + ⁅D', E⁆ := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.add_apply, Derivation.commutator_apply, map_add]; abel
lemma lieA (D E E' : Witt) : ⁅D, E + E'⁆ = ⁅D, E⁆ + ⁅D, E'⁆ := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.add_apply, Derivation.commutator_apply, map_add]; abel
lemma Slie (c : ℂ) (D E : Witt) : ⁅c • D, E⁆ = c • ⁅D, E⁆ := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.smul_apply, Derivation.commutator_apply, Dsm, smul_sub]
lemma lieS (c : ℂ) (D E : Witt) : ⁅D, c • E⁆ = c • ⁅D, E⁆ := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.smul_apply, Derivation.commutator_apply, Dsm, smul_sub]
lemma lieSk (D E : Witt) : ⁅D, E⁆ = - ⁅E, D⁆ := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.neg_apply, Derivation.commutator_apply, neg_sub]
lemma lie0 (D : Witt) : ⁅D, D⁆ = 0 := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.zero_apply, Derivation.commutator_apply, sub_self]

/-- The basis field z^(n+1) d/dz. -/
noncomputable def e (n : ℤ) : Witt := (T n : P) • eu

lemma e_T (n k : ℤ) : e n (T k) = (k : ℂ) • T (k + n) := by
  change (T n : P) * eu (T k) = _
  rw [eu_T, mul_smul_comm, ← T_add, add_comm]

lemma dext_T {D E : Witt} (h : ∀ n, D (T n) = E (T n)) : D = E := by
  have : (D : P →ₗ[ℂ] P) = E := pext h
  exact Derivation.ext fun x => LinearMap.congr_fun this x

lemma T_neg_mul (x : P) : (T (-1) : P) * (T 1 * x) = x := by
  rw [← mul_assoc, ← T_add]; simp

lemma d_neg (D : Witt) : D (T (-1)) = - (T (-1) * (T (-1) * D (T 1))) := by
  have h : D (T 1 * T (-1)) = 0 := by
    rw [← T_add]; simp
  rw [Derivation.leibniz] at h
  simp only [smul_eq_mul] at h
  have h' := congrArg (fun x => (T (-1) : P) * x) h
  simp only [mul_add, mul_zero, T_neg_mul] at h'
  exact eq_neg_of_add_eq_zero_left h'

lemma dext_one {D E : Witt} (h : D (T 1) = E (T 1)) : D = E := by
  have h' : D (T (-1)) = E (T (-1)) := by rw [d_neg, d_neg, h]
  refine dext_T fun n => ?_
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [T_add, Derivation.leibniz, Derivation.leibniz, ih, h]
  | pred n ih => rw [sub_eq_add_neg, T_add, Derivation.leibniz, Derivation.leibniz, ih, h']

noncomputable def Phi : P →ₗ[ℂ] Witt where
  toFun v := v • eu
  map_add' _ _ := add_smul _ _ _
  map_smul' a v := smul_assoc a v eu

noncomputable def Psi : Witt →ₗ[ℂ] P where
  toFun D := T (-1) * D (T 1)
  map_add' _ _ := by rw [Derivation.add_apply, mul_add]
  map_smul' a D := by rw [Derivation.smul_apply, mul_smul_comm]; rfl

lemma Phi_Psi (D : Witt) : Phi (Psi D) = D := by
  apply dext_one
  change (T (-1) * D (T 1)) * eu (T 1) = _
  rw [eu_T, Int.cast_one, one_smul, mul_right_comm, ← T_add]; simp

lemma Psi_e (n : ℤ) : Psi (e n) = T n := by
  change T (-1) * e n (T 1) = T n
  rw [e_T, Int.cast_one, one_smul, ← T_add]; congr 1; ring

lemma wind {p : Witt → Prop} (hT : ∀ n, p (e n)) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (a : ℂ) x, p x → p (a • x)) (D : Witt) : p D := by
  rw [← Phi_Psi D]
  refine pind (p := fun v => p (Phi v)) hT (fun x y h1 h2 => ?_) (fun a x h => ?_) (Psi D)
  · rw [map_add]; exact ha _ _ h1 h2
  · rw [map_smul]; exact hs _ _ h

lemma wext {N : Type*} [AddCommMonoid N] [Module ℂ N] {f g : Witt →ₗ[ℂ] N}
    (h : ∀ n, f (e n) = g (e n)) : f = g := by
  refine LinearMap.ext (wind h (fun x y h1 h2 => ?_) (fun a x h1 => ?_))
  · rw [map_add, map_add, h1, h2]
  · rw [map_smul, map_smul, h1]

lemma lie_e (m n : ℤ) : ⁅e m, e n⁆ = ((n : ℂ) - m) • e (m + n) := by
  refine dext_T fun k => ?_
  rw [Derivation.commutator_apply, Derivation.smul_apply]
  simp only [e_T, Dsm, smul_smul]
  rw [show k + n + m = k + (m + n) by ring, show k + m + n = k + (m + n) by ring, ← sub_smul]
  congr 1; push_cast; ring

/-! ### The determinant cocycle -/

lemma density_e (j n k : ℤ) : density j (e n) (T k) = ((k : ℂ) + j * (n + 1)) • T (k + n) := by
  rw [density, e_T, e_T, Int.cast_one, one_smul, dz_T, smul_mul_assoc, ← T_add, smul_smul,
    show 1 + n - 1 + k = k + n by ring, ← add_smul]
  congr 1; push_cast; ring

noncomputable def densL (j : ℤ) : Witt →ₗ[ℂ] P →ₗ[ℂ] P :=
  LinearMap.mk₂ ℂ (density j)
    (fun D E f => by simp only [density, Derivation.add_apply, map_add, add_mul, smul_add]; abel)
    (fun c D f => by
      simp only [density, Derivation.smul_apply, map_smul, smul_mul_assoc, smul_add]
      rw [smul_comm c])
    (fun D f g => by simp only [density, map_add, mul_add, smul_add]; abel)
    (fun c D f => by
      simp only [density, Dsm, mul_smul_comm, smul_add]
      rw [smul_comm c])

noncomputable def toepL (j : ℤ) : Witt →ₗ[ℂ] P →ₗ[ℂ] P := (densL j).compr₂ hardy

lemma toepL_apply (j : ℤ) (D : Witt) (f : P) : toepL j D f = toeplitz j D f := rfl

lemma toepL_e (j n k : ℤ) : toepL j (e n) (T k) =
    if 0 ≤ k + n then ((k : ℂ) + j * (n + 1)) • T (k + n) else 0 := by
  rw [toepL_apply, toeplitz, density_e, map_smul, hardy_T]
  split_ifs <;> simp

noncomputable def cf (k : ℤ) : P →ₗ[ℂ] ℂ :=
  (Finsupp.lapply k) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

lemma cf_apply (k : ℤ) (f : P) : cf k f = f.coeff k := rfl
lemma cf_T (k n : ℤ) : cf k (T n) = if n = k then 1 else 0 := by rw [cf_apply, T_apply]

noncomputable def term (j : ℤ) (k : ℕ) (D E : Witt) : ℂ :=
  cf k (toepL j ⁅D, E⁆ (T k) - (toepL j D (toepL j E (T k)) - toepL j E (toepL j D (T k))))

lemma quillen_eq (j : ℤ) (D E : Witt) : quillen j D E = ∑ᶠ k : ℕ, term j k D E := rfl

lemma term_add_left (j : ℤ) (k : ℕ) (D D' E : Witt) :
    term j k (D + D') E = term j k D E + term j k D' E := by
  simp only [term, Alie, map_add, LinearMap.add_apply, map_sub]; ring
lemma term_smul_left (j : ℤ) (k : ℕ) (c : ℂ) (D E : Witt) :
    term j k (c • D) E = c * term j k D E := by
  simp only [term, Slie, map_smul, LinearMap.smul_apply, map_sub, smul_eq_mul]; ring
lemma term_skew (j : ℤ) (k : ℕ) (D E : Witt) : term j k D E = - term j k E D := by
  rw [term, term, lieSk D E]
  simp only [map_neg, LinearMap.neg_apply, map_sub]; ring

lemma term_e (j : ℤ) (k : ℕ) (m n : ℤ) : term j k (e m) (e n) = if m + n = 0 then
    ((n : ℂ) - m) * (k + j) -
      ((if 0 ≤ k + n then ((k : ℂ) + j * (n + 1)) * (k + n + j * (m + 1)) else 0) -
       (if 0 ≤ k + m then ((k : ℂ) + j * (m + 1)) * (k + m + j * (n + 1)) else 0)) else 0 := by
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have key : ∀ m n : ℤ, cf k (toepL j (e m) (toepL j (e n) (T k))) =
      if m + n = 0 then (if 0 ≤ k + n then ((k : ℂ) + j * (n + 1)) * (k + n + j * (m + 1)) else 0)
        else 0 := by
    intro m n
    rw [toepL_e]
    by_cases h1 : 0 ≤ (k : ℤ) + n
    · rw [if_pos h1, if_pos h1, map_smul, map_smul, toepL_e]
      by_cases h2 : m + n = 0
      · have h3 : (k : ℤ) + n + m = k := by omega
        rw [if_pos h2, h3, if_pos hk, map_smul, cf_T, if_pos rfl]
        push_cast; simp only [smul_eq_mul]; ring
      · rw [if_neg h2]
        split_ifs
        · rw [map_smul, cf_T, if_neg (by omega)]; simp
        · simp
    · rw [if_neg h1, if_neg h1]; simp
  have key0 : cf k (toepL j ⁅e m, e n⁆ (T k)) = if m + n = 0 then ((n : ℂ) - m) * (k + j) else 0 := by
    rw [lie_e, map_smul, LinearMap.smul_apply, map_smul, toepL_e]
    by_cases h : m + n = 0
    · rw [if_pos h, h, add_zero, if_pos hk, map_smul, cf_T, if_pos rfl]
      push_cast; simp only [smul_eq_mul]; ring
    · rw [if_neg h]
      split_ifs
      · rw [map_smul, cf_T, if_neg (by omega)]; simp
      · simp
  rw [term, map_sub, map_sub, key, key, key0]
  by_cases h : m + n = 0
  · rw [if_pos h, if_pos h, if_pos h, if_pos (show n + m = 0 by omega)]
  · rw [if_neg h, if_neg h, if_neg h, if_neg (by omega)]; ring

lemma term_e_big (j : ℤ) (k : ℕ) (m n : ℤ) (h : m.natAbs ≤ k) : term j k (e m) (e n) = 0 := by
  rw [term_e]
  split_ifs with h1 h2 h3 h3
  · have : (n : ℂ) = - m := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact_mod_cast h1
    rw [this]; ring
  all_goals first | rfl | omega

lemma supp (j : ℤ) (D E : Witt) : (Function.support fun k => term j k D E).Finite := by
  have hadd : ∀ {u v : ℕ → ℂ}, (Function.support u).Finite → (Function.support v).Finite →
      (Function.support fun k => u k + v k).Finite := fun hu hv =>
    (hu.union hv).subset (Function.support_add _ _)
  have hsm : ∀ {u : ℕ → ℂ} (c : ℂ), (Function.support u).Finite →
      (Function.support fun k => c * u k).Finite := fun c hu =>
    hu.subset fun k hk h => hk (by simp only [h, mul_zero])
  have hr : ∀ E' D', (Function.support fun k => term j k D' E').Finite →
      (Function.support fun k => term j k E' D').Finite := fun E' D' h =>
    h.subset fun k hk h' => hk (by simp only [term_skew j k E' D', h', neg_zero])
  have hl : ∀ E', (∀ m, (Function.support fun k => term j k (e m) E').Finite) →
      ∀ D', (Function.support fun k => term j k D' E').Finite := fun E' h =>
    wind h (fun x y h1 h2 => by simp only [term_add_left]; exact hadd h1 h2)
      (fun a x h => by simp only [term_smul_left]; exact hsm a h)
  refine hl E (fun m => hr _ _ (hl (e m) (fun n => ?_) E)) D
  refine (Set.finite_lt_nat n.natAbs).subset fun k hk => ?_
  by_contra hc
  exact hk (term_e_big j k n m (not_lt.1 hc))

noncomputable def kap (j : ℤ) : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ := by
  have h1 : ∀ D D' E, quillen j (D + D') E = quillen j D E + quillen j D' E := fun D D' E => by
    simp only [quillen_eq, term_add_left]; exact finsum_add_distrib (supp j D E) (supp j D' E)
  have h2 : ∀ (c : ℂ) D E, quillen j (c • D) E = c * quillen j D E := fun c D E => by
    simp only [quillen_eq, term_smul_left]; exact (mul_finsum (fun k => term j k D E) c).symm
  have h3 : ∀ D E, quillen j D E = - quillen j E D := fun D E => by
    simp only [quillen_eq]; rw [← finsum_neg_distrib]; exact finsum_congr fun k => term_skew j k D E
  exact LinearMap.mk₂ ℂ (quillen j) h1 h2
    (fun D E E' => by rw [h3, h1, h3 E, h3 E']; ring)
    (fun c D E => by rw [h3, h2, h3 E, smul_eq_mul]; ring)

lemma kap_apply (j : ℤ) (D E : Witt) : kap j D E = quillen j D E := rfl

lemma kap_skew (j : ℤ) (D E : Witt) : kap j D E = - kap j E D := by
  simp only [kap_apply, quillen_eq]; rw [← finsum_neg_distrib]
  exact finsum_congr fun k => term_skew j k D E

lemma sumsq (a b : ℂ) (N : ℕ) : ∑ k ∈ Finset.range N, ((k : ℂ) + a) * (k + b) =
    N * (N - 1) * (2 * N - 1) / 6 + (a + b) * (N * (N - 1)) / 2 + a * b * N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The value of quillen j on e 2, e (-2), up to sign. -/
noncomputable def q (j : ℤ) : ℂ := 6 * (j : ℂ) ^ 2 - 6 * j + 1

lemma q_ne (j : ℤ) : q j ≠ 0 := by
  have : (6 * j ^ 2 - 6 * j + 1 : ℤ) ≠ 0 := by omega
  unfold q; exact_mod_cast this

lemma kap_nat (j : ℤ) (M : ℕ) : kap j (e M) (e (-M)) = - q j * ((M : ℂ) ^ 3 - M) / 6 := by
  rw [kap_apply, quillen_eq, finsum_eq_sum_of_support_subset (s := Finset.range M)]
  · have : ∀ k ∈ Finset.range M, term j k (e M) (e (-M)) =
        ((k : ℂ) + j * (1 - M)) * (k + (j * (1 + M) - M)) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      rw [term_e, if_pos (by ring), if_neg (by omega), if_pos (by omega)]
      push_cast; ring
    rw [Finset.sum_congr rfl this, sumsq, q]; ring
  · intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hk (term_e_big j k _ _ (by simpa using hc))

lemma kap_e (j m n : ℤ) : kap j (e m) (e n) =
    if m + n = 0 then - q j * ((m : ℂ) ^ 3 - m) / 6 else 0 := by
  split_ifs with h
  · obtain rfl : n = -m := by omega
    obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [kap_nat]; push_cast; rfl
    · rw [kap_skew, neg_neg, kap_nat]; push_cast; ring
  · rw [kap_apply, quillen_eq]
    simp only [term_e, if_neg h, finsum_zero]

lemma kap_cocycle (j : ℤ) : IsCocycle (kap j) := by
  constructor
  · intro D; have := kap_skew j D D; linear_combination this / 2
  · intro D E F
    induction D using wind with
    | hT m =>
      induction E using wind with
      | hT n =>
        induction F using wind with
        | hT p =>
          simp only [lie_e, map_smul, LinearMap.smul_apply, kap_e, smul_eq_mul]
          by_cases h : m + n + p = 0
          · obtain rfl : p = -(m + n) := by omega
            rw [if_pos (by ring), if_pos (by ring), if_pos (by ring)]
            push_cast; ring
          · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; ring
        | ha x y h1 h2 =>
          simp only [lieA, Alie, map_add, LinearMap.add_apply] at *; linear_combination h1 + h2
        | hs a x h =>
          simp only [lieS, Slie, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
          linear_combination a * h
      | ha x y h1 h2 =>
        simp only [lieA, Alie, map_add, LinearMap.add_apply] at *; linear_combination h1 + h2
      | hs a x h =>
        simp only [lieS, Slie, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
        linear_combination a * h
    | ha x y h1 h2 =>
      simp only [lieA, Alie, map_add, LinearMap.add_apply] at *; linear_combination h1 + h2
    | hs a x h =>
      simp only [lieS, Slie, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
      linear_combination a * h

lemma mumford (j : ℤ) (D E : Witt) :
    quillen j D E = (6 * (j : ℂ) ^ 2 - 6 * j + 1) * quillen 0 D E := by
  have : kap j = q j • kap 0 := by
    refine wext fun m => wext fun n => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, kap_e, kap_e]
    split_ifs
    · simp only [q, smul_eq_mul]; push_cast; ring
    · simp
  exact LinearMap.congr_fun (LinearMap.congr_fun this D) E

/-! ### All cocycles -/

lemma skew {ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ} (h : IsCocycle ω) (D E : Witt) : ω D E = - ω E D := by
  have := h.1 (D + E)
  simp only [map_add, LinearMap.add_apply, h.1] at this
  linear_combination this

/-- The part of a cocycle that kills e 0, and e 1 with e (-1), is a multiple of m^3 - m. -/
lemma normal {ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ} (h : IsCocycle ω) (h0 : ∀ m, ω (e m) (e 0) = 0)
    (h1 : ω (e 1) (e (-1)) = 0) (m n : ℤ) : ω (e m) (e n) =
      if m + n = 0 then ω (e 2) (e (-2)) * ((m : ℂ) ^ 3 - m) / 6 else 0 := by
  split_ifs with hmn
  · obtain rfl : n = -m := by omega
    have hrec : ∀ m : ℤ, ((m : ℂ) - 1) * ω (e (m + 1)) (e (-(m + 1))) = (m + 2) * ω (e m) (e (-m)) := by
      intro m
      have := h.2 (e m) (e 1) (e (-(m + 1)))
      simp only [lie_e, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      rw [show 1 + -(m + 1) = -m by ring, show -(m + 1) + m = -1 by ring, skew h (e (-m)),
        skew h (e (-1)), h1] at this
      push_cast at this
      linear_combination -this
    have hpos : ∀ M : ℕ, ω (e (M + 2 : ℤ)) (e (-(M + 2 : ℤ))) =
        ω (e 2) (e (-2)) * (((M : ℂ) + 2) ^ 3 - (M + 2)) / 6 := by
      intro M
      induction M with
      | zero => norm_num
      | succ M ih =>
        have := hrec (M + 2)
        rw [ih] at this
        have hne : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
        apply mul_left_cancel₀ hne
        rw [show ((M + 1 : ℕ) : ℤ) + 2 = M + 2 + 1 by push_cast; ring]
        push_cast at this ⊢
        linear_combination this
    have hnat : ∀ M : ℕ, ω (e (M : ℤ)) (e (-(M : ℤ))) =
        ω (e 2) (e (-2)) * ((M : ℂ) ^ 3 - M) / 6 := by
      intro M
      match M with
      | 0 => simpa using h0 0
      | 1 => simpa using h1
      | M + 2 => have := hpos M; push_cast at this ⊢; exact this
    obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [hnat]; push_cast; rfl
    · rw [skew h, neg_neg, hnat]; push_cast; ring
  · have := h.2 (e 0) (e m) (e n)
    simp only [lie_e, map_smul, LinearMap.smul_apply, smul_eq_mul, h0] at this
    rw [zero_add, add_zero, skew h (e n)] at this
    have hne : ((m : ℂ) + n) ≠ 0 := by exact_mod_cast hmn
    apply mul_left_cancel₀ hne
    push_cast at this
    linear_combination this

/-- The coboundary of a functional. -/
noncomputable def cob (f : Witt →ₗ[ℂ] ℂ) : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun D E => f ⁅D, E⁆) (fun D D' E => by rw [Alie, map_add])
    (fun c D E => by rw [Slie, map_smul]) (fun D E E' => by rw [lieA, map_add])
    (fun c D E => by rw [lieS, map_smul])

lemma cob_apply (f : Witt →ₗ[ℂ] ℂ) (D E : Witt) : cob f D E = f ⁅D, E⁆ := rfl

lemma jac (D E F : Witt) : ⁅⁅D, E⁆, F⁆ + ⁅⁅E, F⁆, D⁆ + ⁅⁅F, D⁆, E⁆ = 0 := by
  refine Derivation.ext fun x => ?_
  simp only [Derivation.add_apply, Derivation.commutator_apply, map_sub, Derivation.zero_apply]
  abel

lemma cob_cocycle (f : Witt →ₗ[ℂ] ℂ) : IsCocycle (cob f) := by
  refine ⟨fun D => by rw [cob_apply, lie0, map_zero], fun D E F => ?_⟩
  simp only [cob_apply, ← map_add]
  rw [jac, map_zero]

lemma classify (j : ℤ) {ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ} (h : IsCocycle ω) :
    ∃! c : ℂ, ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E, ω D E = c * quillen j D E + f ⁅D, E⁆ := by
  let u : ℤ → ℂ := fun m => if m = 0 then - ω (e 1) (e (-1)) / 2 else ω (e 0) (e m) / m
  let f : Witt →ₗ[ℂ] ℂ := lin u ∘ₗ Psi
  have hf : ∀ m, f (e m) = u m := fun m => by
    change lin u (Psi (e m)) = _; rw [Psi_e, lin_T]
  let ω' := ω - cob f
  have hω' : IsCocycle ω' := by
    constructor
    · intro D; simp only [ω', LinearMap.sub_apply, h.1, (cob_cocycle f).1, sub_zero]
    · intro D E F
      simp only [ω', LinearMap.sub_apply]
      linear_combination h.2 D E F - (cob_cocycle f).2 D E F
  have h0 : ∀ m, ω' (e m) (e 0) = 0 := by
    intro m
    rw [skew hω', neg_eq_zero]
    simp only [ω', LinearMap.sub_apply, cob_apply, lie_e, map_smul, hf, zero_add, u, smul_eq_mul]
    split_ifs with hm
    · subst hm; rw [h.1]; simp
    · have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      field_simp; simp
  have h1 : ω' (e 1) (e (-1)) = 0 := by
    simp only [ω', LinearMap.sub_apply, cob_apply, lie_e, map_smul, hf, u, smul_eq_mul]
    norm_num
    ring
  have hn := normal hω' h0 h1
  refine ⟨- ω' (e 2) (e (-2)) / q j, ⟨f, ?_⟩, ?_⟩
  · have : ω = (- ω' (e 2) (e (-2)) / q j) • kap j + cob f := by
      rw [← sub_eq_iff_eq_add]
      refine wext fun m => wext fun n => ?_
      change ω' (e m) (e n) = (- ω' (e 2) (e (-2)) / q j) * kap j (e m) (e n)
      rw [hn m n, kap_e]
      split_ifs
      · have := q_ne j; field_simp
      · rw [mul_zero]
    intro D E
    exact LinearMap.congr_fun (LinearMap.congr_fun this D) E
  · rintro c ⟨g, hg⟩
    have hd : ∀ m : ℤ, ω (e m) (e (-m)) = c * (- q j * ((m : ℂ) ^ 3 - m) / 6) + (-(m : ℂ) - m) * g (e 0) := by
      intro m
      rw [hg, ← kap_apply, kap_e, if_pos (by ring), lie_e, map_smul, smul_eq_mul]
      rw [show m + -m = 0 by ring]; push_cast; ring
    have hd' : ∀ m : ℤ, ω (e m) (e (-m)) = ω' (e m) (e (-m)) + (-(m : ℂ) - m) * f (e 0) := by
      intro m
      have : ω' (e m) (e (-m)) = ω (e m) (e (-m)) - f ⁅e m, e (-m)⁆ := rfl
      rw [this, lie_e, map_smul, smul_eq_mul, show m + -m = 0 by ring]; push_cast; ring
    have a1 := hd 1
    have a2 := hd 2
    rw [hd'] at a1 a2
    rw [h1] at a1
    rw [eq_div_iff (q_ne j)]
    push_cast at a1 a2
    linear_combination a2 - 2 * a1

/-! ### Projective actions -/

section proj
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Witt →ₗ[ℂ] Module.End ℂ V)

lemma defect_shift (f : Witt →ₗ[ℂ] ℂ) (D E : Witt) :
    defect (shift π f) D E = defect π D E - f ⁅D, E⁆ • (1 : Module.End ℂ V) := by
  have hs : ∀ D, shift π f D = π D + f D • (1 : Module.End ℂ V) := fun D => rfl
  simp only [defect, hs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  simp only [smul_add]; rw [smul_comm (f D) (f E)]; abel

lemma smul_one_inj [Nontrivial V] {a b : ℂ} (h : a • (1 : Module.End ℂ V) = b • 1) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hv (LinearMap.congr_fun h v)

lemma exists_form [Nontrivial V] (h : ∀ D E, ∃ a : ℂ, defect π D E = a • (1 : Module.End ℂ V)) :
    ∃ ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ, IsCocycle ω ∧ ∀ D E, defect π D E = ω D E • (1 : Module.End ℂ V) := by
  choose a ha using h
  let ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ a
    (fun D D' E => smul_one_inj (V := V) (by
      rw [add_smul, ← ha, ← ha, ← ha]; simp only [defect, map_add, Alie, add_mul, mul_add]; abel))
    (fun c D E => smul_one_inj (V := V) (by
      rw [smul_assoc, ← ha, ← ha]
      simp only [defect, map_smul, Slie, smul_mul_assoc, mul_smul_comm, smul_sub]))
    (fun D E E' => smul_one_inj (V := V) (by
      rw [add_smul, ← ha, ← ha, ← ha]; simp only [defect, map_add, lieA, add_mul, mul_add]; abel))
    (fun c D E => smul_one_inj (V := V) (by
      rw [smul_assoc, ← ha, ← ha]
      simp only [defect, map_smul, lieS, smul_mul_assoc, mul_smul_comm, smul_sub]))
  refine ⟨ω, ⟨fun D => ?_, fun D E F => ?_⟩, ha⟩
  · refine smul_one_inj (V := V) ?_
    change a D D • _ = _
    rw [← ha, defect, lie0, map_zero, sub_self, sub_zero, zero_smul]
  · refine smul_one_inj (V := V) ?_
    change (a _ _ + a _ _ + a _ _) • _ = _
    have hb : ∀ X Y Z, a ⁅X, Y⁆ Z • (1 : Module.End ℂ V) =
        ((π X * π Y - π Y * π X) * π Z - π Z * (π X * π Y - π Y * π X)) - π ⁅⁅X, Y⁆, Z⁆ := by
      intro X Y Z
      have h1 : π ⁅X, Y⁆ = (π X * π Y - π Y * π X) - a X Y • 1 := by
        rw [← ha X Y, defect]; abel
      rw [← ha, defect, h1]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [add_smul, add_smul, hb, hb, hb, zero_smul]
    have hj : π ⁅⁅D, E⁆, F⁆ + π ⁅⁅E, F⁆, D⁆ + π ⁅⁅F, D⁆, E⁆ = 0 := by
      rw [← map_add, ← map_add, jac, map_zero]
    rw [sub_add_sub_comm, sub_add_sub_comm, hj, sub_zero]
    noncomm_ring
end proj

theorem solution : type_of% @OMA.S_mo_480131.main := by
  refine ⟨fun j => ⟨kap j, kap_cocycle j, fun _ _ => rfl⟩, mumford, fun j ω h => classify j h, ?_⟩
  intro V _ _ _ π hπ j
  obtain ⟨ω, hω, hd⟩ := exists_form π hπ
  have : ∀ c : ℂ, (∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E, defect (shift π f) D E = (c * quillen j D E) • (1 : Module.End ℂ V)) ↔
      ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E, ω D E = c * quillen j D E + f ⁅D, E⁆ := by
    intro c
    refine exists_congr fun f => forall_congr' fun D => forall_congr' fun E => ?_
    rw [defect_shift, hd, ← sub_smul]
    constructor
    · intro h; have := smul_one_inj h; linear_combination this
    · intro h; rw [h, add_sub_cancel_right]
  simp only [this]
  exact classify j hω

end OMA.P_mo_480131

theorem OMA.solution : type_of% @OMA.S_mo_480131.main := OMA.P_mo_480131.solution
