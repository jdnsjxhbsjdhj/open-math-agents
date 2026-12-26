import OMAStatements.S_mo_103796

open OMA.S_mo_103796 MvPolynomial LinearAlgebra.Projectivization

namespace OMA.P_mo_103796

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem hom_smul {n m : ℕ} {F : MvPolynomial (Fin n) k} (hF : F.IsHomogeneous m) (c : K)
    (v : Fin n → K) : aeval (fun i => c * v i) F = c ^ m * aeval v F := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hF (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  have h2 : ∏ i, (c * v i) ^ d i = c ^ m * ∏ i, v i ^ d i := by
    rw [← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
  rw [h2]; ring

theorem val_smul {m : ℕ} {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m) (c a b : K) :
    val f (c * a) (c * b) = c ^ m * val f a b := by
  unfold val
  rw [← hom_smul hf]
  congr 2
  ext i; fin_cases i <;> rfl

theorem val_zero {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m) :
    val f (0 : K) 0 = 0 := by
  have := val_smul hf (0 : K) 0 0
  rwa [zero_mul, zero_pow (by omega), zero_mul] at this

theorem rep_eq {n : ℕ} (v : Fin n → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, (Projectivization.mk K v hv).rep i = c * v i := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨a, a.ne_zero, fun i => by rw [← ha]; rfl⟩

theorem mk_eq {n : ℕ} {v w : Fin n → K} (hv : v ≠ 0) (hw : w ≠ 0) (c : K) (h : ∀ i, c * w i = v i) :
    Projectivization.mk K v hv = Projectivization.mk K w hw :=
  (Projectivization.mk_eq_mk_iff' K v w hv hw).2 ⟨c, funext h⟩

theorem curve_mk {m : ℕ} {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m) (v : Fin 3 → K)
    (hv : v ≠ 0) : OnCurve f m (Projectivization.mk K v hv) ↔ v 2 ^ m = val f (v 0) (v 1) := by
  obtain ⟨c, hc, h⟩ := rep_eq v hv
  unfold OnCurve
  rw [h, h, h, val_smul hf, mul_pow]
  exact mul_right_inj' (pow_ne_zero m hc)

theorem surface_mk {m : ℕ} {f g : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous m) (v : Fin 4 → K) (hv : v ≠ 0) :
    OnSurface f g (Projectivization.mk K v hv) ↔ val f (v 0) (v 1) = val g (v 2) (v 3) := by
  obtain ⟨c, hc, h⟩ := rep_eq v hv
  unfold OnSurface
  rw [h, h, h, h, val_smul hf, val_smul hg]
  exact mul_right_inj' (pow_ne_zero m hc)

theorem phi_smul (v w v' w' : Fin 3 → K) (a b : K) (hv : ∀ i, v' i = a * v i) (hw : ∀ i, w' i = b * w i) :
    ∀ i, phi v' w' i = (a * b) * phi v w i := by
  intro i
  unfold phi
  rw [hv, hv, hv, hw, hw, hw]
  fin_cases i
  · change a * v 0 * (b * w 2) = a * b * (v 0 * w 2); ring
  · change a * v 1 * (b * w 2) = a * b * (v 1 * w 2); ring
  · change b * w 0 * (a * v 2) = a * b * (w 0 * v 2); ring
  · change b * w 1 * (a * v 2) = a * b * (w 1 * v 2); ring

theorem maps_mk (v w : Fin 3 → K) (hv : v ≠ 0) (hw : w ≠ 0) (h : phi v w ≠ 0) :
    Maps (Projectivization.mk K v hv) (Projectivization.mk K w hw) (Projectivization.mk K (phi v w) h) := by
  obtain ⟨a, ha, h1⟩ := rep_eq v hv
  obtain ⟨b, hb, h2⟩ := rep_eq w hw
  have h3 := phi_smul _ _ _ _ a b h1 h2
  have hab := mul_ne_zero ha hb
  have h4 : phi (Projectivization.mk K v hv).rep (Projectivization.mk K w hw).rep ≠ 0 := by
    intro h0
    apply h
    ext i
    have := h3 i
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hab
  exact ⟨h4, (mk_eq h4 h (a * b) fun i => (h3 i).symm).symm⟩

theorem maps_surface {m : ℕ} {f g : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous m) {p q : ℙ K (Fin 3 → K)} {x : ℙ K (Fin 4 → K)}
    (hp : OnCurve f m p) (hq : OnCurve g m q) (h : Maps p q x) : OnSurface f g x := by
  obtain ⟨h0, rfl⟩ := h
  rw [surface_mk hf hg]
  change val f (p.rep 0 * q.rep 2) (p.rep 1 * q.rep 2) = val g (q.rep 0 * p.rep 2) (q.rep 1 * p.rep 2)
  unfold OnCurve at hp hq
  rw [mul_comm _ (q.rep 2), mul_comm _ (q.rep 2), mul_comm _ (p.rep 2), mul_comm _ (p.rep 2),
    val_smul hf, val_smul hg, ← hp, ← hq, mul_comm]

theorem curve_ne {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
    {p : ℙ K (Fin 3 → K)} (hp : OnCurve f m p) : ¬ (p.rep 0 = 0 ∧ p.rep 1 = 0) := by
  rintro ⟨h0, h1⟩
  unfold OnCurve at hp
  rw [h0, h1, val_zero hm hf] at hp
  have h2 := eq_zero_of_pow_eq_zero hp
  apply p.rep_nonzero
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem defined {m : ℕ} (hm : 1 ≤ m) {f g : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous m) {p q : ℙ K (Fin 3 → K)} (hp : OnCurve f m p) (hq : OnCurve g m q) :
    (∃ x, Maps p q x) ↔ p.rep 2 ≠ 0 ∨ q.rep 2 ≠ 0 := by
  constructor
  · rintro ⟨x, h, _⟩
    by_contra hc
    push Not at hc
    apply h
    unfold phi
    rw [hc.1, hc.2]
    ext i; fin_cases i <;> simp
  · intro h
    have h1 : phi p.rep q.rep ≠ 0 := by
      intro h0
      have e0 : p.rep 0 * q.rep 2 = 0 := congrFun h0 0
      have e1 : p.rep 1 * q.rep 2 = 0 := congrFun h0 1
      have e2 : q.rep 0 * p.rep 2 = 0 := congrFun h0 2
      have e3 : q.rep 1 * p.rep 2 = 0 := congrFun h0 3
      rcases h with h | h
      · exact curve_ne hm hg hq ⟨(mul_eq_zero.1 e2).resolve_right h, (mul_eq_zero.1 e3).resolve_right h⟩
      · exact curve_ne hm hf hp ⟨(mul_eq_zero.1 e0).resolve_right h, (mul_eq_zero.1 e1).resolve_right h⟩
    exact ⟨_, h1, rfl⟩

section fibre
variable {m : ℕ} (hm : 1 ≤ m) {f g : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
  (hg : g.IsHomogeneous m)

theorem vec_ne {a b c : K} (h : c ≠ 0) : ![a, b, c] ≠ 0 := fun h0 => h (congrFun h0 2)

open Classical in
/-- The point of the product given by an m-th root of the value of f. -/
noncomputable def pr (x : ℙ K (Fin 4 → K)) (t : K) : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) :=
  if h : t ≠ 0 then (Projectivization.mk K ![x.rep 0, x.rep 1, t] (vec_ne h),
    Projectivization.mk K ![x.rep 2, x.rep 3, t] (vec_ne h)) else (Classical.choice ⟨Projectivization.mk K ![0, 0, 1] (vec_ne one_ne_zero)⟩, Projectivization.mk K ![0, 0, 1] (vec_ne one_ne_zero))

include hm hf hg

theorem fibre (x : ℙ K (Fin 4 → K)) (hx : OnSurface f g x) (h0 : val f (x.rep 0) (x.rep 1) ≠ 0) :
    {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) | OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 x} =
      pr x '' {t : K | t ^ m = val f (x.rep 0) (x.rep 1)} := by
  ext ⟨p, q⟩
  constructor
  · rintro ⟨hp, hq, hne, hxe⟩
    change OnCurve f m p at hp
    change OnCurve g m q at hq
    obtain ⟨a, ha, h1⟩ := rep_eq _ hne
    rw [← hxe] at h1
    have e0 : x.rep 0 = a * (p.rep 0 * q.rep 2) := h1 0
    have e1 : x.rep 1 = a * (p.rep 1 * q.rep 2) := h1 1
    have e2 : x.rep 2 = a * (q.rep 0 * p.rep 2) := h1 2
    have e3 : x.rep 3 = a * (q.rep 1 * p.rep 2) := h1 3
    unfold OnCurve at hp hq
    have ht : (a * p.rep 2 * q.rep 2) ^ m = val f (x.rep 0) (x.rep 1) := by
      rw [e0, e1, show a * (p.rep 0 * q.rep 2) = (a * q.rep 2) * p.rep 0 by ring,
        show a * (p.rep 1 * q.rep 2) = (a * q.rep 2) * p.rep 1 by ring, val_smul hf, ← hp]
      ring
    have ht0 : a * p.rep 2 * q.rep 2 ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at ht; exact h0 ht.symm
    refine ⟨a * p.rep 2 * q.rep 2, ht, ?_⟩
    unfold pr
    rw [dif_pos ht0]
    apply Prod.ext
    · change _ = p
      conv_rhs => rw [← p.mk_rep]
      refine mk_eq _ _ (a * q.rep 2) fun i => ?_
      fin_cases i
      · change a * q.rep 2 * p.rep 0 = x.rep 0; rw [e0]; ring
      · change a * q.rep 2 * p.rep 1 = x.rep 1; rw [e1]; ring
      · change a * q.rep 2 * p.rep 2 = a * p.rep 2 * q.rep 2; ring
    · change _ = q
      conv_rhs => rw [← q.mk_rep]
      refine mk_eq _ _ (a * p.rep 2) fun i => ?_
      fin_cases i
      · change a * p.rep 2 * q.rep 0 = x.rep 2; rw [e2]; ring
      · change a * p.rep 2 * q.rep 1 = x.rep 3; rw [e3]; ring
      · rfl
  · rintro ⟨t, ht, hz⟩
    have ht' : t ^ m = val f (x.rep 0) (x.rep 1) := ht
    have ht0 : t ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at ht'; exact h0 ht'.symm
    unfold pr at hz
    rw [dif_pos ht0] at hz
    rw [← hz]
    refine ⟨(curve_mk hf _ _).2 ht', (curve_mk hg _ _).2 (ht'.trans hx), ?_⟩
    have h1 : ∀ i, t * x.rep i = phi ![x.rep 0, x.rep 1, t] ![x.rep 2, x.rep 3, t] i := by
      intro i; fin_cases i
      · exact mul_comm _ _
      · exact mul_comm _ _
      · exact mul_comm _ _
      · exact mul_comm _ _
    have h2 : phi ![x.rep 0, x.rep 1, t] ![x.rep 2, x.rep 3, t] ≠ 0 := by
      intro h
      apply x.rep_nonzero
      ext i
      have := h1 i
      rw [h] at this
      exact (mul_eq_zero.1 this).resolve_left ht0
    have h3 := maps_mk _ _ (vec_ne ht0) (vec_ne ht0) h2
    have h4 : Projectivization.mk K _ h2 = x := by
      conv_rhs => rw [← x.mk_rep]
      exact mk_eq _ _ t h1
    rwa [h4] at h3

theorem pr_inj (x : ℙ K (Fin 4 → K)) (h0 : val f (x.rep 0) (x.rep 1) ≠ 0) :
    Set.InjOn (pr x) {t : K | t ^ m = val f (x.rep 0) (x.rep 1)} := by
  intro s hs t ht hst
  have hne : ∀ t : K, t ^ m = val f (x.rep 0) (x.rep 1) → t ≠ 0 := by
    rintro t ht rfl; rw [zero_pow (by omega)] at ht; exact h0 ht.symm
  unfold pr at hst
  rw [dif_pos (hne s hs), dif_pos (hne t ht)] at hst
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 (congrArg Prod.fst hst)
  have c0 : c * x.rep 0 = x.rep 0 := congrFun hc 0
  have c1 : c * x.rep 1 = x.rep 1 := congrFun hc 1
  have c2 : c * t = s := congrFun hc 2
  have h1 : c = 1 := by
    by_contra h
    have h2 : ∀ y : K, c * y = y → y = 0 := fun y hy => by
      have : (c - 1) * y = 0 := by rw [sub_mul, hy, one_mul, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
    rw [h2 _ c0, h2 _ c1, val_zero hm hf] at h0
    exact h0 rfl
  rw [← c2, h1, one_mul]
end fibre

section roots
variable [IsAlgClosed K]

theorem roots_nonempty {m : ℕ} (hm : 1 ≤ m) (h : K) : {t : K | t ^ m = h}.Nonempty :=
  IsAlgClosed.exists_pow_nat_eq h (by omega)

theorem roots_eq {m : ℕ} (hm : 1 ≤ m) (h : K) :
    {t : K | t ^ m = h} = (Polynomial.X ^ m - Polynomial.C h : Polynomial K).rootSet K := by
  ext t
  rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero (by omega) h)]
  simp [sub_eq_zero]

theorem roots_card {m : ℕ} (hm : 1 ≤ m) {h : K} (h0 : h ≠ 0) (hmk : (m : K) ≠ 0) :
    {t : K | t ^ m = h}.ncard = m := by
  rw [roots_eq hm, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree (Polynomial.separable_X_pow_sub_C h hmk h0)
      (IsAlgClosed.splits _), Polynomial.natDegree_X_pow_sub_C]
end roots

section dense

/-- The restriction of a binary form to a line is a polynomial of degree at most m, with top coefficient
the value at the direction. -/
theorem line_coeff {m : ℕ} {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m) (a b u v : K) :
    ∃ P : Polynomial K, P.natDegree ≤ m ∧ P.coeff m = val f u v ∧
      ∀ s, P.eval s = val f (a + s * u) (b + s * v) := by
  let G : Fin 2 → Polynomial K := ![Polynomial.C a + Polynomial.X * Polynomial.C u,
    Polynomial.C b + Polynomial.X * Polynomial.C v]
  have hG : ∀ i, (G i).natDegree ≤ 1 := by
    intro i; fin_cases i
    · change (Polynomial.C a + Polynomial.X * Polynomial.C u).natDegree ≤ 1
      compute_degree
    · change (Polynomial.C b + Polynomial.X * Polynomial.C v).natDegree ≤ 1
      compute_degree
  have hG1 : ∀ i, (G i).coeff 1 = ![u, v] i := by
    intro i; fin_cases i
    · change (Polynomial.C a + Polynomial.X * Polynomial.C u).coeff 1 = u
      simp [Polynomial.coeff_C]
    · change (Polynomial.C b + Polynomial.X * Polynomial.C v).coeff 1 = v
      simp [Polynomial.coeff_C]
  have hdeg : ∀ d ∈ f.support, d 0 + d 1 = m := by
    intro d hd
    have h1 := hf (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
    simpa using h1
  have hp : ∀ i (n : ℕ), (G i ^ n).natDegree ≤ n := fun i n =>
    (Polynomial.natDegree_pow_le_of_le n (hG i)).trans (by omega)
  refine ⟨∑ d ∈ f.support, Polynomial.C (algebraMap k K (coeff d f)) * (G 0 ^ d 0 * G 1 ^ d 1), ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [← hdeg d hd]
    exact Polynomial.natDegree_mul_le_of_le (hp 0 _) (hp 1 _)
  · rw [Polynomial.finset_sum_coeff]
    unfold val
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Polynomial.coeff_C_mul, Fin.prod_univ_two, ← hdeg d hd,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hp 0 _) (hp 1 _)]
    have h2 : ∀ i (n : ℕ), (G i ^ n).coeff n = (G i).coeff 1 ^ n := fun i n => by
      have := Polynomial.coeff_pow_of_natDegree_le (m := n) (hG i)
      rwa [mul_one] at this
    rw [h2, h2, hG1, hG1]
  · intro s
    rw [Polynomial.eval_finset_sum]
    unfold val
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow]
    change _ * ((Polynomial.C a + Polynomial.X * Polynomial.C u).eval s ^ _ *
      (Polynomial.C b + Polynomial.X * Polynomial.C v).eval s ^ _) = _ * ((a + s * u) ^ _ * (b + s * v) ^ _)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

variable [IsAlgClosed K]

theorem exists_val_ne (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) : ∃ u v : K, val f u v ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  have h1 : MvPolynomial.map (algebraMap k K) f = 0 := by
    haveI := IsAlgClosed.instInfinite (K := K)
    apply MvPolynomial.funext
    intro x
    rw [eval_map, map_zero, ← aeval_def]
    have h2 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [h2]; exact h _ _
  exact (MvPolynomial.map_injective _ (algebraMap k K).injective) (by rw [h1, map_zero])

/-- Two-step evaluation of a polynomial in two variables. -/
theorem eval_two (G : Fin 4 → Polynomial (Polynomial K)) (H : MvPolynomial (Fin 4) K) (s r : K) :
    ((aeval G H).map (Polynomial.evalRingHom s)).eval r =
      eval (fun i => ((G i).map (Polynomial.evalRingHom s)).eval r) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    change ((Polynomial.C (Polynomial.C a)).map _).eval r = a
    simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]

theorem dvd_pow_of_roots {P Q : Polynomial K} {m : ℕ} (hP : P ≠ 0) (hd : P.natDegree ≤ m)
    (h : ∀ r, P.eval r = 0 → Q.eval r = 0) : P ∣ Q ^ m := by
  classical
  by_cases hQ : Q = 0
  · by_cases hm : m = 0
    · subst hm
      rw [pow_zero]
      exact (Polynomial.isUnit_iff_degree_eq_zero.2 (by
        rw [Polynomial.degree_eq_natDegree hP, Nat.le_zero.1 hd]; rfl)).dvd
    · rw [hQ, zero_pow hm]; exact dvd_zero _
  · refine (IsAlgClosed.splits P).dvd_of_roots_le_roots hP ?_
    rw [Multiset.le_iff_count]
    intro r
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    by_cases hr : r ∈ P.roots
    · have h1 : 1 ≤ Q.roots.count r := by
        rw [Multiset.one_le_count_iff_mem, Polynomial.mem_roots hQ]
        exact h r ((Polynomial.mem_roots hP).1 hr)
      calc P.roots.count r ≤ P.roots.card := Multiset.count_le_card _ _
        _ ≤ m := (Polynomial.card_roots' P).trans hd
        _ ≤ m * Q.roots.count r := Nat.le_mul_of_pos_right _ h1
    · rw [Multiset.count_eq_zero_of_notMem hr]; exact Nat.zero_le _

theorem dense {m : ℕ} (hm : 1 ≤ m) {f g : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous m) (hf0 : f ≠ 0) (hg0 : g ≠ 0) (H : MvPolynomial (Fin 4) K)
    (hH : ∀ Y : Fin 4 → K, val f (Y 0) (Y 1) = val g (Y 2) (Y 3) → val f (Y 0) (Y 1) ≠ 0 → eval Y H = 0)
    (Y : Fin 4 → K) (hY : val f (Y 0) (Y 1) = val g (Y 2) (Y 3)) : eval Y H = 0 := by
  obtain ⟨u0, u1, hu⟩ := exists_val_ne (K := K) f hf0
  obtain ⟨w0, w1, hw⟩ := exists_val_ne (K := K) g hg0
  obtain ⟨φ, _, hφm, hφ⟩ := line_coeff hf (Y 0) (Y 1) u0 u1
  obtain ⟨ψ, hψd, hψm, hψ⟩ := line_coeff hg (Y 2) (Y 3) w0 w1
  have hφ0 : φ ≠ 0 := by rintro rfl; rw [Polynomial.coeff_zero] at hφm; exact hu hφm.symm
  set c := val g w0 w1
  let Ψ : Polynomial (Polynomial K) :=
    Polynomial.C (Polynomial.C c⁻¹) * (ψ.map Polynomial.C - Polynomial.C φ)
  have hΨs : ∀ s, Ψ.map (Polynomial.evalRingHom s) =
      Polynomial.C c⁻¹ * (ψ - Polynomial.C (φ.eval s)) := by
    intro s
    change (Polynomial.C (Polynomial.C c⁻¹) * (ψ.map Polynomial.C - Polynomial.C φ)).map _ = _
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C, Polynomial.map_C]
    have : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by ext a; simp
    rw [this, Polynomial.map_id]
    simp
  have hΨe : ∀ s r, (Ψ.map (Polynomial.evalRingHom s)).eval r = c⁻¹ * (ψ.eval r - φ.eval s) := by
    intro s r; rw [hΨs]; simp
  have hΨd : Ψ.natDegree ≤ m := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C]
    exact max_le (Polynomial.natDegree_map_le.trans hψd) (Nat.zero_le _)
  have hΨm : Ψ.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hΨd ?_
    change (Polynomial.C (Polynomial.C c⁻¹) * (ψ.map Polynomial.C - Polynomial.C φ)).coeff m = 1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, hψm,
      Polynomial.coeff_C_ne_zero (by omega), sub_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hw,
      Polynomial.C_1]
  let G : Fin 4 → Polynomial (Polynomial K) :=
    ![Polynomial.C (Polynomial.C (Y 0) + Polynomial.X * Polynomial.C u0),
      Polynomial.C (Polynomial.C (Y 1) + Polynomial.X * Polynomial.C u1),
      Polynomial.C (Polynomial.C (Y 2)) + Polynomial.X * Polynomial.C (Polynomial.C w0),
      Polynomial.C (Polynomial.C (Y 3)) + Polynomial.X * Polynomial.C (Polynomial.C w1)]
  let η := aeval G H
  have hη : ∀ s r, (η.map (Polynomial.evalRingHom s)).eval r =
      eval ![Y 0 + s * u0, Y 1 + s * u1, Y 2 + r * w0, Y 3 + r * w1] H := by
    intro s r
    rw [eval_two]
    congr 2
    ext i; fin_cases i <;> simp [G] <;> ring
  have hdiv : ∀ s, φ.eval s ≠ 0 →
      Ψ.map (Polynomial.evalRingHom s) ∣ (η.map (Polynomial.evalRingHom s)) ^ m := by
    intro s hs
    refine dvd_pow_of_roots (hΨm.map _).ne_zero (Polynomial.natDegree_map_le.trans hΨd) fun r hr => ?_
    rw [hΨe] at hr
    have h1 : ψ.eval r = φ.eval s :=
      sub_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (inv_ne_zero hw))
    rw [hφ, hψ] at h1
    rw [hφ] at hs
    rw [hη]
    exact hH ![Y 0 + s * u0, Y 1 + s * u1, Y 2 + r * w0, Y 3 + r * w1] h1.symm hs
  have hrem : η ^ m %ₘ Ψ = 0 := by
    ext1 i
    rw [Polynomial.coeff_zero]
    haveI := IsAlgClosed.instInfinite (K := K)
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hfin : {s | φ.IsRoot s}.Finite := by
      by_contra hinf
      exact hφ0 (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
    refine (hfin.infinite_compl).mono fun s hs => ?_
    have h1 : (η ^ m %ₘ Ψ).map (Polynomial.evalRingHom s) = 0 := by
      rw [Polynomial.map_modByMonic _ hΨm, Polynomial.map_pow,
        Polynomial.modByMonic_eq_zero_iff_dvd (hΨm.map _)]
      exact hdiv s hs
    have h2 := congrArg (fun P => Polynomial.coeff P i) h1
    simpa using h2
  obtain ⟨Q, hQ⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hΨm).1 hrem
  have h1 := congrArg (fun P => (P.map (Polynomial.evalRingHom (0 : K))).eval 0) hQ
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow] at h1
  rw [hΨe, hη, hφ, hψ] at h1
  simp only [zero_mul, add_zero] at h1
  rw [hY, sub_self, mul_zero, zero_mul] at h1
  have h2 := eq_zero_of_pow_eq_zero h1
  have h3 : ![Y 0, Y 1, Y 2, Y 3] = Y := by ext i; fin_cases i <;> rfl
  rwa [h3] at h2
end dense

end OMA.P_mo_103796

open OMA.P_mo_103796

theorem OMA.solution : type_of% @OMA.S_mo_103796.main := by
  intro k K _ _ _ _ m hm
  refine ⟨?_, ?_⟩
  · intro f g hf hg hf0 hg0
    refine ⟨fun p q hp hq => ⟨defined hm hf hg hp hq, fun x h => maps_surface hf hg hp hq h⟩, ?_, ?_⟩
    · intro d H hH hv x hx
      refine dense hm hf hg hf0 hg0 H ?_ x.rep hx
      intro Y hY hY0
      have hYne : Y ≠ 0 := by
        rintro rfl; exact hY0 (val_zero hm hf)
      let y := Projectivization.mk K Y hYne
      obtain ⟨c, hc, hrep⟩ := rep_eq Y hYne
      have hy : OnSurface f g y := (surface_mk hf hg Y hYne).2 hY
      have hy0 : val f (y.rep 0) (y.rep 1) ≠ 0 := by
        rw [hrep, hrep, val_smul hf]; exact mul_ne_zero (pow_ne_zero m hc) hY0
      obtain ⟨t, ht⟩ := roots_nonempty hm (val f (y.rep 0) (y.rep 1))
      have hz : pr y t ∈ {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) |
          OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 y} := by
        rw [fibre hm hf hg y hy hy0]; exact ⟨t, ht, rfl⟩
      have h1 := hv _ _ _ hz.1 hz.2.1 hz.2.2
      have h2 : eval y.rep H = c ^ d * eval Y H := by
        have := hom_smul hH c Y
        rw [show y.rep = fun i => c * Y i from funext hrep]
        exact this
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero d hc)
    · intro x hx h0
      rw [fibre hm hf hg x hx h0]
      refine ⟨(roots_nonempty hm _).image _, Set.Finite.image _ ?_, fun hmk => ?_⟩
      · rw [roots_eq hm]; exact Polynomial.rootSet_finite _ _
      · rw [Set.ncard_image_of_injOn (pr_inj hm hf hg x h0), roots_card hm h0]
        rw [← map_natCast (algebraMap k K)]
        exact (map_ne_zero _).2 hmk
  · intro a b c d ha hb hc hd
    have hhom : ∀ (n : ℕ) (a : k) (i : Fin n), (C a * X i ^ m : MvPolynomial (Fin n) k).IsHomogeneous m := by
      intro n a i
      have := (isHomogeneous_C (Fin n) a).mul ((isHomogeneous_X k i).pow m)
      rwa [zero_add, one_mul] at this
    have hval : ∀ (a b x y : _), val (C a * X 0 ^ m + C b * X 1 ^ m : MvPolynomial (Fin 2) k) (x : K) y =
        algebraMap k K a * x ^ m + algebraMap k K b * y ^ m := by
      intro a b x y
      unfold val
      rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_C, aeval_X, aeval_X]
      rfl
    have hne : ∀ a b : k, a ≠ 0 → (C a * X 0 ^ m + C b * X 1 ^ m : MvPolynomial (Fin 2) k) ≠ 0 := by
      intro a b ha h
      have h1 := hval a b (1 : K) 0
      rw [h, zero_pow (by omega)] at h1
      unfold val at h1
      rw [map_zero, one_pow, mul_one, mul_zero, add_zero] at h1
      exact ha ((map_eq_zero _).1 h1.symm)
    refine ⟨C a * X 0 ^ m + C b * X 1 ^ m, C (-c) * X 0 ^ m + C (-d) * X 1 ^ m,
      (hhom 2 a 0).add (hhom 2 b 1), (hhom 2 (-c) 0).add (hhom 2 (-d) 1), hne a b ha,
      hne _ _ (neg_ne_zero.2 hc), fun x => ?_, fun hmk x => ?_⟩
    · unfold OnSurface
      rw [hval, hval]
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, map_neg]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    · obtain ⟨i, hi⟩ : ∃ i, x.rep i ≠ 0 := by
        by_contra h
        push Not at h
        exact x.rep_nonzero (funext h)
      have hmK : (m : K) ≠ 0 := by
        rw [← map_natCast (algebraMap k K)]; exact (map_ne_zero _).2 hmk
      refine ⟨i, ?_⟩
      fin_cases i
      · have : algebraMap k K a * (m * x.rep 0 ^ (m - 1)) ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 ha) (mul_ne_zero hmK (pow_ne_zero _ hi))
        simpa [pderiv_X, Pi.single_apply] using this
      · have : algebraMap k K b * (m * x.rep 1 ^ (m - 1)) ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hb) (mul_ne_zero hmK (pow_ne_zero _ hi))
        simpa [pderiv_X, Pi.single_apply] using this
      · have : algebraMap k K c * (m * x.rep 2 ^ (m - 1)) ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hc) (mul_ne_zero hmK (pow_ne_zero _ hi))
        simpa [pderiv_X, Pi.single_apply] using this
      · have : algebraMap k K d * (m * x.rep 3 ^ (m - 1)) ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hd) (mul_ne_zero hmK (pow_ne_zero _ hi))
        simpa [pderiv_X, Pi.single_apply] using this
