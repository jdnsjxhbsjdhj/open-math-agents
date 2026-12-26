import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R2

/-! Finite Fourier estimates for unions of blocks. -/

open Finset Erdos1192 ZMod
open scoped ComplexConjugate

namespace BlockEnergy

noncomputable def energy (N r : ℕ) (A : Finset ℕ) :=
  ∑ n ∈ range N, (f_r A r n)^2

noncomputable def wave {N : ℕ} [NeZero N] (A : Finset ℕ) (x : ZMod N) : ℂ :=
  ∑ a ∈ A, stdAddChar (x * (a : ZMod N))

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 500000 in
lemma expand (A : Finset ℕ) (r : ℕ) (h : ∀ a ∈ A, r*a < N) (x : ZMod N) :
    wave A x ^ r = ∑ n ∈ range N, (f_r A r n : ℂ) * stdAddChar (x * (n : ZMod N)) := by
  let S := Fintype.piFinset (fun _ : Fin r => A)
  let g := fun v : Fin r → ℕ => ∑ i, v i
  have hg : ∀ v ∈ S, g v ∈ range N := by
    intro v hv
    have hle : g v ≤ r * A.sup id := by
      simpa using sum_le_sum (s := univ) (f := v) (g := fun _ => A.sup id)
        (fun i _ => le_sup (f := id) (Fintype.mem_piFinset.mp hv i))
    apply mem_range.mpr
    apply lt_of_le_of_lt hle
    by_cases ha : A.Nonempty
    · obtain ⟨a, he, eq⟩ := exists_mem_eq_sup A ha id
      rw [eq]
      exact h a he
    · simp [not_nonempty_iff_eq_empty.mp ha, NeZero.pos N]
  calc
    _ = ∏ _ : Fin r, ∑ a ∈ A, stdAddChar (x * (a : ZMod N)) := by simp [wave]
    _ = ∑ v ∈ S, stdAddChar (x * (g v : ZMod N)) := by
      rw [prod_univ_sum]
      apply sum_congr rfl
      intro v _
      simp only [g, Nat.cast_sum, mul_sum]
      suffices ∀ s : Finset (Fin r), ∏ i ∈ s, stdAddChar (x * (v i : ZMod N)) =
          stdAddChar (∑ i ∈ s, x * (v i : ZMod N)) from this _
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, AddChar.map_add_eq_mul, ih]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hg]
      apply sum_congr rfl
      intro n _
      have hc : f_r A r n = (S.filter fun v => g v = n).card := by
        rw [← Set.ncard_coe_finset]
        unfold f_r
        congr 1
        ext v
        simp [S, g]
      rw [hc, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

lemma parseval (c : ℕ → ℕ) :
    (∑ x : ZMod N, (∑ n ∈ range N, (c n : ℂ) * stdAddChar (x * (n : ZMod N))) *
      conj (∑ n ∈ range N, (c n : ℂ) * stdAddChar (x * (n : ZMod N)))) =
      (N : ℂ) * ∑ n ∈ range N, (c n : ℂ)^2 := by
  simp only [map_sum, map_mul, map_natCast, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  rw [sum_eq_single_of_mem n hn]
  · simp only [← AddChar.map_neg_eq_conj, mul_mul_mul_comm (c n : ℂ) (_ : ℂ) (c n : ℂ),
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, sq]
  · intro m hm hmn
    have ne : (m : ZMod N) - (n : ZMod N) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt (mem_range.mp hn), Nat.mod_eq_of_lt (mem_range.mp hm)]
      exact hmn
    simp only [← AddChar.map_neg_eq_conj, mul_mul_mul_comm (c m : ℂ) (_ : ℂ) (c n : ℂ),
      ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_sum,
      AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), if_neg ne, Nat.cast_zero, mul_zero]

lemma identity (A : Finset ℕ) (r : ℕ) (h : ∀ a ∈ A, r*a < N) :
    ∑ x : ZMod N, ‖wave A x‖ ^ (r*2) = (N : ℝ) * energy N r A := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, pow_mul, ← norm_pow _ r, Complex.sq_norm, ← Complex.mul_conj,
    expand A r h, parseval, energy]
  push_cast
  rfl

lemma triangle (A B : Finset ℕ) (r : ℕ) (hr : 3 ≤ r) (hd : Disjoint A B)
    (h : ∀ a ∈ A ∪ B, r*a < N) :
    (energy N r (A ∪ B) : ℝ) ^ ((↑(r*2 : ℕ) : ℝ)⁻¹) ≤
    (energy N r A : ℝ) ^ ((↑(r*2 : ℕ) : ℝ)⁻¹) +
    (energy N r B : ℝ) ^ ((↑(r*2 : ℕ) : ℝ)⁻¹) := by
  let p := r*2
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by unfold p; omega)
  have m := Real.Lp_add_le_of_nonneg (univ : Finset (ZMod N))
    (f := fun x => ‖wave A x‖) (g := fun x => ‖wave B x‖) hp
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_natCast, one_div] at m
  have t : (∑ x : ZMod N, ‖wave (A ∪ B) x‖ ^ p) ^ ((p : ℝ)⁻¹) ≤ _ :=
    le_trans (Real.rpow_le_rpow (by positivity) (sum_le_sum fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by unfold wave; rw [sum_union hd]; exact norm_add_le ..) p)
        (by positivity)) m
  unfold p at t
  rw [identity _ _ h, identity A r (fun a ha => h a (mem_union_left _ ha)),
    identity B r (fun a ha => h a (mem_union_right _ ha))] at t
  simp only [Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg _), ← mul_add] at t
  have hn : 0 < N := NeZero.pos N
  exact le_of_mul_le_mul_left t (by positivity)

lemma mono (A B : Finset ℕ) (r L : ℕ) (h : A ⊆ B) : energy L r A ≤ energy L r B := by
  apply sum_le_sum
  intro n _
  apply Nat.pow_le_pow_left
  apply Set.ncard_le_ncard
  · exact fun v hv => ⟨fun i => h (hv.1 i), hv.2⟩
  · exact (Fintype.piFinset (fun _ : Fin r => B)).finite_toSet.subset
      fun v hv => Fintype.mem_piFinset.mpr hv.1

lemma constant (p C : ℕ) (hp : 0 < p) :
    ∃ K : ℕ, C ≤ K ∧ ∀ j : ℕ,
      ((K * 2^j : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) +
      ((C * 2^(j+1) : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) ≤
      ((K * 2^(j+1) : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) := by
  let t := (p : ℝ)⁻¹
  let q := (2 : ℝ)^t
  have ht : 0 < t := by unfold t; positivity
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ht
  obtain ⟨K, hk⟩ := exists_nat_gt (max (C : ℝ) (((C : ℝ)^t*q/(q-1))^p))
  have hC := (le_max_left _ _).trans hk.le
  refine ⟨K, by exact_mod_cast hC, ?_⟩
  have hpos : 0 < q-1 := sub_pos.mpr hq
  have b := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hk.le) ht.le
  unfold t at b
  rw [Real.pow_rpow_inv_natCast (by positivity) hp.ne'] at b
  have d := (div_le_iff₀ hpos).mp b
  intro j
  push_cast
  rw [pow_succ]
  simp only [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (K : ℝ)) (by positivity : (0 : ℝ) ≤ 2^j),
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2^j * 2),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2^j) (by norm_num : (0 : ℝ) ≤ 2)]
  change (K : ℝ)^t * ((2 : ℝ)^j)^t + (C : ℝ)^t * (((2 : ℝ)^j)^t * q) ≤
    (K : ℝ)^t * (((2 : ℝ)^j)^t * q)
  change (C : ℝ)^t * q ≤ (K : ℝ)^t * (q-1) at d
  linarith only [mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ ((2 : ℝ)^j)^t)]

end BlockEnergy

open BlockEnergy

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R2.H1 := by
  intro r hr C
  obtain ⟨K, hK, step⟩ := constant (r*2) C (by omega)
  refine ⟨K, ?_⟩
  intro j B hb x
  let U := fun i => (range (i+1)).biUnion B
  have eq : {a | ∃ k ≤ j, a ∈ B k} = (U j : Set ℕ) := by
    ext a
    simp [U]
  rw [eq]
  let N := x + r * (U j).sup id + 1
  have : NeZero N := ⟨by unfold N; omega⟩
  have big : ∀ a ∈ U j, r*a < N := by
    intro a ha
    have ha' : a ≤ (U j).sup id := le_sup (f := id) ha
    unfold N
    exact Nat.lt_succ_of_le (Nat.le_add_left_of_le (Nat.mul_le_mul_left r ha'))
  have bound (i : ℕ) (hi : i ≤ j) : energy N r (B i) ≤ C*2^i :=
    hb i hi (x + r * (U j).sup id)
  suffices ∀ i ≤ j, energy N r (U i) ≤ K*2^i by
    refine le_trans (sum_le_sum_of_subset ?_) (this j le_rfl)
    exact range_mono (by unfold N; omega)
  intro i hi
  induction i with
  | zero =>
    simpa [U] using (bound 0 hi).trans (Nat.mul_le_mul_right (2^0) hK)
  | succ i ih =>
    let D := B (i+1) \ U i
    have hu : U (i+1) = U i ∪ D := by
      dsimp [U, D]
      rw [range_add_one, biUnion_insert]
      · ext a
        simp only [mem_union, mem_sdiff]
        tauto
    have hs : U (i+1) ⊆ U j :=
      biUnion_subset_biUnion_of_subset_left B (range_mono (by omega))
    rw [hu] at hs ⊢
    have hD := (mono D _ r N sdiff_subset).trans (bound (i+1) hi)
    have hp : 0 < (↑(r*2 : ℕ) : ℝ)⁻¹ := by have : 0 < r := by omega
                                           positivity
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp).mp
    refine (triangle (U i) D r hr (Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) (fun a ha => big a (hs ha))).trans ?_
    exact (add_le_add (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (ih (by omega))) hp.le)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hD) hp.le)).trans (step i)
