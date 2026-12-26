import OMAStatements.S_mo_515218
import Mathlib

open OMA.S_mo_515218
namespace OMA

variable {n d : ℕ} (rho : Fin d → Fin n → ℤ)

theorem pair_add (a b u : Fin n → ℤ) : pair (a + b) u = pair a u + pair b u := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_smul (c : ℕ) (a u : Fin n → ℤ) : pair (c • a) u = c * pair a u := by
  simp [pair, Finset.mul_sum, mul_assoc]

/-- Functions vanishing to order at least t along the j-th torus invariant divisor. -/
def J (j : Fin d) (t : ℤ) : Submodule ℂ (Coord rho) where
  carrier := {f | ∀ m ∈ f.coeff.support, t ≤ pair m.1 (rho j)}
  zero_mem' := by intro m hm; simp at hm
  add_mem' := by
    intro f g hf hg m hm
    by_cases h : m ∈ f.coeff.support
    · exact hf m h
    · apply hg m
      rw [Finsupp.mem_support_iff] at hm ⊢
      rw [Finsupp.notMem_support_iff] at h
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, zero_add] at hm
      exact hm
  smul_mem' := by
    intro c f hf m hm
    apply hf m
    rw [Finsupp.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]

theorem J_single (j : Fin d) (t : ℤ) (m : dualMonoid rho) (c : ℂ) (h : t ≤ pair m.1 (rho j)) :
    (AddMonoidAlgebra.single m c : Coord rho) ∈ J rho j t := by
  intro x hx
  have : x = m := by
    by_contra hne
    rw [Finsupp.mem_support_iff] at hx
    apply hx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  rw [this]; exact h

theorem J_mono (j : Fin d) {s t : ℤ} (h : s ≤ t) : J rho j t ≤ J rho j s :=
  fun _ hf m hm => h.trans (hf m hm)

theorem sum_single (f : Coord rho) : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) := by
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single f.coeff).symm

theorem J_mul (j : Fin d) (s t : ℤ) (f g : Coord rho) (hf : f ∈ J rho j s) (hg : g ∈ J rho j t) :
    f * g ∈ J rho j (s + t) := by
  rw [sum_single rho f, sum_single rho g, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_
  rw [AddMonoidAlgebra.single_mul_single]
  apply J_single
  rw [AddSubmonoid.coe_add, pair_add]
  exact add_le_add (hf a ha) (hg b hb)

theorem J_zero (j : Fin d) (f : Coord rho) : f ∈ J rho j 0 := fun m _ => m.2 j

theorem J_cancel (j : Fin d) (t : ℤ) (g : dualMonoid rho) (h0 : pair g.1 (rho j) = 0) (f : Coord rho)
    (h : AddMonoidAlgebra.single g 1 * f ∈ J rho j t) : f ∈ J rho j t := by
  intro m hm
  have := h (g + m) (by
    rw [Finsupp.mem_support_iff] at hm ⊢
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := m) (fun a _ => by
      constructor
      · intro h; exact add_left_cancel h
      · rintro rfl; rfl)]
    simpa using hm)
  rw [AddSubmonoid.coe_add, pair_add, h0, zero_add] at this
  exact this

/-- Auxiliary characters: x has value one on the ray j, and every m becomes divisible by a power of x
after adding a character that vanishes on the ray j. -/
theorem chars (j : Fin d) (h1 : Ideal.span (Set.range (rho j)) = ⊤)
    (h2 : ∃ m : Fin n → ℤ, pair m (rho j) = 0 ∧ ∀ i, i ≠ j → 0 < pair m (rho i)) :
    ∃ x : dualMonoid rho, pair x.1 (rho j) = 1 ∧ ∀ m : dualMonoid rho, ∀ k : ℕ,
      (k : ℤ) ≤ pair m.1 (rho j) → ∃ g h : dualMonoid rho, pair g.1 (rho j) = 0 ∧ g + m = k • x + h := by
  obtain ⟨e, he0, he⟩ := h2
  have h3 : (1 : ℤ) ∈ Ideal.span (Set.range (rho j)) := by rw [h1]; trivial
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h3
  have hge : ∀ i, 0 ≤ pair e (rho i) := by
    intro i
    by_cases h : i = j
    · rw [h, he0]
    · exact (he i h).le
  have big : ∀ y : Fin n → ℤ, ∃ L : ℕ, ∀ i, i ≠ j → 0 ≤ pair (y + L • e) (rho i) := by
    intro y
    refine ⟨∑ i, (pair y (rho i)).natAbs, fun i hi => ?_⟩
    rw [pair_add, pair_smul]
    have a1 : (pair y (rho i)).natAbs ≤ ∑ i, (pair y (rho i)).natAbs :=
      Finset.single_le_sum (f := fun i => (pair y (rho i)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have a2 := he i hi
    have a3 : -(pair y (rho i)) ≤ ((pair y (rho i)).natAbs : ℤ) := by omega
    have a4 : ((pair y (rho i)).natAbs : ℤ) ≤ ((∑ i, (pair y (rho i)).natAbs : ℕ) : ℤ) := by exact_mod_cast a1
    have a5 : (0 : ℤ) ≤ ((∑ i, (pair y (rho i)).natAbs : ℕ) : ℤ) := by positivity
    nlinarith
  obtain ⟨K, hK⟩ := big c
  have hx1 : pair (c + K • e) (rho j) = 1 := by
    rw [pair_add, pair_smul, he0, mul_zero, add_zero]; exact hc
  refine ⟨⟨c + K • e, fun i => ?_⟩, hx1, ?_⟩
  · by_cases h : i = j
    · rw [h, hx1]; norm_num
    · exact hK i h
  · intro m k hk
    obtain ⟨L, hL⟩ := big (m.1 - k • (c + K • e))
    have hneg : ∀ a u : Fin n → ℤ, pair (-a) u = - pair a u := by intro a u; simp [pair]
    refine ⟨⟨L • e, fun i => ?_⟩, ⟨m.1 - k • (c + K • e) + L • e, fun i => ?_⟩, ?_, ?_⟩
    · rw [pair_smul]; exact mul_nonneg (by positivity) (hge i)
    · by_cases h : i = j
      · rw [h, pair_add, sub_eq_add_neg, pair_add, hneg, pair_smul, pair_smul, he0, hx1]; linarith
      · exact hL i h
    · show pair (L • e) _ = 0
      rw [pair_smul, he0, mul_zero]
    · apply Subtype.ext
      show L • e + m.1 = k • (c + K • e) + (m.1 - k • (c + K • e) + L • e)
      abel

/-- An operator of order at most r lowers the vanishing order along each invariant divisor by at most r. -/
theorem key (j : Fin d) (h1 : Ideal.span (Set.range (rho j)) = ⊤)
    (h2 : ∃ m : Fin n → ℤ, pair m (rho j) = 0 ∧ ∀ i, i ≠ j → 0 < pair m (rho i)) :
    ∀ (r : ℕ) (P : Coord rho →ₗ[ℂ] Coord rho), IsDiffOp r P → ∀ (t : ℤ) (f), f ∈ J rho j t →
      P f ∈ J rho j (t - r) := by
  obtain ⟨x, hx, hdiv⟩ := chars rho j h1 h2
  intro r
  induction r with
  | zero =>
    intro P hP t f hf
    have h := hP f 1
    rw [mul_one] at h
    rw [h]
    have := J_mul rho j t 0 f (P 1) hf (J_zero rho j _)
    simpa using this
  | succ r ih =>
    intro P hP t f hf
    have comm : ∀ a b, P (a * b) = a * P b + (P ∘ₗ LinearMap.mulLeft ℂ a - LinearMap.mulLeft ℂ a ∘ₗ P) b := by
      intro a b; simp
    have hX : (AddMonoidAlgebra.single x 1 : Coord rho) ∈ J rho j 1 := J_single rho j 1 x 1 (by rw [hx])
    have pw : ∀ (k : ℕ) (b : Coord rho), (AddMonoidAlgebra.single x 1 : Coord rho) ^ k * b ∈ J rho j k := by
      intro k b
      induction k with
      | zero => exact J_zero rho j _
      | succ k ik =>
        rw [pow_succ', mul_assoc]
        have := J_mul rho j _ _ _ _ hX ik
        rw [add_comm] at this
        exact_mod_cast this
    have a : ∀ (k : ℕ) (b : Coord rho), P ((AddMonoidAlgebra.single x 1 : Coord rho) ^ k * b) ∈
        J rho j ((k : ℤ) - (r + 1 : ℕ)) := by
      intro k b
      induction k with
      | zero => exact J_mono rho j (by push_cast; linarith) (J_zero rho j _)
      | succ k ik =>
        rw [pow_succ', mul_assoc, comm]
        refine Submodule.add_mem _ ?_ ?_
        · exact J_mono rho j (by push_cast; linarith) (J_mul rho j _ _ _ _ hX ik)
        · exact J_mono rho j (by push_cast; linarith) (ih _ (hP _) _ _ (pw k b))
    rw [sum_single rho f, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' := hf m hm
    refine J_mono rho j (sub_le_sub_right hm' _) ?_
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (m.2 j)
    obtain ⟨g, h, hg, hgm⟩ := hdiv m k hk.ge
    rw [hk]
    apply J_cancel rho j _ g hg
    have e1 : (AddMonoidAlgebra.single g 1 : Coord rho) * AddMonoidAlgebra.single m (f.coeff m) =
        (AddMonoidAlgebra.single x 1 : Coord rho) ^ k * AddMonoidAlgebra.single h (f.coeff m) := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
        hgm]; simp
    have e2 := comm (AddMonoidAlgebra.single g 1) (AddMonoidAlgebra.single m (f.coeff m))
    rw [e1] at e2
    rw [← sub_eq_iff_eq_add.mpr e2]
    refine Submodule.sub_mem _ (a k _) ?_
    exact J_mono rho j (by push_cast; linarith) (ih _ (hP _) k _ (J_single rho j _ m _ hk.ge))

theorem toric (psi : Fin n → ℚ) (hk : IsKltCone rho psi) (r : ℕ) (P : Coord rho →ₗ[ℂ] Coord rho)
    (hP : IsDiffOp r P) (a : Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (f : Coord rho) :
    nu rho (fun i => ∑ j, a j * rho j i) f ≤ nu rho (fun i => ∑ j, a j * rho j i) (P f) +
      ((r * logDisc psi (fun i => ∑ j, a j * rho j i) : ℝ) : WithTop ℝ) := by
  have hA : logDisc psi (fun i => ∑ j, a j * rho j i) = ∑ j, a j := by
    simp only [logDisc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hk.gorenstein j)
    push_cast at h
    calc ∑ i, (psi i : ℝ) * (a j * rho j i) = a j * ∑ i, (psi i : ℝ) * rho j i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = a j := by rw [h, mul_one]
  have hp : ∀ m : Fin n → ℤ, ∑ i, (m i : ℝ) * (∑ j, a j * rho j i) = ∑ j, a j * (pair m (rho j) : ℝ) := by
    intro m
    simp only [Finset.mul_sum, pair]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hA]
  by_cases hz : (P f).coeff.support = ∅
  · have : nu rho (fun i => ∑ j, a j * rho j i) (P f) = ⊤ := by rw [nu, hz, Finset.inf_empty]
    rw [this, WithTop.top_add]; exact le_top
  obtain ⟨m', hm', he⟩ := Finset.exists_mem_eq_inf _ (Finset.nonempty_iff_ne_empty.mpr hz)
    (fun m : dualMonoid rho => ((∑ i, (m.1 i : ℝ) * (∑ j, a j * rho j i) : ℝ) : WithTop ℝ))
  have he' : nu rho (fun i => ∑ j, a j * rho j i) (P f) =
    ((∑ i, (m'.1 i : ℝ) * (∑ j, a j * rho j i) : ℝ) : WithTop ℝ) := he
  rw [he']
  have : ∃ m ∈ f.coeff.support, (P (AddMonoidAlgebra.single m (f.coeff m))).coeff m' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finsupp.mem_support_iff] at hm'
    apply hm'
    conv_lhs => rw [sum_single rho f]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero hcon
  obtain ⟨m, hm, hne⟩ := this
  refine (Finset.inf_le hm).trans ?_
  rw [← WithTop.coe_add, WithTop.coe_le_coe, hp, hp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := key rho j (hk.primitive j) (hk.ray j) r P hP _ _
    (J_single rho j (pair m.1 (rho j)) m (f.coeff m) le_rfl) m' (Finsupp.mem_support_iff.mpr hne)
  have h' : (pair m.1 (rho j) : ℝ) - r ≤ pair m'.1 (rho j) := by exact_mod_cast h
  nlinarith [ha j]

theorem quadric : IsKltCone ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]] ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    refine ⟨2, ?_⟩
    fin_cases j <;> rfl
  · intro j
    fin_cases j
    · exact ⟨![1, 1, 0], by decide, by decide⟩
    · exact ⟨![-1, 1, 1], by decide, by decide⟩
    · exact ⟨![1, -1, 1], by decide, by decide⟩
    · exact ⟨![-1, -1, 2], by decide, by decide⟩
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_three]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_515218.main :=
  ⟨fun _ _ rho psi hk r P hP a ha f => OMA.toric rho psi hk r P hP a ha f, OMA.quadric⟩
