import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1

-- Credit: @qixingyiguan
-- Independent left ideals and finite generation of coinvariants.
namespace CoinvariantTail
open Filter

variable {R : Type} [Ring R]

/-- Every element of a sum belongs to the sum omitting any sufficiently late term. -/
lemma away (L : ℕ → Ideal R) (x : R) (hx : x ∈ ⨆ i, L i) :
    ∀ᶠ n : ℕ in atTop, x ∈ ⨆ j, ⨆ _ : j ≠ n, L j := by
  refine Submodule.iSup_induction L
    (motive := fun z => ∀ᶠ n : ℕ in atTop, z ∈ ⨆ j, ⨆ _ : j ≠ n, L j) hx ?_ ?_ ?_
  · intro i y hy
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (show L i ≤ ⨆ j, ⨆ _ : j ≠ n, L j from le_iSup₂ (f := fun j (_ : j ≠ n) => L j) i hn.ne) hy
  · exact Eventually.of_forall fun _ => zero_mem _
  · intro y z hy hz
    filter_upwards [hy, hz] with n h₁ h₂
    exact add_mem h₁ h₂

lemma absorb (I : Ideal R)
    (fg : ∀ J : Ideal R, ∃ s : Finset R, (∀ x ∈ s, x ∈ J) ∧
      ∀ x ∈ J, ∃ y ∈ Submodule.span ℤ (s : Set R), x - y ∈ I * J)
    (L : ℕ → Ideal R) (ind : iSupIndep L) :
    ∃ N : ℕ, ∀ n ≥ N, L n ≤ I * L n := by
  let J := ⨆ i, L i
  let C := fun n : ℕ => ⨆ j, ⨆ _ : j ≠ n, L j
  obtain ⟨s, hs, gen⟩ := fg J
  have hev : ∀ᶠ n in atTop, ∀ z ∈ s, z ∈ C n :=
    (eventually_all_finset s).mpr fun z hz => away L z (hs z hz)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro n hn x hx
  have split : J ≤ L n ⊔ C n := by
    refine iSup_le fun i => ?_
    by_cases hi : i = n
    · subst i
      exact le_sup_left
    · exact le_trans (show L i ≤ C n from le_iSup₂ (f := fun j (_ : j ≠ n) => L j) i hi) le_sup_right
  have prod : I * J ≤ I * L n ⊔ C n := by
    refine Ideal.mul_le.mpr fun r hr t ht => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (split ht)
    rw [mul_add]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_mul hr hu))
      (Ideal.mem_sup_right ((C n).mul_mem_left r hv))
  obtain ⟨y, hy, hxy⟩ := gen x ((show L n ≤ J from le_iSup L n) hx)
  have span : Submodule.span ℤ (s : Set R) ≤ (C n).restrictScalars ℤ :=
    Submodule.span_le.mpr fun z hz => hN n hn z hz
  obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.mp (prod hxy)
  have diff : x - u ∈ C n := by
    rw [show x - u = v + y by rw [← sub_add_cancel x y, ← eq]; abel]
    exact add_mem hv (span hy)
  have hzero : x - u = 0 :=
    Submodule.disjoint_def.mp (ind n) _
      (sub_mem hx ((show I * L n ≤ L n from Ideal.mul_le_right) hu)) diff
  rw [sub_eq_zero.mp hzero]
  exact hu

/-- Removing the constant coefficient in a relation between the shifts
leaves a relation that can be cancelled on the right. -/
lemma shifts (a b : R) (cancel : ∀ r : R, r * a = 0 → r = 0)
    (sep : Ideal.span {a} ⊓ Ideal.span {b} = ⊥) :
    iSupIndep (fun n : ℕ => Ideal.span {b * a ^ n}) := by
  let L := fun n : ℕ => Ideal.span {b * a ^ n}
  let C := fun n : ℕ => ⨆ j, ⨆ _ : j ≠ n, L j
  have dab : Disjoint (Ideal.span {a}) (Ideal.span {b}) := disjoint_iff.mpr sep
  have mulA (r : R) : r * a ∈ Ideal.span {a} :=
    Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  change iSupIndep L
  intro n
  change Disjoint (L n) (C n)
  induction n with
  | zero =>
    have hle : C 0 ≤ Ideal.span {a} := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      cases j with
      | zero => exact (hj rfl).elim
      | succ k =>
        change Ideal.span {b * a ^ (k + 1)} ≤ Ideal.span {a}
        rw [Ideal.span_singleton_le_iff_mem]
        rw [pow_succ, ← mul_assoc]
        exact mulA _
    have he : L 0 = Ideal.span {b} := by simp [L]
    rw [he]
    exact dab.symm.mono_right hle
  | succ n ih =>
    let T : Ideal R := Submodule.map (LinearMap.mulRight R a) (C n)
    have hle : C (n+1) ≤ Ideal.span {b} ⊔ T := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      cases j with
      | zero => simp [L]
      | succ k =>
        change Ideal.span {b * a ^ (k + 1)} ≤ Ideal.span {b} ⊔ T
        rw [Ideal.span_singleton_le_iff_mem]
        apply Ideal.mem_sup_right
        have hk : L k ≤ C n := le_iSup₂ (f := fun j (_ : j ≠ n) => L j) k (show k ≠ n by omega)
        exact Submodule.mem_map.mpr ⟨b * a ^ k, hk (Ideal.mem_span_singleton_self _),
          by simp only [LinearMap.mulRight_apply, pow_succ, mul_assoc]⟩
    apply Submodule.disjoint_def.mpr
    intro x hx hc
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.mp (hle hc)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    rw [LinearMap.mulRight_apply, pow_succ, ← mul_assoc b, ← mul_assoc r] at eq
    have huA : u ∈ Ideal.span {a} := by
      rw [eq_sub_of_add_eq eq]
      exact sub_mem (mulA _) (mulA _)
    have hz := Submodule.disjoint_def.mp dab u huA hu
    rw [hz, zero_add] at eq
    have hw' := sub_eq_zero.mp (cancel _ (by rw [sub_mul, eq, sub_self] :
      (w - r * (b * a ^ n)) * a = 0))
    have hr : r * (b * a ^ n) ∈ L n := Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
    have hzero := Submodule.disjoint_def.mp ih _ hr (hw' ▸ hw)
    rw [pow_succ, ← mul_assoc b, ← mul_assoc r, hzero, zero_mul]

/-- An integral group-ring element differs from an integer scalar by
an element of the left ideal generated by the differences g - 1. -/
lemma aug_right {G : Type} [Group G] (I : Ideal (MonoidAlgebra ℤ G))
    (gens : ∀ g : G, MonoidAlgebra.single g (1 : ℤ) - 1 ∈ I)
    (x : MonoidAlgebra ℤ G) (hx : x ∈ I) (y : MonoidAlgebra ℤ G) : x * y ∈ I := by
  have aux : ∃ m : ℤ, y - m • (1 : MonoidAlgebra ℤ G) ∈ I := by
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨1, ?_⟩
      rw [one_smul]
      exact gens g
    | add y z hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      refine ⟨m+n, ?_⟩
      rw [add_smul, add_sub_add_comm]
      exact add_mem hm hn
    | smul c y hy =>
      obtain ⟨m, hm⟩ := hy
      refine ⟨c*m, ?_⟩
      rw [mul_smul, ← smul_sub]
      exact (I.restrictScalars ℤ).smul_mem c hm
  obtain ⟨m, hm⟩ := aux
  have he := I.mul_mem_left x hm
  rw [mul_sub, mul_smul_comm, mul_one] at he
  simpa only [sub_add_cancel] using I.add_mem he ((I.restrictScalars ℤ).smul_mem m hx)

end CoinvariantTail

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro G _ I fg
  refine ⟨CoinvariantTail.absorb I fg, ?_⟩
  intro a b cancel hb sep
  obtain ⟨n, hn⟩ := CoinvariantTail.absorb I fg _ (CoinvariantTail.shifts a b cancel sep)
  let T : Ideal (MonoidAlgebra ℤ G) :=
    Submodule.map (LinearMap.mulRight (MonoidAlgebra ℤ G) (a ^ n)) I
  have leT : I * Ideal.span {b * a ^ n} ≤ T := by
    refine Ideal.mul_le.mpr fun r hr z hz => ?_
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hmem : r * (s * b) ∈ I :=
      CoinvariantTail.aug_right I (fun g => Ideal.subset_span ⟨g, rfl⟩) r hr _
    exact Submodule.mem_map.mpr ⟨_, hmem, by simp only [LinearMap.mulRight_apply, mul_assoc]⟩
  have powCancel : ∀ k : ℕ, ∀ z : MonoidAlgebra ℤ G, z * a ^ k = 0 → z = 0 := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih =>
      intro he
      rw [pow_succ, ← mul_assoc] at he
      exact ih (cancel _ he)
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp
    (leT (hn n le_rfl (Ideal.mem_span_singleton_self (b * a ^ n))))
  rw [LinearMap.mulRight_apply] at he
  have hwb : w = b := sub_eq_zero.mp (powCancel n (w - b) (by rw [sub_mul, he, sub_self]))
  exact hb (hwb ▸ hw)

