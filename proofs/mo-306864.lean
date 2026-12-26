import OMAStatements.S_mo_306864

namespace OMA.S_mo_306864

lemma norm_unit {d : ℤ} (u : (Zsqrtd d)ˣ) : u.val.norm = 1 ∨ u.val.norm = -1 := by
  have h : u.val.norm * (u⁻¹ : (Zsqrtd d)ˣ).val.norm = 1 := by
    rw [← Zsqrtd.norm_mul, u.mul_inv, Zsqrtd.norm_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma norm_def' {d : ℤ} (z : Zsqrtd d) : z.norm = z.re ^ 2 - d * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma totpos_iff {d : ℤ} (hd : 0 < d) (u : (Zsqrtd d)ˣ) :
    IsTotPos u ↔ u.val.norm = 1 ∧ 0 < u.val.re := by
  have hs : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hprod : ((u.val.re : ℝ) + u.val.im * Real.sqrt d) *
      ((u.val.re : ℝ) - u.val.im * Real.sqrt d) = (u.val.norm : ℝ) := by
    rw [norm_def']
    push_cast
    linear_combination (-(u.val.im : ℝ) ^ 2) * hs
  constructor
  · rintro ⟨h1, h2⟩
    have hp : (0 : ℝ) < (u.val.norm : ℝ) := hprod ▸ mul_pos h1 h2
    have hp' : 0 < u.val.norm := by exact_mod_cast hp
    refine ⟨?_, ?_⟩
    · rcases norm_unit u with h | h
      · exact h
      · omega
    · have : (0 : ℝ) < (u.val.re : ℝ) := by linarith
      exact_mod_cast this
  · rintro ⟨hn, hr⟩
    rw [hn] at hprod
    have hr' : (0 : ℝ) < (u.val.re : ℝ) := by exact_mod_cast hr
    have hpos : (0 : ℝ) < ((u.val.re : ℝ) + u.val.im * Real.sqrt d) *
        ((u.val.re : ℝ) - u.val.im * Real.sqrt d) := by rw [hprod]; norm_num
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with h | ⟨h1, h2⟩
    · exact h
    · exfalso; linarith

/-- The unit of Z[sqrt d] attached to a Pell solution. -/
def toU {d : ℤ} : Pell.Solution₁ d →* (Zsqrtd d)ˣ := Unitary.toUnits

lemma toU_re {d : ℤ} (a : Pell.Solution₁ d) : (toU a).val.re = a.x := rfl
lemma toU_im {d : ℤ} (a : Pell.Solution₁ d) : (toU a).val.im = a.y := rfl

lemma toU_norm {d : ℤ} (a : Pell.Solution₁ d) : (toU a).val.norm = 1 := by
  rw [norm_def', toU_re, toU_im]; exact a.prop

lemma exists_sol {d : ℤ} (u : (Zsqrtd d)ˣ) (h : u.val.norm = 1) :
    ∃ a : Pell.Solution₁ d, toU a = u := by
  rw [norm_def'] at h
  refine ⟨Pell.Solution₁.mk u.val.re u.val.im h, ?_⟩
  apply Units.ext
  apply Zsqrtd.ext <;> rfl

lemma totpos_zpow {d : ℤ} {f : Pell.Solution₁ d} (hf : Pell.IsFundamental f)
    (u : (Zsqrtd d)ˣ) (hu : IsTotPos u) : ∃ n : ℤ, u = toU f ^ n := by
  obtain ⟨hn, hr⟩ := (totpos_iff hf.d_pos u).1 hu
  obtain ⟨a, ha⟩ := exists_sol u hn
  have hax : 0 < a.x := by rw [← toU_re, ha]; exact hr
  obtain ⟨n, h | h⟩ := hf.eq_zpow_or_neg_zpow a
  · exact ⟨n, by rw [← ha, h, map_zpow]⟩
  · exfalso
    have h2 := Pell.Solution₁.x_zpow_pos hf.x_pos n
    rw [h, Pell.Solution₁.x_neg] at hax
    omega

lemma even_or_odd_zpow {G : Type*} [Group G] (F : G) (n : ℤ) :
    (∃ w : G, F ^ n = w ^ 2) ∨ (∃ k : ℤ, F ^ n = (F ^ k) ^ 2 * F) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact ⟨F ^ k, by rw [hk, zpow_add, sq]⟩
  · right
    refine ⟨k, ?_⟩
    rw [hk, zpow_add, zpow_one, two_mul, zpow_add, sq]

lemma dichotomy_neg {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d) (hneg : NegPell d)
    (u : (Zsqrtd d)ˣ) (hu : IsTotPos u) : ∃ w : (Zsqrtd d)ˣ, u = w ^ 2 := by
  obtain ⟨f, hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hsq
  obtain ⟨x, y, hxy⟩ := hneg
  let w : (Zsqrtd d)ˣ :=
    ⟨⟨x, y⟩, ⟨-x, y⟩, by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linear_combination (-1 : ℤ) * hxy
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring, by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linear_combination (-1 : ℤ) * hxy
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring⟩
  have hwn : w.val.norm = -1 := by rw [norm_def']; exact hxy
  have hw2 : IsTotPos (w ^ 2) := by
    rw [totpos_iff hd]
    constructor
    · rw [Units.val_pow_eq_pow_val, sq, Zsqrtd.norm_mul, hwn]; norm_num
    · have : (w ^ 2).val.re = x * x + d * y * y := by
        rw [Units.val_pow_eq_pow_val, sq, Zsqrtd.re_mul]
      rw [this]
      have hx : x ≠ 0 ∨ y ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [hc.1, hc.2] at hxy
        norm_num at hxy
      rcases hx with hx | hy
      · have := mul_self_pos.2 hx
        have : 0 ≤ d * y * y := by
          rw [mul_assoc]; exact mul_nonneg hd.le (mul_self_nonneg y)
        omega
      · have : 0 < d * y * y := by
          rw [mul_assoc]; exact mul_pos hd (mul_self_pos.2 hy)
        have := mul_self_nonneg x
        omega
  obtain ⟨m, hm⟩ := totpos_zpow hf _ hw2
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    set z := w * (toU f ^ k)⁻¹ with hz
    have hz2 : z ^ 2 = 1 := by
      rw [hz, mul_pow, hm, inv_pow, sq (toU f ^ k), ← zpow_add, ← hk, mul_inv_cancel]
    have hzn : z.val.norm = -1 := by
      have hwz : w = z * toU f ^ k := by rw [hz, inv_mul_cancel_right]
      have h1 : (toU f ^ k).val.norm = 1 := by rw [← map_zpow]; exact toU_norm _
      have h2 : w.val.norm = z.val.norm * (toU f ^ k).val.norm := by
        rw [← Zsqrtd.norm_mul, ← Units.val_mul, ← hwz]
      rw [hwn, h1, mul_one] at h2
      exact h2.symm
    have hre : (z ^ 2).val.re = 1 := by rw [hz2]; rfl
    rw [Units.val_pow_eq_pow_val, sq, Zsqrtd.re_mul] at hre
    rw [norm_def'] at hzn
    have h0 : z.val.re * z.val.re = 0 := by nlinarith
    have h1 : d * (z.val.im * z.val.im) = 1 := by nlinarith
    have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le h1
    exact hsq ⟨1, by rw [hd1]; norm_num⟩
  · have hF : ∃ g : (Zsqrtd d)ˣ, toU f = g ^ 2 := by
      refine ⟨w * (toU f ^ k)⁻¹, ?_⟩
      rw [mul_pow, hm, hk, inv_pow, sq (toU f ^ k), ← zpow_add, ← two_mul,
        zpow_add, zpow_one, mul_comm (toU f ^ (2 * k)), mul_inv_cancel_right]
    obtain ⟨g, hg⟩ := hF
    obtain ⟨n, hn⟩ := totpos_zpow hf u hu
    refine ⟨g ^ n, ?_⟩
    rw [hn, hg, ← zpow_natCast g 2, ← zpow_mul, ← zpow_natCast (g ^ n) 2, ← zpow_mul, mul_comm]

lemma dichotomy_pos {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d) (hneg : ¬ NegPell d) :
    ∃ e : (Zsqrtd d)ˣ, IsTotPos e ∧ (¬ ∃ w : (Zsqrtd d)ˣ, e = w ^ 2) ∧
      ∀ u : (Zsqrtd d)ˣ, IsTotPos u →
        (∃ w : (Zsqrtd d)ˣ, u = w ^ 2) ∨ (∃ w : (Zsqrtd d)ˣ, u = w ^ 2 * e) := by
  obtain ⟨f, hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hsq
  refine ⟨toU f, ?_, ?_, ?_⟩
  · rw [totpos_iff hd]
    exact ⟨toU_norm f, by rw [toU_re]; exact hf.x_pos⟩
  · rintro ⟨w, hw⟩
    have hwn : w.val.norm = 1 := by
      rcases norm_unit w with h | h
      · exact h
      · exact absurd ⟨w.val.re, w.val.im, by rw [← norm_def']; exact h⟩ hneg
    obtain ⟨a, ha⟩ := exists_sol w hwn
    have hfa : f = a ^ 2 := by
      have h1 : toU f = toU (a ^ 2) := by rw [map_pow, ha]; exact hw
      apply Pell.Solution₁.ext
      · rw [← toU_re, h1, toU_re]
      · rw [← toU_im, h1, toU_im]
    have key : ∀ m : ℤ, f ^ (m * 2) ≠ f := by
      intro m h
      have h1 : f ^ (m * 2 - 1) = 1 := by rw [zpow_sub, h, zpow_one, mul_inv_cancel]
      have := (hf.zpow_eq_one_iff _).1 h1
      omega
    obtain ⟨m, h | h⟩ := hf.eq_zpow_or_neg_zpow a
    · apply key m
      rw [zpow_mul]
      conv_rhs => rw [hfa, h]
      norm_cast
    · apply key m
      rw [zpow_mul]
      conv_rhs => rw [hfa, h, neg_sq]
      norm_cast
  · intro u hu
    obtain ⟨n, hn⟩ := totpos_zpow hf u hu
    rcases even_or_odd_zpow (toU f) n with ⟨w, hw⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨w, hn.trans hw⟩
    · exact Or.inr ⟨toU f ^ k, hn.trans hk⟩

lemma not_negPell_three : ¬ NegPell 3 := by
  rintro ⟨x, y, h⟩
  have h3 : ((x : ZMod 3)) ^ 2 = -1 := by
    have := congrArg (fun n : ℤ => (n : ZMod 3)) h
    push_cast at this
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_mul, sub_zero] at this
    exact this
  revert h3
  generalize (x : ZMod 3) = t
  revert t
  decide

lemma fund34 : Pell.IsFundamental (Pell.Solution₁.mk (d := 34) 35 6 (by norm_num)) := by
  refine ⟨by rw [Pell.Solution₁.x_mk]; norm_num, by rw [Pell.Solution₁.y_mk]; norm_num, ?_⟩
  intro b hb
  rw [Pell.Solution₁.x_mk]
  by_contra hc
  push Not at hc
  have hp := b.prop
  have hy : b.y ^ 2 < 36 := by nlinarith
  have hy1 : -6 < b.y := by nlinarith
  have hy2 : b.y < 6 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, b.x = x := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, b.y = y := ⟨_, rfl⟩
  rw [hx] at hb hc hp
  rw [hy'] at hy1 hy2 hp
  interval_cases y <;> interval_cases x <;> omega

lemma not_negPell_34 : ¬ NegPell 34 := by
  intro hneg
  have hsq : ¬ IsSquare (34 : ℤ) := by
    rintro ⟨r, hr⟩
    have h1 : r < 6 := by nlinarith
    have h2 : -6 < r := by nlinarith
    interval_cases r <;> omega
  have hf := fund34
  have htp : IsTotPos (toU (Pell.Solution₁.mk (d := 34) 35 6 (by norm_num))) := by
    rw [totpos_iff (by norm_num)]
    exact ⟨toU_norm _, by rw [toU_re, Pell.Solution₁.x_mk]; norm_num⟩
  obtain ⟨w, hw⟩ := dichotomy_neg (by norm_num) hsq hneg _ htp
  have hre := congrArg (fun z : (Zsqrtd 34)ˣ => z.val.re) hw
  simp only [toU_re, Pell.Solution₁.x_mk, sq] at hre
  rw [Units.val_mul, Zsqrtd.re_mul] at hre
  have h1 : w.val.im < 2 := by nlinarith [mul_self_nonneg w.val.re]
  have h2 : -2 < w.val.im := by nlinarith [mul_self_nonneg w.val.re]
  have h3 : w.val.re < 6 := by nlinarith [mul_self_nonneg w.val.im]
  have h4 : -6 < w.val.re := by nlinarith [mul_self_nonneg w.val.im]
  obtain ⟨a, ha⟩ : ∃ a, w.val.re = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, w.val.im = b := ⟨_, rfl⟩
  rw [ha] at hre h3 h4
  rw [hb] at hre h1 h2
  have hn := norm_unit w
  rw [norm_def', ha, hb] at hn
  interval_cases a <;> interval_cases b <;> omega

lemma rank_bound (U : Type) [CommGroup U] (r : ℕ)
    (e : U ≃* Multiplicative (ZMod 2) × Multiplicative (Fin r → ℤ))
    (P : Subgroup U) (htf : ∀ x ∈ P, x ^ 2 = 1 → x = 1) :
    Nat.card (P ⧸ ((powMonoidHom 2 : U →* U).range.subgroupOf P)) ≤ 2 ^ r := by
  let φ : Additive P →+ (Fin r → ℤ) :=
    AddMonoidHom.mk' (fun x => Multiplicative.toAdd (e (Additive.toMul x : P).val).2)
      (fun x y => by simp)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : (e (Additive.toMul x : P).val).2 = 1 := by
      apply Multiplicative.toAdd.injective
      exact hx
    have hsq : (Additive.toMul x : P).val ^ 2 = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      apply Prod.ext
      · have hz : ∀ t : Multiplicative (ZMod 2), t ^ 2 = 1 := by decide
        simpa using hz _
      · simp [h2]
    have h1 := htf _ (Additive.toMul x : P).2 hsq
    have h3 : (Additive.toMul x : P) = 1 := Subtype.ext h1
    exact Additive.toMul.injective h3
  let L : Submodule ℤ (Fin r → ℤ) := LinearMap.range φ.toIntLinearMap
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) L
  have hk : k ≤ r := by
    have h1 := Submodule.finrank_le L
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  have hmem : ∀ i, ∃ p : Additive P, φ p = (b i).val := fun i => (b i).2
  choose p hp using hmem
  let g : (Fin k → Fin 2) → P ⧸ ((powMonoidHom 2 : U →* U).range.subgroupOf P) :=
    fun c => QuotientGroup.mk (Additive.toMul (∑ i, (c i).val • p i))
  have hsurj : Function.Surjective g := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      let l : L := ⟨φ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩
      let c : Fin k → Fin 2 := fun i => ⟨(b.repr l i % 2).toNat, by omega⟩
      refine ⟨c, ?_⟩
      let y : Additive P := ∑ i, (b.repr l i / 2) • p i
      have hx : Additive.ofMul x = (∑ i, (c i).val • p i) + (2 : ℕ) • y := by
        apply hinj
        have hl : φ (Additive.ofMul x) = ∑ i, b.repr l i • (b i).val := by
          have h1 := congrArg Subtype.val (b.sum_repr l)
          rw [Submodule.coe_sum] at h1
          exact h1.symm
        rw [hl, map_add, map_nsmul]
        simp only [y, map_sum, map_nsmul, map_zsmul, hp]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← natCast_zsmul (b i).val, ← natCast_zsmul _ 2, smul_smul, ← add_zsmul]
        congr 1
        have h0 : 0 ≤ b.repr l i % 2 := Int.emod_nonneg _ (by norm_num)
        simp only [c, Int.toNat_of_nonneg h0]
        push_cast
        omega
      apply QuotientGroup.eq.2
      have hx' : x = Additive.toMul (∑ i, (c i).val • p i) * (Additive.toMul y) ^ 2 :=
        congrArg Additive.toMul hx
      rw [Subgroup.mem_subgroupOf]
      refine ⟨(Additive.toMul y : P).val, ?_⟩
      have h5 := congrArg (fun z : P => (z : U)) hx'
      simp only [Subgroup.coe_mul, SubmonoidClass.coe_pow] at h5
      simp only [powMonoidHom_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
      rw [h5, inv_mul_cancel_left]
  have h := Nat.card_le_card_of_surjective g hsurj
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) hk)

end OMA.S_mo_306864

theorem OMA.solution : type_of% @OMA.S_mo_306864.main := by
  refine ⟨fun d hd hsq => ⟨fun h => OMA.S_mo_306864.dichotomy_neg hd hsq h,
    fun h => OMA.S_mo_306864.dichotomy_pos hd hsq h⟩, ⟨1, 1, by norm_num⟩,
    OMA.S_mo_306864.not_negPell_three, OMA.S_mo_306864.not_negPell_34, ?_⟩
  intro U _ r e P _ htf
  exact OMA.S_mo_306864.rank_bound U r e P htf
