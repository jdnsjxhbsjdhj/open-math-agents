import OMAStatements.S_mo_479463

open OMA.S_mo_479463

namespace OMA.P479463

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma curve_10 {d : ℕ} (c : Fin (d + 1) → V) : curve c ((1, 0) : K × K) = c 0 := by
  unfold curve
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

lemma curve_01 {d : ℕ} (c : Fin (d + 1) → V) : curve c ((0, 1) : K × K) = c (Fin.last d) := by
  unfold curve
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro i _ hi
    have h1 : (i : ℕ) ≠ d := fun h => hi (Fin.ext h)
    have : d - (i : ℕ) ≠ 0 := by have := i.2; omega
    simp [this]
  · simp

lemma surf_t10 {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (s : K × K) :
    surf F s ((1, 0) : K × K) = curve (fun i => F i 0) s := by
  unfold surf; simp only [curve_10]; rfl

lemma surf_t01 {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (s : K × K) :
    surf F s ((0, 1) : K × K) = curve (fun i => F i (Fin.last e)) s := by
  unfold surf; simp only [curve_01]; rfl

lemma surf_s10 {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (t : K × K) :
    surf F ((1, 0) : K × K) t = curve (F 0) t := curve_10 (fun i => curve (F i) t)

lemma surf_s01 {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (t : K × K) :
    surf F ((0, 1) : K × K) t = curve (F (Fin.last d)) t := curve_01 (fun i => curve (F i) t)

lemma curve_smul {d : ℕ} (a : K) (c : Fin (d + 1) → V) (s : K × K) :
    curve (fun i => a • c i) s = a • curve c s := by
  unfold curve
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma curve_inj [Infinite K] {d : ℕ} {c c' : Fin (d + 1) → V}
    (h : ∀ s : K × K, curve c s = curve c' s) : c = c' := by
  have key : ∀ i, c i - c' i = 0 := by
    intro i
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    set p : Polynomial K := ∑ i : Fin (d + 1), Polynomial.C (φ (c i - c' i)) * Polynomial.X ^ (i : ℕ)
      with hp
    have h0 : p = 0 := by
      refine Polynomial.funext fun x => ?_
      have h1 := congrArg φ (h (1, x))
      unfold curve at h1
      simp only [one_pow, one_mul, map_sum, map_smul, smul_eq_mul] at h1
      rw [hp, Polynomial.eval_finsetSum, Polynomial.eval_zero]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      simpa only [mul_comm] using h1
    have h2 := congrArg (fun q => Polynomial.coeff q (i : ℕ)) h0
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h2
    rw [Finset.sum_eq_single i] at h2
    · simpa using h2
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
  exact funext fun i => sub_eq_zero.1 (key i)

lemma same_iff [Infinite K] {d e : ℕ} {F F' : Fin (d + 1) → Fin (e + 1) → V} :
    SameBoundary K F F' ↔ (∀ i, F i 0 = F' i 0) ∧ (∀ i, F i (Fin.last e) = F' i (Fin.last e)) ∧
      F 0 = F' 0 ∧ F (Fin.last d) = F' (Fin.last d) := by
  unfold SameBoundary
  simp only [surf_t10, surf_t01, surf_s10, surf_s01]
  constructor
  · intro h
    exact ⟨congrFun (curve_inj fun s => (h s).1), congrFun (curve_inj fun s => (h s).2.1),
      curve_inj fun s => (h s).2.2.1, curve_inj fun s => (h s).2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ s
    simp only [h1, h2, h3, h4, and_self]

/-- Multiplication by `s₀ s₁` on forms. -/
def up {W : Type} [AddCommGroup W] {d : ℕ} (c : Fin (d + 1) → W) : Fin (d + 2 + 1) → W :=
  Fin.cons 0 (Fin.snoc c 0)

lemma curve_up {d : ℕ} (c : Fin (d + 1) → V) (s : K × K) :
    curve (up c) s = (s.1 * s.2) • curve c s := by
  unfold curve up
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.smul_sum]
  simp only [Fin.cons_zero, smul_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, add_zero,
    zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  have hi : (i : ℕ) ≤ d := by have := i.2; omega
  have e1 : d + 2 - ((i.castSucc.succ : Fin (d + 2 + 1)) : ℕ) = d - i + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]; omega
  have e2 : ((i.castSucc.succ : Fin (d + 2 + 1)) : ℕ) = i + 1 := by simp
  rw [e1, e2]
  ring

lemma surf_up {d e : ℕ} (G : Fin (d + 1) → Fin (e + 1) → V) (s t : K × K) :
    surf (up fun i => up (G i)) s t = (s.1 * s.2 * (t.1 * t.2)) • surf G s t := by
  have h0 : ∀ i, curve ((up fun i => up (G i)) i) t =
      up (fun i => (t.1 * t.2) • curve (G i) t) i := by
    intro i
    unfold up
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [curve]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [curve]
      · simp only [Fin.cons_succ, Fin.snoc_castSucc]
        exact curve_up (G i) t
  unfold surf
  simp only [h0]
  have h1 := curve_up (fun i => (t.1 * t.2) • curve (G i) t) s
  unfold curve at h1 ⊢
  rw [h1, mul_smul (s.1 * s.2) (t.1 * t.2)]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma surf_add {d e : ℕ} (F G : Fin (d + 1) → Fin (e + 1) → V) (s t : K × K) :
    surf (fun i j => F i j + G i j) s t = surf F s t + surf G s t := by
  unfold surf curve
  simp only [smul_add, Finset.sum_add_distrib]

lemma exists_up {W : Type} [AddCommGroup W] {d : ℕ} (c : Fin (d + 2 + 1) → W) (h0 : c 0 = 0)
    (h1 : c (Fin.last _) = 0) : ∃ c', up c' = c := by
  refine ⟨fun i => c i.castSucc.succ, funext fun i => ?_⟩
  unfold up
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [h0]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, h1]
    · rw [Fin.cons_succ, Fin.snoc_castSucc]

end OMA.P479463

open OMA.P479463

theorem OMA.solution : type_of% @OMA.S_mo_479463.main := by
  intro K V _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro d e hd he C₀ C₁ D₀ D₁ α β γ δ hL
    obtain ⟨⟨hα, hβ, hγ, hδ⟩, ⟨n00, n10, n01, n11⟩, p00, p10, p01, p11⟩ := hL
    simp only [curve_10, curve_01] at n00 n10 n01 n11 p00 p10 p01 p11
    constructor
    · rintro ⟨F, a₀, a₁, b₀, b₁, ⟨ha₀, ha₁, hb₀, hb₁⟩, h1, h2, h3, h4⟩
      have q00 := (h1 (1, 0)).symm.trans (h3 (1, 0))
      have q10 := (h1 (0, 1)).symm.trans (h4 (1, 0))
      have q01 := (h2 (1, 0)).symm.trans (h3 (0, 1))
      have q11 := (h2 (0, 1)).symm.trans (h4 (0, 1))
      simp only [curve_10, curve_01] at q00 q10 q01 q11
      rw [p00, smul_smul] at q00
      rw [p10, smul_smul] at q10
      rw [p01, smul_smul] at q01
      rw [p11, smul_smul] at q11
      have r00 := smul_left_injective K n00 q00
      have r10 := smul_left_injective K n10 q10
      have r01 := smul_left_injective K n01 q01
      have r11 := smul_left_injective K n11 q11
      have : (a₀ * a₁) * (α * δ) = (a₀ * a₁) * (β * γ) := by
        calc (a₀ * a₁) * (α * δ) = (a₀ * α) * (a₁ * δ) := by ring
          _ = (a₁ * γ) * (a₀ * β) := by rw [r00, r11, r01, r10]
          _ = _ := by ring
      exact mul_left_cancel₀ (mul_ne_zero ha₀ ha₁) this
    · intro hhol
      -- factors: `C₀` by `γ`, `C₁` by `α`, `D₀` by `α γ`, `D₁` by `β γ = α δ`
      have hd' : (0 : Fin (d + 1)) ≠ Fin.last d := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have he' : (0 : Fin (e + 1)) ≠ Fin.last e := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      classical
      set F : Fin (d + 1) → Fin (e + 1) → V := fun i j =>
        if i = 0 then (α * γ) • D₀ j else if i = Fin.last d then (β * γ) • D₁ j
        else if j = 0 then γ • C₀ i else if j = Fin.last e then α • C₁ i else 0 with hF
      refine ⟨F, γ, α, α * γ, β * γ,
        ⟨hγ, hα, mul_ne_zero hα hγ, mul_ne_zero hβ hγ⟩, ?_, ?_, ?_, ?_⟩
      · intro s
        rw [surf_t10, ← curve_smul]
        congr 1
        funext i
        simp only [hF]
        split_ifs with h1 h2
        · rw [h1, p00, smul_smul, mul_comm]
        · rw [h2, p10, smul_smul, mul_comm]
        · rfl
      · intro s
        rw [surf_t01, ← curve_smul]
        congr 1
        funext i
        simp only [hF]
        split_ifs with h1 h2 h3
        · rw [h1, p01, smul_smul]
        · rw [h2, p11, smul_smul, hhol]
        · exact absurd h3.symm he'
        · rfl
      · intro t
        rw [surf_s10, ← curve_smul]
        rfl
      · intro t
        rw [surf_s01, ← curve_smul]
        congr 1
        funext j
        show (if Fin.last d = 0 then (α * γ) • D₀ j else if Fin.last d = Fin.last d then
          (β * γ) • D₁ j else if j = 0 then γ • C₀ (Fin.last d) else
            if j = Fin.last e then α • C₁ (Fin.last d) else 0) = _
        rw [if_neg hd'.symm, if_pos rfl]
  · intro d e F F'
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ := same_iff.1 h
      have hrow : ∀ i, ∃ g : Fin (e + 1) → V, up g = fun j => F i j - F' i j := fun i =>
        exists_up _ (by simp [h1 i]) (by simp [h2 i])
      choose g hg using hrow
      obtain ⟨G, hG⟩ := exists_up (fun i => fun j => F i j - F' i j)
        (by funext j; simp [h3]) (by funext j; simp [h4])
      have hG2 : ∀ i, G i = up (g i.castSucc.succ) := by
        intro i
        rw [hg]
        have := congrFun hG i.castSucc.succ
        simpa only [up, Fin.cons_succ, Fin.snoc_castSucc] using this
      refine ⟨fun i => g i.castSucc.succ, fun s t => ?_⟩
      rw [← surf_up, ← surf_add]
      congr 1
      funext i j
      have e : (up fun i : Fin (d + 1) => up (g i.castSucc.succ)) = up G := by
        congr 1
        exact (funext hG2).symm
      rw [e, hG]
      simp
    · rintro ⟨G, hG⟩ s
      simp only [hG]
      simp
  · intro d e hde F F' h
    obtain ⟨h1, h2, h3, h4⟩ := same_iff.1 h
    have two : ∀ {n : ℕ}, n = 1 → ∀ i : Fin (n + 1), i = 0 ∨ i = Fin.last n := by
      rintro n rfl i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hde with hd | he
    · funext i
      rcases two hd i with rfl | rfl
      · exact h3
      · exact h4
    · funext i j
      rcases two he j with rfl | rfl
      · exact h1 i
      · exact h2 i
