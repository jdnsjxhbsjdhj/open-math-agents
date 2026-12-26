import OMAStatements.S_mo_107504

open OMA.S_mo_107504

namespace OMA.S_mo_107504

section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M] (X D : Module.End k M)

lemma comm_pow (h : D * X - X * D = 1) (n : ℕ) (g : M) (hg : D g = 0) :
    D ((X ^ (n + 1)) g) = ((n + 1 : ℕ) : k) • (X ^ n) g := by
  have hDX : ∀ w, D (X w) = X (D w) + w := by
    intro w
    have := LinearMap.congr_fun h w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
    exact sub_eq_iff_eq_add'.mp this
  induction n with
  | zero => simp [hDX, hg]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, hDX, ih, map_smul, ← Module.End.mul_apply, ← pow_succ',
      Nat.cast_succ (n + 1), add_smul, one_smul]

lemma D_pow_X (h : D * X - X * D = 1) (g : M) (hg : D g = 0) :
    ∀ j n : ℕ, (D ^ j) ((X ^ n) g) = (n.descFactorial j : k) • (X ^ (n - j)) g := by
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    rcases Nat.lt_or_ge j n with hj | hj
    · obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
      have hm' : n - (j + 1) = m := by omega
      rw [hm, comm_pow X D h m g hg, smul_smul, hm', Nat.descFactorial_succ, hm]
      congr 1
      push_cast; ring
    · have h0 : n - j = 0 := by omega
      have h1 : n.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, h1]
      simp [hg]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

lemma fac_ne (n : ℕ) (hn : n < p) : (n.factorial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p, (Fact.out : p.Prime).dvd_factorial]
  omega

lemma exist (h : D * X - X * D = 1) :
    ∀ n ≤ p, ∀ v : M, (D ^ n) v = 0 →
      ∃ g : ℕ → M, (∀ i, D (g i) = 0) ∧ v = ∑ i ∈ Finset.range n, (X ^ i) (g i) := by
  intro n
  induction n with
  | zero => intro _ v hv; exact ⟨0, by simp, by simpa using hv⟩
  | succ n ih =>
    intro hn v hv
    set c : k := (n.factorial : k)⁻¹
    set w : M := c • (D ^ n) v with hw
    have hDw : D w = 0 := by
      rw [hw, map_smul, ← Module.End.mul_apply, ← pow_succ', hv, smul_zero]
    have hrest : (D ^ n) (v - (X ^ n) w) = 0 := by
      rw [map_sub, D_pow_X X D h w hDw, Nat.descFactorial_self, Nat.sub_self, pow_zero,
        Module.End.one_apply, hw, smul_smul, mul_inv_cancel₀ (fac_ne (k := k) p n (by omega)),
        one_smul, sub_self]
    obtain ⟨g, hg, hsum⟩ := ih (by omega) _ hrest
    refine ⟨Function.update g n w, fun i => ?_, ?_⟩
    · by_cases hi : i = n
      · subst hi; simpa using hDw
      · simp [hi, hg]
    · rw [Finset.sum_range_succ, Function.update_self]
      rw [sub_eq_iff_eq_add] at hsum
      rw [hsum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by simp at hi; omega)]

lemma uniq (h : D * X - X * D = 1) :
    ∀ n ≤ p, ∀ g : ℕ → M, (∀ i, D (g i) = 0) → ∑ i ∈ Finset.range n, (X ^ i) (g i) = 0 →
      ∀ i < n, g i = 0 := by
  intro n
  induction n with
  | zero => intro _ g _ _ i hi; omega
  | succ n ih =>
    intro hn g hg hsum
    have htop : g n = 0 := by
      have h1 := congrArg (D ^ n) hsum
      rw [map_sum, map_zero, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
        D_pow_X X D h _ (hg n), Nat.descFactorial_self, Nat.sub_self, pow_zero,
        Module.End.one_apply] at h1
      · exact (smul_eq_zero.mp h1).resolve_left (fac_ne (k := k) p n (by omega))
      · intro i hi
        rw [D_pow_X X D h _ (hg i), Nat.descFactorial_eq_zero_iff_lt.mpr (by simpa using hi)]
        simp
    rw [Finset.sum_range_succ, htop, map_zero, add_zero] at hsum
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact ih (by omega) g hg hsum i hi'
    · exact htop
end

lemma part1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (M : Type) [AddCommGroup M] [Module k M] (X D : Module.End k M)
    (h : D * X - X * D = 1) (hD : D ^ p = 0) (v : M) :
    ∃! g : Fin p → M, (∀ i, D (g i) = 0) ∧ v = ∑ i : Fin p, (X ^ (i : ℕ)) (g i) := by
  obtain ⟨g, hg, hv⟩ := exist X D p h p le_rfl v (by rw [hD]; rfl)
  refine ⟨fun i => g i, ⟨fun i => hg i, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range fun i => (X ^ i) (g i)]; exact hv
  · rintro g' ⟨hg', hv'⟩
    let e : ℕ → M := fun i => if hi : i < p then g' ⟨i, hi⟩ - g i else 0
    have he : ∀ i, D (e i) = 0 := by
      intro i
      simp only [e]
      split
      · rw [map_sub, hg', hg, sub_zero]
      · simp
    have hsum : ∑ i ∈ Finset.range p, (X ^ i) (e i) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range fun i => (X ^ i) (e i)]
      simp only [e, Fin.is_lt, dif_pos, Fin.eta, map_sub]
      rw [Finset.sum_sub_distrib, ← hv', Fin.sum_univ_eq_sum_range fun i => (X ^ i) (g i), ← hv,
        sub_self]
    funext i
    have := uniq X D p h p le_rfl e he hsum i i.isLt
    simpa [e, sub_eq_zero] using this

section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (G : Type) [AddCommGroup G] [Module k G] (Y : Module.End k G)

/-- Multiplication by x on the pullback: shift, wrapping x^p to y. -/
def XF : Module.End k (Fin p → G) where
  toFun v i := if h : (i : ℕ) = 0 then Y (v ⟨p - 1, by have := i.isLt; omega⟩)
    else v ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  map_add' a b := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c a := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

/-- The canonical connection d/dx on the pullback. -/
def DF : Module.End k (Fin p → G) where
  toFun v i := if h : (i : ℕ) + 1 < p then ((i + 1 : ℕ) : k) • v ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' a b := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c a := by
    funext i; simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · rw [smul_comm]
    · simp

lemma XF_zero (v : Fin p → G) (i : Fin p) (h : (i : ℕ) = 0) :
    XF p k G Y v i = Y (v ⟨p - 1, by have := i.isLt; omega⟩) := by
  exact dif_pos h
lemma XF_pos (v : Fin p → G) (i : Fin p) (h : (i : ℕ) ≠ 0) :
    XF p k G Y v i = v ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := by
  exact dif_neg h
lemma DF_lt (v : Fin p → G) (i : Fin p) (h : (i : ℕ) + 1 < p) :
    DF p k G v i = ((i + 1 : ℕ) : k) • v ⟨(i : ℕ) + 1, h⟩ := by
  exact dif_pos h
lemma DF_top (v : Fin p → G) (i : Fin p) (h : ¬ (i : ℕ) + 1 < p) : DF p k G v i = 0 := by
  exact dif_neg h

lemma heis : DF p k G * XF p k G Y - XF p k G Y * DF p k G = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, Pi.sub_apply]
  have hi := i.isLt
  by_cases h1 : (i : ℕ) + 1 < p
  · rw [DF_lt p k G _ i h1, XF_pos p k G Y v ⟨(i:ℕ) + 1, h1⟩ (by simp)]
    have ei : (⟨(i:ℕ) + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext (by simp)
    rw [ei]
    by_cases h0 : (i : ℕ) = 0
    · rw [XF_zero p k G Y _ i h0, DF_top p k G v ⟨p - 1, _⟩ (by simp; omega), map_zero, sub_zero, h0]
      simp
    · have ej : (i:ℕ) - 1 + 1 = i := by omega
      rw [XF_pos p k G Y _ i h0, DF_lt p k G v ⟨(i:ℕ) - 1, _⟩ (by simp; omega)]
      have ei' : (⟨(i:ℕ) - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext ej
      simp only [ej, ei', Fin.eta]
      rw [Nat.cast_succ, add_smul, one_smul, add_sub_cancel_left]
  · rw [DF_top p k G _ i h1, zero_sub]
    have h0 : (i : ℕ) ≠ 0 := by omega
    rw [XF_pos p k G Y _ i h0, DF_lt p k G v ⟨(i:ℕ) - 1, _⟩ (by simp; omega)]
    have ej : (i:ℕ) - 1 + 1 = i := by omega
    have ei' : (⟨(i:ℕ) - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext ej
    simp only [ej, ei', Fin.eta]
    have : ((i : ℕ) : k) = -1 := by
      have hip : (i:ℕ) + 1 = p := by omega
      have := CharP.cast_eq_zero k p
      rw [← hip, Nat.cast_succ] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [this, neg_smul, one_smul, neg_neg]

lemma DF_pow (n : ℕ) (v : Fin p → G) (i : Fin p) (h : p ≤ (i : ℕ) + n) :
    (DF p k G ^ n) v i = 0 := by
  induction n generalizing i with
  | zero => have := i.isLt; omega
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    by_cases h1 : (i : ℕ) + 1 < p
    · rw [DF_lt p k G _ i h1, ih ⟨(i:ℕ)+1, h1⟩ (by simp; omega), smul_zero]
    · rw [DF_top p k G _ i h1]

lemma XF_pow (n : ℕ) (hn : n ≤ p) (v : Fin p → G) (i : Fin p) :
    (XF p k G Y ^ n) v i =
      if h : (i : ℕ) < n then Y (v ⟨p + i - n, by have := i.isLt; omega⟩)
      else v ⟨(i : ℕ) - n, by have := i.isLt; omega⟩ := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hi := i.isLt
    rw [pow_succ', Module.End.mul_apply]
    by_cases h0 : (i : ℕ) = 0
    · rw [XF_zero p k G Y _ i h0, ih (by omega), dif_neg (by simp; omega), dif_pos (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)
    · rw [XF_pos p k G Y _ i h0, ih (by omega)]
      by_cases h1 : (i : ℕ) < n + 1
      · rw [dif_pos (by simp; omega), dif_pos h1]
        congr 2
        exact Fin.ext (by simp; omega)
      · rw [dif_neg (by simp; omega), dif_neg h1]
        congr 1
        exact Fin.ext (by simp; omega)

end

end OMA.S_mo_107504

theorem OMA.solution : type_of% @OMA.S_mo_107504.main := by
  refine ⟨fun p _ k _ _ M _ _ X D h hD v => part1 p k M X D h hD v, ?_⟩
  intro p _ k _ _ G _ _ Y
  refine ⟨XF p k G Y, DF p k G, heis p k G Y, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => funext fun i => ?_
    exact DF_pow p k G p v i (by omega)
  · intro v i
    rw [XF_pow p k G Y p le_rfl v i, dif_pos i.isLt]
    congr 2
    exact Fin.ext (by simp)
  · intro v
    constructor
    · intro hv i hi
      have hlt := i.isLt
      have h1 : (i : ℕ) - 1 + 1 < p := by omega
      have := congrFun hv ⟨(i : ℕ) - 1, by omega⟩
      rw [DF_lt p k G v _ h1, Pi.zero_apply] at this
      have ej : (i:ℕ) - 1 + 1 = i := by omega
      have ei : (⟨(i:ℕ) - 1 + 1, h1⟩ : Fin p) = i := Fin.ext ej
      simp only [ej, ei, Fin.eta] at this
      refine (smul_eq_zero.mp this).resolve_left ?_
      intro h0
      have hd := (CharP.cast_eq_zero_iff k p _).mp h0
      have := Nat.le_of_dvd (by omega) hd
      omega
    · intro hv
      funext i
      by_cases h1 : (i : ℕ) + 1 < p
      · rw [DF_lt p k G v i h1, hv ⟨(i:ℕ)+1, h1⟩ (by simp), smul_zero, Pi.zero_apply]
      · rw [DF_top p k G v i h1, Pi.zero_apply]
