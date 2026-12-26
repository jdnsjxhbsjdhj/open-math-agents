import OMAReductions.R_Erdos1061_erdos_1061_R1_H1_R1
/-! Unique decomposition of ordered solutions into primitive seeds and coprime scales. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Strip1061

def primitive (a b : ℕ) : Prop :=
  ∀ d u v : ℕ, a = d * u → b = d * v → Nat.Coprime d (u * v * (u + v)) → d = 1

abbrev Seed := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧
  σ 1 p.1 + σ 1 p.2 = σ 1 (p.1 + p.2) ∧ primitive p.1 p.2}

def size (p : Seed) := p.val.1 + p.val.2
def period (p : Seed) := p.val.1 * p.val.2 * size p

lemma scale {d a b : ℕ} (hd : 0 < d) (h : Nat.Coprime d (a*b*(a+b))) :
    σ 1 (d*a) + σ 1 (d*b) = σ 1 (d*a+d*b) ↔ σ 1 a + σ 1 b = σ 1 (a+b) := by
  simp only [Nat.coprime_mul_iff_right] at h
  rw [← mul_add, isMultiplicative_sigma.map_mul_of_coprime h.1.1,
    isMultiplicative_sigma.map_mul_of_coprime h.1.2,
    isMultiplicative_sigma.map_mul_of_coprime h.2, ← mul_add]
  exact ⟨Nat.mul_left_cancel (sigma_pos 1 d hd.ne'), congrArg _⟩

lemma strip (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (he : σ 1 a + σ 1 b = σ 1 (a+b)) :
    ∃ (p : Seed) (d : ℕ), 0 < d ∧ Nat.Coprime d (period p) ∧
      a = d*p.val.1 ∧ b = d*p.val.2 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hp : primitive a b
    · exact ⟨⟨(a,b), ha,hb,he,hp⟩, 1, by decide, Nat.coprime_one_left _, by simp, by simp⟩
    unfold primitive at hp
    push Not at hp
    obtain ⟨d,u,v,rfl,rfl,hc,hn⟩ := hp
    have hd := Nat.pos_of_mul_pos_right ha
    have hu := Nat.pos_of_mul_pos_left ha
    have hv := Nat.pos_of_mul_pos_left hb
    have lt : u < d*u := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) hu
    obtain ⟨p,e,he',ce,rfl,rfl⟩ := ih u lt v hu hv ((scale hd hc).mp he)
    refine ⟨p,d*e, Nat.mul_pos hd he', Nat.Coprime.mul_left ?_ ce,
      (mul_assoc ..).symm, (mul_assoc ..).symm⟩
    apply Nat.Coprime.of_dvd_right _ hc
    unfold period size
    rw [← mul_add]
    exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left ..) (dvd_mul_left ..)) (dvd_mul_left ..)

lemma reduced {r s a b c d : ℕ} (hs : 0 < s) (hp : primitive a b)
    (hr : Nat.Coprime s r) (hc : Nat.Coprime s (c*d*(c+d)))
    (h : r*a = s*c) (k : r*b = s*d) : s = 1 := by
  obtain ⟨u,rfl⟩ := hr.dvd_of_dvd_mul_left (show s ∣ r*a from ⟨c,h⟩)
  obtain ⟨v,rfl⟩ := hr.dvd_of_dvd_mul_left (show s ∣ r*b from ⟨d,k⟩)
  rw [mul_left_comm] at h k
  obtain rfl := Nat.mul_left_cancel hs h
  obtain rfl := Nat.mul_left_cancel hs k
  apply hp s u v rfl rfl
  apply Nat.Coprime.of_dvd_right _ hc
  rw [← mul_add]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left ..) (dvd_mul_left ..)) (dvd_mul_left ..)

lemma unique {p q : Seed} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (cd : Nat.Coprime d (period p)) (ce : Nat.Coprime e (period q))
    (h : d*p.val.1 = e*q.val.1) (k : d*p.val.2 = e*q.val.2) : d = e := by
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have D : g * (d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have E : g * (e/g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have cancel (a b : ℕ) (t : d*a = e*b) : d/g*a = e/g*b := by
    apply Nat.mul_left_cancel hg
    rwa [← mul_assoc, ← mul_assoc, D, E]
  have H := cancel _ _ h
  have K := cancel _ _ k
  have C : Nat.Coprime (d/g) (e/g) := Nat.coprime_div_gcd_div_gcd hg
  have A := reduced (Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right ..)) hg)
    p.property.2.2.2 C.symm (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)) ce) H K
  have B := reduced (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..)) hg)
    q.property.2.2.2 C (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) cd) H.symm K.symm
  exact D.symm.trans ((congrArg (g * ·) (B.trans A.symm)).trans E)

end Strip1061

open Strip1061

theorem OMA.solution : OMA.R_Erdos1061_erdos_1061_R1_H1_R1.H1 := by
  classical
  intro x hx
  let T := ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun z : ℕ × ℕ =>
    (z.1 : ℝ) + z.2 ≤ x ∧ σ 1 z.1 + σ 1 z.2 = σ 1 (z.1 + z.2))
  let D (p : Seed) := (Finset.Icc 1 ⌊x / (size p : ℝ)⌋₊).filter fun d =>
    Nat.Coprime d (period p)
  change (T.card : ℝ) = ∑' p : Seed, ((D p).card : ℝ)
  have bound (p : Seed) (d : ℕ) : d ∈ D p ↔ 0 < d ∧ Nat.Coprime d (period p) ∧
      ((d*p.val.1 : ℕ) : ℝ) + (d*p.val.2 : ℕ) ≤ x := by
    have hs : 0 < (size p : ℝ) := by
      exact_mod_cast (show 0 < size p from Nat.add_pos_left p.property.1 _)
    simp only [D, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (div_pos hx hs).le,
      le_div_iff₀ hs]
    simp only [Nat.succ_le_iff, size, Nat.cast_add, Nat.cast_mul, mul_add]
    tauto
  let f : (Σ p : Seed, ↥(D p)) → ↥T := fun ⟨p,d⟩ =>
    ⟨(d.val*p.val.1,d.val*p.val.2), by
      obtain ⟨hd,hc,hl⟩ := (bound p d.val).mp d.property
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Nat.le_floor_iff hx.le]
      exact ⟨⟨⟨Nat.mul_pos hd p.property.1, le_trans (le_add_of_nonneg_right
        (Nat.cast_nonneg _)) hl⟩, ⟨Nat.mul_pos hd p.property.2.1,
        le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hl⟩⟩,
        hl, (scale hd hc).mpr p.property.2.2.1⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨p,d⟩ ⟨q,e⟩ h
    obtain ⟨hd,cd,_⟩ := (bound p d.val).mp d.property
    obtain ⟨he,ce,_⟩ := (bound q e.val).mp e.property
    have H : d.val*p.val.1 = e.val*q.val.1 := congrArg (fun z : ↥T => z.val.1) h
    have K : d.val*p.val.2 = e.val*q.val.2 := congrArg (fun z : ↥T => z.val.2) h
    have E := Strip1061.unique hd he cd ce H K
    rw [← E] at H K
    have pq : p = q := Subtype.ext (Prod.ext (Nat.mul_left_cancel hd H) (Nat.mul_left_cancel hd K))
    subst q
    rw [show d = e from Subtype.ext E]
  have surj : Function.Surjective f := by
    rintro ⟨⟨a,b⟩,h⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨p,d,hd,cd,rfl,rfl⟩ := strip a b h.1.1.1 h.1.2.1 h.2.2
    exact ⟨⟨p,⟨d,(bound p d).mpr ⟨hd,cd,h.2.1⟩⟩⟩, Subtype.ext rfl⟩
  let equiv := Equiv.ofBijective f ⟨inj,surj⟩
  letI := Fintype.ofEquiv (↥T) equiv.symm
  have sum := (hasSum_fintype (fun _ : Σ p : Seed, ↥(D p) => (1 : ℝ))).summable.tsum_sigma
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_congr equiv] at sum
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] using sum
