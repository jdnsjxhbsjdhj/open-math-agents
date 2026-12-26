import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# van Emde Boas-Kruyswijk / Meshulam bound for units modulo L

Given a positive integer `L` and a finite set `S` of integers coprime to `L` with no
nonempty subset whose product is `1 (mod L)`, we show `|S| ≤ λ(L) (1 + log L)` via
Meshulam's character-elimination argument.

For any coefficient function `lam : ℕ → ℂ`, expanding
`∑ χ : DirichletCharacter ℂ L, ∏ p ∈ S, (1 - lam p * χ p)` and applying character
orthogonality leaves only the empty-subset term `φ(L) ≠ 0`, so at least one character
survives every linear factor. Since every `χ(p)` is a `λ(L)`-th root of unity, choosing
`lam p` greedily to annihilate the largest fiber at each step reduces the surviving set
size `a_k` by both `λ(L) * a_{k+1} ≤ (λ(L) - 1) * a_k` and `a_{k+1} + 1 ≤ a_k`, forcing
`|S| ≤ λ(L) * (1 + log φ(L)) ≤ λ(L) * (1 + log L)`.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1_H2

open Finset Real

private theorem card_roots_of_unity_le {m : ℕ} (hm : 0 < m) (V : Finset ℂ)
    (hV : ∀ z ∈ V, z ^ m = 1) : V.card ≤ m := by
  let P : Polynomial ℂ := Polynomial.X ^ m - 1
  have hP0 : P ≠ 0 := by
    intro h
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [P, zero_pow hm.ne'] at hev
  have hsub : V.val ≤ P.roots := by
    rw [Multiset.le_iff_subset V.nodup]
    intro z hz
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, hV z hz]
  have hdeg : P.natDegree ≤ m := by
    calc
      P.natDegree ≤ max (Polynomial.X ^ m : Polynomial ℂ).natDegree (1 : Polynomial ℂ).natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ = m := by simp
  calc
    V.card = V.val.card := rfl
    _ ≤ P.roots.card := Multiset.card_le_card hsub
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ m := hdeg

private theorem char_pow_carmichael_eq_one {L p : ℕ} (hp : p.Coprime L)
    (χ : DirichletCharacter ℂ L) :
    (χ (p : ZMod L)) ^ ArithmeticFunction.carmichael L = 1 := by
  let u : (ZMod L)ˣ := ZMod.unitOfCoprime p hp
  have hu : ((u : ZMod L)) = (p : ZMod L) := ZMod.coe_unitOfCoprime p hp
  rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ArithmeticFunction.pow_carmichael,
    Units.val_one, map_one]

private theorem one_step_eliminate {L p : ℕ} (hL : 0 < L) (hp : p.Coprime L)
    (A : Finset (DirichletCharacter ℂ L)) :
    ∃ c : ℂ,
      let B := A.filter fun χ => 1 - c * χ (p : ZMod L) ≠ 0
      ArithmeticFunction.carmichael L * B.card ≤ (ArithmeticFunction.carmichael L - 1) * A.card ∧
      (0 < A.card → B.card + 1 ≤ A.card) := by
  classical
  let m := ArithmeticFunction.carmichael L
  have hm : 0 < m :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L) (Nat.totient_pos.mpr hL)
  by_cases hA : A.Nonempty
  · let f : DirichletCharacter ℂ L → ℂ := fun χ => χ (p : ZMod L)
    let V := A.image f
    have hVne : V.Nonempty := hA.image f
    have hVm : V.card ≤ m := card_roots_of_unity_le hm V fun z hz => by
      obtain ⟨χ, _, rfl⟩ := mem_image.mp hz
      exact char_pow_carmichael_eq_one hp χ
    obtain ⟨z₀, hz₀V, hmax⟩ := exists_max_image V (fun z => (A.filter fun χ => f χ = z).card) hVne
    obtain ⟨χ₀, hχ₀A, hχ₀⟩ := mem_image.mp hz₀V
    have hz₀_pow : z₀ ^ m = 1 := hχ₀ ▸ char_pow_carmichael_eq_one hp χ₀
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hm.ne'] at hz₀_pow
      exact zero_ne_one hz₀_pow
    let F := A.filter fun χ => f χ = z₀
    have hFpos : 1 ≤ F.card := card_pos.mpr ⟨χ₀, mem_filter.mpr ⟨hχ₀A, hχ₀⟩⟩
    have hsum : ∑ z ∈ V, (A.filter fun χ => f χ = z).card = A.card := by
      simpa [V] using (card_eq_sum_card_fiberwise
        (f := f) (s := A) (t := V) (fun χ hχ => mem_image_of_mem f hχ)).symm
    have hle_mul : A.card ≤ m * F.card := by
      calc
        A.card = ∑ z ∈ V, (A.filter fun χ => f χ = z).card := hsum.symm
        _ ≤ ∑ _z ∈ V, F.card := sum_le_sum fun z hz => hmax z hz
        _ = V.card * F.card := by simp
        _ ≤ m * F.card := Nat.mul_le_mul_right F.card hVm
    refine ⟨z₀⁻¹, ?_, ?_⟩
    · let B := A.filter fun χ => 1 - z₀⁻¹ * f χ ≠ 0
      have hdisj : Disjoint B F := by
        refine disjoint_left.mpr fun χ hχB hχF => ?_
        have h1 : 1 - z₀⁻¹ * f χ ≠ 0 := (mem_filter.mp hχB).2
        have h2 : f χ = z₀ := (mem_filter.mp hχF).2
        rw [h2, inv_mul_cancel₀ hz₀_ne, sub_self] at h1
        exact h1 rfl
      have hsub : B ∪ F ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
      have hadd : B.card + F.card ≤ A.card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card hsub
      have hm_mul : m * B.card + m * F.card ≤ m * A.card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left m hadd
      have hsub_mul : (m - 1) * A.card + A.card = m * A.card := by
        calc
          (m - 1) * A.card + A.card = (m - 1 + 1) * A.card := by ring
          _ = m * A.card := by rw [Nat.sub_add_cancel hm]
      change m * B.card ≤ (m - 1) * A.card
      omega
    · intro _
      let B := A.filter fun χ => 1 - z₀⁻¹ * f χ ≠ 0
      have hdisj : Disjoint B F := by
        refine disjoint_left.mpr fun χ hχB hχF => ?_
        have h1 : 1 - z₀⁻¹ * f χ ≠ 0 := (mem_filter.mp hχB).2
        have h2 : f χ = z₀ := (mem_filter.mp hχF).2
        rw [h2, inv_mul_cancel₀ hz₀_ne, sub_self] at h1
        exact h1 rfl
      have hadd : B.card + F.card ≤ A.card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      change B.card + 1 ≤ A.card
      omega
  · rw [not_nonempty_iff_eq_empty] at hA
    subst hA
    refine ⟨0, ?_, ?_⟩ <;> simp

private theorem exists_shrinking_lam {L : ℕ} (hL : 0 < L)
    (l : List ℕ) (hl : l.Nodup) (hcop : ∀ p ∈ l, p.Coprime L) :
    ∃ (lam : ℕ → ℂ) (a : ℕ → ℕ),
      a 0 = Fintype.card (DirichletCharacter ℂ L) ∧
      a l.length = (univ.filter fun χ : DirichletCharacter ℂ L =>
        ∀ p ∈ l, 1 - lam p * χ (p : ZMod L) ≠ 0).card ∧
      (∀ k < l.length, ArithmeticFunction.carmichael L * a (k + 1) ≤
        (ArithmeticFunction.carmichael L - 1) * a k) ∧
      (∀ k < l.length, 0 < a k → a (k + 1) + 1 ≤ a k) := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => 0, fun _ => Fintype.card (DirichletCharacter ℂ L), rfl, ?_, ?_, ?_⟩
    · simp
    · intro k hk; simp at hk
    · intro k hk; simp at hk
  | append_singleton l p ih =>
    have hnodup_split : l.Nodup ∧ p ∉ l := by
      have h := List.nodup_append.mp hl
      exact ⟨h.1, fun hpl => h.2.2 p hpl p (List.mem_singleton_self p) rfl⟩
    obtain ⟨hl', hp_notin⟩ := hnodup_split
    obtain ⟨lam, a, ha0, halen, hmul, hdec⟩ :=
      ih hl' (fun q hq => hcop q (List.mem_append_left [p] hq))
    let A := univ.filter fun χ : DirichletCharacter ℂ L =>
      ∀ q ∈ l, 1 - lam q * χ (q : ZMod L) ≠ 0
    have hAcard : a l.length = A.card := halen
    obtain ⟨c, hcmul, hcdec⟩ := one_step_eliminate hL
      (hcop p (List.mem_append_right l (List.mem_singleton_self p))) A
    let B := A.filter fun χ => 1 - c * χ (p : ZMod L) ≠ 0
    let lam' := Function.update lam p c
    let a' : ℕ → ℕ := fun k => if k ≤ l.length then a k else B.card
    have hBeq : B = univ.filter fun χ : DirichletCharacter ℂ L =>
        ∀ q ∈ l ++ [p], 1 - lam' q * χ (q : ZMod L) ≠ 0 := by
      ext χ
      simp only [B, A, mem_filter, mem_univ, true_and, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ q (hq | rfl)
        · have hqp : q ≠ p := fun h => hp_notin (h ▸ hq)
          simpa [lam', Function.update_of_ne hqp] using h1 q hq
        · simpa [lam'] using h2
      · intro h
        refine ⟨fun q hq => ?_, ?_⟩
        · have hqp : q ≠ p := fun he => hp_notin (he ▸ hq)
          simpa [lam', Function.update_of_ne hqp] using h q (Or.inl hq)
        · simpa [lam'] using h p (Or.inr rfl)
    refine ⟨lam', a', ?_, ?_, ?_, ?_⟩
    · simp [a', ha0]
    · simp only [List.length_append, List.length_singleton, a',
        show ¬ l.length + 1 ≤ l.length by omega, ↓reduceIte, hBeq]
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < l.length
      · simp only [a', hkl.le, show k + 1 ≤ l.length by omega, ↓reduceIte]
        exact hmul k hkl
      · have hkeq : k = l.length := by omega
        subst hkeq
        simp only [a', le_refl, show ¬ l.length + 1 ≤ l.length by omega, ↓reduceIte, hAcard]
        exact hcmul
    · intro k hk hpos
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < l.length
      · simp only [a', hkl.le, show k + 1 ≤ l.length by omega, ↓reduceIte] at hpos ⊢
        exact hdec k hkl hpos
      · have hkeq : k = l.length := by omega
        subst hkeq
        simp only [a', le_refl, show ¬ l.length + 1 ≤ l.length by omega, ↓reduceIte, hAcard] at hpos ⊢
        exact hcdec hpos

private theorem sum_prod_one_sub {L : ℕ} [NeZero L]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod L)ˣ)]
    (S : Finset ℕ) (hno : ∀ I ⊆ S, I.Nonempty → ¬ (∏ p ∈ I, p) ≡ 1 [MOD L])
    (lam : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ L, ∏ p ∈ S, (1 - lam p * χ (p : ZMod L)) = (L.totient : ℂ) := by
  classical
  have hexp : ∀ χ : DirichletCharacter ℂ L,
      ∏ p ∈ S, (1 - lam p * χ (p : ZMod L)) =
        ∑ I ∈ S.powerset, (∏ p ∈ I, (-lam p)) * χ ((∏ p ∈ I, p : ℕ) : ZMod L) := by
    intro χ
    have h1 : ∏ p ∈ S, (1 - lam p * χ (p : ZMod L)) =
        ∏ p ∈ S, (-lam p * χ (p : ZMod L) + 1) := by
      refine prod_congr rfl fun p _ => by ring
    rw [h1, prod_add]
    refine sum_congr rfl fun I _ => ?_
    rw [prod_const_one, mul_one, prod_mul_distrib, Nat.cast_prod, map_prod]
  simp_rw [hexp]
  rw [sum_comm]
  have hpull : ∀ I ∈ S.powerset,
      ∑ χ : DirichletCharacter ℂ L, (∏ p ∈ I, (-lam p)) * χ ((∏ p ∈ I, p : ℕ) : ZMod L) =
        (∏ p ∈ I, (-lam p)) * ∑ χ : DirichletCharacter ℂ L, χ ((∏ p ∈ I, p : ℕ) : ZMod L) := by
    intro I _
    rw [mul_sum]
  rw [sum_congr rfl hpull, sum_eq_single (∅ : Finset ℕ)]
  · simp only [prod_empty, Nat.cast_one, one_mul]
    simpa using DirichletCharacter.sum_characters_eq ℂ (1 : ZMod L)
  · intro I hI hIne
    have hIS : I ⊆ S := mem_powerset.mp hI
    have hIne' : I.Nonempty := nonempty_iff_ne_empty.mpr hIne
    have hnot : ¬ (∏ p ∈ I, p) ≡ 1 [MOD L] := hno I hIS hIne'
    have hne1 : ((∏ p ∈ I, p : ℕ) : ZMod L) ≠ 1 := by
      intro heq
      apply hnot
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using heq)
    rw [DirichletCharacter.sum_characters_eq ℂ, if_neg hne1, mul_zero]
  · intro h
    exact (h (empty_mem_powerset S)).elim

private theorem decay_step_bound {a : ℕ → ℕ} {m r N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (ha0 : a 0 = N) (har : 1 ≤ a r)
    (hmul : ∀ k < r, m * a (k + 1) ≤ (m - 1) * a k)
    (hdec : ∀ k < r, 0 < a k → a (k + 1) + 1 ≤ a k) :
    (r : ℝ) ≤ (m : ℝ) * (1 + Real.log N) := by
  have hmono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ r → a k₂ ≤ a k₁ := by
    intro k₁ k₂ h12 h2r
    induction k₂, h12 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hstep : m * a (k + 1) ≤ m * a k :=
        (hmul k (by omega)).trans (Nat.mul_le_mul_right _ (Nat.sub_le m 1))
      exact (Nat.le_of_mul_le_mul_left hstep hm).trans (ih (by omega))
  have hpos : ∀ k ≤ r, 0 < a k := fun k hk => lt_of_lt_of_le (by omega) (hmono k r hk le_rfl)
  have hdrop : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ r → a k₂ + (k₂ - k₁) ≤ a k₁ := by
    intro k₁ k₂ h12 h2r
    induction k₂, h12 using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hd := hdec k (by omega) (hpos k (by omega))
      have hi := ih (by omega)
      omega
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hm1 : m = 1
  · have hr0 : r = 0 := by
      by_contra hrne
      have h1 := hmul 0 (by omega)
      rw [hm1] at h1
      have h1' : a 1 = 0 := by simpa using h1
      have hp1 := hpos 1 (by omega)
      omega
    subst hr0
    simp only [Nat.cast_zero, hm1, Nat.cast_one, one_mul]
    linarith
  have hm2 : 2 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hgeom : ∀ k ≤ r, (a k : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ k * (N : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [ha0]
    | succ k ih =>
      have hk' : k < r := by omega
      have hstep : (m : ℝ) * (a (k + 1) : ℝ) ≤ ((m : ℝ) - 1) * (a k : ℝ) := by
        have hnat := hmul k hk'
        have hcast : ((m * a (k + 1) : ℕ) : ℝ) ≤ (((m - 1) * a k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_sub (show 1 ≤ m by omega)] using hcast
      have hdiv : (a (k + 1) : ℝ) ≤ (1 - 1 / (m : ℝ)) * (a k : ℝ) := by
        have h1m : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / m := by field_simp [hmR.ne']
        rw [h1m, div_mul_eq_mul_div, le_div_iff₀ hmR]
        linarith
      have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [sub_nonneg, div_le_one hmR]
        exact hm1R
      calc
        (a (k + 1) : ℝ) ≤ (1 - 1 / (m : ℝ)) * (a k : ℝ) := hdiv
        _ ≤ (1 - 1 / (m : ℝ)) * ((1 - 1 / (m : ℝ)) ^ k * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hnonneg
        _ = (1 - 1 / (m : ℝ)) ^ (k + 1) * (N : ℝ) := by rw [pow_succ']; ring
  have hexp_bound : ∀ k ≤ r, m < a k → (k : ℝ) ≤ (m : ℝ) * Real.log N := by
    intro k hk hmak
    have h1 : (m : ℝ) < (a k : ℝ) := by exact_mod_cast hmak
    have h2 : (a k : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ k * (N : ℝ) := hgeom k hk
    have h3 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
    have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
      have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [sub_nonneg, div_le_one hmR]
      exact hm1R
    have h4 : (1 - 1 / (m : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / (m : ℝ)) := by
      calc
        (1 - 1 / (m : ℝ)) ^ k ≤ (Real.exp (-(1 / (m : ℝ)))) ^ k :=
          pow_le_pow_left₀ hnonneg h3 k
        _ = Real.exp ((k : ℝ) * -(1 / (m : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(k : ℝ) / (m : ℝ)) := by ring_nf
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h5 : (m : ℝ) < Real.exp (-(k : ℝ) / (m : ℝ)) * (N : ℝ) :=
      lt_of_lt_of_le h1 (h2.trans (mul_le_mul_of_nonneg_right h4 hNpos.le))
    have h6 : Real.exp ((k : ℝ) / (m : ℝ)) < (N : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hmR]
      have hmul_exp := mul_lt_mul_of_pos_left h5 (Real.exp_pos ((k : ℝ) / (m : ℝ)))
      have hcancel : Real.exp ((k : ℝ) / (m : ℝ)) * (Real.exp (-(k : ℝ) / (m : ℝ)) * (N : ℝ)) =
          (N : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : (k : ℝ) / (m : ℝ) + -(k : ℝ) / (m : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
      linarith
    have hNm : (N : ℝ) / (m : ℝ) ≤ (N : ℝ) := by
      have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact div_le_self hNpos.le hm1R
    have h7 : Real.exp ((k : ℝ) / (m : ℝ)) < (N : ℝ) := lt_of_lt_of_le h6 hNm
    have h8 : (k : ℝ) / (m : ℝ) < Real.log N := (Real.lt_log_iff_exp_lt hNpos).mpr h7
    have h9 : (k : ℝ) < (m : ℝ) * Real.log N := by
      rwa [div_lt_iff₀ hmR, mul_comm] at h8
    exact h9.le
  by_cases hsmall : a 0 ≤ m
  · have hd := hdrop 0 r (Nat.zero_le r) le_rfl
    have hrle : r ≤ m := by omega
    have h1 : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrle
    nlinarith
  · push Not at hsmall
    by_cases hex : ∃ k ≤ r, a k ≤ m
    · classical
      let t := Nat.find hex
      have ht_spec : t ≤ r ∧ a t ≤ m := Nat.find_spec hex
      have ht_pos : 0 < t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        rw [ht0'] at ht_spec
        omega
      have ht_prev : m < a (t - 1) := by
        by_contra hle
        push Not at hle
        exact Nat.find_min hex (show t - 1 < t by omega) ⟨by omega, hle⟩
      have hlog_bound : ((t - 1 : ℕ) : ℝ) ≤ (m : ℝ) * Real.log N :=
        hexp_bound (t - 1) (by omega) ht_prev
      have htail := hdrop t r ht_spec.1 le_rfl
      have hr_le : r ≤ (t - 1) + m := by omega
      have hr_cast : (r : ℝ) ≤ ((t - 1 : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hr_le
      linarith
    · push Not at hex
      have hlog_bound := hexp_bound r le_rfl (hex r le_rfl)
      linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1.H2 := by
  intro L S hL hcop hcard
  by_contra hno
  push Not at hno
  have : NeZero L := ⟨hL.ne'⟩
  have htot_pos : 0 < L.totient := Nat.totient_pos.mpr hL
  have hm_pos : 0 < ArithmeticFunction.carmichael L :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L) htot_pos
  have hexp_ne : Monoid.exponent (ZMod L)ˣ ≠ 0 := by
    rw [← ArithmeticFunction.carmichael_eq_exponent hL.ne']
    exact hm_pos.ne'
  have : NeZero ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  let l := S.toList
  have hl_nodup : l.Nodup := Finset.nodup_toList S
  have hl_len : l.length = S.card := Finset.length_toList S
  have hl_cop : ∀ p ∈ l, p.Coprime L := fun p hp => hcop p (Finset.mem_toList.mp hp)
  obtain ⟨lam, a, ha0, halen, hmul, hdec⟩ :=
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1_H2.exists_shrinking_lam
      hL l hl_nodup hl_cop
  have hsum :=
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1_H2.sum_prod_one_sub
      S hno lam
  have hex_chi : ∃ χ : DirichletCharacter ℂ L,
      ∏ p ∈ S, (1 - lam p * χ (p : ZMod L)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ χ : DirichletCharacter ℂ L, ∏ p ∈ S, (1 - lam p * χ (p : ZMod L)) = 0 :=
      Finset.sum_eq_zero fun χ _ => hall χ
    rw [hz] at hsum
    exact Nat.cast_ne_zero.mpr htot_pos.ne' hsum.symm
  obtain ⟨χ₀, hχ₀⟩ := hex_chi
  have hχ₀_mem : χ₀ ∈ Finset.univ.filter fun χ : DirichletCharacter ℂ L =>
      ∀ p ∈ l, 1 - lam p * χ (p : ZMod L) ≠ 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp hzero => hχ₀ ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_toList.mp hp) hzero
  have har : 1 ≤ a l.length := by
    rw [halen]
    exact Finset.card_pos.mpr ⟨χ₀, hχ₀_mem⟩
  have hcard_D : Fintype.card (DirichletCharacter ℂ L) = L.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
  rw [hcard_D] at ha0
  have hbound : (l.length : ℝ) ≤ (ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L.totient) :=
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1_H2.decay_step_bound
      hm_pos htot_pos ha0 har hmul hdec
  have hlog_le : Real.log (L.totient : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by exact_mod_cast htot_pos) (by exact_mod_cast Nat.totient_le L)
  have hm_nonneg : (0 : ℝ) ≤ ArithmeticFunction.carmichael L := by positivity
  rw [hl_len] at hbound
  nlinarith
