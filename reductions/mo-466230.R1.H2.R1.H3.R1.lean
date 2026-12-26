import OMAReductions.R_mo_466230_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Disjoint Major-Arc and Hardy-Littlewood Model Decomposition of H3

We decompose `OMA.R_mo_466230_R1_H2_R1.H3` (the discrete circle-method logarithmic major-arc
lower bound for the pair `(m, m - 6)` when `30004 < m` and `m % 6 = 4`) into four hypotheses:

* `H1`: Unconditional pairwise-disjoint major-arc partition identity for every `30004 ≤ N`.
* `H2`: Unconditional discrete Parseval completion identity relating the major-arc model sum
  and its off-arc Dirichlet-kernel tail to the truncated local singular series up to `Q(N)`.
* `H3`: Unconditional singular-series truncation and Dirichlet-kernel tail lower bound
  `(52 / 100 + 30 / (log N)^2) * S4(N) * N ≤ TruncS4(N) - Tail(N)` for every `30004 ≤ N`
  with `N % 6 = 4`.
* `H4`: Pairwise major-arc twin-prime model approximation error bound for `(m, m - 6)` when
  `30004 < m` and `m % 6 = 4`.
-/

namespace OMA.R_mo_466230_R1_H2_R1_H3_R1

open Finset Real Complex
open scoped Classical

/-- Pairwise-disjoint partition of any discrete major-arc sum for `30004 ≤ N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ), 30004 ≤ N →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    (∑ a ∈ (range (N + 1)).filter (fun a : ℕ =>
        ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 0 q, Nat.Coprime b q ∧
          |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)), f a) =
      ∑ q ∈ Icc 1 Q, ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ =>
          |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)), f a

/-- Exact discrete Parseval identity equating the major-arc model sum plus off-arc tail
to the truncated local singular series up to `Q(N) = ⌊(log N)^2⌋₊`. -/
def H2 : Prop :=
  ∀ N : ℕ, 30004 ≤ N →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1
    let phi2 (q : ℕ) : ℕ :=
      ((range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)).card
    let c2 (q b : ℕ) : ℂ :=
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q),
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))
    let coef (q b : ℕ) : ℝ :=
      ((c2 q b / (phi2 q : ℂ)) ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re
    let V (q b a : ℕ) : ℂ :=
      ∑ n ∈ range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I *
          ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ))
    let Tmod (q b a : ℕ) : ℝ :=
      ((2 * C2) ^ 2 / ((N + 1 : ℕ) : ℝ)) * coef q b * Complex.normSq (V q b a)
    (∑ q ∈ Icc 1 Q, ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
      ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
        Tmod q b a) +
    (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
        Tmod q b a) =
    (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
      ∑ q ∈ Icc 1 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b

/-- Unconditional lower bound for the truncated singular series minus the off-arc Dirichlet-kernel
tail when `30004 ≤ N` and `N % 6 = 4`. -/
def H3 : Prop :=
  ∀ N : ℕ, 30004 ≤ N → N % 6 = 4 →
    let S4 : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1
    let phi2 (q : ℕ) : ℕ :=
      ((range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)).card
    let c2 (q b : ℕ) : ℂ :=
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q),
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))
    let coef (q b : ℕ) : ℝ :=
      ((c2 q b / (phi2 q : ℂ)) ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re
    let V (q b a : ℕ) : ℂ :=
      ∑ n ∈ range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I *
          ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ))
    let Tmod (q b a : ℕ) : ℝ :=
      ((2 * C2) ^ 2 / ((N + 1 : ℕ) : ℝ)) * coef q b * Complex.normSq (V q b a)
    ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * (S4 * (N : ℝ)) ≤
      (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
        (∑ q ∈ Icc 1 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b) -
      (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
          Tmod q b a)

/-- Pairwise major-arc twin-prime model approximation error bound for `(m, m - 6)`. -/
def H4 : Prop :=
  ∀ m : ℕ, 30004 < m → m % 6 = 4 →
    let S4 (N : ℕ) : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1
    let phi2 (q : ℕ) : ℕ :=
      ((range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)).card
    let c2 (q b : ℕ) : ℂ :=
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q),
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))
    let T (N a : ℕ) : ℝ :=
      let S : ℂ := ∑ n ∈ range (N + 1),
        ((if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))
      (S ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re /
        ((N + 1 : ℕ) : ℝ)
    let diff (N : ℕ) : ℝ :=
      let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∑ q ∈ Icc 1 Q, ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
          (((2 * C2) ^ 2 / ((N + 1 : ℕ) : ℝ)) *
            ((c2 q b / (phi2 q : ℂ)) ^ 2 *
              Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re *
            Complex.normSq (∑ n ∈ range (N + 1),
              Complex.exp (2 * Real.pi * Complex.I *
                ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ))) - T N a)
    diff m + diff (m - 6) ≤
      ((2 / 100 : ℝ) + (30 : ℝ) / (Real.log (m : ℝ)) ^ 2) *
        (S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ))

lemma S4_nonneg (N : ℕ) :
    (0 : ℝ) ≤ (27 / 2 : ℝ) * ∏' p : Nat.Primes,
      if 5 ≤ (p : ℕ) then
        (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 4
      else 1 := by
  apply mul_nonneg (by norm_num)
  apply tprod_nonneg
  intro p
  split_ifs with hp
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < (p : ℕ) by omega)
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hcard : (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) ≤ 4 := by
      have hc : ({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card ≤ 4 := by
        calc
          ({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card
              ≤ ({(p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ ({N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({(N + 2) % (p : ℕ)} : Finset ℕ).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      exact_mod_cast hc
    have hnum : (0 : ℝ) ≤
        1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp_pos]
      linarith
    have hden : (0 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 4 := by positivity
    exact div_nonneg hnum hden
  · norm_num

lemma combine_bounds {s1 s2 m1 m2 t1 t2 tr1 tr2 a1 a2 c1 c2 : ℝ}
    (hs2 : 0 ≤ s2) (hc : c1 ≤ c2)
    (hpar1 : m1 + t1 = tr1) (hpar2 : m2 + t2 = tr2)
    (htr1 : ((52 / 100 : ℝ) + c1) * s1 ≤ tr1 - t1)
    (htr2 : ((52 / 100 : ℝ) + c2) * s2 ≤ tr2 - t2)
    (herr : (m1 - a1) + (m2 - a2) ≤ ((2 / 100 : ℝ) + c1) * (s1 + s2)) :
    (1 / 2 : ℝ) * (s1 + s2) ≤ a1 + a2 := by
  have h2 : ((52 / 100 : ℝ) + c1) * s2 ≤ ((52 / 100 : ℝ) + c2) * s2 :=
    mul_le_mul_of_nonneg_right (by linarith) hs2
  linarith

lemma triple_sum_sub {α β γ : Type*} (s : Finset α) (t : α → Finset β) (u : α → β → Finset γ)
    (f g : α → β → γ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t x, ∑ z ∈ u x y, (f x y z - g x y z)) =
    (∑ x ∈ s, ∑ y ∈ t x, ∑ z ∈ u x y, f x y z) -
    (∑ x ∈ s, ∑ y ∈ t x, ∑ z ∈ u x y, g x y z) := by
  simp_rw [Finset.sum_sub_distrib]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_466230_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 m hm30 hm6 S4 isMaj T
  have hm_ge : 30004 ≤ m := by omega
  have hm6_ge : 30004 ≤ m - 6 := by omega
  have hm6_mod : (m - 6) % 6 = 4 := by omega
  have hpart_m :
      (∑ a ∈ (range (m + 1)).filter (isMaj m), T m a) =
      ∑ q ∈ Icc 1 ⌊(Real.log (m : ℝ)) ^ 2⌋₊,
        ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
          ∑ a ∈ (range (m + 1)).filter (fun a : ℕ =>
            |(a * q : ℤ) - (b * (m + 1) : ℤ)| ≤ (⌊(Real.log (m : ℝ)) ^ 2⌋₊ : ℤ)), T m a := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (h1 m (T m) hm_ge)
    ext a
    simp [isMaj]
  have hpart_m6 :
      (∑ a ∈ (range (m - 6 + 1)).filter (isMaj (m - 6)), T (m - 6) a) =
      ∑ q ∈ Icc 1 ⌊(Real.log ((m - 6 : ℕ) : ℝ)) ^ 2⌋₊,
        ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
          ∑ a ∈ (range (m - 6 + 1)).filter (fun a : ℕ =>
            |(a * q : ℤ) - (b * ((m - 6 : ℕ) + 1) : ℤ)| ≤
              (⌊(Real.log ((m - 6 : ℕ) : ℝ)) ^ 2⌋₊ : ℤ)), T (m - 6) a := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (h1 (m - 6) (T (m - 6)) hm6_ge)
    ext a
    simp [isMaj]
  have hpar_m := h2 m hm_ge
  have hpar_m6 := h2 (m - 6) hm6_ge
  have htr_m := h3 m hm_ge hm6
  have htr_m6 := h3 (m - 6) hm6_ge hm6_mod
  have herr := h4 m hm30 hm6
  have hlog_pos_m6 : (0 : ℝ) < Real.log ((m - 6 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (1 : ℕ) < m - 6 := by omega
    exact_mod_cast this
  have hlog_le : Real.log ((m - 6 : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
    apply Real.log_le_log
    · have : (0 : ℕ) < m - 6 := by omega
      exact_mod_cast this
    · exact_mod_cast (Nat.sub_le m 6)
  have hinv_le : (30 : ℝ) / (Real.log (m : ℝ)) ^ 2 ≤ (30 : ℝ) / (Real.log ((m - 6 : ℕ) : ℝ)) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ hlog_pos_m6.le hlog_le 2
  have hS4m6_nn : (0 : ℝ) ≤ S4 (m - 6) * ((m - 6 : ℕ) : ℝ) :=
    mul_nonneg (S4_nonneg (m - 6)) (by positivity)
  rw [hpart_m, hpart_m6]
  dsimp only at herr
  rw [triple_sum_sub, triple_sum_sub] at herr
  exact combine_bounds hS4m6_nn hinv_le hpar_m hpar_m6 htr_m htr_m6 herr

end OMA.R_mo_466230_R1_H2_R1_H3_R1
