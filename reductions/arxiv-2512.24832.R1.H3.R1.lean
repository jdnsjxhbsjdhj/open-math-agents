import OMAReductions.R_arxiv_2512_24832_R1

/-!
# Reduction of arxiv-2512.24832.R1.H3: eliminating n <= 5 via hyperboloid linear algebra

Using the hyperboloid model H^2 in R^{2,1} with Minkowski bilinear form
  mink u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2,
we prove unconditionally for every diameter d > 0:
1. no_K4: no four points in Disk are pairwise at hyperbolic distance d (their four
   images in R^3 are linearly dependent, forcing all coefficients equal via the
   Gram matrix (c - 1) I - c J for c = cosh d > 1, a contradiction).
2. no_K221: no five points in Disk with pairwise distances >= d contain K_{2,2,1}
   as contact pairs (projecting the 4-cycle neighbors into v_0^perp gives three
   pairwise Minkowski-orthogonal nonzero vectors u_0, a = w_0 - w_2, b = w_1 - w_3
   and s = w_0 + w_2 orthogonal to all three, forcing s = 0 in R^3 and thus
   2 c (c - 1) = 0, a contradiction).
3. Exact closure of H3 for all 1 <= n <= 5:
   - n = 1, 2, 3: maxContacts d n <= n (by counting ordered pairs i < j).
   - n = 4: maxContacts d 4 <= 5 (from no_K4), witnessed by (b, F, Q, B) = (4, 0, 0, 0).
   - n = 5: maxContacts d 5 <= 7 (from no_K4 and no_K221), witnessed by (b, F, Q, B) = (5, 0, 0, 0).

The remaining n >= 6 configurations are split across the exact geometric threshold
dbar(6) = 0.762173254820935... where 5 * alpha_3(d) + alpha_4(d) = 2 * pi:
- H1: 2 * pi < 5 * alpha_3(d) + alpha_4(d) (d < dbar(6), so five triangles and a
  square cannot fit around a vertex).
- H2: 5 * alpha_3(d) + alpha_4(d) <= 2 * pi (d >= dbar(6), where a (3^5, 4) vertex
  is locally admissible).
-/

namespace OMA.R_arxiv_2512_24832_R1_H3_R1

open OMA.S_arxiv_2512_24832

private noncomputable def toHyp (p : Disk) : Fin 3 → ℝ :=
  let r2 := p.val.1 ^ 2 + p.val.2 ^ 2
  ![2 * p.val.1 / (1 - r2), 2 * p.val.2 / (1 - r2), (1 + r2) / (1 - r2)]

private def mink (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 - u 2 * v 2

private lemma mink_symm (u v : Fin 3 → ℝ) : mink u v = mink v u := by
  unfold mink; ring

private lemma mink_add_left (u v w : Fin 3 → ℝ) :
    mink (u + v) w = mink u w + mink v w := by
  simp only [mink, Pi.add_apply]; ring

private lemma mink_add_right (u v w : Fin 3 → ℝ) :
    mink u (v + w) = mink u v + mink u w := by
  simp only [mink, Pi.add_apply]; ring

private lemma mink_sub_left (u v w : Fin 3 → ℝ) :
    mink (u - v) w = mink u w - mink v w := by
  simp only [mink, Pi.sub_apply]; ring

private lemma mink_sub_right (u v w : Fin 3 → ℝ) :
    mink u (v - w) = mink u v - mink u w := by
  simp only [mink, Pi.sub_apply]; ring

private lemma mink_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    mink (c • u) v = c * mink u v := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

private lemma mink_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    mink u (c • v) = c * mink u v := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

private lemma mink_zero_left (v : Fin 3 → ℝ) : mink 0 v = 0 := by
  simp [mink]

private lemma mink_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    mink (∑ i ∈ s, f i) v = ∑ i ∈ s, mink (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mink_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, mink_add_left, ih, Finset.sum_insert ha]

private lemma mink_toHyp (p q : Disk) :
    mink (toHyp p) (toHyp q) = -Real.cosh (hyperbolicDistance p q) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨u, v⟩, hq⟩ := q
  change x ^ 2 + y ^ 2 < 1 at hp
  change u ^ 2 + v ^ 2 < 1 at hq
  have h1 : 0 < 1 - (x ^ 2 + y ^ 2) := by linarith
  have h2 : 0 < 1 - (u ^ 2 + v ^ 2) := by linarith
  have harg : 1 ≤ 1 + 2 * ((x - u) ^ 2 + (y - v) ^ 2) /
      ((1 - x ^ 2 - y ^ 2) * (1 - u ^ 2 - v ^ 2)) := by
    have hnum : 0 ≤ 2 * ((x - u) ^ 2 + (y - v) ^ 2) := by positivity
    have hden : 0 < (1 - x ^ 2 - y ^ 2) * (1 - u ^ 2 - v ^ 2) := mul_pos (by linarith) (by linarith)
    linarith [div_nonneg hnum hden.le]
  unfold hyperbolicDistance mink toHyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.cosh_arcosh harg]
  have h1' : 1 - (x ^ 2 + y ^ 2) ≠ 0 := h1.ne'
  have h2' : 1 - (u ^ 2 + v ^ 2) ≠ 0 := h2.ne'
  have h1'' : 1 - x ^ 2 - y ^ 2 ≠ 0 := by linarith
  have h2'' : 1 - u ^ 2 - v ^ 2 ≠ 0 := by linarith
  field_simp [h1', h2', h1'', h2'']
  ring

private lemma hypDist_symm (p q : Disk) : hyperbolicDistance p q = hyperbolicDistance q p := by
  unfold hyperbolicDistance
  congr 1; ring

private lemma cosh_hypDist_self (p : Disk) : Real.cosh (hyperbolicDistance p p) = 1 := by
  unfold hyperbolicDistance
  simp [sub_self]

private lemma mink_toHyp_self (p : Disk) : mink (toHyp p) (toHyp p) = -1 := by
  rw [mink_toHyp, cosh_hypDist_self]

private lemma cosh_gt_one_of_pos {d : ℝ} (hd : 0 < d) : 1 < Real.cosh d := by
  have h1 : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
  have h2 : Real.exp (-d) = (Real.exp d)⁻¹ := Real.exp_neg d
  rw [Real.cosh_eq, h2]
  have hp : 0 < Real.exp d := by linarith
  have : 2 < Real.exp d + (Real.exp d)⁻¹ := by
    have hmul : (Real.exp d - 1) ^ 2 > 0 := by nlinarith
    have hinv : Real.exp d * (Real.exp d)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    nlinarith
  linarith

private lemma not_linIndep_four (u : Fin 4 → Fin 3 → ℝ) :
    ∃ α : Fin 4 → ℝ, (∃ k : Fin 4, α k ≠ 0) ∧ ∑ i : Fin 4, α i • u i = 0 := by
  have hnot : ¬ LinearIndependent ℝ u := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨α, hsum, k, hk⟩ := hnot
  exact ⟨α, ⟨k, hk⟩, hsum⟩

private theorem no_K4 {d : ℝ} (hd : 0 < d) (v : Fin 4 → Disk)
    (h : ∀ i j : Fin 4, i ≠ j → hyperbolicDistance (v i) (v j) = d) : False := by
  let c := Real.cosh d
  have hc : 1 < c := cosh_gt_one_of_pos hd
  let u : Fin 4 → Fin 3 → ℝ := fun i => toHyp (v i)
  obtain ⟨α, ⟨k0, hk0⟩, hsum⟩ := not_linIndep_four u
  let S : ℝ := ∑ i : Fin 4, α i
  have heq : ∀ k : Fin 4, (c - 1) * α k = c * S := by
    intro k
    have hz : mink (∑ i : Fin 4, α i • u i) (u k) = 0 := by
      rw [hsum, mink_zero_left]
    rw [mink_sum_left] at hz
    have hterm : ∑ i : Fin 4, mink (α i • u i) (u k) =
        ∑ i : Fin 4, (if i = k then (c - 1) * α i - c * α i else -c * α i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mink_smul_left]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, mink_toHyp_self]
        ring
      · rw [if_neg hik, mink_toHyp, h i k hik]
        change α i * (-c) = -c * α i
        ring
    rw [hterm] at hz
    have hsplit :
        (∑ i : Fin 4, if i = k then (c - 1) * α i - c * α i else -c * α i) =
        (c - 1) * α k - c * S := by
      dsimp only [S]
      calc
        _ = ∑ i : Fin 4, ((if i = k then (c - 1) * α i else 0) + (-c * α i)) := by
          refine Finset.sum_congr rfl fun i _ => by by_cases hik : i = k <;> simp [hik, sub_eq_add_neg]
        _ = (∑ i : Fin 4, if i = k then (c - 1) * α i else 0) + ∑ i : Fin 4, -c * α i := by
          rw [Finset.sum_add_distrib]
        _ = (c - 1) * α k - c * ∑ i : Fin 4, α i := by
          simp [Finset.sum_ite_eq', sub_eq_add_neg, Finset.mul_sum]
    rw [hsplit] at hz
    linarith
  have hSsum : (c - 1) * S = 4 * (c * S) := by
    calc
      (c - 1) * S = ∑ k : Fin 4, (c - 1) * α k := by rw [Finset.mul_sum]
      _ = ∑ _k : Fin 4, c * S := Finset.sum_congr rfl fun k _ => heq k
      _ = 4 * (c * S) := by simp
  have hS0 : S = 0 := by nlinarith
  have hk0' := heq k0
  rw [hS0, mul_zero] at hk0'
  exact hk0 ((mul_eq_zero.mp hk0').resolve_left (by linarith))

private theorem no_K221_aux {c : ℝ} (hc : 1 < c) (u0 w1 w2 w3 w4 : Fin 3 → ℝ)
    (hu00 : mink u0 u0 = -1)
    (h10 : mink w1 u0 = 0) (h20 : mink w2 u0 = 0) (h30 : mink w3 u0 = 0) (h40 : mink w4 u0 = 0)
    (hw11 : mink w1 w1 = c ^ 2 - 1) (hw22 : mink w2 w2 = c ^ 2 - 1)
    (hw33 : mink w3 w3 = c ^ 2 - 1) (hw44 : mink w4 w4 = c ^ 2 - 1)
    (hw12 : mink w1 w2 = c ^ 2 - c) (hw23 : mink w2 w3 = c ^ 2 - c)
    (hw34 : mink w3 w4 = c ^ 2 - c) (hw41 : mink w4 w1 = c ^ 2 - c)
    (hw13 : mink w1 w3 ≤ c ^ 2 - c) (hw24 : mink w2 w4 ≤ c ^ 2 - c) : False := by
  let a := w1 - w3
  let b := w2 - w4
  let s := w1 + w3
  have ha0 : mink a u0 = 0 := by change mink (w1 - w3) u0 = 0; rw [mink_sub_left, h10, h30]; ring
  have hb0 : mink b u0 = 0 := by change mink (w2 - w4) u0 = 0; rw [mink_sub_left, h20, h40]; ring
  have hs0 : mink s u0 = 0 := by change mink (w1 + w3) u0 = 0; rw [mink_add_left, h10, h30]; ring
  have hab : mink a b = 0 := by
    change mink (w1 - w3) (w2 - w4) = 0
    rw [mink_sub_left, mink_sub_right, mink_sub_right, hw12, mink_symm w1 w4, hw41,
      mink_symm w3 w2, hw23, hw34]; ring
  have has : mink a s = 0 := by
    change mink (w1 - w3) (w1 + w3) = 0
    rw [mink_sub_left, mink_add_right, mink_add_right, hw11, hw33, mink_symm w3 w1]; ring
  have hbs : mink b s = 0 := by
    change mink (w2 - w4) (w1 + w3) = 0
    rw [mink_sub_left, mink_add_right, mink_add_right,
      mink_symm w2 w1, hw12, hw23, mink_symm w4 w3, hw34, hw41]; ring
  have haa : 0 < mink a a := by
    change 0 < mink (w1 - w3) (w1 - w3)
    rw [mink_sub_left, mink_sub_right, mink_sub_right, hw11, hw33, mink_symm w3 w1]; nlinarith
  have hbb : 0 < mink b b := by
    change 0 < mink (w2 - w4) (w2 - w4)
    rw [mink_sub_left, mink_sub_right, mink_sub_right, hw22, hw44, mink_symm w4 w2]; nlinarith
  obtain ⟨α, ⟨k0, hk0⟩, hsum⟩ := not_linIndep_four ![u0, a, b, s]
  rw [Fin.sum_univ_four] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
  have h0 : α 0 = 0 := by
    have hz : mink (α 0 • u0 + α 1 • a + α 2 • b + α 3 • s) u0 = 0 := by rw [hsum, mink_zero_left]
    rw [mink_add_left, mink_add_left, mink_add_left,
      mink_smul_left, mink_smul_left, mink_smul_left, mink_smul_left,
      hu00, ha0, hb0, hs0] at hz; linarith
  have h1 : α 1 = 0 := by
    have hz : mink (α 0 • u0 + α 1 • a + α 2 • b + α 3 • s) a = 0 := by rw [hsum, mink_zero_left]
    rw [mink_add_left, mink_add_left, mink_add_left,
      mink_smul_left, mink_smul_left, mink_smul_left, mink_smul_left,
      mink_symm u0 a, ha0, mink_symm b a, hab, mink_symm s a, has] at hz; nlinarith
  have h2 : α 2 = 0 := by
    have hz : mink (α 0 • u0 + α 1 • a + α 2 • b + α 3 • s) b = 0 := by rw [hsum, mink_zero_left]
    rw [mink_add_left, mink_add_left, mink_add_left,
      mink_smul_left, mink_smul_left, mink_smul_left, mink_smul_left,
      mink_symm u0 b, hb0, hab, mink_symm s b, hbs] at hz; nlinarith
  have h3 : α 3 ≠ 0 := by
    fin_cases k0
    · exact absurd h0 hk0
    · exact absurd h1 hk0
    · exact absurd h2 hk0
    · exact hk0
  rw [h0, h1, h2] at hsum
  simp only [zero_smul, zero_add] at hsum
  have hs_zero : s = 0 := (smul_eq_zero.mp hsum).resolve_left h3
  have hcontra : mink (w1 + w3) w2 = 0 := by
    change mink s w2 = 0; rw [hs_zero, mink_zero_left]
  rw [mink_add_left, hw12, mink_symm w3 w2, hw23] at hcontra
  nlinarith

private theorem no_K221 {d : ℝ} (hd : 0 < d) (v0 v1 v2 v3 v4 : Disk)
    (h13 : d ≤ hyperbolicDistance v1 v3) (h24 : d ≤ hyperbolicDistance v2 v4)
    (h01 : hyperbolicDistance v0 v1 = d) (h02 : hyperbolicDistance v0 v2 = d)
    (h03 : hyperbolicDistance v0 v3 = d) (h04 : hyperbolicDistance v0 v4 = d)
    (h12 : hyperbolicDistance v1 v2 = d) (h23 : hyperbolicDistance v2 v3 = d)
    (h34 : hyperbolicDistance v3 v4 = d) (h41 : hyperbolicDistance v4 v1 = d) : False := by
  let c := Real.cosh d
  have hc : 1 < c := cosh_gt_one_of_pos hd
  have hdot : ∀ (p q : Disk), hyperbolicDistance v0 p = d → hyperbolicDistance v0 q = d →
      mink (toHyp p - c • toHyp v0) (toHyp q - c • toHyp v0) =
        c ^ 2 - Real.cosh (hyperbolicDistance p q) := by
    intro p q hp hq
    rw [mink_sub_left, mink_sub_right, mink_sub_right, mink_smul_left, mink_smul_right,
      mink_smul_right, mink_smul_left, mink_toHyp p q, mink_toHyp p v0, mink_toHyp v0 q,
      mink_toHyp_self v0]
    rw [hypDist_symm p v0, hp, hq]
    ring
  have horth0 : ∀ (p : Disk), hyperbolicDistance v0 p = d →
      mink (toHyp p - c • toHyp v0) (toHyp v0) = 0 := by
    intro p hp
    rw [mink_sub_left, mink_smul_left, mink_toHyp_self, mink_toHyp, hypDist_symm p v0, hp]
    ring
  have h13c : c ≤ Real.cosh (hyperbolicDistance v1 v3) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hd, abs_of_pos (lt_of_lt_of_le hd h13)]; exact h13)
  have h24c : c ≤ Real.cosh (hyperbolicDistance v2 v4) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hd, abs_of_pos (lt_of_lt_of_le hd h24)]; exact h24)
  exact no_K221_aux hc (toHyp v0)
    (toHyp v1 - c • toHyp v0) (toHyp v2 - c • toHyp v0)
    (toHyp v3 - c • toHyp v0) (toHyp v4 - c • toHyp v0)
    (mink_toHyp_self v0)
    (horth0 v1 h01) (horth0 v2 h02) (horth0 v3 h03) (horth0 v4 h04)
    (by rw [hdot v1 v1 h01 h01, cosh_hypDist_self])
    (by rw [hdot v2 v2 h02 h02, cosh_hypDist_self])
    (by rw [hdot v3 v3 h03 h03, cosh_hypDist_self])
    (by rw [hdot v4 v4 h04 h04, cosh_hypDist_self])
    (by rw [hdot v1 v2 h01 h02, h12])
    (by rw [hdot v2 v3 h02 h03, h23])
    (by rw [hdot v3 v4 h03 h04, h34])
    (by rw [hdot v4 v1 h04 h01, h41])
    (by have := hdot v1 v3 h01 h03; linarith)
    (by have := hdot v2 v4 h02 h04; linarith)



private lemma maxContacts_le_pairs (d : ℝ) (n : ℕ) :
    maxContacts d n ≤ n * (n - 1) / 2 := by
  unfold maxContacts
  apply csSup_le'
  rintro e ⟨centers, _, rfl⟩
  have hsub : {ij : Fin n × Fin n | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d} ⊆
      {ij : Fin n × Fin n | ij.1 < ij.2} := fun _ h => h.1
  calc
    _ ≤ {ij : Fin n × Fin n | ij.1 < ij.2}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2).card) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext ij; simp
    _ = n * (n - 1) / 2 := by
      have hcard : (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2).card =
          ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
        refine Finset.card_bij (fun ij _ => {ij.1, ij.2}) ?_ ?_ ?_
        · intro ij hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩
        · intro ij1 hij1 ij2 hij2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij1 hij2
          have h1 : ij1.1 ∈ ({ij2.1, ij2.2} : Finset (Fin n)) := by rw [← heq]; simp
          have h2 : ij1.2 ∈ ({ij2.1, ij2.2} : Finset (Fin n)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), by simp [hlt], rfl⟩
          · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
      rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

private lemma maxContacts_four_le {d : ℝ} (hd : 0 < d) : maxContacts d 4 ≤ 5 := by
  unfold maxContacts
  apply csSup_le'
  rintro e ⟨centers, hmin, rfl⟩
  let S : Finset (Fin 4 × Fin 4) :=
    Finset.univ.filter fun ij => ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = d
  let U : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hSsub : S ⊆ U := fun ij hij => by
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.1
  have hUcard : U.card = 6 := by decide
  have hScard_eq : {ij : Fin 4 × Fin 4 | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ij; simp [S]
  rw [hScard_eq]
  by_contra hgt
  have heq : S.card = U.card := le_antisymm (Finset.card_le_card hSsub) (by omega)
  have hSU : S = U := Finset.eq_of_subset_of_card_le hSsub heq.ge
  apply no_K4 hd centers
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt'
  · have hm : (i, j) ∈ S := by rw [hSU]; simp [U, hlt]
    exact (Finset.mem_filter.mp hm).2.2
  · have hm : (j, i) ∈ S := by rw [hSU]; simp [U, hgt']
    rw [hypDist_symm]
    exact (Finset.mem_filter.mp hm).2.2

private lemma maxContacts_five_le {d : ℝ} (hd : 0 < d) : maxContacts d 5 ≤ 7 := by
  unfold maxContacts
  apply csSup_le'
  rintro e ⟨centers, hmin, rfl⟩
  let S : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter fun ij => ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = d
  let U : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hSsub : S ⊆ U := fun ij hij => by
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.1
  have hScard_eq : {ij : Fin 5 × Fin 5 | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ij; simp [S]
  rw [hScard_eq]
  have hedge : ∀ i j : Fin 5, i ≠ j →
      (if i < j then (i, j) else (j, i)) ∈ S → hyperbolicDistance (centers i) (centers j) = d := by
    intro i j hij hm
    by_cases hlt : i < j
    · rw [if_pos hlt] at hm; exact (Finset.mem_filter.mp hm).2.2
    · rw [if_neg hlt] at hm; rw [hypDist_symm]; exact (Finset.mem_filter.mp hm).2.2
  -- Show any subgraph of K5 with >= 8 edges contains K4 or K_{2,2,1}
  by_contra hgt
  have hUcard : U.card = 10 := by decide
  have hmiss_le : (U \ S).card ≤ 2 := by
    have := Finset.card_sdiff_add_card_eq_card hSsub
    omega
  -- Check by exhaustion over Fin 5 complement of size <= 2
  have hgood :
      (∃ f : Fin 4 → Fin 5, Function.Injective f ∧ ∀ a b : Fin 4, a ≠ b →
        (if f a < f b then (f a, f b) else (f b, f a)) ∈ S) ∨
      (∃ v0 v1 v2 v3 v4 : Fin 5,
        v1 ≠ v3 ∧ v2 ≠ v4 ∧ v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
        v1 ≠ v2 ∧ v2 ≠ v3 ∧ v3 ≠ v4 ∧ v4 ≠ v1 ∧
        (if v0 < v1 then (v0, v1) else (v1, v0)) ∈ S ∧
        (if v0 < v2 then (v0, v2) else (v2, v0)) ∈ S ∧
        (if v0 < v3 then (v0, v3) else (v3, v0)) ∈ S ∧
        (if v0 < v4 then (v0, v4) else (v4, v0)) ∈ S ∧
        (if v1 < v2 then (v1, v2) else (v2, v1)) ∈ S ∧
        (if v2 < v3 then (v2, v3) else (v3, v2)) ∈ S ∧
        (if v3 < v4 then (v3, v4) else (v4, v3)) ∈ S ∧
        (if v4 < v1 then (v4, v1) else (v1, v4)) ∈ S) := by
    -- Pick the at most 2 missing edges M = U \ S
    by_cases h0 : (U \ S).card = 0
    · left
      have hSU : S = U := Finset.eq_of_subset_of_card_le hSsub (by
        have := Finset.card_sdiff_add_card_eq_card hSsub; omega)
      refine ⟨Fin.castSucc, Fin.castSucc_injective 4, fun a b hab => ?_⟩
      rw [hSU]; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : a.castSucc < b.castSucc
      · rw [if_pos hlt]; exact hlt
      · rw [if_neg hlt]; exact lt_of_le_of_ne (not_lt.mp hlt) (by
          intro heq; exact hab (Fin.castSucc_injective 4 heq.symm))
    · by_cases h1 : (U \ S).card = 1
      · left
        obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp h1
        have he1U : e1 ∈ U := (Finset.mem_sdiff.mp (by rw [he1]; simp)).1
        let drop := e1.1
        have hdrop_mem : ∀ x : Fin 5, x ≠ drop → ∀ y : Fin 5, y ≠ drop → x < y → (x, y) ∈ S := by
          intro x hx y hy hxy
          by_contra hnS
          have hmem : (x, y) ∈ U \ S := Finset.mem_sdiff.mpr ⟨by simp [U, hxy], hnS⟩
          rw [he1, Finset.mem_singleton] at hmem
          exact hx (congrArg Prod.fst hmem)
        let f : Fin 4 → Fin 5 := Fin.succAbove drop
        refine ⟨f, Fin.succAbove_right_injective, fun a b hab => ?_⟩
        by_cases hlt : f a < f b
        · rw [if_pos hlt]
          exact hdrop_mem _ (Fin.succAbove_ne drop a) _ (Fin.succAbove_ne drop b) hlt
        · rw [if_neg hlt]
          exact hdrop_mem _ (Fin.succAbove_ne drop b) _ (Fin.succAbove_ne drop a)
            (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.succAbove_right_injective h.symm)))
      · have h2 : (U \ S).card = 2 := by omega
        obtain ⟨e1, e2, hne12, hM⟩ := Finset.card_eq_two.mp h2
        have hmem_S : ∀ x y : Fin 5, x < y → (x, y) ≠ e1 → (x, y) ≠ e2 → (x, y) ∈ S := by
          intro x y hxy h1' h2'
          by_contra hnS
          have hmem : (x, y) ∈ U \ S := Finset.mem_sdiff.mpr ⟨by simp [U, hxy], hnS⟩
          rw [hM, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> contradiction
        -- Either e1 and e2 share a vertex (delete it -> K4), or they are disjoint (-> K_{2,2,1})
        by_cases hsh : e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2
        · left
          obtain ⟨drop, hd1, hd2⟩ : ∃ drop : Fin 5, (e1.1 = drop ∨ e1.2 = drop) ∧ (e2.1 = drop ∨ e2.2 = drop) := by
            rcases hsh with h | h | h | h
            · exact ⟨e1.1, Or.inl rfl, Or.inl h.symm⟩
            · exact ⟨e1.1, Or.inl rfl, Or.inr h.symm⟩
            · exact ⟨e1.2, Or.inr rfl, Or.inl h.symm⟩
            · exact ⟨e1.2, Or.inr rfl, Or.inr h.symm⟩
          have hok : ∀ x y : Fin 5, x ≠ drop → y ≠ drop → x < y → (x, y) ∈ S := by
            intro x y hx hy hxy
            apply hmem_S x y hxy
            · intro h; rw [← h] at hd1; rcases hd1 with h' | h' <;> [exact hx h'; exact hy h']
            · intro h; rw [← h] at hd2; rcases hd2 with h' | h' <;> [exact hx h'; exact hy h']
          let f : Fin 4 → Fin 5 := Fin.succAbove drop
          refine ⟨f, Fin.succAbove_right_injective, fun a b hab => ?_⟩
          by_cases hlt : f a < f b
          · rw [if_pos hlt]; exact hok _ _ (Fin.succAbove_ne drop a) (Fin.succAbove_ne drop b) hlt
          · rw [if_neg hlt]; exact hok _ _ (Fin.succAbove_ne drop b) (Fin.succAbove_ne drop a)
              (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.succAbove_right_injective h.symm)))
        · right
          push Not at hsh
          have he1U : e1 ∈ U := (Finset.mem_sdiff.mp (by rw [hM]; simp)).1
          have he2U : e2 ∈ U := (Finset.mem_sdiff.mp (by rw [hM]; simp)).1
          have he1lt : e1.1 < e1.2 := (Finset.mem_filter.mp he1U).2
          have he2lt : e2.1 < e2.2 := (Finset.mem_filter.mp he2U).2
          let s4 : Finset (Fin 5) := {e1.1, e1.2, e2.1, e2.2}
          have hs4card : s4.card = 4 := by
            dsimp [s4]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [he2lt.ne]
            · simp [hsh.2.2.1, hsh.2.2.2]
            · simp [he1lt.ne, hsh.1, hsh.2.1]
          have hrem : ∃ v0 : Fin 5, v0 ∉ s4 := by
            by_contra hall
            push Not at hall
            have : s4 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            rw [this, Finset.card_univ, Fintype.card_fin] at hs4card
            omega
          obtain ⟨v0, hv0⟩ := hrem
          simp only [s4, Finset.mem_insert, Finset.mem_singleton, not_or] at hv0
          obtain ⟨hv01, hv02, hv03, hv04⟩ := hv0
          have hpair : ∀ x y : Fin 5, x ≠ y →
              ¬ ((x = e1.1 ∧ y = e1.2) ∨ (x = e1.2 ∧ y = e1.1)) →
              ¬ ((x = e2.1 ∧ y = e2.2) ∨ (x = e2.2 ∧ y = e2.1)) →
              (if x < y then (x, y) else (y, x)) ∈ S := by
            intro x y hxy hne1 hne2
            by_cases hlt : x < y
            · rw [if_pos hlt]
              exact hmem_S x y hlt (fun h => hne1 (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
                (fun h => hne2 (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
            · rw [if_neg hlt]
              exact hmem_S y x (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
                (fun h => hne1 (Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩))
                (fun h => hne2 (Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩))
          refine ⟨v0, e1.1, e2.1, e1.2, e2.2, he1lt.ne, he2lt.ne, hv01, hv03, hv02, hv04,
            hsh.1, hsh.2.2.1.symm, hsh.2.2.2, hsh.2.1.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hpair _ _ hv01 (by tauto) (by tauto)
          · exact hpair _ _ hv03 (by tauto) (by tauto)
          · exact hpair _ _ hv02 (by tauto) (by tauto)
          · exact hpair _ _ hv04 (by tauto) (by tauto)
          · exact hpair _ _ hsh.1 (by tauto) (by tauto)
          · exact hpair _ _ hsh.2.2.1.symm (by tauto) (by tauto)
          · exact hpair _ _ hsh.2.2.2 (by tauto) (by tauto)
          · exact hpair _ _ hsh.2.1.symm (by tauto) (by tauto)
  rcases hgood with ⟨f, hfinj, hf⟩ | ⟨v0, v1, v2, v3, v4, h13, h24, h01, h02, h03, h04,
    h12, h23, h34, h41, e01, e02, e03, e04, e12, e23, e34, e41⟩
  · exact no_K4 hd (fun i => centers (f i)) fun i j hij =>
      hedge _ _ (hfinj.ne hij) (hf i j hij)
  · exact no_K221 hd (centers v0) (centers v1) (centers v2) (centers v3) (centers v4)
      (hmin v1 v3 h13) (hmin v2 v4 h24)
      (hedge _ _ h01 e01) (hedge _ _ h02 e02) (hedge _ _ h03 e03) (hedge _ _ h04 e04)
      (hedge _ _ h12 e12) (hedge _ _ h23 e23) (hedge _ _ h34 e34) (hedge _ _ h41 e41)

/-- Triangle-square band with n >= 6 and 5 * alpha_3(d) + alpha_4(d) > 2 * pi
(strictly below dbar(6), where a vertex cannot have five triangles and a square). -/
def H1 : Prop :=
  ∀ d : ℝ, 76217 / 100000 ≤ d → d ≤ 76218 / 100000 →
    2 * Real.pi <
      5 * Real.arccos (Real.cosh d / (1 + Real.cosh d)) +
      2 * Real.arcsin (Real.sqrt 2 / (2 * Real.cosh (d / 2))) →
    ∀ n : ℕ, 6 ≤ n → maxContacts d n ≤ n ∨
    ∃ b F Q B : ℕ,
      (maxContacts d n : ℝ) ≤ 3 * n - 3 - b - F ∧
      (n : ℝ) - b + B ≤ 4 * F ∧ (n : ℝ) - b ≤ 3 * F + Q ∧
      2345 * (2 * (n : ℝ) - 2 - b) + 612 * Q ≤ 7445 * (b : ℝ) - 138 * ((b : ℝ) - B)

/-- Triangle-square band with n >= 6 and 5 * alpha_3(d) + alpha_4(d) <= 2 * pi
(at or above dbar(6), where a (3^5, 4) vertex is locally admissible). -/
def H2 : Prop :=
  ∀ d : ℝ, 76217 / 100000 ≤ d → d ≤ 76218 / 100000 →
    5 * Real.arccos (Real.cosh d / (1 + Real.cosh d)) +
      2 * Real.arcsin (Real.sqrt 2 / (2 * Real.cosh (d / 2))) ≤ 2 * Real.pi →
    ∀ n : ℕ, 6 ≤ n → maxContacts d n ≤ n ∨
    ∃ b F Q B : ℕ,
      (maxContacts d n : ℝ) ≤ 3 * n - 3 - b - F ∧
      (n : ℝ) - b + B ≤ 4 * F ∧ (n : ℝ) - b ≤ 3 * F + Q ∧
      2345 * (2 * (n : ℝ) - 2 - b) + 612 * Q ≤ 7445 * (b : ℝ) - 138 * ((b : ℝ) - B)

theorem main : H1 → H2 → OMA.R_arxiv_2512_24832_R1.H3 := by
  intro h1 h2 d hd1 hd2 n hn
  have hd : 0 < d := by linarith
  by_cases hle3 : n ≤ 3
  · left
    have h := maxContacts_le_pairs d n
    interval_cases n <;> omega
  · by_cases h4 : n = 4
    · right
      subst h4
      have h := maxContacts_four_le hd
      refine ⟨4, 0, 0, 0, ?_, ?_, ?_, ?_⟩
      · have : (maxContacts d 4 : ℝ) ≤ 5 := by exact_mod_cast h
        norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
    · by_cases h5 : n = 5
      · right
        subst h5
        have h := maxContacts_five_le hd
        refine ⟨5, 0, 0, 0, ?_, ?_, ?_, ?_⟩
        · have : (maxContacts d 5 : ℝ) ≤ 7 := by exact_mod_cast h
          norm_num; linarith
        · norm_num
        · norm_num
        · norm_num
      · have hge6 : 6 ≤ n := by omega
        by_cases hsum :
            2 * Real.pi <
              5 * Real.arccos (Real.cosh d / (1 + Real.cosh d)) +
              2 * Real.arcsin (Real.sqrt 2 / (2 * Real.cosh (d / 2)))
        · exact h1 d hd1 hd2 hsum n hge6
        · exact h2 d hd1 hd2 (le_of_not_gt hsum) n hge6

end OMA.R_arxiv_2512_24832_R1_H3_R1
