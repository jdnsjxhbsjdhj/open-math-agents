import OMAStatements.S_mo_461473

/-!
# Disproof of MathOverflow 461473: No universal constant for von Neumann's inequality with 3 commuting contractions

We prove the negation of `OMA.S_mo_461473.main` by showing that even for `n = 3`,
there is no constant `C ≥ 1` such that `‖evalOperators T p‖ ≤ C * sup_{z ∈ D³} ‖p.eval z‖`
for all commuting triples of contractions `T = (T₀, T₁, T₂)` on a complex Hilbert space `H`
and all `p ∈ ℂ[z₀, z₁, z₂]`.

Proof adapted from:
Samya Kumar Ray, "Von Neumann Inequality Cannot Hold Up to a Universal Constant for
Commuting Triples", arXiv:2612.33651v1 [math.FA] (20 Dec 2026).

Overview for any integer `m ≥ 2`:
1. Index `m³` exponents `ν s ∈ {0, ..., L}³` (with `L = 2 * 4^(m³ - 1) + 1`) via three
   bijections `rIdx m j : (Fin m)³ ≃ Fin (m³)`, `ν_s,j = 2 * 4^(rIdx m j s) + 1`.
2. Iterate a weighted Rudin-Shapiro recursion (`ρ = √(1 - 1/m)`, `σ = 1/√m`) three times
   to construct a polynomial `P_m ∈ ℂ[z₀, z₁, z₂]` with `‖P_m‖_{∞, D³} ≤ 1`,
   `supp P_m ⊆ {0, ..., L}³`, and `[z^{ν_s}] P_m = (σ ρ^{m-1})³` for all `s`.
3. Define a threshold function `φ_s : [0, ν_s] → {0, 1}` and mark edges where `φ_s` jumps;
   every increasing path in `{0, ..., L}³` contains at most `6m` marked edges.
4. Set `d = 1/(12m)`, `w(p) = 1 - d * ℓ(p) ∈ [1/2, 1]`, build a truncated commuting weighted
   multishift `A = (A₀, A₁, A₂)` and Foguel-type block operators
   `T_j = V diag(A_j, A_j*) V⁻¹` on `H ⊕ H = ℂ^Λ ⊕ ℂ^Λ`.
5. Each `T_j` is a contraction (each row and column of `B_j = G A_j - A_j* G` has at most one
   nonzero entry, reducing contractivity to `2 × 2` blocks), `T` commutes, and
   `⟨P_m(T)(δ₀, 0), (0, δ₀)⟩ = (√m / 12) (1 - 1/m)^(3(m-1)/2) ≥ √m / (12 e^(3/2))`.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace OMA.Mo461473

open scoped Classical

/-! ## Section 1: Exponents (Ray §3) -/

abbrev Tri (m : ℕ) := Fin m × Fin m × Fin m
abbrev Exp3 := Fin 3 → ℤ
abbrev Vec3 := Fin 3 → ℕ

def rIdx (m : ℕ) (j : Fin 3) (s : Tri m) : ℕ :=
  match j with
  | ⟨0, _⟩ => m ^ 2 * s.1.1 + m * s.2.1.1 + s.2.2.1
  | ⟨1, _⟩ => m ^ 2 * s.1.1 + m * (m - 1 - s.2.1.1) + (m - 1 - s.2.2.1)
  | ⟨2, _⟩ => m ^ 2 * (m - 1 - s.1.1) + m * s.2.1.1 + (m - 1 - s.2.2.1)

private lemma rIdx0_lt {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    m ^ 2 * a + m * b + c < m ^ 3 := by
  have h1 : m * b + c < m ^ 2 := by nlinarith
  nlinarith

lemma rIdx_lt {m : ℕ} (j : Fin 3) (s : Tri m) : rIdx m j s < m ^ 3 := by
  rcases s with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  fin_cases j
  · exact rIdx0_lt ha hb hc
  · exact rIdx0_lt ha (by omega) (by omega)
  · exact rIdx0_lt (by omega) hb (by omega)

private lemma rIdx0_inj {m a b c a' b' c' : ℕ}
    (hb : b < m) (hc : c < m) (hb' : b' < m) (hc' : c' < m)
    (h : m ^ 2 * a + m * b + c = m ^ 2 * a' + m * b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hm : 0 < m := by omega
  have hcc : c = c' := by
    have hm1 : (m ^ 2 * a + m * b + c) % m = c := by
      have : m ^ 2 * a + m * b + c = m * (m * a + b) + c := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hm2 : (m ^ 2 * a' + m * b' + c') % m = c' := by
      have : m ^ 2 * a' + m * b' + c' = m * (m * a' + b') + c' := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
    exact hm1.symm.trans (by rw [h]; exact hm2)
  subst hcc
  have h2 : m * a + b = m * a' + b' :=
    Nat.eq_of_mul_eq_mul_left hm (by nlinarith)
  have hbb : b = b' := by
    have hm1 : (m * a + b) % m = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hm2 : (m * a' + b') % m = b' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
    exact hm1.symm.trans (by rw [h2]; exact hm2)
  subst hbb
  exact ⟨Nat.eq_of_mul_eq_mul_left hm (by omega), rfl, rfl⟩

lemma rIdx_injective {m : ℕ} (j : Fin 3) : Function.Injective (rIdx m j) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ h
  fin_cases j
  · obtain ⟨rfl, rfl, rfl⟩ := rIdx0_inj hb hc hb' hc' h; rfl
  · obtain ⟨h1, h2, h3⟩ := rIdx0_inj (by omega) (by omega) (by omega) (by omega) h
    dsimp only at h1 h2 h3
    have haa : a = a' := h1
    have hbb : b = b' := by omega
    have hcc : c = c' := by omega
    subst haa; subst hbb; subst hcc; rfl
  · obtain ⟨h1, h2, h3⟩ := rIdx0_inj hb (by omega) hb' (by omega) h
    dsimp only at h1 h2 h3
    have haa : a = a' := by omega
    have hbb : b = b' := h2
    have hcc : c = c' := by omega
    subst haa; subst hbb; subst hcc; rfl

def hExp (m : ℕ) (j : Fin 3) (s : Tri m) : ℕ := 4 ^ rIdx m j s

lemma hExp_injective {m : ℕ} (j : Fin 3) : Function.Injective (hExp m j) := by
  intro s t h
  exact rIdx_injective j (Nat.pow_right_injective (by norm_num : 1 < 4) h)

def gFun (k : ℕ) : ℕ := 2 * 4 ^ k + 1

lemma gFun_strictMono : StrictMono gFun := by
  intro a b h
  unfold gFun
  have : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by norm_num) h
  omega

def nu (m : ℕ) (s : Tri m) (j : Fin 3) : ℕ := gFun (rIdx m j s)

def nuZ (m : ℕ) (s : Tri m) : Exp3 := fun j => (nu m s j : ℤ)

lemma nu_eq_two_mul_hExp (m : ℕ) (s : Tri m) (j : Fin 3) :
    nu m s j = 2 * hExp m j s + 1 := rfl

lemma nu_injective (m : ℕ) : Function.Injective (nu m) := by
  intro s t h
  exact rIdx_injective 0 (gFun_strictMono.injective (congrFun h 0))

lemma nuZ_injective (m : ℕ) : Function.Injective (nuZ m) := by
  intro s t h
  apply nu_injective m
  funext j
  exact Int.ofNat.inj (congrFun h j)

def boxL (m : ℕ) : ℕ := 2 * 4 ^ (m ^ 3 - 1) + 1

lemma nu_le_boxL {m : ℕ} (s : Tri m) (j : Fin 3) : nu m s j ≤ boxL m := by
  have hle : rIdx m j s ≤ m ^ 3 - 1 := Nat.le_sub_one_of_lt (rIdx_lt j s)
  exact gFun_strictMono.monotone hle

/-- Ray Lemma 4. -/
lemma rIdx_both_strictMono_le {m t : ℕ} (j k : Fin 3) (hjk : j ≠ k)
    (s : Fin t → Tri m)
    (hj : StrictMono (fun i => rIdx m j (s i)))
    (hk : StrictMono (fun i => rIdx m k (s i))) : t ≤ m := by
  have hsum : StrictMono (fun i => rIdx m j (s i) + rIdx m k (s i)) :=
    fun a b h => Nat.add_lt_add (hj h) (hk h)
  by_cases hm0 : m = 0
  · subst hm0
    by_cases ht : t = 0
    · omega
    · exact Fin.elim0 (s ⟨0, Nat.pos_of_ne_zero ht⟩).1
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have card_of : ∀ f : Fin t → Fin m, Function.Injective f → t ≤ m := fun f hf => by
    simpa using Fintype.card_le_of_injective f hf
  have eq12 : ∀ u : Tri m, rIdx m 0 u + rIdx m 1 u = 2 * m ^ 2 * u.1.1 + (m ^ 2 - 1) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    dsimp [rIdx]
    zify [show 1 ≤ m by omega, show b ≤ m - 1 by omega, show c ≤ m - 1 by omega,
          show 1 ≤ m ^ 2 by nlinarith]; ring
  have eq13 : ∀ u : Tri m, rIdx m 0 u + rIdx m 2 u = 2 * m * u.2.1.1 + (m ^ 2 + 1) * (m - 1) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    dsimp [rIdx]
    zify [show 1 ≤ m by omega, show a ≤ m - 1 by omega, show c ≤ m - 1 by omega]; ring
  have eq23 : ∀ u : Tri m,
      rIdx m 1 u + rIdx m 2 u = 2 * (m - 1 - u.2.2.1) + (m ^ 2 + m) * (m - 1) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    dsimp [rIdx]
    zify [show 1 ≤ m by omega, show a ≤ m - 1 by omega, show b ≤ m - 1 by omega,
          show c ≤ m - 1 by omega]; ring
  have hgen : ∀ (f : Tri m → Fin m) (P : ℕ → ℕ),
      (∀ u, rIdx m j u + rIdx m k u = P (f u).1) → t ≤ m := by
    intro f P heq
    refine card_of (fun i => f (s i)) ?_
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht := hsum hlt; dsimp only at ht hab
      rw [heq (s a), heq (s b), hab] at ht; exact lt_irrefl _ ht
    · have ht := hsum hgt; dsimp only at ht hab
      rw [heq (s b), heq (s a), hab] at ht; exact lt_irrefl _ ht
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact hgen (fun u => u.1) (fun x => 2 * m ^ 2 * x + (m ^ 2 - 1)) eq12
  · exact hgen (fun u => u.2.1) (fun x => 2 * m * x + (m ^ 2 + 1) * (m - 1)) eq13
  · exact hgen (fun u => u.1) (fun x => 2 * m ^ 2 * x + (m ^ 2 - 1))
      fun u => by rw [Nat.add_comm]; exact eq12 u
  · exact absurd rfl hjk
  · exact hgen (fun u => u.2.2) (fun x => 2 * (m - 1 - x) + (m ^ 2 + m) * (m - 1)) eq23
  · exact hgen (fun u => u.2.1) (fun x => 2 * m * x + (m ^ 2 + 1) * (m - 1))
      fun u => by rw [Nat.add_comm]; exact eq13 u
  · exact hgen (fun u => u.2.2) (fun x => 2 * (m - 1 - x) + (m ^ 2 + m) * (m - 1))
      fun u => by rw [Nat.add_comm]; exact eq23 u
  · exact absurd rfl hjk

/-- Ray Lemma 3 in pairwise form. -/
lemma rIdx_mono_c {m : ℕ} (a b : Fin m) {c1 c2 : Fin m} (hc : c1 < c2) :
    rIdx m 0 (a, b, c1) < rIdx m 0 (a, b, c2) ∧
    rIdx m 1 (a, b, c2) < rIdx m 1 (a, b, c1) ∧
    rIdx m 2 (a, b, c2) < rIdx m 2 (a, b, c1) := by
  dsimp [rIdx]; refine ⟨by omega, by omega, by omega⟩

lemma rIdx_mono_b {m : ℕ} (a : Fin m) {b1 b2 : Fin m} (hb : b1 < b2) (c1 c2 : Fin m) :
    rIdx m 0 (a, b1, c1) < rIdx m 0 (a, b2, c2) ∧
    rIdx m 1 (a, b2, c2) < rIdx m 1 (a, b1, c1) ∧
    rIdx m 2 (a, b1, c1) < rIdx m 2 (a, b2, c2) := by
  dsimp [rIdx]
  have hc1 := c1.isLt; have hc2 := c2.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  have hblt : b1.1 + 1 ≤ b2.1 := hb
  have h1 : m * b1.1 + c1.1 < m * b2.1 + c2.1 := by nlinarith
  have h2 : m * (m - 1 - b2.1) + (m - 1 - c2.1) < m * (m - 1 - b1.1) + (m - 1 - c1.1) := by
    have hlt' : (m - 1 - b2.1) + 1 ≤ m - 1 - b1.1 := by omega
    have hclt' : m - 1 - c2.1 < m := by omega
    nlinarith
  have h3 : m * b1.1 + (m - 1 - c1.1) < m * b2.1 + (m - 1 - c2.1) := by
    have hclt' : m - 1 - c1.1 < m := by omega
    nlinarith
  exact ⟨by omega, by omega, by omega⟩

lemma rIdx_mono_a {m : ℕ} {a1 a2 : Fin m} (ha : a1 < a2) (b1 b2 c1 c2 : Fin m) :
    rIdx m 0 (a1, b1, c1) < rIdx m 0 (a2, b2, c2) ∧
    rIdx m 1 (a1, b1, c1) < rIdx m 1 (a2, b2, c2) ∧
    rIdx m 2 (a2, b2, c2) < rIdx m 2 (a1, b1, c1) := by
  dsimp [rIdx]
  have hb1 := b1.isLt; have hc1 := c1.isLt; have hb2 := b2.isLt; have hc2 := c2.isLt
  have ha1 := a1.isLt; have ha2 := a2.isLt
  have halt : a1.1 + 1 ≤ a2.1 := ha
  have hlt1 : m * b1.1 + c1.1 < m ^ 2 := by nlinarith
  have hlt2 : m * (m - 1 - b1.1) + (m - 1 - c1.1) < m ^ 2 := by
    have : m - 1 - b1.1 < m := by omega
    have : m - 1 - c1.1 < m := by omega
    nlinarith
  have hlt3 : m * b2.1 + (m - 1 - c2.1) < m ^ 2 := by
    have : m - 1 - c2.1 < m := by omega
    nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hlt' : (m - 1 - a2.1) + 1 ≤ m - 1 - a1.1 := by omega
  nlinarith

/-- Ray Lemma 9: signed sums of `nu_t, 0` with digits in `{-1, 0, 1}` are injective. -/
private lemma uPow_sum_bound (q : ℕ) :
    2 * ∑ i ∈ Finset.range q, (2 * 4 ^ i + 1 : ℕ) < 2 * 4 ^ q + 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h4 : 4 ^ (q + 1) = 4 * 4 ^ q := by ring
    have h1 : 1 ≤ 4 ^ q := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma signed_nu0_injective {m : ℕ} (e₁ e₂ : Tri m → ℤ)
    (h1 : ∀ s, e₁ s = -1 ∨ e₁ s = 0 ∨ e₁ s = 1)
    (h2 : ∀ s, e₂ s = -1 ∨ e₂ s = 0 ∨ e₂ s = 1)
    (heq : ∑ s : Tri m, e₁ s * (nu m s 0 : ℤ) = ∑ s : Tri m, e₂ s * (nu m s 0 : ℤ)) :
    e₁ = e₂ := by
  by_contra hne
  let D : Finset (Tri m) := Finset.univ.filter fun s => e₁ s ≠ e₂ s
  have hDne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne; funext s; by_contra hs
    have : s ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    simp [h] at this
  let S : Finset ℕ := D.image (rIdx m 0)
  let qmax := S.max' (hDne.image _)
  obtain ⟨smax, hsmax_D, hsmax_r⟩ := Finset.mem_image.mp (Finset.max'_mem S (hDne.image _))
  have hsmax_ne : e₁ smax ≠ e₂ smax := (Finset.mem_filter.mp hsmax_D).2
  have hdiff_zero : ∑ s : Tri m, (e₁ s - e₂ s) * (nu m s 0 : ℤ) = 0 := by
    have : ∑ s : Tri m, (e₁ s - e₂ s) * (nu m s 0 : ℤ) =
        ∑ s : Tri m, e₁ s * (nu m s 0 : ℤ) - ∑ s : Tri m, e₂ s * (nu m s 0 : ℤ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hsplit : (e₁ smax - e₂ smax) * (nu m smax 0 : ℤ) +
      ∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ) = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun s => (e₁ s - e₂ s) * (nu m s 0 : ℤ))
      (Finset.mem_univ smax)
    linarith
  have hge : (nu m smax 0 : ℤ) ≤ |(e₁ smax - e₂ smax) * (nu m smax 0 : ℤ)| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have : 1 ≤ |e₁ smax - e₂ smax| := Int.one_le_abs (sub_ne_zero.mpr hsmax_ne)
    nlinarith
  have hlt_bound : |∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ)| <
      (nu m smax 0 : ℤ) := by
    have h1' : |∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ)| ≤
        ∑ s ∈ (D.erase smax), 2 * (nu m s 0 : ℤ) := by
      calc |∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ)|
          ≤ ∑ s ∈ Finset.univ.erase smax, |(e₁ s - e₂ s) * (nu m s 0 : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s ∈ D.erase smax, |(e₁ s - e₂ s) * (nu m s 0 : ℤ)| := by
            symm; refine Finset.sum_subset (fun x hx => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩) ?_
            intro x hx hxd
            have hxne : x ≠ smax := (Finset.mem_erase.mp hx).1
            have : e₁ x = e₂ x := by
              by_contra h'
              exact hxd (Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩)
            simp [this]
        _ ≤ ∑ s ∈ D.erase smax, 2 * (nu m s 0 : ℤ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            have hle2 : |e₁ s - e₂ s| ≤ 2 := by
              rcases h1 s with ha | ha | ha <;> rcases h2 s with hb | hb | hb <;> simp [ha, hb]
            nlinarith
    have h2' : ∑ s ∈ D.erase smax, 2 * (nu m s 0 : ℤ) ≤
        2 * ∑ i ∈ Finset.range qmax, (2 * 4 ^ i + 1 : ℤ) := by
      rw [← Finset.mul_sum, mul_le_mul_iff_right₀ (by norm_num : (0 : ℤ) < 2)]
      calc ∑ s ∈ D.erase smax, (nu m s 0 : ℤ)
          = ∑ i ∈ (D.erase smax).image (rIdx m 0), (2 * 4 ^ i + 1 : ℤ) := by
            rw [Finset.sum_image (fun a _ b _ h => rIdx_injective 0 h)]
            refine Finset.sum_congr rfl fun s _ => by simp [nu, gFun]
        _ ≤ ∑ i ∈ Finset.range qmax, (2 * 4 ^ i + 1 : ℤ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro i hi
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
            have hsne : s ≠ smax := (Finset.mem_erase.mp hs).1
            have hsD : s ∈ D := (Finset.mem_erase.mp hs).2
            have hle : rIdx m 0 s ≤ qmax := Finset.le_max' S _ (Finset.mem_image_of_mem _ hsD)
            have hrne : rIdx m 0 s ≠ qmax := fun he =>
              hsne (rIdx_injective 0 (he.trans hsmax_r.symm))
            exact Finset.mem_range.mpr (lt_of_le_of_ne hle hrne)
    have h3' : 2 * ∑ i ∈ Finset.range qmax, (2 * 4 ^ i + 1 : ℤ) < (nu m smax 0 : ℤ) := by
      have hb := uPow_sum_bound qmax
      have : (nu m smax 0 : ℤ) = (2 * 4 ^ qmax + 1 : ℤ) := by
        simp only [nu, gFun, hsmax_r, qmax]; push_cast; rfl
      rw [this]; exact_mod_cast hb
    linarith
  have habs_eq : |(e₁ smax - e₂ smax) * (nu m smax 0 : ℤ)| =
      |∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ)| := by
    have : (e₁ smax - e₂ smax) * (nu m smax 0 : ℤ) =
        -(∑ s ∈ Finset.univ.erase smax, (e₁ s - e₂ s) * (nu m s 0 : ℤ)) := by linarith
    rw [this, abs_neg]
  linarith

/-! ## Section 2: Alternating Sums (Ray Lemma 1) -/

def altList : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: rest => x - y + altList rest

lemma altList_neg : ∀ l : List ℤ, altList (l.map Neg.neg) = -altList l
  | [] => by simp [altList]
  | [x] => by simp [altList]
  | x :: y :: rest => by simp only [List.map_cons, altList, altList_neg rest]; ring

lemma altList_bounds_inc : ∀ (l : List ℤ), Odd l.length → l.Pairwise (· ≤ ·) →
    ∀ a b : ℤ, (∀ x ∈ l, a ≤ x ∧ x ≤ b) → a ≤ altList l ∧ altList l ≤ b
  | [], hodd, _, _, _, _ => by simp at hodd
  | [x], _, _, a, b, hb => hb x (by simp)
  | [_, _], hodd, _, _, _, _ => by simp at hodd; rcases hodd with ⟨k, hk⟩; omega
  | x :: y :: z :: rest, hodd, hpw, a, b, hb => by
    have hodd' : Odd (z :: rest).length := by
      simp only [List.length_cons] at hodd ⊢
      rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hpw1 := List.pairwise_cons.mp hpw
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hxy : x ≤ y := hpw1.1 y (by simp)
    have hyz : y ≤ z := hpw2.1 z (by simp)
    have hx : a ≤ x ∧ x ≤ b := hb x (by simp)
    have hrest_bd : ∀ w ∈ z :: rest, y ≤ w ∧ w ≤ b := by
      intro w hw
      refine ⟨?_, (hb w (by simp [hw])).2⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hwr
      · exact hyz
      · exact hpw2.1 w (by simp [hwr])
    have ⟨hlo, hhi⟩ := altList_bounds_inc (z :: rest) hodd' hpw2.2 y b hrest_bd
    simp only [altList]
    exact ⟨by omega, by omega⟩

lemma altList_bounds_dec (l : List ℤ) (hodd : Odd l.length) (hpw : l.Pairwise (· ≥ ·))
    (a b : ℤ) (hb : ∀ x ∈ l, a ≤ x ∧ x ≤ b) : a ≤ altList l ∧ altList l ≤ b := by
  have hpw' : (l.map Neg.neg).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hpw.imp fun h => by omega)
  have hodd' : Odd (l.map Neg.neg).length := by simpa using hodd
  have hb' : ∀ x ∈ l.map Neg.neg, -b ≤ x ∧ x ≤ -a := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; have := hb y hy; omega
  have h := altList_bounds_inc (l.map Neg.neg) hodd' hpw' (-b) (-a) hb'
  rw [altList_neg] at h; omega

def altEval : List (Option Exp3) → Bool → Exp3
  | [], _ => 0
  | none :: xs, s => altEval xs s
  | some α :: xs, true => α + altEval xs false
  | some α :: xs, false => -α + altEval xs true

def countSome : List (Option Exp3) → ℕ
  | [] => 0
  | none :: xs => countSome xs
  | some _ :: xs => countSome xs + 1

lemma altEval_coord_true (xs : List (Option Exp3)) (j : Fin 3) :
    altEval xs true j = altList ((xs.filterMap id).map fun α => α j) := by
  have htail : ∀ (r : List ℤ) (x : ℤ), altList (x :: r) = x - altList r := by
    intro r; induction r with
    | nil => intro x; simp [altList]
    | cons y r' ihr => intro x; simp only [altList, ihr y]; ring
  have aux : ∀ (l : List (Option Exp3)),
      altEval l true j = altList ((l.filterMap id).map fun α => α j) ∧
      altEval l false j = -altList ((l.filterMap id).map fun α => α j) := by
    intro l; induction l with
    | nil => simp [altEval, altList]
    | cons o rest ih =>
      cases o with
      | none => simpa [altEval] using ih
      | some α =>
        constructor
        · rw [show List.filterMap id (some α :: rest) = α :: List.filterMap id rest from rfl,
              List.map_cons, htail]
          simp only [altEval, Pi.add_apply]; linarith [ih.2]
        · rw [show List.filterMap id (some α :: rest) = α :: List.filterMap id rest from rfl,
              List.map_cons, htail]
          simp only [altEval, Pi.add_apply, Pi.neg_apply]; linarith [ih.1]
  exact (aux xs).1

lemma countSome_eq_length_filterMap : ∀ xs : List (Option Exp3),
    countSome xs = (xs.filterMap id).length
  | [] => rfl
  | none :: xs => by simpa [countSome] using countSome_eq_length_filterMap xs
  | some _ :: xs => by simp [countSome, countSome_eq_length_filterMap xs]

lemma altEval_bounds_of_mono {xs : List (Option Exp3)} {j : Fin 3} {a b : ℤ}
    (hodd : Odd (countSome xs))
    (hmem : ∀ α ∈ xs.filterMap id, a ≤ α j ∧ α j ≤ b)
    (hmono : ((xs.filterMap id).map fun α => α j).Pairwise (· ≤ ·) ∨
             ((xs.filterMap id).map fun α => α j).Pairwise (· ≥ ·)) :
    a ≤ altEval xs true j ∧ altEval xs true j ≤ b := by
  rw [altEval_coord_true]
  have hlen : Odd ((xs.filterMap id).map fun α => α j).length := by
    rw [List.length_map, ← countSome_eq_length_filterMap]; exact hodd
  have hbd : ∀ x ∈ (xs.filterMap id).map (fun α => α j), a ≤ x ∧ x ≤ b := by
    intro x hx; obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx; exact hmem α hα
  rcases hmono with hinc | hdec
  · exact altList_bounds_inc _ hlen hinc a b hbd
  · exact altList_bounds_dec _ hlen hdec a b hbd

/-! ## Section 3: Laurent Polynomials & Weighted Rudin-Shapiro (Ray §4) -/

abbrev LP := Exp3 →₀ ℂ

def lpOne : LP := Finsupp.single 0 1
def lpMon (α : Exp3) : LP := Finsupp.single α 1
def mulLP (f g : LP) : LP :=
  f.sum fun a ca => g.sum fun b cb => Finsupp.single (a + b) (ca * cb)

def conjLP (f : LP) : LP :=
  Finsupp.mapDomain Neg.neg (f.mapRange star (star_zero _))

lemma mulLP_one_right (f : LP) : mulLP f lpOne = f := by
  unfold mulLP lpOne
  have : ∀ a ca, (Finsupp.single (0 : Exp3) (1 : ℂ)).sum
      (fun b cb => Finsupp.single (a + b) (ca * cb)) = Finsupp.single a ca := fun a ca => by
    rw [Finsupp.sum_single_index (by simp)]; simp
  simp_rw [this]
  exact Finsupp.sum_single f

lemma mulLP_add_right (f g h : LP) : mulLP f (g + h) = mulLP f g + mulLP f h := by
  unfold mulLP
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])

lemma mulLP_smul_right (f : LP) (c : ℂ) (g : LP) : mulLP f (c • g) = c • mulLP f g := by
  unfold mulLP
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [smul_eq_mul, Finsupp.smul_single, smul_eq_mul, mul_left_comm]

lemma mem_support_conjLP {f : LP} {α : Exp3} :
    α ∈ (conjLP f).support ↔ -α ∈ f.support := by
  unfold conjLP
  constructor
  · intro h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    simpa using (Finsupp.support_mapRange hβ)
  · intro h
    have h1 : (Finsupp.mapDomain Neg.neg (f.mapRange star (star_zero _))) α = star (f (-α)) := by
      have := Finsupp.mapDomain_apply neg_injective (f.mapRange star (star_zero _)) (-α)
      simpa using this
    exact Finsupp.mem_support_iff.mpr (by
      rw [h1]; exact star_ne_zero.mpr (Finsupp.mem_support_iff.mp h))

def evalT (z : Fin 3 → ℂ) (f : LP) : ℂ :=
  f.sum fun α c => c * ∏ i : Fin 3, z i ^ α i

lemma evalT_zero (z : Fin 3 → ℂ) : evalT z 0 = 0 := by simp [evalT]

lemma evalT_single (z : Fin 3 → ℂ) (α : Exp3) (c : ℂ) :
    evalT z (Finsupp.single α c) = c * ∏ i : Fin 3, z i ^ α i := by
  rw [evalT, Finsupp.sum_single_index (by simp)]

lemma evalT_one (z : Fin 3 → ℂ) : evalT z lpOne = 1 := by
  unfold lpOne; rw [evalT_single]; simp

lemma evalT_add (z : Fin 3 → ℂ) (f g : LP) : evalT z (f + g) = evalT z f + evalT z g := by
  unfold evalT; exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma evalT_sub (z : Fin 3 → ℂ) (f g : LP) : evalT z (f - g) = evalT z f - evalT z g := by
  have hneg : evalT z (-g) = -evalT z g := by
    unfold evalT; rw [Finsupp.sum_neg_index (fun _ => by simp)]
    simp [Finsupp.sum, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, evalT_add, hneg, sub_eq_add_neg]

lemma evalT_smul (z : Fin 3 → ℂ) (a : ℂ) (f : LP) : evalT z (a • f) = a * evalT z f := by
  unfold evalT
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by simp [smul_eq_mul]; ring

lemma evalT_mulLP {z : Fin 3 → ℂ} (hz : ∀ i, z i ≠ 0) (f g : LP) :
    evalT z (mulLP f g) = evalT z f * evalT z g := by
  have hchar : ∀ a b : Exp3,
      (∏ i : Fin 3, z i ^ (a + b) i) = (∏ i : Fin 3, z i ^ a i) * ∏ i : Fin 3, z i ^ b i := by
    intro a b; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => zpow_add₀ (hz i) (a i) (b i)
  unfold evalT mulLP
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rw [Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by simp), hchar a b]; ring

lemma evalT_conjLP {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (f : LP) :
    evalT z (conjLP f) = star (evalT z f) := by
  unfold evalT conjLP
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  change (∑ α ∈ f.support, star (f α) * ∏ i : Fin 3, z i ^ (-α) i) =
    star (∑ α ∈ f.support, f α * ∏ i : Fin 3, z i ^ α i)
  rw [star_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Complex.star_def, map_mul, map_prod]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hstar : star (z i) = (z i)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; norm_num)
  rw [Pi.neg_apply, zpow_neg, map_zpow₀]
  have hst' : (starRingEnd ℂ) (z i) = (z i)⁻¹ := by rw [← Complex.star_def]; exact hstar
  rw [hst', inv_zpow]

/-- Weighted Rudin-Shapiro pair recursion. -/
def rsPair (ρ σ : ℝ) : List LP → LP × LP
  | [] => (0, lpOne)
  | f :: fs =>
    let uv := rsPair ρ σ fs
    ((ρ : ℂ) • uv.1 + (σ : ℂ) • mulLP f uv.2,
     (ρ : ℂ) • uv.2 - (σ : ℂ) • mulLP (conjLP f) uv.1)

lemma rsPair_norm_sq {ρ σ : ℝ} (hρσ : ρ ^ 2 + σ ^ 2 = 1) {z : Fin 3 → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    ∀ fs : List LP, (∀ f ∈ fs, ‖evalT z f‖ ≤ 1) →
      ‖evalT z (rsPair ρ σ fs).1‖ ^ 2 + ‖evalT z (rsPair ρ σ fs).2‖ ^ 2 ≤ 1
  | [], _ => by simp [rsPair, evalT_zero, evalT_one]
  | f :: fs, hfs => by
    have ih := rsPair_norm_sq hρσ hz fs (fun g hg => hfs g (by simp [hg]))
    have hf : ‖evalT z f‖ ≤ 1 := hfs f (by simp)
    have hzne : ∀ i, z i ≠ 0 := fun i => by intro h; have := hz i; simp [h] at this
    let u := evalT z (rsPair ρ σ fs).1
    let v := evalT z (rsPair ρ σ fs).2
    let w := evalT z f
    have hu1 : evalT z (rsPair ρ σ (f :: fs)).1 = (ρ : ℂ) * u + (σ : ℂ) * (w * v) := by
      simp only [rsPair, evalT_add, evalT_smul, evalT_mulLP hzne, u, v, w]
    have hv1 : evalT z (rsPair ρ σ (f :: fs)).2 = (ρ : ℂ) * v - (σ : ℂ) * (star w * u) := by
      simp only [rsPair, evalT_sub, evalT_smul, evalT_mulLP hzne, evalT_conjLP hz, u, v, w]
    rw [hu1, hv1]
    have hident : ‖(ρ : ℂ) * u + (σ : ℂ) * (w * v)‖ ^ 2 +
        ‖(ρ : ℂ) * v - (σ : ℂ) * (star w * u)‖ ^ 2 =
        (ρ ^ 2 + σ ^ 2 * ‖w‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hident]
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hfac : ρ ^ 2 + σ ^ 2 * ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ]
    have hnn1 : 0 ≤ ρ ^ 2 + σ ^ 2 * ‖w‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by positivity
    nlinarith

lemma rsPair_norm_le_one {ρ σ : ℝ} (hρσ : ρ ^ 2 + σ ^ 2 = 1) {z : Fin 3 → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) (fs : List LP) (hfs : ∀ f ∈ fs, ‖evalT z f‖ ≤ 1) :
    ‖evalT z (rsPair ρ σ fs).1‖ ≤ 1 := by
  have h := rsPair_norm_sq hρσ hz fs hfs
  nlinarith [norm_nonneg (evalT z (rsPair ρ σ fs).1), sq_nonneg ‖evalT z (rsPair ρ σ fs).2‖]

def Matches : List (Option Exp3) → List LP → Prop
  | [], [] => True
  | o :: xs, f :: fs => (∀ α, o = some α → α ∈ f.support) ∧ Matches xs fs
  | _, _ => False

private lemma mem_support_mulLP {f g : LP} {γ : Exp3} (hγ : γ ∈ (mulLP f g).support) :
    ∃ α ∈ f.support, ∃ β ∈ g.support, α + β = γ := by
  have hne : (mulLP f g) γ ≠ 0 := Finsupp.mem_support_iff.mp hγ
  unfold mulLP at hne
  rw [Finsupp.sum_apply] at hne
  obtain ⟨α, hα, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at h1
  rw [Finsupp.sum_apply] at h1
  obtain ⟨β, hβ, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  dsimp only at h2
  rw [Finsupp.single_apply] at h2
  split_ifs at h2 with he
  · exact ⟨α, hα, β, hβ, he⟩
  · exact absurd rfl h2

/-- Combined structural lemma replacing Ray Lemmas 6, 7, and the decomposition in Lemma 10. -/
lemma rsPair_decomp (ρ σ : ℝ) : ∀ fs : List LP,
    ∃ (RU RV : LP),
      (rsPair ρ σ fs).1 = ((σ * ρ ^ (fs.length - 1) : ℝ) : ℂ) • fs.sum + RU ∧
      (rsPair ρ σ fs).2 = ((ρ ^ fs.length : ℝ) : ℂ) • lpOne + RV ∧
      (∀ γ ∈ RU.support, ∃ xs, Matches xs fs ∧ Odd (countSome xs) ∧ 3 ≤ countSome xs ∧
        altEval xs true = γ) ∧
      (∀ γ ∈ RV.support, ∃ xs, Matches xs fs ∧ Even (countSome xs) ∧ 2 ≤ countSome xs ∧
        altEval xs false = γ) ∧
      (∀ γ ∈ (rsPair ρ σ fs).1.support, ∃ xs, Matches xs fs ∧ Odd (countSome xs) ∧
        altEval xs true = γ) ∧
      (∀ γ ∈ (rsPair ρ σ fs).2.support, ∃ xs, Matches xs fs ∧ Even (countSome xs) ∧
        altEval xs false = γ)
  | [] => ⟨0, 0, by simp [rsPair], by simp [rsPair], by simp, by simp,
      by simp [rsPair], fun γ hγ => ⟨[], trivial, by simp [countSome], by
        have h0 : γ = 0 := by
          simp only [rsPair, lpOne] at hγ
          exact Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
        simp [altEval, h0]⟩⟩
  | f :: fs => by
    obtain ⟨RU, RV, hU, hV, hRU, hRV, hUs, hVs⟩ := rsPair_decomp ρ σ fs
    let U := (rsPair ρ σ fs).1
    let V := (rsPair ρ σ fs).2
    let RU' : LP := (ρ : ℂ) • RU + (σ : ℂ) • mulLP f RV
    let RV' : LP := (ρ : ℂ) • RV - (σ : ℂ) • mulLP (conjLP f) U
    refine ⟨RU', RV', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases fs with
      | nil =>
        have hRV0 : RV = 0 := by
          have : (lpOne : LP) = lpOne + RV := by simpa [rsPair, List.length_nil] using hV
          exact add_left_cancel (this.symm.trans (add_zero lpOne).symm)
        change (ρ : ℂ) • (rsPair ρ σ []).1 + (σ : ℂ) • mulLP f (rsPair ρ σ []).2 =
          ((σ * ρ ^ 0 : ℝ) : ℂ) • (f + 0) + ((ρ : ℂ) • RU + (σ : ℂ) • mulLP f RV)
        have hU0 : (rsPair ρ σ []).1 = 0 := rfl
        have hV0 : (rsPair ρ σ []).2 = lpOne := rfl
        have hRU0 : RU = 0 := by
          have : (0 : LP) = 0 + RU := by simpa [rsPair, List.length_nil] using hU
          simpa using this.symm
        rw [hU0, hV0, hRU0, hRV0, mulLP_one_right, show mulLP f 0 = 0 by simp [mulLP]]
        simp
      | cons g gs =>
        simp only [rsPair, List.length_cons, Nat.add_sub_cancel, List.sum_cons, RU']
        change (ρ : ℂ) • U + (σ : ℂ) • mulLP f V = _
        have hU' : U = ((σ * ρ ^ gs.length : ℝ) : ℂ) • (g + gs.sum) + RU := by
          simpa [U, List.length_cons, Nat.add_sub_cancel, List.sum_cons] using hU
        have hV' : V = ((ρ ^ (gs.length + 1) : ℝ) : ℂ) • lpOne + RV := by
          simpa [V, List.length_cons] using hV
        rw [hU', hV']
        have h1 : (ρ : ℂ) • (((σ * ρ ^ gs.length : ℝ) : ℂ) • (g + gs.sum) + RU) =
            ((σ * ρ ^ (gs.length + 1) : ℝ) : ℂ) • (g + gs.sum) + (ρ : ℂ) • RU := by
          rw [smul_add, smul_smul]; congr 2; push_cast; ring
        have h2 : (σ : ℂ) • mulLP f (((ρ ^ (gs.length + 1) : ℝ) : ℂ) • lpOne + RV) =
            ((σ * ρ ^ (gs.length + 1) : ℝ) : ℂ) • f + (σ : ℂ) • mulLP f RV := by
          rw [mulLP_add_right, mulLP_smul_right, mulLP_one_right, smul_add, smul_smul]
          congr 2; push_cast; ring
        rw [h1, h2]; simp only [smul_add]; abel_nf
    · simp only [rsPair, List.length_cons, RV']
      change (ρ : ℂ) • V - (σ : ℂ) • mulLP (conjLP f) U = _
      have hV' : V = ((ρ ^ fs.length : ℝ) : ℂ) • lpOne + RV := hV
      rw [hV']
      have h1 : (ρ : ℂ) • (((ρ ^ fs.length : ℝ) : ℂ) • lpOne + RV) =
          ((ρ ^ (fs.length + 1) : ℝ) : ℂ) • lpOne + (ρ : ℂ) • RV := by
        rw [smul_add, smul_smul]; congr 2; push_cast; ring
      rw [h1]; abel
    · intro γ hγ
      rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
      · obtain ⟨xs, hm, hodd, h3, hev⟩ := hRU γ (Finsupp.support_smul h1)
        exact ⟨none :: xs, ⟨(by intro _ h; cases h), hm⟩, hodd, h3, hev⟩
      · obtain ⟨α, hα, β, hβ, rfl⟩ := mem_support_mulLP (Finsupp.support_smul h2)
        obtain ⟨xs, hm, heven, h2', hev⟩ := hRV β hβ
        exact ⟨some α :: xs, ⟨(fun _ h => by injection h with h'; subst h'; exact hα), hm⟩,
          by simpa [countSome] using heven.add_one, by simp [countSome]; omega,
          by simp [altEval, hev]⟩
    · intro γ hγ
      rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with h1 | h2
      · obtain ⟨xs, hm, heven, h2', hev⟩ := hRV γ (Finsupp.support_smul h1)
        exact ⟨none :: xs, ⟨(by intro _ h; cases h), hm⟩, heven, h2', hev⟩
      · obtain ⟨α, hα, β, hβ, rfl⟩ := mem_support_mulLP (Finsupp.support_smul h2)
        have hα' : -α ∈ f.support := mem_support_conjLP.mp hα
        obtain ⟨xs, hm, hodd, hev⟩ := hUs β hβ
        refine ⟨some (-α) :: xs, ⟨(fun _ h => by injection h with h'; subst h'; exact hα'), hm⟩,
          by simpa [countSome] using hodd.add_one, ?_, by simp [altEval, hev]⟩
        simp only [countSome]; rcases hodd with ⟨k, hk⟩; omega
    · intro γ hγ
      dsimp only [rsPair] at hγ
      rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
      · obtain ⟨xs, hm, hodd, hev⟩ := hUs γ (Finsupp.support_smul h1)
        exact ⟨none :: xs, ⟨(by intro _ h; cases h), hm⟩, hodd, hev⟩
      · obtain ⟨α, hα, β, hβ, rfl⟩ := mem_support_mulLP (Finsupp.support_smul h2)
        obtain ⟨xs, hm, heven, hev⟩ := hVs β hβ
        exact ⟨some α :: xs, ⟨(fun _ h => by injection h with h'; subst h'; exact hα), hm⟩,
          by simpa [countSome] using heven.add_one, by simp [altEval, hev]⟩
    · intro γ hγ
      dsimp only [rsPair] at hγ
      rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with h1 | h2
      · obtain ⟨xs, hm, heven, hev⟩ := hVs γ (Finsupp.support_smul h1)
        exact ⟨none :: xs, ⟨(by intro _ h; cases h), hm⟩, heven, hev⟩
      · obtain ⟨α, hα, β, hβ, rfl⟩ := mem_support_mulLP (Finsupp.support_smul h2)
        have hα' : -α ∈ f.support := mem_support_conjLP.mp hα
        obtain ⟨xs, hm, hodd, hev⟩ := hUs β hβ
        exact ⟨some (-α) :: xs, ⟨(fun _ h => by injection h with h'; subst h'; exact hα'), hm⟩,
          by simpa [countSome] using hodd.add_one, by simp [altEval, hev]⟩

lemma extractPairs {n : ℕ} (F : Fin n → LP) :
    ∀ (l : List (Fin n)) (xs : List (Option Exp3)),
      Matches xs (l.map F) →
      ∃ (ps : List (Fin n × Exp3)),
        ps.map Prod.snd = xs.filterMap id ∧
        (ps.map Prod.fst).Sublist l ∧
        ∀ p ∈ ps, p.2 ∈ (F p.1).support
  | [], [], _ => ⟨[], rfl, List.Sublist.slnil, by simp⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | i :: is, o :: rest, h => by
    obtain ⟨ps, hmap, hsub, hmem⟩ := extractPairs F is rest h.2
    cases o with
    | none => exact ⟨ps, by simpa using hmap, hsub.trans (List.sublist_cons_self i is), hmem⟩
    | some γ =>
      refine ⟨(i, γ) :: ps, by simp [hmap], List.Sublist.cons_cons i hsub, ?_⟩
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1 γ rfl
      · exact hmem p hp'

lemma matches_ofFn_pairs {n : ℕ} (F : Fin n → LP) (xs : List (Option Exp3))
    (hm : Matches xs (List.ofFn F)) :
    ∃ (ps : List (Fin n × Exp3)),
      ps.map Prod.snd = xs.filterMap id ∧
      (ps.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ ps, p.2 ∈ (F p.1).support) := by
  have hof : List.ofFn F = (List.finRange n).map F := List.ofFn_eq_map
  rw [hof] at hm
  obtain ⟨ps, hmap, hsub, hmem⟩ := extractPairs F (List.finRange n) xs hm
  exact ⟨ps, hmap, (List.pairwise_lt_finRange n).sublist hsub, hmem⟩

lemma altEval_signed_lift {α ι : Type*} [Fintype α] [DecidableEq ι]
    (v : α → Exp3) (slice : ι → Finset α)
    (hdisj : Pairwise fun i j => Disjoint (slice i) (slice j))
    (F : ι → LP)
    (hF : ∀ i, ∀ γ ∈ (F i).support, ∃ e : α → ℤ,
      (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) ∧
      (∀ t, t ∉ slice i → e t = 0) ∧
      1 ≤ (∑ t : α, |e t|) ∧
      ∑ t : α, e t • v t = γ) :
    ∀ (l : List ι) (xs : List (Option Exp3)) (pos : Bool),
      l.Nodup → Matches xs (l.map F) →
      ∃ e : α → ℤ,
        (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) ∧
        (∀ t, (∀ i ∈ l, t ∉ slice i) → e t = 0) ∧
        (countSome xs : ℤ) ≤ ∑ t : α, |e t| ∧
        ∑ t : α, e t • v t = altEval xs pos
  | [], [], _, _, _ =>
    ⟨0, fun _ => Or.inr (Or.inl rfl), fun _ _ => rfl, by simp [countSome], by simp [altEval]⟩
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h
  | i :: is, o :: rest, pos, hnd, hm => by
    rw [List.nodup_cons] at hnd
    obtain ⟨e2, h2d, h2s, h2c, h2v⟩ :=
      altEval_signed_lift v slice hdisj F hF is rest (if o.isSome then !pos else pos) hnd.2 hm.2
    cases o with
    | none =>
      exact ⟨e2, h2d, fun t ht => h2s t (fun j hj => ht j (by simp [hj])),
        by simpa [countSome] using h2c, by simpa [altEval] using h2v⟩
    | some γ =>
      obtain ⟨e1, h1d, h1s, h1c, h1v⟩ := hF i γ (hm.1 γ rfl)
      have hdisj_t : ∀ t : α, e1 t = 0 ∨ e2 t = 0 := by
        intro t; by_cases ht : t ∈ slice i
        · right; apply h2s t; intro j hj htj
          exact Finset.disjoint_left.mp (hdisj (fun he => hnd.1 (by subst he; exact hj))) ht htj
        · left; exact h1s t ht
      let sgn : ℤ := if pos then 1 else -1
      let e : α → ℤ := fun t => sgn * e1 t + e2 t
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro t; rcases hdisj_t t with h0 | h0
        · simp [e, h0]; exact h2d t
        · simp only [e, h0, add_zero, sgn]
          cases pos <;> rcases h1d t with h | h | h <;> simp [h]
      · intro t ht
        simp [e, h1s t (ht i (by simp)), h2s t (fun j hj => ht j (by simp [hj]))]
      · have habs : ∀ t : α, |e t| = |e1 t| + |e2 t| := by
          intro t; rcases hdisj_t t with h0 | h0
          · simp [e, h0]
          · simp only [e, h0, add_zero, abs_zero, abs_mul, sgn]; cases pos <;> simp
        rw [show ∑ t : α, |e t| = (∑ t : α, |e1 t|) + ∑ t : α, |e2 t| by
          simp_rw [habs, Finset.sum_add_distrib]]
        simp only [countSome, Nat.cast_add, Nat.cast_one]; linarith
      · have hsm : ∑ t : α, e t • v t = sgn • (∑ t : α, e1 t • v t) + ∑ t : α, e2 t • v t := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by simp only [e, add_smul, mul_smul]
        rw [hsm, h1v, h2v]; cases pos <;> simp [sgn, altEval]

/-! ### Construction of `P_m` -/

def rhoM (m : ℕ) : ℝ := Real.sqrt (1 - 1 / (m : ℝ))
def sigmaM (m : ℕ) : ℝ := 1 / Real.sqrt (m : ℝ)
def gammaM (m : ℕ) : ℝ := sigmaM m * rhoM m ^ (m - 1)

lemma rhoM_sq_add_sigmaM_sq {m : ℕ} (hm : 1 ≤ m) : rhoM m ^ 2 + sigmaM m ^ 2 = 1 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < m)]; exact_mod_cast hm
  unfold rhoM sigmaM; rw [Real.sq_sqrt h1, div_pow, one_pow, Real.sq_sqrt hm0]; ring

lemma gammaM_lower {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (-(1 / 2 : ℝ)) / Real.sqrt m ≤ gammaM m := by
  have hmpos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmpos' : (0 : ℝ) < (m : ℝ) := by positivity
  have hsub : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp
  have hinv_le : ((m : ℝ) / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 1 := by
    have hstep : (m : ℝ) / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
      have : (m : ℝ) / ((m : ℝ) - 1) = 1 / ((m : ℝ) - 1) + 1 := by field_simp; ring
      rw [this]; exact Real.add_one_le_exp _
    calc ((m : ℝ) / ((m : ℝ) - 1)) ^ (m - 1)
        ≤ (Real.exp (1 / ((m : ℝ) - 1))) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity) hstep _
      _ = Real.exp ((m - 1 : ℕ) * (1 / ((m : ℝ) - 1))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp
  have hbase : Real.exp (-1) ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
    rw [hsub, Real.exp_neg]
    have hpos : 0 < ((m : ℝ) / ((m : ℝ) - 1)) ^ (m - 1) := by positivity
    rw [show (((m : ℝ) - 1) / (m : ℝ)) ^ (m - 1) = (((m : ℝ) / ((m : ℝ) - 1)) ^ (m - 1))⁻¹ by
      rw [← inv_pow, inv_div]]
    exact inv_anti₀ hpos hinv_le
  have hsqrt : Real.exp (-(1 / 2 : ℝ)) ≤ rhoM m ^ (m - 1) := by
    have h1 : (rhoM m ^ (m - 1)) ^ 2 = (1 - 1 / (m : ℝ)) ^ (m - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; unfold rhoM
      rw [Real.sq_sqrt (by rw [hsub]; positivity)]
    have h2 : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hsq_le : Real.exp (-(1 / 2 : ℝ)) ^ 2 ≤ (rhoM m ^ (m - 1)) ^ 2 := by
      rw [h1, h2]; exact hbase
    have hnn1 : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
    have hnn2 : 0 ≤ rhoM m ^ (m - 1) := pow_nonneg (Real.sqrt_nonneg _) _
    nlinarith
  unfold gammaM sigmaM
  rw [show Real.exp (-(1 / 2 : ℝ)) / Real.sqrt m = (1 / Real.sqrt m) * Real.exp (-(1 / 2 : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

def Fabc (m : ℕ) (a b c : Fin m) : LP := lpMon (nuZ m (a, b, c))
def Fab (m : ℕ) (a b : Fin m) : LP := (rsPair (rhoM m) (sigmaM m) (List.ofFn fun c => Fabc m a b c)).1
def Fa (m : ℕ) (a : Fin m) : LP := (rsPair (rhoM m) (sigmaM m) (List.ofFn fun b => Fab m a b)).1
def Pm (m : ℕ) : LP := (rsPair (rhoM m) (sigmaM m) (List.ofFn fun a => Fa m a)).1

lemma evalT_Fabc_norm {m : ℕ} {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a b c : Fin m) :
    ‖evalT z (Fabc m a b c)‖ ≤ 1 := by
  simp only [Fabc, lpMon, evalT_single, one_mul, norm_prod, norm_zpow, hz, one_zpow,
    Finset.prod_const_one, le_refl]

lemma evalT_Pm_norm_le_one {m : ℕ} (hm : 1 ≤ m) {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖evalT z (Pm m)‖ ≤ 1 := by
  have hρσ := rhoM_sq_add_sigmaM_sq hm
  have hFab : ∀ a b, ‖evalT z (Fab m a b)‖ ≤ 1 := fun a b =>
    rsPair_norm_le_one hρσ hz _ fun f hf => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hf; exact evalT_Fabc_norm hz a b c
  have hFa : ∀ a, ‖evalT z (Fa m a)‖ ≤ 1 := fun a =>
    rsPair_norm_le_one hρσ hz _ fun f hf => by
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hf; exact hFab a b
  exact rsPair_norm_le_one hρσ hz _ fun f hf => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf; exact hFa a

/-- Ray Lemma 8: support of `Fab`, `Fa`, `Pm`. -/
lemma Fab_support_bound {m : ℕ} (a b : Fin m) {γ : Exp3} (hγ : γ ∈ (Fab m a b).support)
    (j : Fin 3) :
    (∃ c : Fin m, nuZ m (a, b, c) j ≤ γ j) ∧ (∃ c : Fin m, γ j ≤ nuZ m (a, b, c) j) := by
  obtain ⟨_, _, _, _, _, _, hUs, _⟩ := rsPair_decomp (rhoM m) (sigmaM m) (List.ofFn fun c => Fabc m a b c)
  obtain ⟨xs, hm, hodd, rfl⟩ := hUs γ hγ
  obtain ⟨ps, hmap, hpw, hmem⟩ := matches_ofFn_pairs (fun c => Fabc m a b c) xs hm
  have hne : (xs.filterMap id).length ≠ 0 := by
    rw [← countSome_eq_length_filterMap]; rcases hodd with ⟨k, hk⟩; omega
  have hps_ne : ps ≠ [] := by
    intro he; have := congrArg List.length hmap; simp [he] at this; exact hne this.symm
  have hcoord : ∀ p ∈ ps, p.2 = nuZ m (a, b, p.1) := fun p hp => by
    have := hmem p hp; simp only [Fabc, lpMon] at this
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset this)
  have hex_min_max : ∃ cmin cmax : Fin m,
      (∀ p ∈ ps, nuZ m (a, b, cmin) j ≤ p.2 j ∧ p.2 j ≤ nuZ m (a, b, cmax) j) := by
    let cs : Finset (Fin m) := (ps.map Prod.fst).toFinset
    have hcs : cs.Nonempty := by
      rcases List.exists_mem_of_ne_nil ps hps_ne with ⟨p, hp⟩
      exact ⟨p.1, List.mem_toFinset.mpr (List.mem_map_of_mem hp)⟩
    let c0 := cs.min' hcs; let c1 := cs.max' hcs
    have hbd : ∀ p ∈ ps, c0 ≤ p.1 ∧ p.1 ≤ c1 := fun p hp =>
      ⟨Finset.min'_le _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp)),
       Finset.le_max' _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))⟩
    fin_cases j
    · refine ⟨c0, c1, fun p hp => ?_⟩
      rw [hcoord p hp]; obtain ⟨h1, h2⟩ := hbd p hp
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le h1 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).1).le
      · rcases eq_or_lt_of_le h2 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).1).le
    · refine ⟨c1, c0, fun p hp => ?_⟩
      rw [hcoord p hp]; obtain ⟨h1, h2⟩ := hbd p hp
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le h2 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.1).le
      · rcases eq_or_lt_of_le h1 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.1).le
    · refine ⟨c1, c0, fun p hp => ?_⟩
      rw [hcoord p hp]; obtain ⟨h1, h2⟩ := hbd p hp
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le h2 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.2).le
      · rcases eq_or_lt_of_le h1 with heq | hlt
        · rw [heq]
        · exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.2).le
  obtain ⟨cmin, cmax, hcb⟩ := hex_min_max
  have hmono : ((xs.filterMap id).map fun α => α j).Pairwise (· ≤ ·) ∨
               ((xs.filterMap id).map fun α => α j).Pairwise (· ≥ ·) := by
    rw [← hmap, List.map_map]
    have hpw' := List.pairwise_map.mp hpw
    fin_cases j
    · left; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun {p q} hp hq hlt => by
        dsimp only [Function.comp_apply]
        rw [hcoord p hp, hcoord q hq]; exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).1).le)
    · right; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun {p q} hp hq hlt => by
        dsimp only [Function.comp_apply]
        rw [hcoord p hp, hcoord q hq]; exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.1).le)
    · right; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun {p q} hp hq hlt => by
        dsimp only [Function.comp_apply]
        rw [hcoord p hp, hcoord q hq]; exact Int.ofNat_le.mpr (gFun_strictMono (rIdx_mono_c a b hlt).2.2).le)
  have hmem' : ∀ α ∈ xs.filterMap id, nuZ m (a, b, cmin) j ≤ α j ∧ α j ≤ nuZ m (a, b, cmax) j := by
    rw [← hmap]; intro α hα; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα; exact hcb p hp
  have ⟨hlo, hhi⟩ := altEval_bounds_of_mono hodd hmem' hmono
  exact ⟨⟨cmin, hlo⟩, ⟨cmax, hhi⟩⟩

lemma Fa_support_bound {m : ℕ} (a : Fin m) {γ : Exp3} (hγ : γ ∈ (Fa m a).support)
    (j : Fin 3) :
    (∃ b c : Fin m, nuZ m (a, b, c) j ≤ γ j) ∧ (∃ b c : Fin m, γ j ≤ nuZ m (a, b, c) j) := by
  obtain ⟨_, _, _, _, _, _, hUs, _⟩ := rsPair_decomp (rhoM m) (sigmaM m) (List.ofFn fun b => Fab m a b)
  obtain ⟨xs, hm, hodd, rfl⟩ := hUs γ hγ
  obtain ⟨ps, hmap, hpw, hmem⟩ := matches_ofFn_pairs (fun b => Fab m a b) xs hm
  have hne : (xs.filterMap id).length ≠ 0 := by
    rw [← countSome_eq_length_filterMap]; rcases hodd with ⟨k, hk⟩; omega
  have hps_ne : ps ≠ [] := by
    intro he; have := congrArg List.length hmap; simp [he] at this; exact hne this.symm
  have hstep : ∀ p q : Fin m × Exp3, p ∈ ps → q ∈ ps → p.1 < q.1 →
      (j = 0 → p.2 j ≤ q.2 j) ∧ (j = 1 → q.2 j ≤ p.2 j) ∧ (j = 2 → p.2 j ≤ q.2 j) := by
    intro p q hp hq hlt
    obtain ⟨_, ⟨cp, hcp⟩⟩ := Fab_support_bound a p.1 (hmem p hp) j
    obtain ⟨⟨cq, hcq⟩, _⟩ := Fab_support_bound a q.1 (hmem q hq) j
    obtain ⟨⟨cp', hcp'⟩, _⟩ := Fab_support_bound a p.1 (hmem p hp) j
    obtain ⟨_, ⟨cq', hcq'⟩⟩ := Fab_support_bound a q.1 (hmem q hq) j
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have : nuZ m (a, p.1, cp) 0 ≤ nuZ m (a, q.1, cq) 0 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_b a hlt cp cq).1).le
      omega
    · rintro rfl
      have : nuZ m (a, q.1, cq') 1 ≤ nuZ m (a, p.1, cp') 1 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_b a hlt cp' cq').2.1).le
      omega
    · rintro rfl
      have : nuZ m (a, p.1, cp) 2 ≤ nuZ m (a, q.1, cq) 2 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_b a hlt cp cq).2.2).le
      omega
  have hmono : ((xs.filterMap id).map fun α => α j).Pairwise (· ≤ ·) ∨
               ((xs.filterMap id).map fun α => α j).Pairwise (· ≥ ·) := by
    rw [← hmap, List.map_map]
    have hpw' := List.pairwise_map.mp hpw
    fin_cases j
    · left; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).1 rfl)
    · right; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).2.1 rfl)
    · left; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).2.2 rfl)
  let vals : Finset ℤ := ((xs.filterMap id).map fun α => α j).toFinset
  have hvals_ne : vals.Nonempty := by
    rcases List.exists_mem_of_ne_nil ps hps_ne with ⟨p, hp⟩
    refine ⟨p.2 j, List.mem_toFinset.mpr ?_⟩
    rw [← hmap]; exact List.mem_map_of_mem (f := fun α : Exp3 => α j) (List.mem_map_of_mem (f := Prod.snd) hp)
  let lo := vals.min' hvals_ne; let hi := vals.max' hvals_ne
  have hlo_ex : ∃ b c : Fin m, nuZ m (a, b, c) j ≤ lo := by
    obtain ⟨α, hα, he⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.min'_mem vals hvals_ne))
    rw [← hmap] at hα; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα
    obtain ⟨⟨c, hc⟩, _⟩ := Fab_support_bound a p.1 (hmem p hp) j
    exact ⟨p.1, c, by omega⟩
  have hhi_ex : ∃ b c : Fin m, hi ≤ nuZ m (a, b, c) j := by
    obtain ⟨α, hα, he⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem vals hvals_ne))
    rw [← hmap] at hα; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα
    obtain ⟨_, ⟨c, hc⟩⟩ := Fab_support_bound a p.1 (hmem p hp) j
    exact ⟨p.1, c, by omega⟩
  have hmem' : ∀ α ∈ xs.filterMap id, lo ≤ α j ∧ α j ≤ hi := fun α hα =>
    ⟨Finset.min'_le vals (α j) (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun β : Exp3 => β j) hα)),
     Finset.le_max' vals (α j) (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun β : Exp3 => β j) hα))⟩
  have ⟨h1, h2⟩ := altEval_bounds_of_mono hodd hmem' hmono
  obtain ⟨b1, c1, hb1⟩ := hlo_ex; obtain ⟨b2, c2, hb2⟩ := hhi_ex
  exact ⟨⟨b1, c1, le_trans hb1 h1⟩, ⟨b2, c2, le_trans h2 hb2⟩⟩

lemma Pm_support_bound {m : ℕ} {γ : Exp3} (hγ : γ ∈ (Pm m).support) (j : Fin 3) :
    0 ≤ γ j ∧ γ j ≤ (boxL m : ℤ) := by
  obtain ⟨_, _, _, _, _, _, hUs, _⟩ := rsPair_decomp (rhoM m) (sigmaM m) (List.ofFn fun a => Fa m a)
  obtain ⟨xs, hm, hodd, rfl⟩ := hUs γ hγ
  obtain ⟨ps, hmap, hpw, hmem⟩ := matches_ofFn_pairs (fun a => Fa m a) xs hm
  have hstep : ∀ p q : Fin m × Exp3, p ∈ ps → q ∈ ps → p.1 < q.1 →
      (j = 0 → p.2 j ≤ q.2 j) ∧ (j = 1 → p.2 j ≤ q.2 j) ∧ (j = 2 → q.2 j ≤ p.2 j) := by
    intro p q hp hq hlt
    obtain ⟨_, ⟨bp, cp, hcp⟩⟩ := Fa_support_bound p.1 (hmem p hp) j
    obtain ⟨⟨bq, cq, hcq⟩, _⟩ := Fa_support_bound q.1 (hmem q hq) j
    obtain ⟨⟨bp', cp', hcp'⟩, _⟩ := Fa_support_bound p.1 (hmem p hp) j
    obtain ⟨_, ⟨bq', cq', hcq'⟩⟩ := Fa_support_bound q.1 (hmem q hq) j
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have : nuZ m (p.1, bp, cp) 0 ≤ nuZ m (q.1, bq, cq) 0 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_a hlt bp bq cp cq).1).le
      omega
    · rintro rfl
      have : nuZ m (p.1, bp, cp) 1 ≤ nuZ m (q.1, bq, cq) 1 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_a hlt bp bq cp cq).2.1).le
      omega
    · rintro rfl
      have : nuZ m (q.1, bq', cq') 2 ≤ nuZ m (p.1, bp', cp') 2 := by
        dsimp only [nuZ]; exact_mod_cast (gFun_strictMono (rIdx_mono_a hlt bp' bq' cp' cq').2.2).le
      omega
  have hmono : ((xs.filterMap id).map fun α => α j).Pairwise (· ≤ ·) ∨
               ((xs.filterMap id).map fun α => α j).Pairwise (· ≥ ·) := by
    rw [← hmap, List.map_map]
    have hpw' := List.pairwise_map.mp hpw
    fin_cases j
    · left; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).1 rfl)
    · left; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).2.1 rfl)
    · right; exact List.pairwise_map.mpr (hpw'.imp_of_mem fun hp hq hlt => (hstep _ _ hp hq hlt).2.2 rfl)
  have hmem' : ∀ α ∈ xs.filterMap id, 0 ≤ α j ∧ α j ≤ (boxL m : ℤ) := by
    rw [← hmap]; intro α hα; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα
    obtain ⟨⟨b1, c1, h1⟩, ⟨b2, c2, h2⟩⟩ := Fa_support_bound p.1 (hmem p hp) j
    have hlo : (0 : ℤ) ≤ nuZ m (p.1, b1, c1) j := Int.natCast_nonneg _
    have hhi : nuZ m (p.1, b2, c2) j ≤ (boxL m : ℤ) := by
      dsimp only [nuZ]; exact_mod_cast nu_le_boxL (p.1, b2, c2) j
    exact ⟨le_trans hlo h1, le_trans h2 hhi⟩
  exact altEval_bounds_of_mono hodd hmem' hmono

/-- Ray Lemma 10: coefficient of `nuZ s` in `Pm m` equals `gammaM m ^ 3`. -/
lemma Pm_coeff_nuZ {m : ℕ} (s : Tri m) :
    Pm m (nuZ m s) = ((gammaM m ^ 3 : ℝ) : ℂ) := by
  let ρ := rhoM m; let σ := sigmaM m
  have hofA : ∀ {F : Fin m → LP}, List.ofFn F = (List.finRange m).map F := fun {F} =>
    List.ofFn_eq_map
  have hFabc_rep : ∀ a b c : Fin m, ∀ γ ∈ (Fabc m a b c).support,
      ∃ e : Tri m → ℤ, (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) ∧
        (∀ t, t ∉ ({(a, b, c)} : Finset (Tri m)) → e t = 0) ∧
        1 ≤ ∑ t : Tri m, |e t| ∧ ∑ t : Tri m, e t • nuZ m t = γ := by
    intro a b c γ hγ
    have he : γ = nuZ m (a, b, c) := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
    subst he
    exact ⟨fun t => if t = (a, b, c) then 1 else 0,
      fun t => by by_cases h : t = (a, b, c) <;> simp [h],
      fun t ht => by
        simp only [Finset.mem_singleton] at ht; simp [ht],
      by rw [Finset.sum_eq_single (a, b, c) (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp,
      by rw [Finset.sum_eq_single (a, b, c) (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp⟩
  have hFab_rep : ∀ a b : Fin m, ∀ γ ∈ (Fab m a b).support,
      ∃ e : Tri m → ℤ, (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) ∧
        (∀ t, t ∉ (Finset.univ.image fun c : Fin m => (a, b, c)) → e t = 0) ∧
        1 ≤ ∑ t : Tri m, |e t| ∧ ∑ t : Tri m, e t • nuZ m t = γ := by
    intro a b γ hγ
    obtain ⟨_, _, _, _, _, _, hUs, _⟩ := rsPair_decomp ρ σ (List.ofFn fun c => Fabc m a b c)
    obtain ⟨xs, hmx, hodd, rfl⟩ := hUs γ hγ
    rw [hofA] at hmx
    obtain ⟨e, hed, hes, hec, hev⟩ := altEval_signed_lift (nuZ m)
      (fun c : Fin m => {(a, b, c)})
      (fun c1 c2 hne => by simp [Finset.disjoint_singleton, hne])
      (fun c => Fabc m a b c) (hFabc_rep a b) (List.finRange m) xs true (List.nodup_finRange m) hmx
    refine ⟨e, hed, fun t ht => hes t (fun c _ htc => ht (by
      simp only [Finset.mem_singleton] at htc; subst htc; simp)), ?_, hev⟩
    have : 1 ≤ countSome xs := by rcases hodd with ⟨k, hk⟩; omega
    omega
  have hFa_rep : ∀ a : Fin m, ∀ γ ∈ (Fa m a).support,
      ∃ e : Tri m → ℤ, (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) ∧
        (∀ t, t ∉ (Finset.univ.image fun p : Fin m × Fin m => (a, p.1, p.2)) → e t = 0) ∧
        1 ≤ ∑ t : Tri m, |e t| ∧ ∑ t : Tri m, e t • nuZ m t = γ := by
    intro a γ hγ
    obtain ⟨_, _, _, _, _, _, hUs, _⟩ := rsPair_decomp ρ σ (List.ofFn fun b => Fab m a b)
    obtain ⟨xs, hmx, hodd, rfl⟩ := hUs γ hγ
    rw [hofA] at hmx
    obtain ⟨e, hed, hes, hec, hev⟩ := altEval_signed_lift (nuZ m)
      (fun b : Fin m => Finset.univ.image fun c : Fin m => (a, b, c))
      (fun b1 b2 hne => by
        dsimp only; rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨c2, _, h⟩ := Finset.mem_image.mp h2
        exact hne (congrArg (fun x => x.2.1) h).symm)
      (fun b => Fab m a b) (hFab_rep a) (List.finRange m) xs true (List.nodup_finRange m) hmx
    refine ⟨e, hed, fun t ht => hes t (fun b _ htb => ht (by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp htb
      exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, rfl⟩)), ?_, hev⟩
    have : 1 ≤ countSome xs := by rcases hodd with ⟨k, hk⟩; omega
    omega
  have no_nu_of_three : ∀ (e : Tri m → ℤ), (∀ t, e t = -1 ∨ e t = 0 ∨ e t = 1) →
      3 ≤ ∑ t : Tri m, |e t| → ∑ t : Tri m, e t • nuZ m t ≠ nuZ m s := by
    intro e hed h3 heq
    have hc0 : ∑ t : Tri m, e t * (nu m t 0 : ℤ) =
        ∑ t : Tri m, (if t = s then (1 : ℤ) else 0) * (nu m t 0 : ℤ) := by
      have h := congrFun heq 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nuZ] at h
      calc ∑ t : Tri m, e t * (nu m t 0 : ℤ) = (nu m s 0 : ℤ) := h
        _ = ∑ t : Tri m, (if t = s then (1 : ℤ) else 0) * (nu m t 0 : ℤ) := by
          rw [Finset.sum_eq_single s (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
    have hinj := signed_nu0_injective e (fun t => if t = s then 1 else 0) hed
      (fun t => by by_cases h : t = s <;> simp [h]) hc0
    rw [hinj, Finset.sum_eq_single s (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)] at h3
    simp at h3
  have hsum_ofFn : ∀ (F : Fin m → LP), (List.ofFn F).sum = ∑ i : Fin m, F i := fun F => by
    rw [List.ofFn_eq_map, ← Fin.sum_univ_def]
  have hlen_ofFn : ∀ (F : Fin m → LP), (List.ofFn F).length = m := fun _ => List.length_ofFn
  choose Rab _ hFab_eq _ hRab_sup _ _ _ using
    fun a b => rsPair_decomp ρ σ (List.ofFn fun c => Fabc m a b c)
  choose Ra _ hFa_eq _ hRa_sup _ _ _ using
    fun a => rsPair_decomp ρ σ (List.ofFn fun b => Fab m a b)
  obtain ⟨R, _, hPm_eq, _, hR_sup, _, _, _⟩ :=
    rsPair_decomp ρ σ (List.ofFn fun a => Fa m a)
  have hRab_z : ∀ a b, Rab a b (nuZ m s) = 0 := by
    intro a b; by_contra hne
    obtain ⟨xs, hmx, _, h3, hev⟩ := hRab_sup a b _ (Finsupp.mem_support_iff.mpr hne)
    rw [hofA] at hmx
    obtain ⟨e, hed, _, hec, hev'⟩ := altEval_signed_lift (nuZ m)
      (fun c : Fin m => {(a, b, c)})
      (fun c1 c2 hne => by simp [Finset.disjoint_singleton, hne])
      (fun c => Fabc m a b c) (hFabc_rep a b) (List.finRange m) xs true (List.nodup_finRange m) hmx
    exact no_nu_of_three e hed (le_trans (by exact_mod_cast h3) hec) (hev'.trans hev)
  have hRa_z : ∀ a, Ra a (nuZ m s) = 0 := by
    intro a; by_contra hne
    obtain ⟨xs, hmx, _, h3, hev⟩ := hRa_sup a _ (Finsupp.mem_support_iff.mpr hne)
    rw [hofA] at hmx
    obtain ⟨e, hed, _, hec, hev'⟩ := altEval_signed_lift (nuZ m)
      (fun b : Fin m => Finset.univ.image fun c : Fin m => (a, b, c))
      (fun b1 b2 hne => by
        dsimp only; rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨c2, _, h⟩ := Finset.mem_image.mp h2
        exact hne (congrArg (fun x => x.2.1) h).symm)
      (fun b => Fab m a b) (hFab_rep a) (List.finRange m) xs true (List.nodup_finRange m) hmx
    exact no_nu_of_three e hed (le_trans (by exact_mod_cast h3) hec) (hev'.trans hev)
  have hR_z : R (nuZ m s) = 0 := by
    by_contra hne
    obtain ⟨xs, hmx, _, h3, hev⟩ := hR_sup _ (Finsupp.mem_support_iff.mpr hne)
    rw [hofA] at hmx
    obtain ⟨e, hed, _, hec, hev'⟩ := altEval_signed_lift (nuZ m)
      (fun a : Fin m => Finset.univ.image fun p : Fin m × Fin m => (a, p.1, p.2))
      (fun a1 a2 hne => by
        dsimp only; rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨p2, _, h⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst h).symm)
      (fun a => Fa m a) hFa_rep (List.finRange m) xs true (List.nodup_finRange m) hmx
    exact no_nu_of_three e hed (le_trans (by exact_mod_cast h3) hec) (hev'.trans hev)
  have hPm_val : Pm m (nuZ m s) = ((gammaM m : ℝ) : ℂ) * ∑ a : Fin m, Fa m a (nuZ m s) := by
    change (rsPair ρ σ (List.ofFn fun a => Fa m a)).1 (nuZ m s) = _
    rw [hPm_eq, hlen_ofFn, hsum_ofFn]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.finset_sum_apply, hR_z, add_zero]; rfl
  have hFa_val : ∀ a, Fa m a (nuZ m s) = ((gammaM m : ℝ) : ℂ) * ∑ b : Fin m, Fab m a b (nuZ m s) := by
    intro a
    change (rsPair ρ σ (List.ofFn fun b => Fab m a b)).1 (nuZ m s) = _
    rw [hFa_eq a, hlen_ofFn, hsum_ofFn]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.finset_sum_apply, hRa_z a, add_zero]; rfl
  have hFab_val : ∀ a b, Fab m a b (nuZ m s) =
      ((gammaM m : ℝ) : ℂ) * ∑ c : Fin m, Fabc m a b c (nuZ m s) := by
    intro a b
    change (rsPair ρ σ (List.ofFn fun c => Fabc m a b c)).1 (nuZ m s) = _
    rw [hFab_eq a b, hlen_ofFn, hsum_ofFn]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.finset_sum_apply, hRab_z a b, add_zero]; rfl
  rw [hPm_val]; simp_rw [hFa_val, hFab_val, ← Finset.mul_sum]
  have hsum1 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, Fabc m a b c (nuZ m s) = 1 := by
    rcases s with ⟨a0, b0, c0⟩
    have hcoeff : ∀ a b c : Fin m, Fabc m a b c (nuZ m (a0, b0, c0)) =
        if (a, b, c) = (a0, b0, c0) then 1 else 0 := by
      intro a b c; simp only [Fabc, lpMon, Finsupp.single_apply]
      by_cases h : (a, b, c) = (a0, b0, c0)
      · simp [h]
      · simp [h, show nuZ m (a, b, c) ≠ nuZ m (a0, b0, c0) from fun he => h (nuZ_injective m he)]
    simp_rw [hcoeff, Prod.mk.injEq]
    rw [Finset.sum_eq_single a0 (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single b0 (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single c0 (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [hsum1]; push_cast; ring

/-! ### Conversion to `MvPolynomial (Fin 3) ℂ` and maximum modulus on `D³` -/

def expToFin (α : Exp3) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i).toNat

def lpToMv (f : LP) : MvPolynomial (Fin 3) ℂ :=
  f.sum fun α c => MvPolynomial.monomial (expToFin α) c

lemma lpToMv_coeff (f : LP) (hf : ∀ α ∈ f.support, ∀ i, 0 ≤ α i) (d : Fin 3 →₀ ℕ) :
    (lpToMv f).coeff d = f (fun i => (d i : ℤ)) := by
  unfold lpToMv
  rw [Finsupp.sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hmem : (fun i : Fin 3 => (d i : ℤ)) ∈ f.support
  · rw [Finset.sum_eq_single (fun i : Fin 3 => (d i : ℤ))]
    · have : expToFin (fun i : Fin 3 => (d i : ℤ)) = d := by ext i; simp [expToFin]
      simp [this]
    · intro α hα hne; rw [if_neg]; intro he; apply hne; funext i
      have hi := congrArg (fun x => x i) he
      simp only [expToFin, Finsupp.equivFunOnFinite_symm_apply_apply] at hi
      have hnn := hf α hα i; omega
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [if_neg]; intro he; apply hmem
    have : (fun i : Fin 3 => (d i : ℤ)) = α := by
      funext i
      have hi := congrArg (fun x => x i) he
      simp only [expToFin, Finsupp.equivFunOnFinite_symm_apply_apply] at hi
      have hnn := hf α hα i; omega
    rwa [this]

lemma lpToMv_eval (f : LP) (hf : ∀ α ∈ f.support, ∀ i, 0 ≤ α i) (z : Fin 3 → ℂ) :
    (lpToMv f).eval z = evalT z f := by
  unfold lpToMv evalT
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  congr 1; refine Finset.prod_congr rfl fun i _ => ?_
  have hnn := hf α hα i
  simp only [expToFin, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn]

lemma poly_norm_le_unit_disc (q : Polynomial ℂ)
    (hq : ∀ w : ℂ, ‖w‖ = 1 → ‖q.eval w‖ ≤ 1) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → ‖q.eval w‖ ≤ 1 := by
  intro w hw
  have hdiff : DiffContOnCl ℂ (fun x => q.eval x) (Metric.ball 0 1) :=
    q.differentiable.differentiableOn.diffContOnCl
  have hfront : ∀ x ∈ frontier (Metric.ball (0 : ℂ) 1), ‖q.eval x‖ ≤ 1 := by
    intro x hx
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hx
    exact hq x hx
  have hcl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_zero_right]
    exact hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront hcl

lemma mvPoly_norm_le_tridisc (p : MvPolynomial (Fin 3) ℂ)
    (hp : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) → ‖p.eval z‖ ≤ 1) :
    ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖p.eval z‖ ≤ 1 := by
  have slice : ∀ (i : Fin 3) (z : Fin 3 → ℂ),
      (∀ w : ℂ, ‖w‖ = 1 → ‖p.eval (Function.update z i w)‖ ≤ 1) →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖p.eval (Function.update z i w)‖ ≤ 1 := by
    intro i z hbd w hw
    let q : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) p
    have hev : ∀ (r : MvPolynomial (Fin 3) ℂ) (t : ℂ),
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) r).eval t =
        r.eval (Function.update z i t) := by
      intro r t
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add p1 p2 ih1 ih2 => simp only [map_add, Polynomial.eval_add, MvPolynomial.eval_add, ih1, ih2]
      | mul_X p1 j ih =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, ih]
        by_cases hji : j = i <;> simp [hji, Function.update]
    rw [← hev p w]
    exact poly_norm_le_unit_disc q (fun t ht => by rw [hev p t]; exact hbd t ht) w hw
  intro z hz
  have h1 : ∀ z0 z1 z2 : ℂ, ‖z0‖ ≤ 1 → ‖z1‖ = 1 → ‖z2‖ = 1 → ‖p.eval ![z0, z1, z2]‖ ≤ 1 := by
    intro z0 z1 z2 h0 h1' h2'
    have := slice 0 ![z0, z1, z2]
      (fun w hw => hp _ (fun i => by fin_cases i <;> simp [hw, h1', h2'])) z0 h0
    simpa [show Function.update ![z0, z1, z2] 0 z0 = ![z0, z1, z2] by funext i; fin_cases i <;> simp]
      using this
  have h2 : ∀ z0 z1 z2 : ℂ, ‖z0‖ ≤ 1 → ‖z1‖ ≤ 1 → ‖z2‖ = 1 → ‖p.eval ![z0, z1, z2]‖ ≤ 1 := by
    intro z0 z1 z2 h0 h1' h2'
    have := slice 1 ![z0, z1, z2] (fun w hw => by
      have : Function.update ![z0, z1, z2] 1 w = ![z0, w, z2] := by funext i; fin_cases i <;> simp
      rw [this]; exact h1 z0 w z2 h0 hw h2') z1 h1'
    simpa [show Function.update ![z0, z1, z2] 1 z1 = ![z0, z1, z2] by funext i; fin_cases i <;> simp]
      using this
  have h3 := slice 2 ![z 0, z 1, z 2] (fun w hw => by
    have : Function.update ![z 0, z 1, z 2] 2 w = ![z 0, z 1, w] := by funext i; fin_cases i <;> simp
    rw [this]; exact h2 (z 0) (z 1) w (hz 0) (hz 1) hw) (z 2) (hz 2)
  have heq : Function.update ![z 0, z 1, z 2] 2 (z 2) = z := by funext i; fin_cases i <;> simp
  rwa [heq] at h3

lemma Pm_mv_norm_le_one {m : ℕ} (hm : 1 ≤ m) {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖(lpToMv (Pm m)).eval z‖ ≤ 1 := by
  refine mvPoly_norm_le_tridisc _ (fun w hw => ?_) z hz
  rw [lpToMv_eval _ (fun α hα i => (Pm_support_bound hα i).1)]
  exact evalT_Pm_norm_le_one hm hw

/-! ## Section 4: Lattice, Marked Edges & Weights (Ray §5.1) -/

def stepV (p : Vec3) (j : Fin 3) : Vec3 := Function.update p j (p j + 1)
def predV (p : Vec3) (j : Fin 3) : Vec3 := Function.update p j (p j - 1)

def phi (m : ℕ) (s : Tri m) (p : Vec3) : ℕ :=
  if 2 ≤ (Finset.univ.filter fun i : Fin 3 => hExp m i s < p i).card then 1 else 0

lemma phi_zero (m : ℕ) (s : Tri m) : phi m s 0 = 0 := by simp [phi]

lemma phi_nu (m : ℕ) (s : Tri m) : phi m s (nu m s) = 1 := by
  unfold phi
  have : (Finset.univ.filter fun i : Fin 3 => hExp m i s < nu m s i) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [nu_eq_two_mul_hExp]
    have hpos : 0 < hExp m i s := Nat.pow_pos (by norm_num)
    exact iff_true_intro (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)))
  rw [this]; decide

lemma phi_mono_step (m : ℕ) (s : Tri m) (p : Vec3) (j : Fin 3) :
    phi m s p ≤ phi m s (stepV p j) := by
  unfold phi
  have hsub : (Finset.univ.filter fun i : Fin 3 => hExp m i s < p i) ⊆
      (Finset.univ.filter fun i : Fin 3 => hExp m i s < stepV p j i) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases h : i = j
    · subst h; simp only [stepV, Function.update_self]; omega
    · simp only [stepV, h, ne_eq, not_false_eq_true, Function.update_of_ne]; exact hi
  have hc := Finset.card_le_card hsub; split_ifs <;> omega

/-- Ray Lemma 11. -/
lemma phi_jump_iff (m : ℕ) (s : Tri m) (p : Vec3) (j : Fin 3) :
    phi m s (stepV p j) = phi m s p + 1 ↔
      p j = hExp m j s ∧ (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < p i).card = 1 := by
  let A := Finset.univ.filter fun i : Fin 3 => hExp m i s < p i
  let B := Finset.univ.filter fun i : Fin 3 => hExp m i s < stepV p j i
  have hrest : ∀ i : Fin 3, i ≠ j → (i ∈ B ↔ i ∈ A) := fun i hi => by
    rw [show i ∈ B ↔ hExp m i s < stepV p j i from by simp [B],
        show i ∈ A ↔ hExp m i s < p i from by simp [A],
        stepV, Function.update_of_ne hi]
  have hmemA : j ∈ A ↔ hExp m j s < p j := by
    change j ∈ Finset.univ.filter (fun i : Fin 3 => hExp m i s < p i) ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hmemB : j ∈ B ↔ hExp m j s < p j + 1 := by
    change j ∈ Finset.univ.filter (fun i : Fin 3 => hExp m i s < stepV p j i) ↔ _
    exact ⟨fun h => by simpa [stepV] using (Finset.mem_filter.mp h).2,
           fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [stepV] using h⟩⟩
  have hAB : B.card = A.card + if p j = hExp m j s then 1 else 0 := by
    by_cases hpj : p j = hExp m j s
    · have h1 : j ∉ A := by simp [hmemA, hpj]
      have h2 : j ∈ B := by simp [hmemB, hpj]
      have hBeq : B = insert j A := by
        ext i; by_cases hij : i = j
        · subst hij; simp [h2]
        · simp [hij, hrest i hij]
      rw [hBeq, Finset.card_insert_of_notMem h1, if_pos hpj]
    · have hBeq : B = A := by
        ext i; by_cases hij : i = j
        · subst hij; rw [hmemA, hmemB]; omega
        · exact hrest i hij
      rw [hBeq, if_neg hpj, add_zero]
  have hfilt : (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < p i) = A.erase j := by
    ext i; simp [A, and_comm]
  unfold phi
  change (if 2 ≤ B.card then 1 else 0) = (if 2 ≤ A.card then 1 else 0) + 1 ↔ _
  constructor
  · intro h
    have hA1 : A.card = 1 := by
      have hle : A.card ≤ B.card := by split_ifs at hAB <;> omega
      have hstep : B.card ≤ A.card + 1 := by split_ifs at hAB <;> omega
      by_cases h1 : 2 ≤ A.card <;> by_cases h2 : 2 ≤ B.card <;> simp [h1, h2] at h
      omega
    have hB2 : 2 ≤ B.card := by split_ifs at h <;> omega
    have hpj : p j = hExp m j s := by
      by_contra hne; rw [if_neg hne, add_zero] at hAB; omega
    have hjnot : j ∉ A := by simp [hmemA, hpj]
    refine ⟨hpj, ?_⟩
    rw [hfilt, Finset.erase_eq_of_notMem hjnot, hA1]
  · rintro ⟨hpj, hcard⟩
    have hjnot : j ∉ A := by simp [hmemA, hpj]
    have hA1 : A.card = 1 := by rw [hfilt, Finset.erase_eq_of_notMem hjnot] at hcard; exact hcard
    have hB2 : B.card = 2 := by rw [hAB, if_pos hpj, hA1]
    rw [hA1, hB2]; norm_num

def isMarkedIn (m : ℕ) (s : Tri m) (p : Vec3) (j : Fin 3) : Prop :=
  (∀ i, stepV p j i ≤ nu m s i) ∧ phi m s (stepV p j) = phi m s p + 1

def isMarked (m : ℕ) (p : Vec3) (j : Fin 3) : Prop :=
  ∃ s : Tri m, isMarkedIn m s p j

/-- Ray Lemma 12. -/
lemma markedIn_partner {m : ℕ} {s : Tri m} {p q : Vec3} {j : Fin 3}
    (hsum : ∀ i, p i + q i + (if i = j then 1 else 0) = nu m s i)
    (hmk : isMarkedIn m s p j) :
    p j = hExp m j s ∧ q j = hExp m j s ∧ isMarkedIn m s q j := by
  obtain ⟨hpj, hcard⟩ := (phi_jump_iff m s p j).mp hmk.2
  have hqj : q j = hExp m j s := by
    have := hsum j; simp only [if_true, nu_eq_two_mul_hExp] at this; omega
  have hqle : ∀ i, stepV q j i ≤ nu m s i := fun i => by
    have := hsum i; by_cases hij : i = j <;> simp [stepV, hij] at this ⊢ <;> omega
  have hqcard : (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < q i).card = 1 := by
    have hcompl : (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < q i) =
        (Finset.univ.erase j) \ (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < p i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase,
        and_true]
      by_cases hij : i = j
      · simp [hij]
      · have hs := hsum i; simp only [hij, if_false, add_zero, nu_eq_two_mul_hExp] at hs
        simp [hij]; omega
    have hsub : (Finset.univ.filter fun i : Fin 3 => i ≠ j ∧ hExp m i s < p i) ⊆
        Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩
    rw [hcompl, Finset.card_sdiff_of_subset hsub, hcard, Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
  exact ⟨hpj, hqj, hqle, (phi_jump_iff m s q j).mpr ⟨hqj, hqcard⟩⟩

lemma markedIn_unique_s {m : ℕ} {s1 s2 : Tri m} {p : Vec3} {j : Fin 3}
    (h1 : isMarkedIn m s1 p j) (h2 : isMarkedIn m s2 p j) : s1 = s2 :=
  hExp_injective j (((phi_jump_iff m s1 p j).mp h1.2).1.symm.trans
    ((phi_jump_iff m s2 p j).mp h2.2).1)

def pathSteps : Vec3 → List (Fin 3) → List (Vec3 × Fin 3)
  | _, [] => []
  | p, j :: js => (p, j) :: pathSteps (stepV p j) js

def countMarkedPath (m : ℕ) (p : Vec3) (js : List (Fin 3)) : ℕ :=
  ((pathSteps p js).filter fun e => decide (isMarked m e.1 e.2)).length

private lemma pathSteps_monotone_after {p : Vec3} {js : List (Fin 3)} :
    ∀ {e1 e2 : Vec3 × Fin 3} {l1 l2 : List (Vec3 × Fin 3)},
      pathSteps p js = l1 ++ e1 :: l2 → e2 ∈ l2 →
      (∀ i, e1.1 i + (if i = e1.2 then 1 else 0) ≤ e2.1 i) := by
  have hge : ∀ (q : Vec3) (ks : List (Fin 3)) (e : Vec3 × Fin 3),
      e ∈ pathSteps q ks → ∀ i, q i ≤ e.1 i := by
    intro q ks; induction ks generalizing q with
    | nil => intro e he; simp [pathSteps] at he
    | cons j ks ih =>
      intro e he i; simp only [pathSteps, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact le_rfl
      · have h1 := ih (stepV q j) e hrest i
        by_cases h : i = j <;> simp [stepV, h] at h1 ⊢ <;> omega
  induction js generalizing p with
  | nil => intro _ _ _ _ h _; simp [pathSteps] at h
  | cons j js ih =>
    intro e1 e2 l1 l2 heq hmem i
    cases l1 with
    | nil =>
      simp only [pathSteps, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have h1 := hge (stepV p j) js e2 hmem i
      by_cases h : i = j <;> simp [stepV, h] at h1 ⊢ <;> omega
    | cons a l1' =>
      simp only [pathSteps, List.cons_append, List.cons.injEq] at heq
      exact ih heq.2 hmem i

/-- Ray Lemma 13: every increasing path contains at most `6m` marked edges. -/
lemma path_marked_le {m : ℕ} (p0 : Vec3) (js : List (Fin 3)) :
    countMarkedPath m p0 js ≤ 6 * m := by
  let edges := (pathSteps p0 js).filter fun e => decide (isMarked m e.1 e.2)
  have hpw : edges.Pairwise (fun e1 e2 => ∀ i, e1.1 i + (if i = e1.2 then 1 else 0) ≤ e2.1 i) := by
    have hfull : ∀ (q : Vec3) (ks : List (Fin 3)),
        (pathSteps q ks).Pairwise (fun e1 e2 => ∀ i, e1.1 i + (if i = e1.2 then 1 else 0) ≤ e2.1 i) := by
      intro q ks; induction ks generalizing q with
      | nil => simp [pathSteps]
      | cons j ks ih =>
        exact List.pairwise_cons.mpr ⟨fun e2 he2 i =>
          pathSteps_monotone_after (p := q) (js := j :: ks) (l1 := []) rfl he2 i, ih (stepV q j)⟩
    exact (hfull p0 js).sublist List.filter_sublist
  let hasTag (e : Vec3 × Fin 3) (jk : Fin 3 × Fin 3) : Prop :=
    e.2 = jk.1 ∧ jk.1 ≠ jk.2 ∧
      ∃ s : Tri m, isMarkedIn m s e.1 jk.1 ∧ hExp m jk.2 s < e.1 jk.2
  have hcover : ∀ e ∈ edges, ∃ jk ∈ (Finset.univ.filter fun jk : Fin 3 × Fin 3 => jk.1 ≠ jk.2),
      hasTag e jk := by
    intro e he
    obtain ⟨s, hs⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    have ⟨_, hcard⟩ := (phi_jump_iff m s e.1 e.2).mp hs.2
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
    have ⟨hkne, hkgt⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨(e.2, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne.symm⟩, rfl, hkne.symm, s, hs, hkgt⟩
  have hclass_le : ∀ jk : Fin 3 × Fin 3, jk.1 ≠ jk.2 →
      (edges.filter fun e => decide (hasTag e jk)).length ≤ m := by
    intro ⟨j, k⟩ hjk
    let cls := edges.filter fun e => decide (hasTag e (j, k))
    have hcpw := hpw.sublist (List.filter_sublist : cls.Sublist edges)
    have ht_s : ∀ i : Fin cls.length,
        ∃ s : Tri m, isMarkedIn m s (cls.get i).1 j ∧ hExp m k s < (cls.get i).1 k := fun i =>
      (of_decide_eq_true (List.mem_filter.mp (List.get_mem cls i)).2).2.2
    choose sFn hsMk hsGt using ht_s
    have hget_lt : ∀ i1 i2 : Fin cls.length, i1 < i2 →
        ∀ c : Fin 3, (cls.get i1).1 c + (if c = j then 1 else 0) ≤ (cls.get i2).1 c := by
      intro i1 i2 hlt c
      have htag1 := of_decide_eq_true (List.mem_filter.mp (List.get_mem cls i1)).2
      have hpw_c := List.pairwise_iff_get.mp hcpw i1 i2 hlt c
      rwa [htag1.1] at hpw_c
    have hrj_mono : StrictMono (fun i => rIdx m j (sFn i)) := by
      intro i1 i2 hlt
      have h1 := ((phi_jump_iff m (sFn i1) (cls.get i1).1 j).mp (hsMk i1).2).1
      have h2 := ((phi_jump_iff m (sFn i2) (cls.get i2).1 j).mp (hsMk i2).2).1
      have hstep := hget_lt i1 i2 hlt j; simp only [if_true] at hstep
      have h4lt : 4 ^ rIdx m j (sFn i1) < 4 ^ rIdx m j (sFn i2) := by
        change hExp m j (sFn i1) < hExp m j (sFn i2); omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h4lt
    have hrk_mono : StrictMono (fun i => rIdx m k (sFn i)) := by
      intro i1 i2 hlt
      have hsne : sFn i1 ≠ sFn i2 := fun he => (hrj_mono hlt).ne (congrArg (rIdx m j) he)
      have hrne : rIdx m k (sFn i1) ≠ rIdx m k (sFn i2) := fun he => hsne (rIdx_injective k he)
      have hstep := hget_lt i1 i2 hlt k
      simp only [hjk.symm, if_false, add_zero] at hstep
      have hlo1 : hExp m k (sFn i1) + 1 ≤ (cls.get i1).1 k := hsGt i1
      have hhi2 : (cls.get i2).1 k ≤ 2 * hExp m k (sFn i2) + 1 := by
        have hmk2 := (hsMk i2).1 k
        simp only [stepV, Function.update_of_ne (Ne.symm hjk), nu_eq_two_mul_hExp] at hmk2
        exact hmk2
      by_contra hnot
      have hrlt : rIdx m k (sFn i2) + 1 ≤ rIdx m k (sFn i1) :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot) hrne.symm
      have hpow : 4 * 4 ^ rIdx m k (sFn i2) ≤ 4 ^ rIdx m k (sFn i1) := by
        calc 4 * 4 ^ rIdx m k (sFn i2) = 4 ^ (rIdx m k (sFn i2) + 1) := by ring
          _ ≤ 4 ^ rIdx m k (sFn i1) := Nat.pow_le_pow_right (by norm_num) hrlt
      dsimp only [hExp] at hlo1 hhi2
      have hpow' : 4 * 4 ^ rIdx m k (sFn i2) ≤ 4 ^ rIdx m k (sFn i1) := hpow
      have h2le : 2 * 4 ^ rIdx m k (sFn i2) + 1 < 4 ^ rIdx m k (sFn i1) + 1 := by
        have hpos : 0 < 4 ^ rIdx m k (sFn i2) := Nat.pow_pos (by norm_num); omega
      omega
    exact rIdx_both_strictMono_le j k hjk sFn hrj_mono hrk_mono
  let pairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun jk => jk.1 ≠ jk.2
  have hpairs_card : pairs.card = 6 := by decide
  have hlen_cov : ∀ (l : List (Vec3 × Fin 3)),
      (∀ e ∈ l, ∃ jk ∈ pairs, hasTag e jk) →
      l.length ≤ ∑ jk ∈ pairs, (l.filter fun e => decide (hasTag e jk)).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons e es ih =>
      intro hc
      obtain ⟨jk0, hjk0, ht0⟩ := hc e (by simp)
      have hih := ih (fun x hx => hc x (by simp [hx]))
      have hstep : ∑ jk ∈ pairs, ((e :: es).filter fun x => decide (hasTag x jk)).length =
          ∑ jk ∈ pairs, ((es.filter fun x => decide (hasTag x jk)).length +
            if hasTag e jk then 1 else 0) :=
        Finset.sum_congr rfl fun jk _ => by by_cases h : hasTag e jk <;> simp [List.filter_cons, h]
      rw [hstep, Finset.sum_add_distrib]
      have h1 : 1 ≤ ∑ jk ∈ pairs, if hasTag e jk then 1 else 0 := by
        have := Finset.single_le_sum (f := fun jk => if hasTag e jk then 1 else 0)
          (fun _ _ => Nat.zero_le _) hjk0
        simpa [ht0] using this
      simp only [List.length_cons]; omega
  calc edges.length
      ≤ ∑ jk ∈ pairs, (edges.filter fun e => decide (hasTag e jk)).length := hlen_cov edges hcover
    _ ≤ ∑ _jk ∈ pairs, m := Finset.sum_le_sum fun jk hjk => hclass_le jk (Finset.mem_filter.mp hjk).2
    _ = 6 * m := by simp [hpairs_card]

def maxMarked (m : ℕ) : ℕ → Vec3 → ℕ
  | 0, _ => 0
  | k + 1, p =>
    Finset.univ.sup fun j : Fin 3 =>
      if 0 < p j then
        maxMarked m k (predV p j) + if isMarked m (predV p j) j then 1 else 0
      else 0

def vecSum (p : Vec3) : ℕ := p 0 + p 1 + p 2
def ellM (m : ℕ) (p : Vec3) : ℕ := maxMarked m (vecSum p) p

lemma ellM_zero (m : ℕ) : ellM m 0 = 0 := by simp [ellM, vecSum, maxMarked]

private lemma vecSum_predV {p : Vec3} {j : Fin 3} (hp : 0 < p j) :
    vecSum (predV p j) + 1 = vecSum p := by
  unfold vecSum predV; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] at hp ⊢ <;> omega

private lemma vecSum_stepV (p : Vec3) (j : Fin 3) :
    vecSum (stepV p j) = vecSum p + 1 := by
  unfold vecSum stepV; fin_cases j <;> simp <;> omega

lemma ellM_le_six_mul {m : ℕ} (p : Vec3) : ellM m p ≤ 6 * m := by
  have aux : ∀ (k : ℕ) (q : Vec3), vecSum q = k →
      ∃ js : List (Fin 3), js.foldl stepV 0 = q ∧ countMarkedPath m 0 js = maxMarked m k q := by
    intro k; induction k with
    | zero =>
      intro q hq
      have hq0 : q = 0 := by
        funext i; unfold vecSum at hq; fin_cases i <;> simp <;> omega
      exact ⟨[], by simp [hq0], by simp [maxMarked, countMarkedPath, pathSteps]⟩
    | succ k ih =>
      intro q hq
      obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := Fin 3))
        (fun j : Fin 3 => if 0 < q j then
          maxMarked m k (predV q j) + if isMarked m (predV q j) j then 1 else 0 else 0)
      have hpos_ex : ∃ j0 : Fin 3, 0 < q j0 := by
        unfold vecSum at hq; by_contra h; push_neg at h
        have h0 := h 0; have h1 := h 1; have h2 := h 2; omega
      have hps : ∀ (r : Vec3) (l : List (Fin 3)) (d : Fin 3),
          pathSteps r (l ++ [d]) = pathSteps r l ++ [(l.foldl stepV r, d)] := by
        intro r l d; induction l generalizing r with
        | nil => simp [pathSteps]
        | cons a as ihl => simp [pathSteps, ihl (stepV r a)]
      by_cases hqj : 0 < q j
      · have hs := vecSum_predV hqj
        obtain ⟨js, hfold, hcnt⟩ := ih (predV q j) (by omega)
        have hstep_eq : stepV (predV q j) j = q := by
          funext i; by_cases hi : i = j <;> simp [stepV, predV, hi] <;> omega
        refine ⟨js ++ [j], by rw [List.foldl_append, hfold]; simpa using hstep_eq, ?_⟩
        unfold countMarkedPath
        rw [hps, hfold, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        have hcnt' : countMarkedPath m 0 js = maxMarked m k (predV q j) := hcnt
        unfold countMarkedPath at hcnt'
        change _ = maxMarked m (k + 1) q
        rw [show maxMarked m (k + 1) q = _ from hj_eq, if_pos hqj]
        by_cases hmk : isMarked m (predV q j) j <;> simp [hmk, hcnt']
      · obtain ⟨j0, hj0⟩ := hpos_ex
        have hs := vecSum_predV hj0
        obtain ⟨js, hfold, hcnt⟩ := ih (predV q j0) (by omega)
        have hstep_eq : stepV (predV q j0) j0 = q := by
          funext i; by_cases hi : i = j0 <;> simp [stepV, predV, hi] <;> omega
        have h0val : maxMarked m (k + 1) q = 0 := by
          rw [show maxMarked m (k + 1) q = _ from hj_eq, if_neg hqj]
        have hle0 : maxMarked m k (predV q j0) + (if isMarked m (predV q j0) j0 then 1 else 0) ≤
            maxMarked m (k + 1) q := by
          have hmem_s := Finset.le_sup (f := fun i : Fin 3 => if 0 < q i then
            maxMarked m k (predV q i) + if isMarked m (predV q i) i then 1 else 0 else 0)
            (Finset.mem_univ j0)
          exact le_trans (by simp [hj0]) hmem_s
        have hzero1 : maxMarked m k (predV q j0) = 0 := by omega
        have hzero2 : ¬ isMarked m (predV q j0) j0 := by intro hmk; simp [hmk] at hle0; omega
        refine ⟨js ++ [j0], by rw [List.foldl_append, hfold]; simpa using hstep_eq, ?_⟩
        unfold countMarkedPath
        rw [hps, hfold, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        simp only [hzero2, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
        exact hcnt.trans (hzero1.trans h0val.symm)
  obtain ⟨js, _, hcnt⟩ := aux (vecSum p) p rfl
  rw [ellM, ← hcnt]
  exact path_marked_le 0 js

lemma ellM_step_ge (m : ℕ) (p : Vec3) (j : Fin 3) :
    ellM m p + (if isMarked m p j then 1 else 0) ≤ ellM m (stepV p j) := by
  unfold ellM; rw [vecSum_stepV]
  have hpos : 0 < stepV p j j := by simp [stepV]
  have hpred : predV (stepV p j) j = p := by
    funext i; by_cases hi : i = j <;> simp [stepV, predV, hi]
  have := Finset.le_sup (f := fun i : Fin 3 => if 0 < stepV p j i then
    maxMarked m (vecSum p) (predV (stepV p j) i) +
      if isMarked m (predV (stepV p j) i) i then 1 else 0 else 0) (Finset.mem_univ j)
  simpa [maxMarked, hpos, hpred] using this

def dConst (m : ℕ) : ℝ := 1 / (12 * (m : ℝ))
def wFn (m : ℕ) (p : Vec3) : ℝ := 1 - dConst m * (ellM m p : ℝ)

lemma wFn_zero (m : ℕ) : wFn m 0 = 1 := by simp [wFn, ellM_zero]

lemma wFn_bounds {m : ℕ} (hm : 1 ≤ m) (p : Vec3) : 1 / 2 ≤ wFn m p ∧ wFn m p ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hell : (ellM m p : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast ellM_le_six_mul p
  have hd : 0 ≤ dConst m := by unfold dConst; positivity
  constructor
  · unfold wFn dConst
    have : 1 / (12 * (m : ℝ)) * (ellM m p : ℝ) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · unfold wFn; nlinarith [Nat.cast_nonneg (α := ℝ) (ellM m p)]

lemma wFn_pos {m : ℕ} (hm : 1 ≤ m) (p : Vec3) : 0 < wFn m p := by
  linarith [(wFn_bounds hm p).1]

lemma wFn_step_le {m : ℕ} (hm : 1 ≤ m) (p : Vec3) (j : Fin 3) :
    wFn m (stepV p j) ≤ wFn m p := by
  have hd : 0 ≤ dConst m := by unfold dConst; positivity
  have hge : (ellM m p : ℝ) ≤ (ellM m (stepV p j) : ℝ) := by
    exact_mod_cast (le_trans (Nat.le_add_right _ _) (ellM_step_ge m p j))
  unfold wFn; nlinarith

lemma wFn_step_gap {m : ℕ} (hm : 1 ≤ m) {p : Vec3} {j : Fin 3} (hmk : isMarked m p j) :
    dConst m ≤ wFn m p - wFn m (stepV p j) := by
  have hd : 0 ≤ dConst m := by unfold dConst; positivity
  have hge : (ellM m p : ℝ) + 1 ≤ (ellM m (stepV p j) : ℝ) := by
    have := ellM_step_ge m p j; simp only [hmk, ↓reduceIte] at this; exact_mod_cast this
  unfold wFn; nlinarith

/-! ## Section 5: Operators on `ℂ^Λ ⊕ ℂ^Λ` (Ray §§5.2, 5.3, 6) -/

abbrev Lat (m : ℕ) := Fin 3 → Fin (boxL m + 1)

def toVec {m : ℕ} (p : Lat m) : Vec3 := fun i => (p i).1

def stepLat {m : ℕ} (p : Lat m) (j : Fin 3) (h : (p j).1 < boxL m) : Lat m :=
  Function.update p j ⟨(p j).1 + 1, by omega⟩

def predLat {m : ℕ} (p : Lat m) (j : Fin 3) (h : 0 < (p j).1) : Lat m :=
  Function.update p j ⟨(p j).1 - 1, by have := (p j).isLt; omega⟩

lemma toVec_stepLat {m : ℕ} (p : Lat m) (j : Fin 3) (h : (p j).1 < boxL m) :
    toVec (stepLat p j h) = stepV (toVec p) j := by
  funext i; by_cases hi : i = j <;> simp [toVec, stepLat, stepV, hi]

lemma stepLat_predLat {m : ℕ} (p : Lat m) (j : Fin 3) (h : 0 < (p j).1) :
    stepLat (predLat p j h) j (by simp [predLat]; omega) = p := by
  funext i; apply Fin.ext; by_cases hi : i = j <;> simp [stepLat, predLat, hi]; omega

lemma predLat_stepLat {m : ℕ} (p : Lat m) (j : Fin 3) (h : (p j).1 < boxL m) :
    predLat (stepLat p j h) j (by simp [stepLat]) = p := by
  funext i; by_cases hi : i = j <;> simp [stepLat, predLat, hi]

def zeroLat (m : ℕ) : Lat m := fun _ => ⟨0, Nat.zero_lt_succ _⟩
def nuLat (m : ℕ) (s : Tri m) : Lat m := fun j => ⟨nu m s j, Nat.lt_succ_of_le (nu_le_boxL s j)⟩

def aWt (m : ℕ) (p : Vec3) (j : Fin 3) : ℝ :=
  Real.sqrt (wFn m (stepV p j) / wFn m p)

lemma aWt_nonneg (m : ℕ) (p : Vec3) (j : Fin 3) : 0 ≤ aWt m p j := Real.sqrt_nonneg _

lemma aWt_sq {m : ℕ} (hm : 1 ≤ m) (p : Vec3) (j : Fin 3) :
    aWt m p j ^ 2 = wFn m (stepV p j) / wFn m p :=
  Real.sq_sqrt (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le)

lemma aWt_le_one {m : ℕ} (hm : 1 ≤ m) (p : Vec3) (j : Fin 3) : aWt m p j ≤ 1 :=
  Real.sqrt_le_one.mpr ((div_le_one (wFn_pos hm _)).mpr (wFn_step_le hm p j))

def gEntry (m : ℕ) (q p : Vec3) : ℝ :=
  if h : ∃ s : Tri m, ∀ i, p i + q i = nu m s i then
    let s := Classical.choose h
    dConst m * (phi m s p : ℝ) / Real.sqrt (wFn m q * wFn m p)
  else 0

def bEntry (m : ℕ) (j : Fin 3) (q p : Vec3) : ℝ :=
  if h : ∃ s : Tri m, ∀ i, p i + q i + (if i = j then 1 else 0) = nu m s i then
    let s := Classical.choose h
    dConst m * ((phi m s (stepV p j) : ℝ) - (phi m s p : ℝ)) / Real.sqrt (wFn m q * wFn m p)
  else 0

lemma gEntry_eq_of_sum {m : ℕ} {s : Tri m} {q p : Vec3} (hs : ∀ i, p i + q i = nu m s i) :
    gEntry m q p = dConst m * (phi m s p : ℝ) / Real.sqrt (wFn m q * wFn m p) := by
  have hex : ∃ s' : Tri m, ∀ i, p i + q i = nu m s' i := ⟨s, hs⟩
  rw [gEntry, dif_pos hex]
  have huniq : Classical.choose hex = s := nu_injective m (funext fun i =>
    (Classical.choose_spec hex i).symm.trans (hs i))
  rw [huniq]

lemma bEntry_eq_of_sum {m : ℕ} {s : Tri m} {j : Fin 3} {q p : Vec3}
    (hs : ∀ i, p i + q i + (if i = j then 1 else 0) = nu m s i) :
    bEntry m j q p =
      dConst m * ((phi m s (stepV p j) : ℝ) - (phi m s p : ℝ)) / Real.sqrt (wFn m q * wFn m p) := by
  have hex : ∃ s' : Tri m, ∀ i, p i + q i + (if i = j then 1 else 0) = nu m s' i := ⟨s, hs⟩
  rw [bEntry, dif_pos hex]
  have huniq : Classical.choose hex = s := nu_injective m (funext fun i =>
    (Classical.choose_spec hex i).symm.trans (hs i))
  rw [huniq]

lemma bEntry_eq_commutator {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (q p : Lat m) :
    (if h : (p j).1 < boxL m then gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j else 0) -
    (if h : (q j).1 < boxL m then aWt m (toVec q) j * gEntry m (toVec (stepLat q j h)) (toVec p) else 0) =
    bEntry m j (toVec q) (toVec p) := by
  have hwp := wFn_pos hm (toVec p); have hwq := wFn_pos hm (toVec q)
  by_cases hs : ∃ s : Tri m, ∀ i, toVec p i + toVec q i + (if i = j then 1 else 0) = nu m s i
  · obtain ⟨s, hsum⟩ := hs
    have hplt : (p j).1 < boxL m := by
      have h1 := hsum j; have h2 := nu_le_boxL s j; simp only [if_true, toVec] at h1; omega
    have hqlt : (q j).1 < boxL m := by
      have h1 := hsum j; have h2 := nu_le_boxL s j; simp only [if_true, toVec] at h1; omega
    have hsp : ∀ i, toVec (stepLat p j hplt) i + toVec q i = nu m s i := fun i => by
      rw [toVec_stepLat]; have := hsum i
      by_cases hi : i = j <;> simp [stepV, hi] at this ⊢ <;> omega
    have hsq : ∀ i, toVec p i + toVec (stepLat q j hqlt) i = nu m s i := fun i => by
      rw [toVec_stepLat]; have := hsum i
      by_cases hi : i = j <;> simp [stepV, hi] at this ⊢ <;> omega
    rw [dif_pos hplt, dif_pos hqlt, gEntry_eq_of_sum hsp, gEntry_eq_of_sum hsq,
      bEntry_eq_of_sum hsum, toVec_stepLat, toVec_stepLat]
    have hwp1 := wFn_pos hm (stepV (toVec p) j)
    have hwq1 := wFn_pos hm (stepV (toVec q) j)
    have h1 : dConst m * (phi m s (stepV (toVec p) j) : ℝ) / Real.sqrt (wFn m (toVec q) * wFn m (stepV (toVec p) j)) *
        Real.sqrt (wFn m (stepV (toVec p) j) / wFn m (toVec p)) =
        dConst m * (phi m s (stepV (toVec p) j) : ℝ) / Real.sqrt (wFn m (toVec q) * wFn m (toVec p)) := by
      rw [Real.sqrt_mul hwq.le, Real.sqrt_div hwp1.le, Real.sqrt_mul hwq.le]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hwq), ne_of_gt (Real.sqrt_pos.mpr hwp),
        ne_of_gt (Real.sqrt_pos.mpr hwp1)]
    have h2 : Real.sqrt (wFn m (stepV (toVec q) j) / wFn m (toVec q)) *
        (dConst m * (phi m s (toVec p) : ℝ) / Real.sqrt (wFn m (stepV (toVec q) j) * wFn m (toVec p))) =
        dConst m * (phi m s (toVec p) : ℝ) / Real.sqrt (wFn m (toVec q) * wFn m (toVec p)) := by
      rw [Real.sqrt_mul hwq1.le, Real.sqrt_div hwq1.le, Real.sqrt_mul hwq.le]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hwq), ne_of_gt (Real.sqrt_pos.mpr hwp),
        ne_of_gt (Real.sqrt_pos.mpr hwq1)]
    unfold aWt; rw [h1, h2]; ring
  · rw [bEntry, dif_neg hs]
    have h1 : (if h : (p j).1 < boxL m then
        gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j else 0) = 0 := by
      split_ifs with hplt; swap; rfl
      have hne : ¬ ∃ s : Tri m, ∀ i, toVec (stepLat p j hplt) i + toVec q i = nu m s i := by
        rintro ⟨s, hsp⟩; apply hs; refine ⟨s, fun i => ?_⟩
        have := hsp i; rw [toVec_stepLat] at this
        by_cases hi : i = j <;> simp [stepV, hi] at this ⊢ <;> omega
      rw [gEntry, dif_neg hne, zero_mul]
    have h2 : (if h : (q j).1 < boxL m then
        aWt m (toVec q) j * gEntry m (toVec (stepLat q j h)) (toVec p) else 0) = 0 := by
      split_ifs with hqlt; swap; rfl
      have hne : ¬ ∃ s : Tri m, ∀ i, toVec p i + toVec (stepLat q j hqlt) i = nu m s i := by
        rintro ⟨s, hsq⟩; apply hs; refine ⟨s, fun i => ?_⟩
        have := hsq i; rw [toVec_stepLat] at this
        by_cases hi : i = j <;> simp [stepV, hi] at this ⊢ <;> omega
      rw [gEntry, dif_neg hne, mul_zero]
    rw [h1, h2, sub_self]

lemma bEntry_ne_zero_props {m : ℕ} {j : Fin 3} {q p : Lat m} (hne : bEntry m j (toVec q) (toVec p) ≠ 0) :
    ∃ s : Tri m, (∀ i, toVec p i + toVec q i + (if i = j then 1 else 0) = nu m s i) ∧
      isMarkedIn m s (toVec p) j ∧ isMarkedIn m s (toVec q) j ∧
      (p j).1 < boxL m ∧ (q j).1 < boxL m ∧
      bEntry m j (toVec q) (toVec p) = dConst m / Real.sqrt (wFn m (toVec q) * wFn m (toVec p)) := by
  have hex : ∃ s : Tri m, ∀ i, toVec p i + toVec q i + (if i = j then 1 else 0) = nu m s i := by
    by_contra h; rw [bEntry, dif_neg h] at hne; exact hne rfl
  obtain ⟨s, hsum⟩ := hex
  have hbe := bEntry_eq_of_sum hsum
  have hdiff_ne : (phi m s (stepV (toVec p) j) : ℝ) - (phi m s (toVec p) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div] at hbe; exact hne hbe
  have hmono := phi_mono_step m s (toVec p) j
  have hbin : ∀ x : Vec3, phi m s x = 0 ∨ phi m s x = 1 := fun x => by unfold phi; split_ifs <;> simp
  have hjump : phi m s (stepV (toVec p) j) = phi m s (toVec p) + 1 := by
    rcases hbin (toVec p) with h0 | h1 <;> rcases hbin (stepV (toVec p) j) with h0' | h1'
    · exfalso; apply hdiff_ne; simp [h0, h0']
    · omega
    · omega
    · exfalso; apply hdiff_ne; simp [h1, h1']
  have hple : ∀ i, stepV (toVec p) j i ≤ nu m s i := fun i => by
    have := hsum i; by_cases hi : i = j <;> simp [stepV, hi] at this ⊢ <;> omega
  have hmp : isMarkedIn m s (toVec p) j := ⟨hple, hjump⟩
  have ⟨_, _, hmq⟩ := markedIn_partner hsum hmp
  have hplt : (p j).1 < boxL m := by
    have h1 := hsum j; have h2 := nu_le_boxL s j; simp only [if_true, toVec] at h1; omega
  have hqlt : (q j).1 < boxL m := by
    have h1 := hsum j; have h2 := nu_le_boxL s j; simp only [if_true, toVec] at h1; omega
  exact ⟨s, hsum, hmp, hmq, hplt, hqlt, by rw [hbe, hjump]; push_cast; ring⟩

lemma bEntry_unique_col {m : ℕ} {j : Fin 3} {p q1 q2 : Lat m}
    (h1 : bEntry m j (toVec q1) (toVec p) ≠ 0) (h2 : bEntry m j (toVec q2) (toVec p) ≠ 0) :
    q1 = q2 := by
  obtain ⟨s1, hs1, hm1, _, _, _, _⟩ := bEntry_ne_zero_props h1
  obtain ⟨s2, hs2, hm2, _, _, _, _⟩ := bEntry_ne_zero_props h2
  have hs := markedIn_unique_s hm1 hm2; subst hs
  funext i; apply Fin.ext; have e1 := hs1 i; have e2 := hs2 i; simp only [toVec] at e1 e2; omega

lemma bEntry_unique_row {m : ℕ} {j : Fin 3} {p1 p2 q : Lat m}
    (h1 : bEntry m j (toVec q) (toVec p1) ≠ 0) (h2 : bEntry m j (toVec q) (toVec p2) ≠ 0) :
    p1 = p2 := by
  obtain ⟨s1, hs1, _, hm1, _, _, _⟩ := bEntry_ne_zero_props h1
  obtain ⟨s2, hs2, _, hm2, _, _, _⟩ := bEntry_ne_zero_props h2
  have hs := markedIn_unique_s hm1 hm2; subst hs
  funext i; apply Fin.ext; have e1 := hs1 i; have e2 := hs2 i; simp only [toVec] at e1 e2; omega

/-! ### The Hilbert space `K_m = EuclideanSpace ℂ (ULift.{u} (Bool × Lat m))` -/

universe u

abbrev KIdx (m : ℕ) := ULift.{u} (Bool × Lat m)
abbrev KSpace (m : ℕ) := EuclideanSpace ℂ (KIdx.{u} m)

def eBasis {m : ℕ} (b : Bool) (p : Lat m) : KSpace.{u} m :=
  EuclideanSpace.single (ULift.up (b, p)) 1

def mkCLM {m : ℕ} (f : (Bool × Lat m → ℂ) → (Bool × Lat m → ℂ))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x) :
    KSpace.{u} m →L[ℂ] KSpace.{u} m :=
  let lm : KSpace.{u} m →ₗ[ℂ] KSpace.{u} m :=
    { toFun := fun x => (WithLp.equiv 2 _).symm fun k => f (fun bp => x (ULift.up bp)) k.down
      map_add' := fun x y => by
        ext k; exact congrFun (hadd (fun bp => x (ULift.up bp)) (fun bp => y (ULift.up bp))) k.down
      map_smul' := fun c x => by
        ext k; exact congrFun (hsmul c (fun bp => x (ULift.up bp))) k.down }
  lm.toContinuousLinearMap

lemma mkCLM_apply {m : ℕ} (f : (Bool × Lat m → ℂ) → (Bool × Lat m → ℂ))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x)
    (x : KSpace.{u} m) (k : KIdx.{u} m) :
    mkCLM.{u} f hadd hsmul x k = f (fun bp => x (ULift.up bp)) k.down := rfl

def opDFun (m : ℕ) (j : Fin 3) (x : Bool × Lat m → ℂ) : Bool × Lat m → ℂ
  | (false, q) => if h : 0 < (q j).1 then
      (aWt m (toVec (predLat q j h)) j : ℂ) * x (false, predLat q j h) else 0
  | (true, q) => if h : (q j).1 < boxL m then
      (aWt m (toVec q) j : ℂ) * x (true, stepLat q j h) else 0

def opGFun (m : ℕ) (x : Bool × Lat m → ℂ) : Bool × Lat m → ℂ
  | (false, _) => 0
  | (true, q) => ∑ p : Lat m, (gEntry m (toVec q) (toVec p) : ℂ) * x (false, p)

def opVFun (m : ℕ) (x : Bool × Lat m → ℂ) : Bool × Lat m → ℂ
  | (false, q) => x (false, q)
  | (true, q) => x (true, q) + opGFun m x (true, q)

def opVinvFun (m : ℕ) (x : Bool × Lat m → ℂ) : Bool × Lat m → ℂ
  | (false, q) => x (false, q)
  | (true, q) => x (true, q) - opGFun m x (true, q)

def opTFun (m : ℕ) (j : Fin 3) (x : Bool × Lat m → ℂ) : Bool × Lat m → ℂ
  | (false, q) => opDFun m j x (false, q)
  | (true, q) => (∑ p : Lat m, (bEntry m j (toVec q) (toVec p) : ℂ) * x (false, p)) +
      opDFun m j x (true, q)

def opD (m : ℕ) (j : Fin 3) : KSpace.{u} m →L[ℂ] KSpace.{u} m :=
  mkCLM.{u} (opDFun m j)
    (fun x y => by funext ⟨b, q⟩; cases b with
      | false => dsimp [opDFun, Pi.add_apply]; split_ifs <;> simp [mul_add]
      | true => dsimp [opDFun, Pi.add_apply]; split_ifs <;> simp [mul_add])
    (fun c x => by funext ⟨b, q⟩; cases b with
      | false => dsimp [opDFun, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm]
      | true => dsimp [opDFun, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm])

def opV (m : ℕ) : KSpace.{u} m →L[ℂ] KSpace.{u} m :=
  mkCLM.{u} (opVFun m)
    (fun x y => by funext ⟨b, q⟩; cases b with
      | false => rfl
      | true => dsimp [opVFun, opGFun, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]; ring)
    (fun c x => by funext ⟨b, q⟩; cases b with
      | false => rfl
      | true => dsimp [opVFun, opGFun, Pi.smul_apply, smul_eq_mul]; simp_rw [mul_left_comm, ← Finset.mul_sum]; ring)

def opVinv (m : ℕ) : KSpace.{u} m →L[ℂ] KSpace.{u} m :=
  mkCLM.{u} (opVinvFun m)
    (fun x y => by funext ⟨b, q⟩; cases b with
      | false => rfl
      | true => dsimp [opVinvFun, opGFun, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]; ring)
    (fun c x => by funext ⟨b, q⟩; cases b with
      | false => rfl
      | true => dsimp [opVinvFun, opGFun, Pi.smul_apply, smul_eq_mul]; simp_rw [mul_left_comm, ← Finset.mul_sum]; ring)

def opT (m : ℕ) (j : Fin 3) : KSpace.{u} m →L[ℂ] KSpace.{u} m :=
  mkCLM.{u} (opTFun m j)
    (fun x y => by funext ⟨b, q⟩; cases b with
      | false => dsimp [opTFun, opDFun, Pi.add_apply]; split_ifs <;> simp [mul_add]
      | true =>
        dsimp [opTFun, opDFun, Pi.add_apply]
        simp_rw [mul_add, Finset.sum_add_distrib]
        split_ifs <;> ring)
    (fun c x => by funext ⟨b, q⟩; cases b with
      | false => dsimp [opTFun, opDFun, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm]
      | true =>
        dsimp [opTFun, opDFun, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm, ← Finset.mul_sum]
        split_ifs <;> ring)

private lemma opD_apply {m : ℕ} (j : Fin 3) (x : KSpace.{u} m) (k : KIdx.{u} m) :
    opD.{u} m j x k = opDFun m j (fun bp => x (ULift.up bp)) k.down := by
  simp [opD, mkCLM, LinearMap.coe_toContinuousLinearMap']

private lemma opV_apply {m : ℕ} (x : KSpace.{u} m) (k : KIdx.{u} m) :
    opV.{u} m x k = opVFun m (fun bp => x (ULift.up bp)) k.down := by
  simp [opV, mkCLM, LinearMap.coe_toContinuousLinearMap']

private lemma opVinv_apply {m : ℕ} (x : KSpace.{u} m) (k : KIdx.{u} m) :
    opVinv.{u} m x k = opVinvFun m (fun bp => x (ULift.up bp)) k.down := by
  simp [opVinv, mkCLM, LinearMap.coe_toContinuousLinearMap']

private lemma opT_apply {m : ℕ} (j : Fin 3) (x : KSpace.{u} m) (k : KIdx.{u} m) :
    opT.{u} m j x k = opTFun m j (fun bp => x (ULift.up bp)) k.down := by
  simp [opT, mkCLM, LinearMap.coe_toContinuousLinearMap']

lemma opV_mul_opVinv (m : ℕ) : opV.{u} m * opVinv.{u} m = 1 := by
  ext x k; rcases k with ⟨⟨b, q⟩⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, opV_apply]
  have hsub : (fun bp => opVinv.{u} m x (ULift.up bp)) = opVinvFun m (fun bp => x (ULift.up bp)) :=
    funext fun bp => opVinv_apply x (ULift.up bp)
  rw [hsub]; cases b <;> dsimp [opVFun, opVinvFun, opGFun] <;> ring

lemma opVinv_mul_opV (m : ℕ) : opVinv.{u} m * opV.{u} m = 1 := by
  ext x k; rcases k with ⟨⟨b, q⟩⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, opVinv_apply]
  have hsub : (fun bp => opV.{u} m x (ULift.up bp)) = opVFun m (fun bp => x (ULift.up bp)) :=
    funext fun bp => opV_apply x (ULift.up bp)
  rw [hsub]; cases b <;> dsimp [opVFun, opVinvFun, opGFun] <;> ring

lemma opT_eq_conj {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) :
    opT.{u} m j = opV.{u} m * opD.{u} m j * opVinv.{u} m := by
  ext x k; rcases k with ⟨⟨b, q⟩⟩
  rw [opT_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, opV_apply]
  have h1 : (fun bp => opD.{u} m j (opVinv.{u} m x) (ULift.up bp)) =
      opDFun m j (fun bp => opVinv.{u} m x (ULift.up bp)) :=
    funext fun bp => opD_apply j (opVinv.{u} m x) (ULift.up bp)
  have h2 : (fun bp => opVinv.{u} m x (ULift.up bp)) = opVinvFun m (fun bp => x (ULift.up bp)) :=
    funext fun bp => opVinv_apply x (ULift.up bp)
  rw [h1, h2]
  dsimp only
  cases b
  · simp [opTFun, opVFun, opDFun, opVinvFun]
  · simp only [opTFun, opVFun, opDFun, opVinvFun, opGFun]
    let f : Lat m → ℂ := fun p => x (ULift.up (false, p))
    have hsumG : (∑ p : Lat m, (gEntry m (toVec q) (toVec p) : ℂ) *
        (if h : 0 < (p j).1 then (aWt m (toVec (predLat p j h)) j : ℂ) * f (predLat p j h) else 0)) =
        ∑ p : Lat m, (if h : (p j).1 < boxL m then
          ((gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j : ℝ) : ℂ) else 0) * f p := by
      rw [show (∑ p : Lat m, (gEntry m (toVec q) (toVec p) : ℂ) *
          (if h : 0 < (p j).1 then (aWt m (toVec (predLat p j h)) j : ℂ) * f (predLat p j h) else 0)) =
          ∑ p ∈ Finset.univ.filter (fun p : Lat m => 0 < (p j).1),
            (gEntry m (toVec q) (toVec p) : ℂ) *
              (if h : 0 < (p j).1 then (aWt m (toVec (predLat p j h)) j : ℂ) * f (predLat p j h) else 0) by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
        have h0 : ¬ 0 < (p j).1 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [h0]]
      rw [show (∑ p : Lat m, (if h : (p j).1 < boxL m then
            ((gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j : ℝ) : ℂ) else 0) * f p) =
          ∑ p ∈ Finset.univ.filter (fun p : Lat m => (p j).1 < boxL m),
            (if h : (p j).1 < boxL m then
              ((gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j : ℝ) : ℂ) else 0) * f p by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
        have h0 : ¬ (p j).1 < boxL m := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [h0]]
      refine Finset.sum_nbij (fun p => if h : 0 < (p j).1 then predLat p j h else p)
        (fun p hp => by
          have hpos : 0 < (p j).1 := (Finset.mem_filter.mp hp).2
          simp only [dif_pos hpos, Finset.mem_filter, Finset.mem_univ, true_and, predLat,
            Function.update_self]; omega)
        (fun p1 hp1 p2 hp2 he => by
          have h1 : 0 < (p1 j).1 := (Finset.mem_filter.mp hp1).2
          have h2 : 0 < (p2 j).1 := (Finset.mem_filter.mp hp2).2
          simp only [dif_pos h1, dif_pos h2] at he
          have := congrArg (fun p : Lat m => if h : (p j).1 < boxL m then stepLat p j h else p) he
          have h1' : (predLat p1 j h1 j).1 < boxL m := by simp [predLat]; omega
          have h2' : (predLat p2 j h2 j).1 < boxL m := by simp [predLat]; omega
          simpa [dif_pos h1', dif_pos h2', stepLat_predLat] using this)
        (fun p hp => by
          have hlt : (p j).1 < boxL m := (Finset.mem_filter.mp hp).2
          have hpos : 0 < (stepLat p j hlt j).1 := by simp [stepLat]
          refine ⟨stepLat p j hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, ?_⟩
          dsimp only; rw [dif_pos hpos, predLat_stepLat])
        (fun p hp => by
          have hpos : 0 < (p j).1 := (Finset.mem_filter.mp hp).2
          have hlt : (predLat p j hpos j).1 < boxL m := by simp [predLat]; omega
          have hstep : stepLat (if h : 0 < (p j).1 then predLat p j h else p) j
              (by rw [dif_pos hpos]; exact hlt) = p := by
            have : ∀ (q : Lat m) (hq : q = predLat p j hpos) (hlt' : (q j).1 < boxL m),
                stepLat q j hlt' = p := fun q hq hlt' => by
              subst hq; exact stepLat_predLat p j hpos
            exact this _ (dif_pos hpos) _
          have hlt_d : ((if h : 0 < (p j).1 then predLat p j h else p) j).1 < boxL m := by
            rw [dif_pos hpos]; exact hlt
          rw [dif_pos hpos, dif_pos hlt_d, hstep, dif_pos hpos, Complex.ofReal_mul, mul_assoc])
    rw [hsumG]
    have hsplit_t : (if h : (q j).1 < boxL m then
        (aWt m (toVec q) j : ℂ) * (x (ULift.up (true, stepLat q j h)) -
          ∑ p : Lat m, (gEntry m (toVec (stepLat q j h)) (toVec p) : ℂ) * f p) else 0) =
        (if h : (q j).1 < boxL m then (aWt m (toVec q) j : ℂ) * x (ULift.up (true, stepLat q j h)) else 0) -
        ∑ p : Lat m, (if h : (q j).1 < boxL m then
          ((aWt m (toVec q) j * gEntry m (toVec (stepLat q j h)) (toVec p) : ℝ) : ℂ) else 0) * f p := by
      split_ifs with hqlt
      · rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun p _ => by push_cast; ring
      · simp
    rw [hsplit_t]
    have heq_b : ∑ p : Lat m, (bEntry m j (toVec q) (toVec p) : ℂ) * f p =
        (∑ p : Lat m, (if h : (p j).1 < boxL m then
          ((gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j : ℝ) : ℂ) else 0) * f p) -
        (∑ p : Lat m, (if h : (q j).1 < boxL m then
          ((aWt m (toVec q) j * gEntry m (toVec (stepLat q j h)) (toVec p) : ℝ) : ℂ) else 0) * f p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_mul]; congr 1
      have hcomm := bEntry_eq_commutator hm j q p
      have : ((if h : (p j).1 < boxL m then
          ((gEntry m (toVec q) (toVec (stepLat p j h)) * aWt m (toVec p) j : ℝ) : ℂ) else 0) -
          (if h : (q j).1 < boxL m then
          ((aWt m (toVec q) j * gEntry m (toVec (stepLat q j h)) (toVec p) : ℝ) : ℂ) else 0)) =
          ((bEntry m j (toVec q) (toVec p) : ℝ) : ℂ) := by
        rw [← hcomm]; push_cast
        by_cases hp : (p j).1 < boxL m <;> by_cases hq : (q j).1 < boxL m <;> simp [hp, hq]
      exact this.symm
    rw [heq_b]; ring

lemma opD_commute {m : ℕ} (hm : 1 ≤ m) (i j : Fin 3) :
    Commute (opD.{u} m i) (opD.{u} m j) := by
  by_cases hij : i = j
  · subst hij; rfl
  change opD.{u} m i * opD.{u} m j = opD.{u} m j * opD.{u} m i
  ext x k; rcases k with ⟨⟨b, q⟩⟩
  change opDFun m i (opDFun m j (fun bp => x (ULift.up bp))) (b, q) =
    opDFun m j (opDFun m i (fun bp => x (ULift.up bp))) (b, q)
  cases b
  · dsimp [opDFun]
    by_cases hi : 0 < (q i).1 <;> by_cases hj : 0 < (q j).1
    · have hj' : 0 < (predLat q i hi j).1 := by simp [predLat, Ne.symm hij, hj]
      have hi' : 0 < (predLat q j hj i).1 := by simp [predLat, hij, hi]
      rw [dif_pos hi, dif_pos hj', dif_pos hj, dif_pos hi']
      have hcomm : predLat (predLat q i hi) j hj' = predLat (predLat q j hj) i hi' := by
        funext r; apply Fin.ext
        by_cases r1 : r = i
        · subst r1; simp [predLat, hij]
        · by_cases r2 : r = j
          · subst r2; simp [predLat, Ne.symm hij]
          · simp [predLat, r1, r2]
      have hs1 : stepV (toVec (predLat (predLat q i hi) j hj')) j = toVec (predLat q i hi) := by
        rw [← toVec_stepLat _ _ (by simp [predLat]; omega), stepLat_predLat]
      have hs2 : stepV (toVec (predLat q i hi)) i = toVec q := by
        rw [← toVec_stepLat _ _ (by simp [predLat]; omega), stepLat_predLat]
      have hs3 : stepV (toVec (predLat (predLat q j hj) i hi')) i = toVec (predLat q j hj) := by
        rw [← toVec_stepLat _ _ (by simp [predLat]; omega), stepLat_predLat]
      have hs4 : stepV (toVec (predLat q j hj)) j = toVec q := by
        rw [← toVec_stepLat _ _ (by simp [predLat]; omega), stepLat_predLat]
      have hwt : aWt m (toVec (predLat q i hi)) i * aWt m (toVec (predLat (predLat q i hi) j hj')) j =
          aWt m (toVec (predLat q j hj)) j * aWt m (toVec (predLat (predLat q j hj) i hi')) i := by
        unfold aWt
        rw [hs1, hs2, hs3, hs4,
            ← Real.sqrt_mul (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le),
            ← Real.sqrt_mul (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le)]
        congr 1; rw [hcomm]
        have h1 := wFn_pos hm (toVec (predLat q i hi))
        have h2 := wFn_pos hm (toVec (predLat q j hj))
        field_simp [ne_of_gt h1, ne_of_gt h2]
      rw [hcomm, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      rw [hcomm] at hwt; rw [hwt]
    · have hj' : ¬ 0 < (predLat q i hi j).1 := by simp [predLat, Ne.symm hij, hj]
      simp [hi, hj, hj']
    · have hi' : ¬ 0 < (predLat q j hj i).1 := by simp [predLat, hij, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
  · dsimp [opDFun]
    by_cases hi : (q i).1 < boxL m <;> by_cases hj : (q j).1 < boxL m
    · have hj' : (stepLat q i hi j).1 < boxL m := by simp [stepLat, Ne.symm hij, hj]
      have hi' : (stepLat q j hj i).1 < boxL m := by simp [stepLat, hij, hi]
      rw [dif_pos hi, dif_pos hj', dif_pos hj, dif_pos hi']
      have hcomm : stepLat (stepLat q i hi) j hj' = stepLat (stepLat q j hj) i hi' := by
        funext r; apply Fin.ext
        by_cases r1 : r = i
        · subst r1; simp [stepLat, hij]
        · by_cases r2 : r = j
          · subst r2; simp [stepLat, Ne.symm hij]
          · simp [stepLat, r1, r2]
      have hwt : aWt m (toVec q) i * aWt m (toVec (stepLat q i hi)) j =
          aWt m (toVec q) j * aWt m (toVec (stepLat q j hj)) i := by
        unfold aWt
        rw [← Real.sqrt_mul (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le),
            ← Real.sqrt_mul (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le)]
        congr 1
        rw [← toVec_stepLat _ _ hj', ← toVec_stepLat _ _ hi', hcomm,
            ← toVec_stepLat q i hi, ← toVec_stepLat q j hj]
        have h1 := wFn_pos hm (toVec (stepLat q i hi))
        have h2 := wFn_pos hm (toVec (stepLat q j hj))
        have h3 := wFn_pos hm (toVec q)
        field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
      rw [hcomm, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hwt]
    · have hj' : ¬ (stepLat q i hi j).1 < boxL m := by simp [stepLat, Ne.symm hij, hj]
      simp [hi, hj, hj']
    · have hi' : ¬ (stepLat q j hj i).1 < boxL m := by simp [stepLat, hij, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]

lemma opT_commute {m : ℕ} (hm : 1 ≤ m) (i j : Fin 3) :
    Commute (opT.{u} m i) (opT.{u} m j) := by
  change opT.{u} m i * opT.{u} m j = opT.{u} m j * opT.{u} m i
  rw [opT_eq_conj hm i, opT_eq_conj hm j]
  have h1 : opV.{u} m * opD.{u} m i * opVinv.{u} m * (opV.{u} m * opD.{u} m j * opVinv.{u} m) =
      opV.{u} m * (opD.{u} m i * opD.{u} m j) * opVinv.{u} m := by
    calc opV.{u} m * opD.{u} m i * opVinv.{u} m * (opV.{u} m * opD.{u} m j * opVinv.{u} m)
        = opV.{u} m * opD.{u} m i * (opVinv.{u} m * opV.{u} m) * opD.{u} m j * opVinv.{u} m := by
          simp only [mul_assoc]
      _ = opV.{u} m * (opD.{u} m i * opD.{u} m j) * opVinv.{u} m := by
          rw [opVinv_mul_opV]; simp only [mul_one, mul_assoc]
  have h2 : opV.{u} m * opD.{u} m j * opVinv.{u} m * (opV.{u} m * opD.{u} m i * opVinv.{u} m) =
      opV.{u} m * (opD.{u} m j * opD.{u} m i) * opVinv.{u} m := by
    calc opV.{u} m * opD.{u} m j * opVinv.{u} m * (opV.{u} m * opD.{u} m i * opVinv.{u} m)
        = opV.{u} m * opD.{u} m j * (opVinv.{u} m * opV.{u} m) * opD.{u} m i * opVinv.{u} m := by
          simp only [mul_assoc]
      _ = opV.{u} m * (opD.{u} m j * opD.{u} m i) * opVinv.{u} m := by
          rw [opVinv_mul_opV]; simp only [mul_one, mul_assoc]
  rw [h1, h2, (opD_commute hm i j).eq]

private lemma two_by_two_contraction {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hc : c ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2)) (x y : ℂ) :
    ‖(a : ℂ) * x‖ ^ 2 + ‖(c : ℂ) * x + (b : ℂ) * y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  have hnx : 0 ≤ x.re * x.re + x.im * x.im := by nlinarith
  have hny : 0 ≤ y.re * y.re + y.im * y.im := by nlinarith
  by_cases hb1 : 1 - b ^ 2 = 0
  · have hc0 : c = 0 := by rw [hb1, mul_zero] at hc; nlinarith
    subst hc0; nlinarith
  · have hbpos : 0 < 1 - b ^ 2 :=
      lt_of_le_of_ne (by linarith) (Ne.symm hb1)
    have hid : (1 - b ^ 2) * (x.re * x.re + x.im * x.im + (y.re * y.re + y.im * y.im) -
        ((a * x.re - 0 * x.im) * (a * x.re - 0 * x.im) + (a * x.im + 0 * x.re) * (a * x.im + 0 * x.re) +
          ((c * x.re - 0 * x.im + (b * y.re - 0 * y.im)) * (c * x.re - 0 * x.im + (b * y.re - 0 * y.im)) +
           (c * x.im + 0 * x.re + (b * y.im + 0 * y.re)) * (c * x.im + 0 * x.re + (b * y.im + 0 * y.re))))) =
        ((1 - a ^ 2) * (1 - b ^ 2) - c ^ 2) * (x.re * x.re + x.im * x.im) +
        ((c * b * x.re - (1 - b ^ 2) * y.re) ^ 2 + (c * b * x.im - (1 - b ^ 2) * y.im) ^ 2) := by
      ring
    nlinarith [sq_nonneg (c * b * x.re - (1 - b ^ 2) * y.re),
               sq_nonneg (c * b * x.im - (1 - b ^ 2) * y.im)]

private def optEval {α : Type*} (g : α → ℝ) : Option α → ℝ
  | some p => g p
  | none => 0

private lemma sum_partial_bij {α : Type*} [Fintype α]
    (partner : α → Option α) (hasCol : α → Prop) (dC : DecidablePred hasCol)
    (hinj : ∀ q1 q2 p, partner q1 = some p → partner q2 = some p → q1 = q2)
    (hiff : ∀ p, hasCol p ↔ ∃ q, partner q = some p)
    (g : α → ℝ) :
    (∑ q : α, optEval g (partner q)) =
    ∑ p : α, @ite ℝ (hasCol p) (dC p) (g p) 0 := by
  let S := Finset.univ.filter (fun q : α => (partner q).isSome)
  let T := @Finset.filter α hasCol dC Finset.univ
  let f : ∀ q ∈ S, α := fun q hq => (partner q).get (Finset.mem_filter.mp hq).2
  have hl : (∑ q : α, optEval g (partner q)) =
      ∑ q ∈ S, optEval g (partner q) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
    have h0 : (partner q).isSome = false := by
      cases hp : partner q
      · rfl
      · exfalso; exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩)
    cases hp : partner q
    · rfl
    · simp [hp] at h0
  have hr : (∑ p : α, @ite ℝ (hasCol p) (dC p) (g p) 0) = ∑ p ∈ T, g p := by
    letI : DecidablePred hasCol := dC
    exact (Finset.sum_filter hasCol g).symm
  rw [hl, hr]
  refine Finset.sum_bij f ?_ ?_ ?_ ?_
  · intro q hq
    have hs : (partner q).isSome := (Finset.mem_filter.mp hq).2
    refine (@Finset.mem_filter α hasCol dC Finset.univ (f q hq)).mpr
      ⟨Finset.mem_univ _, (hiff (f q hq)).mpr ⟨q, ?_⟩⟩
    exact (Option.some_get hs).symm
  · intro q1 hq1 q2 hq2 he
    have hs1 : (partner q1).isSome := (Finset.mem_filter.mp hq1).2
    have hs2 : (partner q2).isSome := (Finset.mem_filter.mp hq2).2
    have h1 : partner q1 = some (f q1 hq1) := (Option.some_get hs1).symm
    have h2 : partner q2 = some (f q2 hq2) := (Option.some_get hs2).symm
    rw [he] at h1
    exact hinj q1 q2 _ h1 h2
  · intro p hp
    obtain ⟨q, hqp⟩ := (hiff p).mp ((@Finset.mem_filter α hasCol dC Finset.univ p).mp hp).2
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hqp]⟩
    refine ⟨q, hqS, ?_⟩
    dsimp only [f]; simp [hqp]
  · intro q hq
    have hs : (partner q).isSome := (Finset.mem_filter.mp hq).2
    have h1 : partner q = some (f q hq) := (Option.some_get hs).symm
    rw [h1]; rfl

private def bHasRow (m : ℕ) (j : Fin 3) (q : Lat m) : Prop :=
  ∃ p : Lat m, bEntry m j (toVec q) (toVec p) ≠ 0

private def bHasCol (m : ℕ) (j : Fin 3) (p : Lat m) : Prop :=
  ∃ q : Lat m, bEntry m j (toVec q) (toVec p) ≠ 0

private def bPartner (m : ℕ) (j : Fin 3) (q : Lat m) : Option (Lat m) :=
  if h : bHasRow m j q then some (Classical.choose h) else none

private lemma bPartner_inj {m : ℕ} {j : Fin 3} {q1 q2 p : Lat m}
    (h1 : bPartner m j q1 = some p) (h2 : bPartner m j q2 = some p) : q1 = q2 := by
  have hr1 : bHasRow m j q1 := by
    by_contra hc; unfold bPartner at h1; rw [dif_neg hc] at h1; cases h1
  have hr2 : bHasRow m j q2 := by
    by_contra hc; unfold bPartner at h2; rw [dif_neg hc] at h2; cases h2
  unfold bPartner at h1 h2; rw [dif_pos hr1] at h1; rw [dif_pos hr2] at h2
  have e1 : Classical.choose hr1 = p := Option.some.inj h1
  have e2 : Classical.choose hr2 = p := Option.some.inj h2
  have hn1 := Classical.choose_spec hr1; have hn2 := Classical.choose_spec hr2
  rw [e1] at hn1; rw [e2] at hn2
  exact bEntry_unique_col hn1 hn2

private lemma bPartner_iff {m : ℕ} {j : Fin 3} (p : Lat m) :
    bHasCol m j p ↔ ∃ q : Lat m, bPartner m j q = some p := by
  constructor
  · rintro ⟨q, hne⟩; refine ⟨q, ?_⟩
    have hrq : bHasRow m j q := ⟨p, hne⟩
    unfold bPartner; rw [dif_pos hrq]; congr 1
    exact bEntry_unique_row (Classical.choose_spec hrq) hne
  · rintro ⟨q, hq⟩
    have hrq : bHasRow m j q := by
      by_contra hc; unfold bPartner at hq; rw [dif_neg hc] at hq; cases hq
    unfold bPartner at hq; rw [dif_pos hrq] at hq
    have e : Classical.choose hrq = p := Option.some.inj hq
    exact ⟨q, e ▸ Classical.choose_spec hrq⟩

private lemma bPartner_sum_eq {m : ℕ} {j : Fin 3} (g : Lat m → ℝ) :
    (∑ q : Lat m, optEval g (bPartner m j q)) =
    ∑ p : Lat m, if bHasCol m j p then g p else 0 :=
  sum_partial_bij (bPartner m j) (bHasCol m j) (fun _ => Classical.propDecidable _)
    (fun _ _ _ h1 h2 => bPartner_inj h1 h2) bPartner_iff g

private lemma sum_stepLat_le {m : ℕ} (j : Fin 3) (v : Lat m → ℂ) :
    (∑ q : Lat m, if h : (q j).1 < boxL m then ‖v (stepLat q j h)‖ ^ 2 else 0) ≤
    ∑ q : Lat m, ‖v q‖ ^ 2 := by
  let S := Finset.univ.filter (fun q : Lat m => (q j).1 < boxL m)
  let T := Finset.univ.filter (fun r : Lat m => 0 < (r j).1)
  have hl : (∑ q : Lat m, if h : (q j).1 < boxL m then ‖v (stepLat q j h)‖ ^ 2 else 0) =
      ∑ q ∈ S, (if h : (q j).1 < boxL m then ‖v (stepLat q j h)‖ ^ 2 else (0 : ℝ)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
    exact dif_neg (fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [hl]
  calc (∑ q ∈ S, (if h : (q j).1 < boxL m then ‖v (stepLat q j h)‖ ^ 2 else (0 : ℝ)))
      = ∑ r ∈ T, ‖v r‖ ^ 2 :=
        Finset.sum_bij (fun q hq => stepLat q j (Finset.mem_filter.mp hq).2)
          (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stepLat]⟩)
          (fun q1 hq1 q2 hq2 he => by
            have h1 := (Finset.mem_filter.mp hq1).2
            have h2 := (Finset.mem_filter.mp hq2).2
            have h1p : 0 < (stepLat q1 j h1 j).1 := by simp [stepLat]
            have h2p : 0 < (stepLat q2 j h2 j).1 := by simp [stepLat]
            have heq : ∀ (r1 r2 : Lat m) (hr : r1 = r2) (p1 : 0 < (r1 j).1) (p2 : 0 < (r2 j).1),
                predLat r1 j p1 = predLat r2 j p2 := fun _ _ hr _ _ => by subst hr; rfl
            have := heq _ _ he h1p h2p
            rwa [predLat_stepLat, predLat_stepLat] at this)
          (fun r hr => by
            have hpos := (Finset.mem_filter.mp hr).2
            have hlt : (predLat r j hpos j).1 < boxL m := by simp [predLat]; omega
            exact ⟨predLat r j hpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              stepLat_predLat r j hpos⟩)
          (fun q hq => by rw [dif_pos (Finset.mem_filter.mp hq).2])
    _ ≤ ∑ r : Lat m, ‖v r‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _

private lemma opT_row_ineq {m : ℕ} (hm : 1 ≤ m) (j : Fin 3)
    (u v : Lat m → ℂ) (q : Lat m) :
    ‖(∑ p : Lat m, (bEntry m j (toVec q) (toVec p) : ℂ) * u p) +
      (if h : (q j).1 < boxL m then (aWt m (toVec q) j : ℂ) * v (stepLat q j h) else 0)‖ ^ 2 +
    optEval (fun p => ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2) (bPartner m j q) ≤
    optEval (fun p => ‖u p‖ ^ 2) (bPartner m j q) +
    (if h : (q j).1 < boxL m then ‖v (stepLat q j h)‖ ^ 2 else 0) := by
  by_cases hq : bHasRow m j q
  · set p := Classical.choose hq
    have hne : bEntry m j (toVec q) (toVec p) ≠ 0 := Classical.choose_spec hq
    have hsum_q : ∑ p' : Lat m, (bEntry m j (toVec q) (toVec p') : ℂ) * u p' =
        (bEntry m j (toVec q) (toVec p) : ℂ) * u p := by
      refine Finset.sum_eq_single p (fun p' _ hne' => ?_) (fun h => absurd (Finset.mem_univ p) h)
      have hz : bEntry m j (toVec q) (toVec p') = 0 := by
        by_contra hnb; exact hne' (bEntry_unique_row hnb hne)
      rw [hz, Complex.ofReal_zero, zero_mul]
    obtain ⟨s, _, hmp, hmq, _, hqlt, hbe⟩ := bEntry_ne_zero_props hne
    have hgap_p := wFn_step_gap hm ⟨s, hmp⟩
    have hgap_q := wFn_step_gap hm ⟨s, hmq⟩
    have hwp := wFn_pos hm (toVec p); have hwq := wFn_pos hm (toVec q)
    have hc2 : bEntry m j (toVec q) (toVec p) ^ 2 ≤
        (1 - aWt m (toVec p) j ^ 2) * (1 - aWt m (toVec q) j ^ 2) := by
      rw [hbe, div_pow, Real.sq_sqrt (by positivity), aWt_sq hm, aWt_sq hm]
      have h1 : 1 - wFn m (stepV (toVec p) j) / wFn m (toVec p) =
          (wFn m (toVec p) - wFn m (stepV (toVec p) j)) / wFn m (toVec p) := by
        field_simp [ne_of_gt hwp]
      have h2 : 1 - wFn m (stepV (toVec q) j) / wFn m (toVec q) =
          (wFn m (toVec q) - wFn m (stepV (toVec q) j)) / wFn m (toVec q) := by
        field_simp [ne_of_gt hwq]
      rw [h1, h2, div_mul_div_comm, mul_comm (wFn m (toVec p)) (wFn m (toVec q))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hd0 : 0 ≤ dConst m := by unfold dConst; positivity
      nlinarith
    have ha2 : aWt m (toVec p) j ^ 2 ≤ 1 :=
      pow_le_one₀ (aWt_nonneg _ _ _) (aWt_le_one hm _ _)
    have hb2 : aWt m (toVec q) j ^ 2 ≤ 1 :=
      pow_le_one₀ (aWt_nonneg _ _ _) (aWt_le_one hm _ _)
    have h22 := two_by_two_contraction ha2 hb2 hc2 (u p) (v (stepLat q j hqlt))
    have hpart : bPartner m j q = some p := by unfold bPartner; rw [dif_pos hq]
    rw [hpart, hsum_q, dif_pos hqlt, dif_pos hqlt]; dsimp only [optEval]
    linarith only [h22]
  · have hsum_q : ∑ p' : Lat m, (bEntry m j (toVec q) (toVec p') : ℂ) * u p' = 0 :=
      Finset.sum_eq_zero fun p' _ => by
        have hz : bEntry m j (toVec q) (toVec p') = 0 := by by_contra hnb; exact hq ⟨p', hnb⟩
        rw [hz, Complex.ofReal_zero, zero_mul]
    have hpart : bPartner m j q = none := by unfold bPartner; rw [dif_neg hq]
    rw [hpart, hsum_q, zero_add]; dsimp only [optEval]; rw [add_zero]
    by_cases hqlt : (q j).1 < boxL m
    · rw [dif_pos hqlt, dif_pos hqlt, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (aWt_nonneg _ _ _), zero_add]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (aWt_nonneg _ _ _) (aWt_le_one hm _ _))
    · rw [dif_neg hqlt, dif_neg hqlt, norm_zero, zero_pow (by norm_num), zero_add]

private lemma opT_sq_ineq {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (u v : Lat m → ℂ) :
    (∑ p : Lat m, if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0) +
    (∑ q : Lat m, ‖(∑ p : Lat m, (bEntry m j (toVec q) (toVec p) : ℂ) * u p) +
      (if h : (q j).1 < boxL m then (aWt m (toVec q) j : ℂ) * v (stepLat q j h) else 0)‖ ^ 2) ≤
    (∑ p : Lat m, ‖u p‖ ^ 2) + ∑ q : Lat m, ‖v q‖ ^ 2 := by
  have hcol_sub : ∀ p : Lat m, bHasCol m j p → (p j).1 < boxL m := by
    rintro p ⟨q, hne⟩; obtain ⟨_, _, _, _, hplt, _, _⟩ := bEntry_ne_zero_props hne; exact hplt
  have hsum_ineq := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => opT_row_ineq hm j u v q
  simp only [Finset.sum_add_distrib, bPartner_sum_eq] at hsum_ineq
  have hv_le := sum_stepLat_le j v
  have h1 := le_trans hsum_ineq (add_le_add le_rfl hv_le)
  have hunm : (∑ p : Lat m, if bHasCol m j p then (0 : ℝ) else
        (if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0)) ≤
      ∑ p : Lat m, if bHasCol m j p then (0 : ℝ) else ‖u p‖ ^ 2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hc : bHasCol m j p
    · simp only [hc, if_true, le_refl]
    · simp only [hc, if_false]
      by_cases hlt : (p j).1 < boxL m
      · rw [if_pos hlt, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (aWt_nonneg _ _ _)]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (aWt_nonneg _ _ _) (aWt_le_one hm _ _))
      · rw [if_neg hlt]; exact sq_nonneg _
  have hsplit_u1 : (∑ p : Lat m, if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0) =
      (∑ p : Lat m, if bHasCol m j p then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0) +
      (∑ p : Lat m, if bHasCol m j p then 0 else if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : bHasCol m j p
    · simp only [hc, if_true, add_zero, hcol_sub p hc]
    · simp only [hc, if_false, zero_add]
  have hsplit_u2 : (∑ p : Lat m, ‖u p‖ ^ 2) =
      (∑ p : Lat m, if bHasCol m j p then ‖u p‖ ^ 2 else 0) +
      (∑ p : Lat m, if bHasCol m j p then 0 else ‖u p‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by
      by_cases hc : bHasCol m j p <;> simp only [hc, if_true, if_false, add_zero, zero_add]
  rw [hsplit_u1, hsplit_u2]
  linarith only [h1, hunm]

/-- Ray Lemma 16: `‖opT m j‖ ≤ 1`. -/
lemma opT_norm_le_one {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) : ‖opT.{u} m j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [one_mul]
  have hsq : ‖opT.{u} m j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let u : Lat m → ℂ := fun p => z (ULift.up (false, p))
    let v : Lat m → ℂ := fun q => z (ULift.up (true, q))
    have hrhs : (∑ k : KIdx.{u} m, ‖z k‖ ^ 2) =
        (∑ p : Lat m, ‖u p‖ ^ 2) + ∑ q : Lat m, ‖v q‖ ^ 2 := by
      rw [show (∑ k : KIdx.{u} m, ‖z k‖ ^ 2) = ∑ bp : Bool × Lat m, ‖z (ULift.up bp)‖ ^ 2 from
        Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, u, v, add_comm]
    have hlhs : (∑ k : KIdx.{u} m, ‖opT.{u} m j z k‖ ^ 2) =
        (∑ q : Lat m, ‖opDFun m j (fun bp => z (ULift.up bp)) (false, q)‖ ^ 2) +
        (∑ q : Lat m, ‖(∑ p : Lat m, (bEntry m j (toVec q) (toVec p) : ℂ) * u p) +
          (if h : (q j).1 < boxL m then (aWt m (toVec q) j : ℂ) * v (stepLat q j h) else 0)‖ ^ 2) := by
      have hstep : (∑ k : KIdx.{u} m, ‖opT.{u} m j z k‖ ^ 2) =
          ∑ bp : Bool × Lat m, ‖opTFun m j (fun bp => z (ULift.up bp)) bp‖ ^ 2 :=
        Fintype.sum_equiv Equiv.ulift _ _ (fun k => by rw [opT_apply]; rfl)
      rw [hstep, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
    have hfalse_eq : (∑ q : Lat m, ‖opDFun m j (fun bp => z (ULift.up bp)) (false, q)‖ ^ 2) =
        ∑ p : Lat m, (if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0) := by
      have hl : (∑ q : Lat m, ‖opDFun m j (fun bp => z (ULift.up bp)) (false, q)‖ ^ 2) =
          ∑ q ∈ Finset.univ.filter (fun q : Lat m => 0 < (q j).1),
            ‖opDFun m j (fun bp => z (ULift.up bp)) (false, q)‖ ^ 2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
        have h0 : ¬ 0 < (q j).1 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [opDFun, h0]
      have hr : (∑ p : Lat m, (if (p j).1 < boxL m then ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 else 0)) =
          ∑ p ∈ Finset.univ.filter (fun p : Lat m => (p j).1 < boxL m),
            ‖(aWt m (toVec p) j : ℂ) * u p‖ ^ 2 :=
        (Finset.sum_filter _ _).symm
      rw [hl, hr]
      refine Finset.sum_bij (fun q hq => predLat q j (Finset.mem_filter.mp hq).2)
        (fun q hq => by
          have hp : 0 < (q j).1 := (Finset.mem_filter.mp hq).2
          have hlt : (predLat q j hp j).1 < boxL m := by simp [predLat]; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        (fun q1 hq1 q2 hq2 he => by
          have h1 : 0 < (q1 j).1 := (Finset.mem_filter.mp hq1).2
          have h2 : 0 < (q2 j).1 := (Finset.mem_filter.mp hq2).2
          have h1' : (predLat q1 j h1 j).1 < boxL m := by simp [predLat]; omega
          have h2' : (predLat q2 j h2 j).1 < boxL m := by simp [predLat]; omega
          have heq : ∀ (r1 r2 : Lat m) (hr : r1 = r2) (l1 : (r1 j).1 < boxL m) (l2 : (r2 j).1 < boxL m),
              stepLat r1 j l1 = stepLat r2 j l2 := fun _ _ hr _ _ => by subst hr; rfl
          have := heq _ _ he h1' h2'
          rwa [stepLat_predLat, stepLat_predLat] at this)
        (fun p hp => by
          have hlt : (p j).1 < boxL m := (Finset.mem_filter.mp hp).2
          have hpos : 0 < (stepLat p j hlt j).1 := by simp [stepLat]
          exact ⟨stepLat p j hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩,
            predLat_stepLat p j hlt⟩)
        (fun q hq => by
          have hp : 0 < (q j).1 := (Finset.mem_filter.mp hq).2
          simp only [opDFun, dif_pos hp, u])
    rw [hlhs, hrhs, hfalse_eq]
    exact opT_sq_ineq hm j u v
  nlinarith [norm_nonneg (opT.{u} m j z), norm_nonneg z]

/-! ## Section 6: Evaluation on Basis Vectors & Final Disproof (Ray §6) -/

lemma evalOperators_conj {m : ℕ} (p : MvPolynomial (Fin 3) ℂ) (hm : 1 ≤ m) :
    OMA.S_mo_461473.evalOperators (opT.{u} m) p =
      opV.{u} m * OMA.S_mo_461473.evalOperators (opD.{u} m) p * opVinv.{u} m := by
  unfold OMA.S_mo_461473.evalOperators
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]; congr 1
  have hpow : ∀ (j : Fin 3) (k : ℕ), opT.{u} m j ^ k = opV.{u} m * opD.{u} m j ^ k * opVinv.{u} m := by
    intro j k; induction k with
    | zero => simp [opV_mul_opVinv]
    | succ k ih =>
      calc opT.{u} m j ^ (k + 1)
          = opT.{u} m j ^ k * opT.{u} m j := pow_succ _ _
        _ = (opV.{u} m * opD.{u} m j ^ k * opVinv.{u} m) *
              (opV.{u} m * opD.{u} m j * opVinv.{u} m) := by rw [ih, opT_eq_conj hm j]
        _ = opV.{u} m * opD.{u} m j ^ k * (opVinv.{u} m * opV.{u} m) *
              opD.{u} m j * opVinv.{u} m := by simp only [mul_assoc]
        _ = opV.{u} m * (opD.{u} m j ^ k * opD.{u} m j) * opVinv.{u} m := by
            rw [opVinv_mul_opV]; simp only [mul_one, mul_assoc]
        _ = opV.{u} m * opD.{u} m j ^ (k + 1) * opVinv.{u} m := by rw [← pow_succ]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one]
  rw [show (Fin.succ 1 : Fin 3) = 2 from rfl]
  rw [hpow 0 (d 0), hpow 1 (d 1), hpow 2 (d 2)]
  calc opV.{u} m * opD.{u} m 0 ^ d 0 * opVinv.{u} m *
        (opV.{u} m * opD.{u} m 1 ^ d 1 * opVinv.{u} m *
          (opV.{u} m * opD.{u} m 2 ^ d 2 * opVinv.{u} m))
      = opV.{u} m * opD.{u} m 0 ^ d 0 * (opVinv.{u} m * opV.{u} m) *
          opD.{u} m 1 ^ d 1 * (opVinv.{u} m * opV.{u} m) *
          opD.{u} m 2 ^ d 2 * opVinv.{u} m := by simp only [mul_assoc]
    _ = opV.{u} m * (opD.{u} m 0 ^ d 0 * (opD.{u} m 1 ^ d 1 * opD.{u} m 2 ^ d 2)) * opVinv.{u} m := by
        rw [opVinv_mul_opV]; simp only [mul_one, mul_assoc]

lemma opD_pow_eBasis {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (k : ℕ) (p : Lat m) :
    (opD.{u} m j ^ k) (eBasis.{u} false p) =
      if h : (p j).1 + k ≤ boxL m then
        ((Real.sqrt (wFn m (Function.update (toVec p) j ((p j).1 + k)) / wFn m (toVec p)) : ℝ) : ℂ) •
          eBasis.{u} false (Function.update p j ⟨(p j).1 + k, by omega⟩)
      else 0 := by
  induction k with
  | zero =>
    have hle : (p j).1 + 0 ≤ boxL m := by omega
    rw [pow_zero, ContinuousLinearMap.one_apply, dif_pos hle]
    have hu : Function.update (toVec p) j ((p j).1 + 0) = toVec p := by
      funext i; by_cases hi : i = j <;> simp [toVec, hi]
    have hu' : Function.update p j ⟨(p j).1 + 0, by omega⟩ = p := by
      funext i; by_cases hi : i = j <;> simp [hi]
    rw [hu, hu', div_self (ne_of_gt (wFn_pos hm _)), Real.sqrt_one]; simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih]
    by_cases hle : (p j).1 + k ≤ boxL m
    · rw [dif_pos hle, map_smul]
      set q : Lat m := Function.update p j ⟨(p j).1 + k, by omega⟩
      have happly : opD.{u} m j (eBasis.{u} false q) =
          if hlt : (q j).1 < boxL m then
            (aWt m (toVec q) j : ℂ) • eBasis.{u} false (stepLat q j hlt)
          else 0 := by
        ext ⟨⟨b, r⟩⟩
        change opDFun m j (fun bp => eBasis.{u} false q (ULift.up bp)) (b, r) = _
        cases b
        · dsimp [opDFun, eBasis]
          by_cases hlt : (q j).1 < boxL m
          · rw [dif_pos hlt]
            by_cases hpos : 0 < (r j).1
            · rw [dif_pos hpos]
              have heq : predLat r j hpos = q ↔ r = stepLat q j hlt :=
                ⟨fun h => by
                    have h1 := stepLat_predLat r j hpos
                    calc r = stepLat (predLat r j hpos) j (by simp [predLat]; omega) := h1.symm
                      _ = stepLat q j hlt := by
                        funext i; apply Fin.ext
                        have hi' := congrArg (fun x : Lat m => (x i).1) h
                        by_cases hi : i = j
                        · subst hi; simp only [stepLat, Function.update_self]; omega
                        · simp only [stepLat, Function.update_of_ne hi]; exact hi',
                 fun h => by
                    have h1 := predLat_stepLat q j hlt
                    calc predLat r j hpos = predLat (stepLat q j hlt) j (by simp [stepLat]) := by
                          funext i; apply Fin.ext
                          have hi' := congrArg (fun x : Lat m => (x i).1) h
                          by_cases hi : i = j
                          · subst hi; simp only [predLat, Function.update_self]; omega
                          · simp only [predLat, Function.update_of_ne hi]; exact hi'
                      _ = q := h1⟩
              simp only [PiLp.single_apply, Pi.single_apply, ULift.up.injEq, Prod.mk.injEq, true_and,
                PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
              by_cases hr : r = stepLat q j hlt
              · have hp' : predLat r j hpos = q := heq.mpr hr
                rw [if_pos hp', if_pos hr, hp', mul_one]
              · have hp' : predLat r j hpos ≠ q := mt heq.mp hr
                rw [if_neg hp', if_neg hr, mul_zero, mul_zero]
            · rw [dif_neg hpos]
              have hne : r ≠ stepLat q j hlt := by
                intro he; rw [he] at hpos; simp [stepLat] at hpos
              simp [EuclideanSpace.single_apply, hne]
          · rw [dif_neg hlt]
            by_cases hpos : 0 < (r j).1
            · rw [dif_pos hpos]
              have hne : predLat r j hpos ≠ q := by
                intro he; have := congrArg (fun x : Lat m => (x j).1) he
                simp only [predLat, Function.update_self] at this
                have := (r j).isLt; omega
              simp [EuclideanSpace.single_apply, hne]
            · simp [hpos]
        · by_cases hlt : (q j).1 < boxL m <;> simp [opDFun, eBasis, hlt, EuclideanSpace.single_apply]
      rw [happly]
      by_cases hle' : (p j).1 + (k + 1) ≤ boxL m
      · have hlt : (q j).1 < boxL m := by simp only [q, Function.update_self]; omega
        rw [dif_pos hlt, dif_pos hle', smul_smul]; congr 1
        · rw [← Complex.ofReal_mul]; congr 1; unfold aWt
          rw [← Real.sqrt_mul (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le)]
          congr 1
          have hq1 : toVec q = Function.update (toVec p) j ((p j).1 + k) := by
            funext i; by_cases hi : i = j <;> simp [toVec, q, hi]
          have hq2 : stepV (toVec q) j = Function.update (toVec p) j ((p j).1 + (k + 1)) := by
            funext i; by_cases hi : i = j <;> simp [stepV, toVec, q, hi]; omega
          rw [hq2, hq1]
          have hw1 := wFn_pos hm (Function.update (toVec p) j ((p j).1 + k))
          have hw2 := wFn_pos hm (toVec p)
          field_simp [ne_of_gt hw1, ne_of_gt hw2]
        · congr 1; funext i; by_cases hi : i = j <;> simp [stepLat, q, hi]; omega
      · have hlt : ¬ (q j).1 < boxL m := by simp only [q, Function.update_self]; omega
        rw [dif_neg hlt, dif_neg hle', smul_zero]
    · have hle' : ¬ (p j).1 + (k + 1) ≤ boxL m := by omega
      rw [dif_neg hle, dif_neg hle', map_zero]

/-- Ray Lemma 17. -/
lemma inner_opT_monomial {m : ℕ} (hm : 1 ≤ m) (d : Fin 3 →₀ ℕ) :
    inner ℂ (eBasis.{u} true (zeroLat m))
      ((OMA.S_mo_461473.evalOperators (opT.{u} m) (MvPolynomial.monomial d 1)) (eBasis.{u} false (zeroLat m))) =
    if ∃ s : Tri m, ∀ i : Fin 3, d i = nu m s i then (dConst m : ℂ) else 0 := by
  have hG0 : opVinv.{u} m (eBasis.{u} false (zeroLat m)) = eBasis.{u} false (zeroLat m) := by
    ext ⟨⟨b, q⟩⟩
    change opVinvFun m (fun bp => eBasis.{u} false (zeroLat m) (ULift.up bp)) (b, q) = _
    cases b
    · simp [opVinvFun]
    · simp only [opVinvFun, opGFun, eBasis, EuclideanSpace.single_apply, ULift.up.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p = zeroLat m
      · subst hp
        have hgz : gEntry m (toVec q) (toVec (zeroLat m)) = 0 := by
          by_cases hs : ∃ s : Tri m, ∀ i, toVec (zeroLat m) i + toVec q i = nu m s i
          · obtain ⟨s, hsum⟩ := hs
            rw [gEntry_eq_of_sum hsum, show toVec (zeroLat m) = 0 from rfl, phi_zero]; simp
          · rw [gEntry, dif_neg hs]
        simp [hgz]
      · simp [hp]
  have hD_mon : (opD.{u} m 0 ^ d 0 * opD.{u} m 1 ^ d 1 * opD.{u} m 2 ^ d 2) (eBasis.{u} false (zeroLat m)) =
      if h : ∀ i : Fin 3, d i ≤ boxL m then
        ((Real.sqrt (wFn m (fun i => d i)) : ℝ) : ℂ) •
          eBasis.{u} false (fun i => ⟨d i, by have := h i; omega⟩)
      else 0 := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [opD_pow_eBasis hm 2 (d 2) (zeroLat m)]
    have h02 : (zeroLat m 2).1 + d 2 = d 2 := by simp [zeroLat]
    by_cases hd2 : d 2 ≤ boxL m
    · rw [dif_pos (by omega : (zeroLat m 2).1 + d 2 ≤ boxL m), map_smul, map_smul]
      set p2 : Lat m := Function.update (zeroLat m) 2 ⟨(zeroLat m 2).1 + d 2, by omega⟩
      rw [opD_pow_eBasis hm 1 (d 1) p2]
      have h01 : (p2 1).1 + d 1 = d 1 := by simp [p2, zeroLat]
      by_cases hd1 : d 1 ≤ boxL m
      · rw [dif_pos (by omega : (p2 1).1 + d 1 ≤ boxL m), map_smul, smul_smul]
        set p1 : Lat m := Function.update p2 1 ⟨(p2 1).1 + d 1, by omega⟩
        rw [opD_pow_eBasis hm 0 (d 0) p1]
        have h00 : (p1 0).1 + d 0 = d 0 := by simp [p1, p2, zeroLat]
        by_cases hd0 : d 0 ≤ boxL m
        · rw [dif_pos (by omega : (p1 0).1 + d 0 ≤ boxL m), smul_smul]
          have hall : ∀ i : Fin 3, d i ≤ boxL m := fun i => by fin_cases i <;> assumption
          rw [dif_pos hall]
          have hlat : Function.update p1 0 ⟨(p1 0).1 + d 0, by omega⟩ =
              (fun i => ⟨d i, by have := hall i; omega⟩) := by
            funext i; fin_cases i <;> apply Fin.ext <;> simp [p1, p2, zeroLat]
          rw [hlat]; congr 1
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
          have hw0 : wFn m (toVec (zeroLat m)) = 1 := wFn_zero m
          have hw2_eq : Function.update (toVec (zeroLat m)) 2 ((zeroLat m 2).1 + d 2) = toVec p2 := by
            funext i; by_cases hi : i = 2 <;> simp [toVec, p2, hi]
          have hw1_eq : Function.update (toVec p2) 1 ((p2 1).1 + d 1) = toVec p1 := by
            funext i; by_cases hi : i = 1 <;> simp [toVec, p1, hi]
          have hw0_eq : Function.update (toVec p1) 0 ((p1 0).1 + d 0) = fun i => d i := by
            funext i; fin_cases i <;> simp [toVec, p1, p2, zeroLat]
          rw [hw0, hw2_eq, hw1_eq, hw0_eq, div_one,
              ← Real.sqrt_mul (wFn_pos hm _).le,
              ← Real.sqrt_mul (mul_nonneg (wFn_pos hm _).le (div_nonneg (wFn_pos hm _).le (wFn_pos hm _).le))]
          congr 1
          have hp1 := wFn_pos hm (toVec p1); have hp2 := wFn_pos hm (toVec p2)
          field_simp [ne_of_gt hp1, ne_of_gt hp2]
        · rw [dif_neg (by omega : ¬ (p1 0).1 + d 0 ≤ boxL m), smul_zero,
            dif_neg (fun hall => hd0 (hall 0))]
      · rw [dif_neg (by omega : ¬ (p2 1).1 + d 1 ≤ boxL m), map_zero, smul_zero,
          dif_neg (fun hall => hd1 (hall 1))]
    · rw [dif_neg (by omega : ¬ (zeroLat m 2).1 + d 2 ≤ boxL m), ContinuousLinearMap.map_zero,
        ContinuousLinearMap.map_zero, dif_neg (fun hall => hd2 (hall 2))]
  rw [evalOperators_conj _ hm, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hG0]
  have heval_mon : OMA.S_mo_461473.evalOperators (opD.{u} m) (MvPolynomial.monomial d 1) =
      opD.{u} m 0 ^ d 0 * opD.{u} m 1 ^ d 1 * opD.{u} m 2 ^ d 2 := by
    unfold OMA.S_mo_461473.evalOperators
    rw [MvPolynomial.support_monomial, if_neg (one_ne_zero : (1 : ℂ) ≠ 0), Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, one_smul]
    simp [List.ofFn_succ, mul_assoc]
  rw [heval_mon, hD_mon]
  have hinner_single : ∀ v : KSpace.{u} m,
      inner ℂ (eBasis.{u} true (zeroLat m)) v = v (ULift.up (true, zeroLat m)) := fun v => by
    simp [eBasis, EuclideanSpace.inner_single_left]
  rw [hinner_single]
  by_cases hs : ∃ s : Tri m, ∀ i : Fin 3, d i = nu m s i
  · rw [if_pos hs]; obtain ⟨s, hds⟩ := hs
    have hall : ∀ i : Fin 3, d i ≤ boxL m := fun i => by rw [hds i]; exact nu_le_boxL s i
    rw [dif_pos hall, map_smul]
    change ((Real.sqrt (wFn m (fun i => d i)) : ℝ) : ℂ) *
      opVFun m (fun bp => eBasis.{u} false (fun i => ⟨d i, by have := hall i; omega⟩) (ULift.up bp))
        (true, zeroLat m) = (dConst m : ℂ)
    simp only [opVFun, opGFun, eBasis, EuclideanSpace.single_apply, ULift.up.injEq,
      Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_add]
    have hlat_eq : (fun i : Fin 3 => (⟨d i, by have := hall i; omega⟩ : Fin (boxL m + 1))) = nuLat m s := by
      funext i; apply Fin.ext; exact hds i
    rw [hlat_eq, Finset.sum_eq_single (nuLat m s) (fun p _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [true_and, ↓reduceIte, mul_one]
    have hsum_nu : ∀ i, toVec (nuLat m s) i + toVec (zeroLat m) i = nu m s i := fun i => by
      simp [toVec, nuLat, zeroLat]
    rw [gEntry_eq_of_sum hsum_nu, show toVec (zeroLat m) = 0 from rfl, wFn_zero m, one_mul,
      show toVec (nuLat m s) = nu m s from rfl, phi_nu, Nat.cast_one, mul_one,
      show (fun i => d i) = nu m s from funext hds, ← Complex.ofReal_mul]
    congr 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr (wFn_pos hm (nu m s)))]
  · rw [if_neg hs]
    by_cases hall : ∀ i : Fin 3, d i ≤ boxL m
    · rw [dif_pos hall, map_smul]
      change ((Real.sqrt (wFn m (fun i => d i)) : ℝ) : ℂ) *
        opVFun m (fun bp => eBasis.{u} false (fun i => ⟨d i, by have := hall i; omega⟩) (ULift.up bp))
          (true, zeroLat m) = 0
      simp only [opVFun, opGFun, eBasis, EuclideanSpace.single_apply, ULift.up.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (fun i => ⟨d i, Nat.lt_succ_of_le (hall i)⟩)
        (fun p _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [true_and, ↓reduceIte, mul_one]
      have hne : ¬ ∃ s : Tri m, ∀ i,
          toVec (fun i => ⟨d i, Nat.lt_succ_of_le (hall i)⟩) i + toVec (zeroLat m) i = nu m s i := by
        rintro ⟨s, h⟩; exact hs ⟨s, fun i => by simpa [toVec, zeroLat] using h i⟩
      rw [gEntry, dif_neg hne]; simp
    · rw [dif_neg hall, map_zero]; rfl

lemma inner_opT_Pm {m : ℕ} (hm : 1 ≤ m) :
    inner ℂ (eBasis.{u} true (zeroLat m))
      ((OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))) (eBasis.{u} false (zeroLat m))) =
    ((dConst m * (m : ℝ) ^ 3 * gammaM m ^ 3 : ℝ) : ℂ) := by
  let p := lpToMv (Pm m)
  have heval_lin : inner ℂ (eBasis.{u} true (zeroLat m))
      ((OMA.S_mo_461473.evalOperators (opT.{u} m) p) (eBasis.{u} false (zeroLat m))) =
      ∑ d ∈ p.support, p.coeff d *
        (if ∃ s : Tri m, ∀ i : Fin 3, d i = nu m s i then (dConst m : ℂ) else 0) := by
    unfold OMA.S_mo_461473.evalOperators
    rw [ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_right]; congr 1
    have hmon := inner_opT_monomial.{u} hm d
    have hmeq : OMA.S_mo_461473.evalOperators (opT.{u} m) (MvPolynomial.monomial d 1) =
        (List.ofFn fun i : Fin 3 => opT.{u} m i ^ d i).prod := by
      unfold OMA.S_mo_461473.evalOperators
      rw [MvPolynomial.support_monomial, if_neg (one_ne_zero : (1 : ℂ) ≠ 0), Finset.sum_singleton,
        MvPolynomial.coeff_monomial, if_pos rfl, one_smul]
    rwa [hmeq] at hmon
  rw [heval_lin]
  let nuD (s : Tri m) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (nu m s)
  have hnuD_inj : Function.Injective nuD := fun s1 s2 h =>
    nu_injective m (funext fun i => by simpa [nuD] using congrArg (fun x => x i) h)
  have hfilt : (∑ d ∈ p.support, p.coeff d *
      (if ∃ s : Tri m, ∀ i : Fin 3, d i = nu m s i then (dConst m : ℂ) else 0)) =
      ∑ s : Tri m, p.coeff (nuD s) * (dConst m : ℂ) := by
    calc ∑ d ∈ p.support, p.coeff d *
          (if ∃ s : Tri m, ∀ i : Fin 3, d i = nu m s i then (dConst m : ℂ) else 0)
        = ∑ d ∈ p.support.filter (fun d => ∃ s : Tri m, ∀ i, d i = nu m s i),
            p.coeff d * (dConst m : ℂ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      _ = ∑ d ∈ (Finset.univ.image nuD), p.coeff d * (dConst m : ℂ) := by
          refine Finset.sum_subset ?_ ?_
          · intro d hd; obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hd).2
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, by ext i; simp [nuD, hs i]⟩
          · intro d hd hnd
            have hc : p.coeff d = 0 := by
              by_contra hne
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
              exact hnd (Finset.mem_filter.mpr
                ⟨MvPolynomial.mem_support_iff.mpr hne, s, fun i => by simp [nuD]⟩)
            simp [hc]
      _ = ∑ s : Tri m, p.coeff (nuD s) * (dConst m : ℂ) :=
          Finset.sum_image (fun a _ b _ h => hnuD_inj h)
  rw [hfilt]
  have hc_eq : ∀ s : Tri m, p.coeff (nuD s) = ((gammaM m ^ 3 : ℝ) : ℂ) := fun s => by
    rw [lpToMv_coeff _ (fun α hα i => (Pm_support_bound hα i).1),
      show (fun i : Fin 3 => (nuD s i : ℤ)) = nuZ m s by funext i; simp [nuD, nuZ]]
    exact Pm_coeff_nuZ s
  simp_rw [hc_eq, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Tri m) = m ^ 3 := by simp [Tri]; ring
  rw [hcard, nsmul_eq_mul]; push_cast; ring

/-- Ray Theorem 1: norm lower bound `√m / (12 e^(3/2))`. -/
lemma opT_Pm_norm_lower {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt m / (12 * Real.exp (3 / 2 : ℝ)) ≤
      ‖OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))‖ := by
  have hm1 : 1 ≤ m := by omega
  let x := eBasis.{u} false (zeroLat m)
  let y := eBasis.{u} true (zeroLat m)
  have hx : ‖x‖ = 1 := by simp [x, eBasis]
  have hy : ‖y‖ = 1 := by simp [y, eBasis]
  have hcs : ‖inner ℂ y ((OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))) x)‖ ≤
      ‖OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))‖ :=
    calc ‖inner ℂ y ((OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))) x)‖
        ≤ ‖y‖ * ‖(OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))) x‖ :=
          norm_inner_le_norm _ _
      _ = ‖(OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))) x‖ := by rw [hy, one_mul]
      _ ≤ ‖OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖OMA.S_mo_461473.evalOperators (opT.{u} m) (lpToMv (Pm m))‖ := by rw [hx, mul_one]
  refine le_trans ?_ hcs
  rw [inner_opT_Pm hm1, Complex.norm_real, Real.norm_of_nonneg]
  swap; · unfold dConst gammaM rhoM sigmaM; positivity
  have hγ3 : (Real.exp (-(1 / 2 : ℝ)) / Real.sqrt m) ^ 3 ≤ gammaM m ^ 3 :=
    pow_le_pow_left₀ (by positivity) (gammaM_lower hm) 3
  have hd_pos : 0 ≤ dConst m * (m : ℝ) ^ 3 := by unfold dConst; positivity
  calc Real.sqrt m / (12 * Real.exp (3 / 2 : ℝ))
      = dConst m * (m : ℝ) ^ 3 * (Real.exp (-(1 / 2 : ℝ)) / Real.sqrt m) ^ 3 := by
        unfold dConst
        have hsqrt_pos : (0 : ℝ) < Real.sqrt m := by positivity
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hsq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have hexp : Real.exp (-(1 / 2 : ℝ)) ^ 3 = (Real.exp (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
        rw [div_pow, hexp]
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hm_pos, ne_of_gt (Real.exp_pos (3 / 2 : ℝ))]
        nlinarith
    _ ≤ dConst m * (m : ℝ) ^ 3 * gammaM m ^ 3 := mul_le_mul_of_nonneg_left hγ3 hd_pos

end OMA.Mo461473

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461473.main) := by
  intro hmain
  obtain ⟨C, hC, hbound⟩ := hmain 3 le_rfl
  let K : ℝ := 12 * Real.exp (3 / 2 : ℝ)
  have hK : 0 < K := by positivity
  let m : ℕ := max 2 (Nat.ceil ((K * C) ^ 2) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hlt : C < Real.sqrt m / K := by
    have h1 : (K * C) ^ 2 < (m : ℝ) := by
      have : Nat.ceil ((K * C) ^ 2) + 1 ≤ m := le_max_right _ _
      have hc : (K * C) ^ 2 ≤ (Nat.ceil ((K * C) ^ 2) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil ((K * C) ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    rw [lt_div_iff₀ hK, mul_comm]
    have hsq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (m : ℝ), mul_nonneg hK.le (show 0 ≤ C by linarith)]
  have hsup_le : sSup {r : ℝ | ∃ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧
      r = ‖(OMA.Mo461473.lpToMv (OMA.Mo461473.Pm m)).eval z‖} ≤ 1 := by
    refine csSup_le ⟨_, 0, fun _ => by simp, rfl⟩ ?_
    rintro r ⟨z, hz, rfl⟩
    exact OMA.Mo461473.Pm_mv_norm_le_one hm1 hz
  have hupp := hbound (OMA.Mo461473.KSpace m) (OMA.Mo461473.opT m)
    (fun i => OMA.Mo461473.opT_norm_le_one hm1 i)
    (fun i j => OMA.Mo461473.opT_commute hm1 i j)
    (OMA.Mo461473.lpToMv (OMA.Mo461473.Pm m))
  have hlow := OMA.Mo461473.opT_Pm_norm_lower hm2
  have hC_nn : 0 ≤ C := by linarith
  linarith [mul_le_mul_of_nonneg_left hsup_le hC_nn]
