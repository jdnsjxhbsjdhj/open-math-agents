import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Random orientation concentration (Chernoff-Hoeffding bound for uniform random orientations
of a simple graph on `Fin n`). Each undirected edge is oriented independently and uniformly
at random. For fixed `(u, i)`, the out-edges from `u` into `L i` are independent `Bernoulli(1/2)`
trials. For fixed `x ≠ y`, the directed two-paths `x → z → y` over common neighbors `z` use
pairwise disjoint pairs of edges, hence are independent `Bernoulli(1/4)` trials. A union bound
over all `n * |I|` pairs `(u, i)` and at most `n^2` pairs `(x, y)` yields a good orientation.
-/

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H2

open Finset SimpleGraph Real
open scoped Classical

/-- Hoeffding's elementary MGF bound for a `Bernoulli(p)` variable with `p ∈ (0, 1)`. -/
lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s : ℝ) :
    (1 - p) * exp (-s * p) + p * exp (s * (1 - p)) ≤ exp (s ^ 2 / 8) := by
  let u : ℝ → ℝ := fun x => 1 - p + p * exp x
  have hu_pos : ∀ x, 0 < u x := fun x => by
    dsimp [u]
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < p * exp x := mul_pos hp0 (exp_pos x)
    linarith
  have hu_deriv : ∀ x, HasDerivAt u (p * exp x) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => p * exp x) (p * exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have h12 := (hasDerivAt_const x (1 - p)).fun_add h2
    rwa [zero_add] at h12
  let f : ℝ → ℝ := fun x => x ^ 2 / 8 + x * p - Real.log (u x)
  let f' : ℝ → ℝ := fun x => x / 4 + p - (p * exp x) / u x
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := fun x => by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (x / 4) x := by
      have h1' := hsq.div_const 8
      rwa [show (2 * x / 8 : ℝ) = x / 4 by ring] at h1'
    have h2 : HasDerivAt (fun x : ℝ => x * p) p x := by
      simpa using (hasDerivAt_id x).mul_const p
    have h3 : HasDerivAt (fun x : ℝ => Real.log (u x)) ((p * exp x) / u x) x :=
      (hu_deriv x).log (hu_pos x).ne'
    exact (h1.fun_add h2).fun_sub h3
  let q : ℝ → ℝ := fun x => (p * exp x) / u x
  have hq_deriv : ∀ x, HasDerivAt q (q x * (1 - q x)) x := fun x => by
    have hnum : HasDerivAt (fun x : ℝ => p * exp x) (p * exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hdiv := hnum.fun_div (hu_deriv x) (hu_pos x).ne'
    have hval : (p * exp x * u x - p * exp x * (p * exp x)) / (u x) ^ 2 = q x * (1 - q x) := by
      have hne : u x ≠ 0 := (hu_pos x).ne'
      dsimp [q, u] at hne ⊢
      field_simp [hne]
    rwa [hval] at hdiv
  have hf'_deriv : ∀ x, HasDerivAt f' (1 / 4 - q x * (1 - q x)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    have h2 : HasDerivAt (fun _ : ℝ => p) 0 x := hasDerivAt_const x p
    have h3 := hq_deriv x
    have h12 : HasDerivAt (fun x : ℝ => x / 4 + p) (1 / 4) x := by
      simpa using h1.fun_add h2
    exact h12.fun_sub h3
  have hf'_mono : Monotone f' := by
    apply monotone_of_deriv_nonneg (fun x => (hf'_deriv x).differentiableAt)
    intro x
    rw [(hf'_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hf'_zero : f' 0 = 0 := by
    dsimp [f', u]
    have hsum : 1 - p + p * exp 0 = 1 := by simp
    rw [hsum]
    simp
  have hf_zero : f 0 = 0 := by
    dsimp [f, u]
    have hsum : 1 - p + p * exp 0 = 1 := by simp
    rw [hsum]
    simp
  have hf_nonneg : 0 ≤ f s := by
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.mpr fun x => (hf_deriv x).differentiableAt.continuousAt
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hf_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
          linarith [hf'_mono hx0, hf'_zero]
      have := hmono (Set.mem_Ici.mpr le_rfl) hs hs
      linarith [hf_zero]
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hf_cont.continuousOn
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hf_deriv x).deriv]
          have hx0 : x ≤ 0 := le_of_lt (by simpa using hx)
          linarith [hf'_mono hx0, hf'_zero]
      have := hanti hs (Set.mem_Iic.mpr le_rfl) hs
      linarith [hf_zero]
  have hlog_le : Real.log (u s) - s * p ≤ s ^ 2 / 8 := by
    dsimp [f] at hf_nonneg
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sub, Real.exp_log (hu_pos s), div_eq_mul_inv, ← Real.exp_neg] at hexp
  have hrewrite : u s * exp (-(s * p)) = (1 - p) * exp (-s * p) + p * exp (s * (1 - p)) := by
    dsimp [u]
    rw [add_mul, mul_assoc, ← Real.exp_add]
    have h1 : -(s * p) = -s * p := by ring
    have h2 : s + -s * p = s * (1 - p) := by ring
    rw [h1, h2]
  linarith

/-- One-sided Chernoff-Hoeffding bound on a product space `α → γ` for independent uniform
Bernoulli(p) indicators. -/
lemma hoeffding_prod_one_side {α γ : Type*} [Fintype α] [Fintype γ]
    (hγ : 0 < Fintype.card γ) (P : α → γ → Prop)
    {p t N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hN : 0 < N)
    (hmN : (Fintype.card α : ℝ) ≤ N)
    (hP : ∀ a, ((univ.filter fun c => P a c).card : ℝ) = p * (Fintype.card γ : ℝ))
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ((univ.filter fun τ : α → γ =>
        t ≤ σ * (((univ.filter fun a => P a (τ a)).card : ℝ) - p * (Fintype.card α : ℝ))).card : ℝ) ≤
      (Fintype.card (α → γ) : ℝ) * exp (-t ^ 2 / (N / 2)) := by
  let lam : ℝ := 4 * t / N
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let S : (α → γ) → ℝ := fun τ => ((univ.filter fun a => P a (τ a)).card : ℝ)
  let bad := univ.filter fun τ : α → γ => t ≤ σ * (S τ - p * (Fintype.card α : ℝ))
  have hmarkov : (bad.card : ℝ) * exp (lam * t) ≤
      ∑ τ : α → γ, exp (lam * σ * (S τ - p * (Fintype.card α : ℝ))) := by
    calc
      (bad.card : ℝ) * exp (lam * t)
          = ∑ _τ ∈ bad, exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ bad, exp (lam * σ * (S τ - p * (Fintype.card α : ℝ))) := by
          apply Finset.sum_le_sum
          intro τ hτ
          have hle : t ≤ σ * (S τ - p * (Fintype.card α : ℝ)) := (mem_filter.mp hτ).2
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ ∑ τ : α → γ, exp (lam * σ * (S τ - p * (Fintype.card α : ℝ))) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro τ
          exact (Real.exp_pos _).le
  have hfactor : ∀ τ : α → γ,
      exp (lam * σ * (S τ - p * (Fintype.card α : ℝ))) =
        ∏ a : α, exp (lam * σ * ((if P a (τ a) then (1 : ℝ) else 0) - p)) := by
    intro τ
    rw [← Real.exp_sum]
    congr 1
    have hS : S τ = ∑ a : α, if P a (τ a) then (1 : ℝ) else 0 := by
      dsimp [S]
      simp [Finset.sum_boole]
    rw [hS]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hmgf_sum :
      ∑ τ : α → γ, exp (lam * σ * (S τ - p * (Fintype.card α : ℝ))) ≤
        (Fintype.card (α → γ) : ℝ) * exp (N * lam ^ 2 / 8) := by
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun a (c : γ) => exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)))]
    have hterm : ∀ a : α,
        ∑ c : γ, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) ≤
          (Fintype.card γ : ℝ) * exp (lam ^ 2 / 8) := by
      intro a
      let Y := univ.filter fun c : γ => P a c
      let Z := univ.filter fun c : γ => ¬ P a c
      have hdisj : Disjoint Y Z := by
        rw [Finset.disjoint_filter]
        intro c _ h1 h2; exact h2 h1
      have hunion : Y ∪ Z = univ := by
        ext c; simp [Y, Z, em]
      have hcard_sum : Y.card + Z.card = Fintype.card γ := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have hY : (Y.card : ℝ) = p * (Fintype.card γ : ℝ) := hP a
      have hZ : (Z.card : ℝ) = (1 - p) * (Fintype.card γ : ℝ) := by
        have hcs : (Y.card : ℝ) + (Z.card : ℝ) = (Fintype.card γ : ℝ) := by exact_mod_cast hcard_sum
        linarith
      have hsplit : ∑ c : γ, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) =
          (Y.card : ℝ) * exp (lam * σ * (1 - p)) + (Z.card : ℝ) * exp (-(lam * σ) * p) := by
        rw [← hunion, Finset.sum_union hdisj]
        have sY : ∑ c ∈ Y, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) =
            (Y.card : ℝ) * exp (lam * σ * (1 - p)) := by
          have : ∀ c ∈ Y, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) =
              exp (lam * σ * (1 - p)) := fun c hc => by simp [(mem_filter.mp hc).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        have sZ : ∑ c ∈ Z, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) =
            (Z.card : ℝ) * exp (-(lam * σ) * p) := by
          have : ∀ c ∈ Z, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) =
              exp (-(lam * σ) * p) := fun c hc => by
            simp [(mem_filter.mp hc).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        rw [sY, sZ]
      rw [hsplit, hY, hZ]
      have hber := bernoulli_mgf_le hp0 hp1 (lam * σ)
      have hsq : (lam * σ) ^ 2 / 8 = lam ^ 2 / 8 := by
        calc
          (lam * σ) ^ 2 / 8 = lam ^ 2 * σ ^ 2 / 8 := by ring
          _ = lam ^ 2 * 1 / 8 := by rw [hσ]
          _ = lam ^ 2 / 8 := by ring
      rw [hsq] at hber
      have hγpos : (0 : ℝ) ≤ (Fintype.card γ : ℝ) := by positivity
      calc
        p * (Fintype.card γ : ℝ) * exp (lam * σ * (1 - p)) +
            (1 - p) * (Fintype.card γ : ℝ) * exp (-(lam * σ) * p)
            = (Fintype.card γ : ℝ) * ((1 - p) * exp (-(lam * σ) * p) + p * exp (lam * σ * (1 - p))) := by
              ring
        _ ≤ (Fintype.card γ : ℝ) * exp (lam ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left hber hγpos
    have hprod : ∏ a : α, ∑ c : γ, exp (lam * σ * ((if P a c then (1 : ℝ) else 0) - p)) ≤
        ∏ _a : α, ((Fintype.card γ : ℝ) * exp (lam ^ 2 / 8)) := by
      apply Finset.prod_le_prod
      · intro a _
        exact Finset.sum_nonneg fun c _ => (Real.exp_pos _).le
      · intro a _
        exact hterm a
    refine hprod.trans ?_
    rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
    have hcard_fun : (Fintype.card (α → γ) : ℝ) = (Fintype.card γ : ℝ) ^ Fintype.card α := by
      rw [Fintype.card_fun]
      push_cast
      rfl
    rw [hcard_fun]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hlam2 : 0 ≤ lam ^ 2 / 8 := by positivity
    calc
      (Fintype.card α : ℝ) * (lam ^ 2 / 8) ≤ N * (lam ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hmN hlam2
      _ = N * lam ^ 2 / 8 := by ring
  have hcomb : (bad.card : ℝ) * exp (lam * t) ≤
      (Fintype.card (α → γ) : ℝ) * exp (N * lam ^ 2 / 8) := hmarkov.trans hmgf_sum
  have hexp_pos : 0 < exp (lam * t) := Real.exp_pos _
  have hfinal : (bad.card : ℝ) ≤ (Fintype.card (α → γ) : ℝ) * exp (N * lam ^ 2 / 8 - lam * t) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    exact (le_div_iff₀ hexp_pos).mpr hcomb
  have hexp_eq : N * lam ^ 2 / 8 - lam * t = -t ^ 2 / (N / 2) := by
    dsimp [lam]
    field_simp [hN.ne']
    ring
  rw [hexp_eq] at hfinal
  exact hfinal

/-- Two-sided Chernoff-Hoeffding bound on a product space `α → γ`. -/
lemma hoeffding_prod {α γ : Type*} [Fintype α] [Fintype γ]
    (hγ : 0 < Fintype.card γ) (P : α → γ → Prop)
    {p t N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hN : 0 < N)
    (hmN : (Fintype.card α : ℝ) ≤ N)
    (hP : ∀ a, ((univ.filter fun c => P a c).card : ℝ) = p * (Fintype.card γ : ℝ)) :
    ((univ.filter fun τ : α → γ =>
        t ≤ |((univ.filter fun a => P a (τ a)).card : ℝ) - p * (Fintype.card α : ℝ)|).card : ℝ) ≤
      (Fintype.card (α → γ) : ℝ) * (2 * exp (-t ^ 2 / (N / 2))) := by
  let S : (α → γ) → ℝ := fun τ => ((univ.filter fun a => P a (τ a)).card : ℝ)
  let B := univ.filter fun τ : α → γ => t ≤ |S τ - p * (Fintype.card α : ℝ)|
  let B1 := univ.filter fun τ : α → γ => t ≤ (1 : ℝ) * (S τ - p * (Fintype.card α : ℝ))
  let B2 := univ.filter fun τ : α → γ => t ≤ (-1 : ℝ) * (S τ - p * (Fintype.card α : ℝ))
  have hsub : B ⊆ B1 ∪ B2 := by
    intro τ hτ
    rw [mem_union]
    have h := (mem_filter.mp hτ).2
    rcases le_abs.mp h with h1 | h2
    · left; exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
    · right; exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  have hcard : (B.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
    have hnat : B.card ≤ B1.card + B2.card := (card_le_card hsub).trans (card_union_le B1 B2)
    exact_mod_cast hnat
  have h1 := hoeffding_prod_one_side hγ P hp0 hp1 ht hN hmN hP 1 (by norm_num)
  have h2 := hoeffding_prod_one_side hγ P hp0 hp1 ht hN hmN hP (-1) (by norm_num)
  linarith

/-- Canonical ordered pair for an undirected edge. -/
def canonEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

lemma canonEdge_symm {n : ℕ} (u v : Fin n) : canonEdge u v = canonEdge v u := by
  dsimp [canonEdge]
  by_cases huv : u < v
  · have hvu : ¬ v < u := not_lt.mpr huv.le
    simp [huv, hvu]
  · by_cases hvu : v < u
    · simp [huv, hvu]
    · have heq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
      subst heq
      simp

lemma canonEdge_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    canonEdge a b = canonEdge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  dsimp [canonEdge]
  split_ifs with h1 h2 h2 <;> simp only [Prod.mk.injEq] <;> constructor
  · exact Or.inl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact fun ⟨h1', h2'⟩ => Or.inr ⟨h1', h2'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd h1 h2
    · exact ⟨rfl, rfl⟩
  · exact fun ⟨h1', h2'⟩ => Or.inr ⟨h2', h1'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd h2 h1
    · exact ⟨rfl, rfl⟩
  · exact fun ⟨h1', h2'⟩ => Or.inl ⟨h2', h1'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · have h1' : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      exact absurd h1' h2

/-- Pull back a cardinality bound through an equivalence with a product space. -/
lemma card_filter_equiv_prod {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (e : Ω ≃ A × B) (Q : A → Prop) (c : ℝ)
    (hQ : ((univ.filter Q).card : ℝ) ≤ (Fintype.card A : ℝ) * c) :
    ((univ.filter fun ω : Ω => Q (e ω).1).card : ℝ) ≤ (Fintype.card Ω : ℝ) * c := by
  have h1 : (univ.filter fun ω : Ω => Q (e ω).1).card =
      (univ.filter fun p : A × B => Q p.1).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2⟩
    · intro ω₁ _ ω₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      simpa [e.apply_symm_apply] using (mem_filter.mp hp).2
  have h2 : (univ.filter fun p : A × B => Q p.1) = (univ.filter Q) ×ˢ (univ : Finset B) := by
    ext p
    simp
  have h3 : (univ.filter fun ω : Ω => Q (e ω).1).card =
      (univ.filter Q).card * Fintype.card B := by
    rw [h1, h2, Finset.card_product, Finset.card_univ]
  have hcardΩ : (Fintype.card Ω : ℝ) = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    push_cast
    rfl
  rw [h3]
  push_cast
  rw [hcardΩ]
  have hB : (0 : ℝ) ≤ (Fintype.card B : ℝ) := by positivity
  calc
    ((univ.filter Q).card : ℝ) * (Fintype.card B : ℝ)
        ≤ ((Fintype.card A : ℝ) * c) * (Fintype.card B : ℝ) :=
          mul_le_mul_of_nonneg_right hQ hB
    _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * c := by ring

/-- Equivalence splitting `E → Bool` along an embedding `φ : K ↪ E`. -/
noncomputable def splitFun {E K : Type*} [DecidableEq E] (φ : K ↪ E) :
    (E → Bool) ≃ (K → Bool) × ({e : E // e ∉ Set.range φ} → Bool) :=
  let eqE : E ≃ K ⊕ {e : E // e ∉ Set.range φ} :=
    { toFun := fun e =>
        if h : e ∈ Set.range φ then Sum.inl (Classical.choose h) else Sum.inr ⟨e, h⟩
      invFun := Sum.elim φ Subtype.val
      left_inv := fun e => by
        by_cases h : e ∈ Set.range φ
        · simp [h, Classical.choose_spec h]
        · simp [h]
      right_inv := fun x => by
        cases x with
        | inl k =>
          have h : φ k ∈ Set.range φ := ⟨k, rfl⟩
          simp only [Sum.elim_inl, h, ↓reduceDIte]
          congr 1
          exact φ.injective (Classical.choose_spec h)
        | inr r =>
          simp [r.2] }
  (Equiv.arrowCongr eqE (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow K _ Bool)

lemma splitFun_fst {E K : Type*} [DecidableEq E] (φ : K ↪ E) (ω : E → Bool) (k : K) :
    (splitFun φ ω).1 k = ω (φ k) := by
  simp [splitFun]

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H2

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1.H2 := by
  open Finset SimpleGraph Real OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H2 in
  intro n I _ G L t ht hbudget
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u,
      fun u => Fin.elim0 u, fun x => Fin.elim0 x⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · exact h
    · exfalso
      have hge1 : (1 : ℝ) ≤ ((n * Fintype.card I + n * n : ℕ) : ℝ) := by
        have : 1 ≤ n * Fintype.card I + n * n := by nlinarith
        exact_mod_cast this
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one] at hbudget
      linarith
  let E : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  have hcanon_mem : ∀ {u v : Fin n}, G.Adj u v → canonEdge u v ∈ E := by
    intro u v huv
    dsimp [E, canonEdge]
    rcases lt_or_gt_of_ne huv.ne with h | h
    · simp [h, huv]
    · have h' : ¬ u < v := not_lt.mpr h.le
      simp [h', h, huv.symm]
  have hmem_adj : ∀ {u v : Fin n}, canonEdge u v ∈ E → G.Adj u v := by
    intro u v h
    dsimp [E, canonEdge] at h
    split_ifs at h with huv
    · exact (mem_filter.mp h).2.2
    · exact (mem_filter.mp h).2.2.symm
  let D : (E → Bool) → Fin n → Finset (Fin n) := fun ω u =>
    univ.filter fun v => ∃ h : canonEdge u v ∈ E, ω ⟨canonEdge u v, h⟩ = decide (u < v)
  have hD_asym : ∀ ω u v, v ∈ D ω u → u ∉ D ω v := by
    intro ω u v huv hvu
    obtain ⟨h1, hb1⟩ := (mem_filter.mp huv).2
    obtain ⟨h2, hb2⟩ := (mem_filter.mp hvu).2
    have hadj : G.Adj u v := hmem_adj h1
    have hsub : (⟨canonEdge u v, h1⟩ : E) = ⟨canonEdge v u, h2⟩ := Subtype.ext (canonEdge_symm u v)
    rw [hsub] at hb1
    have hdec : decide (u < v) = decide (v < u) := hb1.symm.trans hb2
    rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · have hnot : ¬ v < u := not_lt.mpr hlt.le
      simp [hlt, hnot] at hdec
    · have hnot : ¬ u < v := not_lt.mpr hlt.le
      simp [hlt, hnot] at hdec
  have hD_cover : ∀ ω u v, (v ∈ D ω u ∨ u ∈ D ω v) ↔ G.Adj u v := by
    intro ω u v
    constructor
    · rintro (h | h)
      · exact hmem_adj (mem_filter.mp h).2.choose
      · exact (hmem_adj (mem_filter.mp h).2.choose).symm
    · intro huv
      have h1 : canonEdge u v ∈ E := hcanon_mem huv
      have h2 : canonEdge v u ∈ E := hcanon_mem huv.symm
      have hsub : (⟨canonEdge u v, h1⟩ : E) = ⟨canonEdge v u, h2⟩ := Subtype.ext (canonEdge_symm u v)
      rcases lt_or_gt_of_ne huv.ne with hlt | hlt
      · have hnot : ¬ v < u := not_lt.mpr hlt.le
        cases hb : ω ⟨canonEdge u v, h1⟩
        · right
          refine mem_filter.mpr ⟨mem_univ _, h2, ?_⟩
          rw [← hsub, hb]
          simp [hnot]
        · left
          refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
          rw [hb]
          simp [hlt]
      · have hnot : ¬ u < v := not_lt.mpr hlt.le
        cases hb : ω ⟨canonEdge u v, h1⟩
        · left
          refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
          rw [hb]
          simp [hnot]
        · right
          refine mem_filter.mpr ⟨mem_univ _, h2, ?_⟩
          rw [← hsub, hb]
          simp [hlt]
  let rate : ℝ := 2 * exp (-t ^ 2 / ((n : ℝ) / 2))
  let bad1 : Fin n → I → Finset (E → Bool) := fun u i =>
    univ.filter fun ω =>
      t ≤ |((D ω u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2|
  let bad2 : Fin n → Fin n → Finset (E → Bool) := fun x y =>
    univ.filter fun ω =>
      t ≤ |((univ.filter fun z => z ∈ D ω x ∧ y ∈ D ω z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4|
  -- Bound 1: single-edge out-degrees into L i
  have hbad1 : ∀ u i, ((bad1 u i).card : ℝ) ≤ (Fintype.card (E → Bool) : ℝ) * rate := by
    intro u i
    let K := G.neighborFinset u ∩ L i
    have hK_adj : ∀ v : K, G.Adj u v.1 := fun v =>
      (G.mem_neighborFinset u v.1).mp (mem_inter.mp v.2).1
    let φ : K ↪ E :=
      ⟨fun v => ⟨canonEdge u v.1, hcanon_mem (hK_adj v)⟩, fun v₁ v₂ h => by
        have heq : canonEdge u v₁.1 = canonEdge u v₂.1 := congrArg Subtype.val h
        have h1 := (canonEdge_eq_iff (hK_adj v₁).ne (hK_adj v₂).ne).mp heq
        rcases h1 with ⟨_, hvv⟩ | ⟨huv, _⟩
        · exact Subtype.ext hvv
        · exact absurd huv (hK_adj v₂).ne⟩
    let P : K → Bool → Prop := fun v b => b = decide (u < v.1)
    have hP : ∀ v : K, ((univ.filter fun b : Bool => P v b).card : ℝ) =
        (1 / 2 : ℝ) * (Fintype.card Bool : ℝ) := by
      intro v
      have hc : (univ.filter fun b : Bool => b = decide (u < v.1)).card = 1 := by
        cases decide (u < v.1) <;> decide
      rw [hc, Fintype.card_bool]
      norm_num
    have hKn : (Fintype.card K : ℝ) ≤ (n : ℝ) := by
      have : K.card ≤ n := by
        simpa [Fintype.card_fin] using (card_le_univ K)
      rw [Fintype.card_coe]
      exact_mod_cast this
    have hhoef := hoeffding_prod (α := K) (γ := Bool) (by simp) P
      (p := 1 / 2) (t := t) (N := (n : ℝ)) (by norm_num) (by norm_num) ht_pos hN_pos hKn
      (by convert hP)
    let Q : (K → Bool) → Prop := fun τ =>
      t ≤ |((univ.filter fun v : K => P v (τ v)).card : ℝ) - (1 / 2 : ℝ) * (Fintype.card K : ℝ)|
    have hpull := card_filter_equiv_prod (splitFun φ) Q rate (by convert hhoef)
    have hmatch : bad1 u i = univ.filter fun ω : E → Bool => Q (splitFun φ ω).1 := by
      ext ω
      simp only [bad1, Q, mem_filter, mem_univ, true_and]
      have hcard_eq : (D ω u ∩ L i).card = (univ.filter fun v : K => P v ((splitFun φ ω).1 v)).card := by
        refine Finset.card_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_
        · have hvD := (mem_inter.mp hv).1
          have hvL := (mem_inter.mp hv).2
          have hadj := hmem_adj (mem_filter.mp hvD).2.choose
          exact mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hvL⟩
        · intro v hv
          simp only [mem_filter, mem_univ, true_and, P, splitFun_fst]
          obtain ⟨hmem, hval⟩ := (mem_filter.mp (mem_inter.mp hv).1).2
          exact hval
        · intro v₁ _ v₂ _ h
          exact congrArg Subtype.val h
        · intro v hv
          refine ⟨v.1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcanon_mem (hK_adj v), ?_⟩,
            (mem_inter.mp v.2).2⟩, Subtype.eta v v.2⟩
          have hP' := (mem_filter.mp hv).2
          dsimp only [P] at hP'
          rw [splitFun_fst] at hP'
          exact hP'
      rw [hcard_eq, Fintype.card_coe]
      have hdiv : ((K.card : ℝ) / 2) = (1 / 2 : ℝ) * (K.card : ℝ) := by ring
      rw [hdiv]
    rw [hmatch]
    exact hpull
  -- Bound 2: directed two-paths x → z → y for x ≠ y
  have hbad2 : ∀ x y, x ≠ y → ((bad2 x y).card : ℝ) ≤ (Fintype.card (E → Bool) : ℝ) * rate := by
    intro x y hxy
    let C := G.neighborFinset x ∩ G.neighborFinset y
    have hCx : ∀ z : C, G.Adj x z.1 := fun z =>
      (G.mem_neighborFinset x z.1).mp (mem_inter.mp z.2).1
    have hCy : ∀ z : C, G.Adj z.1 y := fun z =>
      ((G.mem_neighborFinset y z.1).mp (mem_inter.mp z.2).2).symm
    let φ : C × Bool ↪ E :=
      ⟨fun p => if p.2 then ⟨canonEdge p.1.1 y, hcanon_mem (hCy p.1)⟩
                else ⟨canonEdge x p.1.1, hcanon_mem (hCx p.1)⟩, by
        rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ h
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          rcases (canonEdge_eq_iff (hCx z₁).ne (hCx z₂).ne).mp h with ⟨_, hzz⟩ | ⟨hxz, _⟩
          · exact Prod.ext (Subtype.ext hzz) rfl
          · exact absurd hxz (hCx z₂).ne
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          rcases (canonEdge_eq_iff (hCx z₁).ne (hCy z₂).ne).mp h with ⟨hxz, _⟩ | ⟨hxy', _⟩
          · exact absurd hxz (hCx z₂).ne
          · exact absurd hxy' hxy
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          rcases (canonEdge_eq_iff (hCy z₁).ne (hCx z₂).ne).mp h with ⟨hzx, _⟩ | ⟨_, hyx⟩
          · exact absurd hzx.symm (hCx z₁).ne
          · exact absurd hyx.symm hxy
        · simp only [↓reduceIte, Subtype.mk.injEq] at h
          rcases (canonEdge_eq_iff (hCy z₁).ne (hCy z₂).ne).mp h with ⟨hzz, _⟩ | ⟨_, hyz⟩
          · exact Prod.ext (Subtype.ext hzz) rfl
          · exact absurd hyz.symm (hCy z₂).ne⟩
    let P : C → Bool × Bool → Prop := fun z b => b.1 = decide (x < z.1) ∧ b.2 = decide (z.1 < y)
    have hP : ∀ z : C, ((univ.filter fun b : Bool × Bool => P z b).card : ℝ) =
        (1 / 4 : ℝ) * (Fintype.card (Bool × Bool) : ℝ) := by
      intro z
      have hc : (univ.filter fun b : Bool × Bool =>
          b.1 = decide (x < z.1) ∧ b.2 = decide (z.1 < y)).card = 1 := by
        cases decide (x < z.1) <;> cases decide (z.1 < y) <;> decide
      rw [hc, Fintype.card_prod, Fintype.card_bool]
      norm_num
    have hCn : (Fintype.card C : ℝ) ≤ (n : ℝ) := by
      have : C.card ≤ n := by
        simpa [Fintype.card_fin] using (card_le_univ C)
      rw [Fintype.card_coe]
      exact_mod_cast this
    have hhoef := hoeffding_prod (α := C) (γ := Bool × Bool) (by simp) P
      (p := 1 / 4) (t := t) (N := (n : ℝ)) (by norm_num) (by norm_num) ht_pos hN_pos hCn
      (by convert hP)
    let pairEquiv : (C × Bool → Bool) ≃ (C → Bool × Bool) :=
      { toFun := fun f z => (f (z, false), f (z, true))
        invFun := fun g p => if p.2 then (g p.1).2 else (g p.1).1
        left_inv := fun f => by ext ⟨z, b⟩; cases b <;> rfl
        right_inv := fun g => by ext z <;> rfl }
    let e : (E → Bool) ≃ (C → Bool × Bool) × ({e : E // e ∉ Set.range φ} → Bool) :=
      (splitFun φ).trans (Equiv.prodCongr pairEquiv (Equiv.refl _))
    let Q : (C → Bool × Bool) → Prop := fun τ =>
      t ≤ |((univ.filter fun z : C => P z (τ z)).card : ℝ) - (1 / 4 : ℝ) * (Fintype.card C : ℝ)|
    have hpull := card_filter_equiv_prod e Q rate (by convert hhoef)
    have hmatch : bad2 x y = univ.filter fun ω : E → Bool => Q (e ω).1 := by
      ext ω
      simp only [bad2, Q, mem_filter, mem_univ, true_and]
      have hcard_eq : (univ.filter fun z : Fin n => z ∈ D ω x ∧ y ∈ D ω z).card =
          (univ.filter fun z : C => P z ((e ω).1 z)).card := by
        refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ ?_ ?_
        · obtain ⟨hzx, hyz⟩ := (mem_filter.mp hz).2
          have h1 := hmem_adj (mem_filter.mp hzx).2.choose
          have h2 := hmem_adj (mem_filter.mp hyz).2.choose
          exact mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr h1, (G.mem_neighborFinset y z).mpr h2.symm⟩
        · intro z hz
          obtain ⟨hzx, hyz⟩ := (mem_filter.mp hz).2
          obtain ⟨_, hb1⟩ := (mem_filter.mp hzx).2
          obtain ⟨_, hb2⟩ := (mem_filter.mp hyz).2
          simp only [mem_filter, mem_univ, true_and, P, e, Equiv.trans_apply,
            Equiv.prodCongr_apply, Prod.map_fst, pairEquiv, Equiv.coe_fn_mk, splitFun_fst]
          exact ⟨hb1, hb2⟩
        · intro z₁ _ z₂ _ h
          exact congrArg Subtype.val h
        · intro z hz
          have hP' := (mem_filter.mp hz).2
          simp only [P, e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
            pairEquiv, Equiv.coe_fn_mk, splitFun_fst] at hP'
          refine ⟨z.1, mem_filter.mpr ⟨mem_univ _,
            mem_filter.mpr ⟨mem_univ _, hcanon_mem (hCx z), hP'.1⟩,
            mem_filter.mpr ⟨mem_univ _, hcanon_mem (hCy z), hP'.2⟩⟩, Subtype.eta z z.2⟩
      rw [hcard_eq, Fintype.card_coe]
      have hdiv : ((C.card : ℝ) / 4) = (1 / 4 : ℝ) * (C.card : ℝ) := by ring
      rw [hdiv]
    rw [hmatch]
    exact hpull
  -- Union bound over all bad events
  let Bad1 : Finset (E → Bool) := (univ : Finset (Fin n × I)).biUnion fun p => bad1 p.1 p.2
  let Bad2 : Finset (E → Bool) :=
    ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).biUnion fun p => bad2 p.1 p.2
  let Bad : Finset (E → Bool) := Bad1 ∪ Bad2
  have hBad1 : (Bad1.card : ℝ) ≤
      ((n * Fintype.card I : ℕ) : ℝ) * ((Fintype.card (E → Bool) : ℝ) * rate) := by
    have hnat := Finset.card_biUnion_le (s := (univ : Finset (Fin n × I))) (t := fun p => bad1 p.1 p.2)
    have hr : (Bad1.card : ℝ) ≤ ∑ p : Fin n × I, ((bad1 p.1 p.2).card : ℝ) := by
      exact_mod_cast hnat
    refine hr.trans ?_
    calc
      ∑ p : Fin n × I, ((bad1 p.1 p.2).card : ℝ)
          ≤ ∑ _p : Fin n × I, ((Fintype.card (E → Bool) : ℝ) * rate) :=
            Finset.sum_le_sum fun p _ => hbad1 p.1 p.2
      _ = ((n * Fintype.card I : ℕ) : ℝ) * ((Fintype.card (E → Bool) : ℝ) * rate) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hBad2 : (Bad2.card : ℝ) ≤
      ((n * n : ℕ) : ℝ) * ((Fintype.card (E → Bool) : ℝ) * rate) := by
    let P2 := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
    have hnat := Finset.card_biUnion_le (s := P2) (t := fun p => bad2 p.1 p.2)
    have hr : (Bad2.card : ℝ) ≤ ∑ p ∈ P2, ((bad2 p.1 p.2).card : ℝ) := by
      exact_mod_cast hnat
    refine hr.trans ?_
    have hP2le : (P2.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      have : P2.card ≤ n * n := by
        have h := Finset.card_filter_le (univ : Finset (Fin n × Fin n)) (fun p => p.1 ≠ p.2)
        simpa [Fintype.card_prod, Fintype.card_fin] using h
      exact_mod_cast this
    calc
      ∑ p ∈ P2, ((bad2 p.1 p.2).card : ℝ)
          ≤ ∑ _p ∈ P2, ((Fintype.card (E → Bool) : ℝ) * rate) :=
            Finset.sum_le_sum fun p hp => hbad2 p.1 p.2 (mem_filter.mp hp).2
      _ = (P2.card : ℝ) * ((Fintype.card (E → Bool) : ℝ) * rate) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n * n : ℕ) : ℝ) * ((Fintype.card (E → Bool) : ℝ) * rate) := by
            apply mul_le_mul_of_nonneg_right hP2le
            dsimp [rate]
            positivity
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card (E → Bool) : ℝ) := by
    have hcu : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad1 Bad2
    have hposΩ : (0 : ℝ) < (Fintype.card (E → Bool) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      positivity
    have hsum : (Bad.card : ℝ) ≤
        (((n * Fintype.card I + n * n : ℕ) : ℝ) * rate) * (Fintype.card (E → Bool) : ℝ) := by
      have hcast : ((n * Fintype.card I + n * n : ℕ) : ℝ) =
          ((n * Fintype.card I : ℕ) : ℝ) + ((n * n : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      linarith
    have hmul_lt : (((n * Fintype.card I + n * n : ℕ) : ℝ) * rate) * (Fintype.card (E → Bool) : ℝ) <
        1 * (Fintype.card (E → Bool) : ℝ) := by
      apply mul_lt_mul_of_pos_right _ hposΩ
      dsimp [rate]
      linarith
    linarith
  have hBad_nat : Bad.card < (univ : Finset (E → Bool)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hBad_lt
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_nat
  refine ⟨D ω, hD_asym ω, hD_cover ω, ?_, ?_⟩
  · intro u i
    by_contra hge
    push Not at hge
    apply hω
    exact mem_union_left _ (mem_biUnion.mpr ⟨(u, i), mem_univ _, mem_filter.mpr ⟨mem_univ _, hge⟩⟩)
  · intro x y hxy
    by_contra hge
    push Not at hge
    apply hω
    exact mem_union_right _ (mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy⟩,
      mem_filter.mpr ⟨mem_univ _, hge⟩⟩)
