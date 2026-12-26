import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R2

open Filter Real
open scoped Topology

/-- Finite window sieve. In a dyadic interval one can find a run of primes
covered by the prescribed windows, visiting at least two in increasing order.
There is no bound on the number of primes in any one window. -/
def H1 : Prop := ∃ m : ℕ, ∀ β : Fin (m+2) → ℝ, (∀ i, 0 < β i ∧ β i < 1) →
    (∀ i j, i < j → 2 * β i < β j) → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (x : ℝ) (a b : ℕ) (c : ℕ → Fin (m+2)), (N : ℝ) + 1 < x ∧ N ≤ a ∧
      a ≤ b ∧ c a < c b ∧ ∀ r, a ≤ r → r ≤ b →
        x ≤ (Nat.nth Nat.Prime r : ℝ) ∧ (Nat.nth Nat.Prime r : ℝ) ≤ 2*x ∧ dist ((((Nat.nth Nat.Prime r : ℝ) - x) / log x)) (β (c r)) < ε

/-- Uniform slow variation of the logarithm on dyadic intervals. -/
def H2 : Prop := ∀ x y : ℕ → ℝ, Tendsto x atTop atTop →
    (∀ k, x k ≤ y k ∧ y k ≤ 2*x k) →
    Tendsto (fun k => log (x k) / log (y k)) atTop (𝓝 1)

lemma rise {m : ℕ} (c : ℕ → Fin m) (a b : ℕ) (hab : a ≤ b) (h : c a < c b) :
    ∃ r, a ≤ r ∧ r < b ∧ c r < c (r+1) := by
  by_contra! bad
  suffices c b ≤ c a from h.not_ge this
  clear h
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    apply le_trans (bad b hab (by omega))
    exact ih (fun r hr hrb => bad r hr (by omega))

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R1.H1 := by
  rintro ⟨m,sieve⟩ scale
  refine ⟨m, ?_⟩
  intro β hb sep
  let p : ℕ → ℝ := fun n => Nat.nth Nat.Prime n
  let offset : ℝ → ℕ → ℝ := fun x n => (p n - x) / log x
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hits : ∀ᶠ k : ℕ in atTop, ∃ i j : Fin (m+2), i < j ∧
      ∃ (x : ℝ) (r : ℕ), (k : ℝ) + 1 < x ∧ k ≤ r ∧ (x ≤ p r ∧ p r ≤ 2*x) ∧
        dist (offset x r) (β i) < e k ∧ dist (offset x (r+1)) (β j) < e k := by
    apply Eventually.of_forall
    intro k
    obtain ⟨x,a,b,c,hx,ha,hab,hc,cover⟩ := sieve β hb sep (e k) (by unfold e; positivity) k
    obtain ⟨r,hr,hrb,up⟩ := rise c a b hab hc
    obtain ⟨lo,hi,h₁⟩ := cover r hr hrb.le
    exact ⟨_,_,up,x,r,hx,ha.trans hr,⟨lo,hi⟩,h₁,(cover (r+1) (by omega) hrb).2.2⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hits.frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  obtain ⟨u,hu,h⟩ := extraction_of_frequently_atTop hj
  refine ⟨i,j,(h 0).1,?_⟩
  choose x r hx hr bounds left right using fun k => (h k).2
  have xt : Tendsto x atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)
    intro k
    change (u k : ℝ) ≤ x k
    linarith [hx k]
  have hl : Tendsto (fun k => offset (x k) (r k)) atTop (𝓝 (β i)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (left k).le) (he.comp hu.tendsto_atTop))
  have ht : Tendsto (fun k => offset (x k) (r k + 1)) atTop (𝓝 (β j)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (right k).le) (he.comp hu.tendsto_atTop))
  have lim := (ht.sub hl).mul (scale x (fun k => p (r k)) xt bounds)
  rw [mul_one] at lim
  obtain ⟨v,hv,hm⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hr hu.tendsto_atTop)
  refine ⟨r ∘ v,hm,(lim.comp hv.tendsto_atTop).congr ?_⟩
  intro k
  have hx' : 0 < log (x (v k)) := log_pos (by
    linarith [hx (v k), Nat.cast_nonneg (α := ℝ) (u (v k))])
  simp only [Function.comp_apply, offset, ← sub_div, sub_sub_sub_cancel_right,
    div_mul_div_cancel₀ hx'.ne', primeGap, p]
  rw [Nat.cast_sub ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
    (Nat.lt_succ_self (r (v k)))).le]

end OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R2
