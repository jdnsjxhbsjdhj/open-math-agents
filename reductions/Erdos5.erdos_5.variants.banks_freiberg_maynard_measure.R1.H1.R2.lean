import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R2

open Filter Real Erdos5
open scoped Topology

private lemma rise (c : ℕ → Fin 9) (a b : ℕ) (hab : a < b) (h : c a < c b) :
    ∃ t : ℕ, a ≤ t ∧ t < b ∧ c t < c (t+1) := by
  by_contra! hn
  have aux : ∀ t : ℕ, a ≤ t → t ≤ b → c t ≤ c a := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun hb => (hn t ht hb).trans (ih (by omega))
  exact h.not_ge (aux b hab.le le_rfl)

-- Sieve input: in a segment of the prime sequence all primes are confined
-- to nine shrinking windows, with at least two ordered windows occupied.
def H1 : Prop := ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → StrictMono β →
    ∃ X r : ℕ → ℝ, Tendsto X atTop atTop ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k : ℕ, ∃ a b : ℕ, ∃ c : ℕ → Fin 9, k ≤ a ∧ a < b ∧ c a < c b ∧
        ∀ t : ℕ, a ≤ t → t ≤ b →
          |((Nat.nth Nat.Prime t : ℝ) - X k) / log (X k) - β (c t)| ≤ r k

-- Elementary change of scale for points within O(log X) of X.
def H2 : Prop := ∀ X Y : ℕ → ℝ, ∀ d : ℝ, Tendsto X atTop atTop →
    Tendsto (fun k => (Y k - X k) / log (X k)) atTop (𝓝 d) →
    Tendsto (fun k => log (X k) / log (Y k)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1.H1 := by
  intro sieve scale β hβ hm
  obtain ⟨X,r,hX,hr,hw⟩ := sieve β hβ hm
  choose a b c ha hab hc cover using hw
  choose t ht tb inc using fun k => rise (c k) (a k) (b k) (hab k) (hc k)
  have freq : ∃ᶠ k in atTop, ∃ i j : Fin 9, c k (t k) = i ∧ c k (t k + 1) = j :=
    Eventually.frequently (Eventually.of_forall fun _ => ⟨_,_,rfl,rfl⟩)
  obtain ⟨i,hi⟩ := frequently_exists.mp freq
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hj
  have hij := inc (φ 0)
  rw [(he 0).1,(he 0).2] at hij
  let u := t ∘ φ
  have hu : ∀ k, k ≤ u k := fun k => (hφ.id_le k).trans ((ha _).trans (ht _))
  obtain ⟨ψ,hψ,hs⟩ := strictMono_subseq_of_id_le hu
  refine ⟨i,j,hij,u ∘ ψ,hs,?_⟩
  let P := fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)
  let Z := X ∘ φ
  have window (v : ℕ → ℕ) (l : Fin 9)
      (hv : ∀ k, a (φ k) ≤ v k ∧ v k ≤ b (φ k) ∧ c (φ k) (v k) = l) :
      Tendsto (fun k => (P (v k) - Z k) / log (Z k)) atTop (𝓝 (β l)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(hr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq]
    obtain ⟨hl,hh,eq⟩ := hv k
    rw [← eq]
    exact (cover _ _ hl hh).trans_lt hk
  have left := window u i (fun k => ⟨ht _,(tb _).le,(he k).1⟩)
  have right := window (fun k => u k + 1) j
    (fun k => ⟨(ht _).trans (Nat.le_succ _),tb _,(he k).2⟩)
  have lim := (right.sub left).mul (scale Z (P ∘ u) _ (hX.comp hφ.tendsto_atTop) left)
  rw [mul_one] at lim
  apply (lim.comp hψ.tendsto_atTop).congr'
  filter_upwards [((hX.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).eventually
    (eventually_gt_atTop 1)] with k hk
  have hz : log (Z (ψ k)) ≠ 0 := (Real.log_pos hk).ne'
  have hp : Nat.nth Nat.Prime (u (ψ k)) ≤ Nat.nth Nat.Prime (u (ψ k) + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ _)
  simp only [Function.comp_apply, primeGap, Nat.cast_sub hp, P, ← sub_div, sub_sub_sub_cancel_right]
  exact div_mul_div_cancel₀ hz

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R2
