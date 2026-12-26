import FormalConjectures.ErdosProblems.«554»

-- Reduction Erdos554.erdos_554.R3 of Erdős Problem 554 — erdos 554
-- Credit: @Ethant35
/-! # Local deletion with several lost colours per vertex

Author Ethan. The neighbourhood weight method is due to Axenovich,
Cames van Batenburg, Janzer, Michel and Rundström, arXiv:2510.17981,
Lemma 2.1. Here a surviving vertex may lose its own set of r colours.
Each lost colour compensates a factor b of deleted weight, so the
allowed cost of deleting a boundary grows as b^r. The cap r ≤ √k keeps
this a local question even for large k. The single-colour argument
does not give the required scale for the shortest odd cycles.

H1 is the triangle lower bound of Ten advances in mathematics and
theoretical computer science (2026), Chapter 9, in asymptotic form.
H2 is the open structural input. It asks only about colour incidences
and neighbourhoods in a weighted induced subgraph.
-/

namespace OMA.R_Erdos554_erdos_554_R3


open Finset Filter SimpleGraph
open scoped Topology

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ k : ℕ in atTop, ∃ b : ℕ, 2 ≤ b ∧
    (b : ℝ) * (Real.log k)^2 ≤ (k : ℝ) ^ (1 / 3 : ℝ) ∧
    ∀ (N : ℕ) (C : TopEdgeLabeling (Fin N) (Fin k)),
      (∀ i, ¬ (cycleGraph (2*n+1)).IsContained (C.labelGraph i)) →
      ∀ U : Finset (Fin N), 2 ≤ U.card → ∀ w : Fin N → ℕ, (∀ v ∈ U, 0 < w v) →
      ∃ (r : ℕ) (S T : Finset (Fin N)), 0 < r ∧ r ≤ Nat.sqrt k ∧
        S.Nonempty ∧ T.Nonempty ∧ S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧
        (∀ v ∈ S, ∃ D : Finset (Fin k), r ≤ D.card ∧ ∀ i ∈ D,
          (∃ x ∈ U, (C.labelGraph i).Adj v x) ∧
          ∀ x ∈ U, (C.labelGraph i).Adj v x → x ∈ T) ∧
        (∑ v ∈ T, w v) + (∑ v ∈ S, w v) ≤ b^r * ∑ v ∈ S, w v

/-- An induced subgraph can be charged for all the surviving vertices
that lose colours at once, even if their lost palettes differ. -/
lemma charge {N k b : ℕ} (hb : 1 ≤ b)
    (P : Finset (Fin N) → Fin N → Finset (Fin k))
    (hmono : ∀ U V, U ⊆ V → ∀ v, P U v ⊆ P V v)
    (w : Finset (Fin N) → Fin N → ℕ) (hw : ∀ U v, w U v = b^(k-(P U v).card))
    {U S T : Finset (Fin N)} {r : ℕ} (hs : S ⊆ U) (ht : T ⊆ U)
    (hst : Disjoint S T)
    (hloss : ∀ v ∈ S, (P (U \ T) v).card + r ≤ (P U v).card)
    (hcost : (∑ v ∈ T, w U v) + (∑ v ∈ S, w U v) ≤ b^r * ∑ v ∈ S, w U v) :
    (∑ v ∈ U, w U v) ≤ ∑ v ∈ U \ T, w (U \ T) v := by
  have hsu : S ⊆ U \ T :=
    fun _ h => mem_sdiff.mpr ⟨hs h,disjoint_left.mp hst h⟩
  have hinc : b ^ r * (∑ v ∈ S, w U v) ≤ ∑ v ∈ S, w (U \ T) v := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [hw,hw,← pow_add]
    have hk := card_le_univ (P U v)
    rw [Fintype.card_fin] at hk
    have h := hloss v hv
    exact Nat.pow_le_pow_right hb (by omega)
  have hrest : (∑ v ∈ (U \ T) \ S, w U v) ≤
      ∑ v ∈ (U \ T) \ S, w (U \ T) v := by
    refine sum_le_sum fun v _ => ?_
    rw [hw,hw]
    exact Nat.pow_le_pow_right hb (Nat.sub_le_sub_left
      (card_le_card (hmono _ _ sdiff_subset v)) _)
  have ha := sum_sdiff (f:=w U) ht
  have hc := sum_sdiff (f:=w U) hsu
  have hd := sum_sdiff (f:=w (U \ T)) hsu
  omega

lemma localBound {N k b : ℕ} (hb : 1 ≤ b) (C : TopEdgeLabeling (Fin N) (Fin k))
    (hlocal : ∀ U : Finset (Fin N), 2 ≤ U.card →
      ∀ w : Fin N → ℕ, (∀ v ∈ U, 0 < w v) →
      ∃ (r : ℕ) (S T : Finset (Fin N)), 0 < r ∧ r ≤ Nat.sqrt k ∧
        S.Nonempty ∧ T.Nonempty ∧ S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧
        (∀ v ∈ S, ∃ D : Finset (Fin k), r ≤ D.card ∧ ∀ i ∈ D,
          (∃ x ∈ U, (C.labelGraph i).Adj v x) ∧
          ∀ x ∈ U, (C.labelGraph i).Adj v x → x ∈ T) ∧
        (∑ v ∈ T, w v) + (∑ v ∈ S, w v) ≤ b^r * ∑ v ∈ S, w v) :
    N ≤ b^k := by
  classical
  let P := fun U : Finset (Fin N) => fun v : Fin N =>
    univ.filter fun i : Fin k => ∃ x ∈ U, (C.labelGraph i).Adj v x
  let w := fun U v => b ^ (k - (P U v).card)
  have hmono : ∀ U V, U ⊆ V → ∀ v, P U v ⊆ P V v := by
    intro U V h v i hi
    obtain ⟨hu,x,hx,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hu,x,h hx,hc⟩
  have htot : ∀ U : Finset (Fin N), (∑ v ∈ U, w U v) ≤ b ^ k := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases hsmall : U.card < 2
      · rcases (show U.card = 0 ∨ U.card = 1 by omega) with h | h
        · rw [card_eq_zero.mp h, sum_empty]
          exact Nat.zero_le _
        obtain ⟨v, rfl⟩ := card_eq_one.mp h
        rw [sum_singleton]
        exact Nat.pow_le_pow_right hb (Nat.sub_le _ _)
      obtain ⟨r,S,T,_,_,_,htne,hs,ht,hst,hl,hcost⟩ :=
        hlocal U (le_of_not_gt hsmall) (w U) (fun _ _ => Nat.pow_pos hb)
      have hloss : ∀ v ∈ S, (P (U \ T) v).card + r ≤ (P U v).card := by
        intro v hv
        obtain ⟨D,hD,hd⟩ := hl v hv
        have hsub : D ⊆ P U v := fun i hi => mem_filter.mpr ⟨mem_univ _,(hd i hi).1⟩
        have hdis : Disjoint (P (U \ T) v) D := by
          refine disjoint_left.mpr ?_
          intro i hi hi'
          obtain ⟨_,x,hx,hc⟩ := mem_filter.mp hi
          obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
          exact hn ((hd i hi').2 x hu hc)
        have hcard := card_le_card (union_subset (hmono (U \ T) U sdiff_subset v) hsub)
        rw [card_union_of_disjoint hdis] at hcard
        omega
      exact (charge hb P hmono w (fun _ _ => rfl) hs ht hst hloss hcost).trans
        (ih _ (sdiff_ssubset ht htne))
  calc
    _ = ∑ _v : Fin N, 1 := by simp
    _ ≤ ∑ v ∈ univ, w univ v := sum_le_sum fun _ _ => Nat.pow_pos hb
    _ ≤ _ := htot univ


lemma compare {b k : ℕ} {c : ℝ} (hc : 0 < c)
    (hlog : 2 / c ≤ Real.log k)
    (hsize : (b : ℝ) * (Real.log k)^2 ≤ (k : ℝ) ^ (1/3 : ℝ)) :
    (2 * (b : ℝ)) ^ k ≤ (c * (k : ℝ) ^ (1/3 : ℝ) / Real.log k) ^ k := by
  have hl : 0 < Real.log k := lt_of_lt_of_le (by positivity) hlog
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ hl).mpr
  calc
    _ = 2 * ((b : ℝ) * Real.log k) := by ring
    _ ≤ (Real.log k * c) * (b * Real.log k) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlog) (by positivity)
    _ = c * (b * (Real.log k)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize hc.le

theorem main : H1 → H2 → type_of% @Erdos554.erdos_554 := by
  rintro ⟨c,hc,htri⟩ hcyc n hn
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2/c))
  have hzero : Tendsto (fun k : ℕ => 2 * (1/2 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [htri,hcyc n hn,hlog] with k hl hstep hlarge
  obtain ⟨b,hb,hsize,hlocal⟩ := hstep
  have hupper : multicolourGraphRamsey k (cycleGraph (2*n+1)) ≤ b^k+1 := by
    apply Nat.sInf_le
    intro C
    by_contra hno
    have := localBound (by omega : 1 ≤ b) C (hlocal _ _ (fun i hi => hno ⟨i,hi⟩))
    omega
  have hlow := (compare hc hlarge hsize).trans hl
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hbpos : 0 < (b : ℝ) := by linarith
  have htop : (multicolourGraphRamsey k (cycleGraph (2*n+1)) : ℝ) ≤
      2 * (b : ℝ)^k := by
    have hu : (multicolourGraphRamsey k (cycleGraph (2*n+1)) : ℝ) ≤
        (b : ℝ)^k+1 := by exact_mod_cast hupper
    linarith [one_le_pow₀ (n:=k) hb']
  calc
    _ ≤ (2 * (b : ℝ)^k) / (2 * (b : ℝ))^k :=
      (div_le_div_of_nonneg_right htop (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlow)
    _ = _ := by
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ hbpos.ne'), div_pow, one_pow]
      ring

end OMA.R_Erdos554_erdos_554_R3

