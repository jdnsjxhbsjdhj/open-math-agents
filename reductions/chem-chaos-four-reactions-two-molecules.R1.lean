import OMAStatements.S_chem_chaos_four_reactions_two_molecules
import Mathlib

/-!
Reduction of `chem-chaos-four-reactions-two-molecules` by the stoichiometric
linear-algebra and Stiemke-Gordan classification of the reaction network.

For a network `N : List Reaction` with `N.length ≤ 4`, let `S : ℝ^{3 × |N|}` be
its stoichiometric matrix with columns `Δ r i = (r.prod i : ℝ) - r.reac i`.
* `H1` (conservation law, `rank S ≤ 2`): there exists a nonzero `w : Fin 3 → ℝ`
  orthogonal to every reaction vector `Δ r`, so `w ⬝ v` is constant along every
  trajectory and the flow restricts to invariant planes.
* `H2` (nonnegative linear Lyapunov function): there exists `w : Fin 3 → ℝ` with
  `w ⬝ Δ r ≥ 0` for every `r ∈ N` and `w ⬝ Δ r > 0` for at least one `r ∈ N`, so
  `w ⬝ v` is nondecreasing along every trajectory in the closed nonnegative
  orthant. This covers every full-rank network with `N.length ≤ 3` as well as
  every full-rank four-reaction network whose kernel contains no strictly
  positive vector.
* `H3` (irreducible positive-kernel regime): `N.length = 4`, `rank S = 3`, and
  `ker S` contains a strictly positive vector `c : Fin N.length → ℝ`.
-/

namespace OMA.R_chem_chaos_four_reactions_two_molecules_R1

open OMA.S_chem_chaos_four_reactions_two_molecules
open scoped BigOperators

/-- The stoichiometric matrix entry `Δ_k(i) = prod_k(i) - reac_k(i)`. -/
private def stoich (N : List Reaction) (i : Fin 3) (k : Fin N.length) : ℝ :=
  ((N.get k).prod i : ℝ) - ((N.get k).reac i : ℝ)

/-- The stoichiometric linear map `c ↦ ∑ k, c k * Δ_k`. -/
private def stoichMap (N : List Reaction) : (Fin N.length → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c i := ∑ k : Fin N.length, c k * stoich N i k
  map_add' a b := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    ext i
    simp [mul_assoc, Finset.mul_sum]

/-- The transpose stoichiometric map `w ↦ (k ↦ ∑ i, w i * Δ_k(i))`. -/
private def stoichTranspose (N : List Reaction) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin N.length → ℝ) where
  toFun w k := ∑ i : Fin 3, w i * stoich N i k
  map_add' a b := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    ext k
    simp [mul_assoc, Finset.mul_sum]

private lemma dot_stoichMap (N : List Reaction) (w : Fin 3 → ℝ) (c : Fin N.length → ℝ) :
    ∑ i : Fin 3, w i * stoichMap N c i = ∑ k : Fin N.length, c k * stoichTranspose N w k := by
  simp only [stoichMap, stoichTranspose, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma exists_functional_vanishing_on {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) (u : V) (hu : u ∉ S) :
    ∃ g : V →ₗ[ℝ] ℝ, (∀ y ∈ S, g y = 0) ∧ g u = 1 := by
  let q := Submodule.Quotient.mk (p := S) u
  have hqne : q ≠ 0 := fun h => hu ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℝ {q})
  let π : (V ⧸ S) →ₗ[ℝ] Submodule.span ℝ {q} := Submodule.projectionOnto _ T hT
  have hmem : ∀ z : Submodule.span ℝ {q}, ∃ r : ℝ, r • q = z.1 := fun z =>
    Submodule.mem_span_singleton.mp z.2
  have huniq : ∀ r₁ r₂ : ℝ, r₁ • q = r₂ • q → r₁ = r₂ := by
    intro r₁ r₂ h
    have h0 : (r₁ - r₂) • q = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hqne)
  let coord : Submodule.span ℝ {q} →ₗ[ℝ] ℝ := {
    toFun := fun z => Classical.choose (hmem z)
    map_add' := fun a b => huniq _ _ <| by
      rw [add_smul, Classical.choose_spec (hmem (a + b)), Classical.choose_spec (hmem a),
        Classical.choose_spec (hmem b)]; rfl
    map_smul' := fun r a => huniq _ _ <| by
      change Classical.choose (hmem (r • a)) • q = (r * Classical.choose (hmem a)) • q
      rw [mul_smul, Classical.choose_spec (hmem (r • a)), Classical.choose_spec (hmem a)]; rfl
  }
  refine ⟨coord.comp (π.comp S.mkQ), ?_, ?_⟩
  · intro y hy
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero]
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    have hπq : π q = ⟨q, Submodule.subset_span (Set.mem_singleton q)⟩ :=
      Submodule.projectionOnto_apply_left hT ⟨q, Submodule.subset_span (Set.mem_singleton q)⟩
    change coord (π q) = 1
    rw [hπq]
    apply huniq
    have hspec := Classical.choose_spec (hmem ⟨q, Submodule.subset_span (Set.mem_singleton q)⟩)
    change Classical.choose (hmem ⟨q, Submodule.subset_span (Set.mem_singleton q)⟩) • q = 1 • q
    rw [one_smul]
    exact hspec

private lemma exists_in_range_transpose_of_perp_ker (N : List Reaction) (u : Fin N.length → ℝ)
    (hperp : ∀ c : Fin N.length → ℝ, stoichMap N c = 0 → ∑ k : Fin N.length, c k * u k = 0) :
    ∃ w : Fin 3 → ℝ, stoichTranspose N w = u := by
  let S := LinearMap.range (stoichTranspose N)
  by_contra hnot
  have hnotmem : u ∉ S := fun ⟨w, hw⟩ => hnot ⟨w, hw⟩
  obtain ⟨g, hgs, hgu⟩ := exists_functional_vanishing_on S u hnotmem
  let c : Fin N.length → ℝ := fun k => g (Pi.single k 1)
  have hg_eval : ∀ v : Fin N.length → ℝ, g v = ∑ k : Fin N.length, c k * v k := by
    intro v
    have hv : v = ∑ k : Fin N.length, v k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hker : stoichMap N c = 0 := by
    ext i
    have hmem : stoichTranspose N (Pi.single i 1) ∈ S := ⟨Pi.single i 1, rfl⟩
    have h0 := hgs _ hmem
    rw [hg_eval, ← dot_stoichMap] at h0
    simpa [Pi.single_apply] using h0
  have hdot := hperp c hker
  rw [← hg_eval u, hgu] at hdot
  norm_num at hdot

private lemma stiemke_classify (N : List Reaction) (hlen : N.length ≤ 4) :
    (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ r ∈ N, ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i) = 0) ∨
    (∃ w : Fin 3 → ℝ,
      (∀ r ∈ N, 0 ≤ ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) ∧
      (∃ r ∈ N, 0 < ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i))) ∨
    (N.length = 4 ∧
      (∀ w : Fin 3 → ℝ, stoichTranspose N w = 0 → w = 0) ∧
      (∃ c : Fin N.length → ℝ, (∀ k, 0 < c k) ∧ stoichMap N c = 0)) := by
  by_cases hrank : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ stoichTranspose N w = 0
  · left
    obtain ⟨w, hwne, hwt⟩ := hrank
    refine ⟨w, hwne, fun r hr => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact congrFun hwt k
  · push Not at hrank
    have hfull : ∀ w : Fin 3 → ℝ, stoichTranspose N w = 0 → w = 0 := fun w hw => by
      by_contra hne
      exact hrank w hne hw
    have htinj : Function.Injective (stoichTranspose N) :=
      LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr hfull)
    have hrank_le : 3 ≤ N.length := by
      have h1 := LinearMap.finrank_le_finrank_of_injective htinj
      simpa using h1
    have h34 : N.length = 3 ∨ N.length = 4 := by omega
    rcases h34 with h3 | h4
    · right; left
      have hker0 : ∀ c : Fin N.length → ℝ, stoichMap N c = 0 → c = 0 := by
        have hsurj : Function.Surjective (stoichTranspose N) := by
          have hfin : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (Fin N.length → ℝ) := by
            simp [h3]
          exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp htinj
        intro c hc
        ext k
        obtain ⟨w, hw⟩ := hsurj (Pi.single k 1)
        have h0 : ∑ i : Fin 3, w i * stoichMap N c i = 0 := by simp [hc]
        rw [dot_stoichMap, hw] at h0
        simpa [Pi.single_apply] using h0
      obtain ⟨w, hw⟩ := exists_in_range_transpose_of_perp_ker N (fun _ => 1) fun c hc => by
        simp [hker0 c hc]
      refine ⟨w, fun r hr => ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
        have hval := congrFun hw k
        change (∑ i : Fin 3, w i * (((N.get k).prod i : ℝ) - ((N.get k).reac i : ℝ))) = 1 at hval
        linarith
      · let k0 : Fin N.length := ⟨0, by omega⟩
        refine ⟨N.get k0, List.get_mem N k0, ?_⟩
        have hval := congrFun hw k0
        change (∑ i : Fin 3, w i * (((N.get k0).prod i : ℝ) - ((N.get k0).reac i : ℝ))) = 1 at hval
        linarith
    · have hker_dim : Module.finrank ℝ (LinearMap.ker (stoichMap N)) = 1 := by
        have hrange_eq : Module.finrank ℝ (LinearMap.range (stoichMap N)) = 3 := by
          have hle : Module.finrank ℝ (LinearMap.range (stoichMap N)) ≤ 3 := by
            simpa using Submodule.finrank_le (LinearMap.range (stoichMap N))
          by_contra hne
          have hlt : Module.finrank ℝ (LinearMap.range (stoichMap N)) < 3 := lt_of_le_of_ne hle hne
          have hne_top : LinearMap.range (stoichMap N) ≠ ⊤ := by
            intro htop
            rw [htop] at hlt
            simp at hlt
          obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, v ∉ LinearMap.range (stoichMap N) := by
            by_contra hall
            push Not at hall
            exact hne_top (Submodule.eq_top_iff'.mpr hall)
          obtain ⟨g, hgs, hgv1⟩ := exists_functional_vanishing_on (LinearMap.range (stoichMap N)) v hv
          let w : Fin 3 → ℝ := fun i => g (Pi.single i 1)
          have hg_eval : ∀ x : Fin 3 → ℝ, g x = ∑ i : Fin 3, w i * x i := by
            intro x
            have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℝ) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hx]
            simp only [map_sum, map_smul, smul_eq_mul, w]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hw0 : stoichTranspose N w = 0 := by
            ext k
            have hmem : stoichMap N (Pi.single k 1) ∈ LinearMap.range (stoichMap N) :=
              ⟨Pi.single k 1, rfl⟩
            have h0 : g (stoichMap N (Pi.single k 1)) = 0 := hgs _ hmem
            rw [hg_eval, dot_stoichMap] at h0
            simpa [Pi.single_apply] using h0
          have hwzero := hfull w hw0
          have hgv0 : g v = 0 := by rw [hg_eval, hwzero]; simp
          linarith
        have hrn := LinearMap.finrank_range_add_finrank_ker (stoichMap N)
        simp [h4, hrange_eq] at hrn
        omega
      obtain ⟨c0, hc0_mem, hc0_ne⟩ : ∃ c0 : Fin N.length → ℝ, c0 ∈ LinearMap.ker (stoichMap N) ∧ c0 ≠ 0 := by
        have hne_bot : LinearMap.ker (stoichMap N) ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hker_dim
          omega
        exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hker_span : ∀ c : Fin N.length → ℝ, stoichMap N c = 0 → ∃ t : ℝ, c = t • c0 := by
        intro c hc
        have hsub : Submodule.span ℝ {c0} ≤ LinearMap.ker (stoichMap N) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc0_mem)
        have hdim_span : Module.finrank ℝ (Submodule.span ℝ {c0}) = 1 :=
          finrank_span_singleton hc0_ne
        have heq : Submodule.span ℝ {c0} = LinearMap.ker (stoichMap N) :=
          Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_span, hker_dim])
        have hcmem : c ∈ Submodule.span ℝ {c0} := heq ▸ hc
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcmem
        exact ⟨t, ht.symm⟩
      have hlyap_of_u : ∀ u : Fin N.length → ℝ,
          (∀ k, 0 ≤ u k) → (∃ k, 0 < u k) → ∑ k, c0 k * u k = 0 →
          ∃ w : Fin 3 → ℝ,
            (∀ r ∈ N, 0 ≤ ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) ∧
            (∃ r ∈ N, 0 < ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) := by
        intro u hnn hpos horth
        obtain ⟨w, hw⟩ := exists_in_range_transpose_of_perp_ker N u fun c hc => by
          obtain ⟨t, rfl⟩ := hker_span c hc
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, horth, mul_zero]
        refine ⟨w, fun r hr => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
          have hval := congrFun hw k
          change (∑ i : Fin 3, w i * (((N.get k).prod i : ℝ) - ((N.get k).reac i : ℝ))) = u k at hval
          linarith [hnn k]
        · obtain ⟨k, hk⟩ := hpos
          refine ⟨N.get k, List.get_mem N k, ?_⟩
          have hval := congrFun hw k
          change (∑ i : Fin 3, w i * (((N.get k).prod i : ℝ) - ((N.get k).reac i : ℝ))) = u k at hval
          linarith
      by_cases hall_pos : ∀ k, 0 < c0 k
      · right; right
        exact ⟨h4, hfull, c0, hall_pos, hc0_mem⟩
      · by_cases hall_neg : ∀ k, c0 k < 0
        · right; right
          refine ⟨h4, hfull, -c0, fun k => by simp [hall_neg k], ?_⟩
          exact (LinearMap.ker (stoichMap N)).neg_mem hc0_mem
        · right; left
          by_cases hzero : ∃ k, c0 k = 0
          · obtain ⟨k0, hk0⟩ := hzero
            refine hlyap_of_u (Pi.single k0 1)
              (fun k => by by_cases h : k = k0 <;> simp [h])
              ⟨k0, by simp⟩ ?_
            simp [Pi.single_apply, hk0]
          · push Not at hall_pos hall_neg hzero
            obtain ⟨kp, hkp_ge⟩ := hall_neg
            obtain ⟨kn, hkn_le⟩ := hall_pos
            have hkp : 0 < c0 kp := lt_of_le_of_ne hkp_ge (hzero kp).symm
            have hkn : c0 kn < 0 := lt_of_le_of_ne hkn_le (hzero kn)
            have hne_pn : kp ≠ kn := fun h => by subst h; linarith
            let u : Fin N.length → ℝ := fun k =>
              if k = kp then -c0 kn else if k = kn then c0 kp else 0
            refine hlyap_of_u u ?_ ⟨kp, by simp [u]; linarith⟩ ?_
            · intro k
              dsimp only [u]
              split_ifs <;> linarith
            · have hsum : ∑ k : Fin N.length, c0 k * u k =
                  c0 kp * (-c0 kn) + c0 kn * c0 kp := by
                have hsub : ∀ k : Fin N.length, c0 k * u k =
                    (if k = kp then c0 kp * (-c0 kn) else 0) +
                    (if k = kn then c0 kn * c0 kp else 0) := by
                  intro k
                  by_cases h1 : k = kp
                  · subst h1; simp [u, hne_pn]
                  · by_cases h2 : k = kn
                    · subst h2; simp [u, h1]
                    · simp [u, h1, h2]
                simp [hsub, Finset.sum_add_distrib]
              rw [hsum]; ring

/-- Regime 1 (conservation law, `rank S ≤ 2`): a nonzero linear combination of concentrations is
constant along every trajectory, confining orbits to invariant planes. -/
def H1 : Prop :=
  ∀ N : List Reaction, N.length ≤ 4 →
    (∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2) →
    (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ r ∈ N, ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i) = 0) →
    ¬ Chaotic (field N)

/-- Regime 2 (nonnegative linear Lyapunov function): a linear functional `w ⬝ v` is nondecreasing
along every trajectory in the nonnegative orthant, strictly increasing whenever at least one
positively weighted reaction has nonzero rate. -/
def H2 : Prop :=
  ∀ N : List Reaction, N.length ≤ 4 →
    (∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2) →
    (∃ w : Fin 3 → ℝ,
      (∀ r ∈ N, 0 ≤ ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) ∧
      (∃ r ∈ N, 0 < ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i))) →
    ¬ Chaotic (field N)

/-- Regime 3 (irreducible full-rank positive-kernel case): exactly four reactions, stoichiometric
matrix of full rank `3`, and a strictly positive vector in the right kernel. -/
def H3 : Prop :=
  ∀ N : List Reaction, N.length = 4 →
    (∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2) →
    (∀ w : Fin 3 → ℝ,
      (∀ k : Fin N.length, ∑ i : Fin 3, w i * (((N.get k).prod i : ℝ) - (N.get k).reac i) = 0) →
      w = 0) →
    (∃ c : Fin N.length → ℝ, (∀ k, 0 < c k) ∧
      ∀ i : Fin 3, ∑ k : Fin N.length, c k * (((N.get k).prod i : ℝ) - (N.get k).reac i) = 0) →
    ¬ Chaotic (field N)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_chem_chaos_four_reactions_two_molecules.main := by
  intro h1 h2 h3 N hlen hr
  rcases stiemke_classify N hlen with hcons | hlyap | ⟨h4, hfull, ⟨c, hcpos, hker⟩⟩
  · exact h1 N hlen hr hcons
  · exact h2 N hlen hr hlyap
  · refine h3 N h4 hr (fun w hw => hfull w (funext hw)) ⟨c, hcpos, fun i => congrFun hker i⟩

end OMA.R_chem_chaos_four_reactions_two_molecules_R1
