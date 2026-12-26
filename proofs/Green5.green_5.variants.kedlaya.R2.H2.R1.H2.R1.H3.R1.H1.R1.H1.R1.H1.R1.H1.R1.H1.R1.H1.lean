import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Normal sigma Hall subgroup in the large-rank case of Bender-Glauberman Theorem 10.2(b).

Credit: @bigdegenenergy
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Subgroup

/-- A finite solvable nontrivial group has a normal subgroup of prime index. -/
lemma exists_normal_prime_index {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ (N : Subgroup G) (r : ℕ), N.Normal ∧ r.Prime ∧ N.index = r := by
  have hlt : commutator G < ⊤ :=
    Group.IsSolvable.commutator_lt_of_ne_bot (G := G) (H := ⊤) top_ne_bot
  let Q := G ⧸ commutator G
  have hQnt : Nontrivial Q := by
    obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt hlt
    exact ⟨⟨(g : Q), 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
  have hQcard : 1 < Nat.card Q := Finite.one_lt_card
  let _ : CommGroup Q := Abelianization.commGroup G
  suffices hAb : ∀ (n : ℕ) (A : Type _) [CommGroup A] [Finite A],
      Nat.card A = n → 1 < n → ∃ (K : Subgroup A) (r : ℕ), r.Prime ∧ K.index = r by
    obtain ⟨K, r, hr, hKr⟩ := hAb (Nat.card Q) Q rfl hQcard
    refine ⟨K.comap (QuotientGroup.mk' (commutator G)), r, inferInstance, hr, ?_⟩
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hKr]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ hn h1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1.ne'
    have : Fact p.Prime := ⟨hp⟩
    let _ : Fintype A := Fintype.ofFinite A
    have hpd' : p ∣ Fintype.card A := by rwa [← Nat.card_eq_fintype_card, hn]
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpd'
    let C := Subgroup.zpowers x
    have hCcard : Nat.card C = p := by rw [Nat.card_zpowers, hx]
    by_cases htop : C = ⊤
    · refine ⟨⊥, p, hp, ?_⟩
      rw [Subgroup.index_bot, ← card_top (G := A), ← htop, hCcard]
    · have hQ1 : 1 < Nat.card (A ⧸ C) := by
        have hmul := C.index_mul_card
        have : C.index ≠ 1 := fun h => htop (Subgroup.index_eq_one.mp h)
        have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
        rw [← C.index_eq_card]
        omega
      have hQlt : Nat.card (A ⧸ C) < n := by
        rw [← hn, ← C.index_mul_card, C.index_eq_card, hCcard]
        exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      obtain ⟨K, r, hr, hKr⟩ := ih _ hQlt (A ⧸ C) rfl hQ1
      refine ⟨K.comap (QuotientGroup.mk' C), r, hr, ?_⟩
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hKr]

/-- Odd-order solvable coprime subgroup of GL_2(K) (K algebraically closed) is abelian. -/
lemma odd_coprime_gl2_comm_closed {K V : Type} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hdim : Module.finrank K V ≤ 2) :
    ∀ (n : ℕ) (H : Type) [Group H] [Finite H] [Group.IsSolvable H],
      Nat.card H = n → Odd (Nat.card H) → (Nat.card H : K) ≠ 0 →
      ∀ (ρ : H →* Module.End K V), Function.Injective ρ →
      ∀ a b : H, a * b = b * a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ _ _ hn hodd hcard ρ hρ
    by_cases hnt : Nontrivial H
    · obtain ⟨N, r, hNnorm, hr, hNr⟩ := exists_normal_prime_index (G := H)
      have hNlt : Nat.card N < n := by
        rw [← hn, ← N.index_mul_card, hNr]
        exact lt_mul_of_one_lt_left Nat.card_pos hr.one_lt
      have hNodd : Odd (Nat.card N) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card N)
      have hNcard : (Nat.card N : K) ≠ 0 := by
        intro h0
        apply hcard
        obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card N
        rw [hk, Nat.cast_mul, h0, zero_mul]
      have hNcomm : ∀ a b : N, a * b = b * a :=
        ih _ hNlt N rfl hNodd hNcard (ρ.comp N.subtype) (hρ.comp N.subtype_injective)
      -- Simultaneous eigenspaces of N on V
      classical
      let ρN : N →* Module.End K V := ρ.comp N.subtype
      have hss : ∀ u : N, (ρN u).IsSemisimple := by
        intro u
        refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
          (p := Polynomial.X ^ (Nat.card N) - Polynomial.C 1) ?_ ?_
        · exact (Polynomial.separable_X_pow_sub_C 1 hNcard one_ne_zero).squarefree
        · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ← map_pow,
            pow_card_eq_one', map_one, sub_self]
      have hme : ∀ (u : N) (μ : K), (ρN u).maxGenEigenspace μ = (ρN u).eigenspace μ := fun u μ =>
        (hss u).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
      have hcommN : ∀ a b : N, Commute (ρN a) (ρN b) := fun a b => by
        rw [commute_iff_eq, ← map_mul, hNcomm, map_mul]
      have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        (fun u => ρN u) (fun a b _ => hcommN a b) (fun u => Module.End.iSup_maxGenEigenspace_eq_top _)
      have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun u => ρN u)
        (fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcommN b a) φ)
      simp only [hme] at htop hind
      set E : (N → K) → Submodule K V := fun χ => ⨅ u, (ρN u).eigenspace (χ u) with hE
      have memE : ∀ χ v, v ∈ E χ ↔ ∀ u : N, ρN u v = χ u • v := fun χ v => by simp [hE]
      -- H acts on weight spaces via conjugation on N
      have hconj : ∀ (g : H) (χ : N → K) (v : V), v ∈ E χ →
          ρ g v ∈ E (fun u : N => χ ⟨g⁻¹ * (u : H) * g, hNnorm.conj_mem' u.1 u.2 g⟩) := by
        intro g χ v hv
        rw [memE] at hv ⊢
        intro u
        have h1 : ρN u (ρ g v) = ρ g (ρN ⟨g⁻¹ * (u : H) * g, hNnorm.conj_mem' u.1 u.2 g⟩ v) := by
          change (ρ u.1 * ρ g) v = (ρ g * ρ (g⁻¹ * u.1 * g)) v
          rw [← map_mul, ← map_mul]
          congr 2; group
        rw [h1, hv, map_smul]
      -- If there are two distinct weights χ₁ ≠ χ₂ with nonzero eigenspaces, then no third exists
      -- and H must fix both χ₁ and χ₂ (since |H| is odd), so H acts by scalars on each 1D space!
      have hne_bot_two : ∀ χ₁ χ₂ χ₃ : N → K, E χ₁ ≠ ⊥ → E χ₂ ≠ ⊥ → E χ₃ ≠ ⊥ →
          χ₁ ≠ χ₂ → χ₃ = χ₁ ∨ χ₃ = χ₂ := by
        intro χ₁ χ₂ χ₃ h1 h2 h3 h12
        by_contra hcon
        push Not at hcon
        obtain ⟨h31, h32⟩ := hcon
        obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
        obtain ⟨v₂, hv₂, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
        obtain ⟨v₃, hv₃, hv₃0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
        let idx : Fin 3 → (N → K) := ![χ₁, χ₂, χ₃]
        have hinj : Function.Injective idx := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
          · exact absurd hij h12
          · exact absurd hij.symm h31
          · exact absurd hij.symm h12
          · exact absurd hij.symm h32
          · exact absurd hij h31
          · exact absurd hij h32
        let vecs : Fin 3 → V := ![v₁, v₂, v₃]
        have hv_mem : ∀ i : Fin 3, vecs i ∈ (E ∘ idx) i := fun i => by
          fin_cases i <;> simpa [vecs, idx]
        have hv_ne : ∀ i : Fin 3, vecs i ≠ 0 := fun i => by
          fin_cases i <;> simpa [vecs]
        have hli : LinearIndependent K vecs :=
          (hind.comp hinj).linearIndependent (E ∘ idx) hv_mem hv_ne
        have h3le := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at h3le
        omega
      -- Every g ∈ H fixes every weight χ with E χ ≠ ⊥!
      have hfix : ∀ (g : H) (χ : N → K), E χ ≠ ⊥ →
          (fun u : N => χ ⟨g⁻¹ * (u : H) * g, hNnorm.conj_mem' u.1 u.2 g⟩) = χ := by
        intro g χ hχ
        let act : H → (N → K) → (N → K) := fun x ψ u =>
          ψ ⟨x⁻¹ * (u : H) * x, hNnorm.conj_mem' u.1 u.2 x⟩
        have hact_ne : ∀ x ψ, E ψ ≠ ⊥ → E (act x ψ) ≠ ⊥ := by
          intro x ψ hψ
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hψ
          intro hbot
          have hmem : ρ x v ∈ E (act x ψ) := hconj x ψ v hv
          rw [hbot, Submodule.mem_bot] at hmem
          have : ρ x⁻¹ (ρ x v) = 0 := by rw [hmem, map_zero]
          change (ρ x⁻¹ * ρ x) v = 0 at this
          rw [← map_mul, inv_mul_cancel, map_one] at this
          exact hv0 this
        have hact_mul : ∀ x y ψ, act (x * y) ψ = act x (act y ψ) := by
          intro x y ψ
          funext u
          dsimp [act]
          congr 1; apply Subtype.ext; group
        have hact_one : ∀ ψ, act 1 ψ = ψ := by
          intro ψ; funext u; dsimp [act]; congr 1; apply Subtype.ext; group
        by_contra hne
        have hχ2 := hact_ne g χ hχ
        have hχ3 := hact_ne (g * g) χ hχ
        have hpow : ∀ k : ℕ, (act (g ^ k) χ = χ ∧ Even k) ∨ (act (g ^ k) χ = act g χ ∧ Odd k) := by
          intro k
          induction k with
          | zero => left; rw [pow_zero, hact_one]; exact ⟨rfl, Even.zero⟩
          | succ k ih =>
            rcases ih with ⟨hk, hev⟩ | ⟨hk, hodd_k⟩
            · right
              rw [pow_succ', hact_mul, hk]
              exact ⟨rfl, hev.add_one⟩
            · left
              rw [pow_succ', hact_mul, hk]
              have h2g : act g (act g χ) = χ := by
                have h3 := hne_bot_two χ (act g χ) (act g (act g χ)) hχ hχ2
                  (by rw [← hact_mul]; exact hχ3) (Ne.symm hne)
                rcases h3 with h3 | h3
                · exact h3
                · exfalso
                  have h4 : act g⁻¹ (act g (act g χ)) = act g⁻¹ (act g χ) := congrArg (act g⁻¹) h3
                  rw [← hact_mul, ← hact_mul, ← hact_mul, ← mul_assoc, inv_mul_cancel, one_mul,
                    hact_one] at h4
                  exact hne h4
              exact ⟨h2g, Odd.add_one hodd_k⟩
        have hord := hpow (Nat.card H)
        rw [pow_card_eq_one', hact_one] at hord
        rcases hord with ⟨-, hev⟩ | ⟨heq, -⟩
        · exact (Nat.not_even_iff_odd.mpr hodd) hev
        · exact hne heq.symm
      -- Now split: either ≤ 1 nonzero eigenspace (so N ≤ Z(H)), or 2 distinct nonzero eigenspaces!
      by_cases htwo : ∃ χ₁ χ₂ : N → K, E χ₁ ≠ ⊥ ∧ E χ₂ ≠ ⊥ ∧ χ₁ ≠ χ₂
      · obtain ⟨χ₁, χ₂, h1, h2, h12⟩ := htwo
        obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
        obtain ⟨v₂, hv₂, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
        -- Every E χ₁, E χ₂ has dim 1, and E χ₁ ⊔ E χ₂ = ⊤!
        have hdim1 : Module.finrank K (E χ₁) = 1 ∧ Module.finrank K (E χ₂) = 1 := by
          have hd1 : 1 ≤ Module.finrank K (E χ₁) := by
            by_contra h0; push Not at h0
            have h0' : Module.finrank K (E χ₁) = 0 := by omega
            exact h1 (Submodule.finrank_eq_zero.mp h0')
          have hd2 : 1 ≤ Module.finrank K (E χ₂) := by
            by_contra h0; push Not at h0
            have h0' : Module.finrank K (E χ₂) = 0 := by omega
            exact h2 (Submodule.finrank_eq_zero.mp h0')
          have hdisj : Disjoint (E χ₁) (E χ₂) := hind.pairwiseDisjoint h12
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E χ₁) (E χ₂)
          rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
          have hle := Submodule.finrank_le (E χ₁ ⊔ E χ₂)
          omega
        -- Each g ∈ H preserves E χ₁ and E χ₂, hence acts as a scalar on each!
        have hsc : ∀ (χ : N → K) (v : V), E χ ≠ ⊥ → Module.finrank K (E χ) = 1 →
            v ∈ E χ → v ≠ 0 → ∀ g : H, ∃ c : K, ρ g v = c • v := by
          intro χ v hne hd hv hv0 g
          have hgv : ρ g v ∈ E χ := by
            have := hconj g χ v hv
            rwa [hfix g χ hne] at this
          have hspan : Submodule.span K {v} = E χ := by
            apply Submodule.eq_of_le_of_finrank_eq
            · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
            · rw [finrank_span_singleton hv0, hd]
          rw [← hspan, Submodule.mem_span_singleton] at hgv
          obtain ⟨c, hc⟩ := hgv
          exact ⟨c, hc.symm⟩
        -- v₁ and v₂ span V!
        have hspanV : Submodule.span K ({v₁, v₂} : Set V) = ⊤ := by
          let vecs2 : Fin 2 → V := ![v₁, v₂]
          have hli : LinearIndependent K vecs2 := by
            let idx : Fin 2 → (N → K) := ![χ₁, χ₂]
            have hinj : Function.Injective idx := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
              · exact absurd hij h12
              · exact absurd hij.symm h12
            have hv_mem : ∀ i : Fin 2, vecs2 i ∈ (E ∘ idx) i := fun i => by
              fin_cases i <;> simpa [vecs2, idx]
            have hv_ne : ∀ i : Fin 2, vecs2 i ≠ 0 := fun i => by
              fin_cases i <;> simpa [vecs2]
            exact (hind.comp hinj).linearIndependent (E ∘ idx) hv_mem hv_ne
          have hdimV : Module.finrank K V = 2 := by
            have := hli.fintype_card_le_finrank
            simp only [Fintype.card_fin] at this
            omega
          apply Submodule.eq_of_le_of_finrank_eq le_top
          have hr : Set.range vecs2 = {v₁, v₂} := by
            ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
              Fin.exists_fin_two, vecs2]; simp [eq_comm]
          rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, finrank_top, hdimV]
        intro a b
        apply hρ
        apply LinearMap.ext_on hspanV
        intro x hx
        rcases hx with hx | hx
        · rw [hx]
          obtain ⟨ca, hca⟩ := hsc χ₁ v₁ h1 hdim1.1 hv₁ hv₁0 a
          obtain ⟨cb, hcb⟩ := hsc χ₁ v₁ h1 hdim1.1 hv₁ hv₁0 b
          simp only [map_mul, Module.End.mul_apply, hca, hcb, map_smul, smul_smul, mul_comm]
        · rw [hx]
          obtain ⟨ca, hca⟩ := hsc χ₂ v₂ h2 hdim1.2 hv₂ hv₂0 a
          obtain ⟨cb, hcb⟩ := hsc χ₂ v₂ h2 hdim1.2 hv₂ hv₂0 b
          simp only [map_mul, Module.End.mul_apply, hca, hcb, map_smul, smul_smul, mul_comm]
      · -- At most one nonzero eigenspace: N acts by scalars, so N ≤ Z(H)!
        push Not at htwo
        have hNcent : ∀ u : N, ∀ g : H, (u : H) * g = g * (u : H) := by
          intro u g
          apply hρ
          rw [map_mul, map_mul]
          -- If V is trivial, trivial
          by_cases hV : Nontrivial V
          · obtain ⟨χ, v0, hv0, hv0_ne⟩ : ∃ χ v, v ∈ E χ ∧ v ≠ 0 := by
              by_contra hcon; push Not at hcon
              have : (⨆ χ, E χ) = ⊥ := by
                rw [iSup_eq_bot]; exact fun χ => (Submodule.eq_bot_iff _).mpr (hcon χ)
              rw [this] at htop; exact bot_ne_top htop
            have hEne : E χ ≠ ⊥ := fun h => hv0_ne ((Submodule.mem_bot K).mp (h ▸ hv0))
            have hEtop : E χ = ⊤ := by
              rw [← htop]
              refine le_antisymm (le_iSup E χ) (iSup_le fun χ' => ?_)
              by_cases h' : E χ' = ⊥
              · rw [h']; exact bot_le
              · have heq := htwo χ χ' hEne h'
                rw [heq]
            ext v
            have hv : v ∈ E χ := hEtop ▸ Submodule.mem_top
            have hgv : ρ g v ∈ E χ := hEtop ▸ Submodule.mem_top
            change ρ u.1 (ρ g v) = ρ g (ρ u.1 v)
            change ρN u (ρ g v) = ρ g (ρN u v)
            rw [(memE χ (ρ g v)).mp hgv u, (memE χ v).mp hv u, map_smul]
          · rw [not_nontrivial_iff_subsingleton] at hV
            ext v; exact Subsingleton.elim _ _
        -- H / N has prime order r, hence is cyclic; since N ≤ Z(H), H is abelian!
        have hqcard : Nat.card (H ⧸ N) = r := N.index_eq_card.symm.trans hNr
        have : Fact r.Prime := ⟨hr⟩
        have : IsCyclic (H ⧸ N) := isCyclic_of_prime_card hqcard
        obtain ⟨q0, hq0⟩ := IsCyclic.exists_generator (α := H ⧸ N)
        obtain ⟨x0, rfl⟩ := QuotientGroup.mk_surjective q0
        have hmem : ∀ a : H, ∃ (k : ℤ) (u : N), a = x0 ^ k * u := by
          intro a
          obtain ⟨k, hk⟩ := hq0 (a : H ⧸ N)
          have h1 : (x0 ^ k : H ⧸ N) = (a : H ⧸ N) := by
            simpa [QuotientGroup.mk_zpow] using hk
          have h2 : (x0 ^ k)⁻¹ * a ∈ N := QuotientGroup.eq.mp h1
          exact ⟨k, ⟨(x0 ^ k)⁻¹ * a, h2⟩, by group⟩
        intro a b
        obtain ⟨ka, ua, rfl⟩ := hmem a
        obtain ⟨kb, ub, rfl⟩ := hmem b
        have hc1 := hNcent ua (x0 ^ kb)
        have hc2 := hNcent ua ub
        have hc3 := hNcent ub (x0 ^ ka)
        calc (x0 ^ ka * ua) * (x0 ^ kb * ub)
            = x0 ^ ka * (ua * x0 ^ kb) * ub := by group
          _ = x0 ^ ka * (x0 ^ kb * ua) * ub := by rw [hc1]
          _ = (x0 ^ ka * x0 ^ kb) * (ua * ub) := by group
          _ = (x0 ^ kb * x0 ^ ka) * (ub * ua) := by rw [← zpow_add, ← zpow_add, add_comm, hc2]
          _ = x0 ^ kb * (x0 ^ ka * ub) * ua := by group
          _ = x0 ^ kb * (ub * x0 ^ ka) * ua := by rw [← hc3]
          _ = (x0 ^ kb * ub) * (x0 ^ ka * ua) := by group
    · rw [not_nontrivial_iff_subsingleton] at hnt
      intro a b; exact Subsingleton.elim _ _

/-- Base change of an injective representation `H →* End (ZMod q) V` to `AlgebraicClosure (ZMod q)` is injective. -/
lemma baseChange_injective {k K V : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] :
    Function.Injective (Module.End.baseChangeHom k K V) := by
  intro f g h
  -- Pick a k-linear map φ : K →ₗ[k] k with φ 1 = 1
  have h1ne : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : K →ₗ[k] k, φ 1 = 1 := by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span k ({(1 : K)} : Set K))
    let p : K →ₗ[k] Submodule.span k ({(1 : K)} : Set K) := Submodule.projectionOnto _ _ hW
    let e : Submodule.span k ({(1 : K)} : Set K) →ₗ[k] k :=
      (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne).symm.toLinearMap
    refine ⟨e.comp p, ?_⟩
    have h1mem : (1 : K) ∈ Submodule.span k ({(1 : K)} : Set K) := Submodule.subset_span rfl
    change e (p 1) = 1
    have hp1 : p 1 = ⟨1, h1mem⟩ := Submodule.projectionOnto_apply_left hW ⟨1, h1mem⟩
    rw [hp1]
    exact (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne).symm_apply_eq.mpr (by simp)
  let ret : TensorProduct k K V →ₗ[k] V :=
    TensorProduct.lift {
      toFun := fun c => φ c • (LinearMap.id : V →ₗ[k] V)
      map_add' := fun c₁ c₂ => by ext v; simp [map_add, add_smul]
      map_smul' := fun r c => by ext v; simp [map_smul, mul_smul]
    }
  have hret : ∀ v : V, ret (TensorProduct.tmul k (1 : K) v) = v := by
    intro v
    change (φ 1 • (LinearMap.id : V →ₗ[k] V)) v = v
    rw [hφ]; simp
  ext v
  have h2 : ret ((f.baseChange K) (TensorProduct.tmul k (1 : K) v)) =
      ret ((g.baseChange K) (TensorProduct.tmul k (1 : K) v)) :=
    congrArg (fun T => ret (T (TensorProduct.tmul k (1 : K) v))) h
  simpa [LinearMap.baseChange_tmul, hret] using h2

/-- Odd-order solvable subgroup of `GL(V)` (`dim V ≤ 2` over `ZMod q`, `q` odd prime)
has a normal Sylow `q`-subgroup with abelian quotient. -/
lemma odd_gl2_normal_sylow_abelian_quot {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {V H : Type} [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    [Group H] [Finite H] [Group.IsSolvable H]
    (hdim : Module.finrank (ZMod q) V ≤ 2) (hodd : Odd (Nat.card H))
    (ρ : H →* Module.End (ZMod q) V) (hρ : Function.Injective ρ) :
    ∃ U : Subgroup H, U.Normal ∧ IsPGroup q U ∧ ¬ q ∣ U.index ∧ commutator H ≤ U := by
  have : Module.Finite (ZMod q) V := Module.Finite.of_finite
  have hq : q.Prime := Fact.out
  by_cases hqd : q ∣ Nat.card H
  · -- First show finrank = 2 (if finrank ≤ 1, then |H| ∣ q - 1 or 1, contradicting q ∣ |H|)
    have hdim2 : Module.finrank (ZMod q) V = 2 := by
      by_contra hne
      have hle1 : Module.finrank (ZMod q) V ≤ 1 := by omega
      -- Every g ∈ H acts as a scalar on V, so H embeds into (ZMod q)ˣ (order q - 1)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have : Subsingleton V := Module.finrank_zero_iff.mp h0
        have : Subsingleton H := Function.Injective.subsingleton hρ
        rw [Nat.card_unique] at hqd
        exact hq.one_lt.ne' (Nat.dvd_one.mp hqd)
      · obtain ⟨e, he0⟩ : ∃ e : V, e ≠ 0 := by
          have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h1
          exact exists_ne 0
        have hspan : Submodule.span (ZMod q) {e} = ⊤ :=
          Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_span_singleton he0, finrank_top, h1])
        have hsc : ∀ g : H, ∃ c : (ZMod q)ˣ, ∀ v : V, ρ g v = (c : ZMod q) • v := by
          intro g
          have hmem : ρ g e ∈ Submodule.span (ZMod q) {e} := hspan ▸ Submodule.mem_top
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
          have hc0 : c ≠ 0 := by
            rintro rfl
            rw [zero_smul] at hc
            have : ρ g⁻¹ (ρ g e) = 0 := by rw [← hc, map_zero]
            change (ρ g⁻¹ * ρ g) e = 0 at this
            rw [← map_mul, inv_mul_cancel, map_one] at this
            exact he0 this
          refine ⟨Units.mk0 c hc0, fun v => ?_⟩
          have hv : v ∈ Submodule.span (ZMod q) {e} := hspan ▸ Submodule.mem_top
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
          rw [map_smul, ← hc, Units.val_mk0, smul_comm]
        choose f hf using hsc
        let φ : H →* (ZMod q)ˣ :=
          { toFun := f
            map_one' := Units.ext (smul_left_injective (ZMod q) he0 (by
              have := hf 1 e; simpa using this.symm))
            map_mul' := fun a b => Units.ext (smul_left_injective (ZMod q) he0 (by
              have h1 := hf (a * b) e
              have h3 := hf b e
              rw [map_mul, Module.End.mul_apply, h3, map_smul, hf a e, smul_smul, mul_comm] at h1
              simpa [Units.val_mul] using h1.symm)) }
        have hφinj : Function.Injective φ := by
          intro a b hab
          apply hρ; ext v
          change f a = f b at hab
          rw [hf a v, hf b v, hab]
        have hdvd := Subgroup.card_dvd_of_injective φ hφinj
        have hcardu : Nat.card (ZMod q)ˣ = q - 1 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units]
        rw [hcardu] at hdvd
        have hq1 : q ∣ q - 1 := hqd.trans hdvd
        have hqpos : 1 ≤ q := hq.one_lt.le
        have hq1' : q ∣ 1 := by
          have := Nat.dvd_sub (dvd_refl q) hq1
          rwa [Nat.sub_sub_self hqpos] at this
        exact hq.one_lt.ne' (Nat.dvd_one.mp hq1')
    -- Now finrank = 2 and q ∣ |H|!
    -- Helper: any u ∈ H of order q has (ρ u - 1)^2 = 0 and finrank (ker (ρ u - 1)) = 1
    have hker1 : ∀ u : H, orderOf u = q →
        (ρ u - 1) ^ 2 = 0 ∧ Module.finrank (ZMod q) (LinearMap.ker (ρ u - 1)) = 1 := by
      intro u hu
      set T : Module.End (ZMod q) V := ρ u - 1 with hT
      have hTq : T ^ q = 0 := by
        have huq : u ^ q = 1 := hu ▸ pow_orderOf_eq_one u
        have h1 : (ρ u) ^ q = 1 := by rw [← map_pow, huq, map_one]
        have h2 : (T + 1) ^ q = 1 := by simpa [hT] using h1
        have h3 : (T + 1) ^ q = T ^ q + 1 ^ q := by
          have hcomm : Commute T (1 : Module.End (ZMod q) V) := Commute.one_right T
          rw [hcomm.add_pow, Finset.sum_range_succ]
          have hq0 : (q : Module.End (ZMod q) V) = 0 := by
            ext v
            change (q : ℕ) • v = 0
            rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_self, zero_smul]
          have h0mem : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr hq.pos
          rw [← Finset.sum_erase_add _ _ h0mem]
          have hmid : ∑ k ∈ (Finset.range q).erase 0,
              T ^ k * (1 : Module.End (ZMod q) V) ^ (q - k) *
                (q.choose k : Module.End (ZMod q) V) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hkq : k < q := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
            obtain ⟨t, ht⟩ := hq.dvd_choose_self hk0 hkq
            rw [ht, Nat.cast_mul, hq0, zero_mul, mul_zero]
          rw [hmid, zero_add]
          simp [Nat.choose_self, Nat.choose_zero_right, add_comm]
        rw [one_pow] at h3
        have h4 : T ^ q + 1 = 1 := h3.symm.trans h2
        exact add_right_cancel (b := (1 : Module.End (ZMod q) V)) (by rw [zero_add]; exact h4)
      have hTne : T ≠ 0 := by
        intro h0
        have h1 : ρ u = 1 := sub_eq_zero.mp h0
        have hu1 : u = 1 := hρ (h1.trans (map_one ρ).symm)
        rw [hu1, orderOf_one] at hu
        exact hq.one_lt.ne hu
      have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
        have hpow_inj : Function.Injective (T ^ q) := by
          have : ∀ k : ℕ, Function.Injective (T ^ k) := fun k => by
            induction k with
            | zero => exact Function.injective_id
            | succ k ih => rw [pow_succ']; exact hinj.comp ih
          exact this q
        have hVnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim2
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have : (T ^ q) v = (T ^ q) 0 := by simp [hTq]
        exact hv (hpow_inj this)
      have hker_lt : LinearMap.ker T < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop => hTne ?_
        ext v; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have hker_dim : Module.finrank (ZMod q) (LinearMap.ker T) = 1 := by
        have h1 : 1 ≤ Module.finrank (ZMod q) (LinearMap.ker T) := by
          by_contra h0; push Not at h0
          exact hker_ne (Submodule.finrank_eq_zero.mp (by omega))
        have h2 : Module.finrank (ZMod q) (LinearMap.ker T) < 2 := by
          rw [← hdim2]; exact Submodule.finrank_lt hker_lt.ne
        omega
      -- Since finrank (ker T) = 1 and finrank V = 2, finrank (range T) = 1.
      -- If T^2 ≠ 0, then ker T ∩ range T = ⊥, so T is bijective on range T, contradicting T^q = 0!
      have hT2 : T ^ 2 = 0 := by
        have hrange_dim : Module.finrank (ZMod q) (LinearMap.range T) = 1 := by
          have := LinearMap.finrank_range_add_finrank_ker T
          omega
        by_contra hne2
        -- There exists w ∈ range T with T w ≠ 0
        obtain ⟨v, hv⟩ : ∃ v, T (T v) ≠ 0 := by
          by_contra h; push Not at h; apply hne2; ext x; exact h x
        have hTv_ne : T v ≠ 0 := fun h => hv (by rw [h, map_zero])
        have hTv_mem : T v ∈ LinearMap.range T := ⟨v, rfl⟩
        have hspan : Submodule.span (ZMod q) {T v} = LinearMap.range T :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hTv_mem))
            (by rw [finrank_span_singleton hTv_ne, hrange_dim])
        have hTTv_mem : T (T v) ∈ Submodule.span (ZMod q) {T v} := hspan ▸ ⟨T v, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hTTv_mem
        have hc0 : c ≠ 0 := fun h => hv (by rw [← hc, h, zero_smul])
        have hpow_Tv : ∀ k : ℕ, (T ^ k) (T v) = c ^ k • T v := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, ← hc, smul_smul, pow_succ, mul_comm]
        have h0 := hpow_Tv q
        rw [hTq, LinearMap.zero_apply] at h0
        have hcq : c ^ q = 0 := smul_left_injective (ZMod q) hTv_ne (by simpa using h0.symm)
        exact pow_ne_zero q hc0 hcq
      exact ⟨hT2, hker_dim⟩
    -- Pick one element u₀ ∈ H of order q
    let _ : Fintype H := Fintype.ofFinite H
    have hqd' : q ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨u₀, hu₀⟩ := exists_prime_orderOf_dvd_card q hqd'
    set L : Submodule (ZMod q) V := LinearMap.ker (ρ u₀ - 1) with hL
    have hLdim : Module.finrank (ZMod q) L = 1 := (hker1 u₀ hu₀).2
    -- Every element v ∈ H of order q has ker (ρ v - 1) = L!
    have hsame : ∀ v : H, orderOf v = q → LinearMap.ker (ρ v - 1) = L := by
      intro v hv
      by_contra hne
      have hLv_dim : Module.finrank (ZMod q) (LinearMap.ker (ρ v - 1)) = 1 := (hker1 v hv).2
      have hdisj : Disjoint L (LinearMap.ker (ρ v - 1)) := by
        rw [Submodule.disjoint_def]
        intro x hxL hxLv
        by_contra hx0
        have h1 : Submodule.span (ZMod q) {x} = L :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
            (by rw [finrank_span_singleton hx0, hLdim])
        have h2 : Submodule.span (ZMod q) {x} = LinearMap.ker (ρ v - 1) :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxLv))
            (by rw [finrank_span_singleton hx0, hLv_dim])
        exact hne (h2.symm.trans h1)
      have hLne : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hLdim; omega
      have hLvne : LinearMap.ker (ρ v - 1) ≠ ⊥ := fun h => by rw [h, finrank_bot] at hLv_dim; omega
      obtain ⟨e₁, he₁L, he₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
      obtain ⟨e₂, he₂L, he₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLvne
      -- (ρ u₀ - 1) e₂ ∈ L \ {0}, so (ρ u₀) e₂ = e₂ + a • e₁ with a ≠ 0
      have hspan1 : Submodule.span (ZMod q) {e₁} = L :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₁L))
          (by rw [finrank_span_singleton he₁0, hLdim])
      have hspan2 : Submodule.span (ZMod q) {e₂} = LinearMap.ker (ρ v - 1) :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂L))
          (by rw [finrank_span_singleton he₂0, hLv_dim])
      have hu₀e₁ : ρ u₀ e₁ = e₁ := sub_eq_zero.mp (LinearMap.mem_ker.mp (hL ▸ he₁L))
      have hve₂ : ρ v e₂ = e₂ := sub_eq_zero.mp (LinearMap.mem_ker.mp he₂L)
      have hmem1 : (ρ u₀ - 1) e₂ ∈ L := by
        rw [hL, LinearMap.mem_ker]
        have := LinearMap.ext_iff.mp (hker1 u₀ hu₀).1 e₂
        simpa [pow_two, Module.End.mul_apply] using this
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan1.symm ▸ hmem1)
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        have he₂_in_L : e₂ ∈ L := LinearMap.mem_ker.mpr ha.symm
        exact he₂0 (Submodule.disjoint_def.mp hdisj e₂ he₂_in_L he₂L)
      have hu₀e₂ : ρ u₀ e₂ = e₂ + a • e₁ := by
        have h1 : ρ u₀ e₂ - e₂ = a • e₁ := ha.symm
        exact eq_add_of_sub_eq' (by simpa [add_comm] using h1)
      have hmem2 : (ρ v - 1) e₁ ∈ LinearMap.ker (ρ v - 1) := by
        rw [LinearMap.mem_ker]
        have := LinearMap.ext_iff.mp (hker1 v hv).1 e₁
        simpa [pow_two, Module.End.mul_apply] using this
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hspan2.symm ▸ hmem2)
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hb
        have he₁_in_Lv : e₁ ∈ LinearMap.ker (ρ v - 1) := LinearMap.mem_ker.mpr hb.symm
        exact he₁0 (Submodule.disjoint_def.mp hdisj e₁ he₁L he₁_in_Lv)
      have hve₁ : ρ v e₁ = e₁ + b • e₂ := by
        have h1 : ρ v e₁ - e₁ = b • e₂ := hb.symm
        exact eq_add_of_sub_eq' (by simpa [add_comm] using h1)
      -- Powers of ρ v on e₁ and e₂:
      have hvpow : ∀ k : ℕ, ρ (v ^ k) e₁ = e₁ + ((k : ZMod q) * b) • e₂ ∧ ρ (v ^ k) e₂ = e₂ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', map_mul, Module.End.mul_apply, Module.End.mul_apply, ih.1, ih.2,
            map_add, map_smul, hve₁, hve₂]
          refine ⟨?_, rfl⟩
          rw [add_assoc, ← add_smul]
          congr 2; push_cast; ring
      -- Choose n : ℕ such that (n : ZMod q) = -(a * b)⁻¹
      set c : ZMod q := -(a * b)⁻¹
      set n : ℕ := c.val
      have hn : (n : ZMod q) = -(a * b)⁻¹ := ZMod.natCast_zmod_val c
      -- Let w = u₀ * v^n * u₀ ∈ H!
      set w : H := u₀ * v ^ n * u₀
      have hwe₁ : ρ w e₁ = (-a⁻¹) • e₂ := by
        simp only [w, map_mul, Module.End.mul_apply, hu₀e₁, (hvpow n).1, hn, map_add, map_smul,
          hu₀e₂]
        have hcb : -(a * b)⁻¹ * b = -a⁻¹ := by field_simp [ha0, hb0]
        rw [hcb, smul_add, smul_smul]
        have hca : -a⁻¹ * a = -1 := by field_simp [ha0]
        rw [hca, neg_one_smul]
        abel
      have hwe₂ : ρ w e₂ = a • e₁ := by
        simp only [w, map_mul, Module.End.mul_apply, hu₀e₂, map_add, map_smul, (hvpow n).1,
          (hvpow n).2, hn, hu₀e₁]
        have hcb : -(a * b)⁻¹ * b = -a⁻¹ := by field_simp [ha0, hb0]
        rw [hcb, smul_add, smul_smul, mul_neg, mul_inv_cancel₀ ha0, neg_one_smul]
        abel
      -- Now (ρ w)^2 sends e₁ ↦ -e₁ and e₂ ↦ -e₂, so ρ (w^2) = -1 ≠ 1 and ρ (w^4) = 1!
      have hw2e₁ : ρ (w ^ 2) e₁ = -e₁ := by
        rw [pow_two, map_mul, Module.End.mul_apply, hwe₁, map_smul, hwe₂, smul_smul]
        have : -a⁻¹ * a = -1 := by field_simp [ha0]
        rw [this, neg_one_smul]
      have hw2e₂ : ρ (w ^ 2) e₂ = -e₂ := by
        rw [pow_two, map_mul, Module.End.mul_apply, hwe₂, map_smul, hwe₁, smul_smul]
        have : a * -a⁻¹ = -1 := by field_simp [ha0]
        rw [this, neg_one_smul]
      -- w^2 ≠ 1 (since -e₁ ≠ e₁ in odd char q)
      have hw2_ne : w ^ 2 ≠ 1 := by
        intro h1
        have h2 : ρ (w ^ 2) e₁ = e₁ := by rw [h1, map_one]; rfl
        rw [hw2e₁] at h2
        have h3 : (2 : ZMod q) • e₁ = 0 := by
          rw [two_smul]
          exact eq_neg_iff_add_eq_zero.mp h2.symm
        have h2ne : (2 : ZMod q) ≠ 0 := by
          intro h0
          have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
          have hle := Nat.le_of_dvd (by decide) this
          have := hq.two_le
          omega
        exact he₁0 (smul_right_injective V h2ne (by simpa using h3))
      -- w^4 = 1 (since e₁, e₂ span V and ρ (w^4) fixes both e₁ and e₂!)
      have hspan12 : Submodule.span (ZMod q) ({e₁, e₂} : Set V) = ⊤ := by
        have hsup : L ⊔ LinearMap.ker (ρ v - 1) = ⊤ := by
          apply Submodule.eq_of_le_of_finrank_eq le_top
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq L (LinearMap.ker (ρ v - 1))
          rw [hdisj.eq_bot, finrank_bot, add_zero, hLdim, hLv_dim] at hsum
          rw [finrank_top, hdim2]; omega
        rw [← hsup, ← hspan1, ← hspan2, ← Submodule.span_union]
        congr 1
      have hw4 : w ^ 4 = 1 := by
        apply hρ
        rw [map_one]
        apply LinearMap.ext_on hspan12
        intro x hx
        have h42 : w ^ 4 = w ^ 2 * w ^ 2 := by group
        rcases hx with hx | hx
        · rw [hx, h42, map_mul, Module.End.mul_apply, hw2e₁, map_neg, hw2e₁, neg_neg,
            Module.End.one_apply]
        · rw [hx, h42, map_mul, Module.End.mul_apply, hw2e₂, map_neg, hw2e₂, neg_neg,
            Module.End.one_apply]
      -- Order of w^2 is 2, contradicting Odd |H|!
      have hord2 : orderOf (w ^ 2) = 2 := by
        refine orderOf_eq_prime ?_ hw2_ne
        rw [← pow_mul]; exact hw4
      have hdvd2 : 2 ∣ Nat.card H := hord2 ▸ orderOf_dvd_natCard (w ^ 2)
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd2)
    -- Therefore L is H-invariant!
    have hLinv : ∀ g : H, ∀ x ∈ L, ρ g x ∈ L := by
      intro g x hx
      have hord_conj : orderOf (g * u₀ * g⁻¹) = q :=
        (MulEquiv.orderOf_eq (MulAut.conj g) u₀).trans hu₀
      have hker_eq := hsame (g * u₀ * g⁻¹) hord_conj
      rw [← hker_eq, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
      have h1 : ρ (g * u₀ * g⁻¹) (ρ g x) = ρ g (ρ u₀ x) := by
        change (ρ (g * u₀ * g⁻¹) * ρ g) x = (ρ g * ρ u₀) x
        rw [← map_mul, ← map_mul]; congr 2; group
      have hux : ρ u₀ x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      rw [h1, hux, sub_self]
    -- Define φ : H →* (ZMod q)ˣ × (ZMod q)ˣ via scalar action on L and V ⧸ L!
    have hQdim : Module.finrank (ZMod q) (V ⧸ L) = 1 := by
      have := Submodule.finrank_quotient_add_finrank L
      omega
    have hLne' : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hLdim; omega
    obtain ⟨eL, heL_mem, heL0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne'
    have hLspan : Submodule.span (ZMod q) {eL} = L :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heL_mem))
        (by rw [finrank_span_singleton heL0, hLdim])
    obtain ⟨qV, hqV0⟩ : ∃ qV : V ⧸ L, qV ≠ 0 := by
      have : Nontrivial (V ⧸ L) := Module.nontrivial_of_finrank_eq_succ hQdim
      exact exists_ne 0
    have hQspan : Submodule.span (ZMod q) {qV} = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_span_singleton hqV0, finrank_top, hQdim])
    -- Induced endomorphism on V ⧸ L
    let ρQ : H →* Module.End (ZMod q) (V ⧸ L) :=
      { toFun := fun g => Submodule.mapQ L L (ρ g) (fun x hx => hLinv g x hx)
        map_one' := by ext v; simp [Submodule.mapQ_apply]
        map_mul' := fun a b => by ext v; simp [Submodule.mapQ_apply, map_mul, Module.End.mul_apply] }
    have hsc1 : ∀ g : H, ∃ c : (ZMod q)ˣ, ∀ x ∈ L, ρ g x = (c : ZMod q) • x := by
      intro g
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hLspan.symm ▸ hLinv g eL heL_mem)
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc
        have : ρ g⁻¹ (ρ g eL) = 0 := by rw [← hc, map_zero]
        change (ρ g⁻¹ * ρ g) eL = 0 at this
        rw [← map_mul, inv_mul_cancel, map_one] at this
        exact heL0 this
      refine ⟨Units.mk0 c hc0, fun x hx => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hLspan.symm ▸ hx)
      rw [map_smul, ← hc, Units.val_mk0, smul_comm]
    have hsc2 : ∀ g : H, ∃ c : (ZMod q)ˣ, ∀ y : V ⧸ L, ρQ g y = (c : ZMod q) • y := by
      intro g
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hQspan ▸ Submodule.mem_top (x := ρQ g qV))
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc
        have : ρQ g⁻¹ (ρQ g qV) = 0 := by rw [← hc, map_zero]
        change (ρQ g⁻¹ * ρQ g) qV = 0 at this
        rw [← map_mul, inv_mul_cancel, map_one] at this
        exact hqV0 this
      refine ⟨Units.mk0 c hc0, fun y => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hQspan ▸ Submodule.mem_top (x := y))
      rw [map_smul, ← hc, Units.val_mk0, smul_comm]
    choose f₁ hf₁ using hsc1
    choose f₂ hf₂ using hsc2
    let φ₁ : H →* (ZMod q)ˣ :=
      { toFun := f₁
        map_one' := Units.ext (smul_left_injective (ZMod q) heL0 (by
          have := hf₁ 1 eL heL_mem; simpa using this.symm))
        map_mul' := fun a b => Units.ext (smul_left_injective (ZMod q) heL0 (by
          have h1 := hf₁ (a * b) eL heL_mem
          rw [map_mul, Module.End.mul_apply, hf₁ b eL heL_mem, map_smul, hf₁ a eL heL_mem,
            smul_smul, mul_comm] at h1
          simpa [Units.val_mul] using h1.symm)) }
    let φ₂ : H →* (ZMod q)ˣ :=
      { toFun := f₂
        map_one' := Units.ext (smul_left_injective (ZMod q) hqV0 (by
          have := hf₂ 1 qV; simpa using this.symm))
        map_mul' := fun a b => Units.ext (smul_left_injective (ZMod q) hqV0 (by
          have h1 := hf₂ (a * b) qV
          rw [map_mul, Module.End.mul_apply, hf₂ b qV, map_smul, hf₂ a qV,
            smul_smul, mul_comm] at h1
          simpa [Units.val_mul] using h1.symm)) }
    let φ : H →* (ZMod q)ˣ × (ZMod q)ˣ := φ₁.prod φ₂
    refine ⟨φ.ker, inferInstance, ?_, ?_, ?_⟩
    · -- Every g ∈ φ.ker has (ρ g - 1)^2 = 0, hence g^q = 1!
      intro ⟨g, hg⟩
      refine ⟨1, Subtype.ext ?_⟩
      rw [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
      have h1 : φ₁ g = 1 := congrArg Prod.fst hg
      have h2 : φ₂ g = 1 := congrArg Prod.snd hg
      have hT2 : (ρ g - 1) ^ 2 = 0 := by
        ext v
        simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
          LinearMap.zero_apply]
        have hvL : ρ g v - v ∈ L := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
          have hq1 : Submodule.Quotient.mk (p := L) (ρ g v) = ρQ g (Submodule.Quotient.mk v) := rfl
          rw [hq1, hf₂ g, show f₂ g = 1 from h2, Units.val_one, one_smul, sub_self]
        have hfixL : ρ g (ρ g v - v) = ρ g v - v := by
          rw [hf₁ g _ hvL, show f₁ g = 1 from h1, Units.val_one, one_smul]
        rw [hfixL, sub_self]
      -- If T^2 = 0 then (1 + T)^k = 1 + k • T!
      set Tg : Module.End (ZMod q) V := ρ g - 1 with hTg
      have hρg : ρ g = 1 + Tg := by simp [hTg]
      have hsq : Tg * Tg = 0 := by simpa [pow_two] using hT2
      have hpow : ∀ k : ℕ, (ρ g) ^ k = 1 + (k : ZMod q) • Tg := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, hρg, mul_add, add_mul, add_mul, one_mul, mul_one,
            smul_mul_assoc, hsq, smul_zero, add_zero, add_assoc, one_mul,
            show (k : ZMod q) • Tg + Tg = ((k : ZMod q) + 1) • Tg by rw [add_smul, one_smul]]
          push_cast; rfl
      apply hρ
      rw [map_pow, map_one, hpow q, ZMod.natCast_self, zero_smul, add_zero]
    · -- ¬ q ∣ φ.ker.index (since φ.ker.index = |φ.range| ∣ (q - 1)^2)
      have hidx : φ.ker.index ∣ Nat.card ((ZMod q)ˣ × (ZMod q)ˣ) := by
        rw [φ.ker.index_eq_card]
        have e := QuotientGroup.quotientKerEquivRange φ
        rw [Nat.card_congr e.toEquiv]
        exact Subgroup.card_subgroup_dvd_card φ.range
      have hcardP : Nat.card ((ZMod q)ˣ × (ZMod q)ˣ) = (q - 1) * (q - 1) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units]
      rw [hcardP] at hidx
      intro hd
      have hd' : q ∣ (q - 1) * (q - 1) := hd.trans hidx
      have hq1 : q ∣ q - 1 := (hq.dvd_mul.mp hd').elim id id
      have hq1' : q ∣ 1 := by
        have := Nat.dvd_sub (dvd_refl q) hq1
        rwa [Nat.sub_sub_self hq.one_lt.le] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp hq1')
    · -- commutator H ≤ φ.ker since codomain is CommGroup
      change ⁅(⊤ : Subgroup H), ⊤⁆ ≤ φ.ker
      rw [Subgroup.commutator_le]
      intro a _ b _
      change φ (a * b * a⁻¹ * b⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (φ a) (φ b)]; group
  · -- Case ¬ q ∣ Nat.card H: H is abelian by odd_coprime_gl2_comm_closed!
    let K := AlgebraicClosure (ZMod q)
    have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
    have hdimK : Module.finrank K (TensorProduct (ZMod q) K V) ≤ 2 := by
      rwa [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
    have hcardK : (Nat.card H : K) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff K q]
    let ρK : H →* Module.End K (TensorProduct (ZMod q) K V) :=
      (Module.End.baseChangeHom (ZMod q) K V).toMonoidHom.comp ρ
    have hρK : Function.Injective ρK := baseChange_injective.comp hρ
    have hcomm := odd_coprime_gl2_comm_closed hdimK (Nat.card H) H rfl hodd hcardK ρK hρK
    refine ⟨⊥, inferInstance, IsPGroup.of_bot, ?_, ?_⟩
    · rwa [Subgroup.index_bot]
    · rw [le_bot_iff]
      change ⁅(⊤ : Subgroup H), ⊤⁆ = ⊥
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a _ b _
      exact hcomm b a





/-- For a subgroup `C ≤ Q`, `C ⊓ centralizer C` is characteristic when `C` is characteristic. -/
lemma char_inf_centralizer {Q : Type*} [Group Q] (C : Subgroup Q) [hC : C.Characteristic] :
    (C ⊓ centralizer (C : Set Q)).Characteristic := by
  have : (centralizer (C : Set Q)).Characteristic := by
    rw [characteristic_iff_le_comap]
    intro e x hx
    rw [mem_comap, mem_centralizer_iff]
    intro c hc
    have h1 : e.symm c ∈ C := by
      have := characteristic_iff_map_eq.mp hC e.symm
      rw [← this]; exact mem_map_of_mem _ hc
    have h2 := mem_centralizer_iff.mp hx (e.symm c) h1
    have h3 := congrArg e h2
    simpa using h3
  exact inferInstance

/-- Subgroup inclusion implies inequality on `Nat.card`. -/
lemma card_le_of_le {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H ≤ Nat.card K :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h)

/-- Strict subgroup inclusion implies strict inequality on `Nat.card`. -/
lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K :=
  Nat.lt_of_le_of_ne (card_le_of_le h.le) fun heq =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le heq.ge)

/-- A nontrivial normal subgroup of a finite `q`-group meets the center nontrivially. -/
lemma pgroup_normal_inter_center_ne_bot {G : Type*} [Group G] [Finite G] {q : ℕ} [Fact q.Prime]
    (hG : IsPGroup q G) (N : Subgroup G) [hN : N.Normal] (hNne : N ≠ ⊥) :
    ∃ x ∈ N, x ≠ 1 ∧ ∀ g : G, g * x = x * g := by
  classical
  let _ : MulAction G N :=
    { smul := fun g x => ⟨g * x * g⁻¹, hN.conj_mem x.1 x.2 g⟩
      one_smul := fun x => Subtype.ext (by change 1 * (x : G) * 1⁻¹ = x; simp)
      mul_smul := fun g h x => Subtype.ext (by
        change (g * h) * (x : G) * (g * h)⁻¹ = g * (h * (x : G) * h⁻¹) * g⁻¹; group) }
  have hmod := hG.card_modEq_card_fixedPoints (α := N)
  have hqN : q ∣ Nat.card N := by
    have hNp : IsPGroup q N := hG.to_subgroup N
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNp
    cases k with
    | zero =>
      exfalso
      exact hNne (Subgroup.card_eq_one.mp (hk.trans (pow_zero q)))
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  have hqfix : q ∣ Nat.card (MulAction.fixedPoints G N) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqN))
  have h1mem : (1 : N) ∈ MulAction.fixedPoints G N :=
    fun g => Subtype.ext (by change g * (1 : G) * g⁻¹ = 1; simp)
  have hpos : 0 < Nat.card (MulAction.fixedPoints G N) := by
    have : Nonempty (MulAction.fixedPoints G N) := ⟨⟨1, h1mem⟩⟩
    exact Nat.card_pos
  have hgt1 : 1 < Nat.card (MulAction.fixedPoints G N) := by
    have hqle := Nat.le_of_dvd hpos hqfix
    have hq2 := (Fact.out : q.Prime).two_le
    omega
  have : Nontrivial (MulAction.fixedPoints G N) := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨⟨⟨x, hxN⟩, hxfix⟩, hne⟩ := exists_ne (⟨1, h1mem⟩ : MulAction.fixedPoints G N)
  refine ⟨x, hxN, fun h0 => hne (Subtype.ext (Subtype.ext h0)), fun g => ?_⟩
  have hg := congrArg Subtype.val (hxfix g)
  change g * x * g⁻¹ = x at hg
  exact mul_inv_eq_iff_eq_mul.mp hg

/-- Existence of a Thompson-style critical subgroup `C` of a finite `q`-group `Q`:
`C` is characteristic, `[Q, C] ≤ Z(C)`, and `C_Q(C) ≤ C`. -/
lemma exists_critical {Q : Type*} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q) :
    ∃ C : Subgroup Q, C.Characteristic ∧
      (∀ g : Q, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ centralizer (C : Set Q)) ∧
      centralizer (C : Set Q) ≤ C := by
  let P : Subgroup Q → Prop := fun C =>
    C.Characteristic ∧ ∀ g : Q, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ centralizer (C : Set Q)
  have hfin : {C : Subgroup Q | P C}.Finite := Set.toFinite _
  have hne : {C : Subgroup Q | P C}.Nonempty := by
    refine ⟨Subgroup.center Q, inferInstance, fun g c hc => ?_⟩
    have hc' : g * c * g⁻¹ * c⁻¹ = 1 := by
      have := Subgroup.mem_center_iff.mp hc g
      rw [this]; group
    rw [hc']; exact one_mem _
  obtain ⟨C, hCP, hCmax⟩ := Set.exists_max_image _ (fun C : Subgroup Q => Nat.card C) hfin hne
  obtain ⟨hCchar, hCcomm⟩ := hCP
  refine ⟨C, hCchar, hCcomm, ?_⟩
  by_contra hnotle
  set A : Subgroup Q := centralizer (C : Set Q) with hA
  set Z : Subgroup Q := C ⊓ A with hZ
  have hZchar : Z.Characteristic := char_inf_centralizer C
  have hZnorm : Z.Normal := inferInstance
  have hAchar : A.Characteristic := by
    rw [characteristic_iff_le_comap]
    intro e x hx
    rw [mem_comap, mem_centralizer_iff]
    intro c hc
    have h1 : e.symm c ∈ C := by
      rw [← characteristic_iff_map_eq.mp hCchar e.symm]; exact mem_map_of_mem _ hc
    have h2 := congrArg e (mem_centralizer_iff.mp hx (e.symm c) h1)
    simpa using h2
  have hAnorm : A.Normal := inferInstance
  have hZltA : Z < A := lt_of_le_of_ne inf_le_right fun h => hnotle (h ▸ inf_le_left)
  -- Construct B = {x ∈ A | ∀ g : Q, g * x * g⁻¹ * x⁻¹ ∈ Z}
  let B : Subgroup Q :=
    { carrier := {x | x ∈ A ∧ ∀ g : Q, g * x * g⁻¹ * x⁻¹ ∈ Z}
      one_mem' := ⟨one_mem _, fun g => by simp [one_mem]⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun g => by
        have hid : g * (x * y) * g⁻¹ * (x * y)⁻¹ =
            (g * x * g⁻¹ * x⁻¹) * (x * (g * y * g⁻¹ * y⁻¹) * x⁻¹) := by group
        rw [hid]
        exact mul_mem (hx.2 g) (hZnorm.conj_mem _ (hy.2 g) x)⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun g => by
        have hid : g * x⁻¹ * g⁻¹ * x⁻¹⁻¹ = x⁻¹ * (g * x * g⁻¹ * x⁻¹)⁻¹ * x := by group
        rw [hid]
        exact hZnorm.conj_mem' _ (inv_mem (hx.2 g)) x⟩ }
  have hBchar : B.Characteristic := by
    rw [characteristic_iff_le_comap]
    intro e x hx
    refine ⟨(characteristic_iff_le_comap.mp hAchar e) hx.1, fun g => ?_⟩
    have h1 := hx.2 (e.symm g)
    have h2 : e (e.symm g * x * (e.symm g)⁻¹ * x⁻¹) ∈ Z :=
      (characteristic_iff_le_comap.mp hZchar e) h1
    simpa using h2
  -- Show Z < B by passing to Q ⧸ Z
  have hZltB : Z < B := by
    have hZleB : Z ≤ B := fun z hz => ⟨hz.2, fun g =>
      mul_mem (hZnorm.conj_mem z hz g) (inv_mem hz)⟩
    refine lt_of_le_of_ne hZleB ?_
    intro heq
    let f := QuotientGroup.mk' Z
    have hQbar : IsPGroup q (Q ⧸ Z) := hQ.to_quotient Z
    have hAbar_ne : A.map f ≠ ⊥ := by
      intro hbot
      have hAleZ : A ≤ Z := by
        intro a ha
        have h1 : f a = 1 := mem_bot.mp (hbot ▸ mem_map_of_mem f ha)
        exact (QuotientGroup.eq_one_iff a).mp h1
      exact hZltA.not_ge hAleZ
    have : (A.map f).Normal := hAnorm.map f (QuotientGroup.mk'_surjective Z)
    obtain ⟨ybar, hybarA, hybar1, hybarZ⟩ := pgroup_normal_inter_center_ne_bot hQbar (A.map f) hAbar_ne
    obtain ⟨a, haA, rfl⟩ := hybarA
    have haB : a ∈ B := by
      refine ⟨haA, fun g => ?_⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change f (g * a * g⁻¹ * a⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hybarZ (f g)]
      group
    rw [← heq] at haB
    exact hybar1 ((QuotientGroup.eq_one_iff a).mpr haB)
  -- C₁ = C ⊔ B contradicts maximality of C!
  let C₁ : Subgroup Q := C ⊔ B
  have hC₁char : C₁.Characteristic := inferInstance
  have hBleA : B ≤ A := fun x hx => hx.1
  have hZleZ₁ : Z ≤ C₁ ⊓ centralizer (C₁ : Set Q) := by
    intro z hz
    refine ⟨(le_sup_left : C ≤ C₁) hz.1, mem_centralizer_iff.mpr fun y hy => ?_⟩
    have hmem : y ∈ Subgroup.closure ((C : Set Q) ∪ (B : Set Q)) := by
      rwa [← Subgroup.sup_eq_closure]
    refine Subgroup.closure_induction (p := fun y _ => y * z = z * y)
      (fun y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
      (fun a _ ha => by
        calc a⁻¹ * z = a⁻¹ * (z * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * z) * a⁻¹ := by rw [← ha]
          _ = z * a⁻¹ := by group) hmem
    rcases hy with hyC | hyB
    · exact mem_centralizer_iff.mp hz.2 y hyC
    · exact (mem_centralizer_iff.mp (hBleA hyB) z hz.1).symm
  have hC₁comm : ∀ g : Q, ∀ y ∈ C₁, g * y * g⁻¹ * y⁻¹ ∈ C₁ ⊓ centralizer (C₁ : Set Q) := by
    intro g y hy
    apply hZleZ₁
    have hmem : y ∈ Subgroup.closure ((C : Set Q) ∪ (B : Set Q)) := by
      rwa [← Subgroup.sup_eq_closure]
    refine Subgroup.closure_induction (p := fun y _ => g * y * g⁻¹ * y⁻¹ ∈ Z)
      (fun y hy => ?_) (by simp [one_mem])
      (fun a b _ _ ha hb => by
        have hid : g * (a * b) * g⁻¹ * (a * b)⁻¹ =
            (g * a * g⁻¹ * a⁻¹) * (a * (g * b * g⁻¹ * b⁻¹) * a⁻¹) := by group
        rw [hid]
        exact mul_mem ha (hZnorm.conj_mem _ hb a))
      (fun a _ ha => by
        have hid : g * a⁻¹ * g⁻¹ * a⁻¹⁻¹ = a⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * a := by group
        rw [hid]
        exact hZnorm.conj_mem' _ (inv_mem ha) a) hmem
    rcases hy with hyC | hyB
    · exact hCcomm g y hyC
    · exact hyB.2 g
  have hCltC₁ : C < C₁ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    obtain ⟨b, hbB, hbZ⟩ := SetLike.exists_of_lt hZltB
    have hbC : b ∈ C := heq ▸ (le_sup_right : B ≤ C₁) hbB
    exact hbZ ⟨hbC, hBleA hbB⟩
  have hcardlt : Nat.card C < Nat.card C₁ := card_lt_of_lt hCltC₁
  have hle := hCmax C₁ ⟨hC₁char, hC₁comm⟩
  omega

/-- A `q'`-automorphism of a finite `q`-group `Q` that acts trivially on a critical subgroup `C`
is trivial on `Q`. -/
lemma coprime_aut_trivial_of_critical {Q : Type*} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime]
    (hQ : IsPGroup q Q) (C : Subgroup Q)
    (hCcomm : ∀ g : Q, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ centralizer (C : Set Q))
    (hCcent : centralizer (C : Set Q) ≤ C)
    (α : MulAut Q) {k : ℕ} (hk : q.Coprime k) (hαk : α ^ k = 1) (hfix : ∀ c ∈ C, α c = c) :
    ∀ g : Q, α g = g := by
  intro g
  have hd_cent : g⁻¹ * α g ∈ centralizer (C : Set Q) := by
    rw [mem_centralizer_iff]
    intro c hc
    have hcomm := hCcomm g c hc
    have h1 : α (g * c * g⁻¹ * c⁻¹) = g * c * g⁻¹ * c⁻¹ := hfix _ hcomm.1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hfix c hc] at h1
    have h2 : α g * c * (α g)⁻¹ = g * c * g⁻¹ := mul_right_cancel h1
    calc c * (g⁻¹ * α g) = g⁻¹ * (g * c * g⁻¹) * α g := by group
      _ = g⁻¹ * (α g * c * (α g)⁻¹) * α g := by rw [← h2]
      _ = (g⁻¹ * α g) * c := by group
  set d : Q := g⁻¹ * α g
  have hdC : d ∈ C := hCcent hd_cent
  have hαd : α d = d := hfix d hdC
  have hpow : ∀ m : ℕ, (α ^ m) g = g * d ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hαd,
        show α g = g * d by simp [d], mul_assoc, ← pow_succ']
  have h1 := hpow k
  rw [hαk, MulAut.one_apply] at h1
  have hdk : d ^ k = 1 := mul_left_cancel (a := g) (by rw [mul_one]; exact h1.symm)
  obtain ⟨r, hr⟩ := hQ d
  have hdq : d ^ q ^ r = 1 := hr
  have hcop : (q ^ r).Coprime k := hk.pow_left r
  have hord : orderOf d ∣ Nat.gcd (q ^ r) k :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hdq) (orderOf_dvd_of_pow_eq_one hdk)
  rw [hcop.gcd_eq_one] at hord
  have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  exact (inv_mul_eq_one.mp hd1).symm

/-- In a group of nilpotency class ≤ 2, `(a * b) ^ n = a ^ n * b ^ n * [b, a] ^ (n*(n-1)/2)`. -/
lemma class_two_mul_pow {G : Type*} [Group G] (hclass : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G)
    (a b : G) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * (b * a * b⁻¹ * a⁻¹) ^ (n * (n - 1) / 2) := by
  set c : G := b * a * b⁻¹ * a⁻¹
  have hc : c ∈ Subgroup.center G := hclass b a
  have hcomm : ∀ x : G, x * c = c * x := fun x => Subgroup.mem_center_iff.mp hc x
  have hba : b * a = a * b * c := by
    rw [hcomm (a * b)]; dsimp [c]; group
  have hbn_a : ∀ k : ℕ, b ^ k * a = a * b ^ k * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcb : c ^ k * b = b * c ^ k :=
        (Commute.pow_left (show Commute c b from (hcomm b).symm) k).eq
      calc b ^ (k + 1) * a = b ^ k * (b * a) := by rw [pow_succ, mul_assoc]
        _ = b ^ k * (a * b * c) := by rw [hba]
        _ = (b ^ k * a) * b * c := by group
        _ = (a * b ^ k * c ^ k) * b * c := by rw [ih]
        _ = a * b ^ k * (c ^ k * b) * c := by group
        _ = a * b ^ k * (b * c ^ k) * c := by rw [hcb]
        _ = a * b ^ (k + 1) * c ^ (k + 1) := by rw [pow_succ, pow_succ]; group
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have htri : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide)]
    rw [htri]
    have hc1 : c ^ (n * (n - 1) / 2) * a = a * c ^ (n * (n - 1) / 2) :=
      (Commute.pow_left (show Commute c a from (hcomm a).symm) _).eq
    have hc2 : c ^ (n * (n - 1) / 2) * b = b * c ^ (n * (n - 1) / 2) :=
      (Commute.pow_left (show Commute c b from (hcomm b).symm) _).eq
    have hc3 : c ^ n * b = b * c ^ n :=
      (Commute.pow_left (show Commute c b from (hcomm b).symm) _).eq
    calc a ^ n * b ^ n * c ^ (n * (n - 1) / 2) * (a * b)
        = a ^ n * b ^ n * (c ^ (n * (n - 1) / 2) * a) * b := by group
      _ = a ^ n * (b ^ n * a) * c ^ (n * (n - 1) / 2) * b := by rw [hc1]; group
      _ = a ^ n * (a * b ^ n * c ^ n) * c ^ (n * (n - 1) / 2) * b := by rw [hbn_a]
      _ = a ^ (n + 1) * b ^ n * c ^ n * (c ^ (n * (n - 1) / 2) * b) := by rw [pow_succ]; group
      _ = a ^ (n + 1) * b ^ n * (c ^ n * b) * c ^ (n * (n - 1) / 2) := by rw [hc2]; group
      _ = a ^ (n + 1) * b ^ (n + 1) * (c ^ n * c ^ (n * (n - 1) / 2)) := by rw [hc3, pow_succ]; group
      _ = a ^ (n + 1) * b ^ (n + 1) * c ^ (n * (n - 1) / 2 + n) := by
          congr 1; rw [← pow_add, add_comm]

/-- For a group `C` of nilpotency class ≤ 2 and odd prime `q`, `Ω₁(C) = {x ∈ C | x ^ q = 1}`
is a characteristic subgroup, and every `q'`-automorphism fixing `Ω₁(C)` fixes `C`. -/
lemma omega1_class_two {C : Type*} [Group C] [Finite C] {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hCp : IsPGroup q C) (hclass : ∀ a b : C, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center C) :
    ∃ D : Subgroup C, D.Characteristic ∧ (∀ x : C, x ∈ D ↔ x ^ q = 1) ∧
      (∀ (α : MulAut C) (k : ℕ), q.Coprime k → α ^ k = 1 → (∀ d ∈ D, α d = d) → ∀ x : C, α x = x) := by
  have hq : q.Prime := Fact.out
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqdiv : q ∣ q * (q - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hqodd
    have : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [this]; exact dvd_mul_right _ _
  have hmul_pow : ∀ a b : C, (a * b) ^ q = a ^ q * b ^ q * (b * a * b⁻¹ * a⁻¹) ^ (q * (q - 1) / 2) :=
    fun a b => class_two_mul_pow hclass a b q
  have hcomm_n : ∀ a b : C, ∀ n : ℕ, (b * a * b⁻¹ * a⁻¹) ^ n = b ^ n * a * (b ^ n)⁻¹ * a⁻¹ := by
    intro a b n
    set c := b * a * b⁻¹ * a⁻¹
    have hc : c ∈ Subgroup.center C := hclass b a
    have hba : b * a * b⁻¹ = c * a := by dsimp [c]; group
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : b ^ (n + 1) * a * (b ^ (n + 1))⁻¹ = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      have h2 : b ^ n * a * (b ^ n)⁻¹ = c ^ n * a := by
        calc b ^ n * a * (b ^ n)⁻¹ = (b ^ n * a * (b ^ n)⁻¹ * a⁻¹) * a := by group
          _ = c ^ n * a := by rw [← ih]
      have hbc : b * c ^ n * b⁻¹ = c ^ n := by
        have := (Commute.pow_right (show Commute b c from Subgroup.mem_center_iff.mp hc b) n).eq
        rw [this]; group
      calc c ^ (n + 1) = c ^ n * c := pow_succ c n
        _ = c ^ n * (c * a * a⁻¹) := by group
        _ = (b * c ^ n * b⁻¹) * (b * a * b⁻¹) * a⁻¹ := by rw [hbc, hba]; group
        _ = b * (c ^ n * a) * b⁻¹ * a⁻¹ := by group
        _ = b ^ (n + 1) * a * (b ^ (n + 1))⁻¹ * a⁻¹ := by rw [← h2, ← h1]
  let D : Subgroup C :=
    { carrier := {x : C | x ^ q = 1}
      one_mem' := one_pow q
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ q = 1
        change a ^ q = 1 at ha
        change b ^ q = 1 at hb
        rw [hmul_pow, ha, hb, one_mul]
        obtain ⟨m, hm⟩ := hqdiv
        rw [hm, pow_mul, hcomm_n, hb]
        simp
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ q = 1
        change a ^ q = 1 at ha
        rw [inv_pow, ha, inv_one] }
  refine ⟨D, ?_, fun _ => Iff.rfl, ?_⟩
  · rw [characteristic_iff_le_comap]
    intro e x hx
    change (e x) ^ q = 1
    rw [← map_pow, hx, map_one]
  · intro α k hk hαk hfix
    suffices key : ∀ n : ℕ, ∀ x : C, orderOf x ≤ n → α x = x by
      intro x; exact key (orderOf x) x le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hxn
      by_cases hxq : x ^ q = 1
      · exact hfix x hxq
      · have hord_pos : 0 < orderOf x := orderOf_pos x
        have hq_dvd : q ∣ orderOf x := by
          obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp hCp) x
          cases r with
          | zero => exfalso; exact hxq (by rw [orderOf_eq_one_iff.mp (hr.trans (pow_zero q)), one_pow])
          | succ r => rw [hr, pow_succ]; exact dvd_mul_left _ _
        have hlt : orderOf (x ^ q) < n := by
          have h1 : orderOf (x ^ q) = orderOf x / q := by
            rw [orderOf_pow_of_dvd hq.ne_zero hq_dvd]
          have h2 : orderOf x / q < orderOf x := Nat.div_lt_self hord_pos hq.one_lt
          omega
        have hαxq : α (x ^ q) = x ^ q := ih _ hlt (x ^ q) le_rfl
        set d : C := α x * x⁻¹
        have hdq : d ^ q = 1 := by
          rw [hmul_pow, ← map_pow, hαxq, inv_pow, mul_inv_cancel, one_mul]
          obtain ⟨m, hm⟩ := hqdiv
          rw [hm, pow_mul, hcomm_n, inv_pow]
          have hcomm_xq : (x ^ q)⁻¹ * α x * x ^ q * (α x)⁻¹ = 1 := by
            have hx_comm : α x * α (x ^ q) = α (x ^ q) * α x := by
              rw [← map_mul, ← map_mul, pow_mul_comm']
            rw [hαxq] at hx_comm
            calc (x ^ q)⁻¹ * α x * x ^ q * (α x)⁻¹
                = (x ^ q)⁻¹ * (α x * x ^ q) * (α x)⁻¹ := by group
              _ = (x ^ q)⁻¹ * (x ^ q * α x) * (α x)⁻¹ := by rw [hx_comm]
              _ = 1 := by group
          rw [inv_inv] at *
          simpa using congrArg (· ^ m) hcomm_xq
        have hαd : α d = d := hfix d hdq
        have hpow : ∀ m : ℕ, (α ^ m) x = d ^ m * x := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', MulAut.mul_apply, ihm, map_mul, map_pow, hαd,
              show α x = d * x by simp [d], ← mul_assoc, ← pow_succ]
        have h1 := hpow k
        rw [hαk, MulAut.one_apply] at h1
        have hdk : d ^ k = 1 := mul_right_cancel (b := x) (by rw [one_mul]; exact h1.symm)
        have hord : orderOf d ∣ Nat.gcd q k :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hdq) (orderOf_dvd_of_pow_eq_one hdk)
        rw [hk.gcd_eq_one] at hord
        have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
        exact mul_inv_eq_one.mp hd1

/-- If `D` has exponent `q` (odd prime), class ≤ 2, and no `E_{q^3}`, then `D ⧸ commutator D`
is an elementary abelian `q`-group of `finrank ≤ 2` over `ZMod q`, and every `q'`-automorphism
of `D` inducing the identity on `D ⧸ commutator D` is the identity on `D`. -/
lemma rank2_omega1_quot {D : Type*} [Group D] [Finite D] {q : ℕ} [Fact q.Prime]
    (hexp : ∀ x : D, x ^ q = 1) (hclass : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center D)
    (hrank : ¬ ∃ A : Subgroup D, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A) :
    let W := D ⧸ commutator D
    Nat.card W ≤ q ^ 2 ∧
    (∀ (α : MulAut D) (k : ℕ), q.Coprime k → α ^ k = 1 →
      (∀ x : D, QuotientGroup.mk (s := commutator D) (α x) = QuotientGroup.mk x) →
      ∀ x : D, α x = x) := by
  have hq : q.Prime := Fact.out
  have hcomm_le_Z : commutator D ≤ Subgroup.center D := by
    change ⁅(⊤ : Subgroup D), ⊤⁆ ≤ Subgroup.center D
    rw [Subgroup.commutator_le]
    intro a _ b _
    exact hclass a b
  -- Step 1: Bound |D ⧸ commutator D| ≤ q^2
  have hcard : Nat.card (D ⧸ commutator D) ≤ q ^ 2 := by
    by_cases hDcomm : ∀ a b : D, a * b = b * a
    · -- D is abelian, so |D| < q^3, and |D| is a power of q, so |D| ≤ q^2!
      have hDp : IsPGroup q D := fun x => ⟨1, by rw [pow_one]; exact hexp x⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hDp
      have hlt : Nat.card D < q ^ 3 := by
        by_contra hge; push Not at hge
        exact hrank ⟨⊤, fun a _ b _ => hDcomm a b, fun a _ => hexp a, by rwa [card_top]⟩
      have hk2 : k ≤ 2 := by
        by_contra h3; push Not at h3
        have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
        omega
      have hqle : Nat.card (D ⧸ commutator D) ≤ Nat.card D :=
        Nat.le_of_dvd Nat.card_pos (by
          rw [← Subgroup.index_eq_card]
          exact Subgroup.index_dvd_card _)
      exact hqle.trans (hk ▸ Nat.pow_le_pow_right hq.pos hk2)
    · -- D is nonabelian: first show |center D| = q, and commutator D = center D!
      push Not at hDcomm
      obtain ⟨a0, b0, hab0⟩ := hDcomm
      have hZ_ne : Subgroup.center D ≠ ⊥ := by
        intro hbot
        have h1 := hclass a0 b0
        rw [hbot, mem_bot] at h1
        exact hab0 (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1))
      have hDp : IsPGroup q D := fun x => ⟨1, by rw [pow_one]; exact hexp x⟩
      have hZp : IsPGroup q (Subgroup.center D) := hDp.to_subgroup _
      obtain ⟨kz, hkz⟩ := IsPGroup.iff_card.mp hZp
      have hkz1 : kz = 1 := by
        by_contra hne
        have hkz0 : kz ≠ 0 := by
          rintro rfl
          exact hZ_ne (Subgroup.card_eq_one.mp (hkz.trans (pow_zero q)))
        have hkz2 : 2 ≤ kz := by omega
        -- Pick x ∉ center D; then center D ⊔ zpowers x is abelian of order ≥ q^3!
        obtain ⟨x, hxZ⟩ : ∃ x : D, x ∉ Subgroup.center D := by
          by_contra h; push Not at h
          exact hab0 (Subgroup.mem_center_iff.mp (h b0) a0)
        let A := Subgroup.center D ⊔ Subgroup.zpowers x
        have hAcomm : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u := by
          have hmem : ∀ u ∈ A, ∃ z ∈ Subgroup.center D, ∃ k : ℤ, u = z * x ^ k := by
            intro u hu
            rw [Subgroup.mem_sup_of_normal_left] at hu
            obtain ⟨z, hz, y, ⟨k, rfl⟩, rfl⟩ := hu
            exact ⟨z, hz, k, rfl⟩
          intro u hu v hv
          obtain ⟨zu, hzu, ku, rfl⟩ := hmem u hu
          obtain ⟨zv, hzv, kv, rfl⟩ := hmem v hv
          have h2 := Subgroup.mem_center_iff.mp hzv (x ^ ku)
          have h3 := Subgroup.mem_center_iff.mp hzv zu
          have h4 := Subgroup.mem_center_iff.mp hzu (x ^ kv)
          calc zu * x ^ ku * (zv * x ^ kv) = zu * (x ^ ku * zv) * x ^ kv := by group
            _ = zu * (zv * x ^ ku) * x ^ kv := by rw [h2]
            _ = (zu * zv) * (x ^ ku * x ^ kv) := by group
            _ = (zv * zu) * (x ^ kv * x ^ ku) := by rw [h3, ← zpow_add, add_comm ku kv, zpow_add]
            _ = zv * (zu * x ^ kv) * x ^ ku := by group
            _ = zv * (x ^ kv * zu) * x ^ ku := by rw [← h4]
            _ = zv * x ^ kv * (zu * x ^ ku) := by group
        have hZltA : Subgroup.center D < A := lt_of_le_of_ne le_sup_left fun h =>
          hxZ (h ▸ (le_sup_right : Subgroup.zpowers x ≤ A) (mem_zpowers x))
        have hAp : IsPGroup q A := hDp.to_subgroup A
        obtain ⟨ka, hka⟩ := IsPGroup.iff_card.mp hAp
        have hlt : q ^ kz < q ^ ka := by
          rw [← hkz, ← hka]; exact card_lt_of_lt hZltA
        have hka3 : 3 ≤ ka := by
          have : kz < ka := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
          omega
        exact hrank ⟨A, hAcomm, fun u _ => hexp u, hka ▸ Nat.pow_le_pow_right hq.pos hka3⟩
      have hZcard : Nat.card (Subgroup.center D) = q := by rw [hkz, hkz1, pow_one]
      have hcomm_eq_Z : commutator D = Subgroup.center D := by
        have hne : commutator D ≠ ⊥ := by
          intro hbot
          have h1 : a0 * b0 * a0⁻¹ * b0⁻¹ ∈ commutator D :=
            Subgroup.commutator_mem_commutator (mem_top a0) (mem_top b0)
          rw [hbot, mem_bot] at h1
          exact hab0 (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1))
        have hcp : IsPGroup q (commutator D) := hDp.to_subgroup _
        obtain ⟨kc, hkc⟩ := IsPGroup.iff_card.mp hcp
        have hkc0 : kc ≠ 0 := by
          rintro rfl; exact hne (Subgroup.card_eq_one.mp (hkc.trans (pow_zero q)))
        have hle := card_le_of_le hcomm_le_Z
        rw [hkc, hZcard] at hle
        have hkc1 : kc = 1 := by
          have : kc ≤ 1 := (Nat.pow_le_pow_iff_right hq.one_lt).mp (by simpa using hle)
          omega
        exact Subgroup.eq_of_le_of_card_ge hcomm_le_Z (by rw [hkc, hkc1, pow_one, hZcard])
      -- Now show |D ⧸ center D| ≤ q^2: if ≥ q^3, pick x ∉ Z(D), then C_D(x) = ker(y ↦ [x, y])
      -- has index ≤ q in D, so |C_D(x)| ≥ q^3, pick y ∈ C_D(x) \ ⟨Z(D), x⟩ -> ⟨Z(D), x, y⟩ ≥ q^3!
      rw [hcomm_eq_Z]
      by_contra hgt
      push Not at hgt
      have hQbar : IsPGroup q (D ⧸ Subgroup.center D) := hDp.to_quotient _
      obtain ⟨kbar, hkbar⟩ := IsPGroup.iff_card.mp hQbar
      have hkbar3 : 3 ≤ kbar := by
        by_contra h; push Not at h
        have : q ^ kbar ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos (by omega)
        omega
      have hDcard : Nat.card D = q ^ (kbar + 1) := by
        rw [← (Subgroup.center D).index_mul_card, Subgroup.index_eq_card, hkbar, hZcard, pow_succ]
      obtain ⟨x, hxZ⟩ : ∃ x : D, x ∉ Subgroup.center D := by
        by_contra h; push Not at h
        exact hab0 (Subgroup.mem_center_iff.mp (h b0) a0)
      -- Map φ : D →* center D given by y ↦ x * y * x⁻¹ * y⁻¹ (hom since class ≤ 2!)
      let φ : D →* Subgroup.center D :=
        { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hclass x y⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun y₁ y₂ => Subtype.ext (by
            have hc1 : x * y₂ * x⁻¹ * y₂⁻¹ ∈ Subgroup.center D := hclass x y₂
            have hcomm1 := Subgroup.mem_center_iff.mp hc1 y₁
            change x * (y₁ * y₂) * x⁻¹ * (y₁ * y₂)⁻¹ = (x * y₁ * x⁻¹ * y₁⁻¹) * (x * y₂ * x⁻¹ * y₂⁻¹)
            calc x * (y₁ * y₂) * x⁻¹ * (y₁ * y₂)⁻¹
                = (x * y₁ * x⁻¹ * y₁⁻¹) * (y₁ * (x * y₂ * x⁻¹ * y₂⁻¹) * y₁⁻¹) := by group
              _ = (x * y₁ * x⁻¹ * y₁⁻¹) * (x * y₂ * x⁻¹ * y₂⁻¹) := by rw [hcomm1]; group) }
      -- ker φ = centralizer {x}, and |D| / |ker φ| = |φ.range| ≤ |center D| = q, so |ker φ| ≥ q^3!
      have hker_card : q ^ 3 ≤ Nat.card φ.ker := by
        have hmul := φ.ker.index_mul_card
        have hidx : φ.ker.index ≤ q := by
          rw [φ.ker.index_eq_card]
          have e := QuotientGroup.quotientKerEquivRange φ
          rw [Nat.card_congr e.toEquiv]
          exact (card_le_of_le (le_top : φ.range ≤ ⊤)).trans (by rw [card_top, hZcard])
        have hq4 : q ^ 4 ≤ Nat.card D := hDcard ▸ Nat.pow_le_pow_right hq.pos (by omega)
        have h1 : q * q ^ 3 ≤ q * Nat.card φ.ker := by
          calc q * q ^ 3 = q ^ 4 := by ring
            _ ≤ Nat.card D := hq4
            _ = φ.ker.index * Nat.card φ.ker := hmul.symm
            _ ≤ q * Nat.card φ.ker := Nat.mul_le_mul_right _ hidx
        exact Nat.le_of_mul_le_mul_left h1 hq.pos
      -- Let K = center D ⊔ zpowers x ≤ φ.ker; |K| = q^2 < q^3 ≤ |φ.ker|, pick y ∈ φ.ker \ K!
      let K : Subgroup D := Subgroup.center D ⊔ Subgroup.zpowers x
      have hKle : K ≤ φ.ker := by
        refine sup_le ?_ ?_
        · intro z hz
          apply Subtype.ext
          change x * z * x⁻¹ * z⁻¹ = 1
          rw [Subgroup.mem_center_iff.mp hz x]; group
        · rintro _ ⟨k, rfl⟩
          apply Subtype.ext
          change x * x ^ k * x⁻¹ * (x ^ k)⁻¹ = 1
          have : x * x ^ k = x ^ k * x := (Commute.zpow_right (Commute.refl x) k).eq
          rw [this]; group
      have hKcard : Nat.card K = q ^ 2 := by
        have hdisj : Subgroup.center D ⊓ Subgroup.zpowers x = ⊥ := by
          rw [eq_bot_iff]
          rintro z ⟨hzZ, ⟨k, rfl⟩⟩
          rw [mem_bot]
          by_contra hne
          have hx_ord : orderOf x = q := orderOf_eq_prime (hexp x) (fun h => hxZ (h ▸ one_mem _))
          have hxk : x ∈ Subgroup.zpowers (x ^ k) := by
            have h1 : IsCoprime k (q : ℤ) := by
              rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
              refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => hne ?_
              have h2 : (q : ℤ) ∣ k := Int.natCast_dvd.mpr hd
              exact orderOf_dvd_iff_zpow_eq_one.mp (hx_ord ▸ h2)
            obtain ⟨u, v, huv⟩ := h1
            refine ⟨u, ?_⟩
            change (x ^ k) ^ u = x
            rw [← zpow_mul, mul_comm, eq_sub_of_add_eq huv, zpow_sub, zpow_one, mul_comm v,
              zpow_mul, zpow_natCast, hexp x, one_zpow, inv_one, mul_one]
          have hle : Subgroup.zpowers (x ^ k) ≤ Subgroup.center D := Subgroup.zpowers_le.mpr hzZ
          exact hxZ (hle hxk)
        have hzx : Nat.card (Subgroup.zpowers x) = q := by
          rw [Nat.card_zpowers, orderOf_eq_prime (hexp x) (fun h => hxZ (h ▸ one_mem _))]
        let fmul : Subgroup.center D × Subgroup.zpowers x → K :=
          fun p => ⟨p.1.1 * p.2.1, K.mul_mem ((le_sup_left : Subgroup.center D ≤ K) p.1.2)
            ((le_sup_right : Subgroup.zpowers x ≤ K) p.2.2)⟩
        have hbij : Function.Bijective fmul := by
          constructor
          · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
            have h1 : (a₁ : D) * b₁ = a₂ * b₂ := congrArg Subtype.val h
            have h2 : (a₂ : D)⁻¹ * a₁ = b₂ * (b₁ : D)⁻¹ := by
              calc (a₂ : D)⁻¹ * a₁ = (a₂ : D)⁻¹ * (a₁ * b₁) * (b₁ : D)⁻¹ := by group
                _ = (a₂ : D)⁻¹ * (a₂ * b₂) * (b₁ : D)⁻¹ := by rw [h1]
                _ = b₂ * (b₁ : D)⁻¹ := by group
            have hmem : (a₂ : D)⁻¹ * a₁ ∈ Subgroup.center D ⊓ Subgroup.zpowers x :=
              ⟨(Subgroup.center D).mul_mem ((Subgroup.center D).inv_mem a₂.2) a₁.2,
                h2 ▸ (Subgroup.zpowers x).mul_mem b₂.2 ((Subgroup.zpowers x).inv_mem b₁.2)⟩
            rw [hdisj, mem_bot] at hmem
            have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
            have hb : b₁ = b₂ := Subtype.ext (mul_inv_eq_one.mp (h2 ▸ hmem)).symm
            exact Prod.ext ha hb
          · rintro ⟨u, hu⟩
            rw [Subgroup.mem_sup_of_normal_left] at hu
            obtain ⟨a, ha, b, hb, rfl⟩ := hu
            exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
        rw [← Nat.card_congr (Equiv.ofBijective fmul hbij), Nat.card_prod, hZcard, hzx, pow_two]
      -- Pick y ∈ φ.ker \ K; then A = K ⊔ zpowers y is abelian of order ≥ q^3!
      have hKlt : K < φ.ker := lt_of_le_of_ne hKle fun h => by
        rw [← h, hKcard] at hker_card
        have := (Nat.pow_le_pow_iff_right hq.one_lt).mp hker_card
        omega
      obtain ⟨y, hyker, hyK⟩ := SetLike.exists_of_lt hKlt
      let A : Subgroup D := K ⊔ Subgroup.zpowers y
      have hxy : x * y = y * x := by
        have h1 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val hyker
        exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
      have hAcomm : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u := by
        -- K = Z(D) ⊔ ⟨x⟩ is abelian and y commutes with both Z(D) and x, so A is abelian!
        have hKcomm_y : ∀ u ∈ K, u * y = y * u := by
          intro u hu
          rw [Subgroup.mem_sup_of_normal_left] at hu
          obtain ⟨z, hz, _, ⟨k, rfl⟩, rfl⟩ := hu
          have h1 := Subgroup.mem_center_iff.mp hz y
          have h2 : x ^ k * y = y * x ^ k := (Commute.zpow_left (show Commute x y from hxy) k).eq
          calc z * x ^ k * y = z * (x ^ k * y) := by group
            _ = z * (y * x ^ k) := by rw [h2]
            _ = y * (z * x ^ k) := by rw [← mul_assoc, ← h1, mul_assoc]
        have hKcomm : ∀ u ∈ K, ∀ v ∈ K, u * v = v * u := by
          intro u hu v hv
          rw [Subgroup.mem_sup_of_normal_left] at hu hv
          obtain ⟨zu, hzu, _, ⟨ku, rfl⟩, rfl⟩ := hu
          obtain ⟨zv, hzv, _, ⟨kv, rfl⟩, rfl⟩ := hv
          have h2 := Subgroup.mem_center_iff.mp hzv (x ^ ku)
          have h3 := Subgroup.mem_center_iff.mp hzv zu
          have h4 := Subgroup.mem_center_iff.mp hzu (x ^ kv)
          calc zu * x ^ ku * (zv * x ^ kv) = zu * (x ^ ku * zv) * x ^ kv := by group
            _ = zu * (zv * x ^ ku) * x ^ kv := by rw [h2]
            _ = (zu * zv) * (x ^ ku * x ^ kv) := by group
            _ = (zv * zu) * (x ^ kv * x ^ ku) := by rw [h3, ← zpow_add, add_comm ku kv, zpow_add]
            _ = zv * (zu * x ^ kv) * x ^ ku := by group
            _ = zv * (x ^ kv * zu) * x ^ ku := by rw [← h4]
            _ = zv * x ^ kv * (zu * x ^ ku) := by group
        intro u hu v hv
        have hu' : u ∈ Subgroup.closure ((K : Set D) ∪ (Subgroup.zpowers y : Set D)) := by
          rwa [← Subgroup.sup_eq_closure]
        have hv' : v ∈ Subgroup.closure ((K : Set D) ∪ (Subgroup.zpowers y : Set D)) := by
          rwa [← Subgroup.sup_eq_closure]
        -- Even simpler: show every element of K ∪ zpowers y commutes with every element of K ∪ zpowers y!
        have hgen : ∀ a ∈ (K : Set D) ∪ (Subgroup.zpowers y : Set D),
            ∀ b ∈ (K : Set D) ∪ (Subgroup.zpowers y : Set D), a * b = b * a := by
          rintro a (ha | ⟨ka, rfl⟩) b (hb | ⟨kb, rfl⟩)
          · exact hKcomm a ha b hb
          · exact (Commute.zpow_right (show Commute a y from hKcomm_y a ha) kb).eq
          · exact (Commute.zpow_left (show Commute y b from (hKcomm_y b hb).symm) ka).eq
          · rw [← zpow_add, ← zpow_add, add_comm]
        -- Commute on closure from commute on generators:
        have hcomm_closure : ∀ a ∈ Subgroup.closure ((K : Set D) ∪ (Subgroup.zpowers y : Set D)),
            ∀ b ∈ (K : Set D) ∪ (Subgroup.zpowers y : Set D), a * b = b * a := by
          intro a ha
          refine Subgroup.closure_induction (fun x hx b hb => hgen x hx b hb)
            (fun b _ => by simp)
            (fun x₁ x₂ _ _ h1 h2 b hb => by rw [mul_assoc, h2 b hb, ← mul_assoc, h1 b hb, mul_assoc])
            (fun x _ hx b hb => by
              calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
                _ = x⁻¹ * (x * b) * x⁻¹ := by rw [← hx b hb]
                _ = b * x⁻¹ := by group) ha
        refine Subgroup.closure_induction (fun b hb => hcomm_closure u hu' b hb)
          (by simp)
          (fun b₁ b₂ _ _ h1 h2 => by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc])
          (fun b _ hb => by
            calc u * b⁻¹ = b⁻¹ * (b * u) * b⁻¹ := by group
              _ = b⁻¹ * (u * b) * b⁻¹ := by rw [← hb]
              _ = b⁻¹ * u := by group) hv'
      have hKltA : K < A := lt_of_le_of_ne le_sup_left fun h =>
        hyK (h ▸ (le_sup_right : Subgroup.zpowers y ≤ A) (mem_zpowers y))
      have hAp : IsPGroup q A := hDp.to_subgroup A
      obtain ⟨ka, hka⟩ := IsPGroup.iff_card.mp hAp
      have hlt : q ^ 2 < q ^ ka := by
        rw [← hKcard, ← hka]; exact card_lt_of_lt hKltA
      have hka3 : 3 ≤ ka := by
        have : 2 < ka := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
        omega
      exact hrank ⟨A, hAcomm, fun u _ => hexp u, hka ▸ Nat.pow_le_pow_right hq.pos hka3⟩
  -- Step 2: Every q'-automorphism fixing D ⧸ commutator D fixes D!
  refine ⟨hcard, fun α k hk hαk hqfix => ?_⟩
  have hfix_comm : ∀ c ∈ commutator D, α c = c := by
    let Fix : Subgroup D :=
      { carrier := {c : D | α c = c}
        one_mem' := map_one α
        mul_mem' := fun {a b} ha hb => by change α (a * b) = a * b; rw [map_mul, ha, hb]
        inv_mem' := fun {a} ha => by change α a⁻¹ = a⁻¹; rw [map_inv, ha] }
    have hle : commutator D ≤ Fix := by
      change ⁅(⊤ : Subgroup D), ⊤⁆ ≤ Fix
      rw [Subgroup.commutator_le]
      intro a _ b _
      change α (a * b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹
      have ha : a⁻¹ * α a ∈ commutator D := QuotientGroup.eq.mp (hqfix a).symm
      have hb : b⁻¹ * α b ∈ commutator D := QuotientGroup.eq.mp (hqfix b).symm
      have hza : a⁻¹ * α a ∈ Subgroup.center D := hcomm_le_Z ha
      have hzb : b⁻¹ * α b ∈ Subgroup.center D := hcomm_le_Z hb
      set za := a⁻¹ * α a
      set zb := b⁻¹ * α b
      have hαa : α a = a * za := by simp [za]
      have hαb : α b = b * zb := by simp [zb]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hαa, hαb]
      have hc1 := Subgroup.mem_center_iff.mp hza b
      have hc2 := Subgroup.mem_center_iff.mp hza zb
      have hc4 := Subgroup.mem_center_iff.mp hzb a⁻¹
      calc a * za * (b * zb) * (a * za)⁻¹ * (b * zb)⁻¹
          = a * (za * b) * zb * za⁻¹ * a⁻¹ * zb⁻¹ * b⁻¹ := by group
        _ = a * (b * za) * zb * za⁻¹ * a⁻¹ * zb⁻¹ * b⁻¹ := by rw [← hc1]
        _ = a * b * (za * zb) * za⁻¹ * a⁻¹ * zb⁻¹ * b⁻¹ := by group
        _ = a * b * (zb * za) * za⁻¹ * a⁻¹ * zb⁻¹ * b⁻¹ := by rw [← hc2]
        _ = a * b * (zb * a⁻¹) * zb⁻¹ * b⁻¹ := by group
        _ = a * b * (a⁻¹ * zb) * zb⁻¹ * b⁻¹ := by rw [← hc4]
        _ = a * b * a⁻¹ * b⁻¹ := by group
    exact fun c hc => hle hc
  intro x
  have hdx : x⁻¹ * α x ∈ commutator D := QuotientGroup.eq.mp (hqfix x).symm
  set d := x⁻¹ * α x
  have hαd : α d = d := hfix_comm d hdx
  have hpow : ∀ m : ℕ, (α ^ m) x = x * d ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hαd,
        show α x = x * d by simp [d], mul_assoc, ← pow_succ']
  have h1 := hpow k
  rw [hαk, MulAut.one_apply] at h1
  have hdk : d ^ k = 1 := mul_left_cancel (a := x) (by rw [mul_one]; exact h1.symm)
  have hdq : d ^ q = 1 := hexp d
  have hord : orderOf d ∣ Nat.gcd q k :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hdq) (orderOf_dvd_of_pow_eq_one hdk)
  rw [hk.gcd_eq_one] at hord
  have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  exact (inv_mul_eq_one.mp hd1).symm





/-- A group whose commutator subgroup lies in the center is nilpotent (class ≤ 2). -/
lemma isNilpotent_of_commutator_le_center {A : Type*} [Group A]
    (h : commutator A ≤ Subgroup.center A) : Group.IsNilpotent A := by
  rw [← Group.isNilpotent_top, Subgroup.isNilpotent_iff_lowerCentralSeries]
  refine ⟨2, ?_⟩
  rw [eq_bot_iff]
  change ⁅(⊤ : Subgroup A).lowerCentralSeries 1, (⊤ : Subgroup A)⁆ ≤ ⊥
  rw [Subgroup.commutator_le]
  intro x hx y _
  have hx' : x ∈ Subgroup.center A := h (by rwa [← Subgroup.top_lowerCentralSeries_one])
  rw [mem_bot]
  change x * y * x⁻¹ * y⁻¹ = 1
  rw [← Subgroup.mem_center_iff.mp hx' y]; group

/-- Surjective image of a nilpotent group is nilpotent. -/
lemma isNilpotent_of_surjective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : Group.IsNilpotent H := by
  rw [← Group.isNilpotent_top, Subgroup.isNilpotent_iff_lowerCentralSeries]
  have hG : Group.IsNilpotent (⊤ : Subgroup G) := Group.isNilpotent_top.mpr inferInstance
  rw [Subgroup.isNilpotent_iff_lowerCentralSeries] at hG
  obtain ⟨n, hn⟩ := hG
  refine ⟨n, ?_⟩
  have htop : (⊤ : Subgroup G).map f = ⊤ := by
    rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := hf y; exact mem_map_of_mem f (mem_top x)
  rw [← htop, ← Subgroup.map_lowerCentralSeries, hn, Subgroup.map_bot]

lemma isPGroup_of_le {G : Type*} [Group G] {p : ℕ} {H K : Subgroup G}
    (hK : IsPGroup p K) (hle : H ≤ K) : IsPGroup p H := fun x => by
  obtain ⟨k, hk⟩ := hK ⟨x.1, hle x.2⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩

lemma isPGroup_subgroupOf {G : Type*} [Group G] {p : ℕ} {H K : Subgroup G}
    (hH : IsPGroup p H) : IsPGroup p (H.subgroupOf K) := fun x => by
  obtain ⟨k, hk⟩ := hH ⟨x.1.1, x.2⟩
  exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩

/-- In a finite solvable group `G`, there exists a normal nilpotent subgroup `F` with `C_G(F) ≤ F`. -/
lemma exists_fitting {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧ centralizer (F : Set G) ≤ F := by
  have hfin : {K : Subgroup G | K.Normal ∧ Group.IsNilpotent K}.Finite := Set.toFinite _
  have hne : {K : Subgroup G | K.Normal ∧ Group.IsNilpotent K}.Nonempty :=
    ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨F, ⟨hFnorm, hFnil⟩, hFmax⟩ :=
    Set.exists_max_image _ (fun K : Subgroup G => Nat.card K) hfin hne
  refine ⟨F, hFnorm, hFnil, ?_⟩
  by_contra hnotle
  set C : Subgroup G := centralizer (F : Set G) with hC
  have hCnorm : C.Normal := by
    constructor
    intro c hc g
    rw [mem_centralizer_iff]
    intro f hf
    have h1 : g⁻¹ * f * g ∈ F := hFnorm.conj_mem' f hf g
    have h2 := mem_centralizer_iff.mp hc (g⁻¹ * f * g) h1
    calc f * (g * c * g⁻¹) = g * ((g⁻¹ * f * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * f * g)) * g⁻¹ := by rw [h2]
      _ = g * c * g⁻¹ * f := by group
  set Z : Subgroup G := F ⊓ C with hZ
  have hZnorm : Z.Normal := inferInstance
  have hZltC : Z < C := lt_of_le_of_ne inf_le_right fun h => hnotle (h ▸ inf_le_left)
  let f := QuotientGroup.mk' Z
  set Cbar : Subgroup (G ⧸ Z) := C.map f with hCbar
  have hCbar_norm : Cbar.Normal := hCnorm.map f (QuotientGroup.mk'_surjective Z)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot
    apply hZltC.not_ge
    intro c hc
    have h1 : f c = 1 := mem_bot.mp (hbot ▸ mem_map_of_mem f hc)
    exact (QuotientGroup.eq_one_iff c).mp h1
  -- Choose a minimal nontrivial normal subgroup K of G ⧸ Z contained in Cbar
  have hfinK : {K : Subgroup (G ⧸ Z) | K ≠ ⊥ ∧ K.Normal ∧ K ≤ Cbar}.Finite := Set.toFinite _
  have hneK : {K : Subgroup (G ⧸ Z) | K ≠ ⊥ ∧ K.Normal ∧ K ≤ Cbar}.Nonempty :=
    ⟨Cbar, hCbar_ne, hCbar_norm, le_rfl⟩
  obtain ⟨K, ⟨hKne, hKnorm, hKle⟩, hKmin⟩ :=
    Set.exists_min_image _ (fun K : Subgroup (G ⧸ Z) => Nat.card K) hfinK hneK
  have hKcomm : ⁅K, K⁆ = ⊥ := by
    by_contra hne'
    have hlt : ⁅K, K⁆ < K := Group.IsSolvable.commutator_lt_of_ne_bot hKne
    have hcard_lt : Nat.card (⁅K, K⁆ : Subgroup (G ⧸ Z)) < Nat.card K := card_lt_of_lt hlt
    have hle' : Nat.card K ≤ Nat.card (⁅K, K⁆ : Subgroup (G ⧸ Z)) :=
      hKmin ⁅K, K⁆ ⟨hne', Subgroup.commutator_normal K K, hlt.le.trans hKle⟩
    omega
  -- Pull K back to A = K.comap f ≤ C
  set A : Subgroup G := K.comap f with hA
  have hAnorm : A.Normal := Subgroup.Normal.comap hKnorm f
  have hAleC : A ≤ C := by
    intro a ha
    have hfa : f a ∈ C.map f := hKle ha
    obtain ⟨c, hc, hfc⟩ := hfa
    have hca : c⁻¹ * a ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
      change f (c⁻¹ * a) = 1; rw [map_mul, map_inv, hfc, inv_mul_cancel])
    have : a = c * (c⁻¹ * a) := by group
    rw [this]; exact C.mul_mem hc hca.2
  have hZleA : Z ≤ A := by
    intro z hz
    change f z ∈ K
    have hfz : f z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [hfz]
    exact K.one_mem
  have hZltA : Z < A := lt_of_le_of_ne hZleA fun heq => by
    apply hKne
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z y
    have haA : a ∈ A := hy
    rw [← heq] at haA
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr haA)
  -- A has commutator A ≤ center A, hence A is nilpotent!
  have hAnil : Group.IsNilpotent A := by
    apply isNilpotent_of_commutator_le_center
    change ⁅(⊤ : Subgroup A), ⊤⁆ ≤ Subgroup.center A
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_center_iff]
    intro z
    apply Subtype.ext
    have hxyZ : (x : G) * y * (x : G)⁻¹ * (y : G)⁻¹ ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹) = 1
      have hmem : f x.1 * f y.1 * (f x.1)⁻¹ * (f y.1)⁻¹ ∈ ⁅K, K⁆ :=
        Subgroup.commutator_mem_commutator x.2 y.2
      rw [hKcomm, mem_bot] at hmem
      simpa [map_mul, map_inv] using hmem
    -- Elements of Z ≤ F commute with elements of A ≤ C = centralizer F!
    exact (mem_centralizer_iff.mp (hAleC z.2) _ hxyZ.1).symm
  -- F ⊔ A is normal and nilpotent (surjective image of F × A since A ≤ centralizer F)!
  let FA : Subgroup G := F ⊔ A
  have hFAnorm : FA.Normal := inferInstance
  let φ : F × A →* FA :=
    { toFun := fun p => ⟨(p.1 : G) * p.2, FA.mul_mem ((le_sup_left : F ≤ FA) p.1.2)
        ((le_sup_right : A ≤ FA) p.2.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q => Subtype.ext (by
        have hc : (p.2 : G) * q.1 = q.1 * p.2 :=
          (mem_centralizer_iff.mp (hAleC p.2.2) q.1 q.1.2).symm
        change (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * p.2 * ((q.1 : G) * q.2)
        calc (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * (q.1 * p.2) * q.2 := by group
          _ = (p.1 : G) * (p.2 * q.1) * q.2 := by rw [← hc]
          _ = (p.1 : G) * p.2 * ((q.1 : G) * q.2) := by group) }
  have hφsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_sup_of_normal_left] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  have hFAnil : Group.IsNilpotent FA := isNilpotent_of_surjective φ hφsurj
  have hFltFA : F < FA := lt_of_le_of_ne le_sup_left fun heq => by
    obtain ⟨a, haA, haZ⟩ := SetLike.exists_of_lt hZltA
    have haF : a ∈ F := heq ▸ (le_sup_right : A ≤ FA) haA
    exact haZ ⟨haF, hAleC haA⟩
  have hcardlt : Nat.card F < Nat.card FA := card_lt_of_lt hFltFA
  have hle := hFmax FA ⟨hFAnorm, hFAnil⟩
  omega

/-- Largest normal `sig`-subgroup `O_sig(M)` of a finite group `M`. -/
lemma exists_O_sigma {M : Type*} [Group M] [Finite M] (sig : ℕ → Prop) :
    ∃ (N : Subgroup M) (_ : N.Normal), (∀ p : ℕ, p.Prime → p ∣ Nat.card N → sig p) ∧
      ∀ K : Subgroup (M ⧸ N), K.Normal → (∀ p : ℕ, p.Prime → p ∣ Nat.card K → sig p) → K = ⊥ := by
  have hfin : {N : Subgroup M | N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → sig p}.Finite :=
    Set.toFinite _
  have hne : {N : Subgroup M | N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → sig p}.Nonempty :=
    ⟨⊥, inferInstance, fun p hp hd => by
      rw [card_bot] at hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one⟩
  obtain ⟨N, ⟨hNnorm, hNsig⟩, hNmax⟩ :=
    Set.exists_max_image _ (fun N : Subgroup M => Nat.card N) hfin hne
  refine ⟨N, hNnorm, hNsig, fun K hKnorm hKsig => ?_⟩
  let f := QuotientGroup.mk' N
  let L : Subgroup M := K.comap f
  have hLnorm : L.Normal := Subgroup.Normal.comap hKnorm f
  have hNleL : N ≤ L := by
    intro n hn; change f n ∈ K
    have hfn : f n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [hfn]; exact K.one_mem
  have hLcard : Nat.card L = Nat.card K * Nat.card N := by
    let g : L →* K :=
      { toFun := fun x => ⟨f x.1, x.2⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1) }
    have hgsurj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker : Nat.card g.ker = Nat.card N := by
      let e : N ≃ g.ker :=
        { toFun := fun n => ⟨⟨n.1, hNleL n.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff n.1).mpr n.2)⟩
          invFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr e).symm
    have hquot : Nat.card (L ⧸ g.ker) = Nat.card K :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).toEquiv
    rw [← g.ker.index_mul_card, Subgroup.index_eq_card, hquot, hker]
  have hLsig : ∀ p : ℕ, p.Prime → p ∣ Nat.card L → sig p := by
    intro p hp hd
    rw [hLcard] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact hKsig p hp h1
    · exact hNsig p hp h2
  have hle := hNmax L ⟨hLnorm, hLsig⟩
  rw [hLcard] at hle
  have hK1 : Nat.card K = 1 := by
    have hposK : 0 < Nat.card K := Nat.card_pos
    have hposN : 0 < Nat.card N := Nat.card_pos
    nlinarith
  exact Subgroup.card_eq_one.mp hK1

/-- If `P` is a Sylow `p`-subgroup of `M ≤ S` and `N_S(P) ≤ M`, then `P` is a Sylow `p`-subgroup of `S`. -/
lemma sylow_of_normalizer_le {S : Type*} [Group S] [Finite S] {M : Subgroup S}
    {p : ℕ} [Fact p.Prime] (P : Sylow p M)
    (hN : normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M) :
    ¬ p ∣ ((P : Subgroup M).map M.subtype).index := by
  let R : Subgroup S := (P : Subgroup M).map M.subtype
  have hRp : IsPGroup p R := P.isPGroup'.map M.subtype
  obtain ⟨Q, hRQ⟩ := hRp.exists_le_sylow
  have hReqQ : R = Q := by
    by_contra hne
    have hlt : R < Q := lt_of_le_of_ne hRQ hne
    have hRsub : R.subgroupOf (Q : Subgroup S) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hlt.ne
      refine le_antisymm hRQ fun q hq => ?_
      have : (⟨q, hq⟩ : Q) ∈ R.subgroupOf (Q : Subgroup S) := htop ▸ mem_top _
      exact this
    have hQnil : Group.IsNilpotent (Q : Subgroup S) := Q.isPGroup'.isNilpotent
    have hNlt := Group.normalizerCondition_of_isNilpotent _ hRsub
    obtain ⟨⟨q, hqQ⟩, hqN, hqR⟩ := SetLike.exists_of_lt hNlt
    have hqNS : q ∈ normalizer (R : Set S) := by
      rw [mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have h1 : (⟨q, hqQ⟩ : Q) * ⟨x, hRQ hx⟩ * (⟨q, hqQ⟩ : Q)⁻¹ ∈ R.subgroupOf (Q : Subgroup S) :=
          (mem_normalizer_iff.mp hqN ⟨x, hRQ hx⟩).mp hx
        exact h1
      · intro hx
        have hxQ : x ∈ (Q : Subgroup S) := by
          have h2 : q * x * q⁻¹ ∈ (Q : Subgroup S) := hRQ hx
          have h3 := (Q : Subgroup S).mul_mem ((Q : Subgroup S).mul_mem ((Q : Subgroup S).inv_mem hqQ) h2) hqQ
          simpa [mul_assoc] using h3
        have h1 : (⟨q, hqQ⟩ : Q) * ⟨x, hxQ⟩ * (⟨q, hqQ⟩ : Q)⁻¹ ∈ R.subgroupOf (Q : Subgroup S) := hx
        exact (mem_normalizer_iff.mp hqN ⟨x, hxQ⟩).mpr h1
    have hqM : q ∈ M := hN hqNS
    -- Now ⟨R, q⟩ is a p-subgroup of M strictly containing P, contradicting Sylow!
    let R' : Subgroup M := ((Q : Subgroup S) ⊓ M).subgroupOf M
    have hR'p : IsPGroup p R' := by
      intro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Q.isPGroup' ⟨x.1, hx.1⟩
      exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
    have hPleR' : (P : Subgroup M) ≤ R' := fun x hx => ⟨hRQ ⟨x, hx, rfl⟩, x.2⟩
    have hPeqR' : (P : Subgroup M) = R' := (P.is_maximal' hR'p hPleR').symm
    have hqR' : (⟨q, hqM⟩ : M) ∈ R' := ⟨hqQ, hqM⟩
    rw [← hPeqR'] at hqR'
    exact hqR ⟨⟨q, hqM⟩, hqR', rfl⟩
  change ¬ p ∣ R.index
  rw [hReqQ]
  exact Q.not_dvd_index

/-- Transfer contradiction: if `M` controls `p`-fusion in `P ∈ Syl_p(S)` and `ψ : M →* A` (`CommGroup A`)
is nontrivial on `P`, then `S` has a nontrivial homomorphism to `A` (impossible if `S` simple nonabelian). -/
lemma transfer_contradiction {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} {p : ℕ} [Fact p.Prime]
    (P : Subgroup S) (hPM : P ≤ M) (hPp : IsPGroup p P) (hPidx : ¬ p ∣ P.index)
    (hfusion : ∀ (x : S), x ∈ P → ∀ (g : S), g⁻¹ * x * g ∈ P → ∃ m ∈ M, g⁻¹ * x * g = m⁻¹ * x * m)
    {A : Type*} [CommGroup A] (ψ : M →* A) (x0 : S) (hx0P : x0 ∈ P)
    (hx0ne : ψ ⟨x0, hPM hx0P⟩ ≠ 1) : False := by
  classical
  let ϕ : P →* A := ψ.comp (Subgroup.inclusion hPM)
  let _ : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let T : S →* A := MonoidHom.transfer ϕ
  -- Evaluate T on x0 using transfer_eq_prod_quotient_orbitRel_zpowers_quot
  have hTx0 : T x0 = (ϕ ⟨x0, hx0P⟩) ^ P.index := by
    let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers x0) (S ⧸ P))) := Fintype.ofFinite _
    have hprod := MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot ϕ x0
    have hcongr : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x0) (S ⧸ P)),
        ϕ ⟨q.out.out⁻¹ * x0 ^ Function.minimalPeriod (x0 • ·) q.out * q.out.out,
            QuotientGroup.out_conj_pow_minimalPeriod_mem P x0 q.out⟩ =
        (ϕ ⟨x0, hx0P⟩) ^ Function.minimalPeriod (x0 • ·) q.out := by
      intro q
      set k := Function.minimalPeriod (x0 • ·) q.out
      have hmem : q.out.out⁻¹ * x0 ^ k * q.out.out ∈ P :=
        QuotientGroup.out_conj_pow_minimalPeriod_mem P x0 q.out
      obtain ⟨m, hmM, hm⟩ := hfusion (x0 ^ k) (P.pow_mem hx0P k) q.out.out hmem
      have h1 : ϕ ⟨q.out.out⁻¹ * x0 ^ k * q.out.out, hmem⟩ =
          ψ ⟨m⁻¹ * x0 ^ k * m, M.mul_mem (M.mul_mem (M.inv_mem hmM) (hPM (P.pow_mem hx0P k))) hmM⟩ := by
        change ψ ⟨q.out.out⁻¹ * x0 ^ k * q.out.out, _⟩ = _
        congr 1; exact Subtype.ext hm
      rw [h1]
      have h2 : (⟨m⁻¹ * x0 ^ k * m, M.mul_mem (M.mul_mem (M.inv_mem hmM) (hPM (P.pow_mem hx0P k))) hmM⟩ : M) =
          ⟨m, hmM⟩⁻¹ * ⟨x0, hPM hx0P⟩ ^ k * ⟨m, hmM⟩ := by
        apply Subtype.ext; simp
      rw [h2, map_mul, map_mul, map_inv, map_pow, mul_comm ((ψ ⟨m, hmM⟩)⁻¹), mul_assoc,
        inv_mul_cancel, mul_one]
      rfl
    change MonoidHom.transfer ϕ x0 = _
    rw [hprod]
    simp_rw [hcongr]
    rw [Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod P x0]
  -- Since x0 ∈ P is a p-element, ϕ x0 has order dividing a power of p, and ϕ x0 ≠ 1;
  -- since ¬ p ∣ P.index, (ϕ x0) ^ P.index ≠ 1!
  have hTne : T x0 ≠ 1 := by
    rw [hTx0]
    intro hpow
    obtain ⟨r, hr⟩ := hPp ⟨x0, hx0P⟩
    have hpr : (ϕ ⟨x0, hx0P⟩) ^ p ^ r = 1 := by
      rw [← map_pow, hr, map_one]
    have hcop : (p ^ r).Coprime P.index :=
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hPidx).pow_left r
    have hdvd : orderOf (ϕ ⟨x0, hx0P⟩) ∣ Nat.gcd (p ^ r) P.index :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpr) (orderOf_dvd_of_pow_eq_one hpow)
    rw [hcop.gcd_eq_one] at hdvd
    exact hx0ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  -- T.ker is a proper normal subgroup of the simple group S, hence T.ker = ⊥, so S embeds in CommGroup A!
  have hker_ne_top : T.ker ≠ ⊤ := fun h => hTne (by
    have hx0ker : x0 ∈ T.ker := h ▸ mem_top x0
    exact hx0ker)
  have hker_bot : T.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal T.ker inferInstance).resolve_right hker_ne_top
  have hTinj : Function.Injective T := (MonoidHom.ker_eq_bot_iff T).mp hker_bot
  apply hnc
  exact ⟨⟨fun a b => hTinj (by rw [map_mul, map_mul, mul_comm])⟩⟩





/-- Right conjugation of a subgroup: `conjR Q g = {g⁻¹ * x * g | x ∈ Q}`. -/
def conjR {S : Type*} [Group S] (Q : Subgroup S) (g : S) : Subgroup S :=
  Q.map (MulAut.conj g⁻¹).toMonoidHom

lemma mem_conjR {S : Type*} [Group S] {Q : Subgroup S} {g y : S} :
    y ∈ conjR Q g ↔ ∃ x ∈ Q, g⁻¹ * x * g = y := by
  simp [conjR]

lemma conjR_mul {S : Type*} [Group S] (Q : Subgroup S) (a b : S) :
    conjR (conjR Q a) b = conjR Q (a * b) := by
  ext y
  simp only [mem_conjR]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by group⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a⁻¹ * x * a, ⟨x, hx, rfl⟩, by group⟩

lemma card_conjR {S : Type*} [Group S] (Q : Subgroup S) (g : S) :
    Nat.card (conjR Q g) = Nat.card Q :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

lemma conjR_normalizer {S : Type*} [Group S] (Q : Subgroup S) (g : S) :
    conjR (normalizer (Q : Set S)) g = normalizer ((conjR Q g : Subgroup S) : Set S) := by
  ext y
  simp only [mem_conjR, mem_normalizer_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩ z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨n * x * n⁻¹, (hn x).mp hx, by group⟩
    · intro h
      obtain ⟨x, hx, hx'⟩ := h
      have h1 : g * z * g⁻¹ = n⁻¹ * x * n := by
        calc g * z * g⁻¹ = g * ((g⁻¹ * n * g)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * n * g)) * g⁻¹ := by
              rw [hx']; group
          _ = n⁻¹ * x * n := by group
      have h2 : n * (n⁻¹ * x * n) * n⁻¹ ∈ Q := by simpa [mul_assoc] using hx
      have h3 : n⁻¹ * x * n ∈ Q := (hn (n⁻¹ * x * n)).mpr h2
      exact ⟨n⁻¹ * x * n, h3, by rw [← h1]; group⟩
  · intro hy
    refine ⟨g * y * g⁻¹, fun x => ?_, by group⟩
    constructor
    · intro hx
      have h1 : ∃ z ∈ Q, g⁻¹ * z * g = y * (g⁻¹ * x * g) * y⁻¹ := (hy _).mp ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hz'⟩ := h1
      have : g * y * g⁻¹ * x * (g * y * g⁻¹)⁻¹ = z := by
        calc g * y * g⁻¹ * x * (g * y * g⁻¹)⁻¹ = g * (y * (g⁻¹ * x * g) * y⁻¹) * g⁻¹ := by group
          _ = g * (g⁻¹ * z * g) * g⁻¹ := by rw [← hz']
          _ = z := by group
      exact this ▸ hz
    · intro hx
      have h2 : ∃ z ∈ Q, g⁻¹ * z * g = y * (g⁻¹ * x * g) * y⁻¹ :=
        ⟨g * y * g⁻¹ * x * (g * y * g⁻¹)⁻¹, hx, by group⟩
      have h3 : ∃ z ∈ Q, g⁻¹ * z * g = g⁻¹ * x * g := (hy _).mpr h2
      obtain ⟨z, hz, hz'⟩ := h3
      have : x = z := by
        calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
          _ = g * (g⁻¹ * z * g) * g⁻¹ := by rw [← hz']
          _ = z := by group
      exact this ▸ hz

/-- Core fusion control lemma (Step 5.1 + 5.2), parameterized by `haut` (our `aut_odd_rank2`). -/
lemma fusion_control {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K)
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    (haut : ∀ {q : ℕ} [Fact q.Prime], q ≠ 2 → ∀ {Q H : Type} [Group Q] [Finite Q]
      [Group H] [Finite H] [Group.IsSolvable H],
      IsPGroup q Q →
      (¬ ∃ A : Subgroup Q, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A) →
      Odd (Nat.card H) → ∀ (ρ : H →* MulAut Q),
      ∃ U : Subgroup H, ρ.ker ≤ U ∧ U.Normal ∧
        (∀ g ∈ U, ∃ k : ℕ, g ^ q ^ k ∈ ρ.ker) ∧ ¬ q ∣ U.index ∧ commutator H ≤ U)
    {M : Subgroup S} (hM : IsCoatom M) {p : ℕ} [Fact p.Prime] (P : Subgroup S)
    (hPM : P ≤ M) (hPp : IsPGroup p P) (hPidx : ¬ p ∣ P.index)
    (hNP : normalizer (P : Set S) ≤ M) :
    ∀ (X : Subgroup S), X ≤ P → ∀ (g : S), conjR X g ≤ P →
      ∃ m ∈ M, ∀ x ∈ X, g⁻¹ * x * g = m⁻¹ * x * m := by
  have hp : p.Prime := Fact.out
  -- Induction on `Nat.card P - Nat.card X`
  suffices key : ∀ (n : ℕ) (X : Subgroup S), X ≤ P → Nat.card P - Nat.card X = n →
      ∀ (g : S), conjR X g ≤ P → ∃ m ∈ M, ∀ x ∈ X, g⁻¹ * x * g = m⁻¹ * x * m by
    intro X hXP g hg
    exact key (Nat.card P - Nat.card X) X hXP rfl g hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hQP hn g hQgP
    -- Base case 1: Q = ⊥
    by_cases hQbot : Q = ⊥
    · refine ⟨1, M.one_mem, fun x hx => ?_⟩
      rw [hQbot, mem_bot] at hx
      rw [hx]; simp
    -- Base case 2: Q = P
    by_cases hQtop : Q = P
    · have hPg : conjR P g = P :=
        Subgroup.eq_of_le_of_card_ge (hQtop ▸ hQgP) (by rw [card_conjR])
      have hgN : g ∈ normalizer (P : Set S) := by
        rw [mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          have h1 : g * x * g⁻¹ ∈ P := by
            have h2 : g⁻¹ * (g * x * g⁻¹) * g ∈ conjR P g := by
              rw [hPg]; simpa [mul_assoc] using hx
            obtain ⟨z, hz, hz'⟩ := mem_conjR.mp h2
            have : g * x * g⁻¹ = z := by
              calc g * x * g⁻¹ = g * (g⁻¹ * (g * x * g⁻¹) * g) * g⁻¹ := by group
                _ = g * (g⁻¹ * z * g) * g⁻¹ := by rw [← hz']
                _ = z := by group
            exact this ▸ hz
          exact h1
        · intro hx
          have h1 : g⁻¹ * (g * x * g⁻¹) * g ∈ conjR P g := mem_conjR.mpr ⟨_, hx, rfl⟩
          rw [hPg] at h1
          simpa [mul_assoc] using h1
      exact ⟨g, hNP hgN, fun _ _ => rfl⟩
    -- Inductive case: ⊥ < Q < P!
    have hQltP : Q < P := lt_of_le_of_ne hQP hQtop
    have hQp : IsPGroup p Q := isPGroup_of_le hPp hQP
    -- First prove p ≠ 2 since Q ≠ ⊥ is a p-subgroup of odd-order S
    have hp2' : p ≠ 2 := by
      intro h2
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
      cases k with
      | zero => exact hQbot (Subgroup.card_eq_one.mp (hk.trans (pow_zero p)))
      | succ k =>
        have hpd : p ∣ Nat.card S :=
          (by rw [hk, pow_succ]; exact dvd_mul_left _ _ : p ∣ Nat.card Q).trans
            (Subgroup.card_subgroup_dvd_card Q)
        rw [h2] at hpd
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    -- Helper: strict normalizer growth for any proper subgroup Y < P!
    have hnorm_gt : ∀ Y : Subgroup S, Y < P →
        Nat.card Y < Nat.card (P ⊓ normalizer (Y : Set S) : Subgroup S) := by
      intro Y hYlt
      have hYsub : Y.subgroupOf P < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hYlt.ne
        refine le_antisymm hYlt.le fun x hx => ?_
        exact (htop ▸ mem_top (⟨x, hx⟩ : P) : (⟨x, hx⟩ : P) ∈ Y.subgroupOf P)
      have hPnil : Group.IsNilpotent P := hPp.isNilpotent
      have hNlt := Group.normalizerCondition_of_isNilpotent _ hYsub
      obtain ⟨⟨y, hyP⟩, hyN, hyY⟩ := SetLike.exists_of_lt hNlt
      have hyNS : y ∈ normalizer (Y : Set S) := by
        rw [mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          exact (mem_normalizer_iff.mp hyN ⟨x, hYlt.le hx⟩).mp hx
        · intro hx
          have hxP : x ∈ P := by
            have h1 : y * x * y⁻¹ ∈ P := hYlt.le hx
            have h2 := P.mul_mem (P.mul_mem (P.inv_mem hyP) h1) hyP
            simpa [mul_assoc] using h2
          exact (mem_normalizer_iff.mp hyN ⟨x, hxP⟩).mpr hx
      have hlt : Y < P ⊓ normalizer (Y : Set S) :=
        lt_of_le_of_ne (le_inf hYlt.le le_normalizer) fun heq => hyY (heq ▸ ⟨hyP, hyNS⟩)
      exact card_lt_of_lt hlt
    -- Helper: Step 5.2 (well-placed subgroup Q' < P with |Q'| = |Q| and c' ∈ N_S(Q'))
    have hwell : ∀ (Q' : Subgroup S), Q' ≤ P → Nat.card Q' = Nat.card Q →
        (∃ R' : Sylow p (normalizer (Q' : Set S)),
          ((R' : Subgroup (normalizer (Q' : Set S))).map (normalizer (Q' : Set S)).subtype) =
            P ⊓ normalizer (Q' : Set S)) →
        ∀ c' ∈ normalizer (Q' : Set S), ∃ m ∈ M, ∀ x ∈ Q', c'⁻¹ * x * c' = m⁻¹ * x * m := by
      intro Q' hQ'P hQ'card ⟨R', hR'eq⟩ c' hc'
      by_cases hNQ'M : normalizer (Q' : Set S) ≤ M
      · exact ⟨c', hNQ'M hc', fun _ _ => rfl⟩
      · -- Since N_S(Q') ≰ M, Q' has NO E_{p^3}!
        have hQ'ne : Q' ≠ ⊥ := fun h => by
          rw [h, card_bot] at hQ'card
          exact hQbot (Subgroup.card_eq_one.mp hQ'card.symm)
        have hNQ'ne : normalizer (Q' : Set S) ≠ ⊤ := fun htop =>
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal Q' (normalizer_eq_top_iff.mp htop)).elim hQ'ne
            (fun hQ'top => hNQ'M (by
              -- Q' = ⊤ implies P = ⊤ implies M = ⊤, contradicting IsCoatom M!
              exfalso
              exact hM.ne_top (top_le_iff.mp (hQ'top ▸ hQ'P.trans hPM))))
        have hQ'rank : ¬ ∃ A : Subgroup Q', (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
            (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A := by
          rintro ⟨A, hAc, hAe, hA3⟩
          let B : Subgroup S := A.map Q'.subtype
          have hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact congrArg Subtype.val (hAc a ha b hb)
          have hBe : ∀ a ∈ B, a ^ p = 1 := by
            rintro _ ⟨a, ha, rfl⟩; exact congrArg Subtype.val (hAe a ha)
          have hB3 : p ^ 3 ≤ Nat.card B := by
            rwa [Subgroup.card_map_of_injective Q'.subtype_injective]
          have hB2 : p ^ 2 ≤ Nat.card B :=
            (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans hB3
          have hBcent : B ≤ centralizer (B : Set S) := fun a ha =>
            mem_centralizer_iff.mpr fun b hb => hBc b hb a ha
          obtain ⟨L, _, hL⟩ := huniq p p B B hp hp hBc hBe hB3 hBc hBe hB2 hBcent
          have hBM : B ≤ M := (Subgroup.map_subtype_le A).trans (hQ'P.trans hPM)
          have hLM := hL M ⟨hM, hBM⟩
          -- Any maximal subgroup K ≥ N_S(Q') contains B, so K = M, hence N_S(Q') ≤ M!
          have hfin_co : {K : Subgroup S | normalizer (Q' : Set S) ≤ K ∧ K ≠ ⊤}.Finite :=
            Set.toFinite _
          obtain ⟨K, ⟨hNK, hKnt⟩, hKmax⟩ := Set.exists_max_image _ (fun K : Subgroup S => Nat.card K)
            hfin_co ⟨normalizer (Q' : Set S), le_rfl, hNQ'ne⟩
          have hKco : IsCoatom K := ⟨hKnt, fun K' hKlt => by
            by_contra hK'nt
            have hle := hKmax K' ⟨hNK.trans hKlt.le, hK'nt⟩
            have hlt := card_lt_of_lt hKlt
            omega⟩
          have hBK : B ≤ K := (Subgroup.map_subtype_le A).trans (le_normalizer.trans hNK)
          have hKM : K = M := (hL K ⟨hKco, hBK⟩).trans hLM.symm
          exact hNQ'M (hKM ▸ hNK)
        -- Apply haut to H = N_S(Q') acting on Q' by conjugation!
        let H := normalizer (Q' : Set S)
        have hHsol : Group.IsSolvable H := hsol H hNQ'ne
        have hHodd : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
        have hQ'p : IsPGroup p Q' := isPGroup_of_le hPp hQ'P
        let ρ : H →* MulAut Q' := Subgroup.normalizerMonoidHom Q'
        obtain ⟨U, hkerU, hUnorm, hUpow, hUidx, -⟩ := haut hp2' hQ'p hQ'rank hHodd ρ
        -- Show R' ≤ U!
        have hR'U : (R' : Subgroup H) ≤ U := by
          let f := QuotientGroup.mk' U
          have hmap_p : IsPGroup p ((R' : Subgroup H).map f) := R'.isPGroup'.map f
          have hmap_card : Nat.card ((R' : Subgroup H).map f) ∣ U.index := by
            rw [U.index_eq_card]; exact Subgroup.card_subgroup_dvd_card _
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hmap_p
          cases k with
          | zero =>
            have hbot : (R' : Subgroup H).map f = ⊥ :=
              Subgroup.card_eq_one.mp (hk.trans (pow_zero p))
            intro r hr
            exact (QuotientGroup.eq_one_iff r).mp (mem_bot.mp (hbot ▸ mem_map_of_mem f hr))
          | succ k =>
            exfalso
            exact hUidx ((by rw [hk, pow_succ]; exact dvd_mul_left _ _ : p ∣ _).trans hmap_card)
        -- Show U = R' ⊔ ρ.ker (every u ∈ U is r * z with r ∈ R' and z ∈ ρ.ker)!
        have hUeq : ∀ u ∈ U, ∃ r ∈ (R' : Subgroup H), ∃ z ∈ ρ.ker, u = r * z := by
          intro u hu
          let K : Subgroup U := ρ.ker.subgroupOf U
          have : K.Normal := Subgroup.Normal.subgroupOf inferInstance U
          let f := QuotientGroup.mk' K
          have hUp : IsPGroup p (U ⧸ K) := by
            intro y
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
            obtain ⟨k, hk⟩ := hUpow x.1 x.2
            refine ⟨k, ?_⟩
            change f (x ^ p ^ k) = 1
            exact (QuotientGroup.eq_one_iff _).mpr hk
          let R'U : Subgroup U := (R' : Subgroup H).subgroupOf U
          have hR'U_idx : ¬ p ∣ R'U.index := by
            intro hd
            have hc : Nat.card R'U = Nat.card R' := by
              let e : R'U ≃ (R' : Subgroup H) :=
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hR'U y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact Nat.card_congr e
            have h1 : R'U.index ∣ (R' : Subgroup H).index := by
              have hmul1 := R'U.index_mul_card
              have hmul2 := (R' : Subgroup H).index_mul_card
              have hdvdU : Nat.card U ∣ Nat.card H := Subgroup.card_subgroup_dvd_card U
              rw [← hmul1, ← hmul2, hc] at hdvdU
              exact (Nat.mul_dvd_mul_iff_right Nat.card_pos).mp hdvdU
            exact R'.not_dvd_index (hd.trans h1)
          have hmap_top : R'U.map f = ⊤ := by
            have hidx_dvd : (R'U.map f).index ∣ R'U.index := by
              have h1 : R'U ≤ (R'U.map f).comap f := Subgroup.le_comap_map f R'U
              have h2 := Subgroup.index_dvd_of_le h1
              rwa [Subgroup.index_comap_of_surjective (R'U.map f) (QuotientGroup.mk'_surjective K)] at h2
            have hidx_p : ¬ p ∣ (R'U.map f).index := fun hd => hR'U_idx (hd.trans hidx_dvd)
            have hcard_p : IsPGroup p (U ⧸ K) := hUp
            obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hcard_p
            have hidx_dvd2 : (R'U.map f).index ∣ p ^ k := hk ▸ Subgroup.index_dvd_card _
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hidx_dvd2
            cases j with
            | zero => exact Subgroup.index_eq_one.mp (hj.trans (pow_zero p))
            | succ j => exfalso; exact hidx_p (by rw [hj, pow_succ]; exact dvd_mul_left _ _)
          have hfu : f ⟨u, hu⟩ ∈ R'U.map f := hmap_top ▸ mem_top _
          obtain ⟨⟨r, hrU⟩, hrR', hfr⟩ := hfu
          have hrz : r⁻¹ * u ∈ ρ.ker := by
            have h1 : (⟨r, hrU⟩ : U)⁻¹ * ⟨u, hu⟩ ∈ K := QuotientGroup.eq.mp hfr
            exact h1
          exact ⟨r, hrR', r⁻¹ * u, hrz, by group⟩
        -- Frattini argument in H for c' ∈ H and U ◁ H with R' ∈ Syl_p(U)!
        let R'U_syl : Sylow p U :=
          { toSubgroup := (R' : Subgroup H).subgroupOf U
            isPGroup' := isPGroup_subgroupOf R'.isPGroup'
            is_maximal' := fun {T} hTp hle => by
              have hmap_p : IsPGroup p (T.map U.subtype) := hTp.map U.subtype
              have hPle : (R' : Subgroup H) ≤ T.map U.subtype := by
                intro r hr
                exact ⟨⟨r, hR'U hr⟩, hle hr, rfl⟩
              have heq := R'.is_maximal' hmap_p hPle
              refine le_antisymm (fun x hx => ?_) hle
              have hxR' : (x : H) ∈ (R' : Subgroup H) := heq ▸ mem_map_of_mem U.subtype hx
              exact hxR' }
        let cH : H := ⟨c', hc'⟩
        let R'conj : Subgroup H := conjR (R' : Subgroup H) cH
        have hR'conj_U : R'conj ≤ U := by
          rintro _ ⟨r, hr, rfl⟩
          simpa [MulAut.conj_apply] using hUnorm.conj_mem' r (hR'U hr) cH
        let R'conj_U : Subgroup U := R'conj.subgroupOf U
        have hR'conj_p : IsPGroup p R'conj_U :=
          isPGroup_subgroupOf (R'.isPGroup'.map (MulAut.conj cH⁻¹).toMonoidHom)
        obtain ⟨R2, hR2le⟩ := hR'conj_p.exists_le_sylow
        obtain ⟨u, hu⟩ := MulAction.exists_smul_eq U R2 R'U_syl
        -- Note: MulAction of U on Sylow p U is left conjugation `u • R2 = R2.map (conj u)`
        -- Since |R'conj_U| = |R'U_syl| = |R2|, we have R'conj_U = R2!
        have hR'conj_eq : R'conj_U = R2 := by
          have hc1 : Nat.card R'conj_U = Nat.card R'conj := by
            let e : R'conj_U ≃ R'conj :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun y => ⟨⟨y.1, hR'conj_U y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          have hc2 : Nat.card R'U_syl = Nat.card (R' : Subgroup H) := by
            let e : R'U_syl ≃ (R' : Subgroup H) :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun y => ⟨⟨y.1, hR'U y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          have hc3 : Nat.card R2 = Nat.card R'U_syl := by
            rw [← hu]
            exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj u) R2).toEquiv
          exact Subgroup.eq_of_le_of_card_ge hR2le (by rw [hc1, card_conjR, hc3, hc2])
        -- u • R'conj_U = R'U_syl means for every r ∈ R', u * (c'⁻¹ * r * c') * u⁻¹ ∈ R'!
        -- Let's write u⁻¹ = r0 * z0 with r0 ∈ R' and z0 ∈ ρ.ker!
        obtain ⟨r0, hr0, z0, hz0, hu_inv⟩ := hUeq u.1⁻¹ (U.inv_mem u.2)
        -- Set n := cH * r0 ∈ H; check conjR R' n ≤ R'!
        -- Wait: u • (cH⁻¹ * r * cH) ∈ R' means u * cH⁻¹ * r * cH * u⁻¹ ∈ R',
        -- i.e. (cH * u⁻¹)⁻¹ * r * (cH * u⁻¹) ∈ R'!
        -- Wait: cH * u⁻¹ = cH * (r0 * z0), NOT n * z0 unless we decompose u⁻¹ = z0 * r0!
        -- Since ρ.ker ◁ U, u⁻¹ = r0 * z0 = (r0 * z0 * r0⁻¹) * r0, with z1 := r0 * z0 * r0⁻¹ ∈ ρ.ker!
        -- Wait: cH * u⁻¹ = (cH * z1 * cH⁻¹) * (cH * r0)? No, we want cH = n * z with n ∈ N_H(R'), z ∈ ρ.ker!
        -- Check! cH * u⁻¹ ∈ N_H(R')! So n1 := cH * u⁻¹ ∈ N_H(R')!
        -- Write u = r1 * z1 with r1 ∈ R' and z1 ∈ ρ.ker (apply hUeq to u, not u⁻¹!)!
        -- Then cH = n1 * u = (n1 * r1) * z1, with n := n1 * r1 ∈ N_H(R') and z1 ∈ ρ.ker!
        obtain ⟨r1, hr1, z1, hz1, hu_eq⟩ := hUeq u.1 u.2
        set n1 : H := cH * u.1⁻¹
        have hn1 : conjR (R' : Subgroup H) n1 ≤ (R' : Subgroup H) := by
          rintro _ ⟨r, hr, rfl⟩
          have hr_conj_mem : cH⁻¹ * r * cH ∈ R'conj := mem_conjR.mpr ⟨r, hr, rfl⟩
          have hr_conj : (⟨cH⁻¹ * r * cH, hR'conj_U hr_conj_mem⟩ : U) ∈ (R2 : Subgroup U) := by
            rw [← hR'conj_eq]; exact hr_conj_mem
          have hmem : (u • R2 : Sylow p U) = R'U_syl := hu
          have h1 : u * ⟨cH⁻¹ * r * cH, hR'conj_U hr_conj_mem⟩ * u⁻¹ ∈ R'U_syl := by
            rw [← hmem]
            exact ⟨_, hr_conj, by simp [MulAut.conj_apply]⟩
          have h2 : (u.1 * (cH⁻¹ * r * cH) * u.1⁻¹) ∈ (R' : Subgroup H) := h1
          have hid : (MulAut.conj n1⁻¹) r = u.1 * (cH⁻¹ * r * cH) * u.1⁻¹ := by
            simp [MulAut.conj_apply, n1, mul_assoc]
          exact hid ▸ h2
        set nH : H := n1 * r1
        have hnH : conjR (R' : Subgroup H) nH ≤ (R' : Subgroup H) := by
          rw [← conjR_mul]
          rintro _ ⟨x, hx, rfl⟩
          have hxR' : x ∈ (R' : Subgroup H) := hn1 hx
          simpa [MulAut.conj_apply] using
            (R' : Subgroup H).mul_mem ((R' : Subgroup H).mul_mem ((R' : Subgroup H).inv_mem hr1) hxR') hr1
        -- Map R' into S: it equals P ⊓ H!
        set R_S : Subgroup S := P ⊓ H
        have hn_conj : conjR R_S (nH : S) ≤ P := by
          rw [← hR'eq]
          rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          have hr' : nH⁻¹ * r * nH ∈ (R' : Subgroup H) := hnH (mem_conjR.mpr ⟨r, hr, rfl⟩)
          have hmem : ((nH⁻¹ * r * nH : H) : S) ∈ R_S := by
            rw [← hR'eq]; exact ⟨_, hr', rfl⟩
          simpa [MulAut.conj_apply] using hmem.1
        have hQ'ltP : Q' < P := lt_of_le_of_ne hQ'P fun heq => by
          have : Nat.card Q = Nat.card P := by rw [← hQ'card, heq]
          exact hQltP.ne (Subgroup.eq_of_le_of_card_ge hQP this.ge)
        have hRS_gt : Nat.card Q < Nat.card R_S := hQ'card ▸ hnorm_gt Q' hQ'ltP
        have hRS_le_P : R_S ≤ P := inf_le_left
        have hRS_sub : Nat.card P - Nat.card R_S < n := by
          have hleP : Nat.card R_S ≤ Nat.card P := card_le_of_le hRS_le_P
          omega
        obtain ⟨m, hmM, hm⟩ := ih _ hRS_sub R_S hRS_le_P rfl (nH : S) hn_conj
        refine ⟨m, hmM, fun x hx => ?_⟩
        -- Show c'⁻¹ * x * c' = nH⁻¹ * x * nH = m⁻¹ * x * m!
        have hcH_eq : cH = nH * z1 := by
          simp only [nH, n1, mul_assoc]
          rw [← hu_eq]; group
        have hxRS : x ∈ R_S := ⟨hQ'P hx, le_normalizer hx⟩
        have hnxQ' : (nH : S)⁻¹ * x * (nH : S) ∈ Q' := by
          have hinv : (nH : S)⁻¹ ∈ normalizer (Q' : Set S) := H.inv_mem nH.2
          have h1 := (mem_normalizer_iff.mp hinv x).mp hx
          simpa [mul_assoc] using h1
        -- Since z1 ∈ ρ.ker, z1 acts trivially on Q'!
        have hz1_fix : ∀ y ∈ Q', (z1 : S)⁻¹ * y * (z1 : S) = y := by
          intro y hy
          have h1 : ρ z1 ⟨y, hy⟩ = ⟨y, hy⟩ := by rw [hz1]; rfl
          have h2 : (z1 : S) * y * (z1 : S)⁻¹ = y := congrArg Subtype.val h1
          calc (z1 : S)⁻¹ * y * (z1 : S) = (z1 : S)⁻¹ * ((z1 : S) * y * (z1 : S)⁻¹) * (z1 : S) := by rw [h2]
            _ = y := by group
        have hc_eq : c'⁻¹ * x * c' = (nH : S)⁻¹ * x * (nH : S) := by
          have hce : c' = (nH : S) * (z1 : S) := congrArg Subtype.val hcH_eq
          calc c'⁻¹ * x * c' = (z1 : S)⁻¹ * ((nH : S)⁻¹ * x * (nH : S)) * (z1 : S) := by rw [hce]; group
            _ = (nH : S)⁻¹ * x * (nH : S) := hz1_fix _ hnxQ'
        rw [hc_eq, hm x hxRS]
    -- Step 5.1: Reduce arbitrary (Q, g) to well-placed Q' = conjR Q u!
    -- Pick Sylow p-subgroups R1 of N_S(Q) containing P ⊓ N_S(Q), and R2 of N_S(Q^g) containing P ⊓ N_S(Q^g)
    let N1 := normalizer (Q : Set S)
    let N2 := normalizer ((conjR Q g : Subgroup S) : Set S)
    have hNP1_p : IsPGroup p ((P ⊓ N1).subgroupOf N1) :=
      isPGroup_subgroupOf (isPGroup_of_le hPp inf_le_left)
    obtain ⟨R1, hR1le⟩ := hNP1_p.exists_le_sylow
    have hNP2_p : IsPGroup p ((P ⊓ N2).subgroupOf N2) :=
      isPGroup_subgroupOf (isPGroup_of_le hPp inf_le_left)
    obtain ⟨R2, hR2le⟩ := hNP2_p.exists_le_sylow
    -- Embed R1 and R2 into P via Sylow conjugacy in S!
    let P_syl : Sylow p S :=
      { toSubgroup := P
        isPGroup' := hPp
        is_maximal' := fun {T} hTp hPT => by
          have hcard_mul := P.relIndex_mul_index hPT
          have hrel_p : ¬ p ∣ P.relIndex T := fun hd => hPidx (hd.trans (by rw [← hcard_mul]; exact dvd_mul_right _ _))
          have hTcard : IsPGroup p T := hTp
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hTcard
          have hrel_dvd : P.relIndex T ∣ p ^ k := hk ▸ Subgroup.relIndex_dvd_card P T
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hrel_dvd
          cases j with
          | zero => exact (Subgroup.relIndex_eq_one.mp (hj.trans (pow_zero p))).antisymm hPT
          | succ j => exfalso; exact hrel_p (by rw [hj, pow_succ]; exact dvd_mul_left _ _) }
    let R1_S : Subgroup S := (R1 : Subgroup N1).map N1.subtype
    let R2_S : Subgroup S := (R2 : Subgroup N2).map N2.subtype
    have hR1_Sp : IsPGroup p R1_S := R1.isPGroup'.map N1.subtype
    have hR2_Sp : IsPGroup p R2_S := R2.isPGroup'.map N2.subtype
    obtain ⟨P1, hR1P1⟩ := hR1_Sp.exists_le_sylow
    obtain ⟨P2, hR2P2⟩ := hR2_Sp.exists_le_sylow
    obtain ⟨u0, hu0⟩ := MulAction.exists_smul_eq S P1 P_syl
    obtain ⟨v0, hv0⟩ := MulAction.exists_smul_eq S P2 P_syl
    -- u0 • P1 = P_syl means u0 * P1 * u0⁻¹ = P, so conjR R1_S u0⁻¹ ≤ P!
    set u : S := u0⁻¹
    set v : S := v0⁻¹
    have hR1u : conjR R1_S u ≤ P := by
      rintro _ ⟨x, hx, rfl⟩
      have hxP1 : x ∈ (P1 : Subgroup S) := hR1P1 hx
      have : u0 * x * u0⁻¹ ∈ (u0 • P1 : Sylow p S) := ⟨x, hxP1, by simp [MulAut.conj_apply]⟩
      rw [hu0] at this
      have this' : u0 * x * u0⁻¹ ∈ P := this
      simpa [u, MulAut.conj_apply] using this'
    have hR2v : conjR R2_S v ≤ P := by
      rintro _ ⟨x, hx, rfl⟩
      have hxP2 : x ∈ (P2 : Subgroup S) := hR2P2 hx
      have : v0 * x * v0⁻¹ ∈ (v0 • P2 : Sylow p S) := ⟨x, hxP2, by simp [MulAut.conj_apply]⟩
      rw [hv0] at this
      have this' : v0 * x * v0⁻¹ ∈ P := this
      simpa [v, MulAut.conj_apply] using this'
    -- Apply induction hypothesis to (P ⊓ N1, u) and (P ⊓ N2, v)!
    have hNP1_le_R1 : P ⊓ N1 ≤ R1_S := fun x hx => ⟨⟨x, hx.2⟩, hR1le hx, rfl⟩
    have hNP2_le_R2 : P ⊓ N2 ≤ R2_S := fun x hx => ⟨⟨x, hx.2⟩, hR2le hx, rfl⟩
    have hNP1_gt : Nat.card Q < Nat.card (P ⊓ N1 : Subgroup S) := hnorm_gt Q hQltP
    have hQgltP : conjR Q g < P := lt_of_le_of_ne hQgP fun heq => by
      have : Nat.card Q = Nat.card P := by rw [← card_conjR Q g, heq]
      exact hQltP.ne (Subgroup.eq_of_le_of_card_ge hQP this.ge)
    have hNP2_gt : Nat.card Q < Nat.card (P ⊓ N2 : Subgroup S) := by
      rw [← card_conjR Q g]; exact hnorm_gt (conjR Q g) hQgltP
    have h1_sub : Nat.card P - Nat.card (P ⊓ N1 : Subgroup S) < n := by
      have := card_le_of_le (inf_le_left : P ⊓ N1 ≤ P); omega
    have h2_sub : Nat.card P - Nat.card (P ⊓ N2 : Subgroup S) < n := by
      have := card_le_of_le (inf_le_left : P ⊓ N2 ≤ P); omega
    obtain ⟨m1, hm1M, hm1⟩ := ih _ h1_sub (P ⊓ N1) inf_le_left rfl u
      ((Subgroup.map_mono hNP1_le_R1).trans hR1u)
    obtain ⟨m2, hm2M, hm2⟩ := ih _ h2_sub (P ⊓ N2) inf_le_left rfl v
      ((Subgroup.map_mono hNP2_le_R2).trans hR2v)
    -- Conjugate R1_S by g into N2: conjR R1_S g is a Sylow p-subgroup of N2, hence conjugate in N2 to R2_S!
    have hR1g_le_N2 : conjR R1_S g ≤ N2 := by
      change conjR R1_S g ≤ normalizer ((conjR Q g : Subgroup S) : Set S)
      rw [← conjR_normalizer Q g]
      exact Subgroup.map_mono (Subgroup.map_subtype_le _)
    let R1g_N2 : Subgroup N2 := (conjR R1_S g).subgroupOf N2
    have hR1g_p : IsPGroup p R1g_N2 :=
      isPGroup_subgroupOf (hR1_Sp.map (MulAut.conj g⁻¹).toMonoidHom)
    obtain ⟨R1g_syl, hR1g_le⟩ := hR1g_p.exists_le_sylow
    obtain ⟨k0, hk0⟩ := MulAction.exists_smul_eq N2 R1g_syl R2
    -- k0 • R1g_syl = R2 means k0 * (g⁻¹ * R1_S * g) * k0⁻¹ ≤ R2_S, so k := k0⁻¹ ∈ N2 gives conjR R1_S (g * k) ≤ R2_S!
    set k : S := k0.1⁻¹
    have hkN2 : k ∈ N2 := N2.inv_mem k0.2
    have hR1gk : conjR R1_S (g * k) ≤ R2_S := by
      rw [← conjR_mul]
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : (⟨y, hR1g_le_N2 hy⟩ : N2) ∈ R1g_syl := hR1g_le hy
      have hy2 : k0 * ⟨y, hR1g_le_N2 hy⟩ * k0⁻¹ ∈ (k0 • R1g_syl : Sylow p N2) := ⟨_, hy1, rfl⟩
      rw [hk0] at hy2
      exact ⟨_, hy2, by simp [k]⟩
    -- Set c := g * k * g⁻¹ ∈ N1, h := u⁻¹ * c * g * v = u⁻¹ * g * k * v!
    set c : S := g * k * g⁻¹
    have hcN1 : c ∈ N1 := by
      have h1 : k ∈ conjR N1 g := (conjR_normalizer Q g).symm ▸ hkN2
      obtain ⟨c0, hc0, hc0'⟩ := mem_conjR.mp h1
      have : c = c0 := by
        calc c = g * k * g⁻¹ := rfl
          _ = g * (g⁻¹ * c0 * g) * g⁻¹ := by rw [← hc0']
          _ = c0 := by group
      exact this ▸ hc0
    set h : S := u⁻¹ * c * g * v
    have hR1uh : conjR (conjR R1_S u) h ≤ P := by
      rw [conjR_mul]
      have heq : u * h = (g * k) * v := by simp [h, c]; group
      rw [heq, ← conjR_mul]
      exact (Subgroup.map_mono hR1gk).trans hR2v
    have hR1u_gt : Nat.card Q < Nat.card (conjR R1_S u) := by
      rw [card_conjR]
      exact hNP1_gt.trans_le (card_le_of_le hNP1_le_R1)
    have h3_sub : Nat.card P - Nat.card (conjR R1_S u) < n := by
      have := card_le_of_le hR1u; omega
    obtain ⟨m3, hm3M, hm3⟩ := ih _ h3_sub (conjR R1_S u) hR1u rfl h hR1uh
    -- Q' := conjR Q u is well-placed (with Sylow p-subgroup conjR R1_S u of N_S(Q') = P ⊓ N_S(Q'))!
    set Q' : Subgroup S := conjR Q u
    set N' : Subgroup S := normalizer (Q' : Set S)
    have hQ'P : Q' ≤ P := (Subgroup.map_mono (le_inf hQP le_normalizer |>.trans hNP1_le_R1)).trans hR1u
    have hR1u_le_N' : conjR R1_S u ≤ N' := by
      rw [show N' = conjR N1 u from (conjR_normalizer Q u).symm]
      exact Subgroup.map_mono (Subgroup.map_subtype_le _)
    have hR1u_eq : conjR R1_S u = P ⊓ N' := by
      refine le_antisymm (le_inf hR1u hR1u_le_N') ?_
      -- P ⊓ N' is a p-subgroup of N' containing conjR R1_S u, which has the same card as Sylow R1 of N1 ≅ N'!
      have hcard_eq : Nat.card (conjR R1_S u) = Nat.card R1 := by
        rw [card_conjR, Subgroup.card_map_of_injective N1.subtype_injective]
      have hN'card : Nat.card N' = Nat.card N1 := by
        rw [show N' = conjR N1 u from (conjR_normalizer Q u).symm, card_conjR]
      -- Index of conjR R1_S u in N' equals index of R1 in N1 (coprime to p)!
      have hidx_eq : ((conjR R1_S u).subgroupOf N').index = (R1 : Subgroup N1).index := by
        have h1 := ((conjR R1_S u).subgroupOf N').index_mul_card
        have h2 := (R1 : Subgroup N1).index_mul_card
        have hc : Nat.card ((conjR R1_S u).subgroupOf N') = Nat.card R1 := by
          let e : ((conjR R1_S u).subgroupOf N') ≃ conjR R1_S u :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hR1u_le_N' y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e, hcard_eq]
        rw [hc, hN'card] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
      -- So (conjR R1_S u).subgroupOf N' is a Sylow p-subgroup of N', hence maximal among p-subgroups of N'!
      let R' : Sylow p N' :=
        { toSubgroup := (conjR R1_S u).subgroupOf N'
          isPGroup' := isPGroup_subgroupOf (hR1_Sp.map (MulAut.conj u⁻¹).toMonoidHom)
          is_maximal' := fun {T} hTp hle => by
            have hTidx : ¬ p ∣ ((conjR R1_S u).subgroupOf N').index := hidx_eq ▸ R1.not_dvd_index
            have hmul := ((conjR R1_S u).subgroupOf N').relIndex_mul_index hle
            have hrel_p : ¬ p ∣ ((conjR R1_S u).subgroupOf N').relIndex T := fun hd =>
              hTidx (hd.trans (by rw [← hmul]; exact dvd_mul_right _ _))
            obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hTp
            have hrel_dvd : ((conjR R1_S u).subgroupOf N').relIndex T ∣ p ^ k :=
              hk ▸ Subgroup.relIndex_dvd_card _ T
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hrel_dvd
            cases j with
            | zero => exact (Subgroup.relIndex_eq_one.mp (hj.trans (pow_zero p))).antisymm hle
            | succ j => exfalso; exact hrel_p (by rw [hj, pow_succ]; exact dvd_mul_left _ _) }
      have hPN'_p : IsPGroup p ((P ⊓ N').subgroupOf N') :=
        isPGroup_subgroupOf (isPGroup_of_le hPp inf_le_left)
      have hle : (R' : Subgroup N') ≤ (P ⊓ N').subgroupOf N' := fun x hx => ⟨hR1u hx, x.2⟩
      have heq := R'.is_maximal' hPN'_p hle
      intro x hx
      have hx' : (⟨x, hx.2⟩ : N') ∈ (R' : Subgroup N') := heq ▸ hx
      exact hx'
    have hwell_hyp : ∃ R' : Sylow p N',
        ((R' : Subgroup N').map N'.subtype) = P ⊓ N' := by
      have hcard_eq : Nat.card (conjR R1_S u) = Nat.card R1 := by
        rw [card_conjR, Subgroup.card_map_of_injective N1.subtype_injective]
      have hN'card : Nat.card N' = Nat.card N1 := by
        rw [show N' = conjR N1 u from (conjR_normalizer Q u).symm, card_conjR]
      have hidx_eq : ((P ⊓ N').subgroupOf N').index = (R1 : Subgroup N1).index := by
        have h1 := ((P ⊓ N').subgroupOf N').index_mul_card
        have h2 := (R1 : Subgroup N1).index_mul_card
        have hc : Nat.card ((P ⊓ N').subgroupOf N') = Nat.card R1 := by
          let e : ((P ⊓ N').subgroupOf N') ≃ (P ⊓ N' : Subgroup S) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e, ← hR1u_eq, hcard_eq]
        rw [hc, hN'card] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
      refine ⟨{
        toSubgroup := (P ⊓ N').subgroupOf N'
        isPGroup' := isPGroup_subgroupOf (isPGroup_of_le hPp inf_le_left)
        is_maximal' := fun {T} hTp hle => by
          have hTidx : ¬ p ∣ ((P ⊓ N').subgroupOf N').index := hidx_eq ▸ R1.not_dvd_index
          have hmul := ((P ⊓ N').subgroupOf N').relIndex_mul_index hle
          have hrel_p : ¬ p ∣ ((P ⊓ N').subgroupOf N').relIndex T := fun hd =>
            hTidx (hd.trans (by rw [← hmul]; exact dvd_mul_right _ _))
          obtain ⟨j, hk⟩ := IsPGroup.iff_card.mp hTp
          have hrel_dvd : ((P ⊓ N').subgroupOf N').relIndex T ∣ p ^ j :=
            hk ▸ Subgroup.relIndex_dvd_card _ T
          obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hrel_dvd
          cases i with
          | zero => exact (Subgroup.relIndex_eq_one.mp (hi.trans (pow_zero p))).antisymm hle
          | succ i => exfalso; exact hrel_p (by rw [hi, pow_succ]; exact dvd_mul_left _ _) }, ?_⟩
      ext x
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hx.2⟩, hx, rfl⟩
    -- Apply hwell to c' := u⁻¹ * c⁻¹ * u ∈ N'!
    set c' : S := u⁻¹ * c⁻¹ * u
    have hc'N' : c' ∈ N' := by
      rw [show N' = conjR N1 u from (conjR_normalizer Q u).symm]
      exact mem_conjR.mpr ⟨c⁻¹, N1.inv_mem hcN1, rfl⟩
    obtain ⟨m0, hm0M, hm0⟩ := hwell Q' hQ'P (card_conjR Q u) hwell_hyp c' hc'N'
    -- Assemble m := m1 * m0 * m3 * m2⁻¹ ∈ M!
    refine ⟨m1 * m0 * m3 * m2⁻¹, M.mul_mem (M.mul_mem (M.mul_mem hm1M hm0M) hm3M) (M.inv_mem hm2M),
      fun x hx => ?_⟩
    have hxN1 : x ∈ P ⊓ N1 := ⟨hQP hx, le_normalizer hx⟩
    have hxu : u⁻¹ * x * u = m1⁻¹ * x * m1 := hm1 x hxN1
    have hxuQ' : u⁻¹ * x * u ∈ Q' := mem_conjR.mpr ⟨x, hx, rfl⟩
    have hxuc' : c'⁻¹ * (u⁻¹ * x * u) * c' = m0⁻¹ * (u⁻¹ * x * u) * m0 := hm0 _ hxuQ'
    have hxuc'_R1u : c'⁻¹ * (u⁻¹ * x * u) * c' ∈ conjR R1_S u := by
      have h1 : c'⁻¹ * (u⁻¹ * x * u) * c' = u⁻¹ * (c * x * c⁻¹) * u := by simp [c']; group
      have h2 : c * x * c⁻¹ ∈ Q := (mem_normalizer_iff.mp hcN1 x).mp hx
      rw [h1]
      exact mem_conjR.mpr ⟨c * x * c⁻¹, hNP1_le_R1 ⟨hQP h2, le_normalizer h2⟩, rfl⟩
    have hxh : h⁻¹ * (c'⁻¹ * (u⁻¹ * x * u) * c') * h = m3⁻¹ * (c'⁻¹ * (u⁻¹ * x * u) * c') * m3 :=
      hm3 _ hxuc'_R1u
    have hxgv_lhs : h⁻¹ * (c'⁻¹ * (u⁻¹ * x * u) * c') * h = v⁻¹ * (g⁻¹ * x * g) * v := by
      simp [h, c']; group
    have hxg_N2 : g⁻¹ * x * g ∈ P ⊓ N2 :=
      ⟨hQgP (mem_conjR.mpr ⟨x, hx, rfl⟩), le_normalizer (mem_conjR.mpr ⟨x, hx, rfl⟩)⟩
    have hxgv_rhs : v⁻¹ * (g⁻¹ * x * g) * v = m2⁻¹ * (g⁻¹ * x * g) * m2 := hm2 _ hxg_N2
    have hcomb : m2⁻¹ * (g⁻¹ * x * g) * m2 =
        m3⁻¹ * (m0⁻¹ * (m1⁻¹ * x * m1) * m0) * m3 := by
      rw [← hxgv_rhs, ← hxgv_lhs, hxh, hxuc', hxu]
    calc g⁻¹ * x * g = m2 * (m2⁻¹ * (g⁻¹ * x * g) * m2) * m2⁻¹ := by group
      _ = m2 * (m3⁻¹ * (m0⁻¹ * (m1⁻¹ * x * m1) * m0) * m3) * m2⁻¹ := by rw [hcomb]
      _ = (m1 * m0 * m3 * m2⁻¹)⁻¹ * x * (m1 * m0 * m3 * m2⁻¹) := by group


-- Glue: aut_odd_rank2, commutator_quot_coprime, and main H1

/-- Convert a multiplicative automorphism action on an elementary abelian `q`-group into linear endomorphisms. -/
def mulAutToEnd {q : ℕ} [Fact q.Prime] {H W : Type*} [Group H] [CommGroup W]
    [Module (ZMod q) (Additive W)] (ρW : H →* MulAut W) :
    H →* Module.End (ZMod q) (Additive W) where
  toFun g :=
    { toFun := fun v => Additive.ofMul (ρW g (Additive.toMul v))
      map_add' := fun u v => by simp [map_mul]
      map_smul' := fun r v => by
        have hr : r = (r.val : ℕ) • (1 : ZMod q) := by
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        have hsmul : ∀ (n : ℕ) (x : Additive W),
            Additive.ofMul (ρW g (Additive.toMul (n • x))) = n • Additive.ofMul (ρW g (Additive.toMul x)) := by
          intro n x
          induction n with
          | zero => simp
          | succ n ih => rw [succ_nsmul, succ_nsmul, toMul_add, map_mul, ofMul_mul, ih]
        change Additive.ofMul (ρW g (Additive.toMul (r • v))) = r • Additive.ofMul (ρW g (Additive.toMul v))
        rw [hr, nsmul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hsmul] }
  map_one' := by
    apply LinearMap.ext; intro v
    change Additive.ofMul (ρW 1 (Additive.toMul v)) = v
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro v
    change Additive.ofMul (ρW (a * b) (Additive.toMul v)) =
      Additive.ofMul (ρW a (Additive.toMul (Additive.ofMul (ρW b (Additive.toMul v)))))
    rw [map_mul]; rfl

/-- Linear step of `aut_odd_rank2`, factored out with explicit module parameters. -/
lemma aut_odd_rank2_linear {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {H W : Type} [Group H] [Finite H] [Group.IsSolvable H]
    [CommGroup W] [Finite W] [Module (ZMod q) (Additive W)]
    (hWdim : Module.finrank (ZMod q) (Additive W) ≤ 2)
    (hHodd : Odd (Nat.card H)) (ρW : H →* MulAut W) :
    ∃ U : Subgroup H, ρW.ker ≤ U ∧ U.Normal ∧
      (∀ g ∈ U, ∃ k : ℕ, g ^ q ^ k ∈ ρW.ker) ∧ ¬ q ∣ U.index ∧ commutator H ≤ U := by
  let ψ : H →* Module.End (ZMod q) (Additive W) := mulAutToEnd ρW
  have hker_eq : ψ.ker = ρW.ker := by
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      apply MulEquiv.ext; intro w
      have h1 : ψ g (Additive.ofMul w) = Additive.ofMul w := by rw [hg]; rfl
      exact Additive.ofMul.injective h1
    · intro hg
      apply LinearMap.ext; intro v
      change Additive.ofMul (ρW g (Additive.toMul v)) = v
      rw [hg]; rfl
  let G := H ⧸ ψ.ker
  have hGodd : Odd (Nat.card G) := by
    have hd : Nat.card G ∣ Nat.card H := by
      rw [← Subgroup.index_eq_card]; exact Subgroup.index_dvd_card _
    exact hHodd.of_dvd_nat hd
  let ψbar : G →* Module.End (ZMod q) (Additive W) :=
    QuotientGroup.lift ψ.ker ψ (fun _ hx => hx)
  have hψbar_inj : Function.Injective ψbar := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hy)
  obtain ⟨Ubar, hUbar_norm, hUbar_p, hUbar_idx, hUbar_comm⟩ :=
    odd_gl2_normal_sylow_abelian_quot hq2 hWdim hGodd ψbar hψbar_inj
  let f := QuotientGroup.mk' ψ.ker
  let U : Subgroup H := Ubar.comap f
  refine ⟨U, ?_, Subgroup.Normal.comap hUbar_norm f, ?_, ?_, ?_⟩
  · rw [← hker_eq]
    intro g hg
    change f g ∈ Ubar
    have hfg : f g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [hfg]; exact Ubar.one_mem
  · intro g hgU
    obtain ⟨k1, hk1⟩ := hUbar_p ⟨f g, hgU⟩
    refine ⟨k1, ?_⟩
    rw [← hker_eq]
    exact (QuotientGroup.eq_one_iff _).mp (by
      change f (g ^ q ^ k1) = 1
      rw [map_pow]
      exact congrArg Subtype.val hk1)
  · change ¬ q ∣ (Ubar.comap f).index
    rwa [Subgroup.index_comap_of_surjective Ubar (QuotientGroup.mk'_surjective ψ.ker)]
  · change ⁅(⊤ : Subgroup H), ⊤⁆ ≤ U
    rw [Subgroup.commutator_le]
    intro a _ b _
    change f (a * b * a⁻¹ * b⁻¹) ∈ Ubar
    apply hUbar_comm
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    change f a * f b * (f a)⁻¹ * (f b)⁻¹ ∈ ⁅(⊤ : Subgroup G), ⊤⁆
    exact Subgroup.commutator_mem_commutator (mem_top (f a)) (mem_top (f b))

/-- Combine Part 1 (`GL2`) and Part 2 (`critical`, `Ω₁`, `rank2_omega1_quot`):
For a finite odd-order `q`-group `Q` with no `E_{q^3}` and a finite solvable odd-order group `H`
acting on `Q` via `ρ : H →* MulAut Q`, there exists `U ◁ H` containing `ρ.ker` and `commutator H`,
with `¬ q ∣ U.index` and every `g ∈ U` having a `q`-power in `ρ.ker`. -/
lemma aut_odd_rank2 {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {Q H : Type} [Group Q] [Finite Q] [Group H] [Finite H] [Group.IsSolvable H]
    (hQp : IsPGroup q Q)
    (hQrank : ¬ ∃ A : Subgroup Q, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A)
    (hHodd : Odd (Nat.card H)) (ρ : H →* MulAut Q) :
    ∃ U : Subgroup H, ρ.ker ≤ U ∧ U.Normal ∧
      (∀ g ∈ U, ∃ k : ℕ, g ^ q ^ k ∈ ρ.ker) ∧ ¬ q ∣ U.index ∧ commutator H ≤ U := by
  have hq : q.Prime := Fact.out
  -- Step 1: Critical subgroup C of Q
  obtain ⟨C, hCchar, hCcomm, hCcent⟩ := exists_critical hQp
  have hCclass : ∀ a b : C, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center C := by
    intro a b
    rw [Subgroup.mem_center_iff]
    intro c
    apply Subtype.ext
    have h1 := hCcomm a.1 b.1 b.2
    exact mem_centralizer_iff.mp h1.2 c.1 c.2
  -- Restrict ρ to C
  have hCinv : ∀ (g : H) (x : Q), x ∈ C → ρ g x ∈ C := fun g x hx => by
    rw [← characteristic_iff_map_eq.mp hCchar (ρ g)]; exact mem_map_of_mem _ hx
  let ρC : H →* MulAut C :=
    { toFun := fun g =>
        { toFun := fun x => ⟨ρ g x.1, hCinv g x.1 x.2⟩
          invFun := fun x => ⟨ρ g⁻¹ x.1, hCinv g⁻¹ x.1 x.2⟩
          left_inv := fun x => Subtype.ext (by
            change ρ g⁻¹ (ρ g x.1) = x.1
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
          right_inv := fun x => Subtype.ext (by
            change ρ g (ρ g⁻¹ x.1) = x.1
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
          map_mul' := fun x y => Subtype.ext (map_mul (ρ g) x.1 y.1) }
      map_one' := MulEquiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
        change ρ (a * b) x.1 = ρ a (ρ b x.1); rw [map_mul, MulAut.mul_apply]) }
  -- Step 2: D = Ω₁(C)
  obtain ⟨D, hDchar, hDmem, hDfix⟩ := omega1_class_two hq2 (hQp.to_subgroup C) hCclass
  have hDinv : ∀ (g : H) (x : C), x ∈ D → ρC g x ∈ D := fun g x hx => by
    rw [← characteristic_iff_map_eq.mp hDchar (ρC g)]; exact mem_map_of_mem _ hx
  let ρD : H →* MulAut D :=
    { toFun := fun g =>
        { toFun := fun x => ⟨ρC g x.1, hDinv g x.1 x.2⟩
          invFun := fun x => ⟨ρC g⁻¹ x.1, hDinv g⁻¹ x.1 x.2⟩
          left_inv := fun x => Subtype.ext (by
            change ρC g⁻¹ (ρC g x.1) = x.1
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
          right_inv := fun x => Subtype.ext (by
            change ρC g (ρC g⁻¹ x.1) = x.1
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
          map_mul' := fun x y => Subtype.ext (map_mul (ρC g) x.1 y.1) }
      map_one' := MulEquiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
        change ρC (a * b) x.1 = ρC a (ρC b x.1); rw [map_mul, MulAut.mul_apply]) }
  -- D has exponent q, class ≤ 2, and no E_{q^3}
  have hDexp : ∀ x : D, x ^ q = 1 := fun x => Subtype.ext ((hDmem x.1).mp x.2)
  have hDclass : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center D := by
    intro a b
    rw [Subgroup.mem_center_iff]
    intro c
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hCclass a.1 b.1) c.1
  have hDrank : ¬ ∃ A : Subgroup D, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A := by
    rintro ⟨A, hAc, hAe, hA3⟩
    let emb : D →* Q := C.subtype.comp D.subtype
    have hemb : Function.Injective emb := C.subtype_injective.comp D.subtype_injective
    refine hQrank ⟨A.map emb, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact congrArg emb (hAc a ha b hb)
    · rintro _ ⟨a, ha, rfl⟩; rw [← map_pow, hAe a ha, map_one]
    · rwa [Subgroup.card_map_of_injective hemb]
  -- Step 3: W = D ⧸ commutator D
  obtain ⟨hWcard, hWfix⟩ := rank2_omega1_quot hDexp hDclass hDrank
  let W := D ⧸ commutator D
  let _ : CommGroup W := Abelianization.commGroup D
  have hWexp : ∀ w : W, w ^ q = 1 := by
    intro w
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
    change QuotientGroup.mk (s := commutator D) (x ^ q) = 1
    rw [hDexp x]; rfl
  -- Induced action on W (commutator D is characteristic in D)
  have hcomm_char : (commutator D).Characteristic := inferInstance
  let ρW : H →* MulAut W :=
    { toFun := fun g =>
        let f := QuotientGroup.map (commutator D) (commutator D) (ρD g).toMonoidHom
          (characteristic_iff_le_comap.mp hcomm_char (ρD g))
        { toFun := f
          invFun := QuotientGroup.map (commutator D) (commutator D) (ρD g⁻¹).toMonoidHom
            (characteristic_iff_le_comap.mp hcomm_char (ρD g⁻¹))
          left_inv := fun w => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
            change QuotientGroup.mk (ρD g⁻¹ (ρD g x)) = QuotientGroup.mk x
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
          right_inv := fun w => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
            change QuotientGroup.mk (ρD g (ρD g⁻¹ x)) = QuotientGroup.mk x
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          map_mul' := map_mul f }
      map_one' := MulEquiv.ext fun w => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
        change QuotientGroup.mk (ρD 1 x) = QuotientGroup.mk x
        simp
      map_mul' := fun a b => MulEquiv.ext fun w => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
        change QuotientGroup.mk (ρD (a * b) x) = QuotientGroup.mk (ρD a (ρD b x))
        rw [map_mul, MulAut.mul_apply] }
  -- Step 4: ZMod q-module structure on Additive W, finrank ≤ 2
  let _ : Module (ZMod q) (Additive W) := AddCommGroup.zmodModule (fun v =>
    Additive.toMul.injective (by simpa using hWexp (Additive.toMul v)))
  have hWdim : Module.finrank (ZMod q) (Additive W) ≤ 2 := by
    have : Module.Finite (ZMod q) (Additive W) := Module.Finite.of_finite
    let _ : Fintype (Additive W) := Fintype.ofFinite _
    have hcard_eq : Nat.card (Additive W) = q ^ Module.finrank (ZMod q) (Additive W) := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod q) (V := Additive W)
      rw [Nat.card_eq_fintype_card]
      simpa [ZMod.card] using h1
    have hle : q ^ Module.finrank (ZMod q) (Additive W) ≤ q ^ 2 := by
      rw [← hcard_eq]
      have : Nat.card (Additive W) = Nat.card W := Nat.card_congr Additive.toMul
      rw [this]; exact hWcard
    exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  -- Step 5: Apply aut_odd_rank2_linear to ρW!
  obtain ⟨U, hkerW, hUnorm, hUpowW, hUidx, hUcomm⟩ :=
    aut_odd_rank2_linear hq2 hWdim hHodd ρW
  have hker_le_W : ρ.ker ≤ ρW.ker := by
    intro g hg
    change ρW g = 1
    apply MulEquiv.ext; intro w
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
    have hρ1 : ρ g = 1 := hg
    have hρD1 : ρD g x = x := Subtype.ext (Subtype.ext (by change ρ g x.1.1 = x.1.1; rw [hρ1]; rfl))
    change QuotientGroup.mk (ρD g x) = QuotientGroup.mk x
    rw [hρD1]
  have hkerU : ρ.ker ≤ U := hker_le_W.trans hkerW
  -- Finally, every g ∈ U has some g ^ q ^ k ∈ ρ.ker!
  have hUpow : ∀ g ∈ U, ∃ k : ℕ, g ^ q ^ k ∈ ρ.ker := by
    intro g hgU
    obtain ⟨k1, hg1⟩ := hUpowW g hgU
    set h : H := g ^ q ^ k1
    -- Factor orderOf h = q ^ a * m with q.Coprime m
    have hord_pos : 0 < orderOf h := orderOf_pos h
    set a : ℕ := (orderOf h).factorization q
    set m : ℕ := orderOf h / q ^ a
    have hqa_dvd : q ^ a ∣ orderOf h := Nat.ordProj_dvd (orderOf h) q
    have hord_eq : q ^ a * m = orderOf h := Nat.mul_div_cancel' hqa_dvd
    have hcop : q.Coprime m := by
      refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_
      have h1 : q ^ (a + 1) ∣ orderOf h := by
        rw [pow_succ, ← hord_eq]; exact Nat.mul_dvd_mul_left (q ^ a) hd
      have h2 := Nat.Prime.pow_dvd_iff_le_factorization hq hord_pos.ne' |>.mp h1
      omega
    set y : H := h ^ q ^ a
    have hym : y ^ m = 1 := by
      simp only [y, ← pow_mul, hord_eq, pow_orderOf_eq_one]
    have hyW : y ∈ ρW.ker := ρW.ker.pow_mem hg1 (q ^ a)
    -- Show ρ y = 1 using our 3-step chain: W → D → C → Q!
    have hW1 : ∀ x : D, QuotientGroup.mk (s := commutator D) (ρD y x) = QuotientGroup.mk x := by
      intro x
      have h1 : ρW y (QuotientGroup.mk (s := commutator D) x) = QuotientGroup.mk x := by
        rw [hyW]; rfl
      exact h1
    have hD1 : ∀ x : D, ρD y x = x := hWfix (ρD y) m hcop (by rw [← map_pow, hym, map_one]) hW1
    have hC1 : ∀ x : C, ρC y x = x :=
      hDfix (ρC y) m hcop (by rw [← map_pow, hym, map_one])
        (fun d hd => congrArg Subtype.val (hD1 ⟨d, hd⟩))
    have hQ1 : ∀ x : Q, ρ y x = x :=
      coprime_aut_trivial_of_critical hQp C hCcomm hCcent (ρ y) hcop
        (by rw [← map_pow, hym, map_one]) (fun c hc => congrArg Subtype.val (hC1 ⟨c, hc⟩))
    refine ⟨k1 + a, ?_⟩
    change ρ (g ^ q ^ (k1 + a)) = 1
    rw [pow_add, pow_mul]
    exact MulEquiv.ext hQ1
  exact ⟨U, hkerU, hUnorm, hUpow, hUidx, hUcomm⟩

/-- In a finite group, if `x` commutes with every element of `F` of prime-power order, then `x` commutes with `F`. -/
lemma mem_centralizer_of_prime_pow {G : Type*} [Group G] [Finite G] (F : Subgroup G) (x : G)
    (h : ∀ y ∈ F, ∀ p : ℕ, p.Prime → (∃ k : ℕ, y ^ p ^ k = 1) → y * x = x * y) :
    x ∈ centralizer (F : Set G) := by
  rw [mem_centralizer_iff]
  suffices key : ∀ (n : ℕ) (y : G), y ∈ F → orderOf y ≤ n → y * x = x * y by
    intro y hy; exact key (orderOf y) y hy le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hyF hyn
    by_cases hy1 : orderOf y = 1
    · rw [orderOf_eq_one_iff.mp hy1]; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hy1
      set a := (orderOf y).factorization p
      set m := orderOf y / p ^ a
      have hpa_dvd : p ^ a ∣ orderOf y := Nat.ordProj_dvd (orderOf y) p
      have hord_eq : p ^ a * m = orderOf y := Nat.mul_div_cancel' hpa_dvd
      have ha_pos : 0 < a := by
        have hpos : 0 < orderOf y := orderOf_pos y
        exact Nat.pos_of_ne_zero fun h0 => by
          have hp1 : p ^ 1 ∣ orderOf y := by simpa using hpd
          have := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hp1
          omega
      by_cases hm1 : m = 1
      · refine h y hyF p hp ⟨a, ?_⟩
        rw [← mul_one (p ^ a), ← hm1, hord_eq, pow_orderOf_eq_one]
      · have hcop : (p ^ a).Coprime m := by
          refine Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_)
          have h1 : p ^ (a + 1) ∣ orderOf y := by
            rw [pow_succ, ← hord_eq]; exact Nat.mul_dvd_mul_left (p ^ a) hd
          have h2 := (Nat.Prime.pow_dvd_iff_le_factorization hp (orderOf_pos y).ne').mp h1
          omega
        -- Bezout: ∃ u v : ℤ, u * (p^a) + v * m = 1
        have hbez : IsCoprime (p ^ a : ℤ) (m : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          exact_mod_cast hcop.gcd_eq_one
        obtain ⟨u, v, huv⟩ := hbez
        set y1 := y ^ (u * (p ^ a : ℤ))
        set y2 := y ^ (v * (m : ℤ))
        have hy_eq : y = y1 * y2 := by
          simp only [y1, y2, ← zpow_add]
          rw [show u * (p ^ a : ℤ) + v * (m : ℤ) = 1 from huv, zpow_one]
        have hy1F : y1 ∈ F := F.zpow_mem hyF _
        have hy2F : y2 ∈ F := F.zpow_mem hyF _
        have hy1_ord : orderOf y1 ≤ m := by
          have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hord_eq; exact (orderOf_pos y).ne' hord_eq.symm
          refine Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one ?_)
          simp only [y1, ← zpow_natCast, ← zpow_mul]
          have : u * (p ^ a : ℤ) * (m : ℤ) = (orderOf y : ℤ) * u := by
            push_cast [← hord_eq]; ring
          rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
        have hy2_ord : orderOf y2 ≤ p ^ a := by
          have hpapos : 0 < p ^ a := pow_pos hp.pos a
          refine Nat.le_of_dvd hpapos (orderOf_dvd_of_pow_eq_one ?_)
          simp only [y2, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
          have : v * (m : ℤ) * (p : ℤ) ^ a = (orderOf y : ℤ) * v := by
            push_cast [← hord_eq]; ring
          rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
        have hm_lt : m < orderOf y := by
          have h1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
          have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hord_eq; exact (orderOf_pos y).ne' hord_eq.symm
          rw [← hord_eq]; exact lt_mul_of_one_lt_left hmpos h1
        have hpa_lt : p ^ a < orderOf y := by
          have h1 : 1 < m := by
            have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
              rw [h0, mul_zero] at hord_eq; exact (orderOf_pos y).ne' hord_eq.symm
            omega
          rw [← hord_eq]; exact lt_mul_of_one_lt_right (pow_pos hp.pos a) h1
        have h1 := ih m (by omega) y1 hy1F hy1_ord
        have h2 := ih (p ^ a) (by omega) y2 hy2F hy2_ord
        rw [hy_eq, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

/-- Theorem B (Step 4): For a finite solvable group `M` of odd order and a set of primes `sig`
such that every `q ∉ sig` has no `E_{q^3}` in `M`, if `N = O_sig(M)`, then no prime `p ∈ sig`
divides `|commutator (M ⧸ N)|`. -/
lemma commutator_quot_coprime {M : Type} [Group M] [Finite M] [Group.IsSolvable M]
    (hModd : Odd (Nat.card M)) (sig : ℕ → Prop)
    (hlow : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → ¬ sig q →
      ¬ ∃ A : Subgroup M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A)
    (N : Subgroup M) [hNnorm : N.Normal]
    (hNsig : ∀ p : ℕ, p.Prime → p ∣ Nat.card N → sig p)
    (hNmax : ∀ K : Subgroup (M ⧸ N), K.Normal → (∀ p : ℕ, p.Prime → p ∣ Nat.card K → sig p) → K = ⊥) :
    ∀ p : ℕ, p.Prime → sig p → ¬ p ∣ Nat.card (commutator (M ⧸ N)) := by
  let Mbar := M ⧸ N
  have hMbar_odd : Odd (Nat.card Mbar) :=
    hModd.of_dvd_nat (by rw [← Subgroup.index_eq_card]; exact Subgroup.index_dvd_card _)
  obtain ⟨F, hFnorm, hFnil, hFcent⟩ := exists_fitting (G := Mbar)
  have : Group.IsNilpotent F := hFnil
  -- Helper: in nilpotent F, every Sylow q-subgroup Q is unique, hence Q.map F.subtype is normal in Mbar!
  have hSyl_norm : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q F),
      ((Q : Subgroup F).map F.subtype).Normal := by
    intro q _ Q
    constructor
    intro y hy g
    obtain ⟨x, hxQ, rfl⟩ := hy
    have hgxF : g * (x : Mbar) * g⁻¹ ∈ F := hFnorm.conj_mem x.1 x.2 g
    -- Conjugate Q by g inside F: gives a q-subgroup of F of same card, hence ≤ Q!
    let Qg : Subgroup F := ((Q : Subgroup F).map F.subtype |>.map (MulAut.conj g).toMonoidHom).subgroupOf F
    have hQgp : IsPGroup q Qg :=
      isPGroup_subgroupOf ((Q.isPGroup'.map F.subtype).map (MulAut.conj g).toMonoidHom)
    obtain ⟨Q', hQgle⟩ := hQgp.exists_le_sylow
    obtain ⟨f, hf⟩ := MulAction.exists_smul_eq F Q Q'
    have hQ'eq : Q' = Q := by rw [← hf, Sylow.smul_eq_of_normal]
    have hmem : (⟨g * (x : Mbar) * g⁻¹, hgxF⟩ : F) ∈ Qg := ⟨x.1, ⟨x, hxQ, rfl⟩, rfl⟩
    have hmemQ : (⟨g * (x : Mbar) * g⁻¹, hgxF⟩ : F) ∈ (Q : Subgroup F) := hQ'eq ▸ hQgle hmem
    exact ⟨⟨g * (x : Mbar) * g⁻¹, hgxF⟩, hmemQ, rfl⟩
  -- Claim 1: No prime dividing |F| satisfies sig!
  have hF_notsig : ∀ q : ℕ, q.Prime → q ∣ Nat.card F → ¬ sig q := by
    intro q hq hqF hSigq
    have : Fact q.Prime := ⟨hq⟩
    let Q : Sylow q F := default
    let QM : Subgroup Mbar := (Q : Subgroup F).map F.subtype
    have hQMnorm : QM.Normal := hSyl_norm q Q
    have hQMcard : Nat.card QM = Nat.card Q := Subgroup.card_map_of_injective F.subtype_injective
    have hQMp : IsPGroup q QM := Q.isPGroup'.map F.subtype
    have hQMsig : ∀ r : ℕ, r.Prime → r ∣ Nat.card QM → sig r := by
      intro r hr hrQM
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQMp
      rw [hk] at hrQM
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrQM)
      exact hrq ▸ hSigq
    have hQMbot : QM = ⊥ := hNmax QM hQMnorm hQMsig
    have hQ1 : Nat.card Q = 1 := by rw [← hQMcard, hQMbot, card_bot]
    have hqQ : q ∣ Nat.card Q := Q.dvd_card_of_dvd_card hqF
    rw [hQ1] at hqQ
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqQ)
  -- Claim 2: For any q ∣ |F|, the Sylow q-subgroup QM of F has no E_{q^3}!
  have hQM_rank : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q F), q ∣ Nat.card F →
      ¬ ∃ A : Subgroup ((Q : Subgroup F).map F.subtype : Subgroup Mbar),
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A := by
    intro q _ Q hqF ⟨A, hAc, hAe, hA3⟩
    have hq : q.Prime := Fact.out
    have hqM : q ∣ Nat.card M :=
      (hqF.trans (Subgroup.card_subgroup_dvd_card F)).trans
        (by rw [← Subgroup.index_eq_card]; exact Subgroup.index_dvd_card N)
    have hnotSig : ¬ sig q := hF_notsig q hq hqF
    have hqN : ¬ q ∣ Nat.card N := fun hd => hnotSig (hNsig q hq hd)
    -- Map A into Mbar, pull back to L ≤ M, take Sylow q-subgroup Aq of L -> Aq ≃* A!
    let QM : Subgroup Mbar := (Q : Subgroup F).map F.subtype
    let Abar : Subgroup Mbar := A.map QM.subtype
    have hAbar_card : Nat.card Abar = Nat.card A := Subgroup.card_map_of_injective QM.subtype_injective
    have hAbar_p : IsPGroup q Abar := by
      rintro ⟨_, ⟨a, ha, rfl⟩⟩
      exact ⟨1, Subtype.ext (by rw [pow_one]; exact congrArg QM.subtype (hAe a ha))⟩
    let f := QuotientGroup.mk' N
    let L : Subgroup M := Abar.comap f
    let Aq : Sylow q L := default
    -- Restrict f to Aq → Abar: injective (since Aq ⊓ N = ⊥) and surjective (since |Aq| = |Abar|)!
    let g : Aq →* Abar :=
      { toFun := fun x => ⟨f x.1.1, x.1.2⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun a b => Subtype.ext (map_mul f a.1.1 b.1.1) }
    have hginj : Function.Injective g := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [mem_bot]
      have hxN : (x.1.1 : M) ∈ N := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx)
      have hordN : orderOf (x.1.1 : M) ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
      obtain ⟨k, hk⟩ := Aq.isPGroup' x
      have hordq : orderOf (x.1.1 : M) ∣ q ^ k :=
        orderOf_dvd_of_pow_eq_one (congrArg (fun z : Aq => z.1.1) hk)
      have hcop : (q ^ k).Coprime (Nat.card N) :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqN).pow_left k
      have hord1 : orderOf (x.1.1 : M) = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hordq hordN)
      exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp hord1))
    -- Show Nat.card L = Nat.card Abar * Nat.card N, hence Nat.card Aq = Nat.card Abar!
    have hNleL : N ≤ L := fun n hn => by
      change f n ∈ Abar
      have hfn : f n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [hfn]; exact Abar.one_mem
    have hLcard : Nat.card L = Nat.card Abar * Nat.card N := by
      let π : L →* Abar :=
        { toFun := fun x => ⟨f x.1, x.2⟩
          map_one' := Subtype.ext (map_one f)
          map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1) }
      have hπsurj : Function.Surjective π := by
        rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y; exact ⟨⟨x, hy⟩, rfl⟩
      have hker : Nat.card π.ker = Nat.card N := by
        let e : N ≃ π.ker :=
          { toFun := fun n => ⟨⟨n.1, hNleL n.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff n.1).mpr n.2)⟩
            invFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Nat.card_congr e).symm
      rw [← π.ker.index_mul_card, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπsurj).toEquiv, hker]
    have hAq_card : Nat.card Aq = Nat.card Abar := by
      have hle : Nat.card Aq ≤ Nat.card Abar :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_injective g hginj)
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAbar_p
      have hmul := (Aq : Subgroup L).index_mul_card
      rw [hLcard, hk] at hmul
      have hcop : (q ^ k).Coprime (Aq : Subgroup L).index :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr Aq.not_dvd_index).pow_left k
      have hdvd : q ^ k ∣ Nat.card Aq :=
        hcop.dvd_of_dvd_mul_left (by rw [hmul]; exact dvd_mul_right _ _)
      have hge : Nat.card Abar ≤ Nat.card Aq := by
        rw [hk]; exact Nat.le_of_dvd Nat.card_pos hdvd
      omega
    -- Map Aq into M via L.subtype: it's an E_{q^3} in M!
    let AqM : Subgroup M := (Aq : Subgroup L).map L.subtype
    refine hlow q hq hqM hnotSig ⟨AqM, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h1 : g ⟨a, ha⟩ * g ⟨b, hb⟩ = g ⟨b, hb⟩ * g ⟨a, ha⟩ := by
        apply Subtype.ext
        obtain ⟨a', ha', ha'e⟩ := (g ⟨a, ha⟩).2
        obtain ⟨b', hb', hb'e⟩ := (g ⟨b, hb⟩).2
        change (g ⟨a, ha⟩).1 * (g ⟨b, hb⟩).1 = (g ⟨b, hb⟩).1 * (g ⟨a, ha⟩).1
        rw [← ha'e, ← hb'e, ← map_mul, ← map_mul, hAc a' ha' b' hb']
      have h2 : (⟨a, ha⟩ : Aq) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
        hginj (by rw [map_mul, map_mul, h1])
      exact congrArg (fun z : Aq => z.1.1) h2
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : g ⟨a, ha⟩ ^ q = 1 := by
        apply Subtype.ext
        obtain ⟨a', ha', ha'e⟩ := (g ⟨a, ha⟩).2
        change (g ⟨a, ha⟩).1 ^ q = 1
        rw [← ha'e, ← map_pow, hAe a' ha', map_one]
      have h2 : (⟨a, ha⟩ : Aq) ^ q = 1 := hginj (by rw [map_pow, map_one, h1])
      exact congrArg (fun z : Aq => z.1.1) h2
    · rw [Subgroup.card_map_of_injective L.subtype_injective, hAq_card, hAbar_card]
      exact hA3
  -- Claim 3: Now suppose p.Prime, sig p, and p ∣ Nat.card (commutator Mbar) -> contradiction!
  intro p hp hSigp hpC
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (commutator Mbar) := Fintype.ofFinite _
  have hpC' : p ∣ Fintype.card (commutator Mbar) := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨⟨x, hxC⟩, hxord⟩ := exists_prime_orderOf_dvd_card p hpC'
  have hxord' : orderOf x = p := (Subgroup.orderOf_coe ⟨x, hxC⟩).trans hxord
  -- Show x ∈ centralizer F using mem_centralizer_of_prime_pow!
  have hxF : x ∈ centralizer (F : Set Mbar) := by
    refine mem_centralizer_of_prime_pow F x fun y hyF q hq ⟨r, hyr⟩ => ?_
    have : Fact q.Prime := ⟨hq⟩
    by_cases hy1 : y = 1
    · rw [hy1]; simp
    have hqF : q ∣ Nat.card F := by
      have hord_dvd : orderOf y ∣ q ^ r := orderOf_dvd_of_pow_eq_one hyr
      have hord_ne1 : orderOf y ≠ 1 := fun h => hy1 (orderOf_eq_one_iff.mp h)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hord_dvd
      cases j with
      | zero => exact absurd (hj.trans (pow_zero q)) hord_ne1
      | succ j =>
        exact (by rw [hj, pow_succ]; exact dvd_mul_left _ _ : q ∣ orderOf y).trans
          (Subgroup.orderOf_dvd_natCard F hyF)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2M : 2 ∣ Nat.card Mbar := hqF.trans (Subgroup.card_subgroup_dvd_card F)
      exact (Nat.not_even_iff_odd.mpr hMbar_odd) (even_iff_two_dvd.mpr h2M)
    have hpq : p ≠ q := fun h => hF_notsig q hq hqF (h ▸ hSigp)
    -- Put y in the unique Sylow q-subgroup QM of F!
    let Q : Sylow q F := default
    let QM : Subgroup Mbar := (Q : Subgroup F).map F.subtype
    have hQMnorm : QM.Normal := hSyl_norm q Q
    have hyQM : y ∈ QM := by
      have hzp : IsPGroup q (Subgroup.zpowers (⟨y, hyF⟩ : F)) := by
        rintro ⟨_, ⟨k, rfl⟩⟩
        exact ⟨r, Subtype.ext (Subtype.ext (by
          simp only [Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one]
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyr, one_zpow]))⟩
      obtain ⟨Q', hQ'le⟩ := hzp.exists_le_sylow
      obtain ⟨f, hf⟩ := MulAction.exists_smul_eq F Q Q'
      have hQ'eq : Q' = Q := by rw [← hf, Sylow.smul_eq_of_normal]
      exact ⟨⟨y, hyF⟩, hQ'eq ▸ hQ'le (mem_zpowers _), rfl⟩
    -- Apply aut_odd_rank2 to Mbar acting on QM by conjugation!
    let ρ : Mbar →* MulAut QM :=
      { toFun := fun g =>
          { toFun := fun z => ⟨g * z.1 * g⁻¹, hQMnorm.conj_mem z.1 z.2 g⟩
            invFun := fun z => ⟨g⁻¹ * z.1 * g, hQMnorm.conj_mem' z.1 z.2 g⟩
            left_inv := fun z => Subtype.ext (by group)
            right_inv := fun z => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
        map_one' := MulEquiv.ext fun z => Subtype.ext (by simp)
        map_mul' := fun a b => MulEquiv.ext fun z => Subtype.ext (by
          simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply]; group) }
    obtain ⟨U, -, -, hUpow, -, hUcomm⟩ :=
      aut_odd_rank2 hq2 (Q.isPGroup'.map F.subtype) (hQM_rank q Q hqF) hMbar_odd ρ
    obtain ⟨k, hk⟩ := hUpow x (hUcomm hxC)
    -- Since orderOf x = p and p ≠ q, x ∈ zpowers (x ^ q^k) ≤ ρ.ker!
    have hcop : p.Coprime (q ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
        hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow_right k
    have hbez : IsCoprime (q ^ k : ℤ) (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact_mod_cast hcop.gcd_eq_one
    obtain ⟨u, v, huv⟩ := hbez
    have hx_eq : x = (x ^ q ^ k) ^ u := by
      rw [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_comm ((q : ℤ) ^ k),
        show u * (q : ℤ) ^ k = 1 - v * (p : ℤ) by omega, zpow_sub, zpow_one,
        mul_comm v (p : ℤ), zpow_mul, zpow_natCast, ← hxord', pow_orderOf_eq_one,
        one_zpow, inv_one, mul_one]
    have hxker : x ∈ ρ.ker := by rw [hx_eq]; exact ρ.ker.zpow_mem hk u
    have h1 : ρ x ⟨y, hyQM⟩ = ⟨y, hyQM⟩ := by rw [hxker]; rfl
    have h2 : x * y * x⁻¹ = y := congrArg Subtype.val h1
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm
  -- Therefore x ∈ F, so p = orderOf x ∣ Nat.card F, contradicting hF_notsig!
  have hx_in_F : x ∈ F := hFcent hxF
  have hpF : p ∣ Nat.card F := hxord' ▸ Subgroup.orderOf_dvd_natCard F hx_in_F
  exact hF_notsig p hp hpF hSigp

/-- The main target theorem `H1` (Bender-Glauberman Theorem 10.2(b), large-rank case). -/
theorem target_H1 :
    ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
      (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
      (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
        (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
      (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
      (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
        (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
        A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
      ∀ M : Subgroup S, IsCoatom M →
        (∃ (p : ℕ) (A : Subgroup M), p.Prime ∧
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A) →
        ∃ N : Subgroup M, N.Normal ∧ (Nat.card N).Coprime N.index ∧
          ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
            normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M) := by
  intro S _ _ _ ⟨hodd, hsol, _, hx, huniq⟩ M hM _
  have hnc : ¬ IsMulCommutative S := by
    intro hcomm
    obtain ⟨x, -, hxnil⟩ := hx
    let _ : CommGroup (centralizer {x}) :=
      { (inferInstance : Group (centralizer {x})) with
        mul_comm := fun a b => Subtype.ext (hcomm.is_comm.comm a.1 b.1) }
    exact hxnil CommGroup.isNilpotent
  have hMne : M ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hp, hxnil⟩ := hx
    have hx1 : x ≠ 1 := fun h => hp.ne_one (by rw [h, orderOf_one])
    have hz : Subgroup.zpowers x ≠ ⊥ := fun h => hx1 (mem_bot.mp (h ▸ mem_zpowers x))
    have htop : Subgroup.zpowers x = ⊤ := hM.lt_iff.mp (hbot ▸ bot_lt_iff_ne_bot.mpr hz)
    have : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩
    let _ : CommGroup S := IsCyclic.commGroup
    exact hxnil inferInstance
  have hMsol : Group.IsSolvable M := hsol M hM.ne_top
  have hModd : Odd (Nat.card M) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card M)
  have hMself : normalizer (M : Set S) = M := by
    refine (hM.le_iff_eq ?_).mp le_normalizer
    intro htop
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal M (normalizer_eq_top_iff.mp htop)).elim
      hMne hM.ne_top
  let sig : ℕ → Prop := fun p =>
    p.Prime ∧ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
      normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M
  -- Step 1: Any prime q ∉ sig has no E_{q^3} in M!
  have hlow : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → ¬ sig q →
      ¬ ∃ A : Subgroup M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        (∀ a ∈ A, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card A := by
    rintro q hq hqM hnotSig ⟨A, hAc, hAe, hA3⟩
    have : Fact q.Prime := ⟨hq⟩
    have hAp : IsPGroup q A := fun a => ⟨1, Subtype.ext (by simpa using hAe a a.2)⟩
    obtain ⟨P, hAP⟩ := hAp.exists_le_sylow
    let B : Subgroup S := A.map M.subtype
    let R : Subgroup S := (P : Subgroup M).map M.subtype
    have hBR : B ≤ R := Subgroup.map_mono hAP
    have hRM : R ≤ M := Subgroup.map_subtype_le _
    have hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact congrArg Subtype.val (hAc a ha b hb)
    have hBe : ∀ a ∈ B, a ^ q = 1 := by
      rintro _ ⟨a, ha, rfl⟩; exact congrArg Subtype.val (hAe a ha)
    have hB3 : q ^ 3 ≤ Nat.card B := by rwa [Subgroup.card_map_of_injective M.subtype_injective]
    have hB2 : q ^ 2 ≤ Nat.card B := (Nat.pow_le_pow_right hq.pos (by decide : 2 ≤ 3)).trans hB3
    have hBcent : B ≤ centralizer (B : Set S) := fun a ha =>
      mem_centralizer_iff.mpr fun b hb => hBc b hb a ha
    obtain ⟨L, -, hL⟩ := huniq q q B B hq hq hBc hBe hB3 hBc hBe hB2 hBcent
    have hLM := hL M ⟨hM, hBR.trans hRM⟩
    have hNR : normalizer (R : Set S) ≤ M := by
      intro g hg
      have hconj := mem_normalizer_iff_map_conj_eq.mp hg
      have hRconj : R ≤ M.map (MulAut.conj g).toMonoidHom := by
        rw [← hconj]; exact Subgroup.map_mono hRM
      have hMconj : IsCoatom (M.map (MulAut.conj g).toMonoidHom) :=
        ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr hM
      have heq := (hL _ ⟨hMconj, hBR.trans hRconj⟩).trans hLM.symm
      exact hMself ▸ mem_normalizer_iff_map_conj_eq.mpr heq
    exact hnotSig ⟨hq, hqM, P, hNR⟩
  -- Step 2: Take N = O_sig(M)!
  obtain ⟨N, hNnorm, hNsig, hNmax⟩ := exists_O_sigma (M := M) sig
  -- Step 3: Prove no prime p ∈ sig divides N.index!
  have hno_div : ∀ p : ℕ, p.Prime → sig p → ¬ p ∣ N.index := by
    intro p hp hSigp hpidx
    have : Fact p.Prime := ⟨hp⟩
    have hnotC : ¬ p ∣ Nat.card (commutator (M ⧸ N)) :=
      commutator_quot_coprime hModd sig hlow N hNsig hNmax p hp hSigp
    -- Let A = Abelianization (M ⧸ N); show p ∣ Nat.card A!
    let A := Abelianization (M ⧸ N)
    let f1 := QuotientGroup.mk' N
    let f2 := Abelianization.of (G := M ⧸ N)
    let ψ : M →* A := f2.comp f1
    have hψsurj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)
    have hAcard : p ∣ Nat.card A := by
      have h1 := (commutator (M ⧸ N)).index_mul_card
      rw [Subgroup.index_eq_card] at h1
      have hAeq : Nat.card A = Nat.card ((M ⧸ N) ⧸ commutator (M ⧸ N)) := rfl
      rw [← hAeq] at h1
      have hpMN : p ∣ Nat.card (M ⧸ N) := by rwa [← N.index_eq_card]
      rw [← h1] at hpMN
      exact (hp.dvd_mul.mp hpMN).resolve_right hnotC
    obtain ⟨-, -, P, hNP⟩ := hSigp
    -- Map P into A via ψ: show (P : Subgroup M).map ψ ≠ ⊥!
    have hPmap_ne : (P : Subgroup M).map ψ ≠ ⊥ := by
      intro hbot
      have hidx_dvd : ((P : Subgroup M).map ψ).index ∣ (P : Subgroup M).index := by
        have h1 : (P : Subgroup M) ≤ ((P : Subgroup M).map ψ).comap ψ := Subgroup.le_comap_map ψ _
        have h2 := Subgroup.index_dvd_of_le h1
        rwa [Subgroup.index_comap_of_surjective ((P : Subgroup M).map ψ) hψsurj] at h2
      rw [hbot, Subgroup.index_bot] at hidx_dvd
      exact P.not_dvd_index (hAcard.trans hidx_dvd)
    obtain ⟨y, hyP, hy1⟩ : ∃ y ∈ (P : Subgroup M), ψ y ≠ 1 := by
      by_contra h; push Not at h
      apply hPmap_ne
      rw [eq_bot_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact mem_bot.mpr (h a ha)
    -- Transfer contradiction on P_S = P.map M.subtype!
    let P_S : Subgroup S := (P : Subgroup M).map M.subtype
    have hP_S_idx : ¬ p ∣ P_S.index := sylow_of_normalizer_le P hNP
    have hfus := fusion_control hodd hsol huniq (fun hq2 => aut_odd_rank2 hq2)
      hM P_S (Subgroup.map_subtype_le _) (P.isPGroup'.map M.subtype) hP_S_idx hNP
    have hfus_elem : ∀ (x : S), x ∈ P_S → ∀ (g : S), g⁻¹ * x * g ∈ P_S →
        ∃ m ∈ M, g⁻¹ * x * g = m⁻¹ * x * m := by
      intro x hxP g hgxP
      have hle : Subgroup.zpowers x ≤ P_S := Subgroup.zpowers_le.mpr hxP
      have hle_g : conjR (Subgroup.zpowers x) g ≤ P_S := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        have : (MulAut.conj g⁻¹).toMonoidHom (x ^ k) = (g⁻¹ * x * g) ^ k := by
          rw [map_zpow]; simp
        change (MulAut.conj g⁻¹).toMonoidHom (x ^ k) ∈ P_S
        rw [this]; exact P_S.zpow_mem hgxP k
      obtain ⟨m, hmM, hm⟩ := hfus (Subgroup.zpowers x) hle g hle_g
      exact ⟨m, hmM, hm x (mem_zpowers x)⟩
    exact transfer_contradiction hnc P_S (Subgroup.map_subtype_le _) (P.isPGroup'.map M.subtype)
      hP_S_idx hfus_elem ψ y.1 ⟨y, hyP, rfl⟩ hy1
  -- Step 4: Conclude Hall property and prime characterization!
  refine ⟨N, hNnorm, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpN hpidx => ?_
    exact hno_div p hp (hNsig p hp hpN) hpidx
  · intro p hp
    constructor
    · intro hpN
      exact (hNsig p hp hpN).2
    · rintro ⟨hpM, hP⟩
      have hSigp : sig p := ⟨hp, hpM, hP⟩
      have hmul := N.index_mul_card
      rw [← hmul] at hpM
      exact (hp.dvd_mul.mp hpM).resolve_left (hno_div p hp hSigp)

end OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.target_H1
