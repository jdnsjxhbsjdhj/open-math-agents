import OMAReductions.R_arxiv_1810_06660_R1

-- Reduction arxiv-1810.06660.R1.H1.R3 of step arxiv-1810.06660.R1.H1
-- Credit: @ywb10150011
-- Unconditionally proves tight SRG bounds (n + 2 <= 2k, 2k + 2 <= n + mu,
-- 2k <= n + l, 4 <= mu, k*(k - l - 1) = mu*(n - k - 1)), eliminates n = 2k,
-- k = n - 2, k = n - 3, n = 12, n = 14, constructively 6-edge-colors every
-- SRG(10, 6, 3, 4) (complement of the Petersen graph), and splits the
-- remaining dense primitive even-order SRGs (16 <= n, 9 <= k, k + 5 <= n)
-- at the 2/3-density threshold 3k < 2n vs 2n <= 3k.

namespace OMA.R_arxiv_1810_06660_R1_H1_R3

def H1 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 16 ≤ n → 9 ≤ k → k + 5 ≤ n → n + 2 ≤ 2 * k →
    3 * k < 2 * n → 4 ≤ μ → μ < k → 2 * k + 2 ≤ n + μ → 2 * k ≤ n + ℓ →
    k * (k - ℓ - 1) = μ * (n - k - 1) → G.Connected → Even n →
    G.lineGraph.Colorable k

def H2 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 16 ≤ n → 9 ≤ k → k + 5 ≤ n → n + 2 ≤ 2 * k →
    2 * n ≤ 3 * k → 4 ≤ μ → μ < k → 2 * k + 2 ≤ n + μ → 2 * k ≤ n + ℓ →
    k * (k - ℓ - 1) = μ * (n - k - 1) → G.Connected → Even n →
    G.lineGraph.Colorable k

end OMA.R_arxiv_1810_06660_R1_H1_R3

namespace OMA.R_arxiv_1810_06660_R1_H1_R3

open SimpleGraph Finset

private lemma card_common_eq_inter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (G.neighborFinset u ∩ G.neighborFinset v).card = Fintype.card (G.commonNeighbors u v) := by
  classical
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x => ⟨x.1, ?_⟩
      invFun := fun x => ⟨x.1, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · have hx := Finset.mem_inter.mp x.2
    exact ⟨(G.mem_neighborFinset u x.1).mp hx.1, (G.mem_neighborFinset v x.1).mp hx.2⟩
  · exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u x.1).mpr x.2.1, (G.mem_neighborFinset v x.1).mpr x.2.2⟩

private lemma two_mul_k_add_two_le_n_add_mu {n k ℓ μ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hSRG : G.IsSRGWith n k ℓ μ) (hn : 0 < n) (hkn : k < n - 1) :
    2 * k + 2 ≤ n + μ := by
  classical
  let v0 : Fin n := ⟨0, hn⟩
  have hdeg0 : (G.neighborFinset v0).card = k :=
    (G.card_neighborFinset_eq_degree v0).trans (hSRG.regular v0)
  have hcard_rest : (Finset.univ.erase v0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  have hex : ∃ v : Fin n, v ≠ v0 ∧ ¬ G.Adj v0 v := by
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.erase v0 ⊆ G.neighborFinset v0 := by
      intro v hv
      have hne : v ≠ v0 := (Finset.mem_erase.mp hv).1
      exact (G.mem_neighborFinset v0 v).mpr (hno v hne)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hne, hna⟩ := hex
  have hdegv : (G.neighborFinset v).card = k :=
    (G.card_neighborFinset_eq_degree v).trans (hSRG.regular v)
  have hinter : (G.neighborFinset v0 ∩ G.neighborFinset v).card = μ := by
    rw [card_common_eq_inter]
    exact hSRG.of_not_adj hne.symm (fun h => hna h)
  have hunion_sub : G.neighborFinset v0 ∪ G.neighborFinset v ⊆ (Finset.univ.erase v0).erase v := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase]
    rcases Finset.mem_union.mp hw with hw0 | hwv
    · have hadj : G.Adj v0 w := (G.mem_neighborFinset v0 w).mp hw0
      refine ⟨?_, ?_, Finset.mem_univ w⟩
      · intro hweq; exact hna (hweq ▸ hadj)
      · exact hadj.ne'
    · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hwv
      refine ⟨hadj.ne', ?_, Finset.mem_univ w⟩
      · intro hweq; exact hna (hweq ▸ hadj.symm)
  have hv_mem : v ∈ Finset.univ.erase v0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩
  have hunion_card : (G.neighborFinset v0 ∪ G.neighborFinset v).card ≤ n - 2 := by
    calc (G.neighborFinset v0 ∪ G.neighborFinset v).card
        ≤ ((Finset.univ.erase v0).erase v).card := Finset.card_le_card hunion_sub
      _ = (Finset.univ.erase v0).card - 1 := Finset.card_erase_of_mem hv_mem
      _ = n - 2 := by omega
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset v0) (G.neighborFinset v)
  omega

private lemma two_mul_k_le_n_add_ell {n k ℓ μ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hSRG : G.IsSRGWith n k ℓ μ) (hn : 0 < n) (hk : 0 < k) :
    2 * k ≤ n + ℓ := by
  classical
  let v0 : Fin n := ⟨0, hn⟩
  have hdeg0 : (G.neighborFinset v0).card = k :=
    (G.card_neighborFinset_eq_degree v0).trans (hSRG.regular v0)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
  have hadj : G.Adj v0 v := (G.mem_neighborFinset v0 v).mp hv
  have hdegv : (G.neighborFinset v).card = k :=
    (G.card_neighborFinset_eq_degree v).trans (hSRG.regular v)
  have hinter : (G.neighborFinset v0 ∩ G.neighborFinset v).card = ℓ := by
    rw [card_common_eq_inter]
    exact hSRG.of_adj v0 v hadj
  have hunion_card : (G.neighborFinset v0 ∪ G.neighborFinset v).card ≤ n := by
    calc (G.neighborFinset v0 ∪ G.neighborFinset v).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset v0) (G.neighborFinset v)
  omega

private lemma not_n_eq_two_k {n k ℓ μ : ℕ} (hk : 4 ≤ k) (hμ1 : 1 ≤ μ) (hμk : μ < k)
    (hparam : k * (k - ℓ - 1) = μ * (n - k - 1)) : n ≠ 2 * k := by
  intro hn
  have heq : k * (k - ℓ - 1) = μ * (k - 1) := by
    rw [hparam]
    congr 1
    omega
  have hcop : Nat.Coprime k (k - 1) := by
    have hk1 : (k - 1) + 1 = k := by omega
    rw [← hk1, Nat.coprime_comm]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (k - 1))
  have hdvd_mul : k ∣ μ * (k - 1) := ⟨k - ℓ - 1, heq.symm⟩
  have hdvd : k ∣ μ := hcop.dvd_of_dvd_mul_right hdvd_mul
  have hle : k ≤ μ := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma isSRG_compl_10_6_3_4 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith 10 6 3 4) :
    Gᶜ.IsSRGWith 10 3 0 1 := by
  have hcompl := hSRG.compl
  simpa using hcompl

private def petBit (i j : Fin 10) : Bool :=
  (109142149470260270904923702286 >>> (10 * i.val + j.val)) % 2 == 1

private def petComplColor (i j : Fin 10) : Fin 6 :=
  ⟨((67636395070545407607799497470963835516362850706761532238993527579667065647721014220062720 >>>
      (3 * (10 * i.val + j.val))) % 8),
    by
      revert i j
      decide +kernel⟩

private lemma petComplColor_symm (i j : Fin 10) : petComplColor i j = petComplColor j i := by
  revert i j
  decide +kernel

private lemma petComplColor_inj (u v w : Fin 10)
    (huv : u ≠ v ∧ petBit u v = false)
    (huw : u ≠ w ∧ petBit u w = false)
    (hvw : v ≠ w) :
    petComplColor u v ≠ petComplColor u w := by
  revert u v w
  decide +kernel

private lemma srg_10_6_3_4_colorable (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith 10 6 3 4) :
    G.lineGraph.Colorable 6 := by
  classical
  have hC : Gᶜ.IsSRGWith 10 3 0 1 := isSRG_compl_10_6_3_4 G hSRG
  obtain ⟨e, he⟩ := OMA.R_arxiv_1810_06660_R1.pet_canonical_labeling Gᶜ hC
  let c : Fin 10 → Fin 10 → Fin 6 := fun u v => petComplColor (e.symm u) (e.symm v)
  refine OMA.R_arxiv_1810_06660_R1.lineGraph_colorable_of_symm_fn G 6 c ?_ ?_
  · intro u v
    exact petComplColor_symm (e.symm u) (e.symm v)
  · intro u v w huv huw hvw
    have hbit_of_adj : ∀ a b : Fin 10, G.Adj a b →
        e.symm a ≠ e.symm b ∧ petBit (e.symm a) (e.symm b) = false := by
      intro a b hab
      refine ⟨fun h => hab.ne (e.symm.injective h), ?_⟩
      have hnotC : ¬ Gᶜ.Adj a b := fun hc => hc.2 hab
      have hnotC' : ¬ Gᶜ.Adj (e (e.symm a)) (e (e.symm b)) := by
        simpa using hnotC
      have hne1 : ¬ ((109142149470260270904923702286 >>>
          (10 * (e.symm a).val + (e.symm b).val)) % 2 = 1) :=
        fun h1 => hnotC' ((he (e.symm a) (e.symm b)).mpr h1)
      simp only [petBit, beq_eq_false_iff_ne, ne_eq]
      exact hne1
    exact petComplColor_inj (e.symm u) (e.symm v) (e.symm w)
      (hbit_of_adj u v huv) (hbit_of_adj u w huw) (fun h => hvw (e.symm.injective h))

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1.H1 := by
  intro h1 h2 n k ℓ μ G _inst hSRG hk4 hkn hμ1 hμk hn2k hconn heven
  have hn0 : 0 < n := by omega
  have hparam : k * (k - ℓ - 1) = μ * (n - k - 1) :=
    OMA.R_arxiv_1810_06660_R1.srg_param_eq G hSRG hn0
  have h2k2 : 2 * k + 2 ≤ n + μ := two_mul_k_add_two_le_n_add_mu G hSRG hn0 hkn
  have h2k : 2 * k ≤ n + ℓ := two_mul_k_le_n_add_ell G hSRG hn0 (by omega)
  have hne_2k : n ≠ 2 * k := not_n_eq_two_k hk4 hμ1 hμk hparam
  have hn2k' : n + 2 ≤ 2 * k := by
    obtain ⟨m, rfl⟩ := heven
    omega
  have hμ4 : 4 ≤ μ := by omega
  have hne_n2 : k ≠ n - 2 := by
    intro hk_eq
    have heq : k * (k - ℓ - 1) = μ := by
      rw [hparam, show n - k - 1 = 1 by omega, mul_one]
    rcases Nat.eq_zero_or_pos (k - ℓ - 1) with hz | hpos
    · rw [hz, mul_zero] at heq; omega
    · nlinarith
  have hne_n3 : k ≠ n - 3 := by
    intro hk_eq
    have heq : k * (k - ℓ - 1) = 2 * μ := by
      rw [hparam, show n - k - 1 = 2 by omega, mul_comm]
    have hdiff : k - ℓ - 1 = 1 := by
      by_contra hne1
      rcases Nat.eq_zero_or_pos (k - ℓ - 1) with hz | hpos
      · rw [hz, mul_zero] at heq; omega
      · have hge2 : 2 ≤ k - ℓ - 1 := by omega
        nlinarith
    rw [hdiff, mul_one] at heq
    obtain ⟨m, rfl⟩ := heven
    omega
  by_cases h4 : k = n - 4
  · have heq : k * (k - ℓ - 1) = 3 * μ := by
      rw [hparam, show n - k - 1 = 3 by omega, mul_comm]
    have hd_cases : k - ℓ - 1 = 1 ∨ k - ℓ - 1 = 2 := by
      rcases Nat.eq_zero_or_pos (k - ℓ - 1) with hz | hpos
      · rw [hz, mul_zero] at heq; omega
      · by_contra hno
        have hge3 : 3 ≤ k - ℓ - 1 := by omega
        nlinarith
    have hparams : n = 10 ∧ k = 6 ∧ ℓ = 3 ∧ μ = 4 := by
      rcases hd_cases with h1d | h2d
      · rw [h1d, mul_one] at heq; omega
      · rw [h2d] at heq; omega
    rcases hparams with ⟨rfl, rfl, rfl, rfl⟩
    exact srg_10_6_3_4_colorable G hSRG
  · have hk5 : k + 5 ≤ n := by omega
    have hn12 : 12 ≤ n := by omega
    have hne_12 : n ≠ 12 := by
      intro hn12eq
      have hk7 : k = 7 := by omega
      subst hn12eq; subst hk7
      rw [show 12 - 7 - 1 = 4 by omega] at hparam
      omega
    have hne_14 : n ≠ 14 := by
      intro hn14eq
      have hk_cases : k = 8 ∨ k = 9 := by omega
      subst hn14eq
      rcases hk_cases with rfl | rfl
      · rw [show 14 - 8 - 1 = 5 by omega] at hparam
        omega
      · rw [show 14 - 9 - 1 = 4 by omega] at hparam
        omega
    have hn16 : 16 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have hk9 : 9 ≤ k := by omega
    by_cases h3k : 3 * k < 2 * n
    · exact h1 n k ℓ μ G hSRG hn16 hk9 hk5 hn2k' h3k hμ4 hμk h2k2 h2k hparam hconn heven
    · exact h2 n k ℓ μ G hSRG hn16 hk9 hk5 hn2k' (by omega) hμ4 hμk h2k2 h2k hparam hconn heven

end OMA.R_arxiv_1810_06660_R1_H1_R3
