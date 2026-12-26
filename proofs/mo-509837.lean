import OMAStatements.S_mo_509837

open OMA.S_mo_509837

lemma differential_apply (n g : ℕ) (c : Pair n → ℚ) (b : Basis2 n g) :
    differential n g c b = ∑ p, c p * diag n g p b := by
  simp [differential, Fintype.linearCombination_apply, Finset.sum_apply]

lemma differential_injective (n g : ℕ) (hg : 0 < g) : Function.Injective (differential n g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext p
  have h := congrFun hc (Sum.inr (p, (⟨0, hg⟩, false), (⟨0, hg⟩, true)))
  rw [differential_apply] at h
  simpa [diag, Finset.sum_ite_eq] using h

lemma card_pair (n : ℕ) : Fintype.card (Pair n) * 2 = n * (n - 1) := by
  let e : Pair n ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
      invFun := fun s => ⟨(⟨s.2.val, s.2.isLt.trans s.1.isLt⟩, s.1), s.2.isLt⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  exact Finset.sum_range_id_mul_two n

def incidence (n : ℕ) : (Pair n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  (LinearMap.funLeft ℚ ℚ Sum.inl).comp (differential n 0)

lemma ker_incidence (n : ℕ) : LinearMap.ker (incidence n) = LinearMap.ker (differential n 0) := by
  ext c
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    funext b
    rcases b with i | ⟨q, x, y⟩
    · exact congrFun h i
    · exact x.1.elim0
  · intro h
    simp [incidence, h]

lemma incidence_single (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    ∃ c : Pair n → ℚ, incidence n c = Pi.single i 1 + Pi.single j 1 := by
  have key : ∀ i j : Fin n, i < j → ∃ c : Pair n → ℚ, incidence n c = Pi.single i 1 + Pi.single j 1 := by
    intro i j h
    refine ⟨Pi.single ⟨(i, j), h⟩ 1, ?_⟩
    funext k
    change differential n 0 (Pi.single ⟨(i, j), h⟩ 1) (Sum.inl k) = _
    rw [differential_apply]
    rw [Finset.sum_eq_single (⟨(i, j), h⟩ : Pair n)]
    · simp only [Pi.single_eq_same, one_mul, diag, Pi.add_apply, Pi.single_apply]
      have hne : i ≠ j := ne_of_lt h
      by_cases h1 : k = i
      · subst h1
        simp [hne]
      · by_cases h2 : k = j
        · subst h2
          simp [h1]
        · simp [h1, h2]
    · intro q _ hq
      simp [hq]
    · simp
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · obtain ⟨c, hc⟩ := key j i h
    exact ⟨c, by rw [hc, add_comm]⟩

lemma incidence_surjective (n : ℕ) (hn : 3 ≤ n) : Function.Surjective (incidence n) := by
  have hs : ∀ i : Fin n, Pi.single i (1 : ℚ) ∈ LinearMap.range (incidence n) := by
    intro i
    have : 1 < ((Finset.univ : Finset (Fin n)).erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp this
    have hji := (Finset.mem_erase.mp hj).1
    have hki := (Finset.mem_erase.mp hk).1
    obtain ⟨a, ha⟩ := incidence_single n i j hji.symm
    obtain ⟨b, hb⟩ := incidence_single n i k hki.symm
    obtain ⟨c, hc⟩ := incidence_single n j k hjk
    refine ⟨(1 / 2 : ℚ) • (a + b - c), ?_⟩
    rw [map_smul, map_sub, map_add, ha, hb, hc]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  intro v
  have : v ∈ LinearMap.range (incidence n) := by
    have hv : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hs i))
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_509837.main := by
  constructor
  · intro n g hg
    have hinj := differential_injective n g hg
    refine ⟨hinj, ?_⟩
    have hk : LinearMap.ker (differential n g) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [Module.finrank_prod, hk, finrank_bot, Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_prod]
    ring
  · intro n hn
    have hrn := LinearMap.finrank_range_add_finrank_ker (incidence n)
    rw [LinearMap.range_eq_top.mpr (incidence_surjective n hn), finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, ker_incidence] at hrn
    have h0 : Module.finrank ℚ (Fin n × Fin 0 × Bool → ℚ) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    rw [Module.finrank_prod, h0, zero_add]
    have hc := card_pair n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 : 3 + m - 1 = m + 2 := by omega
    have e2 : 3 + m - 3 = m := by omega
    rw [e1] at hc
    rw [e2]
    nlinarith
