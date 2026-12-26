import OMAStatements.S_mo_315133

open OMA.S_mo_315133

private lemma divChain_all_gt_one : ∀ ks : List ℕ, isDivChain ks → ∀ x ∈ ks, 1 < x
  | [], _, _, h => by simp at h
  | [k], hk, x, hx => by simp at hx; subst hx; exact hk
  | k1 :: k2 :: rest, ⟨h1, _, hrest⟩, x, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h1
    · exact divChain_all_gt_one (k2 :: rest) hrest x hx

private lemma divChain_head_dvd : ∀ ks : List ℕ, isDivChain ks → ∀ h : ks ≠ [], ∀ x ∈ ks, ks.head h ∣ x
  | [], _, h, _, _ => absurd rfl h
  | [k], _, _, x, hx => by simp at hx; subst hx; exact dvd_refl _
  | k1 :: k2 :: rest, ⟨_, h12, hrest⟩, _, x, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact dvd_refl _
    · exact dvd_trans h12 (divChain_head_dvd (k2 :: rest) hrest (List.cons_ne_nil _ _) x hx)

private lemma pow_le_prod_of_gt_one : ∀ ks : List ℕ, (∀ x ∈ ks, 1 < x) → 2 ^ ks.length ≤ ks.prod
  | [], _ => by simp
  | k :: rest, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h k (by simp)) (pow_le_prod_of_gt_one rest (fun x hx => h x (by simp [hx])))

private lemma pow_dvd_prod_of_dvd : ∀ ks : List ℕ, ∀ p : ℕ, (∀ x ∈ ks, p ∣ x) → p ^ ks.length ∣ ks.prod
  | [], _, _ => by simp
  | k :: rest, p, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact mul_dvd_mul (h k (by simp)) (pow_dvd_prod_of_dvd rest p (fun x hx => h x (by simp [hx])))

private lemma prefProd_inj : ∀ ks1 ks2 : List ℕ,
    (∀ x ∈ ks1, 0 < x) → (∀ x ∈ ks2, 0 < x) → prefProd ks1 = prefProd ks2 → ks1 = ks2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [prefProd] at h
  | _ :: _, [], _, _, h => by simp [prefProd] at h
  | k1 :: r1, k2 :: r2, h1, h2, h => by
    simp only [prefProd, List.cons.injEq] at h
    rcases h with ⟨rfl, hmap⟩
    have hpre : prefProd r1 = prefProd r2 :=
      List.map_injective_iff.mpr (fun _ _ hab => Nat.eq_of_mul_eq_mul_left (h1 k1 (by simp)) hab) hmap
    rw [prefProd_inj r1 r2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) hpre]

theorem OMA.solution : type_of% @OMA.S_mo_315133.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ks hks
    have hgt := divChain_all_gt_one ks hks
    exact ⟨pow_le_prod_of_gt_one ks hgt, hgt, fun p hp => pow_dvd_prod_of_dvd ks p hp⟩
  · intro ks1 ks2 h1 h2 hpre
    exact prefProd_inj ks1 ks2
      (fun x hx => Nat.lt_trans Nat.zero_lt_one (divChain_all_gt_one ks1 h1 x hx))
      (fun x hx => Nat.lt_trans Nat.zero_lt_one (divChain_all_gt_one ks2 h2 x hx))
      hpre
  · intro cA cB
    simp [bdConnSumChi, connSumChi]
  · intro b0 b1 b2; ring
  · intro ks p hks hp
    have hdvd : ∀ x ∈ ks, p ∣ x := by
      intro x hx
      have hne : ks ≠ [] := by rintro rfl; simp at hx
      exact dvd_trans (hp hne) (divChain_head_dvd ks hks hne x hx)
    have h1 := pow_dvd_prod_of_dvd ks p hdvd
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd h1 2
