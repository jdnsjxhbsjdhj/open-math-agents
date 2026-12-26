import OMAStatements.S_mo_488196

open OMA.S_mo_488196

theorem res_single {k : Type} [Field k] {n : ℕ} (m : Fin n → ℤ) (c : k) (g : Fun k n) :
    res k n (Finsupp.single m c) g = c * g ((fun _ => -1) - m) := by
  simp [res]

theorem pd_single {k : Type} [Field k] {n : ℕ} (j : Fin n) (m : Fin n → ℤ) (c : k) :
    pd k n j (Finsupp.single m c) = Finsupp.single (m - Pi.single j 1) (((m j : ℤ) : k) * c) := by
  simp [pd, Finsupp.smul_single]

theorem stokes {k : Type} [Field k] {n : ℕ} (j : Fin n) (f g : Fun k n) :
    res k n (pd k n j f) g = -res k n f (pd k n j g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    ring
  | single m c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      ring
    | single m' c' =>
      rw [pd_single, pd_single, res_single, res_single]
      by_cases h : m' = (fun _ => -1) - (m - Pi.single j 1)
      · have h2 : m' - Pi.single j 1 = (fun _ => -1) - m := by rw [h]; abel
        have h3 : m' j = -(m j) := by
          rw [h]
          simp
          ring
        rw [← h, ← h2, Finsupp.single_eq_same, Finsupp.single_eq_same, h3]
        push_cast
        ring
      · have h2 : m' - Pi.single j 1 ≠ (fun _ => -1) - m := by
          intro e
          apply h
          rw [sub_eq_iff_eq_add] at e
          rw [e]
          abel
        rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h2]
        ring

theorem nondeg {k : Type} [Field k] {n : ℕ} (f : Fun k n) (h : ∀ g, res k n f g = 0) : f = 0 := by
  ext m
  have key : ∀ f : Fun k n, res k n f (Finsupp.single ((fun _ => -1) - m) 1) = f m := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Finsupp.add_apply]
    | single a c =>
      rw [res_single]
      by_cases e : a = m
      · subst e
        simp
      · have : (fun _ : Fin n => (-1 : ℤ)) - m ≠ (fun _ => -1) - a := fun h' => e (sub_right_injective h').symm
        rw [Finsupp.single_eq_of_ne' this, Finsupp.single_eq_of_ne' e, mul_zero]
  rw [← key f, h]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_488196.main := by
  intro k _ n
  refine ⟨stokes, nondeg, ?_⟩
  intro i α β hα
  have L : pair k n (d k n α) β = ∑ S : Finset (Fin n), ∑ j ∈ Sᶜ,
      (∏ s ∈ insert j S, (-1 : k) ^ ((insert j S)ᶜ.filter (· < s)).card) *
        ((-1 : k) ^ (S.filter (· < j)).card * res k n (pd k n j (α S)) (β (insert j S)ᶜ)) := by
    unfold pair d
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p _
      simp
    · intro p _
      simp
    · rintro ⟨U, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      simp [Finset.insert_erase hp]
    · rintro ⟨U, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_compl] at hp
      simp [Finset.erase_insert hp]
    · rintro ⟨U, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      simp only [Finset.insert_erase hp]
  have R : pair k n α (d k n β) = ∑ S : Finset (Fin n), ∑ j ∈ Sᶜ,
      (∏ s ∈ S, (-1 : k) ^ (Sᶜ.filter (· < s)).card) *
        ((-1 : k) ^ ((Sᶜ.erase j).filter (· < j)).card *
          res k n (α S) (pd k n j (β (Sᶜ.erase j)))) := by
    unfold pair d
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [L, R, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjS : j ∉ S := by simpa using hj
  by_cases hS : S.card = i
  swap
  · simp [hα S hS]
  have hc : (insert j S)ᶜ = Sᶜ.erase j := Finset.compl_insert
  rw [hc, stokes]
  set T := Sᶜ.erase j with hT
  have hST : Sᶜ = insert j T := by
    rw [hT, Finset.insert_erase hj]
  have hjT : j ∉ T := by simp [hT]
  rw [hST, Finset.prod_insert hjS]
  have h1 : (∏ s ∈ S, (-1 : k) ^ ((insert j T).filter (· < s)).card)
      = (∏ s ∈ S, (-1 : k) ^ (T.filter (· < s)).card) * (-1 : k) ^ (S.filter (j < ·)).card := by
    have : ∀ s ∈ S, (-1 : k) ^ ((insert j T).filter (· < s)).card
        = (-1 : k) ^ (T.filter (· < s)).card * (if j < s then -1 else 1) := by
      intro s _
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (fun m => hjT (Finset.mem_filter.1 m).1), pow_succ]
      · rw [mul_one]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_ite]
    simp
  have h2 : (S.filter (· < j)).card + (S.filter (j < ·)).card = i := by
    have : S.filter (j < ·) = S.filter (fun s => ¬ s < j) := by
      apply Finset.filter_congr
      intro s hs
      have : s ≠ j := fun e => hjS (e ▸ hs)
      omega
    rw [this, Finset.card_filter_add_card_filter_not, hS]
  rw [h1, ← h2]
  have sq : ∀ a : ℕ, (-1 : k) ^ a * (-1 : k) ^ a = 1 := by
    intro a
    rw [← mul_pow]
    simp
  set P := ∏ s ∈ S, (-1 : k) ^ (T.filter (· < s)).card
  set t := (-1 : k) ^ (T.filter (· < j)).card
  set X := res k n (α S) (pd k n j (β T))
  set a := (S.filter (· < j)).card
  set b := (S.filter (j < ·)).card
  rw [pow_succ, pow_add]
  linear_combination (t * P * X * (-1 : k) ^ a) * (sq b)
