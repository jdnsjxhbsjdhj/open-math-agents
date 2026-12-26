import OMAStatements.S_mo_301338

open OMA.S_mo_301338

theorem phase_aux {n : ℕ} (i : Fin (n + 2)) (D : Set ({j : Fin (n + 2) // j ≠ i} → List Bool))
    (hD : IsDense D) (b : Bool) (L : ℕ) (x : Fin (n + 2) → ℕ → Bool) :
    ∃ (q : ℕ) (y : Fin (n + 2) → ℕ → Bool), L ≤ q ∧ (∀ j k, k < L → y j k = x j k) ∧
      (∀ k, L ≤ k → k < q → y i k = false) ∧ y i q = true ∧ (∀ j, j ≠ i → y j q = b) ∧
      ∃ t ∈ D, ∀ j, (t j).length ≤ q ∧ ∀ k (h : k < (t j).length), (t j)[k] = y j.1 k := by
  classical
  obtain ⟨t, ht, hst⟩ := hD (fun j => (List.range L).map (x j.1))
  have hlen : ∀ j, L ≤ (t j).length := fun j => by simpa using (hst j).length_le
  let q := L + ∑ j, (t j).length
  have hq : ∀ j, (t j).length ≤ q := fun j =>
    (Finset.single_le_sum (f := fun j => (t j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  refine ⟨q, fun j k => if h : j = i then (if k < L then x j k else decide (q ≤ k)) else
    (if h' : k < (t ⟨j, h⟩).length then (t ⟨j, h⟩)[k] else b), Nat.le_add_right _ _, ?_, ?_, ?_, ?_,
    t, ht, fun j => ⟨hq j, fun k hk => ?_⟩⟩
  · intro j k hk
    by_cases h : j = i
    · simp [h, hk]
    · have h' : k < (t ⟨j, h⟩).length := hk.trans_le (hlen _)
      simp only [h, h', dif_pos, dif_neg, not_false_eq_true]
      have := (hst ⟨j, h⟩).getElem (i := k) (by simpa using hk)
      rw [← this]
      simp
  · intro k h1 h2
    simp [not_lt.2 h1, h2]
  · have : ¬ q < L := not_lt.2 (Nat.le_add_right _ _)
    simp [this]
  · intro j h
    have : ¬ q < (t ⟨j, h⟩).length := not_lt.2 (hq _)
    simp [h, this]
  · simp [j.2, hk]

theorem next_eq (x : ℕ → Bool) (a q : ℕ) (h1 : a ≤ q) (h2 : ∀ k, a ≤ k → k < q → x k = false)
    (h3 : x q = true) : nextOne x a = q := by
  refine le_antisymm (Nat.sInf_le ⟨h1, h3⟩) ?_
  refine le_csInf ⟨q, h1, h3⟩ ?_
  rintro k ⟨h4, h5⟩
  by_contra h
  rw [h2 k h4 (not_le.1 h)] at h5
  exact absurd h5 (by decide)

theorem next_ne (n p : ℕ) : Fin.ofNat (n + 2) (p + 1) ≠ Fin.ofNat (n + 2) p := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [Fin.ofNat] at h1
  have h2 : (p + 1) % (n + 2) = p % (n + 2) := h1
  have h3 : (p + 1) ≡ p + 0 [MOD (n + 2)] := h2
  have h4 := Nat.ModEq.add_left_cancel' p h3
  have h5 : 1 % (n + 2) = 0 % (n + 2) := h4
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h5
  exact absurd h5 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_301338.main := by
  intro n D hD z
  have step : ∀ (p : ℕ) (s : ℕ × (Fin (n + 2) → ℕ → Bool)), ∃ s' : ℕ × (Fin (n + 2) → ℕ → Bool),
      ∃ q, s'.1 = q + 1 ∧ s.1 ≤ q ∧ (∀ j k, k < s.1 → s'.2 j k = s.2 j k) ∧
      (∀ k, s.1 ≤ k → k < q → s'.2 (Fin.ofNat (n + 2) p) k = false) ∧
      s'.2 (Fin.ofNat (n + 2) p) q = true ∧ s'.2 (Fin.ofNat (n + 2) (p + 1)) q = z p ∧
      ∃ t ∈ D (p / (n + 2)) (Fin.ofNat (n + 2) p), ∀ j, (t j).length ≤ q ∧
        ∀ k (h : k < (t j).length), (t j)[k] = s'.2 j.1 k := by
    intro p s
    obtain ⟨q, y, h1, h2, h3, h4, h5, h6⟩ := phase_aux (Fin.ofNat (n + 2) p) _
      (hD (p / (n + 2)) (Fin.ofNat (n + 2) p)) (z p) s.1 s.2
    exact ⟨(q + 1, y), q, rfl, h1, h2, h3, h4, h5 _ (next_ne n p), h6⟩
  choose F q hF1 hF2 hF3 hF4 hF5 hF6 hF7 using step
  obtain ⟨S, S0, Ss⟩ : ∃ S : ℕ → ℕ × (Fin (n + 2) → ℕ → Bool), (S 0).1 = 0 ∧
      ∀ p, S (p + 1) = F p (S p) :=
    ⟨fun p => Nat.rec (0, fun _ _ => false) (fun p s => F p s) p, rfl, fun _ => rfl⟩
  have hL : ∀ p, (S (p + 1)).1 = q p (S p) + 1 := fun p => by rw [Ss, hF1]
  have hlt : ∀ p, (S p).1 < (S (p + 1)).1 := fun p => by
    rw [hL]; exact Nat.lt_succ_of_le (hF2 p (S p))
  have hge : ∀ p, p ≤ (S p).1 := by
    intro p
    induction p with
    | zero => exact Nat.zero_le _
    | succ p ih => exact Nat.succ_le_of_lt (ih.trans_lt (hlt p))
  have hmono : Monotone fun p => (S p).1 := monotone_nat_of_le_succ fun p => (hlt p).le
  have hagree : ∀ p r, p ≤ r → ∀ j k, k < (S p).1 → (S r).2 j k = (S p).2 j k := by
    intro p r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ r hr ih =>
      intro j k hk
      rw [Ss, hF3 r (S r) j k (hk.trans_le (hmono hr))]
      exact ih j k hk
  let x : Fin (n + 2) → ℕ → Bool := fun j k => (S (k + 1)).2 j k
  have hx : ∀ p j k, k < (S p).1 → x j k = (S p).2 j k := by
    intro p j k hk
    have h1 : k < (S (k + 1)).1 := hge (k + 1)
    rcases le_total p (k + 1) with h | h
    · exact hagree p (k + 1) h j k hk
    · exact (hagree (k + 1) p h j k h1).symm
  have hx' : ∀ p j k, k ≤ q p (S p) → x j k = (F p (S p)).2 j k := by
    intro p j k hk
    rw [← Ss]
    exact hx (p + 1) j k (by rw [hL]; omega)
  have hnext : ∀ p, nextOne (x (Fin.ofNat (n + 2) p)) (S p).1 = q p (S p) := by
    intro p
    refine next_eq _ _ _ (hF2 p (S p)) (fun k h1 h2 => ?_) ?_
    · rw [hx' p _ k h2.le]; exact hF4 p (S p) k h1 h2
    · rw [hx' p _ _ le_rfl]; exact hF5 p (S p)
  have hstart : ∀ p, start x p = (S p).1 := by
    intro p
    induction p with
    | zero => rw [S0]; rfl
    | succ p ih => rw [start, ih, hnext, hL]
  refine ⟨x, fun e i => ?_, ?_⟩
  · have key : ∀ (p e : ℕ) (i : Fin (n + 2)), p / (n + 2) = e → Fin.ofNat (n + 2) p = i →
        Meets (fun j : {j : Fin (n + 2) // j ≠ i} => x j.1) (D e i) := by
      rintro p _ _ rfl rfl
      obtain ⟨t, ht, h⟩ := hF7 p (S p)
      refine ⟨t, ht, fun j k hk => ?_⟩
      rw [(h j).2 k hk]
      exact (hx' p j.1 k (hk.le.trans (h j).1)).symm
    refine key (i.1 + (n + 2) * e) e i ?_ ?_
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
    · apply Fin.ext
      show (i.1 + (n + 2) * e) % (n + 2) = i.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  · funext p
    rw [decode, hstart, hnext, hx' p _ _ le_rfl]
    exact hF6 p (S p)
