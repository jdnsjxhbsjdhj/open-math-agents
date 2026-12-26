import OMAStatements.S_mo_143604

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_143604.main := by
  intro G H f hf
  have natd : ∀ (n : ℕ) (i : Fin (n + 2)) (y : G.obj (Opposite.op (SimplexCategory.mk (n + 1)))),
      f.app _ (G.δ i y) = H.δ i (f.app _ y) := by
    intro n i y
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) y
  have nats : ∀ (n : ℕ) (i : Fin (n + 1)) (y : G.obj (Opposite.op (SimplexCategory.mk n))),
      f.app _ (G.σ i y) = H.σ i (f.app _ y) := by
    intro n i y
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ i).op) y
  have self : ∀ (n : ℕ) (i : Fin (n + 1)) (y : G.obj (Opposite.op (SimplexCategory.mk n))),
      G.δ i.castSucc (G.σ i y) = y := by
    intro n i y
    exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := i)) y
  have succ : ∀ (n : ℕ) (i : Fin (n + 1)) (y : G.obj (Opposite.op (SimplexCategory.mk n))),
      G.δ i.succ (G.σ i y) = y := by
    intro n i y
    exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := i)) y
  refine ⟨?_, ?_⟩
  · intro k i _ x b hx
    obtain ⟨z, hz⟩ := hf _ b
    have hw : f.app _ (x * (G.δ i z)⁻¹) = 1 := by
      rw [map_mul, map_inv, natd 0, hz, hx, mul_inv_cancel]
    refine ⟨G.σ 0 (x * (G.δ i z)⁻¹) * z, ?_, ?_⟩
    · rw [map_mul, nats 0, hw, map_one, one_mul, hz]
    · have h : G.δ i (G.σ 0 (x * (G.δ i z)⁻¹)) = x * (G.δ i z)⁻¹ := by
        fin_cases i
        · exact self 0 0 _
        · exact succ 0 0 _
      rw [map_mul, h, inv_mul_cancel_right]
  · intro m k x b hx hc
    have kernelFill : ∀ (x : Fin (m + 3) → G.obj (Opposite.op (SimplexCategory.mk (m + 1)))),
        (∀ i, i ≠ k → f.app _ (x i) = 1) →
        (∀ i j : Fin (m + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
          G.δ i (x j.succ) = G.δ j (x i.castSucc)) →
        ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
          f.app _ y = 1 ∧ ∀ i, i ≠ k → G.δ i y = x i := by
      intro x hx hc
      have asc : ∀ t : ℕ, t ≤ k.val →
          ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
            f.app _ y = 1 ∧ ∀ i : Fin (m + 3), i.val < t → G.δ i y = x i := by
        intro t
        induction t with
        | zero => exact fun _ => ⟨1, map_one _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ t ih =>
          intro ht
          obtain ⟨y, hy, hd⟩ := ih (by omega)
          have hk := k.isLt
          let a : Fin (m + 2) := ⟨t, by omega⟩
          let w := (G.δ a.castSucc y)⁻¹ * x a.castSucc
          have hak : a.castSucc ≠ k := by
            intro h
            have := congrArg Fin.val h
            simp [a] at this
            omega
          have hw : f.app _ w = 1 := by
            simp only [w]
            rw [map_mul, map_inv, natd (m + 1), hy, map_one, inv_one, one_mul, hx _ hak]
          refine ⟨y * G.σ a w, ?_, ?_⟩
          · rw [map_mul, nats (m + 1), hw, map_one, hy, one_mul]
          · intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · let j : Fin (m + 2) := ⟨i.val, by omega⟩
              let s : Fin (m + 1) := ⟨t - 1, by omega⟩
              have hij : i = j.castSucc := Fin.ext rfl
              have has : a = s.succ := Fin.ext (by simp [a, s]; omega)
              have hjs : j ≤ s.castSucc := by
                change i.val ≤ t - 1
                omega
              have hja : j ≤ a := by
                change i.val ≤ t
                omega
              have hjk : j.castSucc ≠ k := by
                intro e
                have := congrArg Fin.val e
                simp [j] at this
                omega
              have ds : G.δ j.castSucc (G.σ a w) = G.σ s (G.δ j w) := by
                rw [has]
                exact ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hjs) w
              have dd : G.δ j (G.δ a.castSucc y) = G.δ j (x a.castSucc) := by
                let j' : Fin (m + 2) := j
                let p : Fin (m + 2) := ⟨t - 1, by omega⟩
                have hjp : j' ≤ p := by
                  change i.val ≤ t - 1
                  omega
                have hp : p.succ = a.castSucc := Fin.ext (by simp [p, a]; omega)
                have c1 : G.δ j' (G.δ p.succ y) = G.δ p (G.δ j'.castSucc y) :=
                  ConcreteCategory.congr_hom (G.δ_comp_δ hjp) y
                have c2 := hc j' p hjp hjk (by rw [hp]; exact hak)
                rw [hp] at c1 c2
                rw [c1, c2]
                exact congrArg _ (hd _ h)
              have hdw : G.δ j w = 1 := by
                simp only [w]
                rw [map_mul, map_inv, dd, inv_mul_cancel]
              rw [map_mul, hij, ds, hdw, map_one, mul_one]
              exact hij ▸ hd i h
            · have hia : i = a.castSucc := Fin.ext h
              rw [map_mul, hia, self (m + 1)]
              simp only [w]
              rw [mul_inv_cancel_left]
      obtain ⟨y0, hy0, hd0⟩ := asc k.val le_rfl
      have desc : ∀ t : ℕ, t + k.val ≤ m + 2 →
          ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
            f.app _ y = 1 ∧ (∀ i : Fin (m + 3), i.val < k.val → G.δ i y = x i) ∧
            (∀ i : Fin (m + 3), m + 3 ≤ i.val + t → G.δ i y = x i) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨y0, hy0, hd0, fun i hi => ?_⟩
          have := i.isLt
          omega
        | succ t ih =>
          intro ht
          obtain ⟨y, hy, hlo, hhi⟩ := ih (by omega)
          let q : Fin (m + 3) := ⟨m + 2 - t, by omega⟩
          have hq : q.val = m + 2 - t := rfl
          let a : Fin (m + 2) := ⟨m + 1 - t, by omega⟩
          have ha : a.val = m + 1 - t := rfl
          have haq : a.succ = q := Fin.ext (by simp [a, q]; omega)
          have hqk : q ≠ k := by
            intro e
            have := congrArg Fin.val e
            omega
          let w := (G.δ q y)⁻¹ * x q
          have hw : f.app _ w = 1 := by
            simp only [w]
            rw [map_mul, map_inv, natd (m + 1), hy, map_one, inv_one, one_mul, hx _ hqk]
          have keep : ∀ i : Fin (m + 3), (i.val < k.val ∨ q.val < i.val) → G.δ i y = x i →
              G.δ i (y * G.σ a w) = x i := by
            intro i hi hiy
            have hil := i.isLt
            rcases hi with hi | hi
            · let j : Fin (m + 2) := ⟨i.val, by omega⟩
              let s : Fin (m + 1) := ⟨m - t, by omega⟩
              have hs : s.val = m - t := rfl
              let p : Fin (m + 2) := a
              have hij : i = j.castSucc := Fin.ext rfl
              have has : a = s.succ := Fin.ext (by simp [a, s]; omega)
              have hjs : j ≤ s.castSucc := by
                change i.val ≤ m - t
                omega
              have hjp : j ≤ p := by
                change i.val ≤ m + 1 - t
                omega
              have hjk : j.castSucc ≠ k := by
                intro e
                have := congrArg Fin.val e
                simp [j] at this
                omega
              have ds : G.δ j.castSucc (G.σ a w) = G.σ s (G.δ j w) := by
                rw [has]
                exact ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hjs) w
              have c1 : G.δ j (G.δ p.succ y) = G.δ p (G.δ j.castSucc y) :=
                ConcreteCategory.congr_hom (G.δ_comp_δ hjp) y
              have hp : p.succ = q := haq
              have c2 := hc j p hjp hjk (by rw [hp]; exact hqk)
              rw [hp] at c1 c2
              have dd : G.δ j (G.δ q y) = G.δ j (x q) := by
                rw [c1, c2, ← hij, hiy]
              have hdw : G.δ j w = 1 := by
                simp only [w]
                rw [map_mul, map_inv, dd, inv_mul_cancel]
              rw [map_mul, hiy]
              rw [hij, ds, hdw, map_one, mul_one]
            · have hi0 : i ≠ 0 := by
                intro e
                rw [e] at hi
                exact Nat.not_lt_zero _ hi
              let j : Fin (m + 2) := i.pred hi0
              have hij : i = j.succ := (Fin.succ_pred i hi0).symm
              have hjv : j.val + 1 = i.val := by
                have := congrArg Fin.val hij
                simp at this
                omega
              let s : Fin (m + 1) := ⟨m + 1 - t, by omega⟩
              have hs : s.val = m + 1 - t := rfl
              have has : a = s.castSucc := Fin.ext rfl
              have hsj : s.castSucc < j := by
                change m + 1 - t < j.val
                omega
              have haj : a ≤ j := by
                change m + 1 - t ≤ j.val
                omega
              have ds : G.δ j.succ (G.σ a w) = G.σ s (G.δ j w) := by
                rw [has]
                exact ConcreteCategory.congr_hom (G.δ_comp_σ_of_gt hsj) w
              have c1 : G.δ a (G.δ j.succ y) = G.δ j (G.δ a.castSucc y) :=
                ConcreteCategory.congr_hom (G.δ_comp_δ haj) y
              have dd : G.δ j (G.δ q y) = G.δ j (x q) := by
                have hjl := j.isLt
                let u : Fin (m + 2) := ⟨m + 2 - t, by omega⟩
                have huj : u ≤ j := by
                  change m + 2 - t ≤ j.val
                  omega
                have huq : u.castSucc = q := Fin.ext rfl
                have e1 : G.δ u (G.δ j.succ y) = G.δ j (G.δ u.castSucc y) :=
                  ConcreteCategory.congr_hom (G.δ_comp_δ huj) y
                have e2 := hc u j huj (by rw [huq]; exact hqk) (by
                  rw [← hij]
                  intro e
                  have := congrArg Fin.val e
                  omega)
                rw [huq] at e1 e2
                rw [← e1, ← hij, hiy, hij, e2]
              have hdw : G.δ j w = 1 := by
                simp only [w]
                rw [map_mul, map_inv, dd, inv_mul_cancel]
              rw [map_mul, hiy]
              rw [hij, ds, hdw, map_one, mul_one]
          refine ⟨y * G.σ a w, ?_, ?_, ?_⟩
          · rw [map_mul, nats (m + 1), hw, map_one, hy, one_mul]
          · exact fun i hi => keep i (Or.inl hi) (hlo i hi)
          · intro i hi
            by_cases h : i = q
            · rw [map_mul, h, ← haq, succ (m + 1)]
              simp only [w, haq]
              rw [mul_inv_cancel_left]
            · have : i.val ≠ m + 2 - t := fun e => h (Fin.ext e)
              have h1 : m + 3 ≤ i.val + t := by omega
              exact keep i (Or.inr (by omega)) (hhi i h1)
      obtain ⟨y, hy, hlo, hhi⟩ := desc (m + 2 - k.val) (by have := k.isLt; omega)
      refine ⟨y, hy, fun i hi => ?_⟩
      rcases lt_trichotomy i.val k.val with h | h | h
      · exact hlo i h
      · exact absurd (Fin.ext h) hi
      · exact hhi i (by have := k.isLt; omega)
    obtain ⟨z, hz⟩ := hf _ b
    obtain ⟨y, hy, hd⟩ := kernelFill (fun i => x i * (G.δ i z)⁻¹) (by
      intro i hi
      rw [map_mul, map_inv, natd (m + 1), hz, hx i hi, mul_inv_cancel]) (by
      intro i j hij hi hj
      have c : G.δ i (G.δ j.succ z) = G.δ j (G.δ i.castSucc z) :=
        ConcreteCategory.congr_hom (G.δ_comp_δ hij) z
      simp only [map_mul, map_inv]
      rw [hc i j hij hi hj, c])
    refine ⟨y * z, by rw [map_mul, hy, one_mul, hz], fun i hi => ?_⟩
    rw [map_mul, hd i hi, inv_mul_cancel_right]
