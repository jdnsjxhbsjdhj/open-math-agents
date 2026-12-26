import OMAStatements.S_mo_251801

open OMA.S_mo_251801

theorem OMA.solution : type_of% @OMA.S_mo_251801.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k Obj _ Etale P1 H₀ H₁ H₂ _ _ _ _ _ _ pull₀ pull₁ pull₂
    refine ⟨?_, ?_, ?_⟩
    · intro conn c₀ hn span hc₀ c hc
      choose a ha using fun X => span X (c X)
      have edge {X Y : Obj} (f : Etale X Y) : a X = a Y := by
        apply smul_left_injective k (hn X)
        calc
          a X • c₀ X = c X := (ha X).symm
          _ = pull₀ f (c Y) := (hc f).symm
          _ = a Y • c₀ X := by rw [ha Y, map_smul, hc₀ f]
      have zig {X Y : Obj} (h : EtaleConn Etale X Y) : a X = a Y := by
        induction h with
        | refl => rfl
        | fwd f => exact edge f
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      refine ⟨a P1, fun X => (ha X).trans ?_, ?_⟩
      · rw [zig (conn X)]
      · intro b hb
        apply smul_left_injective k (hn P1)
        exact (hb P1).symm.trans (ha P1)
    · intro hsub opens c hc X
      obtain ⟨U, j, g, hj⟩ := opens X
      apply hj
      rw [map_zero, hc j, ← hc g, hsub.elim (c P1) 0, map_zero]
    · intro c₁ hc₁ c hc
      constructor
      · intro X Y f a b ha hb hn
        apply smul_left_injective k hn
        calc
          a • c₁ X = c X := ha.symm
          _ = pull₂ f (c Y) := (hc f).symm
          _ = b • c₁ X := by rw [hb, map_smul, hc₁ f]
      · intro E f d hd hf
        by_contra hn
        apply hd
        apply smul_left_injective k hn
        change d • c E = (1 : k) • c E
        rw [one_smul, ← hf, hc f]
  · intro k _ _
    constructor
    · ext p
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      change p.derivative = 0 ↔ ∃ a : k, Polynomial.C a = p
      constructor
      · intro h
        exact ⟨p.coeff 0, (Polynomial.eq_C_of_derivative_eq_zero h).symm⟩
      · rintro ⟨a, rfl⟩
        exact Polynomial.derivative_C
    · intro p
      refine ⟨∑ n ∈ p.support, Polynomial.monomial (n + 1) (p.coeff n / (n + 1 : ℕ)), ?_⟩
      change Polynomial.derivative _ = p
      rw [Polynomial.derivative_sum]
      calc
        _ = p.sum (fun n a => Polynomial.monomial n a) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Polynomial.derivative_monomial_succ]
          push_cast
          rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
        _ = p := Polynomial.sum_monomial_eq p
  · intro H _ c c₁ hadd hsingle s
    induction s with
    | nil =>
      have h := hadd [] []
      simpa using (add_left_cancel (show c [] + c [] = c [] + 0 by simpa using h.symm))
    | cons d s ih =>
      simpa [hsingle, ih] using hadd [d] s
  · intro k _
    refine ⟨fun d => if d = 0 then 0 else 1, by simp, by simp, ?_, ?_⟩
    · rintro d₁ d₂ rfl
      rfl
    · rintro ⟨a, ha⟩
      have h : (0 : k) = 1 := by simpa using (ha 0).trans (ha 1).symm
      exact zero_ne_one h
