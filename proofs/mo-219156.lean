import OMAStatements.S_mo_219156

/-!
# A normal projective rational surface with non-trivial Brauer group: the cubic x y z = w^3

The minimal resolution is the plane blown up in six points, with Picard lattice Z^7 and the
intersection form diag(1,-1,...,-1).  The exceptional curves form three chains of type A_2.

Source: https://mathoverflow.net/questions/219156
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_219156.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z w ⟨h1, h2, h3, h4⟩ _
    have hw : w = 0 := by
      have : w ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    refine ⟨hw, ?_⟩
    rcases mul_eq_zero.mp h1 with hy | hz
    · rcases mul_eq_zero.mp h2 with hx | hz
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl ⟨hy, hz⟩
    · rcases mul_eq_zero.mp h3 with hx | hy
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exact Or.inl ⟨hy, hz⟩
  · intro s t; ring
  · intro x y w h hw
    rw [mul_one] at h
    have hxy : x * y ≠ 0 := by rw [h]; exact pow_ne_zero _ hw
    have hx : x ≠ 0 := left_ne_zero_of_mul hxy
    have hy : y ≠ 0 := right_ne_zero_of_mul hxy
    refine ⟨(x / w, y / w), ⟨?_, ?_, ?_⟩, ?_⟩
    · field_simp
      linear_combination -h
    · field_simp
      linear_combination -h
    · field_simp
      linear_combination -h
    · rintro ⟨s, t⟩ ⟨e1, e2, e3⟩
      simp only at e1 e2 e3
      have hs : x = s * w := by rw [e1, e3]; ring
      have ht : y = t * w := by rw [e2, e3]; ring
      rw [Prod.mk.injEq, hs, ht]
      exact ⟨by field_simp, by field_simp⟩
  · intro B C
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [B, C]
    · intro i
      fin_cases i <;> simp [B, C]
    let r : (Fin 7 → ℤ) →+ (Fin 6 → ℤ) := AddMonoidHom.mk' (fun D i => B D (C i))
      (fun D E => by
        funext i
        simp only [B, Pi.add_apply]
        ring)
    let chi : (Fin 6 → ℤ) →+ ZMod 3 := AddMonoidHom.mk'
      (fun f => ((f 4 - f 5 + f 0 + 2 * f 1 - f 2 - 2 * f 3 : ℤ) : ZMod 3))
      (fun f g => by
        simp only [Pi.add_apply]
        push_cast
        ring)
    have rv : ∀ D : Fin 7 → ℤ, r D = ![D 2 - D 1, D 3 - D 2, D 5 - D 4, D 6 - D 5,
        D 0 + D 1 + D 2 + D 3, D 0 + D 4 + D 5 + D 6] := by
      intro D
      funext i
      fin_cases i <;> simp [r, B, C] <;> ring
    have surj : Function.Surjective chi := by
      intro a
      refine ⟨![0, 0, 0, 0, (a.val : ℤ), 0], ?_⟩
      simp [chi]
    have exact' : ∀ phi : Fin 6 → ℤ, chi phi = 0 ↔ ∃ D, r D = phi := by
      intro phi
      constructor
      · intro h
        change ((phi 4 - phi 5 + phi 0 + 2 * phi 1 - phi 2 - 2 * phi 3 : ℤ) : ZMod 3) = 0 at h
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
        obtain ⟨k, hk⟩ := h
        push_cast at hk
        refine ⟨![phi 4 + phi 0 + 2 * phi 1, -(phi 0 + phi 1), -phi 1, 0,
          -(phi 2 + phi 3 + k), -(phi 3 + k), -k], ?_⟩
        rw [rv]
        funext i
        fin_cases i <;> simp <;> omega
      · rintro ⟨D, rfl⟩
        rw [rv]
        change ((_ : ℤ) : ZMod 3) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨D 3 - D 6, ?_⟩
        simp
        ring
    refine ⟨r, chi, fun D i => rfl, surj, exact', ?_, ?_⟩
    · have hk : r.range = chi.ker := by
        ext phi
        rw [AddMonoidHom.mem_ker, exact']
        rfl
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective chi surj)⟩
    · refine ⟨![0, 0, 0, -1, 0, 0, 1], ?_, ?_⟩
      · intro h
        have key : ∀ E ∈ AddSubgroup.closure (Set.range C), (3 : ℤ) ∣ E 1 + E 2 + E 3 := by
          intro E hE
          induction hE using AddSubgroup.closure_induction with
          | mem E hE =>
            obtain ⟨i, rfl⟩ := hE
            fin_cases i <;> simp [C]
          | zero => simp
          | add a b _ _ ha hb =>
            simp only [Pi.add_apply]
            omega
          | neg a _ ha =>
            simp only [Pi.neg_apply]
            omega
        have := key _ h
        simp at this
      · have e : (3 : ℕ) • (![0, 0, 0, -1, 0, 0, 1] : Fin 7 → ℤ)
            = C 0 + C 1 + C 1 - C 2 - C 3 - C 3 + C 4 - C 5 := by
          funext i
          fin_cases i <;> simp [C]
        have m : ∀ i, C i ∈ AddSubgroup.closure (Set.range C) :=
          fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
        rw [e]
        exact sub_mem (add_mem (sub_mem (sub_mem (sub_mem (add_mem (add_mem (m 0) (m 1)) (m 1))
          (m 2)) (m 3)) (m 3)) (m 4)) (m 5)
