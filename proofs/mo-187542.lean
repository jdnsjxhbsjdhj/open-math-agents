import OMAStatements.S_mo_187542

open OMA.S_mo_187542

lemma s1 (n : ℤ) : Splits (M1 n) (r := 3)
    (fun a b => hyp ![a 0, a 1] ![b 0, b 1] - 2 * n * a 2 * b 2) := by
  refine ⟨{ toFun := fun x => ![x.2 2, -n * x.2 2, x.1 0, x.1 1, x.2 0, x.2 1]
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
  · intro x y; funext i; fin_cases i <;> simp <;> ring
  · intro c x; funext i; fin_cases i <;> simp <;> ring
  · intro x y h
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
    have a := congrFun h 0
    have b := congrFun h 2
    have c := congrFun h 3
    have d := congrFun h 4
    have e := congrFun h 5
    simp at a b c d e
    ext i <;> fin_cases i <;> assumption
  · ext v
    constructor
    · rintro ⟨x, rfl⟩ m hm
      rw [M1, Set.mem_singleton_iff] at hm
      subst hm
      simp [B]
    · intro hv
      have h := hv ![1, n, 0, 0, 0, 0] (by simp [M1])
      simp [B] at h
      refine ⟨(![v 2, v 3], ![v 4, v 5, v 0]), ?_⟩
      funext i; fin_cases i <;> simp
      linear_combination -h
  · intro x y
    simp [B, hyp]; ring

lemma s2 : Splits M2 (r := 2) hyp := by
  refine ⟨{ toFun := fun x => ![0, 0, x.1 0, x.1 1, x.2 0, x.2 1]
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
  · intro x y; funext i; fin_cases i <;> simp
  · intro c x; funext i; fin_cases i <;> simp
  · intro x y h
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
    have b := congrFun h 2
    have c := congrFun h 3
    have d := congrFun h 4
    have e := congrFun h 5
    simp at b c d e
    ext i <;> fin_cases i <;> assumption
  · ext v
    constructor
    · rintro ⟨x, rfl⟩ m hm
      simp only [M2, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl <;> simp [B]
    · intro hv
      have h1 := hv ![1, 0, 0, 0, 0, 0] (by simp [M2])
      have h2 := hv ![0, 1, 0, 0, 0, 0] (by simp [M2])
      simp [B] at h1 h2
      refine ⟨(![v 2, v 3], ![v 4, v 5]), ?_⟩
      funext i; fin_cases i <;> simp [h1, h2]
  · intro x y
    simp [B, hyp]; ring

lemma m3_eqs (n : ℤ) (v : Fin 6 → ℤ) (hv : v ∈ Orth (M3 n)) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 3 = n * v 2 := by
  have h1 := hv ![1, 0, 0, 0, 0, 0] (by simp [M3])
  have h2 := hv ![0, 1, 0, 0, 0, 0] (by simp [M3])
  have h3 := hv ![0, 0, 1, -n, 0, 0] (by simp [M3])
  simp [B] at h1 h2 h3
  exact ⟨h2, h1, by linear_combination h3⟩

lemma s3 (n : ℤ) : Splits (M3 n) (r := 1) (fun a b => 2 * n * a 0 * b 0) := by
  refine ⟨{ toFun := fun x => ![0, 0, x.2 0, n * x.2 0, x.1 0, x.1 1]
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
  · intro x y; funext i; fin_cases i <;> simp <;> ring
  · intro c x; funext i; fin_cases i <;> simp <;> ring
  · intro x y h
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
    have b := congrFun h 2
    have d := congrFun h 4
    have e := congrFun h 5
    simp at b d e
    ext i <;> fin_cases i <;> assumption
  · ext v
    constructor
    · rintro ⟨x, rfl⟩ m hm
      simp only [M3, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl <;> simp [B] <;> ring
    · intro hv
      obtain ⟨a, b, c⟩ := m3_eqs n v hv
      refine ⟨(![v 4, v 5], ![v 2]), ?_⟩
      funext i; fin_cases i <;> simp [a, b, c]
  · intro x y
    simp [B, hyp]; ring

theorem OMA.solution : type_of% @OMA.S_mo_187542.main := by
  refine ⟨s1, s2, s3, ?_, ?_⟩
  · intro n m hn hm v hv hq
    obtain ⟨a, b, c⟩ := m3_eqs n v (fun x hx => hv x (Or.inl hx))
    have h4 := hv ![0, 0, 0, 0, 1, -m] (Or.inr rfl)
    simp [B] at h4
    have e : v 5 = m * v 4 := by linear_combination h4
    simp [B, a, b, c, e] at hq
    have hq' : n * (v 2 * v 2) + m * (v 4 * v 4) = 0 := by
      have : 2 * (n * (v 2 * v 2) + m * (v 4 * v 4)) = 0 := by linear_combination hq
      omega
    have p1 := mul_nonneg hn.le (mul_self_nonneg (v 2))
    have p2 := mul_nonneg hm.le (mul_self_nonneg (v 4))
    have z2 : v 2 = 0 := by
      have : n * (v 2 * v 2) = 0 := by omega
      rcases mul_eq_zero.mp this with h | h
      · omega
      · exact mul_self_eq_zero.mp h
    have z4 : v 4 = 0 := by
      have : m * (v 4 * v 4) = 0 := by omega
      rcases mul_eq_zero.mp this with h | h
      · omega
      · exact mul_self_eq_zero.mp h
    funext i; fin_cases i <;> simp [a, b, c, e, z2, z4]
  · intro E _ β h0 h0' hnd S
    rcases S.eq_empty_or_nonempty with hS | ⟨m0, hm0⟩
    · exact Or.inr hS
    left
    ext p
    constructor
    · intro hp
      have hB : ∀ m ∈ S, B m p.1 = 0 := by
        intro m hm
        have := hp m hm 0
        rwa [h0, add_zero] at this
      refine ⟨hB, hnd _ (fun x => ?_)⟩
      have := hp m0 hm0 x
      rwa [hB m0 hm0, zero_add] at this
    · rintro ⟨h1, h2⟩ m hm x
      rw [h1 m hm, h2, h0', add_zero]
