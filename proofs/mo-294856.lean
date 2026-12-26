import OMAStatements.S_mo_294856

open OMA.S_mo_294856

theorem OMA.solution : type_of% @OMA.S_mo_294856.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H1O Pic H2Z H2O _ _ _ _ exp c1 iota hexp hiota
    have hc (x : H1O) : c1 (exp x) = 0 := by
      have hx : exp x ∈ exp.range := ⟨x, rfl⟩
      rw [hexp] at hx
      exact hx
    have hi (y : Pic) : iota (c1 y) = 0 := by
      have hy : c1 y ∈ c1.range := ⟨y, rfl⟩
      rw [hiota] at hy
      exact hy
    have hinj (hs : Subsingleton H1O) : Function.Injective c1 := by
      intro x y h
      have hk : x - y ∈ c1.ker := by
        change c1 (x - y) = 0
        rw [map_sub, h, sub_self]
      rw [← hexp] at hk
      obtain ⟨a, ha⟩ := hk
      rw [hs.elim a 0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    have hsurj (hs : Subsingleton H2O) : Function.Surjective c1 := by
      intro z
      have hz : z ∈ iota.ker := hs.elim (iota z) 0
      rw [← hiota] at hz
      exact hz
    refine ⟨hc, hi, ?_, ?_, hinj, hsurj, ?_⟩
    · rw [← hiota]
      exact ⟨QuotientAddGroup.quotientKerEquivRange c1⟩
    · rw [hexp]
      exact ⟨QuotientAddGroup.quotientKerEquivRange c1⟩
    · intro h₁ h₂
      exact ⟨AddEquiv.ofBijective c1 ⟨hinj h₁, hsurj h₂⟩⟩
  · intro A B C D _ _ _ _ f δ g hf hg
    have hz (h : δ = 0) (x : B) : δ x = 0 := by simp [h]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h x
      have hx : x ∈ δ.ker := hz h x
      rw [← hf] at hx
      exact hx
    · intro h
      ext x
      obtain ⟨a, rfl⟩ := h x
      have hx : f a ∈ f.range := ⟨a, rfl⟩
      rw [hf] at hx
      exact hx
    · intro h x y he
      have hx : x - y ∈ g.ker := by
        change g (x - y) = 0
        rw [map_sub, he, sub_self]
      rw [← hg] at hx
      obtain ⟨a, ha⟩ := hx
      rw [hz h] at ha
      exact sub_eq_zero.mp ha.symm
    · intro h
      ext x
      have hx : δ x ∈ δ.range := ⟨x, rfl⟩
      rw [hg] at hx
      exact h ((show g (δ x) = 0 from hx).trans g.map_zero.symm)
  · intro b2 h20 h11 h02 hsum hconj
    constructor
    · omega
    · omega
  · exact ⟨0, 1, 0, 1, 0, rfl, rfl, rfl, by omega, by omega⟩
  · intro n hn
    refine ⟨n - 1, n + 1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
