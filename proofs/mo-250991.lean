import OMAStatements.S_mo_250991

open OMA.S_mo_250991

theorem OMA.solution : type_of% @OMA.S_mo_250991.main := by
  intro G M _ _ N hN x hx
  constructor
  · intro g h hgh
    calc
      g • x = g • ((g⁻¹ * h) • x) := by rw [hx _ hgh]
      _ = h • x := by rw [← mul_smul]; simp [← mul_assoc]
  · intro g n hn
    have hc : g⁻¹ * n * g ∈ N := by
      simpa using hN.conj_mem n hn g⁻¹
    calc
      n • (g • x) = (n * g) • x := (mul_smul n g x).symm
      _ = g • ((g⁻¹ * n * g) • x) := by
        rw [← mul_smul, ← mul_assoc g (g⁻¹ * n) g, ← mul_assoc g g⁻¹ n]
        simp
      _ = g • x := by rw [hx _ hc]
