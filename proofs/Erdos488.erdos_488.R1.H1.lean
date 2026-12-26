import OMAReductions.R_Erdos488_erdos_488_R1

/-! The least divisor of a given number that belongs to the set is primitive. -/

theorem OMA.solution : OMA.R_Erdos488_erdos_488_R1.H1 := by
  classical
  intro h A hA h0 h1 n m hnm hmax
  let P := A.filter fun a => ∀ b ∈ A, b ∣ a → b = a
  have s : P ⊆ A := Finset.filter_subset _ _
  have c (k : ℕ) : (∃ a ∈ A, a ∣ k) ↔ ∃ p ∈ P, p ∣ k := by
    refine ⟨fun hex => ?_, fun ⟨p,hp,hd⟩ => ⟨p, s hp, hd⟩⟩
    obtain ⟨ha, hd⟩ := Nat.find_spec hex
    have pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun e => h0 (e ▸ ha)
    refine ⟨Nat.find hex, Finset.mem_filter.2 ⟨ha, fun b hb dv => ?_⟩, hd⟩
    exact le_antisymm (Nat.le_of_dvd pos dv) (Nat.find_min' hex ⟨hb, dv.trans hd⟩)
  obtain ⟨a,ha⟩ := hA
  obtain ⟨p,hp,-⟩ := (c a).1 ⟨a, ha, dvd_rfl⟩
  have l (x) (hx : x ∈ P) : 2 ≤ x := by
    have := s hx
    by_contra! he
    interval_cases x <;> contradiction
  have u (x) (hx : x ∈ P) : x ≤ n :=
    WithBot.coe_le_coe.1 ((Finset.le_max (s hx)).trans hmax)
  have q := h P ⟨p,hp⟩ l (fun x hx y hy => (Finset.mem_filter.1 hy).2 x (s hx)) n m hnm u
  have e (t : ℕ) : (Finset.Icc 1 t).filter (· ∈ {k : ℕ | k ≥ 1 ∧ ∃ a ∈ A, a ∣ k}) =
      (Finset.Icc 1 t).filter (fun k => ∃ p ∈ P, p ∣ k) := by
    apply Finset.filter_congr
    intro k hk
    exact (and_iff_right (Finset.mem_Icc.1 hk).1).trans (c k)
  have hn : 0 < n := by have := l p hp; have := u p hp; omega
  have hm : 0 < m := hn.trans hnm
  rw [e m, e n, div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact_mod_cast (by simpa only [mul_assoc, mul_comm, mul_left_comm] using q :
    _ * n < 2 * _ * m)
