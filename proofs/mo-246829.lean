import OMAStatements.S_mo_246829

-- Cone angle is 2pi iff every summand survives the filter (Finset.sum_eq_sum_iff_of_le, theta > 0).
-- Gluing i to i+2g: steps of 2g+1 reach everything since (2g+1)^2 = 1 mod 4g.
open OMA.S_mo_246829 in
theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g _ θ hθ hs
  have L : ∀ p r i, ConeAngle p r θ i = 2 * Real.pi ↔ ∀ j, Vertex p r i j := fun p r i => by
    classical
    rw [ConeAngle, Finset.sum_filter, ← hs, Finset.sum_eq_sum_iff_of_le]
    · simp [fun j => (hθ j).ne]
    · intro j _; split_ifs <;> simp [(hθ j).le]
  have h4 : ((4*g : ℕ) : ZMod (4*g)) = 0 := ZMod.natCast_self _
  push_cast at h4
  have hv : ∀ i : ZMod (4*g), (i + 2 * g - i).val = 2 * g := fun i => by
    simpa using ZMod.val_natCast_of_lt (show 2 * g < 4 * g by have := NeZero.pos g; omega)
  have st : ∀ k : ZMod (4*g), Vertex (fun x : ZMod (4*g) => x + 2 * g) (fun _ => true) k (k + (2 * g + 1)) :=
    fun k => .rel _ _ ⟨k, .inl ⟨rfl, by simp [add_assoc]⟩⟩
  refine ⟨fun p r _ _ _ => forall_congr' (L p r), (· + 2 * g), fun i => by linear_combination h4,
    fun i h => NeZero.ne g (by simpa [h] using (hv i).symm), hv, fun i => (L _ _ i).2 fun j => ?_⟩
  have it : ∀ m : ℕ, Vertex (fun x : ZMod (4*g) => x + 2 * g) (fun _ => true) i (i + m * (2 * g + 1)) := fun m =>
    m.rec (by simpa using .refl i) fun m ih => by rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact ih.trans _ _ _ (st _)
  convert it ((j - i) * (2 * g + 1)).val using 1
  rw [ZMod.natCast_zmod_val]
  linear_combination (-(j - i) * (g + 1)) * h4
