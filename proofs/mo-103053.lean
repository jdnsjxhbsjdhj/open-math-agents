import OMAStatements.S_mo_103053

theorem OMA.solution : type_of% @OMA.S_mo_103053.main := by
  classical
  intro X _ K hK S hS D hD
  obtain ⟨t, ht, hf, hc⟩ := hK.finite_cover_balls (half_pos hD)
  refine ⟨hf.toFinset \ S, fun x hx => ht (hf.mem_toFinset.1 (Finset.mem_sdiff.1 hx).1),
    Set.disjoint_left.2 fun x hx hy => (Finset.mem_sdiff.1 hy).2 hx, ?_⟩
  intro U C
  have hG : ∀ x ∈ K, ∃ c ∈ U, dist x c < D / 2 := fun x hx => by
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.1 (hc hx)
    exact ⟨c, by by_cases h : c ∈ S <;> simp [U, h, hct], Metric.mem_ball.1 hxc⟩
  have hb : ∀ s ∈ U, ∀ x ∈ C s, dist x s ≤ D / 2 := fun s _ x hx => by
    obtain ⟨c, hcU, hxc⟩ := hG x hx.1
    exact (hx.2 c hcU).trans hxc.le
  refine ⟨fun x hx => ?_, hb, fun s hs x hx y hy => by
    linarith [hb s hs x hx, hb s hs y hy, dist_triangle_right x y s]⟩
  obtain ⟨c, hcU, _⟩ := hG x hx
  obtain ⟨s, hs, hm⟩ := Finset.exists_min_image (S ∪ hf.toFinset \ S) (dist x)
    ⟨c, by simpa [U] using hcU⟩
  exact ⟨s, by simpa [U] using hs, hx, fun u hu => hm u (by simpa [U] using hu)⟩
