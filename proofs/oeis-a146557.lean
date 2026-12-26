import OMAStatements.S_oeis_a146557

open Finset OMA.S_oeis_a146557

-- The translation itself is retained from the prior proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a146557.lean
private def z {n : ℕ} (t : Point n) (s : {s : Finset (Point n) // valid s}) :
    {s : Finset (Point n) // valid s} := by
  refine ⟨s.1.image (t + ·), ?_⟩
  refine ⟨(card_image_of_injective _ (add_right_injective t)).trans s.2.1, ?_, ?_⟩ <;>
    simp only [mem_image]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simpa using s.2.2.1 x hx y hy (fun eq => h (congrArg (t + ·) eq))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simpa using s.2.2.2 x hx y hy z hz

/-- A marked point can be translated to zero even if 3 divides n. -/
theorem marked (n : ℕ) (hn : 0 < n) : n^2 ∣ 3 * a n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let S := {s : Finset (Point n) // valid s}
  let T := {s : S // 0 ∈ s.1}
  have undo (t : Point n) (s : S) : z t (z (-t) s) = s := by
    apply Subtype.ext
    simp only [z, image_image, Function.comp_def, add_neg_cancel_left]
    exact image_id
  let e : (Σ s : S, ↥s.1) ≃ Point n × T :=
    ⟨fun ⟨s,x⟩ => (x, ⟨z (-x.val) s, mem_image.mpr ⟨x,x.2,neg_add_cancel _⟩⟩),
     fun ⟨t,s⟩ => ⟨z t s.1, ⟨t,mem_image.mpr ⟨0,s.2,add_zero _⟩⟩⟩,
     fun ⟨s,x⟩ => Sigma.ext (undo x s) ((Subtype.heq_iff_coe_eq
       (fun y => by change y ∈ (z _ (z _ s)).1 ↔ y ∈ s.1; rw [undo])).2 rfl),
     fun ⟨t,s⟩ => Prod.ext rfl (Subtype.ext (by simpa using undo (-t) s.1))⟩
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h
  refine ⟨Nat.card T, ?_⟩
  simpa [S, a, Nat.card_eq_fintype_card, show ∀ s : S, s.1.card = 3 from fun s => s.2.1,
    sq, mul_comm] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a146557.main := by
  intro n h t
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr t).symm.pow_left 2).dvd_of_dvd_mul_left (marked n h)
