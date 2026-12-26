import OMAStatements.S_mo_445381

open OMA.S_mo_445381

theorem OMA.solution : type_of% @OMA.S_mo_445381.main := by
  classical
  have presentation : ∀ (V : Type _) [CommMonoid V] (B : Set (V × V × V × V))
      (S : Type _) [CommRing S] (χ : V →* S),
      (∀ t ∈ B, χ t.1 - χ t.2.1 = χ t.2.2.1 - χ t.2.2.2) →
      ∃! Φ : BittnerRing V B →+* S, ∀ X : V, Φ (bittnerClass V B X) = χ X := by
    intro V _ B S _ χ hχ
    let f : MonoidAlgebra ℤ V →+* S :=
      MonoidAlgebra.liftNCRingHom (Int.castRingHom S) χ (fun _ _ => Commute.all _ _)
    have hf (x : V) : f (MonoidAlgebra.of ℤ V x) = χ x := by
      simp [f]
    have hk : bittnerIdeal V B ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      apply RingHom.mem_ker.mpr
      rw [map_sub, map_sub, map_sub, hf, hf, hf, hf, hχ t ht, sub_self]
    let g := Ideal.Quotient.lift (bittnerIdeal V B) f (fun _ h => hk h)
    have hg (x : V) : g (bittnerClass V B x) = χ x := hf x
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply Ideal.Quotient.ringHom_ext
    apply MonoidAlgebra.ringHom_ext
    · intro z
      change (g'.comp (Ideal.Quotient.mk (bittnerIdeal V B))) (z : MonoidAlgebra ℤ V) =
        (g.comp (Ideal.Quotient.mk (bittnerIdeal V B))) (z : MonoidAlgebra ℤ V)
      rw [map_intCast, map_intCast]
    · intro x
      exact (hg' x).trans (hg x).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ B
    refine ⟨?_, ?_, ?_, presentation V B⟩
    · intro t ht
      let f := Ideal.Quotient.mk (bittnerIdeal V B)
      have hr : (MonoidAlgebra.of ℤ V t.1 - MonoidAlgebra.of ℤ V t.2.1) -
          (MonoidAlgebra.of ℤ V t.2.2.1 - MonoidAlgebra.of ℤ V t.2.2.2) ∈
          bittnerIdeal V B := Ideal.subset_span ⟨t, ht, rfl⟩
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      simpa only [map_sub, sub_eq_zero, bittnerClass] using hz
    · unfold bittnerClass
      rw [map_one, map_one]
    · intro X Y
      unfold bittnerClass
      rw [map_mul, map_mul]
  · intro V _ B p S _ hp χ hχ
    obtain ⟨f, hf, hu⟩ := presentation V B S χ hχ
    have hunit : IsUnit (f (p : BittnerRing V B)) := by simpa using hp
    let g : BittnerInvP V B p →+* S := IsLocalization.Away.lift (p : BittnerRing V B) hunit
    have hg (x : BittnerRing V B) :
        g (algebraMap (BittnerRing V B) (BittnerInvP V B p) x) = f x :=
      IsLocalization.Away.lift_eq _ _ _
    refine ⟨g, fun x => (hg _).trans (hf x), ?_⟩
    intro g' hg'
    have he : g'.comp (algebraMap (BittnerRing V B) (BittnerInvP V B p)) = f := hu _ hg'
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : BittnerRing V B))
    rw [he]
    apply RingHom.ext
    intro x
    exact (hg x).symm
  · intro R _ p x
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (p : R))]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, hn⟩
      exact ⟨n, by simpa [mul_comm] using hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨⟨_, n, rfl⟩, by simpa [mul_comm] using hn⟩
  · intro R _ X Y Bl E L c hc h₁ h₂
    cases c with
    | zero => omega
    | succ c =>
      simp only [Nat.add_sub_cancel] at *
      rw [Finset.sum_range_succ', pow_zero] at h₂
      rw [mul_add, mul_one] at h₂
      linear_combination -h₁ + h₂
  · intro q
    constructor <;> ring
