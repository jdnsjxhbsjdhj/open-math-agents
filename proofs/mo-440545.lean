import OMAStatements.S_mo_440545

open OMA.S_mo_440545

theorem OMA.solution : type_of% @OMA.S_mo_440545.main := by
  intro O _ m hreg
  have hmem2 : ∀ a b : O, (a, b) ∈ heckePair m ↔ m ∣ a - b := by
    intro a b
    change Ideal.Quotient.mk (Ideal.span {m}) a = Ideal.Quotient.mk (Ideal.span {m}) b ↔ m ∣ a - b
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hmem3 : ∀ a b c : O, (a, b, c) ∈ heckeTriple m ↔ m ∣ a - b ∧ m ∣ a - c := by
    intro a b c
    change (Ideal.Quotient.mk (Ideal.span {m}) a = Ideal.Quotient.mk (Ideal.span {m}) b) ∧
      (Ideal.Quotient.mk (Ideal.span {m}) a = Ideal.Quotient.mk (Ideal.span {m}) c) ↔
      m ∣ a - b ∧ m ∣ a - c
    simp only [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hker2 : ∀ x : heckePair m, x ∈ RingHom.ker (lam2 m) ↔ x.val.1 = 0 ∧ m ∣ x.val.2 := by
    intro x
    rw [RingHom.mem_ker]
    change x.val.1 = 0 ↔ x.val.1 = 0 ∧ m ∣ x.val.2
    constructor
    · intro h1
      have h := (hmem2 x.val.1 x.val.2).mp x.2
      rw [h1, zero_sub, dvd_neg] at h
      exact ⟨h1, h⟩
    · exact And.left
  have hker3 : ∀ x : heckeTriple m, x ∈ RingHom.ker (lam3 m) ↔
      x.val.1 = 0 ∧ m ∣ x.val.2.1 ∧ m ∣ x.val.2.2 := by
    intro x
    rw [RingHom.mem_ker]
    change x.val.1 = 0 ↔ x.val.1 = 0 ∧ m ∣ x.val.2.1 ∧ m ∣ x.val.2.2
    constructor
    · intro h1
      have h := (hmem3 x.val.1 x.val.2.1 x.val.2.2).mp x.2
      rw [h1, zero_sub, dvd_neg, zero_sub, dvd_neg] at h
      exact ⟨h1, h.1, h.2⟩
    · exact And.left
  refine ⟨hker2, ?_, ?_, hker3, ?_, ?_⟩
  · -- ker(lam2)^2
    intro x
    constructor
    · intro hx
      rw [pow_two] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [hker2] at ha hb
        refine ⟨by change a.val.1 * b.val.1 = 0; rw [ha.1, zero_mul], ?_⟩
        obtain ⟨u, hu⟩ := ha.2
        obtain ⟨v, hv⟩ := hb.2
        exact ⟨u * v, by change a.val.2 * b.val.2 = m ^ 2 * (u * v); rw [hu, hv]; ring⟩
      · intro a b ha hb
        refine ⟨by change a.val.1 + b.val.1 = 0; rw [ha.1, hb.1, add_zero],
          dvd_add ha.2 hb.2⟩
    · rintro ⟨h1, u, hu⟩
      let a : heckePair m := ⟨(0, m), (hmem2 0 m).mpr ⟨-1, by ring⟩⟩
      let b : heckePair m := ⟨(0, m * u), (hmem2 0 (m * u)).mpr ⟨-u, by ring⟩⟩
      have ha : a ∈ RingHom.ker (lam2 m) := (hker2 a).mpr ⟨rfl, dvd_refl m⟩
      have hb : b ∈ RingHom.ker (lam2 m) := (hker2 b).mpr ⟨rfl, dvd_mul_right m u⟩
      have hx : x = a * b := Subtype.ext (Prod.ext (by simp [a, b, h1]) (by
        change x.val.2 = m * (m * u); rw [hu]; ring))
      rw [hx, pow_two]
      exact Ideal.mul_mem_mul ha hb
  · -- congruence ideal for pair
    intro a
    constructor
    · rintro ⟨y, hy, hya⟩
      let z : heckePair m := ⟨(0, m), (hmem2 0 m).mpr ⟨-1, by ring⟩⟩
      have hz : z ∈ RingHom.ker (lam2 m) := (hker2 z).mpr ⟨rfl, dvd_refl m⟩
      have h0 : y.val.2 * m = 0 := congrArg (fun t : heckePair m => t.val.2) (hy z hz)
      have hy2 : y.val.2 = 0 := hreg y.val.2 (by rw [mul_comm]; exact h0)
      have h := (hmem2 y.val.1 y.val.2).mp y.2
      change y.val.1 = a at hya
      rw [hya, hy2, sub_zero] at h
      exact h
    · intro ha
      let y : heckePair m := ⟨(a, 0), (hmem2 a 0).mpr (by rwa [sub_zero])⟩
      refine ⟨y, ?_, rfl⟩
      intro z hz
      rw [hker2] at hz
      exact Subtype.ext (Prod.ext (by change a * z.val.1 = 0; rw [hz.1, mul_zero])
        (by change 0 * z.val.2 = 0; rw [zero_mul]))
  · -- ker(lam3)^2
    intro x
    constructor
    · intro hx
      rw [pow_two] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [hker3] at ha hb
        refine ⟨by change a.val.1 * b.val.1 = 0; rw [ha.1, zero_mul], ?_, ?_⟩
        · obtain ⟨u, hu⟩ := ha.2.1; obtain ⟨v, hv⟩ := hb.2.1
          exact ⟨u * v, by change a.val.2.1 * b.val.2.1 = m ^ 2 * (u * v); rw [hu, hv]; ring⟩
        · obtain ⟨u, hu⟩ := ha.2.2; obtain ⟨v, hv⟩ := hb.2.2
          exact ⟨u * v, by change a.val.2.2 * b.val.2.2 = m ^ 2 * (u * v); rw [hu, hv]; ring⟩
      · intro a b ha hb
        refine ⟨by change a.val.1 + b.val.1 = 0; rw [ha.1, hb.1, add_zero],
          dvd_add ha.2.1 hb.2.1, dvd_add ha.2.2 hb.2.2⟩
    · rintro ⟨h1, ⟨u, hu⟩, ⟨v, hv⟩⟩
      let a : heckeTriple m := ⟨(0, m, m), (hmem3 0 m m).mpr ⟨⟨-1, by ring⟩, ⟨-1, by ring⟩⟩⟩
      let b : heckeTriple m := ⟨(0, m * u, m * v),
        (hmem3 0 (m * u) (m * v)).mpr ⟨⟨-u, by ring⟩, ⟨-v, by ring⟩⟩⟩
      have ha : a ∈ RingHom.ker (lam3 m) := (hker3 a).mpr ⟨rfl, dvd_refl m, dvd_refl m⟩
      have hb : b ∈ RingHom.ker (lam3 m) := (hker3 b).mpr ⟨rfl, dvd_mul_right m u, dvd_mul_right m v⟩
      have hx : x = a * b := Subtype.ext (Prod.ext (by simp [a, b, h1])
        (Prod.ext (by change x.val.2.1 = m * (m * u); rw [hu]; ring)
                  (by change x.val.2.2 = m * (m * v); rw [hv]; ring)))
      rw [hx, pow_two]
      exact Ideal.mul_mem_mul ha hb
  · -- congruence ideal for triple
    intro a
    constructor
    · rintro ⟨y, hy, hya⟩
      let z : heckeTriple m := ⟨(0, m, 0), (hmem3 0 m 0).mpr ⟨⟨-1, by ring⟩, ⟨0, by ring⟩⟩⟩
      have hz : z ∈ RingHom.ker (lam3 m) := (hker3 z).mpr ⟨rfl, dvd_refl m, dvd_zero m⟩
      have h0 : y.val.2.1 * m = 0 := congrArg (fun t : heckeTriple m => t.val.2.1) (hy z hz)
      have hy2 : y.val.2.1 = 0 := hreg y.val.2.1 (by rw [mul_comm]; exact h0)
      have h := ((hmem3 y.val.1 y.val.2.1 y.val.2.2).mp y.2).1
      change y.val.1 = a at hya
      rw [hya, hy2, sub_zero] at h
      exact h
    · intro ha
      have ha' : m ∣ a - 0 := by rwa [sub_zero]
      let y : heckeTriple m := ⟨(a, 0, 0), (hmem3 a 0 0).mpr ⟨ha', ha'⟩⟩
      refine ⟨y, ?_, rfl⟩
      intro z hz
      rw [hker3] at hz
      exact Subtype.ext (Prod.ext (by change a * z.val.1 = 0; rw [hz.1, mul_zero])
        (Prod.ext (by change 0 * z.val.2.1 = 0; rw [zero_mul])
                  (by change 0 * z.val.2.2 = 0; rw [zero_mul])))
