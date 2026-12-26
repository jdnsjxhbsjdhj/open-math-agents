import OMAStatements.S_mo_315121

theorem OMA.solution : type_of% @OMA.S_mo_315121.main := by
  rintro P V _ _ _ _ l hl hproj Q hQ f ⟨Ω, hΩ, hs⟩ p
  let φ : P → l.ker := fun w =>
    ⟨l p * (l w)⁻¹ * w * p⁻¹, by simp [MonoidHom.mem_ker, hproj, mul_assoc]⟩
  refine ⟨φ '' Ω, hΩ.image (by unfold φ; fun_prop), ?_⟩
  intro n hfn
  obtain ⟨q, hq, w, hw, hnp⟩ := hs _ hfn
  have hlp : l p = l q * l w := by
    simpa [MonoidHom.mem_ker.mp n.prop] using congrArg l hnp
  refine ⟨⟨q * (l q)⁻¹, by simp [MonoidHom.mem_ker, hproj]⟩,
    Q.mul_mem hq (Q.inv_mem (hQ q hq)), φ w, ⟨w, hw, rfl⟩, ?_⟩
  apply Subtype.ext
  change n.val = (q * (l q)⁻¹) * (l p * (l w)⁻¹ * w * p⁻¹)
  rw [hlp, ← mul_inv_eq_iff_eq_mul.mpr hnp.symm]
  group
