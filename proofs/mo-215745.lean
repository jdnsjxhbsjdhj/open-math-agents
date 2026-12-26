import OMAStatements.S_mo_215745

-- Problem: Representing rational homotopy class by geometric objects
-- Upstream: formal-conjectures statements/mo-215745.lean:0 (declaration OMA.S_mo_215745.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/215745 (Xiaoyang Chen)

open scoped Topology unitInterval TensorProduct
open OMA.S_mo_215745
universe u

namespace OMA.P_mo_215745

section
variable {M : Type u} [TopologicalSpace M] {x : M}

private theorem pull_class {n : ℕ} (u : Based n x) (d : ℕ) :
    (⟦pull u d⟧ : π_ (n+1) M x) = integral u ^ d := by
  induction d with
  | zero =>
    have h : pull u 0 = GenLoop.const := by
      apply GenLoop.ext
      intro t
      exact u.property
    rw [h, pow_zero, HomotopyGroup.one_def]
  | succ d ih =>
    cases d with
    | zero => rw [pow_one]; rfl
    | succ d =>
      have h : pull u (d+2) = GenLoop.transAt 0 (pull u (d+1)) (pull u 1) := by
        apply GenLoop.ext
        intro t
        change u.val (folds n (d+2) t) = _
        simp only [folds, GenLoop.transAt, GenLoop.coe_copy]
        split <;> rfl
      rw [h, ← HomotopyGroup.mul_spec, ih, pow_succ' (integral u) (d+1)]
      rfl

-- Any cubical representative descends through the boundary collapse.
private theorem represented (n : ℕ) (b : π_ (n+1) M x) :
    ∃ u : Based n x, integral u = b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin (n+1)) x) b
  have respect : ∀ s t, collapse n s t → p s = p t :=
    fun s t h => (p.property s h.1).trans (p.property t h.2).symm
  let f : C(Sphere n, M) := ⟨Quot.lift p respect, continuous_quot_lift respect p.val.continuous⟩
  let u : Based n x := ⟨f, p.property 0 ⟨0, Or.inl rfl⟩⟩
  have hp : pull u 1 = p := by apply GenLoop.ext; intro t; rfl
  exact ⟨u, by unfold integral; rw [hp]⟩

private theorem homotopy_test {n : ℕ} (u v : Based n x) (d e : ℕ) :
    GenLoop.Homotopic (pull u d) (pull v e) ↔ integral u ^ d = integral v ^ e := by
  rw [← pull_class, ← pull_class]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

end

section

variable {A : Type u} [AddCommGroup A]

private def den (d : ℕ) (hd : 0 < d) : Submonoid.pos ℤ :=
  ⟨d, show (0 : ℤ) < d by exact_mod_cast hd⟩

private theorem read_den (s : Submonoid.pos ℤ) :
    ∃ (d : ℕ) (hd : 0 < d), s = den d hd := by
  have h : (0 : ℤ) < s.val := s.property
  refine ⟨s.val.toNat, by omega, Subtype.ext ?_⟩
  exact (Int.toNat_of_nonneg h.le).symm

private noncomputable abbrev into (A : Type u) [AddCommGroup A] := TensorProduct.mk ℤ ℚ A 1

private theorem frac (a : A) (d : ℕ) (hd : 0 < d) :
    IsLocalizedModule.mk' (into A) a (den d hd) = (d : ℚ)⁻¹ ⊗ₜ[ℤ] a := by
  apply IsLocalizedModule.mk'_eq_iff.mpr
  change (1 : ℚ) ⊗ₜ[ℤ] a = (d : ℤ) • ((d : ℚ)⁻¹ ⊗ₜ[ℤ] a)
  have hn : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hn]

private theorem single (z : ℚ ⊗[ℤ] A) :
    ∃ (d : ℕ) (a : A), 0 < d ∧ (d : ℚ)⁻¹ ⊗ₜ[ℤ] a = z := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.mk'_surjective (f := into A) (Submonoid.pos ℤ) z
  obtain ⟨d,hd,rfl⟩ := read_den s
  exact ⟨d, a, hd, (frac a d hd).symm.trans hs⟩

-- Crux: after cross multiplication, a further common positive integer is
-- essential: the difference of the integral classes may be torsion.
private theorem common (a b : A) (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ((d : ℚ)⁻¹ ⊗ₜ[ℤ] a = (e : ℚ)⁻¹ ⊗ₜ[ℤ] b) ↔
      ∃ m : ℕ, 0 < m ∧ (m * e) • a = (m * d) • b := by
  rw [← frac a d hd, ← frac b e he, IsLocalizedModule.mk'_eq_mk'_iff]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨m,hm,rfl⟩ := read_den s
    exact ⟨m, hm, by simpa only [Submonoid.smul_def, den, natCast_zsmul, mul_smul] using hs.symm⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨den m hm, by simpa only [Submonoid.smul_def, den, natCast_zsmul, mul_smul] using h.symm⟩

end

end OMA.P_mo_215745

open OMA.P_mo_215745

theorem OMA.solution : type_of% @OMA.S_mo_215745.main := by
  intro M _ x
  refine ⟨fun _ d u => pull_class u d, ?_, ?_, ?_⟩
  · intro n z
    obtain ⟨d,a,hd,h⟩ := single z
    obtain ⟨u,hu⟩ := represented (n+1) a.toMul
    exact ⟨d,u,hd,by unfold value; rw [hu]; exact h⟩
  · intro n d e u v hd he
    unfold value
    rw [common _ _ d e hd he]
    simp only [homotopy_test, ← ofMul_pow, Additive.ofMul.injective.eq_iff]
  · intro z
    obtain ⟨d,a,hd,h⟩ := single z
    obtain ⟨p,hp⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨u,hu⟩ := represented 0 p
    have eq : Abelianization.of (integral u) = a.toMul := by rw [hu]; exact hp
    exact ⟨d,u,hd,by rw [eq]; exact h⟩
