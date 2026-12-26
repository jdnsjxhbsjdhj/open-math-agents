import OMAReductions.R_mo_328145_R1

-- Step mo-328145.R1.H2: hypothesis H2 of reduction mo-328145.R1
-- Credit: @Stewasev
-- Shorter independent proof: @felayerlatos. Original solution: PR #314089.
-- Source: https://mathoverflow.net/questions/328145
-- In dimension two, even an equivalence of the sets of fixed flags suffices.
namespace TwoFlags
open Matrix OMA.S_mo_328145

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Gr := GeneralLinearGroup (Fin 2) ℂ

noncomputable def J : Gr :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])

-- For N = u - I a nonzero column gives a basis (N e, e).
lemma normal (u : Gr) (hu : IsUnipotent u) (hne : u ≠ 1) :
    ∃ p : Gr, u * p = p * J := by
  let N : Mat := (u : Mat) - 1
  have hn : IsNilpotent N := hu
  have sq : N * N = 0 := by
    have h := Matrix.aeval_self_charpoly N
    rw [sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero] at h
    simpa [pow_two] using h
  have c (i j : Fin 2) : N i 0 * N 0 j + N i 1 * N 1 j = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Mat => M i j) sq
  have make (P : Mat) (hd : P.det ≠ 0) (hp : N * P = P * !![0, 1; 0, 0]) :
      ∃ p : Gr, u * p = p * J := by
    refine ⟨GeneralLinearGroup.mkOfDetNeZero P hd, Units.ext ?_⟩
    change (u : Mat) * P = P * !![1, 1; 0, 1]
    have a : (u : Mat) = N + 1 := (sub_add_cancel _ _).symm
    have j : (!![1, 1; 0, 1] : Mat) = !![0, 1; 0, 0] + 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [a, j, add_mul, mul_add, hp, one_mul, mul_one]
  by_cases h : N 1 0 = 0
  · have hb : N 0 1 ≠ 0 := by
      intro b
      have d0 := c 0 0
      have d1 := c 1 1
      simp [b, h] at d0 d1
      have z : N = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, b, d0, d1]
      exact hne (Units.ext (sub_eq_zero.mp z))
    apply make !![N 0 1, 0; N 1 1, 1] (by simpa [det_fin_two] using hb)
    apply Matrix.ext
    intro i j
    fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using c i 1
    · fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · apply make !![N 0 0, 1; N 1 0, 0] (by simpa [det_fin_two] using h)
    apply Matrix.ext
    intro i j
    fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using c i 0
    · fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma lowerZero {b : Gr} (hb : b ∈ upperB 2) : (b : Mat) 1 0 = 0 :=
  (show BlockTriangular (b : Mat) id from hb) (by decide : id (0 : Fin 2) < id 1)

-- The first column of r is a J-eigenvector, so its lower entry vanishes.
lemma pivot (r b : Gr) (hb : b ∈ upperB 2) (e : J * r = r * b) : r ∈ upperB 2 := by
  have h : (!![1, 1; 0, 1] : Mat) * (r : Mat) = (r : Mat) * (b : Mat) :=
    congrArg (fun g : Gr => (g : Mat)) e
  have a := congrArg (fun A : Mat => A 0 0) h
  have d := congrArg (fun A : Mat => A 1 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, lowerZero hb] at a d
  have z : (r : Mat) 1 0 = 0 := by
    by_contra nz
    have tx : (b : Mat) 0 0 = 1 := mul_left_cancel₀ nz (by rw [mul_one]; exact d.symm)
    simp [tx] at a
    exact nz a
  change BlockTriangular (r : Mat) id
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact z | contradiction

lemma uniqueFlag {u p : Gr} (e : u * p = p * J) :
    Subsingleton (SpringerFiber 2 u) := by
  have only (z : SpringerFiber 2 u) : (p : Gr ⧸ upperB 2) = z.val := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.val
    have hb := z.property x hx
    rw [← hx]
    apply QuotientGroup.eq.mpr
    refine pivot _ _ hb ?_
    have eq : J = p⁻¹ * u * p := by rw [mul_assoc, e, inv_mul_cancel_left]
    rw [eq]
    group
  exact ⟨fun x y => Subtype.ext ((only x).symm.trans (only y))⟩

lemma twoFlags : ¬ Subsingleton (SpringerFiber 2 1) := by
  intro ht
  let pt (x : Gr) : SpringerFiber 2 1 := ⟨x, fun y _ => by simp⟩
  let s : Gr := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two])
  have e : ((1 : Gr) : Gr ⧸ upperB 2) = (s : Gr ⧸ upperB 2) :=
    congrArg Subtype.val (ht.elim (pt 1) (pt s))
  have b : s ∈ upperB 2 := by simpa using QuotientGroup.eq.mp e
  exact one_ne_zero (show (1 : ℂ) = 0 from lowerZero b)

theorem classify (g h : Gr) (hg : IsUnipotent g) (hh : IsUnipotent h)
    (e : SpringerFiber 2 h ≃ SpringerFiber 2 g) : IsConj h g := by
  by_cases g0 : g = 1
  · subst g
    by_cases h0 : h = 1
    · subst h; exact IsConj.refl _
    obtain ⟨p, hp⟩ := normal h hh h0
    exact (twoFlags ⟨fun x y => e.symm.injective ((uniqueFlag hp).elim _ _)⟩).elim
  obtain ⟨p, hp⟩ := normal g hg g0
  by_cases h0 : h = 1
  · subst h
    exact (twoFlags ⟨fun x y => e.injective ((uniqueFlag hp).elim _ _)⟩).elim
  obtain ⟨q, hq⟩ := normal h hh h0
  have cg : IsConj J g := isConj_iff.mpr ⟨p, by rw [← hp, mul_inv_cancel_right]⟩
  have ch : IsConj J h := isConj_iff.mpr ⟨q, by rw [← hq, mul_inv_cancel_right]⟩
  exact ch.symm.trans cg

end TwoFlags

theorem OMA.solution : OMA.R_mo_328145_R1.H2 := by
  rintro g h hg hh _ ⟨e⟩
  exact TwoFlags.classify g h hg hh e.toEquiv
