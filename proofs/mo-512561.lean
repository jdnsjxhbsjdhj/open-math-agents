import OMAStatements.S_mo_512561

/-!
# Local quotient rows and four cubic Kummer classes on 234446.a1

At the primes 23, 29, 13 and 59 the simple roots 6, 3, 1 and 25 give
four residue characters. On the abscissas 23, 15, 19, 31 their nonsquare
bits are the four unit vectors. Hensel lifting extends each specialization
to the rational cubic algebra. A square with integral value has an
integral square root in Q_p, hence must reduce to a square in F_p.
-/

open OMA.S_mo_512561 Module Polynomial

private theorem finite_character_presentation : finiteCharacterPresentation := by
  classical
  intro d I V _ _ U res
  let bad : Finset (Vec d) := Finset.univ.filter (fun x => ¬∀ i, res i x ∈ U i)
  have localWitness (t : ↥bad) :
      ∃ i, ∃ L : Module.Dual Two (V i),
        U i ≤ LinearMap.ker L ∧ L (res i t.val) ≠ 0 := by
    have ht : ¬∀ i, res i t.val ∈ U i := (Finset.mem_filter.mp t.property).2
    obtain ⟨i, hi⟩ := not_forall.mp ht
    obtain ⟨L, hL, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
    exact ⟨i, L, LinearMap.le_ker_iff_map.mpr hmap, hL⟩
  choose place character annihilates detects using localWitness
  refine ⟨bad, place, character, annihilates, ?_⟩
  intro x
  constructor
  · intro atAll t
    exact annihilates t (atAll (place t))
  · intro zero
    by_contra hx
    have mem : x ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact detects ⟨x,mem⟩ (zero ⟨x,mem⟩)

private theorem kernel_test {d v : ℕ} (m : Fin v → ℕ)
    (U : (i : Fin v) → Submodule Two (Vec (m i)))
    (res : (i : Fin v) → Vec d →ₗ[Two] Vec (m i)) (x : Vec d) :
    (∀ i, res i x ∈ U i) ↔ (descentMatrix m U res).mulVec x = 0 := by
  classical
  rw [descentMatrix, LinearMap.toMatrix'_mulVec]
  constructor
  · intro hx
    funext t
    have hz : (U t.1).mkQ (res t.1 x)=0 := (Submodule.Quotient.mk_eq_zero _).2 (hx _)
    change (Module.finBasis Two _).repr ((U t.1).mkQ (res t.1 x)) t.2 = 0
    rw [hz, map_zero]; rfl
  · intro hx i
    apply (Submodule.Quotient.mk_eq_zero _).1
    apply (Module.finBasis Two (Vec (m i) ⧸ U i)).repr.injective
    rw [map_zero]
    ext j
    exact congrFun hx ⟨i,j⟩

private theorem irreducible_cubic : Irreducible (cubic ℚ) := by
  have monic : (cubic ℤ).Monic := by unfold cubic; monicity!
  have deg : (cubic ℚ).natDegree = 3 := by unfold cubic; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (p := cubic ℚ)
  · simp [deg]
  intro x hx
  have h : aeval x (cubic ℤ) = 0 := by
    norm_num [cubic, Polynomial.IsRoot, aeval_def] at hx ⊢
    exact hx
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic monic h
  have he : z^3-1267*z+17230=0 := by
    rw [hz, aeval_def, eval₂_hom] at h
    have hInt : (cubic ℤ).eval z = 0 := (IsFractionRing.injective ℤ ℚ) (by simpa using h)
    simpa [cubic] using hInt
  have hz3 : (z : ZMod 3)^3-1267*z+17230=0 := by
    have hmod := congrArg (Int.castRingHom (ZMod 3)) he
    simpa using hmod
  have obs : ∀ t : ZMod 3, t^3-1267*t+17230 ≠ 0 := by decide
  exact obs z hz3

private def primeAt : Fin 4 → ℕ := ![23,29,13,59]
private def rootAt : Fin 4 → ℕ := ![6,3,1,25]

private instance (i : Fin 4) : NeZero (primeAt i) := ⟨by fin_cases i <;> decide⟩

private def obstruction (i : Fin 4) (S : Finset (Fin 4)) : Prop :=
  ∀ w : ZMod (primeAt i), w*w ≠ ∏ j ∈ S, ((xs j : ZMod (primeAt i)) - rootAt i)

private instance (i : Fin 4) (S : Finset (Fin 4)) : Decidable (obstruction i S) := by
  unfold obstruction; infer_instance

set_option maxHeartbeats 1000000 in
private theorem residue_data : ∀ S : Finset (Fin 4), S.Nonempty →
    ∃ i : Fin 4, obstruction i S := by decide +kernel

private theorem root_data : ∀ i : Fin 4, (primeAt i).Prime ∧
    (primeAt i : ℤ) ∣ (rootAt i : ℤ)^3-1267*(rootAt i:ℤ)+17230 ∧
    ¬ (primeAt i : ℤ) ∣ 3*(rootAt i : ℤ)^2-1267 := by decide +kernel

private theorem lift_root (p a : ℕ) [Fact p.Prime]
    (h0 : (p:ℤ) ∣ (a:ℤ)^3-1267*(a:ℤ)+17230)
    (h1 : ¬ (p:ℤ) ∣ 3*(a:ℤ)^2-1267) :
    ∃ z : ℤ_[p], z^3-1267*z+17230=0 ∧ PadicInt.toZMod z=(a:ZMod p) := by
  let f := cubic ℤ
  have eval0 : f.aeval (a:ℤ_[p]) = (((a:ℤ)^3-1267*(a:ℤ)+17230 : ℤ) : ℤ_[p]) := by
    norm_num [f,cubic,aeval_def]
  have eval1 : f.derivative.aeval (a:ℤ_[p]) = ((3*(a:ℤ)^2-1267 : ℤ) : ℤ_[p]) := by
    norm_num [f,cubic,aeval_def,Polynomial.derivative_sub,Polynomial.derivative_mul]
  have hd : ‖f.derivative.aeval (a:ℤ_[p])‖ = 1 := by
    rw [eval1, PadicInt.norm_intCast_eq_one_iff]
    exact (((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd).2 h1).symm
  have hn : ‖f.aeval (a:ℤ_[p])‖ < ‖f.derivative.aeval (a:ℤ_[p])‖^2 := by
    rw [eval0, hd, one_pow, PadicInt.norm_intCast_lt_one_iff]; exact h0
  obtain ⟨z,hz,near,_,_⟩ := hensels_lemma hn
  refine ⟨z, by simpa [f,cubic,aeval_def] using hz, ?_⟩
  rw [hd] at near
  rw [← map_natCast (PadicInt.toZMod (p := p)), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact PadicInt.mem_nonunits.2 near

private theorem nonsquare_product (S : Finset (Fin 4)) (hs : S.Nonempty) :
    ¬ IsSquare (∏ j ∈ S, descentValue j) := by
  obtain ⟨i,obs⟩ := residue_data S hs
  let p := primeAt i
  let : Fact p.Prime := ⟨(root_data i).1⟩
  obtain ⟨z,hz,red⟩ := lift_root p (rootAt i) (root_data i).2.1 (root_data i).2.2
  have coe_apply (a : ℤ_[p]) : PadicInt.Coe.ringHom a = (a : ℚ_[p]) := rfl
  have hzp : (z:ℚ_[p])^3-1267*z+17230=0 := by
    have hh := congrArg (PadicInt.Coe.ringHom (p := p)) hz
    rw [map_add, map_sub, map_pow, map_mul, map_ofNat, map_ofNat, map_zero, coe_apply] at hh
    exact hh
  have hEval : (cubic ℚ).eval₂ (algebraMap ℚ ℚ_[p]) (z:ℚ_[p]) = 0 := by
    simpa [cubic] using hzp
  let φ := AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (z:ℚ_[p]) hEval
  let u : ℤ_[p] := ∏ j ∈ S, ((xs j:ℤ_[p])-z)
  rintro ⟨w,hw⟩
  have eq : (u:ℚ_[p])=φ w*φ w := by
    have hh := congrArg φ hw
    change PadicInt.Coe.ringHom (∏ j ∈ S, ((xs j:ℤ_[p])-z))=φ w*φ w
    rw [map_prod]
    simpa [φ, descentValue, AdjoinRoot.lift_root, coe_apply] using hh
  have bound : ‖φ w‖ ≤ 1 := by
    have hu : ‖(u:ℚ_[p])‖ ≤ 1 := u.norm_le_one
    rw [eq, norm_mul] at hu
    nlinarith only [hu, norm_nonneg (φ w)]
  let y : ℤ_[p] := ⟨φ w,bound⟩
  have sq : y*y=u := Subtype.ext eq.symm
  apply obs (PadicInt.toZMod y)
  have modp := congrArg (PadicInt.toZMod (p := p)) sq
  simpa [u, red] using modp

theorem OMA.solution : type_of% @OMA.S_mo_512561.main := by
  exact ⟨finite_character_presentation, fun _ _ => kernel_test, irreducible_cubic, by decide +kernel, nonsquare_product⟩
