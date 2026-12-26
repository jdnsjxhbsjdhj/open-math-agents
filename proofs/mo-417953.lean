import OMAStatements.S_mo_417953

open OMA.S_mo_417953

theorem OMA.solution : type_of% @OMA.S_mo_417953.main := by
  intro m n Y P p distinct lim
  classical
  let V := Fin m → Matrix (Fin n) (Fin n) ℂ
  let W := Fin m → Fin m → Matrix (Fin n) (Fin n) ℂ
  -- kernel dimension at a diagonalizable tuple with distinct points
  have key : ∀ k, m * n + (n * n - n) ≤ Module.finrank ℂ (LinearMap.ker
      (lin (fun i => (P k : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (p k i) *
        (((P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)))) := by
    intro k
    set Q : Matrix (Fin n) (Fin n) ℂ := (P k : Matrix (Fin n) (Fin n) ℂ) with hQ
    set R : Matrix (Fin n) (Fin n) ℂ := (((P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) with hR
    have RQ : R * Q = 1 := (P k).inv_mul
    have QR : Q * R = 1 := (P k).mul_inv
    have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (Q * A * R) * (Q * B * R) = Q * (A * B) * R := by
      intro A B
      calc (Q * A * R) * (Q * B * R) = Q * A * (R * Q) * B * R := by simp only [Matrix.mul_assoc]
        _ = Q * (A * B) * R := by rw [RQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    let D : Fin m → Matrix (Fin n) (Fin n) ℂ := fun i => Matrix.diagonal (p k i)
    let off := {ab : Fin n × Fin n // ab.1 ≠ ab.2}
    let M : (off → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun c => Matrix.of fun a b =>
      if h : a ≠ b then c ⟨(a, b), h⟩ else 0
    have Madd : ∀ c c', M (c + c') = M c + M c' := by
      intro c c'; ext a b
      simp only [M, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
      split <;> simp
    have Msmul : ∀ (z : ℂ) c, M (z • c) = z • M c := by
      intro z c; ext a b
      simp only [M, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply]
      split <;> simp
    let Φ : ((Fin m → Fin n → ℂ) × (off → ℂ)) →ₗ[ℂ] V :=
      { toFun := fun x i => Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R
        map_add' := by
          intro x y; funext i
          have hd : Matrix.diagonal ((x + y).1 i) = Matrix.diagonal (x.1 i) + Matrix.diagonal (y.1 i) :=
            (Matrix.diagonal_add (x.1 i) (y.1 i)).symm
          have hm : M (x + y).2 = M x.2 + M y.2 := Madd _ _
          show Q * (Matrix.diagonal ((x + y).1 i) + (M (x + y).2 * D i - D i * M (x + y).2)) * R
            = Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R
              + Q * (Matrix.diagonal (y.1 i) + (M y.2 * D i - D i * M y.2)) * R
          rw [hd, hm, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.add_mul (M x.2), Matrix.mul_add (D i)]
          congr 2
          abel
        map_smul' := by
          intro z x; funext i
          have hd : Matrix.diagonal ((z • x).1 i) = z • Matrix.diagonal (x.1 i) :=
            Matrix.diagonal_smul z (x.1 i)
          have hm : M (z • x).2 = z • M x.2 := Msmul _ _
          show Q * (Matrix.diagonal ((z • x).1 i) + (M (z • x).2 * D i - D i * M (z • x).2)) * R
            = z • (Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R)
          rw [hd, hm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, Matrix.mul_smul,
            Matrix.smul_mul] }
    have hmem : ∀ x, Φ x ∈ LinearMap.ker (lin (fun i => Q * D i * R)) := by
      intro x
      rw [LinearMap.mem_ker]
      funext i j
      change (Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R) * (Q * D j * R)
          - (Q * D j * R) * (Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R)
          + ((Q * D i * R) * (Q * (Matrix.diagonal (x.1 j) + (M x.2 * D j - D j * M x.2)) * R)
          - (Q * (Matrix.diagonal (x.1 j) + (M x.2 * D j - D j * M x.2)) * R) * (Q * D i * R)) = 0
      have comm : ∀ u v : Fin n → ℂ, Matrix.diagonal u * Matrix.diagonal v
          = Matrix.diagonal v * Matrix.diagonal u := by
        intro u v
        simp only [Matrix.diagonal_mul_diagonal, mul_comm]
      have inner : (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * D j
          - D j * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2))
          + (D i * (Matrix.diagonal (x.1 j) + (M x.2 * D j - D j * M x.2))
          - (Matrix.diagonal (x.1 j) + (M x.2 * D j - D j * M x.2)) * D i) = 0 := by
        ext a b
        simp only [D, Matrix.add_apply, Matrix.sub_apply, add_mul, mul_add, sub_mul, mul_sub,
          Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h : a = b
        · subst h; simp only [Matrix.diagonal_apply_eq]; ring
        · simp only [Matrix.diagonal_apply_ne _ h]; ring
      simp only [conj]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
        ← Matrix.add_mul, ← Matrix.mul_add, inner, Matrix.mul_zero, Matrix.zero_mul]
    let Ψ := Φ.codRestrict _ hmem
    have inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx' : ∀ i, Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2) = 0 := by
        intro i
        have h0 : Q * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * R = 0 :=
          congrFun (congrArg Subtype.val hx) i
        have := congrArg (fun A => R * A * Q) h0
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        calc Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)
            = (R * Q) * (Matrix.diagonal (x.1 i) + (M x.2 * D i - D i * M x.2)) * (R * Q) := by
              rw [RQ, Matrix.one_mul, Matrix.mul_one]
          _ = 0 := by simpa only [Matrix.mul_assoc] using this
      have entry : ∀ i a b, Matrix.diagonal (x.1 i) a b + (M x.2 a b * p k i b - p k i a * M x.2 a b) = 0 := by
        intro i a b
        have := congrFun (congrFun (hx' i) a) b
        simpa only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.zero_apply] using this
      refine Prod.ext ?_ ?_
      · funext i a
        have := entry i a a
        rw [Matrix.diagonal_apply_eq, mul_comm (p k i a)] at this
        simpa using this
      · funext ⟨⟨a, b⟩, hab⟩
        obtain ⟨i, hi⟩ := distinct k a b hab
        have := entry i a b
        rw [Matrix.diagonal_apply_ne _ hab] at this
        have hM : M x.2 a b = x.2 ⟨(a, b), hab⟩ := by
          simp only [M, Matrix.of_apply, dif_pos hab]
        rw [hM] at this
        have h2 : x.2 ⟨(a, b), hab⟩ * (p k i b - p k i a) = 0 := by linear_combination this
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h).symm hi
    have := LinearMap.finrank_le_finrank_of_injective inj
    have hoff : Fintype.card off = n * n - n := by
      have h1 : Fintype.card {ab : Fin n × Fin n // ab.1 = ab.2} = n := by
        rw [Fintype.card_congr (show {ab : Fin n × Fin n // ab.1 = ab.2} ≃ Fin n from
          { toFun := fun x => x.1.1, invFun := fun a => ⟨(a, a), rfl⟩,
            left_inv := fun x => Subtype.ext (Prod.ext rfl x.2), right_inv := fun _ => rfl })]
        exact Fintype.card_fin n
      change Fintype.card {ab : Fin n × Fin n // ¬ ab.1 = ab.2} = _
      rw [Fintype.card_subtype_compl, h1, Fintype.card_prod, Fintype.card_fin]
    rw [Module.finrank_prod, Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, hoff] at this
    exact this
  -- upper semicontinuity of the kernel dimension
  by_contra hcon
  rw [not_le] at hcon
  have rn := LinearMap.finrank_range_add_finrank_ker (lin Y)
  set r := Module.finrank ℂ (LinearMap.range (lin Y)) with hr
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin r) ℂ (LinearMap.range (lin Y))) :=
    ⟨Module.finBasis ℂ _⟩
  have hv : ∀ s, ∃ v : V, lin Y v = (b s : W) := fun s => (b s).2
  choose v hv using hv
  have li : LinearIndependent ℂ (fun s => lin Y (v s)) := by
    have : LinearIndependent ℂ (fun s => (b s : W)) :=
      b.linearIndependent.map' (LinearMap.range (lin Y)).subtype (Submodule.ker_subtype _)
    simpa only [hv] using this
  let X : ℕ → Fin m → Matrix (Fin n) (Fin n) ℂ := fun k i =>
    (P k : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (p k i) *
      (((P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
  let F : (Fin m → Matrix (Fin n) (Fin n) ℂ) → Fin r → Fin m → Fin m → Fin n → Fin n → ℂ :=
    fun Z s i j a c => lin Z (v s) i j a c
  have Fc : Continuous F := by
    refine continuous_pi fun s => continuous_pi fun i => continuous_pi fun j => ?_
    have : Continuous (fun Z : Fin m → Matrix (Fin n) (Fin n) ℂ => lin Z (v s) i j) := by
      change Continuous (fun Z : Fin m → Matrix (Fin n) (Fin n) ℂ =>
        v s i * Z j - Z j * v s i + (Z i * v s j - v s j * Z i))
      fun_prop
    exact this
  let E : (Fin m → Fin m → Fin n → Fin n → ℂ) ≃ₗ[ℂ] W := LinearEquiv.refl ℂ _
  have liF : LinearIndependent ℂ (F Y) := li
  have ev : ∀ᶠ k in Filter.atTop, LinearIndependent ℂ (F (X k)) := by
    have hX : Filter.Tendsto X Filter.atTop (nhds Y) := tendsto_pi_nhds.2 lim
    exact (Fc.tendsto Y |>.comp hX).eventually (isOpen_setOf_linearIndependent.mem_nhds liF)
  obtain ⟨k, hk⟩ := ev.exists
  have hk' : LinearIndependent ℂ (fun s => lin (X k) (v s)) := hk
  have hk2 : LinearIndependent ℂ (fun s => (⟨lin (X k) (v s), LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (lin (X k)))) :=
    LinearIndependent.of_comp (LinearMap.range (lin (X k))).subtype hk'
  have c := hk2.fintype_card_le_finrank
  rw [Fintype.card_fin] at c
  have rn2 := LinearMap.finrank_range_add_finrank_ker (lin (X k))
  have := key k
  change m * n + (n * n - n) ≤ Module.finrank ℂ (LinearMap.ker (lin (X k))) at this
  omega
