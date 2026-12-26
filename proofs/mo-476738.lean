import OMAStatements.S_mo_476738

open OMA.S_mo_476738

private theorem poly_CX_add_X_coeff_gt {S : Type*} [CommRing S] :
    ∀ (i j : ℕ), i < j →
      ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff j = 0
  | 0, j, hj => by
    rw [pow_zero, Polynomial.coeff_one]
    exact if_neg (by omega)
  | i + 1, j, hj => by
    cases j with
    | zero => omega
    | succ j' =>
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
      rw [poly_CX_add_X_coeff_gt i (j' + 1) (by omega), poly_CX_add_X_coeff_gt i j' (by omega)]
      simp

private theorem poly_CX_add_X_coeff_self {S : Type*} [CommRing S] :
    ∀ (i : ℕ),
      ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff i = 1
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
    rw [poly_CX_add_X_coeff_gt i (i + 1) (by omega), poly_CX_add_X_coeff_self i]
    simp

private theorem poly_CX_add_X_coeff_pred {S : Type*} [CommRing S] :
    ∀ (i : ℕ),
      ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ (i + 1)).coeff i =
        ((i + 1 : ℕ) : Polynomial S) * Polynomial.X
  | 0 => by
    simp [pow_one]
  | i + 1 => by
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
    rw [poly_CX_add_X_coeff_self (i + 1), poly_CX_add_X_coeff_pred i]
    push_cast
    ring

private theorem eval2_CX_add_X_coeff {S : Type*} [CommRing S]
    (P : Polynomial S) (j : ℕ) :
    (P.eval₂ (Polynomial.C.comp Polynomial.C)
      (Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X)).coeff j =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff i) *
          ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff j := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Polynomial.C (Polynomial.C (P.coeff i)) *
    (Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff j = _
  rw [Polynomial.coeff_C_mul]

private theorem gaTorsor_surj {k S : Type*} [Field k] [CharZero k]
    [CommRing S] [Algebra k S] (T : GaTorsorRing k S) :
    ∀ f : S, ∃ c : k, f = algebraMap k S c := by
  intro f
  let P : Polynomial S := T.coact f
  cases hn : P.natDegree with
  | zero =>
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hcoeff0 : P.coeff 0 = f := by
      have hz := T.coact_zero f
      change P.eval 0 = f at hz
      rw [hPC, Polynomial.eval_C] at hz
      exact hz
    have hcoact : T.coact f = Polynomial.C f := by
      change P = Polynomial.C f
      rw [hPC, hcoeff0]
    exact T.inv_eq_const f hcoact
  | succ m =>
    exfalso
    have hassoc := T.coact_assoc f
    change Polynomial.map T.coact.toRingHom P =
      P.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) at hassoc
    -- Leading coefficient is invariant under coact
    have hlead_coact : T.coact (P.coeff (m + 1)) = Polynomial.C (P.coeff (m + 1)) := by
      have hc := congrArg (fun Q => Q.coeff (m + 1)) hassoc
      rw [Polynomial.coeff_map, eval2_CX_add_X_coeff, hn] at hc
      change T.coact (P.coeff (m + 1)) = _ at hc
      rw [Finset.sum_range_succ] at hc
      have hzero : ∑ i ∈ Finset.range (m + 1),
          Polynomial.C (P.coeff i) *
            ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff (m + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [poly_CX_add_X_coeff_gt i (m + 1) hi, mul_zero]
      rw [hzero, zero_add, poly_CX_add_X_coeff_self, mul_one] at hc
      exact hc
    rcases T.inv_eq_const (P.coeff (m + 1)) hlead_coact with ⟨cn, hcn⟩
    have hPne0 : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hn
      omega
    have hlead_ne : P.coeff (m + 1) ≠ 0 := by
      rw [← hn]
      exact Polynomial.leadingCoeff_ne_zero.mpr hPne0
    have hcn_ne : cn ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcn
      exact hlead_ne hcn
    -- Degree m coefficient gives a splitting of the Ga-torsor
    have hm_coact : T.coact (P.coeff m) =
        Polynomial.C (P.coeff m) +
          Polynomial.C (P.coeff (m + 1)) * (((m + 1 : ℕ) : Polynomial S) * Polynomial.X) := by
      have hc := congrArg (fun Q => Q.coeff m) hassoc
      rw [Polynomial.coeff_map, eval2_CX_add_X_coeff, hn] at hc
      change T.coact (P.coeff m) = _ at hc
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hc
      have hzero : ∑ i ∈ Finset.range m,
          Polynomial.C (P.coeff i) *
            ((Polynomial.C (Polynomial.X : Polynomial S) + Polynomial.X) ^ i).coeff m = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [poly_CX_add_X_coeff_gt i m hi, mul_zero]
      rw [hzero, zero_add, poly_CX_add_X_coeff_self, mul_one, poly_CX_add_X_coeff_pred] at hc
      exact hc
    have hdenom_ne : ((m + 1 : ℕ) : k) * cn ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hcn_ne
    let u : k := (((m + 1 : ℕ) : k) * cn)⁻¹
    let h : S := algebraMap k S u * P.coeff m
    apply T.non_split
    refine ⟨h, ?_⟩
    have hcoact_alg : T.coact (algebraMap k S u) = Polynomial.C (algebraMap k S u) := by
      rw [AlgHom.commutes]
      rfl
    have hnat_eq : (((m + 1 : ℕ) : Polynomial S)) = Polynomial.C (algebraMap k S ((m + 1 : ℕ) : k)) := by
      simp
    calc
      T.coact h = T.coact (algebraMap k S u) * T.coact (P.coeff m) := map_mul T.coact _ _
      _ = Polynomial.C (algebraMap k S u) *
            (Polynomial.C (P.coeff m) +
              Polynomial.C (P.coeff (m + 1)) * (((m + 1 : ℕ) : Polynomial S) * Polynomial.X)) := by
        rw [hcoact_alg, hm_coact]
      _ = Polynomial.C (algebraMap k S u * P.coeff m) +
            Polynomial.C (algebraMap k S (u * (((m + 1 : ℕ) : k) * cn))) * Polynomial.X := by
        rw [hcn, hnat_eq]
        simp only [map_mul, Polynomial.C_mul]
        ring
      _ = Polynomial.C h + Polynomial.X := by
        have hu : u * (((m + 1 : ℕ) : k) * cn) = 1 := inv_mul_cancel₀ hdenom_ne
        rw [hu, map_one, map_one, one_mul]

private theorem algebraMap_RA_surj
    {R k A S : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R)
    [IsAdicComplete (Ideal.span {π}) R]
    [Field k] [CharZero k]
    (q : R →+* k) (hq_surj : Function.Surjective q)
    [CommRing A] [Algebra R A]
    [CommRing S] [Algebra k S]
    (ρ : A →+* S)
    (hρ_comm : ∀ r : R, ρ (algebraMap R A r) = algebraMap k S (q r))
    (hρ_ker : ∀ a : A, ρ a = 0 → ∃ b : A, a = algebraMap R A π * b)
    (hA_sep : ∀ a : A, (∀ n : ℕ, ∃ b : A, a = algebraMap R A (π ^ n) * b) → a = 0)
    (T : GaTorsorRing k S) :
    Function.Surjective (algebraMap R A) := by
  have hstep : ∀ x : A, ∃ (r : R) (y : A), x - algebraMap R A r = algebraMap R A π * y := by
    intro x
    rcases gaTorsor_surj T (ρ x) with ⟨c, hc⟩
    rcases hq_surj c with ⟨r, hr⟩
    have hker : ρ (x - algebraMap R A r) = 0 := by
      rw [map_sub, hρ_comm r, hr, ← hc, sub_self]
    rcases hρ_ker (x - algebraMap R A r) hker with ⟨y, hy⟩
    exact ⟨r, y, hy⟩
  intro a
  let next : A → R × A := fun x =>
    let r := (hstep x).choose
    let y := (hstep x).choose_spec.choose
    (r, y)
  have hnext : ∀ x : A, x - algebraMap R A (next x).1 = algebraMap R A π * (next x).2 :=
    fun x => (hstep x).choose_spec.choose_spec
  let seqA : ℕ → A := Nat.rec a (fun _ cur => (next cur).2)
  let seqR : ℕ → R := fun n => (next (seqA n)).1
  let partSum : ℕ → R := fun n => ∑ i ∈ Finset.range n, seqR i * π ^ i
  have h_inv : ∀ n : ℕ, a - algebraMap R A (partSum n) = algebraMap R A (π ^ n) * seqA n := by
    intro n
    induction n with
    | zero =>
      simp [partSum, seqA]
    | succ n ih =>
      have hps : partSum (n + 1) = partSum n + seqR n * π ^ n :=
        Finset.sum_range_succ _ n
      have hstep_n : seqA n - algebraMap R A (seqR n) = algebraMap R A π * seqA (n + 1) :=
        hnext (seqA n)
      calc
        a - algebraMap R A (partSum (n + 1))
            = (a - algebraMap R A (partSum n)) - algebraMap R A (seqR n * π ^ n) := by
          rw [hps, map_add]; ring
        _ = algebraMap R A (π ^ n) * seqA n - algebraMap R A (π ^ n) * algebraMap R A (seqR n) := by
          rw [ih, map_mul, mul_comm (algebraMap R A (seqR n))]
        _ = algebraMap R A (π ^ n) * (seqA n - algebraMap R A (seqR n)) := by ring
        _ = algebraMap R A (π ^ n) * (algebraMap R A π * seqA (n + 1)) := by rw [hstep_n]
        _ = algebraMap R A (π ^ (n + 1)) * seqA (n + 1) := by
          rw [pow_succ, map_mul, mul_assoc]
  have h_cauchy : ∀ {m n : ℕ}, m ≤ n →
      partSum m ≡ partSum n [SMOD ((Ideal.span {π}) ^ m • (⊤ : Submodule R R))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have hdiff : partSum n - partSum m = ∑ i ∈ Finset.Ico m n, seqR i * π ^ i := by
      dsimp only [partSum]
      have hsum := Finset.sum_range_add_sum_Ico (fun i => seqR i * π ^ i) hmn
      exact (eq_sub_of_add_eq' hsum).symm
    have hdvd_pos : π ^ m ∣ partSum n - partSum m := by
      rw [hdiff]
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      exact dvd_mul_of_dvd_right (pow_dvd_pow π hi.1) _
    have hneg : partSum m - partSum n = -(partSum n - partSum m) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdvd_pos
  rcases IsPrecomplete.prec' partSum h_cauchy with ⟨rLim, hrLim⟩
  refine ⟨rLim, ?_⟩
  have hzero : a - algebraMap R A rLim = 0 := by
    apply hA_sep
    intro n
    have hmod := hrLim n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hmod
    rcases hmod with ⟨d, hd⟩
    refine ⟨seqA n + algebraMap R A d, ?_⟩
    have hr_eq : rLim = partSum n - π ^ n * d := by
      linear_combination -hd
    calc
      a - algebraMap R A rLim
          = (a - algebraMap R A (partSum n)) + algebraMap R A (π ^ n * d) := by
        rw [hr_eq, map_sub]; ring
      _ = algebraMap R A (π ^ n) * seqA n + algebraMap R A (π ^ n) * algebraMap R A d := by
        rw [h_inv n, map_mul]
      _ = algebraMap R A (π ^ n) * (seqA n + algebraMap R A d) := by ring
  exact (sub_eq_zero.mp hzero).symm

theorem OMA.solution : type_of% @OMA.S_mo_476738.main := by
  intro R k K _ _ _ π hπ _ _ _ q hq_surj _ _ _ _ A S B _ _ _ _ _ _ _ _ _ _ ρ
    hρ_comm hρ_ker hA_sep hGa hLoc hEquiv
  have hRA_surj : Function.Surjective (algebraMap R A) :=
    algebraMap_RA_surj π q hq_surj ρ hρ_comm hρ_ker hA_sep hGa
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  have hπK_ne : algebraMap R K π ≠ 0 := by
    intro h0
    exact hπ_ne (IsFractionRing.injective R K (by rw [h0, map_zero]))
  have hKB_surj : Function.Surjective (algebraMap K B) := by
    intro b
    haveI := hLoc
    rcases IsLocalization.Away.surj (algebraMap R A π) b with ⟨n, a, hba⟩
    rcases hRA_surj a with ⟨r, rfl⟩
    have hπn_ne : (algebraMap R K π) ^ n ≠ 0 := pow_ne_zero n hπK_ne
    refine ⟨algebraMap R K r * ((algebraMap R K π) ^ n)⁻¹, ?_⟩
    have haB : algebraMap A B (algebraMap R A r) = algebraMap K B (algebraMap R K r) := by
      rw [← IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R K B]
    have hπB : algebraMap A B (algebraMap R A π) = algebraMap K B (algebraMap R K π) := by
      rw [← IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R K B]
    rw [haB, hπB, ← map_pow] at hba
    calc
      algebraMap K B (algebraMap R K r * ((algebraMap R K π) ^ n)⁻¹)
          = algebraMap K B (algebraMap R K r) * algebraMap K B (((algebraMap R K π) ^ n)⁻¹) :=
        map_mul _ _ _
      _ = (b * algebraMap K B ((algebraMap R K π) ^ n)) *
            algebraMap K B (((algebraMap R K π) ^ n)⁻¹) := by rw [hba]
      _ = b * algebraMap K B ((algebraMap R K π) ^ n * ((algebraMap R K π) ^ n)⁻¹) := by
        rw [mul_assoc, ← map_mul]
      _ = b := by rw [mul_inv_cancel₀ hπn_ne, map_one, mul_one]
  rcases hEquiv with ⟨e⟩
  let g1 : Fin 2 → ℤ := fun _ => 1
  let target : AddMonoidAlgebra K (Fin 2 → ℤ) := AddMonoidAlgebra.single g1 (1 : K)
  rcases hKB_surj (e.symm target) with ⟨c, hc⟩
  have htarget : algebraMap K (AddMonoidAlgebra K (Fin 2 → ℤ)) c = target := by
    calc
      algebraMap K (AddMonoidAlgebra K (Fin 2 → ℤ)) c
          = e (algebraMap K B c) := (e.commutes c).symm
      _ = e (e.symm target) := by rw [hc]
      _ = target := e.apply_symm_apply target
  have heval := congrArg (fun x : AddMonoidAlgebra K (Fin 2 → ℤ) => x.coeff g1) htarget
  have hg1_ne : (0 : Fin 2 → ℤ) ≠ g1 := by
    intro h0
    have := congrFun h0 0
    simp [g1] at this
  have hlhs : (algebraMap K (AddMonoidAlgebra K (Fin 2 → ℤ)) c).coeff g1 = 0 := by
    change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c).coeff g1 = 0
    simp [hg1_ne]
  have hrhs : target.coeff g1 = 1 := by
    dsimp only [target]
    simp
  rw [hlhs, hrhs] at heval
  exact zero_ne_one heval
