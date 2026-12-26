import OMAStatements.S_mo_446551

open OMA.S_mo_446551 CategoryTheory

namespace OMA.P446551

/-- Functions of any number of variables. -/
abbrev Fn := Σ n, Aff n → ℂ

abbrev An' {n : ℕ} (f : Aff n → ℂ) : Prop := AnalyticOnNhd ℂ f Set.univ

/-! ### Analytic functions -/

theorem an_coord {n : ℕ} (i : Fin n) : An' (fun x : Aff n => x i) := fun x _ =>
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x

theorem an_const {n : ℕ} (a : ℂ) : An' (fun _ : Aff n => a) := fun _ _ => analyticAt_const

theorem an_comp {m n : ℕ} {f : Aff m → ℂ} (hf : An' f) {g : Fin m → Aff n → ℂ} (hg : ∀ i, An' (g i)) :
    An' (fun x => f (fun i => g i x)) := fun x _ =>
  AnalyticAt.comp (g := f) (f := fun x => fun i => g i x) (hf _ trivial) (AnalyticAt.pi fun i => hg i x trivial)

theorem an_deriv {n : ℕ} {f : Aff n → ℂ} (hf : An' f) (i : Fin n) :
    An' (fun x => fderiv ℂ f x (Pi.single i 1)) := fun x _ =>
  AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Aff n)) (f := fderiv ℂ f)
    (ContinuousLinearMap.analyticAt _ _) (hf.fderiv x trivial)

theorem an_add {n : ℕ} {f g : Aff n → ℂ} (hf : An' f) (hg : An' g) : An' (fun x => f x + g x) :=
  fun x _ => (hf x trivial).add (hg x trivial)

theorem an_mul {n : ℕ} {f g : Aff n → ℂ} (hf : An' f) (hg : An' g) : An' (fun x => f x * g x) :=
  fun x _ => (hf x trivial).mul (hg x trivial)

/-- The greatest theory. -/
def anT : FunctionTheory where
  fn n := {f | An' f}
  entire _ _ h := h
  const _ a := an_const a
  coord _ i := an_coord i
  add _ _ hf _ hg := an_add hf hg
  mul _ _ hf _ hg := an_mul hf hg
  comp _ _ _ hf _ hg := an_comp hf hg
  deriv _ _ hf i := an_deriv hf i

/-! ### Polynomials -/

theorem poly_an {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : An' (fun x => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using an_const (n := n) a
  | add p q hp hq => simpa using an_add hp hq
  | mul_X p i hp => simpa using an_mul hp (an_coord i)

theorem poly_deriv {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (i : Fin n) (x : Aff n) :
    fderiv ℂ (fun x => MvPolynomial.eval x P) x (Pi.single i 1) = MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h1 := (poly_an p x trivial).differentiableAt
    have h2 := (poly_an q x trivial).differentiableAt
    have h3 : (fun x => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by funext y; simp
    rw [h3, fderiv_fun_add h1 h2, add_apply, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    have h1 := (poly_an p x trivial).differentiableAt
    have h2 : HasFDerivAt (fun x : Aff n => x j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) x :=
      hasFDerivAt_apply j x
    have h3 : (fun x => MvPolynomial.eval x (p * MvPolynomial.X j)) =
        fun x => MvPolynomial.eval x p * x j := by funext y; simp
    rw [h3, (h1.hasFDerivAt.fun_mul h2).fderiv, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    simp only [add_apply, smul_apply, hp, smul_eq_mul, map_add, map_mul,
      MvPolynomial.eval_X, ContinuousLinearMap.proj_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne (Ne.symm hij)]; simp; ring

/-- The least theory. -/
def algT : FunctionTheory where
  fn n := {f | ∃ P : MvPolynomial (Fin n) ℂ, f = fun x => MvPolynomial.eval x P}
  entire := by rintro n _ ⟨P, rfl⟩; exact poly_an P
  const n a := ⟨MvPolynomial.C a, by funext x; simp⟩
  coord n i := ⟨MvPolynomial.X i, by funext x; simp⟩
  add := by rintro n _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩; exact ⟨P + Q, by funext x; simp⟩
  mul := by rintro n _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩; exact ⟨P * Q, by funext x; simp⟩
  comp := by
    rintro m n _ ⟨P, rfl⟩ g hg
    choose Q hQ using hg
    refine ⟨MvPolynomial.bind₁ Q P, ?_⟩
    funext x
    have h : (fun i => g i x) = fun i => MvPolynomial.eval x (Q i) := by funext i; rw [hQ i]
    show MvPolynomial.eval (fun i => g i x) P = _
    rw [h]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.eval_X, MvPolynomial.bind₁_X_right]
  deriv := by
    rintro n _ ⟨P, rfl⟩ i
    exact ⟨MvPolynomial.pderiv i P, by funext x; exact poly_deriv P i x⟩

theorem alg_le (T : FunctionTheory) : algT ≤ T := by
  rintro n _ ⟨P, rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa using T.const n a
  | add p q hp hq => simpa using T.add n _ hp _ hq
  | mul_X p i hp => simpa using T.mul n _ hp _ (T.coord n i)

theorem le_an (T : FunctionTheory) : T ≤ anT := fun n f hf => T.entire n f hf

/-! ### The closure of a set of functions, without constants -/

def sec (S : Set Fn) (n : ℕ) : Set (Aff n → ℂ) := {f | (⟨n, f⟩ : Fn) ∈ S}

theorem sec_countable {S : Set Fn} (hS : S.Countable) (n : ℕ) : (sec S n).Countable :=
  hS.preimage (f := fun f : Aff n → ℂ => (⟨n, f⟩ : Fn)) (fun a b h => eq_of_heq (Sigma.mk.inj h).2)

def base (G : Set Fn) : Set Fn :=
  (G ∪ Set.range (fun q : Σ n, Fin n => (⟨q.1, fun x => x q.2⟩ : Fn))) ∪
    {(⟨2, fun x => x 0 + x 1⟩ : Fn), (⟨2, fun x => x 0 * x 1⟩ : Fn)}

def cmp (n m : ℕ) (q : (Aff m → ℂ) × (Fin m → Aff n → ℂ)) : Fn := ⟨n, fun x => q.1 (fun i => q.2 i x)⟩

noncomputable def der (n : ℕ) (i : Fin n) (f : Aff n → ℂ) : Fn := ⟨n, fun x => fderiv ℂ f x (Pi.single i 1)⟩

def nxt (S : Set Fn) : Set Fn :=
  (S ∪ ⋃ n, ⋃ m, cmp n m '' (sec S m ×ˢ Set.pi Set.univ fun _ => sec S n)) ∪ ⋃ n, ⋃ i, der n i '' sec S n

def lev (G : Set Fn) : ℕ → Set Fn
  | 0 => base G
  | k + 1 => nxt (lev G k)

def cl (G : Set Fn) : Set Fn := ⋃ k, lev G k

theorem base_countable {G : Set Fn} (hG : G.Countable) : (base G).Countable :=
  (hG.union (Set.countable_range _)).union ((Set.finite_singleton _).insert _).countable

theorem nxt_countable {S : Set Fn} (hS : S.Countable) : (nxt S).Countable :=
  (hS.union (Set.countable_iUnion fun n => Set.countable_iUnion fun m =>
    ((sec_countable hS m).prod (Set.countable_univ_pi fun _ => sec_countable hS n)).image _)).union
    (Set.countable_iUnion fun n => Set.countable_iUnion fun _ => (sec_countable hS n).image _)

theorem cl_countable {G : Set Fn} (hG : G.Countable) : (cl G).Countable := by
  refine Set.countable_iUnion fun k => ?_
  induction k with
  | zero => exact base_countable hG
  | succ k ih => exact nxt_countable ih

theorem lev_mono (G : Set Fn) : Monotone (lev G) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl (Or.inl h)

theorem cl_gen {G : Set Fn} {g : Fn} (h : g ∈ G) : g ∈ cl G := Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl h)⟩

theorem cl_coord (G : Set Fn) {n : ℕ} (i : Fin n) : (⟨n, fun x => x i⟩ : Fn) ∈ cl G :=
  Set.mem_iUnion.2 ⟨0, Or.inl (Or.inr ⟨⟨n, i⟩, rfl⟩)⟩

theorem cl_add (G : Set Fn) : (⟨2, fun x => x 0 + x 1⟩ : Fn) ∈ cl G :=
  Set.mem_iUnion.2 ⟨0, Or.inr (Or.inl rfl)⟩

theorem cl_mul (G : Set Fn) : (⟨2, fun x => x 0 * x 1⟩ : Fn) ∈ cl G :=
  Set.mem_iUnion.2 ⟨0, Or.inr (Or.inr rfl)⟩

theorem cl_comp {G : Set Fn} {m n : ℕ} {f : Aff m → ℂ} (hf : (⟨m, f⟩ : Fn) ∈ cl G) {g : Fin m → Aff n → ℂ}
    (hg : ∀ i, (⟨n, g i⟩ : Fn) ∈ cl G) : (⟨n, fun x => f (fun i => g i x)⟩ : Fn) ∈ cl G := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hf
  choose b hb using fun i => Set.mem_iUnion.1 (hg i)
  set k := max a (Finset.univ.sup b) with hk
  have h1 : (⟨m, f⟩ : Fn) ∈ lev G k := lev_mono G (le_max_left _ _) ha
  have h2 : ∀ i, (⟨n, g i⟩ : Fn) ∈ lev G k := fun i =>
    lev_mono G ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) (hb i)
  refine Set.mem_iUnion.2 ⟨k + 1, Or.inl (Or.inr ?_)⟩
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, (f, g), ⟨h1, fun i _ => h2 i⟩, rfl⟩⟩

theorem cl_deriv {G : Set Fn} {n : ℕ} {f : Aff n → ℂ} (hf : (⟨n, f⟩ : Fn) ∈ cl G) (i : Fin n) :
    (⟨n, fun x => fderiv ℂ f x (Pi.single i 1)⟩ : Fn) ∈ cl G := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hf
  refine Set.mem_iUnion.2 ⟨a + 1, Or.inr ?_⟩
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨i, f, ha, rfl⟩⟩

theorem cl_sub {G : Set Fn} (T : FunctionTheory) (hG : ∀ g ∈ G, g.2 ∈ T.fn g.1) : ∀ g ∈ cl G, g.2 ∈ T.fn g.1 := by
  intro g hg
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
  clear hg
  induction k generalizing g with
  | zero =>
    rcases hk with (h | ⟨q, rfl⟩) | h
    · exact hG g h
    · exact T.coord _ _
    · rcases h with rfl | h
      · exact T.add 2 _ (T.coord 2 0) _ (T.coord 2 1)
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact T.mul 2 _ (T.coord 2 0) _ (T.coord 2 1)
  | succ k ih =>
    rcases hk with (h | h) | h
    · exact ih g h
    · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
      obtain ⟨m, ⟨f, q⟩, ⟨h1, h2⟩, rfl⟩ := Set.mem_iUnion.1 h
      exact T.comp m n f (ih _ h1) q (fun i => ih _ (h2 i trivial))
    · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, f, h1, rfl⟩ := Set.mem_iUnion.1 h
      exact T.deriv n f (ih _ h1) i

/-! ### Adding constants -/

/-- Functions obtained by inserting constants for the last variables. -/
def gfn (G : Set Fn) (n : ℕ) : Set (Aff n → ℂ) :=
  {f | ∃ (p : ℕ) (F : Aff (n + p) → ℂ), (⟨n + p, F⟩ : Fn) ∈ cl G ∧ ∃ c : Aff p, f = fun x => F (Fin.append x c)}

theorem gfn_const (G : Set Fn) (n : ℕ) (a : ℂ) : (fun _ => a) ∈ gfn G n :=
  ⟨1, fun y => y (Fin.natAdd n 0), cl_coord G _, fun _ => a, by funext x; exact (Fin.append_right x (fun _ : Fin 1 => a) 0).symm⟩

theorem gfn_cl {G : Set Fn} {n : ℕ} {F : Aff n → ℂ} (h : (⟨n, F⟩ : Fn) ∈ cl G) : F ∈ gfn G n := by
  refine ⟨0, fun y => F (fun i => y (Fin.castAdd 0 i)), cl_comp h fun i => cl_coord G _, fun i => i.elim0, ?_⟩
  funext x
  simp only [Fin.append_left]

theorem gfn_comp_cl {G : Set Fn} {N n : ℕ} {F : Aff N → ℂ} (hF : (⟨N, F⟩ : Fn) ∈ cl G) {h : Fin N → Aff n → ℂ}
    (hh : ∀ i, h i ∈ gfn G n) : (fun x => F (fun i => h i x)) ∈ gfn G n := by
  choose p Fi hFi c hc using hh
  let e := Fintype.equivFin (Σ i, Fin (p i))
  refine ⟨Fintype.card (Σ i, Fin (p i)), fun y => F (fun i => Fi i (fun j => y (Fin.addCases
      (motive := fun _ => Fin (n + Fintype.card (Σ i, Fin (p i))))
      (fun a => Fin.castAdd _ a) (fun b => Fin.natAdd n (e ⟨i, b⟩)) j))),
    cl_comp hF fun i => cl_comp (hFi i) fun j => cl_coord G _,
    fun k => (fun s : Σ i, Fin (p i) => c s.1 s.2) (e.symm k), ?_⟩
  funext x
  refine congrArg F (funext fun i => ?_)
  rw [hc i]
  refine congrArg (Fi i) (funext fun j => ?_)
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [Fin.addCases_left, Fin.append_left]
  · rw [Fin.addCases_right, Fin.append_right, Fin.append_right, Equiv.symm_apply_apply]

/-- The derivative of `Fin.append` in the first variables. -/
noncomputable def L (n p : ℕ) : Aff n →L[ℂ] Aff (n + p) :=
  ContinuousLinearMap.pi fun j => Fin.addCases (motive := fun _ => Aff n →L[ℂ] ℂ)
    (fun a => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) (fun _ => 0) j

theorem hasFDerivAt_append {n p : ℕ} (c : Aff p) (x : Aff n) :
    HasFDerivAt (fun x : Aff n => (Fin.append x c : Aff (n + p))) (L n p) x := by
  refine hasFDerivAt_pi.2 fun j => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [Fin.append_left, Fin.addCases_left]
    exact hasFDerivAt_apply a x
  · simp only [Fin.append_right, Fin.addCases_right]
    exact hasFDerivAt_const _ _

theorem L_single {n p : ℕ} (i : Fin n) : L n p (Pi.single i 1) = Pi.single (Fin.castAdd p i) 1 := by
  funext j
  unfold L
  rw [ContinuousLinearMap.pi_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [Fin.addCases_left, ContinuousLinearMap.proj_apply]
    by_cases h : a = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      intro h2; exact h (Fin.castAdd_injective _ _ h2)
  · rw [Fin.addCases_right, Pi.single_eq_of_ne]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega

theorem fderiv_append {n p : ℕ} {F : Aff (n + p) → ℂ} (hF : An' F) (c : Aff p) (x : Aff n) (i : Fin n) :
    fderiv ℂ (fun x => F (Fin.append x c)) x (Pi.single i 1) =
      fderiv ℂ F (Fin.append x c) (Pi.single (Fin.castAdd p i) 1) := by
  have h1 := (hF (Fin.append x c) trivial).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun x => F (Fin.append x c)) ((fderiv ℂ F (Fin.append x c)).comp (L n p)) x :=
    HasFDerivAt.comp x h1 (hasFDerivAt_append c x)
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, L_single]

theorem cl_an {G : Set Fn} (hG : ∀ g ∈ G, An' g.2) {n : ℕ} {F : Aff n → ℂ} (h : (⟨n, F⟩ : Fn) ∈ cl G) : An' F :=
  cl_sub anT hG _ h

theorem append_split {n p : ℕ} (x : Aff n) (c : Aff p) (j : Fin (n + p)) : Fin.append x c j =
    (Fin.addCases (motive := fun _ => Aff n → ℂ) (fun a => fun x => x a) (fun b => fun _ => c b) j) x := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [Fin.addCases_left, Fin.append_left]
  · rw [Fin.addCases_right, Fin.append_right]

theorem gfn_sub {G : Set Fn} (T : FunctionTheory) (hG : ∀ g ∈ G, g.2 ∈ T.fn g.1) (n : ℕ) : gfn G n ⊆ T.fn n := by
  rintro _ ⟨p, F, hF, c, rfl⟩
  have h := T.comp (n + p) n F (cl_sub T hG _ hF)
    (fun j => Fin.addCases (motive := fun _ => Aff n → ℂ) (fun a => fun x => x a) (fun b => fun _ => c b) j)
    (fun j => by
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.addCases_left]; exact T.coord n a
      · rw [Fin.addCases_right]; exact T.const n _)
  have h2 : (fun x => F (Fin.append x c)) = fun x => F (fun j =>
      (Fin.addCases (motive := fun _ => Aff n → ℂ) (fun a => fun x => x a) (fun b => fun _ => c b) j) x) := by
    funext x
    exact congrArg F (funext fun j => append_split x c j)
  rw [h2]; exact h

/-- The theory generated by a set of entire functions. -/
def genT (G : Set Fn) (hG : ∀ g ∈ G, An' g.2) : FunctionTheory where
  fn n := gfn G n
  entire n f hf := gfn_sub anT hG n hf
  const n a := gfn_const G n a
  coord n i := gfn_cl (cl_coord G i)
  add n f hf g hg := by
    have h := gfn_comp_cl (cl_add G) (h := ![f, g]) (by
      intro i; fin_cases i
      · exact hf
      · exact hg)
    exact h
  mul n f hf g hg := by
    have h := gfn_comp_cl (cl_mul G) (h := ![f, g]) (by
      intro i; fin_cases i
      · exact hf
      · exact hg)
    exact h
  comp := by
    rintro m n _ ⟨p, F, hF, c, rfl⟩ g hg
    have h := gfn_comp_cl hF
      (h := fun j => Fin.addCases (motive := fun _ => Aff n → ℂ) (fun a => g a) (fun b => fun _ => c b) j) (by
        intro j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp only [Fin.addCases_left]; exact hg a
        · simp only [Fin.addCases_right]; exact gfn_const G n _)
    have h2 : (fun x => F (Fin.append (fun i => g i x) c)) = fun x => F (fun j =>
        (Fin.addCases (motive := fun _ => Aff n → ℂ) (fun a => g a) (fun b => fun _ => c b) j) x) := by
      funext x
      refine congrArg F (funext fun j => ?_)
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.addCases_left, Fin.append_left]
      · rw [Fin.addCases_right, Fin.append_right]
    show (fun x => F (Fin.append (fun i => g i x) c)) ∈ gfn G n
    rw [h2]; exact h
  deriv := by
    rintro n _ ⟨p, F, hF, c, rfl⟩ i
    exact ⟨p, _, cl_deriv hF (Fin.castAdd p i), c, by funext x; exact fderiv_append (cl_an hG hF) c x i⟩

theorem genT_gen (G : Set Fn) (hG : ∀ g ∈ G, An' g.2) : GeneratedBy (genT G hG) G :=
  ⟨fun _ hg => gfn_cl (cl_gen hg), fun T' h n => gfn_sub T' h n⟩

/-! ### Power series with prescribed derivatives -/

noncomputable def ser (a : ℕ → ℂ) (s : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, a (k + s) * z ^ k / (k.factorial : ℂ)

theorem ser_zero (a : ℕ → ℂ) (s : ℕ) : ser a s 0 = a s := by
  unfold ser
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

theorem ser_deriv {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (s : ℕ) (z : ℂ) : HasDerivAt (ser a s) (ser a (s + 1) z) z := by
  set R : ℝ := ‖z‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  let u : ℕ → ℝ := fun k => k * R ^ (k - 1) / k.factorial
  let g' : ℕ → ℂ → ℂ := fun k y => a (k + s) * (k * y ^ (k - 1)) / (k.factorial : ℂ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial R).congr fun k => ?_
    simp only [u, Nat.add_sub_cancel, Nat.factorial_succ]
    have : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hb : ∀ k y, y ∈ Metric.ball (0 : ℂ) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
    simp only [g', u, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ‖a (k + s)‖ * ((k : ℝ) * ‖y‖ ^ (k - 1)) ≤ 1 * ((k : ℝ) * R ^ (k - 1)) := by
          gcongr
          exact ha _
      _ = _ := one_mul _
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [hR]
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k y => a (k + s) * y ^ k / (k.factorial : ℂ)) (g' := g') hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun k y _ => ((hasDerivAt_pow k y).const_mul _).div_const _) hb (Metric.mem_ball_self hR0)
    (hasSum_single 0 (fun k hk => by simp [hk])).summable hz
  refine h.congr_deriv ?_
  have hs : Summable fun k => g' k z := Summable.of_norm_bounded hu fun k => hb k z hz
  rw [hs.tsum_eq_zero_add]
  unfold ser
  have h0 : g' 0 z = 0 := by simp [g']
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  simp only [g', Nat.add_sub_cancel, Nat.factorial_succ]
  have h1 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [show k + 1 + s = k + (s + 1) by ring]
  push_cast
  field_simp

/-- The derivative of a function of one variable. -/
noncomputable def d1 (f : Aff 1 → ℂ) : Aff 1 → ℂ := fun x => fderiv ℂ f x (Pi.single 0 1)

theorem d1_ser {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (k : ℕ) :
    d1^[k] (fun x => ser a 0 (x 0)) = fun x => ser a k (x 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    have h2 : HasFDerivAt (fun x : Aff 1 => x 0) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) x :=
      hasFDerivAt_apply 0 x
    have h := (ser_deriv ha k (x 0)).comp_hasFDerivAt x h2
    have h3 : HasFDerivAt (fun x : Aff 1 => ser a k (x 0))
      (ser a (k + 1) (x 0) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) x := h
    unfold d1
    rw [h3.fderiv]
    simp

theorem ser_an {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) : An' (fun x : Aff 1 => ser a 0 (x 0)) := fun x _ => by
  have h : Differentiable ℂ (ser a 0) := fun z => (ser_deriv ha 0 z).differentiableAt
  exact AnalyticAt.comp (g := ser a 0) (f := fun x : Aff 1 => x 0) (h.analyticAt _) (an_coord 0 x trivial)

/-! ### Countably many functions do not generate everything -/

/-- The derivative in the first variable. -/
noncomputable def dd (p : ℕ) (F : Aff (1 + p) → ℂ) : Aff (1 + p) → ℂ :=
  fun y => fderiv ℂ F y (Pi.single (Fin.castAdd p 0) 1)

theorem dd_cl {G : Set Fn} {p : ℕ} {F : Aff (1 + p) → ℂ} (h : (⟨1 + p, F⟩ : Fn) ∈ cl G) (k : ℕ) :
    (⟨1 + p, (dd p)^[k] F⟩ : Fn) ∈ cl G := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact cl_deriv ih _

theorem d1_append {G : Set Fn} (hG : ∀ g ∈ G, An' g.2) {p : ℕ} {F : Aff (1 + p) → ℂ} (h : (⟨1 + p, F⟩ : Fn) ∈ cl G)
    (c : Aff p) (k : ℕ) : d1^[k] (fun x => F (Fin.append x c)) = fun x => (dd p)^[k] F (Fin.append x c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    exact fderiv_append (cl_an hG (dd_cl h k)) c x 0

/-- The jets at the origin, as a function of the constants. -/
noncomputable def jet (p : ℕ) (F : Aff (1 + p) → ℂ) (b : Fin (p + 1) → ℕ) (c : Aff p) : Fin (p + 1) → ℂ :=
  fun i => (dd p)^[b i] F (Fin.append (0 : Aff 1) c)

theorem jet_miss {G : Set Fn} (hG : ∀ g ∈ G, An' g.2) {p : ℕ} {F : Aff (1 + p) → ℂ}
    (h : (⟨1 + p, F⟩ : Fn) ∈ cl G) (b : Fin (p + 1) → ℕ) :
    ∃ τ : Fin (p + 1) → ℂ, (∀ i, ‖τ i‖ ≤ 1) ∧ ∀ c, jet p F b c ≠ τ := by
  have h1 : ContDiff ℝ 1 (jet p F b) := by
    refine contDiff_pi.2 fun i => ?_
    have h2 : An' (fun c : Aff p => (dd p)^[b i] F (Fin.append (0 : Aff 1) c)) := by
      have h3 := an_comp (n := p) (cl_an hG (dd_cl h (b i)))
        (g := fun j c => (Fin.append (0 : Aff 1) c : Aff (1 + p)) j) (fun j => by
          refine Fin.addCases (fun a => ?_) (fun a => ?_) j
          · simp only [Fin.append_left]; exact an_const _
          · simp only [Fin.append_right]; exact an_coord a)
      exact h3
    exact (h2.contDiff (n := 1)).restrict_scalars ℝ
  have h4 := h1.dense_compl_range_of_finrank_lt_finrank (by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])
  obtain ⟨τ, hτ1, hτ2⟩ := h4.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball (x := (0 : Fin (p + 1) → ℂ)).2 one_pos)
  refine ⟨τ, fun i => ?_, fun c hc => hτ1 ⟨c, hc⟩⟩
  have h5 : ‖τ‖ < 1 := by simpa using hτ2
  exact (norm_le_pi_norm τ i).trans h5.le

theorem diag {G : Set Fn} (hc : G.Countable) (hG : ∀ g ∈ G, An' g.2) : ∃ f : Aff 1 → ℂ, An' f ∧ f ∉ gfn G 1 := by
  let P : Set (Σ p, Aff (1 + p) → ℂ) := {q | (⟨1 + q.1, q.2⟩ : Fn) ∈ cl G}
  have hP : P.Countable := by
    refine (cl_countable hc).preimage (f := fun q : Σ p, Aff (1 + p) → ℂ => (⟨1 + q.1, q.2⟩ : Fn)) ?_
    rintro ⟨p, F⟩ ⟨p', F'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : p = p' := by omega
    subst h3
    rw [eq_of_heq h2]
  have hP0 : P.Nonempty := ⟨⟨0, fun x => x 0⟩, cl_coord G _⟩
  obtain ⟨φ, hφ⟩ := hP.exists_eq_range hP0
  have hφ' : ∀ j, (⟨1 + (φ j).1, (φ j).2⟩ : Fn) ∈ cl G := fun j => by
    have : φ j ∈ P := hφ ▸ Set.mem_range_self j
    exact this
  choose τ hτ1 hτ2 using fun j => jet_miss hG (hφ' j) (fun i => Nat.pair j i)
  let a : ℕ → ℂ := fun k => if h : k.unpair.2 < (φ k.unpair.1).1 + 1 then τ k.unpair.1 ⟨k.unpair.2, h⟩ else 0
  have ha : ∀ k, ‖a k‖ ≤ 1 := by
    intro k
    simp only [a]
    split_ifs with h
    · exact hτ1 _ _
    · simp
  have hav : ∀ j (i : Fin ((φ j).1 + 1)), a (Nat.pair j i) = τ j i := by
    intro j i
    have key : ∀ (j' : ℕ) (i' : ℕ), j' = j → i' = (i : ℕ) →
        (if h : i' < (φ j').1 + 1 then τ j' ⟨i', h⟩ else 0) = τ j i := by
      rintro j' i' rfl rfl
      rw [dif_pos i.2]
    exact key _ _ (by rw [Nat.unpair_pair]) (by rw [Nat.unpair_pair])
  refine ⟨fun x => ser a 0 (x 0), ser_an ha, ?_⟩
  rintro ⟨p, F, hF, c, hf⟩
  have hmem : (⟨p, F⟩ : Σ p, Aff (1 + p) → ℂ) ∈ Set.range φ := hφ ▸ hF
  obtain ⟨j, hj⟩ := hmem
  have h1 : ∀ k, a k = (dd p)^[k] F (Fin.append (0 : Aff 1) c) := by
    intro k
    have h2 := congrFun (d1_ser ha k) 0
    rw [hf, d1_append hG hF c k] at h2
    exact (ser_zero a k).symm.trans h2.symm
  have hτ := hτ2 j
  have hv := hav j
  generalize τ j = t at hτ hv
  revert t
  rw [hj]
  intro t hτ hv
  apply hτ c
  funext i
  rw [← hv i, h1]
  rfl

/-! ### The exponential function -/

theorem exp_an : An' (fun x : Aff 1 => Complex.exp (x 0)) := fun x _ =>
  AnalyticAt.comp (g := Complex.exp) (f := fun x : Aff 1 => x 0) (Complex.differentiable_exp.analyticAt _)
    (an_coord 0 x trivial)

theorem exp_not_poly (P : MvPolynomial (Fin 1) ℂ) : (fun x : Aff 1 => Complex.exp (x 0)) ≠ fun x => MvPolynomial.eval x P := by
  intro h
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (z : ℂ),
      Polynomial.eval z (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) Q) =
        MvPolynomial.eval (fun _ => z) Q := by
    intro Q z
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_X]
  set q := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) P with hq
  have hexp : ∀ z, Polynomial.eval z q = Complex.exp z := by
    intro z
    rw [hq, key]
    exact (congrFun h (fun _ => z)).symm
  have hinj : Function.Injective fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I) := by
    intro m n hmn
    have h0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    exact_mod_cast mul_right_cancel₀ h0 hmn
  have h1 : q = 1 := by
    refine Polynomial.eq_of_infinite_eval_eq q 1 ((Set.infinite_of_injective_forall_mem hinj) fun n => ?_)
    show Polynomial.eval _ q = Polynomial.eval _ 1
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, Polynomial.eval_one]
  have h2 := hexp (Real.log 2 : ℝ)
  rw [h1, Polynomial.eval_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num)] at h2
  norm_num at h2

/-! ### Chains -/

theorem gen_lt_an {G : Set Fn} (hc : G.Countable) (hG : ∀ g ∈ G, An' g.2) : genT G hG < anT := by
  refine lt_of_le_of_ne (le_an _) fun h => ?_
  obtain ⟨f, hf, hf'⟩ := diag hc hG
  have h2 : f ∈ (genT G hG).fn 1 := by rw [h]; exact hf
  exact hf' h2

theorem gen_mono {G G' : Set Fn} (hG : ∀ g ∈ G, An' g.2) (hG' : ∀ g ∈ G', An' g.2) (h : G ⊆ G') :
    genT G hG ≤ genT G' hG' :=
  (genT_gen G hG).2 _ fun g hg => (genT_gen G' hG').1 g (h hg)

theorem gen_lt {G G' : Set Fn} (hG : ∀ g ∈ G, An' g.2) (hG' : ∀ g ∈ G', An' g.2) (h : G ⊆ G') {f : Aff 1 → ℂ}
    (hf : f ∉ gfn G 1) (hf' : (⟨1, f⟩ : Fn) ∈ G') : genT G hG < genT G' hG' := by
  refine lt_of_le_of_ne (gen_mono hG hG' h) fun he => hf ?_
  have h2 : f ∈ (genT G' hG').fn 1 := (genT_gen G' hG').1 _ hf'
  rw [← he] at h2
  exact h2

theorem insert_an {G : Set Fn} (hG : ∀ g ∈ G, An' g.2) {f : Aff 1 → ℂ} (hf : An' f) :
    ∀ g ∈ insert (⟨1, f⟩ : Fn) G, An' g.2 := by
  rintro g (rfl | h)
  · exact hf
  · exact hG g h

/-- Countable sets of entire functions. -/
def GG := {G : Set Fn // G.Countable ∧ ∀ g ∈ G, An' g.2}

noncomputable def ext (G : GG) : GG :=
  ⟨insert ⟨1, (diag G.2.1 G.2.2).choose⟩ G.1, G.2.1.insert _, insert_an G.2.2 (diag G.2.1 G.2.2).choose_spec.1⟩

noncomputable def chain : ℕ → GG
  | 0 => ⟨∅, Set.countable_empty, fun _ h => h.elim⟩
  | k + 1 => ext (chain k)

theorem chain_exists : ∃ (C : ℕ → FunctionTheory) (D : FunctionTheory),
    C 0 = algT ∧ StrictMono C ∧ (∀ k, C k < D) ∧ D < anT := by
  have hU : ∀ g ∈ ⋃ k, (chain k).1, An' g.2 := by
    intro g hg
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
    exact (chain k).2.2 g hk
  have hlt : ∀ k, genT (chain k).1 (chain k).2.2 < genT (chain (k + 1)).1 (chain (k + 1)).2.2 := fun k =>
    gen_lt _ _ (Set.subset_insert _ _) (diag (chain k).2.1 (chain k).2.2).choose_spec.2 (Set.mem_insert _ _)
  refine ⟨fun k => genT (chain k).1 (chain k).2.2, genT _ hU, ?_, strictMono_nat_of_lt_succ hlt, fun k => ?_,
    gen_lt_an (Set.countable_iUnion fun k => (chain k).2.1) hU⟩
  · exact le_antisymm ((genT_gen _ _).2 _ fun _ h => h.elim) (alg_le _)
  · exact (hlt k).trans_le (gen_mono _ _ (Set.subset_iUnion (fun k => (chain k).1) (k + 1)))

/-! ### The inclusion functors -/

/-- Affine space as a space of `T`. -/
def aff (T : FunctionTheory) (n : ℕ) : Space T := ⟨n, Set.univ, ∅, Set.empty_subset _, by simp⟩

theorem hom_ext {T : FunctionTheory} {X Y : Space T} (f g : Space.Hom X Y) (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem inc_faithful {T T' : FunctionTheory} (h : T ≤ T') : (inc h).Faithful where
  map_injective := by
    intro X Y f g hfg
    apply hom_ext
    exact congrArg (fun k : (inc h).obj X ⟶ (inc h).obj Y => Space.Hom.toFun k) hfg

theorem inc_inj {T T' : FunctionTheory} (h : T ≤ T') : Function.Injective (inc h).obj := by
  rintro ⟨n, X, hX⟩ ⟨m, Y, hY⟩ hXY
  have h1 : n = m := congrArg Space.dim hXY
  subst h1
  have h2 : X = Y := by
    simpa [inc] using hXY
  subst h2
  rfl

theorem inc_full {T T' : FunctionTheory} (h : T ≤ T') (hf : (inc h).Full) : T = T' := by
  refine le_antisymm h fun n f hfT => ?_
  let φ : (inc h).obj (aff T n) ⟶ (inc h).obj (aff T 1) :=
    ⟨fun x => ⟨fun _ => f x.1, trivial⟩, fun _ => f, fun _ => hfT, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := hf.map_surjective φ
  obtain ⟨g, hg, hg'⟩ := ψ.isRestr
  have h1 : ψ.toFun = φ.toFun :=
    congrArg (fun k : (inc h).obj (aff T n) ⟶ (inc h).obj (aff T 1) => Space.Hom.toFun k) hψ
  have h2 : f = g (0 : Fin 1) := by
    funext x
    have h3 := hg' ⟨x, trivial⟩ (0 : Fin 1)
    rw [h1] at h3
    exact h3
  rw [h2]
  exact hg (0 : Fin 1)

end OMA.P446551

open OMA.P446551

theorem OMA.solution : type_of% @OMA.S_mo_446551.main := by
  refine ⟨algT, anT, fun n f => Iff.rfl, fun n f => Iff.rfl, fun T => ⟨alg_le T, le_an T⟩,
    fun T T' h => ⟨inc_faithful h, inc_inj h, inc_full h⟩, ?_, ?_, chain_exists⟩
  · have hG : ∀ g ∈ ({⟨1, fun x => Complex.exp (x 0)⟩} : Set Fn), An' g.2 := by
      rintro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact exp_an
    refine ⟨genT _ hG, genT_gen _ hG, lt_of_le_of_ne (alg_le _) fun h => ?_, gen_lt_an (Set.countable_singleton _) hG⟩
    have h1 : (fun x : Aff 1 => Complex.exp (x 0)) ∈ algT.fn 1 := by
      rw [h]; exact (genT_gen _ hG).1 _ rfl
    obtain ⟨P, hP⟩ := h1
    exact exp_not_poly P hP
  · intro G hc hG
    obtain ⟨f, hf, hf'⟩ := diag hc hG
    exact ⟨genT G hG, genT_gen G hG, gen_lt_an hc hG, f, genT _ (insert_an hG hf), genT_gen _ _,
      gen_lt _ _ (Set.subset_insert _ _) hf' (Set.mem_insert _ _), gen_lt_an (hc.insert _) _⟩
