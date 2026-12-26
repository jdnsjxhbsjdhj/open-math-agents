import OMAStatements.S_mo_365414

open CategoryTheory

namespace W365414

variable {R : Type} [Ring R]

abbrev Cx (R : Type) [Ring R] : Type 1 := CochainComplex (ModuleCat.{0} R) ℤ

/-- Differentials and components as linear maps. -/
abbrev D (A : Cx R) (i j : ℤ) : A.X i →ₗ[R] A.X j := (A.d i j).hom
abbrev F {A B : Cx R} (f : A ⟶ B) (i : ℤ) : A.X i →ₗ[R] B.X i := (f.f i).hom

lemma DD (A : Cx R) (i j k : ℤ) (x : A.X i) : D A j k (D A i j x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.d_comp_d i j k)) x

lemma FD {A B : Cx R} (f : A ⟶ B) (i j : ℤ) (x : A.X i) : D B i j (F f i x) = F f j (D A i j x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i j)) x

/-! ### Cohomology by elements -/

lemma cyc (A : Cx R) {i j : ℤ} (h : i + 1 = j) (x : A.X i) (hx : D A i j x = 0) :
    ∃ c : A.cycles i, A.iCycles i c = x := by
  let k : ModuleCat.of R (LinearMap.ker (D A i j)) ⟶ A.X i := ModuleCat.ofHom (LinearMap.ker (D A i j)).subtype
  have hk : k ≫ A.d i j = 0 := by
    ext y; exact y.2
  have hn : (ComplexShape.up ℤ).next i = j := (ComplexShape.up ℤ).next_eq' h
  refine ⟨A.liftCycles k j hn hk ⟨x, hx⟩, ?_⟩
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.liftCycles_i k j hn hk)) (⟨x, hx⟩ : LinearMap.ker (D A i j))

lemma cyc_d (A : Cx R) (i j : ℤ) (c : A.cycles i) : D A i j (A.iCycles i c) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.iCycles_d i j)) c

lemma cyc_inj (A : Cx R) (i : ℤ) : Function.Injective (A.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

lemma pi_surj (A : Cx R) (i : ℤ) : Function.Surjective (A.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

lemma pi_zero (A : Cx R) {h i : ℤ} (e : h + 1 = i) (c : A.cycles i) :
    A.homologyπ i c = 0 ↔ ∃ w, D A h i w = A.iCycles i c := by
  have hp : (ComplexShape.up ℤ).prev i = h := (ComplexShape.up ℤ).prev_eq' e
  have ex : (ShortComplex.mk (A.toCycles h i) (A.homologyπ i) (A.toCycles_comp_homologyπ h i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (A.homologyIsCokernel h i hp)
  have ti : ∀ w, A.iCycles i (A.toCycles h i w) = D A h i w := fun w =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.toCycles_i h i)) w
  constructor
  · intro hc
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex c hc
    exact ⟨w, by rw [← ti]; exact congrArg _ hw⟩
  · rintro ⟨w, hw⟩
    rw [← ti] at hw
    rw [← cyc_inj A i hw]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.toCycles_comp_homologyπ h i)) w

/-- `f` is injective on cohomology in degree `i`. -/
def Inj {A B : Cx R} (f : A ⟶ B) (h i j : ℤ) : Prop :=
  ∀ x, D A i j x = 0 → (∃ w, D B h i w = F f i x) → ∃ v, D A h i v = x

/-- `f` is surjective on cohomology in degree `i`. -/
def Sur {A B : Cx R} (f : A ⟶ B) (h i j : ℤ) : Prop :=
  ∀ y, D B i j y = 0 → ∃ x, D A i j x = 0 ∧ ∃ w, D B h i w = F f i x - y

lemma qi_iff {A B : Cx R} (f : A ⟶ B) {h i j : ℤ} (e : h + 1 = i) (e' : i + 1 = j) :
    QuasiIsoAt f i ↔ Inj f h i j ∧ Sur f h i j := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have nat : ∀ c, HomologicalComplex.homologyMap f i (A.homologyπ i c) =
      B.homologyπ i (HomologicalComplex.cyclesMap f i c) := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality f i)) c
  have ci : ∀ c, B.iCycles i (HomologicalComplex.cyclesMap f i c) = F f i (A.iCycles i c) := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i f i)) c
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · rintro x hx ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := cyc A e' x hx
      rw [← pi_zero A e]
      apply hi
      rw [nat, map_zero, pi_zero B e]
      exact ⟨w, by rw [ci, hw]⟩
    · intro y hy
      obtain ⟨c, rfl⟩ := cyc B e' y hy
      obtain ⟨a, ha⟩ := hs (B.homologyπ i c)
      obtain ⟨a, rfl⟩ := pi_surj A i a
      refine ⟨A.iCycles i a, cyc_d A i j a, ?_⟩
      have h0 : B.homologyπ i (HomologicalComplex.cyclesMap f i a - c) = 0 := by
        rw [map_sub, ← nat, ha, sub_self]
      obtain ⟨w, hw⟩ := (pi_zero B e _).1 h0
      exact ⟨w, by rw [hw, map_sub, ci]⟩
  · rintro ⟨hi, hs⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨c, rfl⟩ := pi_surj A i a
      rw [nat, pi_zero B e, ci] at ha
      rw [pi_zero A e]
      exact hi _ (cyc_d A i j c) ha
    · intro b
      obtain ⟨c, rfl⟩ := pi_surj B i b
      obtain ⟨x, hx, w, hw⟩ := hs _ (cyc_d B i j c)
      obtain ⟨a, rfl⟩ := cyc A e' x hx
      refine ⟨A.homologyπ i a, ?_⟩
      rw [nat, ← sub_eq_zero, ← map_sub, pi_zero B e]
      exact ⟨w, by rw [hw, map_sub, ci]⟩

lemma ex_iff (A : Cx R) {h i j : ℤ} (e : h + 1 = i) (e' : i + 1 = j) (H : A.ExactAt i) (x : A.X i)
    (hx : D A i j x = 0) : ∃ v, D A h i v = x := by
  rw [A.exactAt_iff' h i j ((ComplexShape.up ℤ).prev_eq' e) ((ComplexShape.up ℤ).next_eq' e')] at H
  exact (ShortComplex.moduleCat_exact_iff _).1 H x hx

/-! ### Change of index -/

open Classical in
/-- Transport along an equality of degrees, zero if the degrees differ. -/
noncomputable def cast (A : Cx R) (i j : ℤ) : A.X i →ₗ[R] A.X j :=
  if h : i = j then (A.XIsoOfEq h).hom.hom else 0

lemma cast_self (A : Cx R) (i : ℤ) (x : A.X i) : cast A i i x = x := by
  rw [cast, dif_pos rfl]; rfl

lemma cast_ne (A : Cx R) {i j : ℤ} (h : i ≠ j) : cast A i j = 0 := by rw [cast, dif_neg h]

/-- Transport of a family. -/
lemma cast_fam (A : Cx R) {i j : ℤ} (h : i = j) (g : ∀ k, A.X k) : cast A i j (g i) = g j := by
  subst h; exact cast_self A i _

lemma cast_cast (A : Cx R) {i j k : ℤ} (h : i = j) (x : A.X i) : cast A j k (cast A i j x) = cast A i k x := by
  subst h; rw [cast_self]

lemma d_cast (A : Cx R) {i j : ℤ} (h : i = j) (k : ℤ) (x : A.X i) : D A j k (cast A i j x) = D A i k x := by
  subst h; rw [cast_self]

lemma F_cast {A B : Cx R} (f : A ⟶ B) {i j : ℤ} (h : i = j) (x : A.X i) :
    F f j (cast A i j x) = cast B i j (F f i x) := by
  subst h; rw [cast_self, cast_self]

/-! ### The homotopy limit -/

variable (K : ℕ → Cx R) (π : ∀ n, K (n + 1) ⟶ K n)

abbrev LX (i : ℤ) : Type := (∀ n, (K n).X i) × (∀ n, (K n).X (i - 1))

/-- The difference of consecutive terms. -/
noncomputable def df (i : ℤ) : (∀ n, (K n).X i) →ₗ[R] (∀ n, (K n).X i) :=
  LinearMap.pi fun n => F (π n) i ∘ₗ LinearMap.proj (R := R) (φ := fun n => (K n).X i) (n + 1) -
    LinearMap.proj (R := R) (φ := fun n => (K n).X i) n

lemma df_apply (i : ℤ) (x : ∀ n, (K n).X i) (n : ℕ) : df K π i x n = F (π n) i (x (n + 1)) - x n := rfl

noncomputable def Ld (i j : ℤ) : LX K i →ₗ[R] LX K j :=
  LinearMap.prod
    (LinearMap.pi fun n => D (K n) i j ∘ₗ LinearMap.proj n ∘ₗ LinearMap.fst R _ _)
    (LinearMap.pi fun n => cast (K n) i (j - 1) ∘ₗ LinearMap.proj n ∘ₗ df K π i ∘ₗ LinearMap.fst R _ _ -
      D (K n) (i - 1) (j - 1) ∘ₗ LinearMap.proj n ∘ₗ LinearMap.snd R _ _)

lemma Ld_fst (i j : ℤ) (z : LX K i) (n : ℕ) : (Ld K π i j z).1 n = D (K n) i j (z.1 n) := rfl

lemma Ld_snd (i j : ℤ) (z : LX K i) (n : ℕ) : (Ld K π i j z).2 n =
    cast (K n) i (j - 1) (F (π n) i (z.1 (n + 1)) - z.1 n) - D (K n) (i - 1) (j - 1) (z.2 n) := rfl

lemma Ld_Ld (i j k : ℤ) (h : i + 1 = j) (h' : j + 1 = k) (z : LX K i) : Ld K π j k (Ld K π i j z) = 0 := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · rw [Ld_fst, Ld_fst, DD]; rfl
  · rw [Ld_snd, Ld_fst, Ld_fst, Ld_snd, map_sub (D (K n) (j - 1) (k - 1)), DD, sub_zero,
      d_cast (K n) (by omega : i = j - 1)]
    have h1 : j = k - 1 := by omega
    subst h1
    rw [cast_self, ← FD, ← map_sub, sub_self]
    rfl

noncomputable def L : Cx R where
  X i := ModuleCat.of R (LX K i)
  d i j := ModuleCat.ofHom (Ld K π i j)
  shape i j h := by
    have h : i + 1 ≠ j := h
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : LX K i) => ?_)
    change Ld K π i j z = 0
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · change (Ld K π i j z).1 n = 0
      rw [Ld_fst, D, (K n).shape i j h]; rfl
    · change (Ld K π i j z).2 n = 0
      rw [Ld_snd, cast_ne (K n) (by omega : i ≠ j - 1), D,
        (K n).shape (i - 1) (j - 1) (by change i - 1 + 1 ≠ j - 1; omega)]
      simp
  d_comp_d' i j k h h' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : LX K i) => ?_)
    exact Ld_Ld K π i j k h h' z

noncomputable def p (n : ℕ) : L K π ⟶ K n where
  f i := ModuleCat.ofHom (LinearMap.proj n ∘ₗ LinearMap.fst R _ _)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun (_ : LX K i) => rfl)

lemma F_p (n : ℕ) (i : ℤ) (z : LX K i) : F (p K π n) i z = z.1 n := rfl

noncomputable def ho (n : ℕ) (i j : ℤ) : (L K π).X i ⟶ (K n).X j :=
  ModuleCat.ofHom (cast (K n) (i - 1) j ∘ₗ LinearMap.proj n ∘ₗ LinearMap.snd R (∀ n, (K n).X i)
    (∀ n, (K n).X (i - 1)))

noncomputable def hp (n : ℕ) : Homotopy (p K π (n + 1) ≫ π n) (p K π n) where
  hom := ho K π n
  zero i j h := by
    have h : j + 1 ≠ i := h
    rw [ho, cast_ne (K n) (by omega : i - 1 ≠ j), LinearMap.zero_comp]
    rfl
  comm i := by
    rw [dNext_eq (ho K π n) (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq (ho K π n) (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : LX K i) => ?_)
    change F (π n) i (z.1 (n + 1)) = cast (K n) (i + 1 - 1) i ((Ld K π i (i + 1) z).2 n) +
      D (K n) (i - 1) i (cast (K n) (i - 1) (i - 1) (z.2 n)) + z.1 n
    rw [Ld_snd, map_sub, cast_cast (K n) (by omega : i = i + 1 - 1), cast_self, cast_self,
      cast_fam (K n) (by omega : i + 1 - 1 = i) (fun k => D (K n) (i - 1) k (z.2 n))]
    abel

/-! ### Cohomology of the limit -/

/-- A sequence with prescribed term at `N` and prescribed relations between consecutive terms. -/
lemma seq (N : ℕ) : ∀ (S : ℕ → Type) (r : ∀ n, S n → S (n + 1) → Prop) (_ : ∀ n b, ∃ a, r n a b)
    (_ : ∀ n, N ≤ n → ∀ a, ∃ b, r n a b) (c : S N), ∃ x : ∀ n, S n, x N = c ∧ ∀ n, r n (x n) (x (n + 1)) := by
  induction N with
  | zero =>
    intro S r _ hu c
    choose g hg using fun n a => hu n (Nat.zero_le n) a
    exact ⟨fun n => Nat.rec c (fun n a => g n a) n, rfl, fun n => hg n _⟩
  | succ N ih =>
    intro S r hd hu c
    obtain ⟨x, hx, hr⟩ := ih (fun n => S (n + 1)) (fun n => r (n + 1)) (fun n => hd (n + 1))
      (fun n hn => hu (n + 1) (by omega)) c
    obtain ⟨a, ha⟩ := hd 0 (x 0)
    refine ⟨fun n => match n with
      | 0 => a
      | n + 1 => x n, hx, ?_⟩
    intro n
    cases n with
    | zero => exact ha
    | succ n => exact hr n

lemma p_qi (hE : ∀ (n : ℕ) (i : ℤ), i < -(n : ℤ) → (K n).ExactAt i)
    (hQ : ∀ (n : ℕ) (i : ℤ), -(n : ℤ) ≤ i → QuasiIsoAt (π n) i) (N : ℕ) (i : ℤ) (hi : -(N : ℤ) ≤ i) :
    QuasiIsoAt (p K π N) i := by
  have e : i - 1 + 1 = i := by omega
  have e2 : i - 1 - 1 + 1 = i - 1 := by omega
  have e3 : i = i + 1 - 1 := by omega
  rw [qi_iff _ e rfl]
  constructor
  · -- injectivity
    rintro (z : LX K i) hz ⟨w, hw⟩
    have hz : Ld K π i (i + 1) z = 0 := hz
    have hw : D (K N) (i - 1) i w = z.1 N := hw
    have h1 : ∀ n, D (K n) i (i + 1) (z.1 n) = 0 := fun n => by
      rw [← Ld_fst K π, hz]; rfl
    have h2 : ∀ n, F (π n) i (z.1 (n + 1)) - z.1 n = D (K n) (i - 1) i (z.2 n) := by
      intro n
      have h3 : (Ld K π i (i + 1) z).2 n = 0 := by rw [hz]; rfl
      rw [Ld_snd, sub_eq_zero] at h3
      have h4 := congrArg (cast (K n) (i + 1 - 1) i) h3
      rwa [cast_cast (K n) e3, cast_self,
        cast_fam (K n) e3.symm (fun k => D (K n) (i - 1) k (z.2 n))] at h4
    let S : ℕ → Type := fun n => {v : (K n).X (i - 1) // D (K n) (i - 1) i v = z.1 n}
    let r : ∀ n, S n → S (n + 1) → Prop := fun n v v' =>
      ∃ u, F (π n) (i - 1) v'.1 - v.1 - D (K n) (i - 1 - 1) (i - 1) u = z.2 n
    obtain ⟨v, -, hv⟩ := seq N S r (by
      rintro n ⟨v', hv'⟩
      refine ⟨⟨F (π n) (i - 1) v' - z.2 n, ?_⟩, 0, ?_⟩
      · rw [map_sub, FD, hv', ← h2]; abel
      · rw [map_zero, sub_zero]; exact sub_sub_cancel _ _) (by
      rintro n hn ⟨v, hv⟩
      have hq := (qi_iff (π n) e rfl).1 (hQ n i (by omega))
      obtain ⟨v', hv'⟩ := hq.1 (z.1 (n + 1)) (h1 _) ⟨v + z.2 n, by rw [map_add, hv, ← h2]; abel⟩
      -- correct `v'` by a cocycle
      have hc : D (K n) (i - 1) i (v + z.2 n - F (π n) (i - 1) v') = 0 := by
        rw [map_sub, map_add, hv, ← h2, FD, hv']; abel
      by_cases hn' : -(n : ℤ) ≤ i - 1
      · obtain ⟨c, hc0, u, hu⟩ := ((qi_iff (π n) e2 e).1 (hQ n (i - 1) hn')).2 _ hc
        refine ⟨⟨v' + c, by rw [map_add, hv', hc0, add_zero]⟩, u, ?_⟩
        rw [hu]
        change F (π n) (i - 1) (v' + c) - v - _ = _
        rw [map_add]; abel
      · obtain ⟨u, hu⟩ := ex_iff (K n) e2 e (hE n (i - 1) (by omega)) _ hc
        refine ⟨⟨v', hv'⟩, -u, ?_⟩
        rw [map_neg, hu]
        change F (π n) (i - 1) v' - v - _ = _
        abel) ⟨w, hw⟩
    choose u hu using hv
    refine ⟨((fun n => (v n).1, u) : LX K (i - 1)), ?_⟩
    change Ld K π (i - 1) i _ = z
    refine Prod.ext (funext fun n => (v n).2) (funext fun n => ?_)
    rw [Ld_snd, cast_self]
    exact hu n
  · -- surjectivity
    intro c hc
    let S : ℕ → Type := fun n => {x : (K n).X i // D (K n) i (i + 1) x = 0}
    let r : ∀ n, S n → S (n + 1) → Prop := fun n x x' =>
      ∃ y, D (K n) (i - 1) i y = F (π n) i x'.1 - x.1
    obtain ⟨x, hx, hr⟩ := seq N S r (by
      rintro n ⟨x', hx'⟩
      exact ⟨⟨F (π n) i x', by rw [FD, hx', map_zero]⟩, 0, by rw [map_zero, sub_self]⟩) (by
      rintro n hn ⟨x, hx⟩
      obtain ⟨x', hx', y, hy⟩ := ((qi_iff (π n) e rfl).1 (hQ n i (by omega))).2 x hx
      exact ⟨⟨x', hx'⟩, y, hy⟩) ⟨c, hc⟩
    choose y hy using hr
    refine ⟨((fun n => (x n).1, y) : LX K i), ?_, 0, ?_⟩
    · change Ld K π i (i + 1) _ = 0
      refine Prod.ext (funext fun n => (x n).2) (funext fun n => ?_)
      rw [Ld_snd]
      change cast (K n) i (i + 1 - 1) (F (π n) i (x (n + 1)).1 - (x n).1) - D (K n) (i - 1) (i + 1 - 1) (y n) = 0
      rw [← hy, cast_fam (K n) e3 (fun k => D (K n) (i - 1) k (y n)), sub_self]
    · rw [map_zero]
      change 0 = (x N).1 - c
      rw [hx, sub_self]

/-- The map to the limit given by a homotopy compatible family. -/
noncomputable def lift (M : Cx R) (q : ∀ n, M ⟶ K n) (g : ∀ n, Homotopy (q (n + 1) ≫ π n) (q n)) :
    M ⟶ L K π where
  f i := ModuleCat.ofHom (LinearMap.prod (LinearMap.pi fun n => F (q n) i)
    (LinearMap.pi fun n => ((g n).hom i (i - 1)).hom))
  comm' i j h := by
    have h : i + 1 = j := h
    subst h
    refine ModuleCat.hom_ext (LinearMap.ext fun (m : M.X i) => ?_)
    change Ld K π i (i + 1) (fun n => F (q n) i m, fun n => ((g n).hom i (i - 1)).hom m) =
      ((fun n => F (q n) (i + 1) (D M i (i + 1) m),
        fun n => ((g n).hom (i + 1) (i + 1 - 1)).hom (D M i (i + 1) m)) : LX K (i + 1))
    refine Prod.ext (funext fun n => FD (q n) i (i + 1) m) (funext fun n => ?_)
    rw [Ld_snd]
    have hc := (g n).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hc
    have hm : F (π n) i (F (q (n + 1)) i m) = ((g n).hom (i + 1) i).hom (D M i (i + 1) m) +
        D (K n) (i - 1) i (((g n).hom i (i - 1)).hom m) + F (q n) i m :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) m
    change cast (K n) i (i + 1 - 1) (F (π n) i (F (q (n + 1)) i m) - F (q n) i m) -
      D (K n) (i - 1) (i + 1 - 1) (((g n).hom i (i - 1)).hom m) = _
    have hm' : F (π n) i (F (q (n + 1)) i m) - F (q n) i m = ((g n).hom (i + 1) i).hom (D M i (i + 1) m) +
        D (K n) (i - 1) i (((g n).hom i (i - 1)).hom m) := by rw [hm]; exact add_sub_cancel_right _ _
    rw [hm', map_add,
      cast_fam (K n) (by omega : i = i + 1 - 1) (fun k => ((g n).hom (i + 1) k).hom (D M i (i + 1) m)),
      cast_fam (K n) (by omega : i = i + 1 - 1) (fun k => D (K n) (i - 1) k (((g n).hom i (i - 1)).hom m))]
    exact add_sub_cancel_right _ _

end W365414

open W365414 in
theorem OMA.solution : type_of% @OMA.S_mo_365414.main := by
  intro R _ K π hE hQ
  refine ⟨L K π, p K π, fun n => ⟨hp K π n⟩, p_qi K π hE hQ, ?_⟩
  intro M q hg hq
  refine ⟨⟨lift K π M q fun n => (hg n).some, fun n => ?_⟩, ?_⟩
  · ext i m; rfl
  · intro f hf
    rw [quasiIso_iff]
    intro i
    obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℤ) ≤ i := ⟨(-i).toNat, by omega⟩
    haveI := p_qi K π hE hQ N i hN
    haveI := hq N i hN
    haveI : QuasiIsoAt (f ≫ p K π N) i := by
      rw [quasiIsoAt_iff_isIso_homologyMap, (hf N).some.homologyMap_eq i,
        ← quasiIsoAt_iff_isIso_homologyMap]
      infer_instance
    exact quasiIsoAt_of_comp_right f (p K π N) i
