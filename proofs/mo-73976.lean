import OMAStatements.S_mo_73976
import Mathlib
open OMA.S_mo_73976
open scoped InnerProductSpace
noncomputable section
namespace OMA_Helpers
open Filter
variable {k n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev I (n : ℕ) := Fin (n+1) × Bool
abbrev P (n : ℕ) (H : Type) := PiLp 2 (fun _ : I n => H)
def prev : I n → I n
 | (i,false) => if h : i.val = 0 then (i,true) else (⟨i.val-1, by omega⟩,false)
 | (i,true) => if h : i.val = n then (i,false) else (⟨i.val+1, by omega⟩,true)

def flipI (x : I n) : I n := (x.1,!x.2)
lemma rev (x : I n) : flipI (prev (flipI (prev x))) = x := by
  rcases x with ⟨i,_|_⟩
  · by_cases h : i.val = 0
    · simp [prev,flipI,h]
    · have h' : i.val - 1 ≠ n := by omega
      simp [prev,flipI,h,h', Nat.sub_add_cancel (show 1 ≤ i.val by omega)]
  · by_cases h : i.val = n
    · simp [prev,flipI,h]
    · simp only [prev,flipI,dif_neg h,Bool.not_true,Bool.not_false,Nat.succ_ne_zero,
        dite_false, Nat.add_sub_cancel,Fin.eta]
def perm (n : ℕ) : I n ≃ I n :=
  ⟨prev, fun x => flipI (prev (flipI x)), rev, fun x => by
    simpa [flipI] using congrArg flipI (rev (flipI x))⟩

def diag (n : ℕ) : (I n → U H) →* U (P n H) where
  toFun f := LinearIsometryEquiv.piLpCongrRight 2 f
  map_one' := by ext x i; rfl
  map_mul' := by intros; ext x i; rfl

def B (r : Gen k → U H) (x : I n) : U H :=
  if x.2 then (if x.1.val = n then 1 else (r (.inl true))⁻¹)
  else (if x.1.val = 0 then 1 else r (.inl true))
def shift (n : ℕ) (r : Gen k → U H) : U (P n H) :=
  diag n (B r) * LinearIsometryEquiv.piLpCongrLeft 2 ℂ H (perm n).symm
lemma sh (r : Gen k → U H) (x : P n H) (i : I n) :
    shift n r x i = B r i (x (prev i)) := rfl

def A {G : Type} [Group G] (r : Gen k → G) : ℕ → G
  | 0 => r (.inl false)
  | m+1 => (R r)⁻¹ * r (.inl true) * A r m * (r (.inl true))⁻¹

def D (r : Gen k → U H) : Gen k → I n → U H
 | .inl _, (i,b) => if b then R r * A r i else A r i
 | .inr (j,c), (_,b) => if b then r (.inr (j.rev,!c)) else r (.inr (j,c))

lemma mapR {G L : Type} [Group G] [Group L] (f : G →* L) (r : Gen k → G) :
    f (R r) = R (fun j => f (r j)) := by
  simp [R, map_list_prod, List.map_ofFn, Function.comp_def, pairComm]
  rfl

lemma rd (r : Gen k → U H) (i : I n) :
    R (D r) i = if i.2 then (R r)⁻¹ else R r := by
  change Pi.evalMonoidHom _ i (R (D r)) = _
  rw [mapR]
  rcases i with ⟨i,_|_⟩
  · rfl
  simp only [R, List.prod_inv_reverse, List.map_ofFn, if_true]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  intro j hj hj'
  simp [List.getElem_reverse, pairComm, D, Fin.rev, mul_assoc, Nat.sub_sub, Nat.add_comm]

def rep (n : ℕ) (r : Gen k → U H) (g : Gen k) : U (P n H) :=
  match g with
  | .inl true => shift n r
  | g => diag n (D r g)

lemma surf (n : ℕ) (r : Gen k → U H) : surface (rep n r) := by
  have e : R (rep n r) = diag n (R (D r)) := by
    rw [mapR]
    rfl
  unfold surface
  rw [e]
  have step (i : I n) :
      R (D r) i * D r (.inl false) i * B r i = B r i * D r (.inl false) (prev i) := by
    rw [rd]
    rcases i with ⟨i,_|_⟩
    · by_cases h : i.val = 0
      · simp [D,B,prev,h]
      · simp [D,B,prev,h]
        conv_lhs => arg 1; arg 2; rw [show i.val = i.val - 1 + 1 by omega, A]
        group
    · by_cases h : i.val = n
      · simp [D,B,prev,h]
      · simp [D,B,prev,h,A]
        group
  ext x i
  change R (D r) i (D r (.inl false) i (shift n r x i)) =
    shift n r (diag n (D r (.inl false)) x) i
  rw [sh, sh]
  exact DFunLike.congr_fun (step i) (x (prev i))

variable (r : Gen k → U H)
open Submodule
def space (t : Finset H) : Submodule ℂ H :=
  span ℂ (↑t ∪ ⋃ g, r g '' (t : Set H))
instance fd (t : Finset H) : FiniteDimensional ℂ (space r t) :=
  FiniteDimensional.span_of_finite ℂ (t.finite_toSet.union
    (Set.finite_iUnion fun g => t.finite_toSet.image (r g)))
open Classical in
def J (t : Finset H) (x : H) : space r t :=
  if h : x ∈ space r t then ⟨x,h⟩ else 0
lemma je (x : H) : ∀ᶠ t : Finset H in atTop, (J r t x : H) = x := by
  filter_upwards [eventually_ge_atTop ({x} : Finset H)] with t ht
  have h : x ∈ space r t := subset_span (Or.inl (ht (Finset.mem_singleton_self x)))
  simp [J,h]

lemma existsApprox (t : Finset H) (g : Gen k) : ∃ u : U (space r t),
    ∀ x : space r t, r g x.val ∈ space r t → (u x : H) = r g x.val := by
  let S := (space r t).comap (r g).toLinearEquiv.toLinearMap
  let T := S.comap (space r t).subtype
  let L : T →ₗᵢ[ℂ] space r t :=
    { toFun := fun x => ⟨r g x.val.val, x.property⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
      norm_map' := by intro x; exact (r g).norm_map _ }
  refine ⟨LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective), ?_⟩
  intro x hx
  exact congrArg Subtype.val (L.extend_apply (⟨x,hx⟩ : T))

def ap (t : Finset H) (g : Gen k) := (existsApprox r t g).choose
lemma act (w : FreeGroup (Gen k)) (x : H) :
    ∀ᶠ t : Finset H in atTop, FreeGroup.lift (ap r t) w (J r t x) =
      J r t (FreeGroup.lift r w x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of g =>
    simp only [FreeGroup.lift_apply_of]
    filter_upwards [je r x, je r (r g x)] with t hx hy
    apply Subtype.ext
    unfold ap
    rw [hy, (existsApprox r t g).choose_spec, hx]
    rw [hx, ← hy]
    exact Subtype.property _
  | inv_of g ih =>
    filter_upwards [ih ((FreeGroup.lift r (FreeGroup.of g))⁻¹ x)] with t ht
    rw [map_inv, map_inv]
    apply (FreeGroup.lift (ap r t) (FreeGroup.of g)).injective
    simpa using ht.symm
  | mul u v hu hv =>
    filter_upwards [hv x, hu (FreeGroup.lift r v x)] with t h₁ h₂
    simp [h₁,h₂]

lemma evalA (hr : surface r) (m : ℕ) :
    FreeGroup.lift r (A FreeGroup.of m) = r (.inl false) := by
  induction m with
  | zero => simp [A]
  | succ m ih =>
    simp only [A, map_mul, map_inv, mapR, FreeGroup.lift_apply_of, ih]
    unfold surface at hr
    rw [mul_assoc (R r)⁻¹, ← hr]
    group
lemma mapA (m : ℕ) : FreeGroup.lift r (A FreeGroup.of m) = A r m := by
  induction m with
  | zero => simp [A]
  | succ m ih => simp [A,mapR,ih]

def c (n : ℕ) : ℂ := ((Real.sqrt (n+1 : ℝ))⁻¹ : ℝ)
lemma scale (n : ℕ) : (n+1 : ℝ) * ‖c n‖ ^ 2 = 1 := by
  simp [c, sq_abs, Real.sq_sqrt, show (0 : ℝ) ≤ n+1 by positivity,
    show (n : ℝ)+1 ≠ 0 by positivity]
def row (n : ℕ) (x : H) : P n H :=
  WithLp.toLp 2 fun i => if i.2 then 0 else c n • x
lemma rowInner (n : ℕ) (x y : H) : ⟪row n x, row n y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp [row, Fintype.sum_prod_type, inner_smul_left, inner_smul_right]
  have h : ((n : ℂ)+1) * (starRingEnd ℂ (c n) * c n) = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul, scale]
  linear_combination ⟪x,y⟫_ℂ * h
lemma rowNorm (n : ℕ) (x : H) : ‖row n x‖ = ‖x‖ := by
  have h := congrArg (RCLike.re (K := ℂ)) (rowInner n x x)
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at h
  nlinarith [norm_nonneg x, norm_nonneg (row n x)]

lemma err (n : ℕ) (x : H) :
    ‖shift n r (row n x) - row n (r (.inl true) x)‖ ^ 2 = 2 * ‖c n‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have h (i : Fin (n+1)) :
      ∑ b : Bool, ‖(shift n r (row n x) - row n (r (.inl true) x)) (i,b)‖ ^ 2 =
      (if i.val = n then (‖c n‖ * ‖x‖)^2 else 0) +
      (if i.val = 0 then (‖c n‖ * ‖x‖)^2 else 0) := by
    simp only [Fintype.sum_bool, PiLp.sub_apply, sh, B, row, prev]
    split_ifs <;> first | contradiction | simp [norm_smul]
  have hn (i : Fin (n+1)) : i.val = n ↔ i = Fin.last n := by rw [Fin.ext_iff]; rfl
  simp_rw [h, hn]
  simp [Finset.sum_add_distrib]
  ring

lemma gen (hr : surface r) (g : Gen k) (x : H) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : Finset H in atTop,
    dist (rep n (ap r t) g (row n (J r t x))) (row n (J r t (r g x))) < ε := by
  by_cases hg : g = .inl true
  · subst g
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (2 * ‖x‖^2 / ε^2))] with n hn
    have a := act r (FreeGroup.of (.inl true)) x
    simp only [FreeGroup.lift_apply_of] at a
    filter_upwards [a, je r x] with t ht hx
    rw [← ht, dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    rw [rep, err, show ‖J r t x‖ = ‖(J r t x : H)‖ from rfl, hx]
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ n+1 by positivity)
    have h := (div_lt_iff₀ (sq_pos_of_pos he)).mp hn
    calc
      _ = 2 * ‖x‖^2 * (((n : ℝ)+1) * ‖c n‖^2) := by ring
      _ < _ := by rw [scale]; nlinarith
  refine Eventually.of_forall fun n => ?_
  have hd : ∀ᶠ t : Finset H in atTop, ∀ i : Fin (n+1),
      D (ap r t) g (i,false) (J r t x) = J r t (r g x) := by
    refine eventually_all.mpr fun i => ?_
    rcases g with (_|_)|p
    · simpa only [D, Bool.false_eq_true, if_false, mapA, show A r i = r (.inl false) by
        rw [← mapA, evalA r hr]] using act r (A FreeGroup.of i) x
    · exact (hg rfl).elim
    · rcases p with ⟨j,b⟩
      simpa [D] using act r (FreeGroup.of (.inr (j,b))) x
  filter_upwards [hd] with t ht
  have eq : rep n (ap r t) g = diag n (D (ap r t) g) := by
    rcases g with (_|_)|p <;> first | rfl | contradiction
  rw [eq]
  suffices diag n (D (ap r t) g) (row n (J r t x)) = row n (J r t (r g x)) by
    rwa [this, dist_self]
  ext ⟨i,b⟩ : 1
  change D (ap r t) g (i,b) (row n (J r t x) (i,b)) = _
  cases b <;> simp [row,ht]

lemma words (hr : surface r) (w : FreeGroup (Gen k)) (x : H) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : Finset H in atTop,
    dist (FreeGroup.lift (rep n (ap r t)) w (row n (J r t x)))
      (row n (J r t (FreeGroup.lift r w x))) < ε := by
  induction w using FreeGroup.induction_on generalizing x ε with
  | C1 => simp [he]
  | of g => simpa only [FreeGroup.lift_apply_of] using gen r hr g x ε he
  | inv_of g ih =>
    filter_upwards [ih ((FreeGroup.lift r (FreeGroup.of g))⁻¹ x) ε he] with n hn
    filter_upwards [hn] with t ht
    rw [map_inv, map_inv, ← (FreeGroup.lift (rep n (ap r t)) (FreeGroup.of g)).isometry.dist_eq,
      dist_comm]
    simpa using ht
  | mul u v hu hv =>
    filter_upwards [hu (FreeGroup.lift r v x) (ε/2) (by positivity),
      hv x (ε/2) (by positivity)] with n h₁ h₂
    filter_upwards [h₁,h₂] with t ht hs
    have m (a b : U H) (z : H) : (a*b) z = a (b z) := rfl
    have m' (a b : U (P n (space r t))) (z : P n (space r t)) :
        (a*b) z = a (b z) := rfl
    simp only [map_mul, m, m']
    apply lt_of_le_of_lt (dist_triangle _ (FreeGroup.lift (rep n (ap r t)) u
      (row n (J r t (FreeGroup.lift r v x)))) _)
    rw [(FreeGroup.lift (rep n (ap r t)) u).isometry.dist_eq]
    linarith

end OMA_Helpers
open OMA_Helpers Filter

theorem OMA.solution : type_of% @OMA.S_mo_73976.main := by
  intro k H _ _ r hr s hs F ε he
  have good : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : Finset H in atTop,
      ∀ y ∈ s, ∀ w ∈ F, dist (FreeGroup.lift (rep n (ap r t)) w (row n (J r t y)))
        (row n (J r t (FreeGroup.lift r w y))) < ε := by
    simp only [eventually_all_finset]
    exact fun y _ w _ => words r hr w y ε he
  obtain ⟨n, hn⟩ := good.exists
  have hj : ∀ᶠ t : Finset H in atTop, ∀ x ∈ s, (J r t x : H) = x :=
    (eventually_all_finset s).mpr fun x _ => je r x
  have hw : ∀ᶠ t : Finset H in atTop, ∀ y ∈ s, ∀ w ∈ F,
      (J r t (FreeGroup.lift r w y) : H) = FreeGroup.lift r w y := by
    simp only [eventually_all_finset]
    exact fun y _ w _ => je r _
  obtain ⟨t, ht, hjt, hwt⟩ := (hn.and (hj.and hw)).exists
  have norm (x : H) (hx : x ∈ s) : ‖row n (J r t x)‖ = 1 := by
    rw [rowNorm, show ‖J r t x‖ = ‖(J r t x : H)‖ from rfl, hjt x hx, hs x hx]
  refine ⟨P n (space r t), inferInstance, inferInstance, inferInstance,
    rep n (ap r t), fun x => row n (J r t x), surf _ _, norm, ?_⟩
  intro x hx y hy w hw
  have eq : ⟪row n (J r t x), row n (J r t (FreeGroup.lift r w y))⟫_ℂ =
      ⟪x, FreeGroup.lift r w y⟫_ℂ := by
    rw [rowInner]
    change ⟪(J r t x : H), (J r t (FreeGroup.lift r w y) : H)⟫_ℂ = _
    rw [hjt x hx, hwt y hy w hw]
  rw [← eq, ← inner_sub_right]
  apply lt_of_le_of_lt (norm_inner_le_norm _ _)
  rw [norm x hx, one_mul, ← dist_eq_norm]
  exact ht y hy w hw
