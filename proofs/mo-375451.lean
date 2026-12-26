import OMAStatements.S_mo_375451
open OMA.S_mo_375451
namespace Counter375451

open scoped commutatorElement

abbrev R := LaurentPolynomial (ZMod 3)

noncomputable def shift (i : ℤ) (x : R) : R := LaurentPolynomial.T i * x

noncomputable def pair (x y : R) : R := LaurentPolynomial.invert x * y

@[simp] lemma shift_zero (x : R) : shift 0 x = x := by
  simp [shift, LaurentPolynomial.T_zero]

@[simp] lemma shift_zero_right (i : ℤ) : shift i 0 = 0 := by simp [shift]

@[simp] lemma shift_add (i : ℤ) (x y : R) :
    shift i (x + y) = shift i x + shift i y := by simp [shift, mul_add]

@[simp] lemma shift_neg (i : ℤ) (x : R) : shift i (-x) = -shift i x := by
  simp [shift]

lemma shift_shift (i j : ℤ) (x : R) : shift i (shift j x) = shift (i+j) x := by
  rw [shift, shift, shift, LaurentPolynomial.T_add, mul_assoc]

@[simp] lemma pair_zero_left (x : R) : pair 0 x = 0 := by simp [pair]

@[simp] lemma pair_zero_right (x : R) : pair x 0 = 0 := by simp [pair]

@[simp] lemma pair_add_left (x y z : R) : pair (x+y) z = pair x z + pair y z := by
  simp [pair, add_mul]

@[simp] lemma pair_add_right (x y z : R) : pair x (y+z) = pair x y + pair x z := by
  simp [pair, mul_add]

@[simp] lemma pair_neg_left (x y : R) : pair (-x) y = -pair x y := by simp [pair]

lemma pair_shift (i : ℤ) (x y : R) : pair (shift i x) (shift i y) = pair x y := by
  have ht : (LaurentPolynomial.T (-i) : R) * LaurentPolynomial.T i = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  simp only [pair, shift, map_mul, LaurentPolynomial.invert_T]
  calc
    _ = (LaurentPolynomial.T (-i) * LaurentPolynomial.T i) *
        (LaurentPolynomial.invert x * y) := by ring
    _ = _ := by rw [ht, one_mul]

structure E where
  a : R
  c : R
  k : ℤ

lemma E.eq_of {x y : E} (ha : x.a = y.a) (hc : x.c = y.c) (hk : x.k = y.k) :
    x = y := by
  cases x
  cases y
  simp_all

noncomputable instance : Group E where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + shift x.k y.a, x.c + y.c + pair x.a (shift x.k y.a), x.k + y.k⟩
  inv x := ⟨-shift (-x.k) x.a, -x.c + pair x.a x.a, -x.k⟩
  mul_assoc x y z := by
    apply E.eq_of
    · change (x.a + shift x.k y.a) + shift (x.k+y.k) z.a =
          x.a + shift x.k (y.a + shift y.k z.a)
      simp [shift_shift, add_assoc]
    · change (x.c+y.c+pair x.a (shift x.k y.a)) + z.c +
          pair (x.a + shift x.k y.a) (shift (x.k+y.k) z.a) =
          x.c + (y.c+z.c+pair y.a (shift y.k z.a)) +
          pair x.a (shift x.k (y.a + shift y.k z.a))
      rw [← shift_shift x.k y.k]
      simp only [shift_add, pair_add_left, pair_add_right, pair_shift]
      abel
    · exact add_assoc _ _ _
  one_mul x := by
    apply E.eq_of
    · change 0 + shift 0 x.a = x.a
      simp
    · change 0 + x.c + pair 0 (shift 0 x.a) = x.c
      simp
    · exact zero_add _
  mul_one x := by
    apply E.eq_of
    · change x.a + shift x.k 0 = x.a
      simp
    · change x.c + 0 + pair x.a (shift x.k 0) = x.c
      simp
    · exact add_zero _
  inv_mul_cancel x := by
    apply E.eq_of
    · change -shift (-x.k) x.a + shift (-x.k) x.a = 0
      simp
    · change -x.c + pair x.a x.a + x.c +
          pair (-shift (-x.k) x.a) (shift (-x.k) x.a) = 0
      rw [pair_neg_left, pair_shift]
      abel
    · exact neg_add_cancel _

@[simp] lemma mul_a (x y : E) : (x*y).a = x.a + shift x.k y.a := rfl
@[simp] lemma mul_c (x y : E) : (x*y).c = x.c+y.c+pair x.a (shift x.k y.a) := rfl
@[simp] lemma mul_k (x y : E) : (x*y).k = x.k+y.k := rfl
@[simp] lemma inv_a (x : E) : x⁻¹.a = -shift (-x.k) x.a := rfl
@[simp] lemma inv_k (x : E) : (x⁻¹).k = -x.k := rfl

def pos : E →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.k
  map_one' := rfl
  map_mul' _ _ := rfl

lemma pow_k (x : E) (n : ℕ) : (x^n).k = (n : ℤ) * x.k := by
  exact congrArg Multiplicative.toAdd (map_pow pos x n)

lemma zpow_k (x : E) (n : ℤ) : (x^n).k = n * x.k := by
  exact congrArg Multiplicative.toAdd (map_zpow pos x n)

lemma zero_pow (x : E) (hx : x.k = 0) : x^3 = 1 := by
  have h3 : (3 : R) = 0 := by
    change LaurentPolynomial.C (3 : ZMod 3) = 0
    rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  rw [pow_succ, pow_succ, pow_one]
  apply E.eq_of
  · simp only [mul_a, mul_k, hx, add_zero, shift_zero]
    change x.a + x.a + x.a = 0
    linear_combination h3 * x.a
  · simp only [mul_c, mul_a, mul_k, hx, add_zero, shift_zero, pair_add_left]
    change x.c+x.c+pair x.a x.a+x.c+(pair x.a x.a+pair x.a x.a) = 0
    linear_combination h3 * (x.c + pair x.a x.a)
  · change (x.k+x.k)+x.k = 0
    simp [hx]

lemma conjugate_a (t x : E) (hx : x.k = 0) :
    (t*x*t⁻¹).a = shift t.k x.a := by
  simp only [mul_a, mul_k, hx, add_zero, inv_a, shift_neg, shift_shift,
    add_neg_cancel, shift_zero]
  abel

lemma conjugate_k (t x : E) : (t*x*t⁻¹).k = x.k := by simp

lemma t_inj : Function.Injective (LaurentPolynomial.T (R := ZMod 3)) := by
  exact AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ZMod 3) ≠ 0)

lemma shift_noncommute (t x : E) (ht : t.k ≠ 0) (hx : x.k = 0)
    (ha : x.a ≠ 0) : x * (t*x*t⁻¹) ≠ (t*x*t⁻¹) * x := by
  intro h
  have hc := congrArg E.c h
  let y := t*x*t⁻¹
  change (x*y).c = (y*x).c at hc
  have hy : y.k = 0 := (conjugate_k t x).trans hx
  simp only [mul_c, hx, hy, shift_zero] at hc
  rw [show y.a = shift t.k x.a from conjugate_a t x hx] at hc
  have hb : pair x.a (shift t.k x.a) = pair (shift t.k x.a) x.a := by
    linear_combination hc
  have hf : LaurentPolynomial.invert x.a * x.a ≠ 0 := by
    refine mul_ne_zero (fun hh => ha (LaurentPolynomial.invert.injective ?_)) ha
    simpa using hh
  apply ht
  have he : (LaurentPolynomial.T t.k : R) = LaurentPolynomial.T (-t.k) := by
    apply mul_left_cancel₀ hf
    simp only [pair, shift, map_mul, LaurentPolynomial.invert_T] at hb
    linear_combination hb
  have := t_inj he
  omega

lemma central_of (x t : E) (hx : x.k = 0) (ha : x.a = 0) : t*x = x*t := by
  apply E.eq_of <;> simp [hx, ha, add_comm]

noncomputable def lamp : E := ⟨1, 0, 0⟩
noncomputable def step : E := ⟨0, 0, 1⟩

noncomputable def gs : Subgroup E := Subgroup.closure ({lamp, step} : Set E)

lemma lamp_mem : lamp ∈ gs := Subgroup.subset_closure (by simp)
lemma step_mem : step ∈ gs := Subgroup.subset_closure (by simp)

noncomputable def L : gs := ⟨lamp, lamp_mem⟩
noncomputable def T : gs := ⟨step, step_mem⟩

lemma fg : Group.FG gs := by
  classical
  rw [Group.fg_iff]
  refine ⟨{L, T}, ?_, (Set.finite_singleton T).insert L⟩
  apply Subgroup.map_subtype_inj.mp
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  apply le_antisymm
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.property
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.mem_map.mpr ⟨L, Subgroup.subset_closure (by simp), rfl⟩
    · exact Subgroup.mem_map.mpr ⟨T, Subgroup.subset_closure (by simp), rfl⟩

lemma gs_zpow_k (x : gs) (n : ℤ) : ((x^n : gs) : E).k = n * (x : E).k :=
  zpow_k (x : E) n

noncomputable def lamps (i : ℤ) : gs := T^i * L * (T^i)⁻¹

lemma lamps_k (i : ℤ) : (lamps i : E).k = 0 :=
  conjugate_k _ _

lemma lamps_a (i : ℤ) : (lamps i : E).a = LaurentPolynomial.T i := by
  change (((T^i : gs) : E) * lamp * (((T^i : gs) : E)⁻¹)).a = _
  rw [conjugate_a _ _ (rfl : lamp.k = 0), gs_zpow_k]
  change shift (i * 1) 1 = _
  simp [shift]

lemma lamps_inj : Function.Injective lamps := by
  intro i j h
  apply t_inj
  simpa only [lamps_a] using congrArg (fun x : gs => (x : E).a) h

lemma gs_infinite : Infinite gs := Infinite.of_injective lamps lamps_inj

lemma gs_not_vc : ¬ IsVirtuallyCyclic gs := by
  classical
  rintro ⟨H, hH, hc⟩
  let : Infinite gs := gs_infinite
  let : H.FiniteIndex := hH
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  have he (x : gs) (hx : x ∈ H) : ∃ n : ℤ, (g : gs)^n = x := by
    have hh : (⟨x, hx⟩ : H) ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact ⟨n, congrArg (fun y : H => (y : gs)) hn⟩
  by_cases hk : ((g : gs) : E).k = 0
  · have hg3 : g^3 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact zero_pow _ hk
    have ho : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hg3⟩
    have hh := ho.finite_zpowers
    rw [hg] at hh
    let : Finite (↥(⊤ : Subgroup H)) := hh.to_subtype
    let : Finite H := Finite.of_injective (fun x : H => (⟨x, Subgroup.mem_top x⟩ :
      ↥(⊤ : Subgroup H))) (fun _ _ h => congrArg Subtype.val h)
    have hz := H.index_mul_card
    rw [Nat.card_eq_zero_of_infinite (α := gs)] at hz
    exact (mul_ne_zero hH.index_ne_zero (Nat.ne_of_gt Nat.card_pos)) hz
  · let : Finite (gs ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    have hi : Function.Injective (fun i : ℤ => QuotientGroup.mk (s := H) (lamps i)) := by
      intro i j hij
      obtain ⟨n, hn⟩ := he _ (QuotientGroup.eq.mp hij)
      have hh := congrArg (fun x : gs => (x : E).k) hn
      change ((↑((g : gs)^n) : E)).k = (((lamps i : E)⁻¹)*(lamps j : E)).k at hh
      simp only [gs_zpow_k, mul_k, inv_k, lamps_k, neg_zero, add_zero] at hh
      have hn0 := (mul_eq_zero.mp hh).resolve_right hk
      have h' : (lamps i)⁻¹ * lamps j = 1 := by simpa [hn0] using hn.symm
      exact lamps_inj (inv_mul_eq_one.mp h')
    exact Infinite.not_finite (Finite.of_injective _ hi)

lemma comm_k (x y : E) : (⁅x,y⁆).k = 0 := by
  simp [commutatorElement_def]

lemma comm_a (x y : E) (hx : x.k = 0) (hy : y.k = 0) : (⁅x,y⁆).a = 0 := by
  simp [commutatorElement_def, hx, hy]

lemma solvable : Group.IsSolvable gs := by
  have h1 (x : gs) (hx : x ∈ derivedSeries gs 1) : (x : E).k = 0 := by
    let K : Subgroup gs := (pos.comp gs.subtype).ker
    have hK : derivedSeries gs 1 ≤ K := by
      rw [derivedSeries_succ, Subgroup.commutator_le]
      intro x _ y _
      change (⁅(x : E),(y : E)⁆).k = 0
      exact comm_k _ _
    exact hK hx
  let D : Subgroup gs :=
    { carrier := {x | (x : E).k = 0 ∧ (x : E).a = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := by
        rintro x y ⟨hx, hxa⟩ ⟨hy, hya⟩
        change ((x : E)*(y : E)).k = 0 ∧ ((x : E)*(y : E)).a = 0
        simp [hx, hy, hxa, hya]
      inv_mem' := by
        rintro x ⟨hx, hxa⟩
        change ((x : E)⁻¹).k = 0 ∧ ((x : E)⁻¹).a = 0
        simp [hx, hxa] }
  have h2 : derivedSeries gs 2 ≤ D := by
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    exact ⟨comm_k _ _, comm_a _ _ (h1 x hx) (h1 y hy)⟩
  refine ⟨3, le_antisymm ?_ bot_le⟩
  rw [derivedSeries_succ, Subgroup.commutator_le]
  intro x hx y _
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_commute.mpr
  apply Subtype.ext
  exact (central_of (x : E) (y : E) (h2 hx).1 (h2 hx).2).symm

lemma gs_pow_k (x : gs) (n : ℕ) : ((x^n : gs) : E).k = (n : ℤ) * (x : E).k :=
  pow_k (x : E) n

lemma gs_zero_pow (x : gs) (hx : (x : E).k = 0) : x^3 = 1 :=
  Subtype.ext (zero_pow _ hx)

def ratPos {m n : ℤ} {hm : m ≠ 0} {hn : n ≠ 0} :
    RatSemidirect m n hm hn →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.exp
  map_one' := rfl
  map_mul' _ _ := rfl

lemma rat_pow_three {m n : ℤ} {hm : m ≠ 0} {hn : n ≠ 0}
    (x : RatSemidirect m n hm hn) (h : x^3 = 1) : x = 1 := by
  have he := congrArg (fun y : RatSemidirect m n hm hn => (ratPos y).toAdd) h
  rw [map_pow] at he
  change (3 : ℤ) * x.exp = 0 at he
  have hx : x.exp = 0 := by omega
  have ha := congrArg RatSemidirect.coeff h
  rw [pow_succ, pow_succ, pow_one] at ha
  change (x.coeff + ((m : ℚ) / (n : ℚ)) ^ x.exp * x.coeff) +
    ((m : ℚ) / (n : ℚ)) ^ (x.exp+x.exp) * x.coeff = 0 at ha
  simp [hx] at ha
  have hxa : x.coeff = 0 := by linarith
  cases x
  simp_all
  rfl

lemma no_rat {m n : ℤ} {hm : m ≠ 0} {hn : n ≠ 0}
    (f : RatSemidirect m n hm hn →* gs) (hf : Function.Injective f) : False := by
  have ker (x : RatSemidirect m n hm hn) (hx : (f x : E).k = 0) : x = 1 := by
    apply rat_pow_three
    apply hf
    rw [map_pow, map_one]
    exact gs_zero_pow _ hx
  let a : RatSemidirect m n hm hn := ⟨1, ⟨1, 0, by simp⟩, 0⟩
  let b : RatSemidirect m n hm hn := ⟨0, ⟨0, 0, by simp⟩, 1⟩
  let s := (f a : E).k
  let t := (f b : E).k
  have h := ker (a^t * b^(-s)) (by
    rw [map_mul, map_zpow, map_zpow]
    change ((↑(f a ^ t) : E) * (↑(f b ^ (-s)) : E)).k = 0
    rw [mul_k, gs_zpow_k, gs_zpow_k]
    change t*s + (-s)*t = 0
    ring)
  have he := congrArg ratPos h
  rw [map_mul, map_zpow, map_zpow, map_one] at he
  have he' := congrArg Multiplicative.toAdd he
  change t*0 + (-s)*1 = 0 at he'
  have hs : s = 0 := by omega
  have ha := congrArg RatSemidirect.coeff (ker a hs)
  exact one_ne_zero (show (1 : ℚ) = 0 from ha)

lemma lam_shift_zero {p : ℕ} (f : ℤ →₀ ZMod p) :
    f.equivMapDomain (Equiv.addRight (0 : ℤ)) = f := by
  ext i
  rw [Finsupp.equivMapDomain_apply]
  have hi : (Equiv.addRight (0 : ℤ)).symm i = i := by
    change i + -(0 : ℤ) = i
    simp
  rw [hi]

noncomputable def lamBase (p : ℕ) : Multiplicative (ℤ →₀ ZMod p) →* Lamplighter p where
  toFun x := ⟨x.toAdd, 0⟩
  map_one' := rfl
  map_mul' x y := by
    change Lamplighter.mk (x.toAdd + y.toAdd) 0 =
      Lamplighter.mk (x.toAdd + y.toAdd.equivMapDomain (Equiv.addRight 0)) (0+0)
    rw [lam_shift_zero, add_zero]

noncomputable def la (p : ℕ) : Lamplighter p :=
  lamBase p (Multiplicative.ofAdd (Finsupp.single 0 1))

def lt (p : ℕ) : Lamplighter p := ⟨0, 1⟩

noncomputable def lamPos (p : ℕ) : Lamplighter p →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.pos
  map_one' := rfl
  map_mul' _ _ := rfl

lemma la_pow (p : ℕ) : la p ^ p = 1 := by
  unfold la
  rw [← map_pow, ← map_one (lamBase p)]
  congr 1
  apply Multiplicative.toAdd.injective
  change p • (Finsupp.single (0 : ℤ) (1 : ZMod p)) = 0
  ext i
  simp [nsmul_eq_mul]

lemma lt_cube (p : ℕ) : lt p ^ 3 ≠ 1 := by
  intro h
  have hh := congrArg (lamPos p) h
  rw [map_pow, map_one] at hh
  have he := congrArg Multiplicative.toAdd hh
  exact (by decide : (3 : ℤ) ≠ 0) he

lemma lam_comm_of_zero {p : ℕ} (a b : Lamplighter p) (ha : a.pos = 0) (hb : b.pos = 0) :
    a*b = b*a := by
  change Lamplighter.mk (a.lamps + b.lamps.equivMapDomain (Equiv.addRight a.pos))
    (a.pos+b.pos) = Lamplighter.mk (b.lamps + a.lamps.equivMapDomain
    (Equiv.addRight b.pos)) (b.pos+a.pos)
  rw [ha, hb, lam_shift_zero, lam_shift_zero, add_comm a.lamps b.lamps]

lemma la_lt_comm (p : ℕ) : la p * (lt p * la p * (lt p)⁻¹) =
    (lt p * la p * (lt p)⁻¹) * la p := by
  apply lam_comm_of_zero
  · rfl
  · rfl

lemma lt_la_ne (p : ℕ) (hp : Nat.Prime p) : lt p * la p ≠ la p * lt p := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hh := congrArg (fun l : Lamplighter p => l.lamps 0) h
  let s : ℤ →₀ ZMod p := Finsupp.single 0 1
  change ((0 + s.equivMapDomain (Equiv.addRight 1) : ℤ →₀ ZMod p) 0) =
      ((s + (0 : ℤ →₀ ZMod p).equivMapDomain (Equiv.addRight 0) : ℤ →₀ ZMod p) 0) at hh
  simp [s, Finsupp.equivMapDomain_single, Equiv.addRight] at hh

lemma no_lam {p : ℕ} (hp : Nat.Prime p) (f : Lamplighter p →* gs)
    (hf : Function.Injective f) : False := by
  let x := f (la p)
  let t := f (lt p)
  have hx : (x : E).k = 0 := by
    have hh : x^p = 1 := by rw [← map_pow, la_pow, map_one]
    have hk := congrArg (fun y : gs => (y : E).k) hh
    rw [gs_pow_k] at hk
    change (p : ℤ) * (x : E).k = 0 at hk
    exact (mul_eq_zero.mp hk).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero)
  have ht : (t : E).k ≠ 0 := by
    intro ht
    apply lt_cube p
    apply hf
    rw [map_pow, map_one]
    exact gs_zero_pow _ ht
  have ha : (x : E).a ≠ 0 := by
    intro ha
    apply lt_la_ne p hp
    apply hf
    rw [map_mul, map_mul]
    exact Subtype.ext (central_of _ _ hx ha)
  apply shift_noncommute (t : E) (x : E) ht hx ha
  have he := congrArg f (la_lt_comm p)
  simp only [map_mul, map_inv] at he
  exact congrArg (fun y : gs => (y : E)) he

end Counter375451

theorem OMA.solution : type_of% @OMA.S_mo_375451.main := by
  intro h
  obtain ⟨m, n, hm, hn, f, hf⟩ | ⟨p, hp, f, hf⟩ :=
    h Counter375451.gs Counter375451.gs_infinite Counter375451.solvable
      Counter375451.fg Counter375451.gs_not_vc
  · exact Counter375451.no_rat f hf
  · exact Counter375451.no_lam hp f hf
