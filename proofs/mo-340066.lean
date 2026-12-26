import OMAStatements.S_mo_340066

/-!
# Every finite group occurs, including A₅
Source: https://mathoverflow.net/questions/340066/a-calabi-yau-manifold-with-finite-simple-fundamental-group
Credit: @Cameron-Lyons

Use the definition in the question. No restriction to irreducible
holonomy is imposed. We give explicit equations, finite actions and
quotients. The geometry interpreting this certificate is in the
statement, including the classical Lefschetz input.

For each order m ≥ 2 the block has m weight spaces of multiplicity r.
Its r equations annihilate the vector of m-th powers using the first r
Vandermonde rows on mr distinct numbers. A point on a prefix of length
k has at least k+1 nonzero coordinates. This gives a nonsingular
Jacobian minor and, on the final locus, prevents projective fixed
points of the basic diagonal rotation. No freeness of proper powers is
needed, even for composite m.

Now take a copy of the coinduced space for every nonidentity element.
Its functions are equivariant for right multiplication by that element.
An element fixing a point would force a fixed point of its own rotation
by evaluation at the identity. We give the product homeomorphism
explicitly and apply covering-space monodromy to the quotient.
The stated classical input concerns only the individual complete
intersections. Products, actions, coverings and the fundamental group
calculation from that input are proved here.
-/

namespace OMA.S_mo_340066

open Function Matrix
open scoped Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {G : Type} [Group G] [Finite G]

/-! ## Minimum support and nonsingular Jacobian minors -/

lemma node_inj : Injective (node (m := m)) := fun i j h => by simpa [node, Fin.val_inj] using h

abbrev Live (z : Coord m) := {i // z i ≠ 0}

lemma many (hm : 2 ≤ m) {k : ℕ} {z : Coord m} (hn : z ≠ 0) (hz : equations k z) :
    k < Fintype.card (Live z) := by
  by_contra! h
  let e := (Fintype.equivFin (Live z)).symm
  have hi : Injective fun j => (e j).1 := Subtype.val_injective.comp e.injective
  have := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => z (e j) ^ m) (node_inj.comp hi)
    fun i => (Fintype.sum_of_injective _ hi _ (fun x => node x ^ i.val * z x ^ m) (fun x hx => by
      simp [show z x = 0 from of_not_not fun hx' => hx ⟨e.symm ⟨x, hx'⟩, by simp⟩,
        zero_pow (show m ≠ 0 by omega)]) fun j => mul_comm _ _).trans (hz (Fin.castLE h i))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
  exact hj (by simpa [show m ≠ 0 by omega] using congrFun this (e.symm ⟨j, hj⟩))

lemma independent (hm : 2 ≤ m) {k : ℕ} (z : Coord m) (hn : z ≠ 0) (hz : equations k z) :
    ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0 := by
  let l := (Fin.castLEEmb (many hm hn hz).le).trans (Fintype.equivFin (Live z)).symm.toEmbedding
  let s : Fin k ↪ Index m := l.trans (Embedding.subtype _)
  refine ⟨s, ?_⟩
  rw [show minor k z s = of fun a b => (m * z (s b) ^ (m - 1)) * (vandermonde (node ∘ s))ᵀ a b
    from by ext; exact mul_comm _ _, det_mul_row, det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (by norm_cast; omega)
    (pow_ne_zero _ (l i).2)) (det_vandermonde_ne_zero_iff.2 (node_inj.comp s.injective))

/-! ## A point from the kernel, compactness and roots of unity -/

lemma piece_inhabited (hm : 2 ≤ m) : Nonempty (Piece m) := by
  obtain ⟨v, hv, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun h :
      LinearIndependent ℂ (fun (i : Index m) (a : Fin (rows m)) => node i ^ a.val) =>
    absurd h.fintype_card_le_finrank (by simp; unfold rows; split_ifs <;> omega)
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (v i) (show 0 < m by omega)
  have h : equations (rows m) z := fun a => by simpa [hz, mul_comm] using congrFun hv a
  have hn : z ≠ 0 := fun he => hi (by rw [← hz, he, Pi.zero_apply, zero_pow (by omega)])
  exact ⟨_, _, norm_smul_inv_norm (𝕜 := ℂ) hn, fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (node _ ^ a.val),
      ← Finset.mul_sum, h a, mul_zero], rfl⟩

lemma piece_compact (m : ℕ) : CompactSpace (Piece m) := by
  rw [← isCompact_iff_compactSpace, show locus m = rankOne '' (Metric.sphere 0 1 ∩
    {z | equations (rows m) z}) by ext p; simp [locus, and_assoc, eq_comm (a := p)]]
  exact ((isCompact_sphere _ _).inter_right (by
    simp only [equations, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const)).image
    (by delta rankOne; fun_prop)

lemma primitive (hm : 2 ≤ m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp _ (by omega)

lemma weight_norm (hm : 2 ≤ m) (i : Index m) : ‖weight i‖ = 1 := by
  simp [weight, (primitive hm).norm'_eq_one (by omega)]

lemma weight_pow (hm : 2 ≤ m) (i : Index m) : weight i ^ m = 1 := by
  rw [weight, pow_right_comm, (primitive hm).pow_eq_one, one_pow]

/-! ## The projective rotation preserves the equations and has no fixed point -/

lemma rotated (hm : 2 ≤ m) {p : ArrayC m} (hp : p ∈ locus m) : rotate p ∈ locus m := by
  obtain ⟨z, hz, hz', rfl⟩ := hp
  let w := fun i => weight i * z i
  have hh (i) : ‖w i‖₊ = ‖z i‖₊ := NNReal.eq (by simp [w, weight_norm hm])
  refine ⟨w, by rw [← hz]; simp [Pi.norm_def, hh],
    fun a => by simpa [w, mul_pow, weight_pow hm] using hz' a, ?_⟩
  funext i j
  simp only [rotate, w, rankOne, map_mul]
  ring

lemma rotate_free (hm : 2 ≤ m) {p : ArrayC m} (hp : p ∈ locus m) : rotate p ≠ p := by
  obtain ⟨z, hz, hz', rfl⟩ := hp
  intro h
  refine (many hm (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)) hz').not_ge
    ((Fintype.card_le_of_injective (fun i : Live z => i.1.2) fun i j e => Subtype.ext (Prod.ext
      (Fin.ext ((primitive hm).pow_inj i.1.1.2 j.1.1.2 (mul_right_cancel₀ (mul_ne_zero i.2
        ((map_ne_zero (starRingEnd ℂ)).2 j.2)) ?_ : weight i.1 = weight j.1))) e)).trans_eq
      (Fintype.card_fin _))
  have he := congrFun (congrFun h i) j
  simp only [rotate, rankOne] at he
  linear_combination weight j.1 * he - weight i.1 * (z i * conj (z j)) *
    (by simp [Complex.mul_conj', weight_norm hm] : weight j.1 * conj (weight j.1) = 1)

/-! ## Powers of the rotation -/

def turn (h : 2 ≤ m) (p : Piece m) : Piece m := ⟨rotate p.1, rotated h p.2⟩

lemma turn_continuous (h : 2 ≤ m) : Continuous (turn h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j => continuous_const.mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

lemma cycle (h : 2 ≤ m) (p : Piece m) : IsPeriodicPt (turn h) m p := by
  have (n) (i j : Index m) :
      ((turn h)^[n] p).1 i j = (weight i * conj (weight j)) ^ n * p.1 i j := by
    induction n <;> simp_all [iterate_succ_apply', turn, rotate, pow_succ', mul_assoc]
  exact Subtype.ext (funext fun i => funext fun j => by
    rw [this, mul_pow, weight_pow h, ← map_pow, weight_pow h, map_one, one_mul, one_mul])

/-! ## Coordinates along each cyclic coset -/

lemma degree (g : Letter G) : 2 ≤ orderOf g.1 := by
  have := orderOf_pos g.1
  have := mt orderOf_eq_one_iff.1 g.2
  omega

abbrev place (g : Letter G) (x : G) : G ⧸ Subgroup.zpowers g.1 := QuotientGroup.mk x

lemma express (g : Letter G) (x : G) : ∃ n : ℕ, (place g x).out * g.1 ^ n = x := by
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (QuotientGroup.eq.1 (Quotient.out_eq (place g x)))
  exact ⟨n, by simp only at hn; rw [hn, mul_inv_cancel_left]⟩

def offset (g : Letter G) (x : G) := (express g x).choose

lemma offset_eq (g : Letter G) (x : G) : (place g x).out * g.1 ^ offset g x = x :=
  (express g x).choose_spec

lemma same_turn (g : Letter G) {n m : ℕ} (h : g.1 ^ n = g.1 ^ m) (p : Piece (orderOf g.1)) :
    (turn (degree g))^[n] p = (turn (degree g))^[m] p := by
  rw [← (cycle _ p).iterate_mod_apply, (pow_eq_pow_iff_modEq.1 h : n % _ = _),
    (cycle _ p).iterate_mod_apply]

lemma place_succ {D : Type} [Group D] (g : Letter D) (x : D) : place g (x * g.1) = place g x :=
  QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers _)

lemma offset_succ (g : Letter G) (x : G) : g.1 ^ offset g (x * g.1) = g.1 ^ (offset g x + 1) :=
  mul_left_cancel ((place_succ g x ▸ offset_eq g (x * g.1)).trans
    (by rw [pow_succ, ← mul_assoc, offset_eq]))

/-! ## The equivariance equations present a product of projective loci -/

def extend (u : Pieces G) : Total G :=
  ⟨fun g x => (turn (degree g))^[offset g x] (u g (place g x)), fun g x => by
    simp only [place_succ, same_turn g (offset_succ g x), iterate_succ_apply', turn]⟩

def decompose (G : Type) [Group G] [Finite G] : Total G ≃ₜ Pieces G where
  toFun f g q := f.1 g q.out
  invFun := extend
  left_inv f := Subtype.ext (funext fun g => funext fun x => by
    have h := (show Semiconj (f.1 g) (· * g.1) (turn (degree g)) from
      fun y => Subtype.ext (f.2 g y)).iterate_right (offset g x) (place g x).out
    simp only [mul_right_iterate, offset_eq] at h
    exact h.symm)
  right_inv u := funext fun g => funext fun q => by
    have hq : place g q.out = q := Quotient.out_eq _
    have := offset_eq g q.out
    rw [hq, mul_eq_left] at this
    exact (same_turn g (this.trans (pow_zero _).symm) _).trans (by rw [hq]; rfl)
  continuous_toFun := continuous_pi fun g => continuous_pi fun q =>
    (continuous_apply q.out).comp ((continuous_apply g).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun g => continuous_pi fun x =>
      ((turn_continuous (degree g)).iterate _).comp ((continuous_apply _).comp (continuous_apply g))

/-! ## Freeness, the finite quotient covering and simple connectivity -/

lemma free (a : G) (f : Total G) (he : a • f = f) : a = 1 := by
  by_contra hn
  let g : Letter G := ⟨a, hn⟩
  have hx : f.1 g (a⁻¹ * a) = f.1 g a := congrArg (fun u : Total G => u.1 g a) he
  rw [inv_mul_cancel] at hx
  have ht := f.2 g 1
  rw [one_mul] at ht
  exact rotate_free (degree g) (f.1 g 1).2 (ht.symm.trans (congrArg Subtype.val hx.symm))

lemma product_sc {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, SimplyConnectedSpace (X i)) : SimplyConnectedSpace (∀ i, X i) :=
  simply_connected_iff_paths_homotopic.2 ⟨inferInstance, fun _ _ => ⟨fun p q => by
    rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
    exact congrArg Path.Homotopic.pi (funext fun _ => Subsingleton.elim _ _)⟩⟩

lemma realizes (G : Type) [Group G] [Finite G] : construction G := by
  have (g : Letter G) := piece_compact (orderOf g.1)
  have := (decompose G).symm.compactSpace
  have : IsCancelSMul G (Total G) := isCancelSMul_iff_eq_one_of_smul_eq.2 free
  have : ContinuousConstSMul G (Total G) := ⟨fun a => by
    apply Continuous.subtype_mk
    exact continuous_pi fun g => continuous_pi fun x =>
      (continuous_apply _).comp ((continuous_apply g).comp continuous_subtype_val)⟩
  have hq : IsQuotientCoveringMap (projection G) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  refine ⟨⟨extend fun g _ => (piece_inhabited (degree g)).some⟩, inferInstance, ⟨decompose G⟩,
    free, hq, fun hL x => ?_⟩
  have : SimplyConnectedSpace (Pieces G) := product_sc fun g => product_sc fun _ => hL _ (degree g)
  have := (decompose G).toHomotopyEquiv.simplyConnectedSpace
  exact ⟨(hq.fundamentalGroupEquiv ⟨x.out, Quotient.out_eq x⟩).trans (MulEquiv.inv' G).symm⟩

end

end OMA.S_mo_340066

open OMA.S_mo_340066 in
theorem OMA.solution : type_of% @OMA.S_mo_340066.main := by
  refine ⟨fun m hm => ⟨?_, ?_, piece_inhabited hm, piece_compact m, fun _ _ _ => independent hm,
    fun _ hp => ⟨rotated hm hp, rotate_free hm hp⟩⟩, alternatingGroup.isSimpleGroup (by simp), ?_,
    realizes A5, fun D _ _ => realizes D⟩ <;>
    simp [A5, alternatingGroup.isCyclic_iff_card_le_three] <;> unfold rows <;> split_ifs <;> omega
