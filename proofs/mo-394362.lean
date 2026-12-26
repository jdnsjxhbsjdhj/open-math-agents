import OMAStatements.S_mo_394362

namespace OMA.P_mo_394362

open OMA.S_mo_394362 WeierstrassCurve Filter Topology

lemma quad {K : Type} [Field K] (A : Subring K) (hA : ∀ x : K, x ∈ A ∨ x⁻¹ ∈ A) {x b c : K} (hb : b ∈ A) (hc : c ∈ A)
    (h : x ^ 2 + b * x = c) : x ∈ A := by
  rcases hA x with hx | hx
  · exact hx
  · by_cases h0 : x = 0
    · rw [h0]; exact A.zero_mem
    · have : x = c * x⁻¹ - b := by
        field_simp
        linear_combination h
      rw [this]
      exact A.sub_mem (A.mul_mem hc hx) hb

lemma integral_change {K : Type} [Field K] (A : Subring K) (hA : ∀ x : K, x ∈ A ∨ x⁻¹ ∈ A)
    (W W' : WeierstrassCurve K) (C : VariableChange K) (hC : C • W = W') (hu : (C.u : K) ∈ A)
    (h1 : W.a₁ ∈ A) (h2 : W.a₂ ∈ A) (h3 : W.a₃ ∈ A) (h4 : W.a₄ ∈ A) (h6 : W.a₆ ∈ A)
    (h1' : W'.a₁ ∈ A) (h2' : W'.a₂ ∈ A) (h3' : W'.a₃ ∈ A) (h4' : W'.a₄ ∈ A) (h6' : W'.a₆ ∈ A) :
    C.r ∈ A ∧ C.s ∈ A ∧ C.t ∈ A := by
  have hnat : ∀ n : ℕ, (n : K) ∈ A := fun n => natCast_mem A n
  have n2 : (2 : K) ∈ A := by exact_mod_cast hnat 2
  have n3 : (3 : K) ∈ A := by exact_mod_cast hnat 3
  have n4 : (4 : K) ∈ A := by exact_mod_cast hnat 4
  have hb2 : W.b₂ ∈ A := by
    unfold WeierstrassCurve.b₂; exact A.add_mem (A.pow_mem h1 2) (A.mul_mem n4 h2)
  have hb4 : W.b₄ ∈ A := by
    unfold WeierstrassCurve.b₄; exact A.add_mem (A.mul_mem n2 h4) (A.mul_mem h1 h3)
  have hb6 : W.b₆ ∈ A := by
    unfold WeierstrassCurve.b₆; exact A.add_mem (A.pow_mem h3 2) (A.mul_mem n4 h6)
  have hb8 : W.b₈ ∈ A := by
    unfold WeierstrassCurve.b₈
    exact A.sub_mem (A.add_mem (A.sub_mem (A.add_mem (A.mul_mem (A.pow_mem h1 2) h6) (A.mul_mem (A.mul_mem n4 h2) h6))
      (A.mul_mem (A.mul_mem h1 h3) h4)) (A.mul_mem h2 (A.pow_mem h3 2))) (A.pow_mem h4 2)
  have hb6' : W'.b₆ ∈ A := by
    unfold WeierstrassCurve.b₆; exact A.add_mem (A.pow_mem h3' 2) (A.mul_mem n4 h6')
  have hb8' : W'.b₈ ∈ A := by
    unfold WeierstrassCurve.b₈
    exact A.sub_mem (A.add_mem (A.sub_mem (A.add_mem (A.mul_mem (A.pow_mem h1' 2) h6') (A.mul_mem (A.mul_mem n4 h2') h6'))
      (A.mul_mem (A.mul_mem h1' h3') h4')) (A.mul_mem h2' (A.pow_mem h3' 2))) (A.pow_mem h4' 2)
  have u0 : (C.u : K) ≠ 0 := C.u.ne_zero
  have e6 : (C.u : K) ^ 6 * W'.b₆ = W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3 := by
    rw [← hC, variableChange_b₆, Units.val_inv_eq_inv_val]; field_simp
  have e8 : (C.u : K) ^ 8 * W'.b₈ = W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4 := by
    rw [← hC, variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp
  have e2 : (C.u : K) ^ 2 * W'.a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
    rw [← hC, variableChange_a₂, Units.val_inv_eq_inv_val]; field_simp
  have e6a : (C.u : K) ^ 6 * W'.a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2
      - C.r * C.t * W.a₁ := by
    rw [← hC, variableChange_a₆, Units.val_inv_eq_inv_val]; field_simp
  have hr : C.r ∈ A := by
    rcases hA C.r with hr | hr
    · exact hr
    by_cases h0 : C.r = 0
    · rw [h0]; exact A.zero_mem
    have p6 : (C.u : K) ^ 6 * W'.b₆ - W.b₆ ∈ A := A.sub_mem (A.mul_mem (A.pow_mem hu 6) hb6') hb6
    have p8 : (C.u : K) ^ 8 * W'.b₈ - W.b₈ ∈ A := A.sub_mem (A.mul_mem (A.pow_mem hu 8) hb8') hb8
    have key : C.r = (C.r⁻¹ ^ 2 * ((C.u : K) ^ 6 * W'.b₆ - W.b₆) - 2 * C.r⁻¹ * W.b₄ - W.b₂) -
        (C.r⁻¹ ^ 3 * ((C.u : K) ^ 8 * W'.b₈ - W.b₈) - 3 * C.r⁻¹ ^ 2 * W.b₆ - 3 * C.r⁻¹ * W.b₄ - W.b₂) := by
      rw [e6, e8]; field_simp; ring
    rw [key]
    refine A.sub_mem (A.sub_mem (A.sub_mem (A.mul_mem (A.pow_mem hr 2) p6) (A.mul_mem (A.mul_mem n2 hr) hb4)) hb2)
      (A.sub_mem (A.sub_mem (A.sub_mem (A.mul_mem (A.pow_mem hr 3) p8) (A.mul_mem (A.mul_mem n3 (A.pow_mem hr 2)) hb6))
        (A.mul_mem (A.mul_mem n3 hr) hb4)) hb2)
  refine ⟨hr, ?_, ?_⟩
  · refine quad A hA h1 (c := W.a₂ + 3 * C.r - (C.u : K) ^ 2 * W'.a₂)
      (A.sub_mem (A.add_mem h2 (A.mul_mem n3 hr)) (A.mul_mem (A.pow_mem hu 2) h2')) ?_
    linear_combination e2
  · refine quad A hA (A.add_mem h3 (A.mul_mem hr h1)) (c := W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
      (C.u : K) ^ 6 * W'.a₆)
      (A.sub_mem (A.add_mem (A.add_mem (A.add_mem h6 (A.mul_mem hr h4)) (A.mul_mem (A.pow_mem hr 2) h2)) (A.pow_mem hr 3))
        (A.mul_mem (A.pow_mem hu 6) h6')) ?_
    linear_combination e6a

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k]

lemma mem_int {x : k} : x ∈ Int k ↔ ‖x‖ ≤ 1 := by
  show ‖x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; rfl

lemma mem_span {π : Int k} (h0 : 0 < ‖(π : k)‖) {n : ℕ} {x : Int k} :
    x ∈ Ideal.span {π ^ n} ↔ ‖(x : k)‖ ≤ ‖(π : k)‖ ^ n := by
  have hπ : (π : k) ≠ 0 := norm_pos_iff.1 h0
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ‖(c : k)‖ ≤ 1 := mem_int.1 c.2
    have : ((π ^ n * c : Int k) : k) = (π : k) ^ n * (c : k) := by push_cast; rfl
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro h
    have hm : (x : k) / (π : k) ^ n ∈ Int k := by
      rw [mem_int, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    refine ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    push_cast
    field_simp

lemma red_eq {π : Int k} (h0 : 0 < ‖(π : k)‖) {n : ℕ} {x y : Int k} :
    red π n x = red π n y ↔ ‖(x : k) - (y : k)‖ ≤ ‖(π : k)‖ ^ (n + 1) := by
  rw [Ideal.Quotient.eq, mem_span h0]; rfl

/-- Compatible sequences have a unique limit. -/
lemma limit [CompleteSpace k] {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) (x : ∀ n, Level π n)
    (hx : ∀ n, trans π n (x (n + 1)) = x n) : ∃ a : Int k, ∀ n, red π n a = x n := by
  choose y hy using fun n => Ideal.Quotient.mk_surjective (x n)
  have hstep : ∀ n, ‖(y (n + 1) : k) - (y n : k)‖ ≤ ‖(π : k)‖ ^ (n + 1) := by
    intro n
    rw [← red_eq h0]
    have := hx n
    rw [← hy (n + 1), ← hy n] at this
    exact this
  have hle : ∀ n m, ‖(y (n + m) : k) - (y n : k)‖ ≤ ‖(π : k)‖ ^ (n + 1) := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (y (n + (m + 1)) : k) - (y n : k) = ((y (n + m + 1) : k) - (y (n + m) : k)) + ((y (n + m) : k) - (y n : k)) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hstep _).trans ?_) ih)
      exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  have hc : CauchySeq fun n => (y n : k) := by
    refine cauchySeq_of_le_geometric ‖(π : k)‖ ‖(π : k)‖ h1 fun n => ?_
    rw [dist_comm, dist_eq_norm, ← pow_succ']
    exact hstep n
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hb : ∀ n, ‖a - (y n : k)‖ ≤ ‖(π : k)‖ ^ (n + 1) := by
    intro n
    refine le_of_tendsto ((ha.sub_const (y n : k)).norm) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hle n d
  have haO : a ∈ Int k := by
    rw [mem_int]
    refine le_of_tendsto ha.norm (Eventually.of_forall fun n => mem_int.1 (y n).2)
  exact ⟨⟨a, haO⟩, fun n => by rw [← hy n]; exact (red_eq h0).2 (hb n)⟩

lemma ext_red {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) {x y : Int k} (h : ∀ n, red π n x = red π n y) : x = y := by
  apply Subtype.ext
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have ht : Tendsto (fun n : ℕ => ‖(π : k)‖ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)
  exact ge_of_tendsto ht (Eventually.of_forall fun n => (red_eq h0).1 (h n))

lemma trans_red (π : Int k) (n : ℕ) (x : Int k) : trans π n (red π (n + 1) x) = red π n x := rfl

lemma nontriv {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) (n : ℕ) : Nontrivial (Level π n) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
  have h2 := (Ideal.eq_top_iff_one _).1 h
  rw [mem_span h0] at h2
  have h3 : ‖((1 : Int k) : k)‖ = 1 := by simp
  rw [h3] at h2
  exact absurd h2 (not_le.2 (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero n)))

lemma isUnit_of_red {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) {n : ℕ} {x : Int k} (h : IsUnit (red π n x)) :
    IsUnit x := by
  haveI := nontriv h0 h1 n
  haveI : IsLocalHom (red π n) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  exact isUnit_of_map_unit (red π n) x h

lemma map_ext {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {C : VariableChange R} {D : VariableChange S}
    (hu : f C.u = D.u) (hr : f C.r = D.r) (hs : f C.s = D.s) (ht : f C.t = D.t) : C.map f = D :=
  VariableChange.ext (Units.ext hu) hr hs ht

lemma lift_change {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) {n : ℕ} (c : VariableChange (Level π n)) :
    ∃ C : VariableChange (Int k), C.map (red π n) = c := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (c.u : Level π n)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective c.r
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective c.s
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective c.t
  have huu : IsUnit u := isUnit_of_red h0 h1 (n := n) (by rw [show red π n u = _ from hu]; exact c.u.isUnit)
  exact ⟨⟨huu.unit, r, s, t⟩, map_ext _ hu hr hs ht⟩

lemma limit_change [CompleteSpace k] {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1)
    (c : ∀ n, VariableChange (Level π n)) (hc : ∀ n, (c (n + 1)).map (trans π n) = c n) :
    ∃ C : VariableChange (Int k), ∀ n, C.map (red π n) = c n := by
  obtain ⟨u, hu⟩ := limit h0 h1 (fun n => ((c n).u : Level π n)) fun n => by rw [← hc n]; rfl
  obtain ⟨r, hr⟩ := limit h0 h1 (fun n => (c n).r) fun n => by rw [← hc n]; rfl
  obtain ⟨s, hs⟩ := limit h0 h1 (fun n => (c n).s) fun n => by rw [← hc n]; rfl
  obtain ⟨t, ht⟩ := limit h0 h1 (fun n => (c n).t) fun n => by rw [← hc n]; rfl
  have huu : IsUnit u := isUnit_of_red h0 h1 (n := 0) (by rw [hu 0]; exact (c 0).u.isUnit)
  exact ⟨⟨huu.unit, r, s, t⟩, fun n => map_ext _ (hu n) (hr n) (hs n) (ht n)⟩

lemma limit_curve [CompleteSpace k] {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1)
    (c : ∀ n, WeierstrassCurve (Level π n)) (hc : ∀ n, (c (n + 1)).map (trans π n) = c n) :
    ∃ C : WeierstrassCurve (Int k), ∀ n, C.map (red π n) = c n := by
  obtain ⟨a1, e1⟩ := limit h0 h1 (fun n => (c n).a₁) fun n => by rw [← hc n]; rfl
  obtain ⟨a2, e2⟩ := limit h0 h1 (fun n => (c n).a₂) fun n => by rw [← hc n]; rfl
  obtain ⟨a3, e3⟩ := limit h0 h1 (fun n => (c n).a₃) fun n => by rw [← hc n]; rfl
  obtain ⟨a4, e4⟩ := limit h0 h1 (fun n => (c n).a₄) fun n => by rw [← hc n]; rfl
  obtain ⟨a6, e6⟩ := limit h0 h1 (fun n => (c n).a₆) fun n => by rw [← hc n]; rfl
  exact ⟨⟨a1, a2, a3, a4, a6⟩, fun n => WeierstrassCurve.ext (e1 n) (e2 n) (e3 n) (e4 n) (e6 n)⟩

lemma curve_ext_red {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) {E E' : WeierstrassCurve (Int k)}
    (h : ∀ n, E.map (red π n) = E'.map (red π n)) : E = E' :=
  WeierstrassCurve.ext (ext_red h0 h1 fun n => congrArg WeierstrassCurve.a₁ (h n))
    (ext_red h0 h1 fun n => congrArg WeierstrassCurve.a₂ (h n)) (ext_red h0 h1 fun n => congrArg WeierstrassCurve.a₃ (h n))
    (ext_red h0 h1 fun n => congrArg WeierstrassCurve.a₄ (h n)) (ext_red h0 h1 fun n => congrArg WeierstrassCurve.a₆ (h n))

lemma change_ext_red {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) {C C' : VariableChange (Int k)}
    (h : ∀ n, C.map (red π n) = C'.map (red π n)) : C = C' :=
  VariableChange.ext (Units.ext (ext_red h0 h1 fun n => congrArg (fun D : VariableChange (Level π n) => (D.u : Level π n)) (h n)))
    (ext_red h0 h1 fun n => congrArg VariableChange.r (h n)) (ext_red h0 h1 fun n => congrArg VariableChange.s (h n))
    (ext_red h0 h1 fun n => congrArg VariableChange.t (h n))

lemma map_mul' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (C D : VariableChange R) :
    (C * D).map f = C.map f * D.map f := map_mul (VariableChange.mapHom f) C D

lemma map_inv' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (C : VariableChange R) :
    (C⁻¹).map f = (C.map f)⁻¹ := map_inv (VariableChange.mapHom f) C

theorem algebraize [CompleteSpace k] {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) (F : FormalEllipticCurve π) :
    ∃ E : WeierstrassCurve (Int k), E.IsElliptic ∧ Nonempty (CompletionIso E F) := by
  have hstep : ∀ n (c : VariableChange (Level π n)), ∃ d : VariableChange (Level π (n + 1)),
      F.iso n * d.map (trans π n) = c := by
    intro n c
    obtain ⟨C, hC⟩ := lift_change h0 h1 ((F.iso n)⁻¹ * c)
    refine ⟨C.map (red π (n + 1)), ?_⟩
    have : (C.map (red π (n + 1))).map (trans π n) = C.map (red π n) := rfl
    rw [this, hC, mul_inv_cancel_left]
  choose next hnext using hstep
  let c : ∀ n, VariableChange (Level π n) := fun n => Nat.rec 1 (fun n c => next n c) n
  have hc : ∀ n, F.iso n * (c (n + 1)).map (trans π n) = c n := fun n => hnext n (c n)
  obtain ⟨E, hE⟩ := limit_curve h0 h1 (fun n => (c n)⁻¹ • F.curve n) fun n => by
    rw [← map_variableChange, map_inv', ← hc n, mul_inv_rev, mul_smul, ← F.iso_smul n, inv_smul_smul]
  refine ⟨E, ⟨?_⟩, ⟨⟨c, fun n => by rw [hE n, smul_inv_smul], hc⟩⟩⟩
  refine isUnit_of_red h0 h1 (n := 0) ?_
  rw [← WeierstrassCurve.map_Δ, hE 0]
  haveI := F.elliptic 0
  exact WeierstrassCurve.isUnit_Δ _

theorem unique_iso [CompleteSpace k] {π : Int k} (h0 : 0 < ‖(π : k)‖) (h1 : ‖(π : k)‖ < 1) (F : FormalEllipticCurve π)
    (E E' : WeierstrassCurve (Int k)) (c : CompletionIso E F) (c' : CompletionIso E' F) :
    ∃! C : VariableChange (Int k), C • E = E' ∧ ∀ n, c'.iso n * C.map (red π n) = c.iso n := by
  obtain ⟨C, hC⟩ := limit_change h0 h1 (fun n => (c'.iso n)⁻¹ * c.iso n) fun n => by
    rw [map_mul', map_inv', ← c.compatible n, ← c'.compatible n, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  refine ⟨C, ⟨curve_ext_red h0 h1 fun n => ?_, fun n => by rw [hC n, mul_inv_cancel_left]⟩, ?_⟩
  · rw [← map_variableChange, hC n, mul_smul, c.iso_smul n, ← c'.iso_smul n, inv_smul_smul]
  · rintro D ⟨-, hD⟩
    refine change_ext_red h0 h1 fun n => ?_
    rw [hC n, ← hD n, inv_mul_cancel_left]

theorem generic (E E' : WeierstrassCurve (Int k)) (hE : E.IsElliptic) (hE' : E'.IsElliptic) (C : VariableChange k)
    (hC : C • E.map (algebraMap (Int k) k) = E'.map (algebraMap (Int k) k)) :
    ∃! D : VariableChange (Int k), D.map (algebraMap (Int k) k) = C ∧ D • E = E' := by
  have hinj : Function.Injective (algebraMap (Int k) k) := Subtype.val_injective
  have hn : ∀ x : Int k, IsUnit x → ‖(x : k)‖ = 1 := by
    rintro x ⟨u, rfl⟩
    have a1 := mem_int.1 (u : Int k).2
    have a2 := mem_int.1 ((u⁻¹ : (Int k)ˣ) : Int k).2
    have a3 : ((u : Int k) : k) * (((u⁻¹ : (Int k)ˣ) : Int k) : k) = 1 := by
      have := congrArg (Subtype.val) (u.mul_inv)
      exact this
    have a4 := congrArg norm a3
    rw [norm_mul, norm_one] at a4
    nlinarith [norm_nonneg ((u : Int k) : k), norm_nonneg (((u⁻¹ : (Int k)ˣ) : Int k) : k)]
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at hΔ
  have hu : ‖(C.u : k)‖ = 1 := by
    have h := congrArg norm hΔ
    rw [norm_mul, norm_pow, show ‖algebraMap (Int k) k E.Δ‖ = 1 from hn _ hE.isUnit,
      show ‖algebraMap (Int k) k E'.Δ‖ = 1 from hn _ hE'.isUnit, mul_one, Units.val_inv_eq_inv_val, norm_inv] at h
    have h2 := (pow_eq_one_iff_of_nonneg (inv_nonneg.2 (norm_nonneg _)) (by norm_num)).1 h
    exact inv_eq_one.1 h2
  have huA : (C.u : k) ∈ Int k := mem_int.2 hu.le
  have huA' : ((C.u⁻¹ : kˣ) : k) ∈ Int k := mem_int.2 (by rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one])
  obtain ⟨hr, hs, ht⟩ := integral_change (Int k).toSubring (fun x => (Int k).mem_or_inv_mem x) _ _ C hC huA
    E.a₁.2 E.a₂.2 E.a₃.2 E.a₄.2 E.a₆.2 E'.a₁.2 E'.a₂.2 E'.a₃.2 E'.a₄.2 E'.a₆.2
  let D : VariableChange (Int k) := ⟨⟨⟨_, huA⟩, ⟨_, huA'⟩, Subtype.ext C.u.mul_inv, Subtype.ext C.u.inv_mul⟩,
    ⟨_, hr⟩, ⟨_, hs⟩, ⟨_, ht⟩⟩
  have hD : D.map (algebraMap (Int k) k) = C := map_ext _ rfl rfl rfl rfl
  refine ⟨D, ⟨hD, WeierstrassCurve.map_injective hinj ?_⟩, fun D' h => VariableChange.map_injective hinj (h.1.trans hD.symm)⟩
  show (D • E).map _ = _
  rw [← map_variableChange, hD, hC]

end OMA.P_mo_394362

open OMA.S_mo_394362 OMA.P_mo_394362 in
theorem OMA.solution : type_of% @OMA.S_mo_394362.main := by
  intro k _ _ _ π h0 h1
  exact ⟨algebraize h0 h1, unique_iso h0 h1, generic⟩
