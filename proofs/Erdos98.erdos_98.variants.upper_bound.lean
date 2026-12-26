import FormalConjectures.ErdosProblems.«98»

namespace OMA.E98
open Set Finset EuclideanGeometry Polynomial Filter Real
open scoped Affine EuclideanGeometry

private lemma sepForm {d : ℕ} (S : Finset (Fin d → ℝ)) (hs : ∀ v ∈ S, v ≠ 0) :
    ∃ g : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ v ∈ S, g v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S _ ih =>
    obtain ⟨g, hg⟩ := ih fun v h => hs v (mem_insert_of_mem h)
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra! h; exact hs w (mem_insert_self _ _) (funext h)
    let h : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    obtain ⟨t, ht⟩ := ((insert w S).image fun v => -g v / h v).finite_toSet.exists_notMem
    refine ⟨g + t • h, fun v hv hz => ?_⟩
    change g v + t * h v = 0 at hz
    by_cases h0 : h v = 0
    · exact hg v ((mem_insert.1 hv).resolve_left fun he => hi (he ▸ h0)) (by simpa [h0] using hz)
    · exact ht (mem_coe.2 (mem_image.2 ⟨v, hv, ((eq_div_iff h0).2 (by linarith)).symm⟩))

private noncomputable def lift (d k : ℕ) (a : Fin d → Fin k) : Fin d → ℝ := fun i => (a i).1

private lemma lift_inj (d k : ℕ) : Function.Injective (lift d k) := fun a b h =>
  funext fun i => Fin.ext (by have hi : ((a i).1 : ℝ) = (b i).1 := congrFun h i; exact_mod_cast hi)

private lemma exists_proj (d k : ℕ) :
    ∃ F : (Fin d → ℝ) →ₗ[ℝ] ℝ², Function.Injective (F ∘ lift d k) ∧
      ∀ a b c, a ≠ b → F (lift d k c) ∈ line[ℝ, F (lift d k a), F (lift d k b)] →
        lift d k c ∈ line[ℝ, lift d k a, lift d k b] := by
  classical
  let L := lift d k
  obtain ⟨f, hf⟩ := sepForm ((Finset.univ.image fun p : (Fin d → Fin k) × _ => L p.2 - L p.1).filter (· ≠ 0))
    fun _ hv => (mem_filter.1 hv).2
  have hf' {a b} (h : a ≠ b) : f (L b - L a) ≠ 0 :=
    hf _ (mem_filter.2 ⟨mem_image.2 ⟨(a, b), mem_univ _, rfl⟩, sub_ne_zero.2 fun e => h (lift_inj d k e).symm⟩)
  let W (p : (Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) :=
    f (L p.2.1 - L p.1) • (L p.2.2 - L p.1) - f (L p.2.2 - L p.1) • (L p.2.1 - L p.1)
  obtain ⟨g, hg⟩ := sepForm ((Finset.univ.image W).filter (· ≠ 0)) fun _ hv => (mem_filter.1 hv).2
  let F : (Fin d → ℝ) →ₗ[ℝ] ℝ² := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ![f, g]
  refine ⟨F, fun a b he => by_contra fun h => hf' h (by rw [map_sub, sub_eq_zero]; exact congrArg (· 0) he.symm), ?_⟩
  intro a b c hab hc
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hc
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
  have hV : F (L c - L a) = r • F (L b - L a) := by rw [map_sub, map_sub, ← hr, add_sub_cancel_right]
  have hF : f (L c - L a) = r * f (L b - L a) := congrArg (· 0) hV
  have hG : g (L c - L a) = r * g (L b - L a) := congrArg (· 1) hV
  have hw : W (a, b, c) = 0 := by_contra fun hne =>
    hg _ (mem_filter.2 ⟨mem_image.2 ⟨(a, b, c), mem_univ _, rfl⟩, hne⟩) (by
      dsimp [W]; rw [map_sub, map_smul, map_smul, hF, hG]; simp only [smul_eq_mul]; ring)
  have hz : f (L b - L a) • ((L c - L a) - r • (L b - L a)) = 0 := by
    rw [smul_sub, smul_smul, mul_comm (f _), ← hF]; exact hw
  have hv := sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_left (hf' hab))
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨r, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hv, sub_add_cancel]⟩

private noncomputable def sqSum {D : ℕ} (p : Fin D → ℝ) : ℝ := ∑ i, p i ^ 2

private lemma sphere_line {D : ℕ} {p q r : Fin D → ℝ} (hpq : p ≠ q)
    (hq : sqSum q = sqSum p) (hr : sqSum r = sqSum p) (hl : r ∈ line[ℝ, p, q]) : r = p ∨ r = q := by
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hl
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha
  have hpos : 0 < sqSum (q - p) := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by by_contra! h; exact hpq (funext h)
    exact (sq_pos_of_ne_zero (sub_ne_zero.2 hi.symm)).trans_le (single_le_sum (fun j _ => sq_nonneg ((q - p) j)) (mem_univ i))
  have hc : sqSum r = (1 - a) * sqSum p + a * sqSum q - a * (1 - a) * sqSum (q - p) := by
    rw [← ha]; simp only [sqSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hq, hr] at hc
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (by nlinarith only [hc] : a * (1 - a) * sqSum (q - p) = 0)).resolve_right hpos.ne') with h0 | h1
  · exact Or.inl (by simpa [h0] using ha.symm)
  · exact Or.inr (by simpa [show a = 1 by linarith] using ha.symm)

private noncomputable def sh (t : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 ![p 0 + t * p 1, p 1]
  map_add' p q := by
    ext i; fin_cases i
    · change p 0 + q 0 + t * (p 1 + q 1) = p 0 + t * p 1 + (q 0 + t * q 1); ring
    · rfl
  map_smul' r p := by
    ext i; fin_cases i
    · change r * p 0 + t * (r * p 1) = r * (p 0 + t * p 1); ring
    · rfl

private lemma sh_inj (t : ℝ) : Function.Injective (sh t) := fun p q h => by
  have h1 : p 1 = q 1 := congrArg (· 1) h
  have h0 : p 0 + t * p 1 = q 0 + t * q 1 := congrArg (· 0) h
  ext i; fin_cases i
  · simpa [h1] using h0
  · exact h1

private noncomputable def cr (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

private lemma cr_ne {p q r : ℝ²} (hpq : p ≠ q) (hr : r ∉ line[ℝ, p, q]) : cr (q - p) (r - p) ≠ 0 := by
  intro h; apply hr
  have hu : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have ⟨a, ha⟩ : ∃ a : ℝ, a • (q - p) = r - p := by
    unfold cr at h; by_cases h0 : (q - p) 0 = 0
    · have h1 : (q - p) 1 ≠ 0 := fun e => hu (by ext i; fin_cases i <;> assumption)
      have hv : (r - p) 0 = 0 := (mul_eq_zero.1 (by rw [h0, zero_mul] at h; linarith only [h])).resolve_left h1
      refine ⟨(r - p) 1 / (q - p) 1, ?_⟩; ext i; fin_cases i
      · simp [PiLp.smul_apply, h0, hv]
      · exact div_mul_cancel₀ _ h1
    · refine ⟨(r - p) 0 / (q - p) 0, ?_⟩; ext i; fin_cases i
      · exact div_mul_cancel₀ _ h0
      · change (r - p) 0 / (q - p) 0 * (q - p) 1 = (r - p) 1; field_simp [h0]; linarith only [h]
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨a, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ha, sub_add_cancel]⟩

private noncomputable def mom (u v w : ℝ²) (f : ℝ² → ℝ) : ℝ := cr u v * f w ^ 2 - cr w v * f u ^ 2 - cr u w * f v ^ 2
private noncomputable def mmom (u v w : ℝ²) : ℝ := cr u v * (w 0 * w 1) - cr w v * (u 0 * u 1) - cr u w * (v 0 * v 1)
private noncomputable def cPoly (u v w : ℝ²) : ℝ[X] :=
  C (mom u v w (· 1)) * X ^ 2 + C (2 * mmom u v w) * X + C (mom u v w (· 1) + mom u v w (· 0))

private lemma cPoly_ne {u v w : ℝ²} (hD : cr u v ≠ 0) (hE : cr w v ≠ 0) (hF : cr u w ≠ 0) : cPoly u v w ≠ 0 := by
  intro h
  have e0 := congrArg (eval 0) h; have ep := congrArg (eval 1) h; have em := congrArg (eval (-1)) h
  simp [cPoly] at e0 ep em
  have ha : mom u v w (· 1) = 0 := by linarith only [e0, ep, em]
  have hb : mmom u v w = 0 := by linarith only [ep, em]
  have hc : mom u v w (· 0) = 0 := by linarith only [e0, ha]
  have hz (g : ℝ²) : mom u v w (cr g) = 0 := by
    have : mom u v w (cr g) = g 0 ^ 2 * mom u v w (· 1) - 2 * g 0 * g 1 * mmom u v w + g 1 ^ 2 * mom u v w (· 0) := by
      unfold mom mmom cr; ring
    rw [this, ha, hb, hc]; ring
  have h1 := hz u; have h2 := hz v; have h3 := hz (u + v)
  have hf : cr u w = cr u v := by
    have : cr u v * cr u w * (cr u w - cr u v) = 0 := by unfold mom at h1; unfold cr at h1 ⊢; nlinarith only [h1]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hF))
  have he : cr w v = cr u v := by
    have : cr u v * cr w v * (cr w v - cr u v) = 0 := by unfold mom at h2; unfold cr at h2 ⊢; nlinarith only [h2]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hE))
  have hcube : cr u v ^ 3 = 0 := by
    have hs : mom u v w (cr (u + v)) = cr u v * (cr u w + cr v w) ^ 2 - cr w v * cr v u ^ 2 - cr u w * cr u v ^ 2 := by
      unfold mom cr; simp only [PiLp.add_apply]; ring
    have hvu : cr v u = -cr u v := by unfold cr; ring
    have hvw : cr v w = -cr w v := by unfold cr; ring
    rw [hs, hvu, hvw, he, hf] at h3; nlinarith only [h3]
  exact pow_ne_zero 3 hD hcube

private lemma cPoly_eval (t : ℝ) {p q r s c : ℝ²}
    (hq : dist (sh t q) c = dist (sh t p) c) (hr : dist (sh t r) c = dist (sh t p) c)
    (hs : dist (sh t s) c = dist (sh t p) c) : (cPoly (q - p) (r - p) (s - p)).eval t = 0 := by
  let u := q - p; let v := r - p; let w := s - p
  have halg : cr u v • w = cr w v • u + cr u w • v := by
    ext i; fin_cases i
    · change cr u v * w 0 = cr w v * u 0 + cr u w * v 0; unfold cr; ring
    · change cr u v * w 1 = cr w v * u 1 + cr u w * v 1; unfold cr; ring
  have hl := congrArg (sh t) halg; simp only [map_add, map_smul] at hl
  have h0 : cr u v * sh t w 0 = cr w v * sh t u 0 + cr u w * sh t v 0 := congrArg (· 0) hl
  have h1 : cr u v * sh t w 1 = cr w v * sh t u 1 + cr u w * sh t v 1 := congrArg (· 1) hl
  have chord {x : ℝ²} (hx : dist (sh t x) c = dist (sh t p) c) :
      sh t (x - p) 0 ^ 2 + sh t (x - p) 1 ^ 2 = 2 * ((c 0 - sh t p 0) * sh t (x - p) 0 + (c 1 - sh t p 1) * sh t (x - p) 1) := by
    have := congrArg (· ^ 2) hx
    simp only [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs] at this
    simp only [map_sub, PiLp.sub_apply]; nlinarith only [this]
  have hev : (cPoly u v w).eval t = cr u v * (sh t w 0 ^ 2 + sh t w 1 ^ 2) -
      cr w v * (sh t u 0 ^ 2 + sh t u 1 ^ 2) - cr u w * (sh t v 0 ^ 2 + sh t v 1 ^ 2) := by
    simp [cPoly, mom, mmom, sh]; ring
  rw [show cPoly (q - p) (r - p) (s - p) = cPoly u v w from rfl, hev, chord hs, chord hq, chord hr]
  linear_combination 2 * (c 0 - sh t p 0) * h0 + 2 * (c 1 - sh t p 1) * h1

private lemma shear_gp (S : Finset ℝ²)
    (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → r ∉ line[ℝ, p, q]) :
    ∃ t : ℝ, InGeneralPosition (S.image (sh t) : Finset ℝ²) := by
  classical
  let roots := (S ×ˢ S ×ˢ S ×ˢ S).biUnion fun z => (cPoly (z.2.1 - z.1) (z.2.2.1 - z.1) (z.2.2.2 - z.1)).roots.toFinset
  obtain ⟨t, ht⟩ := roots.finite_toSet.exists_notMem
  refine ⟨t, ?_, ?_⟩
  · intro p hp q hq r hr hpq hqr hpr hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; obtain ⟨y, hy, rfl⟩ := mem_image.1 hq; obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    refine hS x hx y hy z hz (fun e => hpq (congrArg _ e)) (fun e => hqr (congrArg _ e)) (fun e => hpr (congrArg _ e)) ?_
    obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 (show sh t z ∈ line[ℝ, sh t x, sh t y] from hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨a, sh_inj t ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha ⊢; simpa only [map_add, map_smul, map_sub] using ha
  · intro T hT hcard ⟨c, _, ha⟩
    obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := ncard_eq_four.1 hcard
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hT (by simp : p ∈ ({p, q, r, s} : Set ℝ²)))
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (hT (by simp : q ∈ ({sh t x, q, r, s} : Set ℝ²)))
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hT (by simp : r ∈ ({sh t x, sh t y, r, s} : Set ℝ²)))
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (hT (by simp : s ∈ ({sh t x, sh t y, sh t z, s} : Set ℝ²)))
    have hxy : x ≠ y := fun e => hpq (congrArg _ e); have hxz : x ≠ z := fun e => hpr (congrArg _ e)
    have hxw : x ≠ w := fun e => hps (congrArg _ e); have hyz : y ≠ z := fun e => hqr (congrArg _ e)
    have hyw : y ≠ w := fun e => hqs (congrArg _ e); have hzw : z ≠ w := fun e => hrs (congrArg _ e)
    have hcx := ha (sh t x) (by simp)
    have he := cPoly_eval t ((ha (sh t y) (by simp)).trans hcx.symm) ((ha (sh t z) (by simp)).trans hcx.symm) ((ha (sh t w) (by simp)).trans hcx.symm)
    exact ht (mem_coe.2 (mem_biUnion.2 ⟨(x, y, z, w), by simp [hx, hy, hz, hw],
      Multiset.mem_toFinset.2 ((mem_roots (cPoly_ne (cr_ne hxy (hS x hx y hy z hz hxy hyz hxz))
        (cr_ne hxw (hS x hx w hw z hz hxw hzw.symm hxz)) (cr_ne hxy (hS x hx y hy w hw hxy hyw hxw)))).2 he)⟩))

private lemma dist_upper (d M n : ℕ) (hn : (d * M ^ 2 + 1) * n ≤ M ^ d) : Erdos98.h n ≤ (2 * M) ^ d := by
  classical
  let normN (x : Fin d → Fin M) : ℕ := ∑ j, (x j).1 ^ 2
  let C := d * M ^ 2 + 1
  obtain ⟨R, _, hR⟩ := exists_max_image (range C) (fun b => (univ.filter fun u : Fin d → Fin M => normN u = b).card)
    (nonempty_range_iff.2 (Nat.succ_ne_zero _))
  let S := (univ : Finset (Fin d → Fin M)).filter fun u => normN u = R
  have hS : M ^ d ≤ C * S.card := by
    have hA : (Finset.univ : Finset (Fin d → Fin M)).filter (fun u => normN u ∈ range C) = Finset.univ :=
      filter_true_of_mem fun u _ => mem_range.2 (Nat.lt_succ_of_le <|
        show normN u ≤ d * M ^ 2 from (sum_le_sum fun j _ => Nat.pow_le_pow_left (u j).isLt.le 2).trans_eq (by simp))
    calc M ^ d = (Finset.univ : Finset (Fin d → Fin M)).card := by simp
      _ = ∑ j ∈ range C, (Finset.univ.filter fun u : Fin d → Fin M => normN u = j).card := by rw [sum_card_fiberwise_eq_card_filter, hA]
      _ ≤ ∑ _ ∈ range C, S.card := sum_le_sum hR
      _ = C * S.card := by simp
  obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (hn.trans hS) (Nat.succ_pos _))
  obtain ⟨F, hF, href⟩ := exists_proj d M
  let P := A.image (F ∘ lift d M)
  have hnorm (a : Fin d → Fin M) (ha : a ∈ A) : sqSum (lift d M a) = (R : ℝ) := by
    have := (mem_filter.1 (hAS ha)).2; unfold sqSum lift; exact_mod_cast this
  obtain ⟨t, ht⟩ := shear_gp P fun p hp q hq r hr hpq hqr hpr hs => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp; obtain ⟨b, hb, rfl⟩ := mem_image.1 hq; obtain ⟨c, hc, rfl⟩ := mem_image.1 hr
    have hab : a ≠ b := fun e => hpq (congrArg _ e)
    rcases sphere_line (fun e => hab (lift_inj d M e)) ((hnorm b hb).trans (hnorm a ha).symm)
      ((hnorm c hc).trans (hnorm a ha).symm) (href a b c hab hs) with e | e
    · exact hpr (congrArg F e.symm)
    · exact hqr (congrArg F e.symm)
  have hle : Erdos98.h n ≤ distinctDistances (P.image (sh t)) :=
    Nat.sInf_le ⟨P.image (sh t), by rw [Finset.card_image_of_injective _ (sh_inj t), Finset.card_image_of_injective _ hF, hA], ht, rfl⟩
  refine hle.trans ?_
  let G := (sh t).comp F
  let Q := (Finset.univ : Finset (Fin d → Fin (2 * M))).image fun w => ‖G fun i => (w i).1 - (M : ℝ)‖
  have hsub : distanceSet (P.image (sh t)) ⊆ Q := by
    intro r hr; rw [Finset.image_image] at hr
    obtain ⟨⟨_, _⟩, hxy, rfl⟩ := mem_image.1 hr; obtain ⟨hx, hy, _⟩ := mem_offDiag.1 hxy
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx; obtain ⟨b, _, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨fun i => ⟨(a i).1 + M - (b i).1, by have := (a i).isLt; omega⟩, mem_univ _, ?_⟩
    have hd : (fun i => (((a i).1 + M - (b i).1 : ℕ) : ℝ) - (M : ℝ)) = lift d M a - lift d M b := funext fun i => by
      change _ = ((a i).1 : ℝ) - (b i).1; rw [Nat.cast_sub (by have := (b i).isLt; omega), Nat.cast_add]; ring
    simp only [hd, map_sub, Function.comp_apply, dist_eq_norm, G, LinearMap.comp_apply]
  exact (Finset.card_le_card hsub).trans (card_image_le.trans (by simp))

theorem eventual_upper : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (Erdos98.h n : ℝ) < n * exp (c * √(log n)) := by
  refine ⟨13, by norm_num, ?_⟩
  have hT : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually (eventually_ge_atTop (8 : ℝ)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t := √(log (n : ℝ)); change 8 ≤ t at ht
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < (n : ℝ) := by positivity
  have htsq : t ^ 2 = log (n : ℝ) := sq_sqrt (log_natCast_nonneg n)
  let d := ⌊t⌋₊; let M := ⌈exp (t + 10)⌉₊
  have hd : (d : ℝ) ≤ t := Nat.floor_le ht0.le
  have hdLo : t - 1 ≤ (d : ℝ) := by have := Nat.lt_floor_add_one t; linarith
  have hMlo : exp (t + 10) ≤ (M : ℝ) := Nat.le_ceil _
  have hM0 : 0 < (M : ℝ) := (exp_pos _).trans_le hMlo
  have hM1 : 1 ≤ (M : ℝ) := (one_le_exp (by linarith)).trans hMlo
  have hMLo : t + 10 ≤ log (M : ℝ) := by rw [← log_exp (t + 10)]; exact (log_le_log_iff (exp_pos _) hM0).2 hMlo
  have hcap : (d * M ^ 2 + 1) * n ≤ M ^ d := by
    have hCL : log ((d : ℝ) * (M : ℝ) ^ 2 + 1) ≤ log ((d : ℝ) + 1) + 2 * log (M : ℝ) := by
      have h := (log_le_log_iff (by positivity) (by positivity)).2 (by nlinarith only [hM1, sq_nonneg ((M : ℝ) - 1)] : (d : ℝ) * (M : ℝ) ^ 2 + 1 ≤ ((d : ℝ) + 1) * (M : ℝ) ^ 2)
      rw [log_mul (by positivity) (by positivity), log_pow] at h; simpa only [Nat.cast_ofNat] using h
    have hML : (t - 3) * (t + 10) ≤ ((d : ℝ) - 2) * log (M : ℝ) := mul_le_mul (by linarith) hMLo (by linarith) (by linarith)
    have hDLog : log ((d : ℝ) + 1) ≤ t := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hR : ((d : ℝ) * (M : ℝ) ^ 2 + 1) * (n : ℝ) ≤ (M : ℝ) ^ d := by
      apply (log_le_log_iff (by positivity) (by positivity)).1
      rw [log_mul (by positivity) hn0.ne', log_pow, ← htsq]; nlinarith only [hCL, hML, hDLog, ht]
    exact_mod_cast hR
  have hExp : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hMup : (M : ℝ) ≤ exp (t + 11) := calc
    _ ≤ exp (t + 10) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    _ ≤ 2 * exp (t + 10) := by linarith [one_le_exp (by linarith : (0 : ℝ) ≤ t + 10)]
    _ ≤ exp 1 * exp (t + 10) := mul_le_mul_of_nonneg_right hExp (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
  have hMLog : log (M : ℝ) ≤ t + 11 := by rw [← log_exp (t + 11)]; exact (log_le_log_iff hM0 (exp_pos _)).2 hMup
  have hLog2 : log (2 : ℝ) ≤ 1 := by rw [← log_exp 1]; exact (log_le_log_iff (by norm_num) (exp_pos _)).2 hExp
  refine (show (Erdos98.h n : ℝ) ≤ (2 * (M : ℝ)) ^ d by exact_mod_cast dist_upper d M n hcap).trans_lt ?_
  change (2 * (M : ℝ)) ^ d < (n : ℝ) * exp (13 * t)
  apply (log_lt_log_iff (by positivity) (by positivity)).1
  rw [log_pow, log_mul (by norm_num) hM0.ne', log_mul hn0.ne' (exp_pos _).ne', log_exp, ← htsq]
  have h1 : (d : ℝ) * (log 2 + log M) ≤ (d : ℝ) * (t + 12) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  have h2 : (d : ℝ) * (t + 12) ≤ t * (t + 12) := mul_le_mul_of_nonneg_right hd (by linarith)
  nlinarith only [h1, h2, ht0]

end OMA.E98

theorem OMA.solution : type_of% @Erdos98.erdos_98.variants.upper_bound := OMA.E98.eventual_upper
