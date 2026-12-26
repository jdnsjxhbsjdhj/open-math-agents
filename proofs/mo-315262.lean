import OMAStatements.S_mo_315262

open Finset OMA.S_mo_315262

namespace OMA.P315262

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b; decide +kernel

lemma sgn_zero : sgn 0 = 1 := rfl

lemma sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  revert a; decide +kernel

lemma sgn_or (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  revert a; decide +kernel

lemma sgn_ne {a : ZMod 2} (h : a ≠ 0) : sgn a = -1 := if_neg h

lemma two_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

section char
variable {V : Type} [AddCommGroup V] [Fintype V]

lemma sum_char (χ : V →+ ZMod 2) (y : V) (hy : χ y ≠ 0) : ∑ x, sgn (χ x) = 0 := by
  have h : ∑ x, sgn (χ x) = ∑ x, sgn (χ (x + y)) :=
    (Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => rfl).symm
  simp only [map_add, sgn_add, sgn_ne hy, ← Finset.sum_mul] at h
  linarith

lemma sum_char' (χ : V →+ ZMod 2) (h : ∀ x, χ x = 0) : ∑ x, sgn (χ x) = Fintype.card V := by
  simp [h, sgn_zero]
end char

section form
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

lemma vadd_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

variable {b : LinearMap.BilinForm (ZMod 2) V}

lemma ref_zero {q : V → ZMod 2} (hq : IsRef b q) : q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, map_zero, LinearMap.zero_apply] at h
  rw [two_self] at h
  exact h

lemma alt_of_ref {q : V → ZMod 2} (hq : IsRef b q) (x : V) : b x x = 0 := by
  have h := hq x x
  rw [vadd_self, ref_zero hq, two_self, zero_add] at h
  exact h.symm

lemma ref_shift {q : V → ZMod 2} (hq : IsRef b q) (a : V) : IsRef b (q + ⇑(b a)) := by
  intro x y
  simp only [Pi.add_apply, hq x y, map_add]
  ring

variable [Fintype V] (hs : ∀ x y, b x y = b y x) (hn : ∀ x, (∀ y, b x y = 0) → x = 0)

include hs in
lemma exists_ref (h : ∀ x, b x x = 0) : ∃ q, IsRef b q := by
  let B := Module.finBasis (ZMod 2) V
  let c : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    B.constr (ZMod 2) fun i => B.constr (ZMod 2) fun j => if i < j then b (B i) (B j) else 0
  have hc : ∀ i j, c (B i) (B j) = if i < j then b (B i) (B j) else 0 := by
    intro i j
    simp only [c, Module.Basis.constr_basis]
  have hb : b = c + c.flip := by
    refine B.ext fun i => B.ext fun j => ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply, hc, hc]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_pos hij, if_neg hij.asymm, add_zero]
    · rw [if_neg (lt_irrefl i), h, add_zero]
    · rw [if_neg hij.asymm, if_pos hij, zero_add, hs]
  refine ⟨fun x => c x x, fun x y => ?_⟩
  have : b x y = c x y + c y x := by rw [hb]; rfl
  rw [this]
  simp only [map_add, LinearMap.add_apply]
  ring

include hn in
lemma functional (l : V →+ ZMod 2) : ∃ a, ∀ x, l x = b a x := by
  have hinj : Function.Injective (b : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hn a fun y => by rw [ha]; rfl
  have hsurj : Function.Surjective (b : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := V)).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj (l.toZModLinearMap 2)
  exact ⟨a, fun x => by rw [ha]; rfl⟩

include hn in
lemma torsor {q₀ : V → ZMod 2} (h0 : IsRef b q₀) (q : V → ZMod 2) :
    IsRef b q ↔ ∃! a, q = q₀ + ⇑(b a) := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := functional hn (AddMonoidHom.mk' (fun x => q x - q₀ x) fun x y => by
      rw [hq x y, h0 x y]; ring)
    refine ⟨a, ?_, ?_⟩
    · funext x
      have := ha x
      simp only [AddMonoidHom.mk'_apply] at this
      rw [Pi.add_apply, ← this]; ring
    · intro a' ha'
      rw [← sub_eq_zero]
      apply hn
      intro y
      have h1 := ha y
      have h2 := congrFun ha' y
      simp only [AddMonoidHom.mk'_apply] at h1
      rw [Pi.add_apply] at h2
      rw [map_sub, LinearMap.sub_apply, ← h1, h2]; ring
  · rintro ⟨a, rfl, -⟩
    exact ref_shift h0 a

include hn in
lemma card_ref {q₀ : V → ZMod 2} (h0 : IsRef b q₀) :
    Nat.card {q // IsRef b q} = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_eq_of_bijective (fun a => ⟨q₀ + ⇑(b a), ref_shift h0 a⟩) ⟨?_, ?_⟩
  · intro a a' h
    have h1 : q₀ + ⇑(b a) = q₀ + ⇑(b a') := congrArg Subtype.val h
    obtain ⟨c, -, hc⟩ := (torsor hn h0 _).1 (ref_shift h0 a)
    rw [hc a rfl, hc a' h1]
  · rintro ⟨q, hq⟩
    obtain ⟨a, ha, -⟩ := (torsor hn h0 q).1 hq
    exact ⟨a, Subtype.ext ha.symm⟩

include hs hn in
lemma orth [DecidableEq V] (y : V) :
    ∑ x, sgn (b x y) = if y = 0 then (Fintype.card V : ℚ) else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_zero]
  · have : ∃ x, b y x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (hn y hc)
    obtain ⟨x, hx⟩ := this
    rw [hs] at hx
    exact sum_char (b.flip y).toAddMonoidHom x hx

include hs hn in
lemma gauss_sq {q : V → ZMod 2} (hq : IsRef b q) : gauss q * gauss q = Fintype.card V := by
  classical
  have h1 : ∀ x, sgn (q x) * gauss q = ∑ y, sgn (q y) * sgn (b x y) := by
    intro x
    rw [gauss, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_).symm
    change _ = sgn (q x) * sgn (q (x + y))
    rw [hq x y, sgn_add, sgn_add]
    linear_combination (-(sgn (q y) * sgn (b x y))) * sgn_sq (q x)
  calc gauss q * gauss q = ∑ x, sgn (q x) * gauss q := by rw [← Finset.sum_mul]; rfl
    _ = ∑ x, ∑ y, sgn (q y) * sgn (b x y) := Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ y, sgn (q y) * ∑ x, sgn (b x y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = Fintype.card V := by
        simp [orth hs hn, ref_zero hq, sgn_zero]

lemma gauss_int (q : V → ZMod 2) : ∃ m : ℤ, gauss q = m := by
  refine ⟨∑ x, if q x = 0 then 1 else -1, ?_⟩
  rw [gauss]
  push_cast
  rfl

include hs hn in
lemma dim {q : V → ZMod 2} (hq : IsRef b q) :
    ∃ g : ℕ, Fintype.card V = 2 ^ (2 * g) ∧ gauss q = arf q * 2 ^ g := by
  obtain ⟨m, hm⟩ := gauss_int q
  have h1 := gauss_sq hs hn hq
  have hcard : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card]
  rw [hm] at h1
  have h2 : m.natAbs * m.natAbs = Fintype.card V := by
    have : m * m = (Fintype.card V : ℤ) := by exact_mod_cast h1
    rw [← Int.natAbs_mul, this, Int.natAbs_natCast]
  have h3 : m.natAbs ∣ 2 ^ Module.finrank (ZMod 2) V := ⟨m.natAbs, by rw [h2, hcard]⟩
  obtain ⟨g, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
  refine ⟨g, by rw [← h2, hg, two_mul, pow_add], ?_⟩
  rw [arf]
  rcases Int.natAbs_eq m with h | h <;> rw [hg] at h
  · have h4 : gauss q = 2 ^ g := by rw [hm, h]; push_cast; rfl
    rw [if_pos (by rw [h4]; positivity), h4, one_mul]
  · have h4 : gauss q = -2 ^ g := by rw [hm, h]; push_cast; rfl
    have h5 : (0 : ℚ) < 2 ^ g := by positivity
    rw [if_neg (by rw [h4]; linarith), h4]; ring

lemma arf_sq (q : V → ZMod 2) : arf q * arf q = 1 := by
  rw [arf]; split_ifs <;> norm_num

include hs in
lemma gauss_shift {q : V → ZMod 2} (hq : IsRef b q) (a : V) :
    gauss (q + ⇑(b a)) = sgn (q a) * gauss q := by
  rw [gauss, gauss, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  change _ = sgn (q a) * sgn (q (x + a))
  rw [hq x a, Pi.add_apply, sgn_add, sgn_add, sgn_add, hs a x]
  linear_combination (-(sgn (q x) * sgn (b x a))) * sgn_sq (q a)

include hs hn in
lemma arf_shift {q : V → ZMod 2} (hq : IsRef b q) (a : V) :
    arf (q + ⇑(b a)) = sgn (q a) * arf q := by
  obtain ⟨g, -, hg⟩ := dim hs hn hq
  have h := gauss_shift hs hq a
  have h5 : (0 : ℚ) < 2 ^ g := by positivity
  have h0 : gauss q ≠ 0 := by
    intro h0
    have := arf_sq q
    rw [h0] at hg
    rcases mul_eq_zero.1 hg.symm with h1 | h1
    · rw [h1] at this; norm_num at this
    · exact h5.ne' h1
  rcases sgn_or (q a) with h1 | h1 <;> rw [h1] at h ⊢ <;> simp only [arf, h]
  · simp
  · rcases lt_or_gt_of_ne h0 with h2 | h2
    · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
    · rw [if_neg (by linarith), if_pos (by linarith)]; norm_num

lemma gauss_iso (q : V → ZMod 2) (T : V ≃ₗ[ZMod 2] V) : gauss (q ∘ T) = gauss q :=
  Fintype.sum_equiv T.toEquiv _ _ fun _ => rfl

lemma arf_iso (q : V → ZMod 2) (T : V ≃ₗ[ZMod 2] V) : arf (q ∘ T) = arf q := by
  rw [arf, arf, gauss_iso]

lemma ref_iso {q : V → ZMod 2} (hq : IsRef b q) (T : V ≃ₗ[ZMod 2] V)
    (hT : ∀ x y, b (T x) (T y) = b x y) : IsRef b (q ∘ T) := by
  intro x y
  simp only [Function.comp_apply, map_add, hq (T x) (T y), hT]

include hs hn in
lemma sum_arf {q : V → ZMod 2} (hq : IsRef b q) {g : ℕ} (hg : gauss q = arf q * 2 ^ g) :
    ∑ e, arf (q + ⇑(b e)) = 2 ^ g := by
  simp only [arf_shift hs hn hq]
  rw [← Finset.sum_mul]
  change gauss q * arf q = _
  rw [hg]
  linear_combination (2 ^ g) * arf_sq q

include hs hn in
lemma inversion {q : V → ZMod 2} {g : ℕ} (hc : Fintype.card V = 2 ^ (2 * g))
    (F : (V → ZMod 2) → ℚ) (e : V) : F (q + ⇑(b e)) =
      (1 / 2 ^ g) * arf (q + ⇑(b e)) * ∑ a, sgn (b a e) * proj b g q F a := by
  classical
  have hc' : (Fintype.card V : ℚ) = 2 ^ g * 2 ^ g := by rw [hc, two_mul, pow_add]; push_cast; rfl
  have h1 : ∀ a, sgn (b a e) * proj b g q F a = ∑ e', (1 / 2 ^ g) *
      (arf (q + ⇑(b e')) * F (q + ⇑(b e'))) * sgn (b a (e + e')) := by
    intro a
    rw [proj, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [map_add, sgn_add]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orth hs hn]
  have h2 : ∀ e', e + e' = 0 ↔ e = e' := fun e' => by
    rw [add_eq_zero_iff_eq_neg, neg_eq_of_add_eq_zero_left (vadd_self e')]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc']
  have h5 : (2 : ℚ) ^ g ≠ 0 := by positivity
  field_simp
  linear_combination (-F (q + ⇑(b e))) * arf_sq (q + ⇑(b e))

include hn in
lemma proj_iso {q : V → ZMod 2} (hq : IsRef b q) (g : ℕ)
    (F : (V → ZMod 2) → ℚ) (T : V ≃ₗ[ZMod 2] V) (hT : ∀ x y, b (T x) (T y) = b x y) :
    proj b g q (fun p => F (p ∘ T)) 0 = proj b g q F 0 := by
  obtain ⟨c, hc, -⟩ := (torsor hn hq _).1 (ref_iso hq T hT)
  have h1 : ∀ e, (q + ⇑(b e)) ∘ T = q + ⇑(b (c + T.symm e)) := by
    intro e
    funext x
    have h2 := congrFun hc x
    have h3 := hT (T.symm e) x
    rw [T.apply_symm_apply] at h3
    simp only [Function.comp_apply, Pi.add_apply] at h2 ⊢
    rw [h2, h3, map_add, LinearMap.add_apply]; ring
  rw [proj, proj]
  congr 1
  refine Fintype.sum_equiv (T.symm.toEquiv.trans (Equiv.addLeft c)) _ _ fun e => ?_
  change _ = arf (q + ⇑(b (c + T.symm e))) * sgn (b 0 (c + T.symm e)) * F (q + ⇑(b (c + T.symm e)))
  rw [← h1, arf_iso]
  simp

end form

section pairing
variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] (b : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)

lemma orthW [DecidableEq V] (h1 : ∀ v, (∀ w, b v w = 0) → v = 0) (v : V) :
    ∑ w, sgn (b v w) = if v = 0 then (Fintype.card W : ℚ) else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_zero]
  · have : ∃ x, b v x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (h1 v hc)
    obtain ⟨x, hx⟩ := this
    exact sum_char (b v).toAddMonoidHom x hx

lemma card_eq (h1 : ∀ v, (∀ w, b v w = 0) → v = 0) (h2 : ∀ w, (∀ v, b v w = 0) → w = 0) :
    (Fintype.card W : ℚ) = Fintype.card V := by
  classical
  have e1 : ∑ v, ∑ w, sgn (b v w) = Fintype.card W := by simp [orthW b h1]
  have e2 : ∑ w, ∑ v, sgn (b.flip w v) = Fintype.card V := by simp only [orthW b.flip h2]; simp
  rw [← e1, ← e2, Finset.sum_comm]
  rfl

lemma fourier (h1 : ∀ v, (∀ w, b v w = 0) → v = 0) (h2 : ∀ w, (∀ v, b v w = 0) → w = 0)
    (F : V → ℚ) (v : V) :
    F v = ∑ w, sgn (b v w) * ((1 / Fintype.card V) * ∑ u, sgn (b u w) * F u) := by
  classical
  have e1 : ∀ w, sgn (b v w) * ((1 / Fintype.card V) * ∑ u, sgn (b u w) * F u) =
      ∑ u, (1 / Fintype.card V) * F u * sgn (b (v + u) w) := by
    intro w
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_add, LinearMap.add_apply, sgn_add]; ring
  simp only [e1]
  rw [Finset.sum_comm]
  have h3 : ∀ u, v + u = 0 ↔ v = u := fun u => by
    rw [add_eq_zero_iff_eq_neg, neg_eq_of_add_eq_zero_left (vadd_self u)]
  simp only [← Finset.mul_sum, orthW b h1, h3, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, card_eq b h1 h2]
  have : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma equivariance (F : V → ℚ) (w : W) (v : V) :
    (1 / Fintype.card V : ℚ) * ∑ u, sgn (b u w) * F (u + v) =
      sgn (b v w) * ((1 / Fintype.card V) * ∑ u, sgn (b u w) * F u) := by
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun u => ?_
  change _ = sgn (b v w) * (sgn (b (u + v) w) * F (u + v))
  rw [map_add, LinearMap.add_apply, sgn_add]
  linear_combination (-(sgn (b u w) * F (u + v))) * sgn_sq (b v w)
end pairing

/-- The intersection form of the 2-torus. -/
def bT : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => x 0 * y 1 + x 1 * y 0)
    (fun x y z => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma bT_apply (x y : Fin 2 → ZMod 2) : bT x y = x 0 * y 1 + x 1 * y 0 := rfl

lemma bT_symm (x y : Fin 2 → ZMod 2) : bT x y = bT y x := by rw [bT_apply, bT_apply]; ring

lemma bT_nd (x : Fin 2 → ZMod 2) (h : ∀ y, bT x y = 0) : x = 0 := by
  have h0 := h ![0, 1]
  have h1 := h ![1, 0]
  simp [bT_apply] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma torus_ref (r s : ZMod 2) : IsRef bT (torus r s) := by
  intro x y
  simp only [torus, bT_apply, Pi.add_apply]
  ring

lemma torus_arf : ∀ r s, arf (torus r s) = if r = 1 ∧ s = 1 then -1 else 1 := by
  decide +kernel

lemma torus_shift (e : Fin 2 → ZMod 2) : torus 0 0 + ⇑(bT e) = torus (e 1) (e 0) := by
  funext x
  simp only [torus, Pi.add_apply, bT_apply]
  ring

end OMA.P315262

open OMA.P315262

theorem OMA.solution : type_of% @OMA.S_mo_315262.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ b hsym hnd
    have hs : ∀ x y, b x y = b y x := fun x y => hsym.eq x y
    have hn : ∀ x, (∀ y, b x y = 0) → x = 0 := hnd.1
    refine ⟨⟨fun ⟨q, hq⟩ => alt_of_ref hq, exists_ref hs⟩,
      fun q₀ h0 => ⟨torsor hn h0, card_ref hn h0⟩, fun q hq => ?_⟩
    obtain ⟨g, h1, h2⟩ := dim hs hn hq
    exact ⟨g, h1, h2, fun a => ⟨gauss_shift hs hq a, arf_shift hs hn hq a⟩,
      fun T hT => ⟨ref_iso hq T hT, arf_iso q T⟩, sum_arf hs hn hq h2,
      inversion hs hn h1, proj_iso hn hq g⟩
  · intro V W _ _ _ _ _ _ b h1 h2 F
    exact ⟨fourier b h1 h2 F, equivariance b F⟩
  · refine ⟨bT, ⟨fun x y => bT_symm x y⟩, ⟨bT_nd, fun y h => bT_nd y fun x => ?_⟩,
      fun r s => ⟨torus_ref r s, torus_arf r s⟩, fun q => ⟨fun hq => ?_, ?_⟩, fun F => ?_⟩
    · rw [bT_symm]; exact h x
    · obtain ⟨a, ha, -⟩ := (torsor bT_nd (torus_ref 0 0) q).1 hq
      exact ⟨a 1, a 0, by rw [ha, torus_shift]⟩
    · rintro ⟨r, s, rfl⟩
      exact torus_ref r s
    · rw [proj]
      simp only [torus_shift, map_zero, LinearMap.zero_apply, sgn_zero, torus_arf, mul_one, pow_one]
      congr 1
      refine (Fintype.sum_equiv (finTwoArrowEquiv (ZMod 2)) _
        (fun p : ZMod 2 × ZMod 2 => (if p.2 = 1 ∧ p.1 = 1 then (-1 : ℚ) else 1) *
          F (torus p.2 p.1)) (fun e => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have h2 : ∀ f : ZMod 2 → ℚ, ∑ x, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
      simp only [h2]
      simp
      ring
