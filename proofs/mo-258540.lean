import OMAStatements.S_mo_258540
import Mathlib

open WittVector

namespace OMA_Helpers

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

lemma zero_of_dvd (x : WittVector p k) (h : ∀ n : ℕ, (p : WittVector p k) ^ n ∣ x) : x = 0 := by
  ext n
  have := (mem_span_p_pow_iff_le_coeff_eq_zero x (n+1)).1 (Ideal.mem_span_singleton.2 (h (n+1)))
  simpa using this n (Nat.lt_succ_self n)

lemma logMap_apply (m : ℕ) (x : WittVector p k) :
    OMA.S_mo_258540.logMap p k m x = x - (p : WittVector p k) ^ (m - 1) * frobenius x := rfl

lemma logMap_p (m n : ℕ) (x : WittVector p k) :
    OMA.S_mo_258540.logMap p k m ((p : WittVector p k) ^ n * x)
      = (p : WittVector p k) ^ n * OMA.S_mo_258540.logMap p k m x := by
  simp only [logMap_apply, map_mul, map_pow, map_natCast]
  ring

lemma surj_of_approx (m : ℕ)
    (h : ∀ y : WittVector p k, ∃ x z, y = OMA.S_mo_258540.logMap p k m x + (p : WittVector p k) * z) :
    Function.Surjective (OMA.S_mo_258540.logMap p k m) := by
  intro y
  choose X Z hXZ using h
  let z : ℕ → WittVector p k := fun n => Z^[n] y
  let S : ℕ → WittVector p k := fun n => ∑ i ∈ Finset.range n, (p : WittVector p k) ^ i * X (z i)
  have hS : ∀ n, y - OMA.S_mo_258540.logMap p k m (S n) = (p : WittVector p k) ^ n * z n := by
    intro n
    induction n with
    | zero => simp [S, z]
    | succ n ih =>
      have h1 : S (n+1) = S n + (p : WittVector p k) ^ n * X (z n) := Finset.sum_range_succ _ _
      have h2 : z (n+1) = Z (z n) := Function.iterate_succ_apply' _ _ _
      rw [h1, map_add, logMap_p, h2, ← sub_sub, ih]
      nth_rewrite 1 [hXZ (z n)]
      ring
  have hd : ∀ n j, (p : WittVector p k) ^ n ∣ S (n + j) - S n := by
    intro n j
    simp only [S, Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.dvd_sum fun i _ => (pow_dvd_pow _ (Nat.le_add_right n i)).mul_right _
  obtain ⟨L, hL⟩ := (isAdicCompleteIdealSpanP (p := p) (k := k)).prec' S (by
    intro a b hab
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    refine SModEq.symm (SModEq.sub_mem.2 ?_)
    simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
    exact hd a j)
  refine ⟨L, (sub_eq_zero.1 (zero_of_dvd p k _ fun n => ?_)).symm⟩
  have h1 := SModEq.sub_mem.1 (hL n)
  simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have h2 : y - OMA.S_mo_258540.logMap p k m L
      = (y - OMA.S_mo_258540.logMap p k m (S n)) + OMA.S_mo_258540.logMap p k m (S n - L) := by
    rw [map_sub]; ring
  rw [h2, hS, hu, logMap_p, ← mul_add]
  exact Dvd.intro _ rfl

lemma surj_one : Function.Surjective (OMA.S_mo_258540.logMap p k 1) := by
  refine surj_of_approx p k 1 fun y => ?_
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := by omega
  obtain ⟨b, hb⟩ : ∃ b : k, b ^ p - b + y.coeff 0 = 0 := by
    have hdeg : ((Polynomial.X ^ p - Polynomial.X + Polynomial.C (y.coeff 0) : Polynomial k)).degree ≠ 0 := by
      have : (Polynomial.X ^ p - Polynomial.X + Polynomial.C (y.coeff 0) : Polynomial k).natDegree = p := by
        compute_degree!
        all_goals first | omega | simp [hp.ne, hp0]
      intro h
      have h' := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h.le
      omega
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨b, by simpa using hb⟩
  have h0 : (y - OMA.S_mo_258540.logMap p k 1 (teichmuller p b)).coeff 0 = 0 := by
    have : ∀ x : WittVector p k, x.coeff 0 = constantCoeff x := fun _ => rfl
    rw [logMap_apply, this]
    simp only [map_sub, Nat.sub_self, pow_zero, one_mul]
    rw [← this, ← this, ← this, coeff_frobenius_charP, teichmuller_coeff_zero]
    linear_combination hb
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero _).2 h0)
  exact ⟨_, z, by rw [← hz]; ring⟩

lemma bij_gt (m : ℕ) (hm : 1 < m) : Function.Bijective (OMA.S_mo_258540.logMap p k m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [logMap_apply, sub_eq_zero] at hx
    refine zero_of_dvd p k x fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      have h3 : frobenius x = (p : WittVector p k) ^ n * frobenius u := by
        rw [hu]
        simp only [map_mul, map_pow, map_natCast]
      rw [hx, h3]
      exact ⟨(p : WittVector p k) ^ j * frobenius u, by
        rw [show j + 2 - 1 = j + 1 from rfl]; ring⟩
  · refine surj_of_approx p k _ fun y => ⟨y, (p : WittVector p k) ^ j * frobenius y, ?_⟩
    rw [logMap_apply, show j + 2 - 1 = j + 1 from rfl]; ring

lemma mem_ker_iff (x : WittVector p k) :
    x ∈ (OMA.S_mo_258540.logMap p k 1).ker ↔ ∀ n, x.coeff n ^ p = x.coeff n := by
  rw [AddMonoidHom.mem_ker, logMap_apply]
  simp only [Nat.sub_self, pow_zero, one_mul, sub_eq_zero, WittVector.ext_iff, coeff_frobenius_charP]
  exact forall_congr' fun _ => eq_comm

lemma ker_equiv : Nonempty ((OMA.S_mo_258540.logMap p k 1).ker ≃+ ℤ_[p]) := by
  let c : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let f : WittVector p (ZMod p) →+ (OMA.S_mo_258540.logMap p k 1).ker :=
    (WittVector.map c).toAddMonoidHom.codRestrict _ (fun x => by
      rw [mem_ker_iff]
      intro n
      change ((WittVector.map c x).coeff n) ^ p = (WittVector.map c x).coeff n
      rw [map_coeff, ← map_pow, ZMod.pow_card])
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact map_injective c c.injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      rw [mem_ker_iff] at hx
      have : ∀ n, ∃ a, c a = x.coeff n := by
        intro n
        have h1 := (Subfield.mem_bot_iff_pow_eq_self k p).2 (hx n)
        rw [← ZMod.fieldRange_castHom_eq_bot p] at h1
        exact h1
      choose a ha using this
      exact ⟨WittVector.mk p a, Subtype.ext (by
        ext n
        exact (map_coeff _ _ _).trans (ha n))⟩
  exact ⟨(AddEquiv.ofBijective f hf).symm.trans (WittVector.equiv p).toAddEquiv⟩

lemma part_quot (A : Type) [AddCommGroup A] (e : A ≃+ ℤ_[p]) :
    Nonempty (A ⧸ (nsmulAddMonoidHom (α := A) p).range ≃+ ZMod p) := by
  let g : A →+ ZMod p := (PadicInt.toZMod (p := p)).toAddMonoidHom.comp e.toAddMonoidHom
  have hg : Function.Surjective g := (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))).comp e.surjective
  have hk : (nsmulAddMonoidHom (α := A) p).range = g.ker := by
    ext x
    have h1 : x ∈ g.ker ↔ e x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := Iff.rfl
    rw [h1, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp⟩
    · rintro ⟨u, hu⟩
      exact ⟨e.symm u, e.injective (by simp [hu])⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hg)⟩

lemma frob_teich (a : k) : frobenius (teichmuller p a) = (teichmuller p a : WittVector p k) ^ p := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, ← map_pow]
  rfl

lemma eq_teich (x : WittVector p k) (hx : frobenius x = x ^ p) : x = teichmuller p (x.coeff 0) := by
  have it : ∀ (w : WittVector p k), frobenius w = w ^ p → ∀ n, frobenius^[n] w = w ^ (p ^ n) := by
    intro w hw n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, hw, ← pow_mul, pow_succ']
  have hc : ∀ (w : WittVector p k) n m, (frobenius^[n] w).coeff m = w.coeff m ^ (p ^ n) := by
    intro w n m
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
  have h0 : (p : WittVector p k) ∣ x - teichmuller p (x.coeff 0) := by
    rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
    refine (le_coeff_eq_iff_le_sub_coeff_eq_zero (n := 1)).1 (fun i hi => ?_) 0 one_pos
    obtain rfl : i = 0 := by omega
    exact (teichmuller_coeff_zero p _).symm
  rw [← sub_eq_zero]
  ext n
  have h1 := dvd_sub_pow_of_dvd_sub h0 n
  rw [← it _ hx, ← it _ (frob_teich p k _), ← iterate_map_sub, ← Ideal.mem_span_singleton,
    mem_span_p_pow_iff_le_coeff_eq_zero] at h1
  have h2 := h1 n (Nat.lt_succ_self n)
  rw [hc] at h2
  rw [zero_coeff]
  exact eq_zero_of_pow_eq_zero h2

lemma mem_strict (x : (WittVector p k)ˣ) :
    x ∈ OMA.S_mo_258540.strictUnits p k ↔ frobenius (x : WittVector p k) = (x : WittVector p k) ^ p :=
  Units.ext_iff

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_258540.main := by
  intro p _ k _ _ _
  obtain ⟨e⟩ := ker_equiv p k
  refine ⟨⟨fun x => ?_, ?_, ?_⟩, ⟨surj_one p k, ⟨e⟩, fun x hx => ?_, part_quot p _ e⟩, bij_gt p k⟩
  · rw [mem_strict]
    constructor
    · intro hx
      have h := eq_teich p k _ hx
      refine ⟨_, fun h0 => x.ne_zero ?_, h⟩
      rw [h, h0, teichmuller_zero]
    · rintro ⟨a, -, ha⟩
      rw [ha, frob_teich]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h' : (x : WittVector p k) ^ p = (y : WittVector p k) ^ p :=
      congrArg (fun z : OMA.S_mo_258540.strictUnits p k => ((z : (WittVector p k)ˣ) : WittVector p k)) h
    rw [mem_strict] at hx hy
    rw [← hx, ← hy] at h'
    exact Subtype.ext (Units.ext ((frobenius_bijective p k).injective h'))
  · rintro ⟨x, hx⟩
    let E := Units.mapEquiv (frobeniusEquiv p k).toMulEquiv
    have hE : frobenius ((E.symm x : (WittVector p k)ˣ) : WittVector p k) = x :=
      congrArg Units.val (E.apply_symm_apply x)
    rw [mem_strict] at hx
    have h1 : (x : WittVector p k) = ((E.symm x : (WittVector p k)ˣ) : WittVector p k) ^ p := by
      apply (frobenius_bijective p k).injective
      rw [map_pow, hE, hx]
    refine ⟨⟨E.symm x, (mem_strict p k _).2 (hE.trans h1)⟩, Subtype.ext (Units.ext h1.symm)⟩
  · apply e.injective
    have := congrArg e hx
    rw [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero] at this
    rw [map_zero]
    exact this.resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
