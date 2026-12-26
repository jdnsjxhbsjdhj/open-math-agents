import OMAStatements.S_mo_368867
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_368867 Polynomial

lemma frob_iter (p : ℕ) [Fact p.Prime] (q k : ℕ) (s : Message p) :
    (frob q)^[k] s = s.map (fun x => x ^ (q ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frob, List.map_map]
    congr 1
    funext x
    simp [pow_succ, pow_mul]

lemma pow_inj (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (k : ℕ) :
    Function.Injective (fun y : Fbar p => y ^ (q ^ k)) := by
  intro a b h
  simp only at h
  rw [hq, ← pow_mul] at h
  exact iterateFrobenius_inj (Fbar p) p (e * k) (by simpa [iterateFrobenius_def] using h)

lemma shift (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (x : Fbar p) (k l : ℕ)
    (hkl : k ≤ l) (h : x ^ (q ^ k) = x ^ (q ^ l)) : x ^ (q ^ (l - k)) = x := by
  apply pow_inj p q e hq k
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hkl]
  exact h.symm

lemma iter_dvd {M : Type} (G : M → M) (v : M) (d : ℕ) (hd : G^[d] v = v) (c : ℕ) :
    G^[d * c] v = v := by
  rw [Function.iterate_mul]; exact Function.iterate_fixed hd c

lemma pow_iter (p : ℕ) [Fact p.Prime] (q : ℕ) (x : Fbar p) (m : ℕ) (hx : x ^ (q ^ m) = x)
    (c : ℕ) : x ^ (q ^ (m * c)) = x := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma elem_periodic (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (x : Fbar p) :
    ∃ m, 0 < m ∧ x ^ (q ^ m) = x := by
  have hint : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
  let y : IntermediateField.adjoin (ZMod p) {x} :=
    ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)⟩
  obtain ⟨k, l, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => y ^ (q ^ k))
  have h2 : x ^ (q ^ k) = x ^ (q ^ l) := by
    have := congrArg Subtype.val heq
    simpa [y] using this
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨l - k, by omega, shift p q e hq x k l h.le h2⟩
  · exact ⟨k - l, by omega, shift p q e hq x l k h.le h2.symm⟩

lemma msg_periodic (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (s : Message p) :
    ∃ m, 0 < m ∧ (frob q)^[m] s = s := by
  induction s with
  | nil => exact ⟨1, one_pos, by simp [frob]⟩
  | cons x s ih =>
    obtain ⟨m1, hm1, h1⟩ := elem_periodic p q e hq x
    obtain ⟨m2, hm2, h2⟩ := ih
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
    have h3 := iter_dvd (frob q) s m2 h2 m1
    rw [frob_iter] at h3 ⊢
    rw [List.map_cons, pow_iter p q x m1 h1 m2, mul_comm, h3]

lemma forward (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) {M : Type} (G : M → M)
    (S : Set M) (hD : Describable p q G S) : ∀ v ∈ S, ∃ m, 0 < m ∧ G^[m] v = v := by
  obtain ⟨rule, hnat, hall⟩ := hD
  intro v hv
  obtain ⟨s, hs⟩ := hall v hv
  obtain ⟨m, hm, hms⟩ := msg_periodic p q e hq s
  have key : ∀ n, rule ((frob q)^[n] s) = some (G^[n] v) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Function.iterate_succ_apply', hnat, ih, Function.iterate_succ_apply']
      rfl
  refine ⟨m, hm, ?_⟩
  have := key m
  rw [hms, hs] at this
  exact (Option.some.inj this).symm

lemma construct {α M ι : Type} (f : α → α) (hf : Function.Injective f) (G : M → M)
    (a : ι → α) (v : ι → M) (hper : ∀ i, ∃ N, 0 < N ∧ f^[N] (a i) = a i)
    (hcons : ∀ i j k l, f^[k] (a i) = f^[l] (a j) → G^[k] (v i) = G^[l] (v j)) :
    ∃ rule : α → Option M, (∀ s, rule (f s) = (rule s).map G) ∧ ∀ i, rule (a i) = some (v i) := by
  classical
  let rule : α → Option M := fun s =>
    if h : ∃ ik : ι × ℕ, f^[ik.2] (a ik.1) = s then some (G^[h.choose.2] (v h.choose.1)) else none
  have key : ∀ s i k, f^[k] (a i) = s → rule s = some (G^[k] (v i)) := by
    intro s i k hs
    have h : ∃ ik : ι × ℕ, f^[ik.2] (a ik.1) = s := ⟨(i, k), hs⟩
    simp only [rule, dif_pos h]
    congr 1
    exact hcons _ _ _ _ (h.choose_spec.trans hs.symm)
  refine ⟨rule, fun s => ?_, fun i => key _ i 0 rfl⟩
  by_cases h : ∃ ik : ι × ℕ, f^[ik.2] (a ik.1) = s
  · obtain ⟨⟨i, k⟩, hs⟩ := h
    rw [key s i k hs, key (f s) i (k + 1) (by rw [Function.iterate_succ_apply']; exact congrArg f hs)]
    simp [Function.iterate_succ_apply']
  · have h1 : rule s = none := by simp only [rule, dif_neg h]
    have h2 : ¬ ∃ ik : ι × ℕ, f^[ik.2] (a ik.1) = f s := by
      rintro ⟨⟨i, k⟩, hs⟩
      obtain ⟨N, hN, hNi⟩ := hper i
      apply h
      refine ⟨(i, k + N - 1), hf ?_⟩
      simp only
      rw [← Function.iterate_succ_apply' f, show (k + N - 1).succ = k + N by omega,
        Function.iterate_add_apply, hNi]
      exact hs
    rw [h1, Option.map_none]
    simp only [rule, dif_neg h2]

lemma exists_elem (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (he : 0 < e) (d : ℕ)
    (hd : 0 < d) : ∃ x : Fbar p, x ^ (q ^ d) = x ∧ ∀ t, x ^ (q ^ t) = x → d ∣ t := by
  have hp := (Fact.out : p.Prime)
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  have hqd : 2 ≤ q ^ d := le_trans hq2 (Nat.le_self_pow hd.ne' q)
  have : NeZero (((q ^ d - 1 : ℕ)) : Fbar p) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff (Fbar p) p] at h
    have h2 : p ∣ q ^ d := by
      rw [hq, ← pow_mul]; exact dvd_pow_self p (by positivity)
    have h3 := Nat.dvd_sub h2 h
    rw [show q ^ d - (q ^ d - 1) = 1 by omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Fbar p) (q ^ d - 1)
  have hx0 : x ≠ 0 := hx.ne_zero (by omega)
  have key : ∀ t, x ^ (q ^ t) = x ↔ x ^ (q ^ t - 1) = 1 := by
    intro t
    have h1 : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
    conv_lhs => rw [show q ^ t = q ^ t - 1 + 1 by omega, pow_succ]
    constructor
    · intro h
      have := mul_right_cancel₀ hx0 (h.trans (one_mul x).symm)
      exact this
    · intro h; rw [h, one_mul]
  refine ⟨x, (key d).2 hx.pow_eq_one, fun t ht => ?_⟩
  have h1 := hx.dvd_of_pow_eq_one _ ((key t).1 ht)
  have h2 := Nat.mod_eq_zero_of_dvd h1
  rw [Nat.pow_sub_one_mod_pow_sub_one] at h2
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have : q ≤ q ^ (t % d) := Nat.le_self_pow hne q
  omega

lemma backward (p : ℕ) [Fact p.Prime] (q e : ℕ) (hq : q = p ^ e) (he : 0 < e) {M : Type}
    (G : M → M) (S : Set M) (hS : S.Finite) (hper : ∀ v ∈ S, ∃ m, 0 < m ∧ G^[m] v = v) :
    Describable p q G S := by
  have : Finite S := hS.to_subtype
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat S
  choose d hd0 hd using fun v : S => hper v.1 v.2
  choose x hx1 hx2 using fun v : S => exists_elem p q e hq he (d v) (hd0 v)
  have hsame : ∀ (v : S) k l, k ≤ l → x v ^ (q ^ k) = x v ^ (q ^ l) →
      G^[k] v.1 = G^[l] v.1 := by
    intro v k l hkl h
    obtain ⟨c, hc⟩ := hx2 v _ (shift p q e hq _ k l hkl h)
    rw [show l = k + (l - k) by omega, Function.iterate_add_apply, hc, iter_dvd _ _ _ (hd v) c]
  have hf : Function.Injective (frob (p := p) q) := by
    have := pow_inj p q e hq 1
    simp only [pow_one] at this
    exact List.map_injective_iff.2 this
  obtain ⟨rule, hnat, hall⟩ := construct (frob q) hf G
    (fun v : S => List.replicate (idx v + 1) (x v)) (fun v : S => v.1)
    (fun v => ⟨d v, hd0 v, by simp only [frob_iter, List.map_replicate, hx1]⟩)
    (by
      intro v w k l h
      simp only [frob_iter, List.map_replicate] at h
      have hl := congrArg List.length h
      simp only [List.length_replicate, add_left_inj] at hl
      obtain rfl := hidx hl
      simp only [List.replicate_succ, List.cons.injEq] at h
      rcases le_total k l with hkl | hkl
      · exact hsame v k l hkl h.1
      · exact (hsame v l k hkl h.1.symm).symm)
  exact ⟨rule, hnat, fun v hv => ⟨_, hall ⟨v, hv⟩⟩⟩

lemma weight_eig {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (q w : ℕ) (hq : 2 ≤ q) (F : Module.End K V) (hW : Weight q w F)
    (m : ℕ) (hm : 0 < m) (j : ℕ) (v : V) (hv : v ≠ 0)
    (hFv : (F ^ m) v = ((q : K) ^ j) ^ m • v) : w = 2 * j := by
  obtain ⟨P, hP, hroots⟩ := hW
  have hnc : ¬ IsCoprime (P.map (algebraMap ℤ ℚ)) (X ^ m - C (((q : ℚ) ^ j) ^ m)) := by
    intro hcop
    obtain ⟨A, B, hAB⟩ := hcop.map (Polynomial.mapRingHom (algebraMap ℚ K))
    have e1 : (Polynomial.mapRingHom (algebraMap ℚ K)) (P.map (algebraMap ℤ ℚ)) =
        F.charpoly := by
      rw [← hP, coe_mapRingHom, Polynomial.map_map]
      congr 1
      exact RingHom.ext_int _ _
    have e2 : (Polynomial.mapRingHom (algebraMap ℚ K)) (X ^ m - C (((q : ℚ) ^ j) ^ m)) =
        X ^ m - C (((q : K) ^ j) ^ m) := by simp
    rw [e1, e2] at hAB
    have hQ : Polynomial.aeval F (X ^ m - C (((q : K) ^ j) ^ m)) v = 0 := by
      rw [map_sub, aeval_X_pow, aeval_C, LinearMap.sub_apply, hFv,
        Module.algebraMap_end_apply, sub_self]
    have := congrArg (fun T => Polynomial.aeval F T v) hAB
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.aeval_self_charpoly, hQ, map_one, LinearMap.zero_apply, map_zero, add_zero,
      Module.End.one_apply] at this
    exact hv this.symm
  have hiff := Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) ℂ
    (P.map (algebraMap ℤ ℚ)) (X ^ m - C (((q : ℚ) ^ j) ^ m))
  rw [hiff] at hnc
  push_neg at hnc
  obtain ⟨z, hz1, hz2⟩ := hnc
  rw [Polynomial.aeval_map_algebraMap] at hz1
  have hz3 : z ^ m = ((q : ℂ) ^ j) ^ m := by
    simpa [sub_eq_zero] using hz2
  have hz4 : ‖z‖ = (q : ℝ) ^ j := by
    have := congrArg norm hz3
    simp only [norm_pow, Complex.norm_natCast] at this
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hm.ne').1 this
  have h5 := hroots z hz1
  rw [hz4, ← pow_mul] at h5
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have := (pow_right_inj₀ (by linarith) hq1.ne').1 h5
  omega

end OMA_Helpers

open OMA.S_mo_368867 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_368867.main := by
  intro p _ e q he hq
  have hp := (Fact.out : p.Prime)
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  refine ⟨fun M G S hS => ⟨forward p q e hq G S, backward p q e hq he G S hS⟩,
    fun M _ G hG => ?_, fun K V _ _ _ _ _ F w hW => ⟨?_, fun j => ⟨?_, ?_⟩⟩⟩
  · refine backward p q e hq he G _ Set.finite_univ (fun v _ => ?_)
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_finite (Equiv.ofBijective G hG))
    refine ⟨n, hn, ?_⟩
    have := congrArg (fun σ : Equiv.Perm M => σ v) hn1
    simpa [Equiv.Perm.coe_pow] using this
  · intro j v hw hD
    by_contra hv
    obtain ⟨m, hm, hmv⟩ := forward p q e hq _ _ hD v rfl
    have hc0 : ((q : K) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [← Module.End.pow_apply, twist, smul_pow, LinearMap.smul_apply] at hmv
    have hFv : (F ^ m) v = ((q : K) ^ j) ^ m • v := by
      calc (F ^ m) v = ((q : K) ^ j) ^ m • (((q : K) ^ j)⁻¹ ^ m • (F ^ m) v) := by
            rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_smul]
        _ = _ := by rw [hmv]
    exact hw (weight_eig q w hq2 F hW m hm j v hv hFv)
  · rintro ⟨b, hb⟩
    have hc0 : ((q : K) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    choose mi hmi0 hmi using fun i => forward p q e hq _ _ hb (b i) ⟨i, rfl⟩
    have hm0 : 0 < ∏ i, mi i := Finset.prod_pos (fun i _ => hmi0 i)
    have hT : (twist q j F) ^ (∏ i, mi i) = 1 := by
      refine b.ext (fun i => ?_)
      rw [Module.End.pow_apply, Module.End.one_apply]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem mi (Finset.mem_univ i)
      rw [hc]
      exact iter_dvd _ _ _ (hmi i) c
    refine ⟨_, hm0, ?_⟩
    rw [twist, smul_pow] at hT
    rw [pow_mul]
    calc F ^ (∏ i, mi i) = ((q : K) ^ j) ^ (∏ i, mi i) •
          (((q : K) ^ j)⁻¹ ^ (∏ i, mi i) • F ^ (∏ i, mi i)) := by
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_smul]
      _ = _ := by rw [hT]
  · rintro ⟨m, hm0, hFm⟩
    have hc0 : ((q : K) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    refine ⟨Module.finBasis K V, backward p q e hq he _ _ (Set.finite_range _) ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ⟨m, hm0, ?_⟩
    have hT : (twist q j F) ^ m = 1 := by
      rw [twist, smul_pow, hFm, smul_smul, pow_mul, ← mul_pow, inv_mul_cancel₀ hc0, one_pow,
        one_smul]
    rw [← Module.End.pow_apply, hT, Module.End.one_apply]
