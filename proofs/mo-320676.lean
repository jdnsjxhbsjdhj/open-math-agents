import OMAStatements.S_mo_320676
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_320676
open scoped BigOperators

namespace OMA.P_mo_320676

lemma fs {n : Nat} (f : Fin n → Int) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]

abbrev L {k n : Nat} := @linComb k n

lemma addL {k n} (A : Fin k → Fin n → Int) (x y : Fin k → Int) :
    L A (x + y) = L A x + L A y := by
  ext j
  simp [linComb, fs, add_mul, Finset.sum_add_distrib]

lemma subL {k n} (A : Fin k → Fin n → Int) (x y : Fin k → Int) :
    L A (x - y) = L A x - L A y := by
  ext j
  simp [linComb, fs, sub_mul, Finset.sum_sub_distrib]

lemma scaleL {k n} (A : Fin k → Fin n → Int) (d : Int) (x : Fin k → Int) :
    L A (vecScale d x) = vecScale d (L A x) := by
  ext j
  simp [linComb, vecScale, fs, Finset.mul_sum, mul_assoc]

lemma compL {a b c} (A : Fin b → Fin c → Int) (B : Fin a → Fin b → Int)
    (x : Fin a → Int) : L A (L B x) = L (fun i => L A (B i)) x := by
  ext j
  simp only [linComb, fs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma basisL {k n} (A : Fin k → Fin n → Int) (i : Fin k) :
    L A (stdBasis i) = A i := by
  ext j
  simp [linComb, fs, stdBasis, ite_mul]

lemma diagL {n} (d : Int) (x : Fin n → Int) :
    L (fun i => vecScale d (stdBasis i)) x = vecScale d x := by
  ext j
  simp [linComb, vecScale, stdBasis, fs, mul_ite, Finset.sum_ite_eq', mul_comm]

lemma splitL {n r} (A : Fin r → Fin n → Int) (B : Fin n → Fin r → Int)
    (E : Fin r → Fin r → Int) (d : Int) (hd : d ≠ 0)
    (h₁ : ∀ i, L E (L B (A i)) = vecScale d (stdBasis i))
    (h₂ : ∀ i, L B (L A (E i)) = vecScale d (stdBasis i)) :
    (∀ x y u v, L B u = 0 → L B v = 0 →
      L A x + u = L A y + v → x = y ∧ u = v) ∧
    (∀ w, ∃ x u, L B u = 0 ∧ vecScale (Int.ofNat d.natAbs) w = L A x + u) ∧
    (∀ w, L B (vecScale d w - L A (L E (L B w))) = 0) ∧
    (∀ x, vecScale d (L A x) - L A (L E (L B (L A x))) = 0) := by
  have left (x : Fin r → Int) : L E (L B (L A x)) = vecScale d x := by
    rw [compL B, compL E]
    simp only [h₁, diagL]
  have right (x : Fin r → Int) : L B (L A (L E x)) = vecScale d x := by
    rw [compL A, compL B]
    simp only [h₂, diagL]
  have proj (w : Fin n → Int) : L B (vecScale d w - L A (L E (L B w))) = 0 := by
    rw [subL, scaleL, right, sub_self]
  refine ⟨?_, ?_, proj, fun x => by rw [left, scaleL, sub_self]⟩
  · intro x y u v hu hv h
    have e := congrArg (L B) h
    rw [addL, addL, hu, hv, add_zero, add_zero] at e
    have f := congrArg (L E) e
    change L E (L B (L A x)) = L E (L B (L A y)) at f
    rw [left, left] at f
    have xy : x = y := funext fun j => mul_left_cancel₀ hd (congrFun f j)
    exact ⟨xy, add_left_cancel (xy ▸ h)⟩
  · intro w
    obtain ha | ha := Int.natAbs_eq d
    · refine ⟨L E (L B w), _, proj w, ?_⟩
      change vecScale (↑d.natAbs) w = L A (L E (L B w)) + (vecScale d w - L A (L E (L B w)))
      rw [← ha]
      abel
    · refine ⟨L E (L B (-w)), _, proj (-w), ?_⟩
      change vecScale (↑d.natAbs) w =
        L A (L E (L B (-w))) + (vecScale d (-w) - L A (L E (L B (-w))))
      rw [add_sub_cancel]
      ext j
      have habs : (↑d.natAbs : Int) = -d := by
        simpa only [neg_neg] using (congrArg (fun x : Int => -x) ha).symm
      simp only [vecScale, habs, Pi.neg_apply, neg_mul, mul_neg]

abbrev pair {n r} (V : Fin r → Fin n → Int) (t : Fin n) (j : Fin r) := V j t

lemma dual {n r} (A : Fin r → Fin n → Int) (x : Fin r → Int) (v : Fin n → Int) :
    dot (L A x) v = dot x (L (pair A) v) := by
  change L (pair fun (_ : Fin 1) => v) (L A x) 0 = _
  rw [compL]
  simp [linComb, pair, dot, mul_comm]

lemma abChar {n r} (D : SplitRootDatum n r) (v : Fin n → Int) :
    InAbChar D v ↔ L (pair D.coroot) v = 0 := by
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

lemma centerChar {n r} (D : SplitRootDatum n r) (v : Fin n → Int) :
    InCenterCochar D v ↔ L (pair D.root) v = 0 := by
  simp only [InCenterCochar, funext_iff, linComb, pair, dot, mul_comm, Pi.zero_apply]

lemma cartan {n r} (D : SplitRootDatum n r) (i j : Fin r) :
    L (pair D.coroot) (D.root i) j = L (pair D.root) (D.coroot j) i := by
  simp only [linComb, pair, mul_comm]

lemma cartanAdj {n r} (D : SplitRootDatum n r) (i : Fin r) :
    L D.adj (L (pair D.coroot) (D.root i)) = vecScale D.detC (stdBasis i) := by
  ext j
  simpa [linComb, dot, pair, vecScale, stdBasis, mul_ite, eq_comm (a := i)] using D.cartan_mul_adj i j

lemma adjCartan {n r} (D : SplitRootDatum n r) (i : Fin r) :
    L (pair D.coroot) (L D.root (D.adj i)) = vecScale D.detC (stdBasis i) := by
  rw [compL]
  ext j
  simpa [linComb, dot, pair, vecScale, stdBasis, mul_ite, eq_comm (a := i)] using D.adj_mul_cartan i j

lemma adjCartanT {n r} (D : SplitRootDatum n r) (i : Fin r) :
    L (pair D.adj) (L (pair D.root) (D.coroot i)) = vecScale D.detC (stdBasis i) := by
  ext j
  simpa [← cartan, linComb, dot, pair, vecScale, stdBasis, mul_ite, mul_comm] using D.adj_mul_cartan j i

lemma cartanAdjT {n r} (D : SplitRootDatum n r) (i : Fin r) :
    L (pair D.root) (L D.coroot (pair D.adj i)) = vecScale D.detC (stdBasis i) := by
  rw [compL]
  ext j
  simpa [← cartan, linComb, dot, pair, vecScale, stdBasis, mul_ite, mul_comm] using D.cartan_mul_adj j i

lemma dotBasis {n} (i : Fin n) (w : Fin n → Int) : dot (stdBasis i) w = w i := by
  simp [dot, stdBasis, fs, ite_mul]

abbrev G (k : Nat) := L (glnRoot (k + 1))

lemma glStep {k} (c : Fin (k + 1) → Int) :
    G (k + 1) c = Fin.cons (c 0) (G k (fun i => c i.succ) - vecScale (c 0) (stdBasis 0)) := by
  have shifted (i : Fin k) (j : Fin (k + 1)) :
      glnRoot (k + 1 + 1) i.succ j.succ = glnRoot (k + 1) i j := by
    simp only [glnRoot, Fin.val_succ]
    simp only [show j.val + 1 = i.val + 1 ↔ j.val = i.val by omega,
      show j.val + 1 = i.val + 1 + 1 ↔ j.val = i.val + 1 by omega]
  ext t
  refine Fin.cases ?_ (fun j => ?_) t
  · simp [G, linComb, fs, glnRoot, Fin.sum_univ_succ]
  · have first (j : Fin (k + 1)) :
        glnRoot (k + 1 + 1) (0 : Fin (k + 1)) j.succ = -stdBasis 0 j := by
      simp only [glnRoot, Fin.val_succ, Fin.val_zero, Nat.succ_ne_zero, if_false, zero_add,
        stdBasis, neg_ite, neg_zero]
      simp only [show j.val + 1 = 1 ↔ j = 0 by rw [Fin.ext_iff, Fin.val_zero]; omega]
    simp only [G, linComb, fs, Fin.cons_succ, Pi.sub_apply, vecScale]
    change (∑ i : Fin (k + 1), c i * glnRoot (k + 1 + 1) i j.succ) =
      (∑ i : Fin k, c i.succ * glnRoot (k + 1) i j) - c 0 * stdBasis 0 j
    rw [Fin.sum_univ_succ]
    simp only [shifted, first, mul_neg, sub_eq_add_neg, add_comm]

lemma glZero (k : Nat) (c : Fin k → Int) : ∑ t, G k c t = 0 := by
  induction k with
  | zero => simp [G, linComb, fs]
  | succ k ih =>
    rw [glStep, Fin.sum_univ_succ]
    simp [Finset.sum_sub_distrib, vecScale, stdBasis, mul_ite, ih]

lemma glInj (k : Nat) : Function.Injective (G k) := by
  induction k with
  | zero => intro c e _; ext i; exact Fin.elim0 i
  | succ k ih =>
    intro c e h
    rw [glStep, glStep] at h
    have h₀ := congrFun h 0
    simp only [Fin.cons_zero] at h₀
    have h₁ := congrArg Fin.tail h
    simp only [Fin.tail_cons, h₀] at h₁
    have h₂ := ih (sub_left_inj.mp h₁)
    ext i
    exact Fin.cases h₀ (congrFun h₂) i

lemma glSurj (k : Nat) (w : Fin (k + 1) → Int) (h : ∑ t, w t = 0) :
    ∃ c, G k c = w := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, funext (fun t => ?_)⟩
    have ht : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst t
    simpa [G, linComb, fs, Fin.sum_univ_one] using h.symm
  | succ k ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨c, hc⟩ := ih (Fin.tail w + vecScale (w 0) (stdBasis 0)) (by
      simpa [Finset.sum_add_distrib, vecScale, stdBasis, mul_ite, add_comm, Fin.tail] using h)
    refine ⟨Fin.cons (w 0) c, ?_⟩
    simp only [glStep, Fin.cons_zero, Fin.cons_succ, hc, add_sub_cancel_right]
    exact Fin.cons_self_tail w

lemma glMap {k} (c : Fin k → Int) (m : Int) :
    glnIsogenyCharMap (k + 1) c m = G k c + (fun _ => m) := by
  ext t
  simp [glnIsogenyCharMap, vecAdd, vecScale, glnDet]

lemma glSum {k} (c : Fin k → Int) (m : Int) :
    (∑ t, glnIsogenyCharMap (k + 1) c m t) = (Int.ofNat (k + 1)) * m := by
  rw [glMap]
  simp [Finset.sum_add_distrib, glZero]

lemma glImage {k} (w : Fin (k + 1) → Int) :
    (∃ c m, w = glnIsogenyCharMap (k + 1) c m) ↔
      ∃ q : Int, finSumInt w = Int.ofNat (k + 1) * q := by
  constructor
  · rintro ⟨c, m, rfl⟩
    exact ⟨m, (fs _).trans (glSum c m)⟩
  · rintro ⟨m, hm⟩
    obtain ⟨c, hc⟩ := glSurj k (w - fun _ => m) (by
      rw [fs] at hm
      simp [Finset.sum_sub_distrib, hm])
    exact ⟨c, m, by rw [glMap, hc, sub_add_cancel]⟩

end OMA.P_mo_320676

open OMA.P_mo_320676

theorem OMA.solution : type_of% @OMA.S_mo_320676.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r D
    obtain ⟨hi, hs, _, _⟩ := splitL D.root _ D.adj _ D.detC_ne_zero (cartanAdj D) (adjCartan D)
    simp only [abChar, isogenyCharMap, show @vecAdd n = (· + ·) from rfl]
    exact ⟨hi, ⟨Int.natAbs_pos.mpr D.detC_ne_zero, hs⟩,
      fun i => by change L D.root (stdBasis i) + 0 = _; rw [basisL, add_zero],
      fun _ => rfl, fun i j => dotBasis i _, fun i => (dotBasis i _).trans (D.pairing_diag i),
      fun c v => by change dot (L D.root c + 0) v = _; rw [add_zero, dual]; congr; ext j; simp [linComb, dot, pair, isogenyAdCocharMap, mul_comm]⟩
  · intro n r D
    obtain ⟨hi, hs, _, _⟩ := splitL D.coroot _ (pair D.adj) _ D.detC_ne_zero (adjCartanT D) (cartanAdjT D)
    simpa only [centerChar, dualIsogenyCocharMap, show @vecAdd n = (· + ·) from rfl] using And.intro hi hs
  · intro n r D
    obtain ⟨_, _, hp, hz⟩ := splitL D.root _ D.adj _ D.detC_ne_zero (cartanAdj D) (adjCartan D)
    refine ⟨fun w => (abChar D _).mpr (hp w), hz, ?_⟩
    intro w μ h
    change L (pair fun (_ : Fin 1) => μ) (vecScale D.detC w - L D.root (L D.adj (L (pair D.coroot) w))) 0 = _
    rw [subL, scaleL]
    change D.detC * dot w μ - dot (L D.root (L D.adj (L (pair D.coroot) w))) μ = _
    rw [dual, (centerChar D μ).mp h]
    simp [dot, fs]
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨?_, glImage, ?_, ?_, by simp [dot, glnDet, fs]⟩
      · intro c e m p h
        have he := (glSum c m).symm.trans ((congrArg (fun f => ∑ i, f i) h).trans (glSum e p))
        have hm : m = p := mul_left_cancel₀ (by change ((k + 1 : Nat) : Int) ≠ 0; omega) he
        subst p
        rw [glMap, glMap] at h
        exact ⟨glInj k (add_right_cancel h), rfl⟩
      · intro w
        apply (glImage _).mpr
        exact ⟨finSumInt w, by simp [fs, vecScale, Finset.mul_sum]⟩
      · intro h
        obtain ⟨q, hq⟩ := (glImage _).mp h
        simp [fs, stdBasis] at hq
        have hd : (Int.ofNat (k + 1)) ∣ 1 := ⟨q, hq⟩
        have hh := Int.eq_one_of_dvd_one (by change 0 ≤ ((k + 1 : Nat) : Int); omega : 0 ≤ Int.ofNat (k + 1)) hd
        change ((k + 1 : Nat) : Int) = 1 at hh
        omega
