import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1

noncomputable section

private def barStep (l : List ℕ) : List ℕ →₀ ℤ :=
  ∑ i : Fin (l.length - 1),
    ((-1 : ℤ) ^ i.val * (Nat.choose (l[i.val]! + l[i.val + 1]!) l[i.val]! : ℤ)) •
      Finsupp.single (l.take i.val ++ (l[i.val]! + l[i.val + 1]!) :: l.drop (i.val + 2)) 1

private def barDiff : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
  Finsupp.linearCombination ℤ barStep

private def Deg (k : ℕ) : Submodule ℤ (List ℕ →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }

private abbrev barHom (k : ℕ) : Type :=
  ↥(LinearMap.ker barDiff ⊓ Deg k) ⧸
    ((Deg (k + 1)).map barDiff).comap (LinearMap.ker barDiff ⊓ Deg k).subtype

private lemma mem_Deg_iff {k : ℕ} {x : List ℕ →₀ ℤ} :
    x ∈ Deg k ↔ ∀ l ∈ x.support, (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k :=
  Finsupp.mem_supported ℤ x

private lemma barStep_nil : barStep [] = 0 := by
  simp [barStep]

private lemma barStep_singleton (a : ℕ) : barStep [a] = 0 := by
  simp [barStep]

private lemma barStep_cons_cons (a b : ℕ) (t : List ℕ) :
    barStep (a :: b :: t) =
      ((Nat.choose (a + b) a : ℤ) • Finsupp.single ((a + b) :: t) 1) -
        (barStep (b :: t)).mapDomain (fun r => a :: r) := by
  have h1 : barStep (a :: b :: t) =
      ∑ i : Fin (t.length + 1),
        ((-1 : ℤ) ^ i.val * (Nat.choose ((a :: b :: t)[i.val]! + (a :: b :: t)[i.val + 1]!)
          (a :: b :: t)[i.val]! : ℤ)) •
          Finsupp.single ((a :: b :: t).take i.val ++
            ((a :: b :: t)[i.val]! + (a :: b :: t)[i.val + 1]!) ::
              (a :: b :: t).drop (i.val + 2)) 1 := by
    unfold barStep
    exact Finset.sum_equiv (finCongr (by simp)) (fun _ => by simp) (fun _ _ => rfl)
  have h2 : barStep (b :: t) =
      ∑ j : Fin t.length,
        ((-1 : ℤ) ^ j.val * (Nat.choose ((b :: t)[j.val]! + (b :: t)[j.val + 1]!)
          (b :: t)[j.val]! : ℤ)) •
          Finsupp.single ((b :: t).take j.val ++
            ((b :: t)[j.val]! + (b :: t)[j.val + 1]!) :: (b :: t).drop (j.val + 2)) 1 := by
    unfold barStep
    exact Finset.sum_equiv (finCongr (by simp)) (fun _ => by simp) (fun _ _ => rfl)
  rw [h1, h2, Fin.sum_univ_succ]
  have hhead :
      ((-1 : ℤ) ^ (0 : Fin (t.length + 1)).val *
        (Nat.choose ((a :: b :: t)[(0 : Fin (t.length + 1)).val]! +
          (a :: b :: t)[(0 : Fin (t.length + 1)).val + 1]!)
          (a :: b :: t)[(0 : Fin (t.length + 1)).val]! : ℤ)) •
        Finsupp.single ((a :: b :: t).take (0 : Fin (t.length + 1)).val ++
          ((a :: b :: t)[(0 : Fin (t.length + 1)).val]! +
            (a :: b :: t)[(0 : Fin (t.length + 1)).val + 1]!) ::
            (a :: b :: t).drop ((0 : Fin (t.length + 1)).val + 2)) (1 : ℤ) =
      (Nat.choose (a + b) a : ℤ) • Finsupp.single ((a + b) :: t) (1 : ℤ) := by
    simp
  rw [hhead, sub_eq_add_neg]
  congr 1
  rw [Finsupp.mapDomain_finsetSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ← neg_smul]
  have ha1 : (a :: b :: t)[j.succ.val]! = (b :: t)[j.val]! := rfl
  have ha2 : (a :: b :: t)[j.succ.val + 1]! = (b :: t)[j.val + 1]! := rfl
  have ha3 : (a :: b :: t).take j.succ.val = a :: (b :: t).take j.val := rfl
  have ha4 : (a :: b :: t).drop (j.succ.val + 2) = (b :: t).drop (j.val + 2) := rfl
  rw [ha1, ha2, ha3, ha4]
  simp only [Fin.val_succ, pow_succ, List.cons_append]
  congr 1
  ring

private lemma deg3_iff (l : List ℕ) :
    ((∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = 3) ↔ l = [1] := by
  constructor
  · rintro ⟨hpos, hdeg⟩
    rcases l with _ | ⟨a, t⟩
    · simp at hdeg
    · rcases t with _ | ⟨b, t'⟩
      · simp at hdeg
        have ha : a = 1 := by omega
        simp [ha]
      · have ha : 0 < a := hpos a (by simp)
        have hb : 0 < b := hpos b (by simp)
        simp at hdeg
        omega
  · rintro rfl
    simp

private lemma deg4_empty (l : List ℕ) :
    ¬ ((∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = 4) := by
  rintro ⟨hpos, hdeg⟩
  rcases l with _ | ⟨a, t⟩
  · simp at hdeg
  · rcases t with _ | ⟨b, t'⟩
    · simp at hdeg
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      simp at hdeg
      omega

private lemma barHom_three_equiv_int : Nonempty (barHom 3 ≃+ ℤ) := by
  have hDeg4 : Deg 4 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    ext l
    by_contra hne
    have hmem : l ∈ x.support := Finsupp.mem_support_iff.mpr hne
    exact deg4_empty l (mem_Deg_iff.mp hx l hmem)
  have hbot : ((Deg 4).map barDiff).comap (LinearMap.ker barDiff ⊓ Deg 3).subtype = ⊥ := by
    rw [hDeg4, Submodule.map_bot, Submodule.comap_bot, Submodule.ker_subtype]
  have hker : Deg 3 ≤ LinearMap.ker barDiff := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hsupp : x = Finsupp.single [1] (x [1]) := by
      ext l
      by_cases hl : l = [1]
      · subst hl; simp
      · rw [Finsupp.single_eq_of_ne hl]
        by_contra hne
        have hmem : l ∈ x.support := Finsupp.mem_support_iff.mpr hne
        exact hl ((deg3_iff l).mp (mem_Deg_iff.mp hx l hmem))
    rw [hsupp, barDiff, Finsupp.linearCombination_single, barStep_singleton, smul_zero]
  let e1 : barHom 3 ≃+ ↥(LinearMap.ker barDiff ⊓ Deg 3) :=
    (Submodule.quotEquivOfEqBot _ hbot).toAddEquiv
  let e2 : ↥(LinearMap.ker barDiff ⊓ Deg 3) ≃+ Deg 3 :=
    { toFun := fun x => ⟨x.val, x.2.2⟩
      invFun := fun y => ⟨y.val, hker y.2, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e3 : Deg 3 ≃+ ℤ :=
    { toFun := fun x => x.val [1]
      invFun := fun m => ⟨Finsupp.single [1] m, by
        rw [mem_Deg_iff]
        intro l hl
        have h1 : l = [1] := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
        exact (deg3_iff l).mpr h1⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext l
        by_cases hl : l = [1]
        · subst hl; simp
        · rw [Finsupp.single_eq_of_ne hl]
          by_contra hne
          exact hl ((deg3_iff l).mp (mem_Deg_iff.mp x.2 l (Finsupp.mem_support_iff.mpr (Ne.symm hne))))
      right_inv := fun m => by simp
      map_add' := fun x y => by simp }
  exact ⟨(e1.trans e2).trans e3⟩

-- Contracting homotopy for k >= 1, k != 3

private def hStep (k : ℕ) : List ℕ → (List ℕ →₀ ℤ)
  | (a + 2) :: t => ((Nat.factorial k / (a + 2) : ℕ) : ℤ) • Finsupp.single (1 :: (a + 1) :: t) 1
  | _ => 0

private def hMap (k : ℕ) : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
  Finsupp.linearCombination ℤ (hStep k)

private lemma hStep_mem_Deg {k : ℕ} {l : List ℕ}
    (hl : (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k) :
    hStep k l ∈ Deg (k + 1) := by
  rcases l with _ | ⟨a, t⟩
  · simp [hStep]
  · rcases a with _ | _ | c
    · simp [hStep]
    · simp [hStep]
    · simp only [hStep]
      rw [mem_Deg_iff]
      intro r hr
      have hr' : r = 1 :: (c + 1) :: t := by
        have hsub := Finsupp.support_smul (b := ((Nat.factorial k / (c + 2) : ℕ) : ℤ))
          (g := Finsupp.single (1 :: (c + 1) :: t) (1 : ℤ)) hr
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset hsub)
      subst hr'
      constructor
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hxt
        · omega
        · omega
        · exact hl.1 x (List.mem_cons_of_mem _ hxt)
      · have hdeg := hl.2
        simp at hdeg ⊢
        omega

private lemma hMap_mem_Deg {k : ℕ} {x : List ℕ →₀ ℤ} (hx : x ∈ Deg k) :
    hMap k x ∈ Deg (k + 1) := by
  rw [hMap, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun l hl => ?_
  exact Submodule.smul_mem _ _ (hStep_mem_Deg (mem_Deg_iff.mp hx l hl))

private lemma hMap_mapDomain_cons_one (k : ℕ) (x : List ℕ →₀ ℤ) :
    hMap k (x.mapDomain (fun r => 1 :: r)) = 0 := by
  refine Finsupp.induction_linear x (by simp) (fun a b ha hb => by
    rw [Finsupp.mapDomain_add, map_add, ha, hb, add_zero]) (fun l m => by
    rw [Finsupp.mapDomain_single, hMap, Finsupp.linearCombination_single]
    have h0 : hStep k (1 :: l) = 0 := rfl
    rw [h0, smul_zero])

private lemma hMap_mapDomain_cons_add_two (k c : ℕ) (x : List ℕ →₀ ℤ) :
    hMap k (x.mapDomain (fun r => (c + 2) :: r)) =
      ((Nat.factorial k / (c + 2) : ℕ) : ℤ) • x.mapDomain (fun r => 1 :: (c + 1) :: r) := by
  refine Finsupp.induction_linear x (by simp) (fun a b ha hb => by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, map_add, smul_add, ha, hb]) (fun l m => by
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hMap, Finsupp.linearCombination_single, hStep]
    rw [smul_smul, mul_comm, ← smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one])

private lemma choose_mul_fact_div {a b k : ℕ} (ha : 1 ≤ a) (hab : a + b ≤ k) :
    (Nat.choose (a + b) a : ℤ) * ((Nat.factorial k / (a + b) : ℕ) : ℤ) =
      (Nat.choose (a - 1 + b) (a - 1) : ℤ) * ((Nat.factorial k / a : ℕ) : ℤ) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hnat : Nat.choose (a' + 1 + b) (a' + 1) * (Nat.factorial k / (a' + 1 + b)) =
      Nat.choose (a' + b) a' * (Nat.factorial k / (a' + 1)) := by
    have hpos : 0 < (a' + 1) * (a' + 1 + b) := by positivity
    apply Nat.mul_left_cancel hpos
    have hd1 : a' + 1 + b ∣ Nat.factorial k := Nat.dvd_factorial (by omega) hab
    have hd2 : a' + 1 ∣ Nat.factorial k := Nat.dvd_factorial (by omega) (by omega)
    have hm1 : (a' + 1 + b) * (Nat.factorial k / (a' + 1 + b)) = Nat.factorial k :=
      Nat.mul_div_cancel' hd1
    have hm2 : (a' + 1) * (Nat.factorial k / (a' + 1)) = Nat.factorial k :=
      Nat.mul_div_cancel' hd2
    have hch : (a' + b + 1) * Nat.choose (a' + b) a' =
        Nat.choose (a' + b + 1) (a' + 1) * (a' + 1) :=
      Nat.add_one_mul_choose_eq (a' + b) a'
    have hcomm : a' + 1 + b = a' + b + 1 := by omega
    calc
      (a' + 1) * (a' + 1 + b) * (Nat.choose (a' + 1 + b) (a' + 1) * (Nat.factorial k / (a' + 1 + b)))
          = (Nat.choose (a' + 1 + b) (a' + 1) * (a' + 1)) *
              ((a' + 1 + b) * (Nat.factorial k / (a' + 1 + b))) := by ring
      _ = (Nat.choose (a' + b + 1) (a' + 1) * (a' + 1)) * Nat.factorial k := by rw [hm1, hcomm]
      _ = ((a' + b + 1) * Nat.choose (a' + b) a') * Nat.factorial k := by rw [← hch]
      _ = (a' + 1 + b) * Nat.choose (a' + b) a' * ((a' + 1) * (Nat.factorial k / (a' + 1))) := by
            rw [← hcomm, hm2]
      _ = (a' + 1) * (a' + 1 + b) * (Nat.choose (a' + b) a' * (Nat.factorial k / (a' + 1))) := by
            ring
  simpa using congrArg (Nat.cast (R := ℤ)) hnat

private lemma barDiff_hStep_add_hMap_barStep {k : ℕ} {l : List ℕ}
    (hpos : ∀ a ∈ l, 0 < a) (hsum2 : 2 ≤ l.sum) (hsumk : l.sum ≤ k) :
    barDiff (hStep k l) + hMap k (barStep l) = (Nat.factorial k : ℤ) • Finsupp.single l 1 := by
  rcases l with _ | ⟨a, t⟩
  · simp at hsum2
  · rcases a with _ | a'
    · exfalso; have := hpos 0 (by simp); omega
    · rcases a' with _ | c
      · -- a = 1
        rcases t with _ | ⟨b, t'⟩
        · simp at hsum2
        · have hb : 0 < b := hpos b (by simp)
          obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
          have h1 : hStep k (1 :: (b' + 1) :: t') = 0 := rfl
          rw [h1, map_zero, zero_add, barStep_cons_cons, map_sub, map_smul,
            hMap_mapDomain_cons_one, sub_zero]
          have hsum_eq : 1 + (b' + 1) = b' + 2 := by omega
          have hchoose : Nat.choose (b' + 2) 1 = b' + 2 := Nat.choose_one_right (b' + 2)
          rw [hMap, Finsupp.linearCombination_single, one_smul, hsum_eq, hStep,
            show (0 + 1 : ℕ) = 1 from rfl, hchoose, smul_smul]
          have hdvd : b' + 2 ∣ Nat.factorial k := by
            apply Nat.dvd_factorial (by omega)
            simp at hsumk; omega
          have hmul : ((b' + 2 : ℕ) : ℤ) * ((Nat.factorial k / (b' + 2) : ℕ) : ℤ) =
              (Nat.factorial k : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd
          rw [hmul]
      · -- a = c + 2
        rcases t with _ | ⟨b, t'⟩
        · -- l = [c + 2]
          rw [barStep_singleton, map_zero, add_zero]
          simp only [hStep, barDiff, map_smul, Finsupp.linearCombination_single, one_smul,
            barStep_cons_cons, barStep_singleton, Finsupp.mapDomain_zero, sub_zero]
          have hsum_eq : 1 + (c + 1) = c + 2 := by omega
          have hch : Nat.choose (c + 2) 1 = c + 2 := Nat.choose_one_right (c + 2)
          rw [hsum_eq, hch, smul_smul]
          have hdvd : c + 2 ∣ Nat.factorial k := by
            apply Nat.dvd_factorial (by omega)
            simp at hsumk; omega
          have hmul : ((Nat.factorial k / (c + 2) : ℕ) : ℤ) * ((c + 2 : ℕ) : ℤ) =
              (Nat.factorial k : ℤ) := by
            rw [mul_comm]; exact_mod_cast Nat.mul_div_cancel' hdvd
          rw [hmul]
        · -- l = (c + 2) :: b :: t'
          have hb : 0 < b := hpos b (by simp)
          -- Compute barDiff (hStep k ((c + 2) :: b :: t'))
          have hLHS1 : barDiff (hStep k ((c + 2) :: b :: t')) =
              (Nat.factorial k : ℤ) • Finsupp.single ((c + 2) :: b :: t') 1 -
              (((Nat.factorial k / (c + 2) : ℕ) : ℤ) * (Nat.choose (c + 1 + b) (c + 1) : ℤ)) •
                Finsupp.single (1 :: (c + 1 + b) :: t') 1 +
              ((Nat.factorial k / (c + 2) : ℕ) : ℤ) •
                (barStep (b :: t')).mapDomain (fun r => 1 :: (c + 1) :: r) := by
            simp only [hStep, barDiff, map_smul, Finsupp.linearCombination_single, one_smul]
            rw [barStep_cons_cons, barStep_cons_cons, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
              Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
            have hcomp : (fun r => 1 :: r) ∘ (fun r => (c + 1) :: r) = fun r => 1 :: (c + 1) :: r := rfl
            rw [hcomp]
            have h1c : 1 + (c + 1) = c + 2 := by omega
            have hch : Nat.choose (c + 2) 1 = c + 2 := Nat.choose_one_right (c + 2)
            rw [h1c, hch, smul_sub, smul_sub, smul_smul, smul_smul]
            have hdvd : c + 2 ∣ Nat.factorial k := by
              apply Nat.dvd_factorial (by omega)
              simp at hsumk; omega
            have hmul : ((Nat.factorial k / (c + 2) : ℕ) : ℤ) * ((c + 2 : ℕ) : ℤ) =
                (Nat.factorial k : ℤ) := by
              rw [mul_comm]; exact_mod_cast Nat.mul_div_cancel' hdvd
            rw [hmul, sub_sub_eq_add_sub, add_comm]
            abel
          -- Compute hMap k (barStep ((c + 2) :: b :: t'))
          have hLHS2 : hMap k (barStep ((c + 2) :: b :: t')) =
              ((Nat.choose (c + 2 + b) (c + 2) : ℤ) * ((Nat.factorial k / (c + 2 + b) : ℕ) : ℤ)) •
                Finsupp.single (1 :: (c + 1 + b) :: t') 1 -
              ((Nat.factorial k / (c + 2) : ℕ) : ℤ) •
                (barStep (b :: t')).mapDomain (fun r => 1 :: (c + 1) :: r) := by
            rw [barStep_cons_cons, map_sub, map_smul, hMap_mapDomain_cons_add_two]
            congr 1
            have hadd : c + 2 + b = (c + b) + 2 := by omega
            have hadd1 : c + b + 1 = c + 1 + b := by omega
            rw [hMap, Finsupp.linearCombination_single, one_smul, hadd, hStep, hadd1, ← hadd, smul_smul]
          rw [hLHS1, hLHS2]
          have hcoeff := choose_mul_fact_div (a := c + 2) (b := b) (k := k) (by omega) (by simp at hsumk; omega)
          have hsub1 : c + 2 - 1 = c + 1 := by omega
          rw [hsub1] at hcoeff
          rw [hcoeff, mul_comm (Nat.choose (c + 1 + b) (c + 1) : ℤ)]
          abel

private lemma sum_ge_two_and_le {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) {l : List ℕ}
    (hl : (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k) :
    2 ≤ l.sum ∧ l.sum ≤ k := by
  constructor
  · rcases l with _ | ⟨a, t⟩
    · simp at hl; omega
    · rcases t with _ | ⟨b, t'⟩
      · have ha : 0 < a := hl.1 a (by simp)
        have hdeg := hl.2
        simp at hdeg ⊢
        omega
      · have ha : 0 < a := hl.1 a (by simp)
        have hb : 0 < b := hl.1 b (by simp)
        simp; omega
  · have := hl.2; omega

private lemma finite_deg_support (k : ℕ) :
    Finite { l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k } := by
  let f : { l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k } →
      (Fin (k + 1) → Option (Fin (k + 1))) :=
    fun ⟨l, hl⟩ i =>
      if h : i.val < l.length then
        some ⟨l.get ⟨i.val, h⟩, by
          have h1 : l.get ⟨i.val, h⟩ ≤ l.sum := List.le_sum_of_mem (List.get_mem l ⟨i.val, h⟩)
          have h2 := hl.2; omega⟩
      else none
  refine Finite.of_injective f ?_
  intro ⟨l1, h1⟩ ⟨l2, h2⟩ heq
  apply Subtype.ext
  have hlen : l1.length = l2.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : l1.length < k + 1 := by have := h1.2; omega
      have hfi := congrFun heq ⟨l1.length, hk⟩
      simp [f, hlt] at hfi
    · have hk : l2.length < k + 1 := by have := h2.2; omega
      have hfi := congrFun heq ⟨l2.length, hk⟩
      simp [f, hgt] at hfi
  refine List.ext_get hlen fun i hi1 hi2 => ?_
  have hk : i < k + 1 := by
    have hdeg := h1.2
    have hi1' : i < l1.length := hi1
    omega
  have hfi := congrFun heq ⟨i, hk⟩
  simp only [f, hi1, hi2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hfi
  exact hfi

private lemma finite_of_fg_torsion {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] (m : ℕ) (hm : 0 < m) (htor : ∀ x : M, (m : ℤ) • x = 0) :
    Finite M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let e : (s → Fin m) → M := fun f => ∑ g : s, ((f g).val : ℤ) • g.val
  refine Finite.of_surjective e ?_
  intro x
  have hx : x ∈ Submodule.span ℤ (s : Set M) := by rw [hs]; trivial
  rw [Submodule.mem_span_finset] at hx
  obtain ⟨c, _, rfl⟩ := hx
  let f : s → Fin m := fun g =>
    ⟨((c g.val) % (m : ℤ)).toNat, by
      have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      have h0 : 0 ≤ (c g.val) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hmZ)
      have hlt : (c g.val) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      omega⟩
  refine ⟨f, ?_⟩
  change ∑ g : s, ((f g).val : ℤ) • g.val = ∑ g ∈ s, c g • g
  rw [← Finset.sum_attach s (fun g => c g • g)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have h0 : 0 ≤ (c g.val) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hmZ)
  have hcast : ((f g).val : ℤ) = (c g.val) % (m : ℤ) := Int.toNat_of_nonneg h0
  rw [hcast]
  have hdiv : (c g.val) % (m : ℤ) + (m : ℤ) * ((c g.val) / (m : ℤ)) = c g.val := by
    linarith [Int.mul_ediv_add_emod (c g.val) (m : ℤ)]
  conv_rhs => rw [← hdiv]
  rw [add_smul, mul_comm, mul_smul, htor g.val, smul_zero, add_zero]

private lemma finite_barHom_of_ne_three (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    Finite (barHom k) := by
  let S : Set (List ℕ) := { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }
  have : Finite S := finite_deg_support k
  have : Module.Finite ℤ (Deg k) := by
    let e := Finsupp.supportedEquivFinsupp (M := ℤ) (R := ℤ) S
    exact Module.Finite.equiv e.symm
  have : IsNoetherian ℤ (Deg k) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Deg k)
  let Ksub : Submodule ℤ (Deg k) := (LinearMap.ker barDiff).comap (Deg k).subtype
  have : Module.Finite ℤ Ksub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Ksub)
  let eK : Ksub ≃ₗ[ℤ] ↥(LinearMap.ker barDiff ⊓ Deg k) :=
    { toFun := fun x => ⟨x.val.val, x.2, x.val.2⟩
      invFun := fun y => ⟨⟨y.val, y.2.2⟩, y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite ℤ ↥(LinearMap.ker barDiff ⊓ Deg k) := Module.Finite.equiv eK
  have : Module.Finite ℤ (barHom k) := Module.Finite.of_surjective
    (Submodule.mkQ (((Deg (k + 1)).map barDiff).comap (LinearMap.ker barDiff ⊓ Deg k).subtype))
    (Submodule.mkQ_surjective _)
  refine finite_of_fg_torsion (Nat.factorial k) (Nat.factorial_pos k) ?_
  intro q
  refine Quotient.inductionOn' q fun x => ?_
  change Submodule.Quotient.mk ((Nat.factorial k : ℤ) • x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rw [Submodule.mem_comap]
  refine ⟨hMap k x.val, hMap_mem_Deg x.2.2, ?_⟩
  have hhtpy : ∀ y : List ℕ →₀ ℤ, y ∈ Deg k →
      barDiff (hMap k y) + hMap k (barDiff y) = (Nat.factorial k : ℤ) • y := by
    intro y hy
    have hsum_y : y = ∑ l ∈ y.support, Finsupp.single l (y l) := by
      simpa [Finsupp.sum] using (Finsupp.sum_single y).symm
    conv_lhs => rw [hsum_y]
    conv_rhs => rw [hsum_y]
    rw [map_sum, map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_mem := mem_Deg_iff.mp hy l hl
    have ⟨hsum2, hsumk⟩ := sum_ge_two_and_le hk1 hk3 hl_mem
    have hsingle : Finsupp.single l (y l) = (y l) • Finsupp.single l (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h1 : hMap k (Finsupp.single l (1 : ℤ)) = hStep k l := by
      rw [hMap, Finsupp.linearCombination_single, one_smul]
    have h2 : barDiff (Finsupp.single l (1 : ℤ)) = barStep l := by
      rw [barDiff, Finsupp.linearCombination_single, one_smul]
    rw [hsingle, map_smul, map_smul, map_smul, map_smul, h1, h2, ← smul_add,
      barDiff_hStep_add_hMap_barStep hl_mem.1 hsum2 hsumk, smul_comm]
  have hxy := hhtpy x.val x.2.2
  have hker : barDiff x.val = 0 := x.2.1
  rw [hker, map_zero, add_zero] at hxy
  exact hxy

end

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1
  dsimp only
  exact ⟨OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1.barHom_three_equiv_int,
    OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1.finite_barHom_of_ne_three⟩
