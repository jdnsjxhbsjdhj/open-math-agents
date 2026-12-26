import OMAStatements.S_arxiv_2007_13365
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2007_13365

theorem card_sh (p q : ℕ) [DecidablePred (IsShuffle p q)] :
    (Finset.univ.filter (IsShuffle p q)).card = (p + q).choose p := by
  have h0 : ((Finset.univ : Finset (Fin (p+q))).powersetCard p).card = (p+q).choose p := by simp
  rw [← h0]
  have hcard : ∀ σ : Equiv.Perm (Fin (p+q)),
      (Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a))).card = p := fun σ =>
    (Finset.card_image_of_injective _ (σ.injective.comp (Fin.castAdd_injective p q))).trans (Finset.card_fin p)
  refine Finset.card_bij (fun σ _ => Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a))) ?_ ?_ ?_
  · exact fun σ _ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard σ⟩
  · intro σ hσ τ hτ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
    have h1 := Finset.orderEmbOfFin_unique (hcard σ) (f := fun a : Fin p => σ (Fin.castAdd q a))
      (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hσ.1
    have h2 := Finset.orderEmbOfFin_unique (hcard σ) (f := fun a : Fin p => τ (Fin.castAdd q a))
      (fun a => by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hτ.1
    have hc : ((Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a)))ᶜ).card = q := by
      rw [Finset.card_compl, hcard]; simp
    have hn : ∀ (ρ : Equiv.Perm (Fin (p+q))) (b : Fin q),
        ρ (Fin.natAdd p b) ∈ (Finset.univ.image (fun a : Fin p => ρ (Fin.castAdd q a)))ᶜ := by
      intro ρ b
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a ha
      have := congrArg Fin.val (ρ.injective ha)
      simp at this
      omega
    have h3 := Finset.orderEmbOfFin_unique hc (f := fun b : Fin q => σ (Fin.natAdd p b)) (hn σ) hσ.2
    have h4 := Finset.orderEmbOfFin_unique hc (f := fun b : Fin q => τ (Fin.natAdd p b))
      (fun b => by rw [h]; exact hn τ b) hτ.2
    ext1 a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · exact congrFun (h1.trans h2.symm) a
    · exact congrFun (h3.trans h4.symm) b
  · intro S hS
    have hS1 := (Finset.mem_powersetCard.1 hS).2
    have hS2 : Sᶜ.card = q := by rw [Finset.card_compl, hS1]; simp
    let e : Equiv.Perm (Fin (p+q)) := finSumFinEquiv.symm.trans (finSumEquivOfFinset hS1 hS2)
    have e1 : ∀ a, e (Fin.castAdd q a) = S.orderEmbOfFin hS1 a := fun a => by simp [e]
    have e2 : ∀ b, e (Fin.natAdd p b) = Sᶜ.orderEmbOfFin hS2 b := fun a => by simp [e]
    refine ⟨e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · simp only [e1]; exact (S.orderEmbOfFin hS1).strictMono
      · simp only [e2]; exact (Sᶜ.orderEmbOfFin hS2).strictMono
    · simp only [e1]
      ext z
      have := Finset.range_orderEmbOfFin S hS1
      rw [← Finset.mem_coe (s := S), ← this]
      simp

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (ζ : I → I → K → K → Kˣ)

theorem card_Sh (v₁ v₂ : I → ℕ) : (Shuffles v₁ v₂).card = ∏ i, (v₁ i + v₂ i).choose (v₁ i) := by
  classical
  rw [show Shuffles v₁ v₂ = Fintype.piFinset fun i => Finset.univ.filter (IsShuffle (v₁ i) (v₂ i)) by
    ext; simp [Shuffles], Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => card_sh _ _

variable {v v₁ v₂ : I → ℕ}

def E : (∀ i : I, Fin (v i + 1)) ≃ splitSub v :=
  ⟨fun g => ⟨fun i => g i, fun i => (g i).is_le⟩, fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩,
    fun _ => rfl, fun _ => rfl⟩

instance : Fintype (splitSub v) := .ofEquiv _ E

theorem altsum :
    ∑ s : splitSub v, ((Shuffles s.1 (v - s.1)).card : K) * (-1) ^ totalDeg s.1 = if v = 0 then 1 else 0 := by
  have h1 : ∀ g : (∀ i : I, Fin (v i + 1)), ((Shuffles (E g).1 (v - (E g).1)).card : K) * (-1) ^ totalDeg (E g).1
      = ∏ i, (-1 : K) ^ (g i : ℕ) * (v i).choose (g i) := fun g => by
    rw [card_Sh, totalDeg, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [show (E g).1 i + (v - (E g).1) i = v i from Nat.add_sub_of_le (g i).is_le, mul_comm]; rfl
  have h3 : ∀ i, ∑ k : Fin (v i + 1), (-1 : K) ^ (k : ℕ) * (v i).choose k = if v i = 0 then 1 else 0 := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : K) ^ k * (v i).choose k)]
    simpa using congrArg (Int.cast : ℤ → K) (Int.alternating_sum_range_choose (n := v i))
  rw [← E.sum_comp, Finset.sum_congr rfl fun g _ => h1 g,
    ← Fintype.prod_sum fun i (k : Fin (v i + 1)) => (-1 : K) ^ (k : ℕ) * (v i).choose k,
    Finset.prod_congr rfl fun i _ => h3 i, Fintype.prod_boole]
  congr 1
  simp [funext_iff]

theorem fin (m : CartanMon I K) (c x : K) (h : v = 0 → m = 0 ∧ c = x) :
    ∑ s : splitSub v, ∑ _σ ∈ Shuffles s.1 (v - s.1), AddMonoidAlgebra.single m ((-1) ^ totalDeg s.1 * c) =
      if v = 0 then AddMonoidAlgebra.single 0 x else 0 := by
  simp only [Finset.sum_const, AddMonoidAlgebra.smul_single]
  simp only [nsmul_eq_mul, ← mul_assoc, ← AddMonoidAlgebra.singleAddHom_apply, ← map_sum, ← Finset.sum_mul, altsum]
  split_ifs with hv
  · obtain ⟨rfl, rfl⟩ := h hv
    simp
  · simp

theorem chi_zero (t : Vars K v) : chi ζ 0 t = 1 := by simp [chi]
theorem chi_add (m n : CartanMon I K) (t : Vars K v) : chi ζ (m + n) t = chi ζ m t * chi ζ n t :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun _ _ _ => zpow_add _ _ _
theorem chi_neg (m : CartanMon I K) (t : Vars K v) : chi ζ (-m) t = (chi ζ m t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← chi_add, neg_add_cancel, chi_zero]
theorem chi_single (i : I) (z : K) (t : Vars K v) : chi ζ (Finsupp.single (i, z) 1) t = psiRatio ζ i z t := by
  unfold chi
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
theorem chi_sum {J : Type} (s : Finset J) (m : J → CartanMon I K) (t : Vars K v) :
    chi ζ (∑ j ∈ s, m j) t = ∏ j ∈ s, chi ζ (m j) t :=
  (Finsupp.prod_finsetSum_index (fun _ => zpow_zero _) fun _ _ _ => zpow_add _ _ _).symm

instance (i : I) : IsEmpty (Fin ((0 : I → ℕ) i)) := Fin.isEmpty

theorem chi_empty (m : CartanMon I K) (t : Vars K (0 : I → ℕ)) : chi ζ m t = 1 := by
  simp [chi, psiRatio, pairFac1L, pairFac1R]

theorem chi_psi (t₁ : Vars K v₁) (t₂ : Vars K v₂) :
    chi ζ (psiDeg t₂) t₁ = pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ := by
  unfold psiDeg
  simp only [chi_sum, chi_single, psiRatio, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  congr 1
  · unfold pairFac pairFac1L
    exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
  · congr 1
    unfold pairFac pairFac1R
    rw [Finset.prod_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_comm]

theorem tw_single (t : Vars K v) (m : CartanMon I K) (c : K) :
    twist ζ t (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single m (((chi ζ m t)⁻¹ : Kˣ) * c : K) :=
  Finsupp.sum_single_index (by simp)

theorem ap_single (t : Vars K v) (m : CartanMon I K) (c : K) :
    antipodePt ζ v t (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (-(psiDeg t) - m) ((-1) ^ totalDeg v * ((chi ζ m t : K) * c)) := by
  unfold antipodePt
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single, one_mul, smul_eq_mul, sub_eq_add_neg]

theorem ap_sum {J : Type} (s : Finset J) (t : Vars K v) (x : J → AddMonoidAlgebra K (CartanMon I K)) :
    antipodePt ζ v t (∑ j ∈ s, x j) = ∑ j ∈ s, antipodePt ζ v t (x j) := by
  unfold antipodePt
  rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (by simp) fun _ _ _ => by
    rw [mul_add, AddMonoidAlgebra.single_add], Finset.mul_sum, Finset.smul_sum]

theorem psi_split (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (t : Vars K (v₁ + v₂)) :
    psiDeg t = psiDeg (leftPart σ t) + psiDeg (rightPart σ t) := by
  unfold psiDeg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp (σ i) _).symm.trans (Fin.sum_univ_add _)

theorem deg_add : totalDeg (v₁ + v₂) = totalDeg v₁ + totalDeg v₂ := Finset.sum_add_distrib

def fl (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) : ∀ i : I, Equiv.Perm (Fin (v₂ i + v₁ i)) :=
  fun i => finAddFlip.trans ((σ i).trans (finCongr (Nat.add_comm _ _)))

theorem fl_mem (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (h : σ ∈ Shuffles v₁ v₂) :
    fl σ ∈ Shuffles v₂ v₁ := by
  simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact fun i => ⟨fun a b hab => by simpa [fl] using (h i).2 hab, fun a b hab => by simpa [fl] using (h i).1 hab⟩

theorem fl_fl (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) : fl (fl σ) = σ := by
  funext i
  ext a
  refine Fin.addCases (fun a => ?_) (fun b => ?_) a <;> simp [fl]

theorem p1 (f : Vars K v₁ → K) (g : Vars K v₂ → K) (t : Vars K (v₁ + v₂)) :
    antipode ζ (v₁ + v₂) (shMul ζ (ofH v₁ f) (ofH v₂ g)) t =
      shMul ζ (antipode ζ v₂ (ofH v₂ g)) (antipode ζ v₁ (ofH v₁ f)) (castVarsAdd t) := by
  unfold antipode shMul ofH
  rw [ap_sum]
  refine Finset.sum_nbij' fl fl fl_mem fl_mem (fun σ _ => fl_fl σ) (fun σ _ => fl_fl σ) fun σ _ => ?_
  obtain ⟨hl, hr⟩ : leftPart (fl σ) (castVarsAdd t) = rightPart σ t ∧
      rightPart (fl σ) (castVarsAdd t) = leftPart σ t := by
    constructor <;> funext i a <;> simp [leftPart, rightPart, castVarsAdd, fl]
  simp only [hl, hr, tw_single, ap_single, AddMonoidAlgebra.single_mul_single, chi_zero, add_zero, sub_zero,
    psi_split σ t, chi_neg, inv_inv, chi_psi, deg_add]
  congr 1
  · abel
  · push_cast
    field_simp
    ring

theorem psi_empty (t : Vars K (0 : I → ℕ)) : psiDeg t = 0 := by simp [psiDeg]
theorem fac_l (t : Vars K (0 : I → ℕ)) (t' : Vars K v) : pairFac ζ t t' = 1 := by simp [pairFac]
theorem fac_r (t : Vars K (0 : I → ℕ)) (t' : Vars K v) : pairFac ζ t' t = 1 := by simp [pairFac]
theorem deg0 : totalDeg (0 : I → ℕ) = 0 := by simp [totalDeg]

theorem p2 (i : I) (z : K) (f : Vars K v → K) (t : Vars K (0 + v + 0)) :
    antipode ζ (0 + v + 0)
      (shMul ζ (shMul ζ (ofPsi i z) (ofH v f)) (ofPsiInv i z)) t =
    shMul ζ (shMul ζ (antipode ζ 0 (ofPsiInv i z))
      (antipode ζ v (ofH v f))) (antipode ζ 0 (ofPsi i z)) t := by
  unfold antipode shMul ofH ofPsi ofPsiInv
  simp only [Finset.sum_mul, ap_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [tw_single, ap_single, AddMonoidAlgebra.single_mul_single, Finsupp.single_neg, psi_split σ t,
    psi_split τ (leftPart σ t), psi_empty, fac_l, fac_r, chi_empty, chi_zero, chi_neg, deg0, neg_zero,
    zero_sub, add_zero, sub_zero, zero_add, neg_neg, inv_inv, Units.val_one, mul_one, one_mul, pow_zero, inv_one,
    add_neg_cancel]
  congr 1
  · abel
  · ring

theorem Sh0 : (Shuffles (0 : I → ℕ) (0 : I → ℕ)).card = 1 := by
  rw [card_Sh]; simp

theorem p3 (i : I) (z : K) (t : Vars K (0 + 0)) :
    shMul ζ (antipode ζ 0 (ofPsi i z)) (ofPsi i z) t = AddMonoidAlgebra.single 0 (1 : K) ∧
    shMul ζ (ofPsi i z) (antipode ζ 0 (ofPsi i z)) t = AddMonoidAlgebra.single 0 (1 : K) := by
  unfold antipode shMul ofPsi
  simp [tw_single, ap_single, psi_empty, fac_l, chi_empty, deg0, Sh0]

theorem psi_cast {w v : I → ℕ} (h : w = v) (t : Vars K v) :
    psiDeg (K := K) (v := w) (fun i a => t i (a.cast (congrFun h i))) = psiDeg t := by
  subst h; rfl

theorem split_eq {v₁ : I → ℕ} (hs : ∀ i, v₁ i ≤ v i) (hadd : v₁ + (v - v₁) = v) (f : Vars K v → K)
    (hf : IsSym v f) (t : Vars K v) (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + (v - v₁) i))) :
    splitF hs f (leftPart σ (fun i a => t i (a.cast (congrFun hadd i))))
      (rightPart σ (fun i a => t i (a.cast (congrFun hadd i)))) = f t := by
  unfold splitF
  rw [← hf (fun i => (finCongr (congrFun hadd i)).permCongr (σ i)) t]
  congr 1
  funext i a
  have key : ∀ b : Fin (v₁ i + (v - v₁) i), joinVars (leftPart σ (fun i a => t i (a.cast (congrFun hadd i))))
      (rightPart σ (fun i a => t i (a.cast (congrFun hadd i)))) i b = t i ((σ i b).cast (congrFun hadd i)) := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) <;> simp [joinVars, leftPart, rightPart]
  exact key _

theorem p4 (f : Vars K v → K) (hf : IsSym v f) (t : Vars K v) :
    muSLeftCoprod ζ v f t = (if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0) ∧
    muSRightCoprod ζ v f t = (if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0) := by
  constructor
  · rw [← fin (-psiDeg t) (f t) (f t) fun h => by subst h; simp [psi_empty]]
    simp only [muSLeftCoprod]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [split_eq _ _ f hf, tw_single, ap_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, chi_psi, chi_zero, ← neg_add', ← psi_split, psi_cast, add_zero,
      add_zero]
    congr 1
    push_cast
    field_simp
    all_goals exact add_tsub_cancel_of_le s.2
  · rw [← fin 0 ((-1) ^ totalDeg v * f t) (f t) fun h => by subst h; simp [deg0]]
    simp only [muSRightCoprod]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [split_eq _ _ f hf, ap_single, tw_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, sub_zero, chi_neg, inv_inv, chi_psi, chi_zero, add_neg_cancel, add_zero,
      show (-1 : K) ^ totalDeg (v - s.1) = (-1) ^ totalDeg s.1 * (-1) ^ totalDeg v by
        rw [← congrArg totalDeg (add_tsub_cancel_of_le (a := s.1) s.2), deg_add, pow_add, ← mul_assoc, ← mul_pow]
        simp]
    congr 1
    push_cast
    field_simp
    exact add_tsub_cancel_of_le s.2
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_13365.main := by
  intro I _ _ K _ _ ζ
  exact ⟨fun _ _ => OMA_H_O.p1 ζ, fun i z _ => OMA_H_O.p2 ζ i z, OMA_H_O.p3 ζ, fun _ => OMA_H_O.p4 ζ⟩
