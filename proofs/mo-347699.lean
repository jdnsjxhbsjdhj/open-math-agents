import OMAStatements.S_mo_347699
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace MO347699

open OMA.S_mo_347699
open scoped TensorProduct Matrix

section SLnDObstruction

lemma isSimpleRing_tensor_csa (E K A : Type) [Field E] [Field K] [Algebra E K]
    [Ring A] [Algebra E A] [IsSimpleRing A] [Algebra.IsCentral E A] :
    IsSimpleRing (K ⊗[E] A) := by
  classical
  have : Nontrivial (K ⊗[E] A) := inferInstance
  refine ⟨⟨fun I => ?_⟩⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨z₀, hz₀I, hz₀ne⟩ : ∃ z ∈ I, z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (le_antisymm (fun z hz => hall z hz) bot_le)
    have hex : ∃ n : ℕ, ∃ (ks : Fin n → K) (as : Fin n → A),
        (∑ i, ks i ⊗ₜ[E] as i) ∈ I ∧ (∑ i, ks i ⊗ₜ[E] as i) ≠ 0 := by
      obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z₀
      let e := S.equivFin
      refine ⟨S.card, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2, ?_, ?_⟩
      · have hse : ∑ i : Fin S.card, (e.symm i).1.1 ⊗ₜ[E] (e.symm i).1.2 =
            ∑ x ∈ S, x.1 ⊗ₜ[E] x.2 :=
          (Equiv.sum_comp e.symm fun x : S => x.1.1 ⊗ₜ[E] x.1.2).trans
            (Finset.sum_coe_sort S fun x => x.1 ⊗ₜ[E] x.2)
        rwa [hse]
      · have hse : ∑ i : Fin S.card, (e.symm i).1.1 ⊗ₜ[E] (e.symm i).1.2 =
            ∑ x ∈ S, x.1 ⊗ₜ[E] x.2 :=
          (Equiv.sum_comp e.symm fun x : S => x.1.1 ⊗ₜ[E] x.1.2).trans
            (Finset.sum_coe_sort S fun x => x.1 ⊗ₜ[E] x.2)
        rwa [hse]
    set m := Nat.find hex
    obtain ⟨ks, as, hmem, hne⟩ := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => hne (Finset.sum_eq_zero fun i _ =>
      (Nat.not_lt_zero i.1 (hm0 ▸ i.2)).elim)
    have hmin : ∀ (n : ℕ), n < m → ∀ (ks' : Fin n → K) (as' : Fin n → A),
        (∑ i, ks' i ⊗ₜ[E] as' i) ∈ I → (∑ i, ks' i ⊗ₜ[E] as' i) = 0 := by
      intro n hlt ks' as' hmem'
      by_contra hne'
      exact Nat.find_min hex hlt ⟨ks', as', hmem', hne'⟩
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have hli : LinearIndependent E ks := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot; push Not at hnot
      obtain ⟨j, hcj⟩ := hnot
      have hkj : ks j = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • ks i := by
        have h1 : c j • ks j + ∑ i ∈ Finset.univ.erase j, c i • ks i = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun i => c i • ks i) (Finset.mem_univ j)]
          exact hc
        have h2 : c j • ks j = -(∑ i ∈ Finset.univ.erase j, c i • ks i) :=
          eq_neg_of_add_eq_zero_left h1
        calc ks j = (c j)⁻¹ • (c j • ks j) := by rw [inv_smul_smul₀ hcj]
          _ = (c j)⁻¹ • (-(∑ i ∈ Finset.univ.erase j, c i • ks i)) := by rw [h2]
          _ = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • ks i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← neg_smul, smul_smul, neg_mul]
      have hrewrite : ∑ i : Fin m, ks i ⊗ₜ[E] as i =
          ∑ i ∈ Finset.univ.erase j, ks i ⊗ₜ[E] (as i + (-(c j)⁻¹ * c i) • as j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hkj, TensorProduct.sum_tmul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul, TensorProduct.tmul_add, add_comm]
      let S := Finset.univ.erase j
      have hcard : S.card < m := by
        have : S.card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        omega
      let e := S.equivFin
      have hsum_eq : ∑ i : Fin S.card,
          ks (e.symm i) ⊗ₜ[E] (as (e.symm i) + (-(c j)⁻¹ * c (e.symm i)) • as j) =
          ∑ i : Fin m, ks i ⊗ₜ[E] as i := by
        rw [hrewrite]
        exact (Equiv.sum_comp e.symm fun x : S =>
          ks x.1 ⊗ₜ[E] (as x.1 + (-(c j)⁻¹ * c x.1) • as j)).trans
            (Finset.sum_coe_sort S fun x => ks x ⊗ₜ[E] (as x + (-(c j)⁻¹ * c x) • as j))
      exact hne (hsum_eq ▸ hmin S.card hcard _ _ (hsum_eq.symm ▸ hmem))
    have ha₀ : as i₀ ≠ 0 := by
      intro hz
      let S := Finset.univ.erase i₀
      have hcard : S.card < m := by
        have : S.card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        omega
      let e := S.equivFin
      have hsum_eq : ∑ i : Fin S.card, ks (e.symm i) ⊗ₜ[E] as (e.symm i) =
          ∑ i : Fin m, ks i ⊗ₜ[E] as i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hz, TensorProduct.tmul_zero, zero_add]
        exact (Equiv.sum_comp e.symm fun x : S => ks x.1 ⊗ₜ[E] as x.1).trans
          (Finset.sum_coe_sort S fun x => ks x ⊗ₜ[E] as x)
      exact hne (hsum_eq ▸ hmin S.card hcard _ _ (hsum_eq.symm ▸ hmem))
    have h1mem : (1 : A) ∈ AddSubgroup.closure
        {x : A | ∃ u v : A, x = u * as i₀ * v} := by
      let H := AddSubgroup.closure {y : A | ∃ u v : A, y = u * as i₀ * v}
      have hH_left : ∀ (a x : A), x ∈ H → a * x ∈ H := fun a x hx =>
        AddSubgroup.closure_induction
          (fun y hy => by
            rcases hy with ⟨u, v, rfl⟩
            exact AddSubgroup.subset_closure ⟨a * u, v, by simp [mul_assoc]⟩)
          (by rw [mul_zero]; exact H.zero_mem)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact H.add_mem h1 h2)
          (fun _ _ h1 => by rw [mul_neg]; exact H.neg_mem h1) hx
      have hH_right : ∀ (x b : A), x ∈ H → x * b ∈ H := fun x b hx =>
        AddSubgroup.closure_induction
          (fun y hy => by
            rcases hy with ⟨u, v, rfl⟩
            exact AddSubgroup.subset_closure ⟨u, v * b, by simp [mul_assoc]⟩)
          (by rw [zero_mul]; exact H.zero_mem)
          (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact H.add_mem h1 h2)
          (fun _ _ h1 => by rw [neg_mul]; exact H.neg_mem h1) hx
      let J : TwoSidedIdeal A := TwoSidedIdeal.mk' (H : Set A) H.zero_mem
        (fun {x y} hx hy => H.add_mem hx hy)
        (fun {x} hx => H.neg_mem hx)
        (fun a {x} hx => hH_left a x hx)
        (fun {x} b hx => hH_right x b hx)
      have hJne : J ≠ ⊥ := fun hb => by
        have hmemJ : as i₀ ∈ J := by
          rw [TwoSidedIdeal.mem_mk']
          exact AddSubgroup.subset_closure ⟨1, 1, by simp⟩
        rw [hb] at hmemJ
        exact ha₀ hmemJ
      have hJtop : J = ⊤ := (IsSimpleRing.simple.eq_bot_or_eq_top J).resolve_left hJne
      have h1J : (1 : A) ∈ J := hJtop.symm ▸ trivial
      rwa [TwoSidedIdeal.mem_mk'] at h1J
    have hmul_form : ∃ bs : Fin m → A, bs i₀ = 1 ∧
        (∑ i : Fin m, ks i ⊗ₜ[E] bs i) ∈ I := by
      have : ∀ w ∈ AddSubgroup.closure {y : A | ∃ u v : A, y = u * as i₀ * v},
          ∃ bs : Fin m → A, bs i₀ = w ∧ (∑ i : Fin m, ks i ⊗ₜ[E] bs i) ∈ I := by
        intro w hw
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨u, v, rfl⟩
          refine ⟨fun i => u * as i * v, rfl, ?_⟩
          have heq : ∑ i : Fin m, ks i ⊗ₜ[E] (u * as i * v) =
              ((1 : K) ⊗ₜ[E] u) * (∑ i : Fin m, ks i ⊗ₜ[E] as i) * ((1 : K) ⊗ₜ[E] v) := by
            simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [heq]
          exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.mul_mem_left I _ _ hmem)
        · exact ⟨0, rfl, by simp⟩
        · rintro w₁ w₂ _ _ ⟨b₁, hb₁, hm₁⟩ ⟨b₂, hb₂, hm₂⟩
          refine ⟨b₁ + b₂, by simp [hb₁, hb₂], ?_⟩
          simpa [TensorProduct.tmul_add, Finset.sum_add_distrib] using I.add_mem hm₁ hm₂
        · rintro w₁ _ ⟨b₁, hb₁, hm₁⟩
          refine ⟨-b₁, by simp [hb₁], ?_⟩
          simpa [TensorProduct.tmul_neg, Finset.sum_neg_distrib] using I.neg_mem hm₁
      exact this 1 h1mem
    obtain ⟨bs, hbs₀, hbI⟩ := hmul_form
    have hbs_cent : ∀ i : Fin m, bs i ∈ Subalgebra.center E A := by
      intro i
      by_cases hi : i = i₀
      · subst hi; rw [hbs₀]; exact Subalgebra.one_mem _
      · rw [Subalgebra.mem_center_iff]
        intro a
        let S := Finset.univ.erase i₀
        have hcard : S.card < m := by
          have : S.card = m - 1 := by simp [S, Finset.card_erase_of_mem]
          omega
        let e := S.equivFin
        have hcomm_eq : ∑ j : Fin S.card,
            ks (e.symm j) ⊗ₜ[E] (a * bs (e.symm j) - bs (e.symm j) * a) =
            ((1 : K) ⊗ₜ[E] a) * (∑ j : Fin m, ks j ⊗ₜ[E] bs j) -
              (∑ j : Fin m, ks j ⊗ₜ[E] bs j) * ((1 : K) ⊗ₜ[E] a) := by
          have hrhs : ((1 : K) ⊗ₜ[E] a) * (∑ j : Fin m, ks j ⊗ₜ[E] bs j) -
              (∑ j : Fin m, ks j ⊗ₜ[E] bs j) * ((1 : K) ⊗ₜ[E] a) =
              ∑ j : Fin m, ks j ⊗ₜ[E] (a * bs j - bs j * a) := by
            simp [Finset.mul_sum, Finset.sum_mul, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
          rw [hrhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbs₀]
          simp only [mul_one, one_mul, sub_self, TensorProduct.tmul_zero, zero_add]
          exact (Equiv.sum_comp e.symm fun x : S =>
            ks x.1 ⊗ₜ[E] (a * bs x.1 - bs x.1 * a)).trans
              (Finset.sum_coe_sort S fun x => ks x ⊗ₜ[E] (a * bs x - bs x * a))
        have hcommI : (∑ j : Fin S.card,
            ks (e.symm j) ⊗ₜ[E] (a * bs (e.symm j) - bs (e.symm j) * a)) ∈ I := by
          rw [hcomm_eq]
          exact I.sub_mem (TwoSidedIdeal.mul_mem_left I _ _ hbI)
            (TwoSidedIdeal.mul_mem_right I _ _ hbI)
        have hcomm0 := hmin S.card hcard _ _ hcommI
        have hliS : LinearIndependent E (fun j : Fin S.card => ks (e.symm j)) :=
          hli.comp (fun j => (e.symm j).1) fun x y hxy => e.symm.injective (Subtype.ext hxy)
        have hdual : ∀ f : Module.Dual E A,
            ∑ j : Fin S.card, f (a * bs (e.symm j) - bs (e.symm j) * a) • ks (e.symm j) = 0 := by
          intro f
          let φ : K ⊗[E] A →ₗ[E] K := TensorProduct.lift
            { toFun := fun k => LinearMap.toSpanSingleton E K k ∘ₗ f
              map_add' := fun k₁ k₂ => by ext x; simp
              map_smul' := fun c k => by ext x; change f x • (c • k) = c • (f x • k); rw [smul_comm] }
          have := congrArg φ hcomm0
          simpa [φ, map_sum, smul_comm] using this
        let idx : Fin S.card := e ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
        have hidx : (e.symm idx).1 = i := by simp [idx]
        have hdiff0 : a * bs i - bs i * a = 0 := by
          by_contra hne_d
          obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero E hne_d
          have hc0 := Fintype.linearIndependent_iff.mp hliS _ (hdual f) idx
          rw [hidx] at hc0
          exact hf hc0
        exact eq_of_sub_eq_zero hdiff0
    have hcs : ∀ i : Fin m, ∃ c : E, algebraMap E A c = bs i := fun i =>
      Algebra.mem_bot.mp ((Algebra.IsCentral.center_eq_bot E A) ▸ hbs_cent i)
    choose cs hcs using hcs
    have hcs₀ : cs i₀ = 1 :=
      (algebraMap E A).injective ((hcs i₀).trans (hbs₀.trans (map_one _).symm))
    let ksum : K := ∑ i : Fin m, cs i • ks i
    have hksum_ne : ksum ≠ 0 := fun hz =>
      one_ne_zero (hcs₀ ▸ Fintype.linearIndependent_iff.mp hli cs hz i₀)
    have hksum_mem : ksum ⊗ₜ[E] (1 : A) ∈ I := by
      have heq : ∑ i : Fin m, ks i ⊗ₜ[E] bs i = ksum ⊗ₜ[E] (1 : A) := by
        simp only [ksum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hcs i, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      rwa [← heq]
    have h1I : (1 : K ⊗[E] A) ∈ I := by
      have : (ksum⁻¹ ⊗ₜ[E] (1 : A)) * (ksum ⊗ₜ[E] (1 : A)) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hksum_ne, mul_one]; rfl
      rw [← this]
      exact TwoSidedIdeal.mul_mem_left I _ _ hksum_mem
    refine top_unique fun x _ => ?_
    simpa using TwoSidedIdeal.mul_mem_left I x 1 h1I

lemma finrank_matrix_commutator (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 0 < m) :
    Module.finrank K (Submodule.span K
      {M : Matrix (Fin m) (Fin m) K | ∃ X Y, M = X * Y - Y * X}) = m * m - 1 := by
  classical
  let tr : Matrix (Fin m) (Fin m) K →ₗ[K] K := Matrix.traceLinearMap (Fin m) K K
  have heq : Submodule.span K {M : Matrix (Fin m) (Fin m) K | ∃ X Y, M = X * Y - Y * X} =
      LinearMap.ker tr := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨X, Y, rfl⟩
      simp [tr, Matrix.trace_mul_comm X Y]
    · intro M hM
      change Matrix.trace M = 0 at hM
      let i₀ : Fin m := ⟨0, hm⟩
      have hdecomp : M = (∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
            M i j • Matrix.single i j (1 : K)) +
          ∑ i ∈ Finset.univ.erase i₀,
            M i i • (Matrix.single i i (1 : K) - Matrix.single i₀ i₀ (1 : K)) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          have hoff : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· ≠ i),
              if i = a ∧ j = a then M i j else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
              rw [if_neg]; rintro ⟨rfl, rfl⟩; exact (Finset.mem_filter.mp hj).2 rfl
          rw [hoff, zero_add]
          by_cases ha0 : a = i₀
          · subst ha0
            have h1 : (∑ i ∈ Finset.univ.erase i₀,
                M i i * ((if i = i₀ ∧ i = i₀ then (1 : K) else 0) -
                  (if i₀ = i₀ ∧ i₀ = i₀ then 1 else 0))) =
                -(∑ i ∈ Finset.univ.erase i₀, M i i) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [(Finset.mem_erase.mp hi).1]
            rw [h1]
            have htr : M i₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, M i i = 0 := by
              rw [Finset.add_sum_erase Finset.univ (fun i => M i i) (Finset.mem_univ i₀)]
              exact hM
            exact eq_neg_of_add_eq_zero_left htr
          · have haS : a ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩
            rw [Finset.sum_eq_single a]
            · simp [Ne.symm ha0]
            · intro i _ hia; simp [hia, Ne.symm ha0]
            · intro hna; exact (hna haS).elim
        · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          have hdiag : (∑ i ∈ Finset.univ.erase i₀,
              M i i * ((if i = a ∧ i = b then (1 : K) else 0) -
                (if i₀ = a ∧ i₀ = b then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              rw [if_neg (by rintro ⟨rfl, rfl⟩; exact hab rfl),
                if_neg (by rintro ⟨rfl, rfl⟩; exact hab rfl), sub_self, mul_zero]
          rw [hdiag, add_zero, Finset.sum_eq_single a]
          · have hbF : b ∈ Finset.univ.filter (· ≠ a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, Ne.symm hab⟩
            rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [hjb]
            · intro hnb; exact (hnb hbF).elim
          · intro i _ hia
            exact Finset.sum_eq_zero fun j _ => by simp [hia]
          · intro hna; exact (hna (Finset.mem_univ a)).elim
      rw [hdecomp]
      refine add_mem (sum_mem fun i _ => sum_mem fun j hj => Submodule.smul_mem _ _ ?_)
        (sum_mem fun i hi => Submodule.smul_mem _ _ ?_)
      · have hji : j ≠ i := (Finset.mem_filter.mp hj).2
        refine Submodule.subset_span ⟨Matrix.single i i 1, Matrix.single i j 1, ?_⟩
        rw [Matrix.single_mul_single_same, one_mul,
          show Matrix.single i j (1 : K) * Matrix.single i i 1 = 0 by
            ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
            exact Finset.sum_eq_zero fun t _ => by
              by_cases hjt : j = t
              · subst hjt; simp [hji.symm]
              · simp [hjt], sub_zero]
      · have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        refine Submodule.subset_span ⟨Matrix.single i i₀ 1, Matrix.single i₀ i 1, ?_⟩
        simp [Matrix.single_mul_single_same]
  rw [heq]
  have hsurj : Function.Surjective tr := fun c => by
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨Matrix.single i₀ i₀ c, ?_⟩
    simp [tr, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have hrl := LinearMap.finrank_range_add_finrank_ker tr
  have hrange : Module.finrank K (LinearMap.range tr) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have htot : Module.finrank K (Matrix (Fin m) (Fin m) K) = m * m := by
    simp [Module.finrank_matrix]
  omega

lemma finrank_commutator_tensor (E K A : Type) [Field E] [Field K] [Algebra E K]
    [Ring A] [Algebra E A] [FiniteDimensional E A] :
    Module.finrank K (Submodule.span K
      {z : K ⊗[E] A | ∃ x y : K ⊗[E] A, z = x * y - y * x}) =
    Module.finrank E (Submodule.span E {z : A | ∃ x y : A, z = x * y - y * x}) := by
  let W : Submodule E A := Submodule.span E {z : A | ∃ x y : A, z = x * y - y * x}
  let WK : Submodule K (K ⊗[E] A) :=
    Submodule.span K {z : K ⊗[E] A | ∃ x y : K ⊗[E] A, z = x * y - y * x}
  let incl : K ⊗[E] W →ₗ[K] K ⊗[E] A := W.subtype.baseChange K
  have hinj : Function.Injective incl := by
    obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact Function.LeftInverse.injective fun t => by
      change (g.baseChange K) ((W.subtype.baseChange K) t) = t
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
        LinearMap.id_apply]
  have hrange : LinearMap.range incl = WK := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c w =>
        rcases w with ⟨w, hw⟩
        change c ⊗ₜ[E] w ∈ WK
        have h1 : (1 : K) ⊗ₜ[E] w ∈ WK := by
          refine Submodule.span_induction ?_ (by simp)
            (fun u v _ _ hu hv => by rw [TensorProduct.tmul_add]; exact add_mem hu hv)
            (fun r u _ hu => by
              rw [TensorProduct.tmul_smul, ← algebraMap_smul K r]
              exact WK.smul_mem _ hu) hw
          rintro _ ⟨a, b, rfl⟩
          refine Submodule.subset_span ⟨1 ⊗ₜ[E] a, 1 ⊗ₜ[E] b, ?_⟩
          simp [TensorProduct.tmul_sub]
        have hcw : c ⊗ₜ[E] w = c • ((1 : K) ⊗ₜ[E] w) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hcw]; exact WK.smul_mem c h1
      | add s₁ s₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    · rintro _ ⟨x, y, rfl⟩
      have hpair : ∀ u v : K ⊗[E] A, u * v - v * u ∈ LinearMap.range incl := by
        intro u v
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ h₁ h₂ =>
          have : (u₁ + u₂) * v - v * (u₁ + u₂) = (u₁ * v - v * u₁) + (u₂ * v - v * u₂) := by
            noncomm_ring
          rw [this]; exact add_mem h₁ h₂
        | tmul c₁ a₁ =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | add v₁ v₂ h₁ h₂ =>
            have : (c₁ ⊗ₜ[E] a₁) * (v₁ + v₂) - (v₁ + v₂) * (c₁ ⊗ₜ[E] a₁) =
                ((c₁ ⊗ₜ[E] a₁) * v₁ - v₁ * (c₁ ⊗ₜ[E] a₁)) +
                ((c₁ ⊗ₜ[E] a₁) * v₂ - v₂ * (c₁ ⊗ₜ[E] a₁)) := by
              noncomm_ring
            rw [this]; exact add_mem h₁ h₂
          | tmul c₂ a₂ =>
            refine ⟨(c₁ * c₂) ⊗ₜ[E] ⟨a₁ * a₂ - a₂ * a₁, Submodule.subset_span ⟨a₁, a₂, rfl⟩⟩, ?_⟩
            simp [incl, mul_comm c₁ c₂, TensorProduct.tmul_sub]
      exact hpair x y
  change Module.finrank K WK = Module.finrank E W
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct,
    Module.finrank_self, one_mul]

def IsSimpleLie (K : Type) [Field K] (L : Type) [LieRing L] [LieAlgebra K L] : Prop :=
  Nontrivial L ∧ ∀ I : LieIdeal K L, I = ⊥ ∨ I = ⊤

lemma not_isIsogenousToSLnD_of_absSimple_dim21 (F : Type) [Field F] [CharZero F]
    (L : Type) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hdim : Module.finrank F L = 21)
    (hsimple : IsSimpleLie (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] L)) :
    ¬ IsIsogenousToSLnD F L := by
  rintro ⟨n, hn, D, hD, hAlg, hFD, e, he_lie⟩
  let _ : DivisionRing D := hD
  let _ : Algebra F D := hAlg
  have _ : FiniteDimensional F D := hFD
  let K := AlgebraicClosure F
  let A := Matrix (Fin n) (Fin n) D
  let S : Submodule F A := slnDSubmodule F n D
  have hSdim : Module.finrank F S = 21 := hdim ▸ e.finrank_eq.symm
  have hcent : Algebra.IsCentral F D := by
    refine ⟨fun z hz => ?_⟩
    have hz' : ∀ d : D, d * z = z * d := Subalgebra.mem_center_iff.mp hz
    have hsmul_mem : ∀ x ∈ S, (Matrix.of fun i j => z * x i j) ∈ S := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨X, Y, rfl⟩
        refine Submodule.subset_span ⟨Matrix.of fun i j => z * X i j, Y, ?_⟩
        ext i j
        simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum,
          mul_assoc]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc (Y i t) z, hz' (Y i t), mul_assoc]
      · have : (Matrix.of fun i j : Fin n => z * (0 : A) i j) = 0 := by
          ext i j; change z * 0 = 0; exact mul_zero z
        rw [this]; exact zero_mem _
      · intro u v _ _ hu hv
        have : (Matrix.of fun i j => z * (u + v) i j) =
            (Matrix.of fun i j => z * u i j) + (Matrix.of fun i j => z * v i j) := by
          ext i j; exact mul_add z (u i j) (v i j)
        rw [this]; exact add_mem hu hv
      · intro c u _ hu
        have : (Matrix.of fun i j => z * (c • u) i j) = c • (Matrix.of fun i j => z * u i j) := by
          ext i j
          change z * (c • u i j) = c • (z * u i j)
          rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes c z, mul_assoc]
        rw [this]; exact S.smul_mem c hu
    let TzS : S →ₗ[F] S :=
      { toFun := fun x => ⟨Matrix.of fun i j => z * x.1 i j, hsmul_mem x.1 x.2⟩
        map_add' := fun x y => by apply Subtype.ext; ext i j; exact mul_add z (x.1 i j) (y.1 i j)
        map_smul' := fun c x => by
          apply Subtype.ext; ext i j
          change z * (c • x.1 i j) = c • (z * x.1 i j)
          rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes c z, mul_assoc] }
    have hTzS_lie : ∀ x y : S, (TzS x).1 * y.1 - y.1 * (TzS x).1 =
        Matrix.of fun i j => z * (x.1 * y.1 - y.1 * x.1) i j := fun x y => by
      ext i j
      change (∑ t : Fin n, z * x.1 i t * y.1 t j) - (∑ t : Fin n, y.1 i t * (z * x.1 t j)) =
        z * ((∑ t : Fin n, x.1 i t * y.1 t j) - (∑ t : Fin n, y.1 i t * x.1 t j))
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => mul_assoc z (x.1 i t) (y.1 t j)
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc (y.1 i t) z, hz' (y.1 i t), mul_assoc]
    let T : L →ₗ[F] L := e.symm.toLinearMap ∘ₗ TzS ∘ₗ e.toLinearMap
    have hT_lie : ∀ x y : L, T ⁅x, y⁆ = ⁅T x, y⁆ := fun x y => by
      apply e.injective
      apply Subtype.ext
      simp only [T, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        e.apply_symm_apply, he_lie]
      change Matrix.of (fun i j => z * (e ⁅x, y⁆).1 i j) = _
      rw [he_lie]
      exact (hTzS_lie (e x) (e y)).symm
    let TK : K ⊗[F] L →ₗ[K] K ⊗[F] L := T.baseChange K
    have hTK_lie : ∀ u v : K ⊗[F] L, TK ⁅u, v⁆ = ⁅TK u, v⁆ := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ h₁ h₂ => simp [add_lie, h₁, h₂]
      | tmul c₁ x₁ =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ h₁ h₂ => simp [lie_add, h₁, h₂]
        | tmul c₂ x₂ =>
          change TK ((c₁ * c₂) ⊗ₜ[F] ⁅x₁, x₂⁆) = ⁅c₁ ⊗ₜ[F] T x₁, c₂ ⊗ₜ[F] x₂⁆
          change (c₁ * c₂) ⊗ₜ[F] T ⁅x₁, x₂⁆ = (c₁ * c₂) ⊗ₜ[F] ⁅T x₁, x₂⁆
          rw [hT_lie]
    have : Nontrivial (K ⊗[F] L) := hsimple.1
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue TK
    let IK : LieIdeal K (K ⊗[F] L) :=
      { (Module.End.eigenspace TK μ) with
        lie_mem := fun {u v} hv => by
          change v ∈ Module.End.eigenspace TK μ at hv
          change ⁅u, v⁆ ∈ Module.End.eigenspace TK μ
          rw [Module.End.mem_eigenspace_iff] at hv ⊢
          rw [← lie_skew, map_neg, hTK_lie, hv, smul_lie, smul_neg, ← lie_skew] }
    have hIK_ne : IK ≠ ⊥ := fun hb => hμ (congrArg LieSubmodule.toSubmodule hb)
    have hIK_top : IK = ⊤ := (hsimple.2 IK).resolve_left hIK_ne
    have hTK_scalar : ∀ u : K ⊗[F] L, TK u = μ • u := fun u =>
      Module.End.mem_eigenspace_iff.mp (show u ∈ IK from hIK_top.symm ▸ trivial)
    have hL_pos : 0 < Module.finrank F L := by omega
    let bL := Module.finBasis F L
    let i₀ : Fin (Module.finrank F L) := ⟨0, hL_pos⟩
    let c₀ : F := bL.repr (T (bL i₀)) i₀
    have hμ_eq : μ = algebraMap F K c₀ := by
      let bK := bL.baseChange K
      have hbK : ∀ j, (1 : K) ⊗ₜ[F] bL j = bK j := fun j => (Module.Basis.baseChange_apply (S := K) bL j).symm
      have h1 : bK.repr (TK (1 ⊗ₜ[F] bL i₀)) i₀ = algebraMap F K c₀ := by
        change bK.repr (1 ⊗ₜ[F] T (bL i₀)) i₀ = algebraMap F K c₀
        conv_lhs => rw [← bL.sum_repr (T (bL i₀)), TensorProduct.tmul_sum]
        simp only [map_sum]
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i₀]
        · rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul, Finsupp.smul_apply, hbK i₀]
          simp [c₀]
        · intro j _ hji
          rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul, Finsupp.smul_apply, hbK j]
          simp [Finsupp.single_eq_of_ne' hji]
        · intro hni; exact (hni (Finset.mem_univ i₀)).elim
      have h2 : bK.repr (TK (1 ⊗ₜ[F] bL i₀)) i₀ = μ := by
        rw [hTK_scalar, map_smul, Finsupp.smul_apply, hbK i₀]
        simp
      exact h2.symm.trans h1
    have hS_pos : 0 < Module.finrank F S := by omega
    obtain ⟨s₀, hs₀⟩ : ∃ s : S, s ≠ 0 := by
      have := Module.nontrivial_of_finrank_pos hS_pos
      exact exists_ne 0
    have hTz_s₀ : TzS s₀ = c₀ • s₀ := by
      have h1 : (1 : K) ⊗ₜ[F] T (e.symm s₀) = (1 : K) ⊗ₜ[F] (c₀ • e.symm s₀) := by
        calc (1 : K) ⊗ₜ[F] T (e.symm s₀) = TK (1 ⊗ₜ[F] e.symm s₀) := rfl
          _ = μ • ((1 : K) ⊗ₜ[F] e.symm s₀) := hTK_scalar _
          _ = (1 : K) ⊗ₜ[F] (c₀ • e.symm s₀) := by
              rw [hμ_eq, algebraMap_smul, TensorProduct.tmul_smul]
      have h2 : T (e.symm s₀) = c₀ • e.symm s₀ := by
        have hinj : Function.Injective (fun v : L => (1 : K) ⊗ₜ[F] v) := fun u v huv => by
          dsimp only at huv
          have hsub : (1 : K) ⊗ₜ[F] (u - v) = 0 := by rw [TensorProduct.tmul_sub, huv, sub_self]
          by_contra hne_uv
          obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F (sub_ne_zero.mpr hne_uv)
          let φ : K ⊗[F] L →ₗ[F] K := TensorProduct.lift
            { toFun := fun k => LinearMap.toSpanSingleton F K k ∘ₗ f
              map_add' := fun k₁ k₂ => by ext w; simp
              map_smul' := fun r k => by ext w; change f w • (r • k) = r • (f w • k); rw [smul_comm] }
          have hφ : φ ((1 : K) ⊗ₜ[F] (u - v)) = 0 := by rw [hsub, map_zero]
          have hφ' : f (u - v) • (1 : K) = 0 := hφ
          exact (smul_ne_zero hf one_ne_zero) hφ'
        exact hinj h1
      have h3 := congrArg e h2
      simpa [T] using h3
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, s₀.1 i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hs₀ (Subtype.ext (Matrix.ext hall))
    have hentry : z * s₀.1 i j = algebraMap F D c₀ * s₀.1 i j := by
      have h0 : z * s₀.1 i j = c₀ • s₀.1 i j :=
        congrArg (fun u : S => u.1 i j) hTz_s₀
      rwa [Algebra.smul_def] at h0
    have hzeq : z = algebraMap F D c₀ := mul_right_cancel₀ hij hentry
    rw [hzeq]; exact Subalgebra.algebraMap_mem _ c₀
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Algebra.IsCentral F A := inferInstance
  have : IsSimpleRing A := inferInstance
  have : IsSimpleRing (K ⊗[F] A) := isSimpleRing_tensor_csa F K A
  have : FiniteDimensional K (K ⊗[F] A) := inferInstance
  obtain ⟨m, hm, ⟨iso⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K (K ⊗[F] A)
  have hcomm_iso : Module.finrank K (Submodule.span K
      {z : K ⊗[F] A | ∃ x y, z = x * y - y * x}) =
      Module.finrank K (Submodule.span K
        {M : Matrix (Fin m) (Fin m) K | ∃ X Y, M = X * Y - Y * X}) := by
    let W₁ := Submodule.span K {z : K ⊗[F] A | ∃ x y, z = x * y - y * x}
    let W₂ := Submodule.span K {M : Matrix (Fin m) (Fin m) K | ∃ X Y, M = X * Y - Y * X}
    have hmap : W₁.map iso.toLinearMap = W₂ := by
      rw [Submodule.map_span]
      congr 1; ext M; constructor
      · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩; exact ⟨iso x, iso y, by simp⟩
      · rintro ⟨X, Y, rfl⟩
        exact ⟨iso.symm X * iso.symm Y - iso.symm Y * iso.symm X, ⟨_, _, rfl⟩, by simp⟩
    change Module.finrank K W₁ = Module.finrank K W₂
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq iso.toLinearEquiv W₁).symm
  have h1 := finrank_commutator_tensor F K A
  have h2 : Module.finrank F (Submodule.span F {z : A | ∃ x y : A, z = x * y - y * x}) = 21 :=
    hSdim
  have h3 := finrank_matrix_commutator K m (Nat.pos_of_ne_zero hm.ne)
  have hm2 : m * m - 1 = 21 := by omega
  have hm22 : m * m = 22 := by omega
  have : m ≤ 4 ∨ 5 ≤ m := by omega
  rcases this with hle | hge
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  · have : 25 ≤ m * m := Nat.mul_le_mul hge hge
    omega

end SLnDObstruction

section SplitF4

def dualV : Fin 9 → Fin 9 := ![0, 5, 6, 7, 8, 1, 2, 3, 4]

lemma dualV_invol (u : Fin 9) : dualV (dualV u) = u := by
  fin_cases u <;> rfl

def dscale (F : Type) [Field F] : Fin 9 → F
  | 0 => 1
  | _ => 2

lemma dscale_dualV (F : Type) [Field F] (u : Fin 9) :
    dscale F (dualV u) = dscale F u := by
  fin_cases u <;> rfl

def soForm (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  Matrix.of fun u w => if u = dualV w then (dscale F w)⁻¹ else 0

lemma soForm_symm (F : Type) [Field F] [CharZero F] :
    (soForm F)ᵀ = soForm F := by
  ext u w
  simp only [Matrix.transpose_apply, soForm, Matrix.of_apply]
  by_cases h : w = dualV u
  · subst h; rw [if_pos rfl, if_pos (dualV_invol u).symm, dscale_dualV]
  · have h' : u ≠ dualV w := fun e => h (e ▸ (dualV_invol w).symm)
    rw [if_neg h, if_neg h']

lemma soForm_apply_symm (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    soForm F u w = soForm F w u :=
  congrFun (congrFun (soForm_symm F) w) u

lemma soForm_mul_dscale (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    soForm F u (dualV w) * dscale F w = if u = w then 1 else 0 := by
  simp only [soForm, Matrix.of_apply, dualV_invol, dscale_dualV]
  by_cases h : u = w
  · subst h
    have hne : dscale F u ≠ 0 := by fin_cases u <;> norm_num [dscale]
    simp [inv_mul_cancel₀ hne]
  · simp [h]

def So9Sub (F : Type) [Field F] : Submodule F (Matrix (Fin 9) (Fin 9) F) where
  carrier := {A | Aᵀ * soForm F + soForm F * A = 0}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * soForm F + soForm F * (A + B) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc Aᵀ * soForm F + Bᵀ * soForm F + (soForm F * A + soForm F * B)
        = (Aᵀ * soForm F + soForm F * A) + (Bᵀ * soForm F + soForm F * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  zero_mem' := by change (0 : Matrix _ _ F)ᵀ * _ + _ * 0 = 0; simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * soForm F + soForm F * (c • A) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

abbrev So9 (F : Type) [Field F] := So9Sub F

lemma so9_comm_mem {F : Type} [Field F] {A B : Matrix (Fin 9) (Fin 9) F}
    (hA : A ∈ So9Sub F) (hB : B ∈ So9Sub F) :
    A * B - B * A ∈ So9Sub F := by
  have hA' : Aᵀ * soForm F = -(soForm F * A) := eq_neg_of_add_eq_zero_left hA
  have hB' : Bᵀ * soForm F = -(soForm F * B) := eq_neg_of_add_eq_zero_left hB
  change (A * B - B * A)ᵀ * soForm F + soForm F * (A * B - B * A) = 0
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub,
    Matrix.mul_assoc Bᵀ, hA', Matrix.mul_neg, ← Matrix.mul_assoc Bᵀ, hB', neg_mul, neg_neg,
    Matrix.mul_assoc Aᵀ, hB', Matrix.mul_neg, ← Matrix.mul_assoc Aᵀ, hA', neg_mul, neg_neg,
    Matrix.mul_assoc, Matrix.mul_assoc]
  abel

def soGenMat (F : Type) [Field F] (u w : Fin 9) : Matrix (Fin 9) (Fin 9) F :=
  Matrix.of fun i j =>
    (if i = u then soForm F w j else 0) - (if i = w then soForm F u j else 0)

lemma soGen_mem (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    soGenMat F u w ∈ So9Sub F := by
  change (soGenMat F u w)ᵀ * soForm F + soForm F * soGenMat F u w = 0
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, soGenMat,
    Matrix.of_apply, Matrix.zero_apply, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [soForm_apply_symm F w i, soForm_apply_symm F u i,
    soForm_apply_symm F u j, soForm_apply_symm F w j]
  ring

def soGen (F : Type) [Field F] [CharZero F] (u w : Fin 9) : So9 F :=
  ⟨soGenMat F u w, soGen_mem F u w⟩

lemma soGen_swap (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    soGen F w u = -soGen F u w := by
  apply Subtype.ext; ext i j; simp [soGen, soGenMat]

lemma so9_skew_entry {F : Type} [Field F] [CharZero F] (A : So9 F) (u w : Fin 9) :
    (soForm F * A.1) u w = -(soForm F * A.1) w u := by
  have h := congrFun (congrFun A.2 u) w
  simp only [Matrix.add_apply, Matrix.zero_apply] at h
  have ht : (A.1ᵀ * soForm F) u w = (soForm F * A.1) w u := by
    calc (A.1ᵀ * soForm F) u w = ((soForm F)ᵀ * A.1)ᵀ u w := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (soForm F * A.1) w u := by rw [soForm_symm]; rfl
  rw [ht] at h
  exact eq_neg_of_add_eq_zero_right h

lemma so9_decomp {F : Type} [Field F] [CharZero F] (A : So9 F) :
    A = (2⁻¹ : F) • ∑ u : Fin 9, ∑ w : Fin 9,
      (dscale F u * dscale F w * (soForm F * A.1) u w) • soGen F (dualV u) (dualV w) := by
  apply Subtype.ext; ext i j
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Matrix.smul_apply,
    Matrix.sum_apply, soGen, soGenMat, Matrix.of_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  have hterm1 : (∑ u : Fin 9, ∑ w : Fin 9,
      dscale F u * dscale F w * (soForm F * A.1) u w *
        if i = dualV u then soForm F (dualV w) j else 0) = A.1 i j := by
    rw [Finset.sum_eq_single (dualV i)]
    · simp only [dualV_invol, ↓reduceIte, dscale_dualV]
      have hba : ∀ w : Fin 9, (soForm F * A.1) (dualV i) w =
          (dscale F i)⁻¹ * A.1 i w := fun w => by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [soForm]
        · intro t _ hti
          have : dualV i ≠ dualV t := fun e =>
            hti (by simpa [dualV_invol] using congrArg dualV e.symm)
          simp [soForm, this]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hdi : dscale F i ≠ 0 := by fin_cases i <;> norm_num [dscale]
      calc ∑ w : Fin 9, dscale F i * dscale F w * ((soForm F * A.1) (dualV i) w) *
              soForm F (dualV w) j
          = ∑ w : Fin 9, A.1 i w * (soForm F j (dualV w) * dscale F w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hba w, soForm_apply_symm F (dualV w) j]
            field_simp [hdi]
        _ = A.1 i j := by simp [soForm_mul_dscale]
    · intro u _ hu
      have : i ≠ dualV u := fun e => hu (by simpa [dualV_invol] using congrArg dualV e.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm2 : (∑ u : Fin 9, ∑ w : Fin 9,
      dscale F u * dscale F w * (soForm F * A.1) u w *
        if i = dualV w then soForm F (dualV u) j else 0) = -A.1 i j := by
    rw [Finset.sum_comm]
    calc ∑ w : Fin 9, ∑ u : Fin 9,
          dscale F u * dscale F w * (soForm F * A.1) u w *
            (if i = dualV w then soForm F (dualV u) j else 0)
        = -(∑ w : Fin 9, ∑ u : Fin 9,
            dscale F w * dscale F u * (soForm F * A.1) w u *
              (if i = dualV w then soForm F (dualV u) j else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [so9_skew_entry A u w]; ring
      _ = -A.1 i j := by rw [hterm1]
  rw [hterm1, hterm2]; ring

lemma soGen_comm (F : Type) [Field F] [CharZero F] (u₁ w₁ u₂ w₂ : Fin 9) :
    soGenMat F u₁ w₁ * soGenMat F u₂ w₂ - soGenMat F u₂ w₂ * soGenMat F u₁ w₁ =
      soForm F w₁ u₂ • soGenMat F u₁ w₂ - soForm F u₁ u₂ • soGenMat F w₁ w₂ -
      soForm F w₁ w₂ • soGenMat F u₁ u₂ + soForm F u₁ w₂ • soGenMat F w₁ u₂ := by
  ext i j
  have hmul : ∀ a b c d : Fin 9, (soGenMat F a b * soGenMat F c d) i j =
      ((if i = a then soForm F b c else 0) - (if i = b then soForm F a c else 0)) *
        soForm F d j -
      ((if i = a then soForm F b d else 0) - (if i = b then soForm F a d else 0)) *
        soForm F c j := fun a b c d => by
    change (∑ x : Fin 9,
      ((if i = a then soForm F b x else 0) - (if i = b then soForm F a x else 0)) *
      ((if x = c then soForm F d j else 0) - (if x = d then soForm F c j else 0))) = _
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
  change (soGenMat F u₁ w₁ * soGenMat F u₂ w₂) i j -
    (soGenMat F u₂ w₂ * soGenMat F u₁ w₁) i j = _
  rw [hmul, hmul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, soGenMat, Matrix.of_apply,
    smul_eq_mul]
  rw [soForm_apply_symm F u₂ u₁, soForm_apply_symm F u₂ w₁,
    soForm_apply_symm F w₂ u₁, soForm_apply_symm F w₂ w₁]
  split_ifs <;> ring

abbrev Mask := Fin 4 → Bool
abbrev Spin16 (F : Type) := Mask → F

def msgn (m : Mask) (k : Fin 4) : ℤ :=
  (-1) ^ (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true).card

def mpar (m : Mask) : ℤ :=
  (-1) ^ (Finset.univ.filter fun i : Fin 4 => m i = true).card

def mjv (m : Mask) : ℤ :=
  (-1) ^ (∑ i : Fin 4, if m i = true then i.1 else 0)

def mflip (m : Mask) (k : Fin 4) : Mask :=
  fun i => if i = k then !m i else m i

def mcomp (m : Mask) : Mask :=
  fun i => !m i

lemma mflip_self (m : Mask) (k : Fin 4) : mflip (mflip m k) k = m := by
  ext i; by_cases h : i = k <;> simp [mflip, h]

lemma mflip_comm (m : Mask) {j k : Fin 4} (hjk : j ≠ k) :
    mflip (mflip m j) k = mflip (mflip m k) j := by
  ext i; by_cases hj : i = j <;> by_cases hk : i = k <;> simp_all [mflip]

lemma mcomp_invol (m : Mask) : mcomp (mcomp m) = m := by
  ext i; simp [mcomp]

lemma mcomp_mflip (m : Mask) (k : Fin 4) : mcomp (mflip m k) = mflip (mcomp m) k := by
  ext i; by_cases h : i = k <;> simp [mcomp, mflip, h]

lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma msgn_sq (m : Mask) (k : Fin 4) : msgn m k * msgn m k = 1 := neg_one_pow_sq _
lemma mpar_sq (m : Mask) : mpar m * mpar m = 1 := neg_one_pow_sq _
lemma mjv_sq (m : Mask) : mjv m * mjv m = 1 := neg_one_pow_sq _

lemma neg_one_pow_add_sub (a b : ℕ) (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  have : a = (a - b) + b := (Nat.sub_add_cancel h).symm
  conv_rhs => rw [this, pow_add, mul_assoc, neg_one_pow_sq, mul_one]

lemma mpar_mflip (m : Mask) (k : Fin 4) : mpar (mflip m k) = -mpar m := by
  simp only [mpar]
  by_cases hmk : m k = true
  · have hset : (Finset.univ.filter fun i : Fin 4 => mflip m k i = true) =
        (Finset.univ.filter fun i : Fin 4 => m i = true).erase k := by
      ext i; by_cases h : i = k <;> simp [mflip, h, hmk]
    have hk : k ∈ Finset.univ.filter fun i : Fin 4 => m i = true := by simp [hmk]
    rw [hset, Finset.card_erase_of_mem hk,
      neg_one_pow_add_sub _ 1 (Finset.card_pos.mpr ⟨k, hk⟩)]
    ring
  · have hmk' : m k = false := Bool.eq_false_iff.mpr hmk
    have hset : (Finset.univ.filter fun i : Fin 4 => mflip m k i = true) =
        insert k (Finset.univ.filter fun i : Fin 4 => m i = true) := by
      ext i; by_cases h : i = k <;> simp [mflip, h, hmk']
    have hnk : k ∉ Finset.univ.filter fun i : Fin 4 => m i = true := by simp [hmk']
    rw [hset, Finset.card_insert_of_notMem hnk, pow_succ]; ring

lemma mpar_mcomp (m : Mask) : mpar (mcomp m) = mpar m := by
  unfold mpar mcomp
  have hpart : (Finset.univ.filter fun i : Fin 4 => (!m i) = true).card +
      (Finset.univ.filter fun i : Fin 4 => m i = true).card = 4 := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_fin 4
      ext i; cases m i <;> simp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h2] at h1
  have hle : (Finset.univ.filter fun i : Fin 4 => m i = true).card ≤ 4 := by omega
  have heq : (Finset.univ.filter fun i : Fin 4 => (!m i) = true).card =
      4 - (Finset.univ.filter fun i : Fin 4 => m i = true).card := by omega
  rw [heq, neg_one_pow_add_sub 4 _ hle]; norm_num

lemma msgn_mflip (m : Mask) (j k : Fin 4) :
    msgn (mflip m j) k = (if j < k then -1 else 1) * msgn m k := by
  by_cases hjk : j < k
  · rw [if_pos hjk]; simp only [msgn]
    by_cases hmj : m j = true
    · have hset : (Finset.univ.filter fun i : Fin 4 => i < k ∧ mflip m j i = true) =
          (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true).erase j := by
        ext i; by_cases h : i = j <;> simp [mflip, h, hmj]
      have hj : j ∈ Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true := by simp [hjk, hmj]
      rw [hset, Finset.card_erase_of_mem hj,
        neg_one_pow_add_sub _ 1 (Finset.card_pos.mpr ⟨j, hj⟩)]; ring
    · have hmj' : m j = false := Bool.eq_false_iff.mpr hmj
      have hset : (Finset.univ.filter fun i : Fin 4 => i < k ∧ mflip m j i = true) =
          insert j (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true) := by
        ext i; by_cases h : i = j <;> simp [mflip, h, hmj', hjk]
      have hnj : j ∉ Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true := by simp [hmj']
      rw [hset, Finset.card_insert_of_notMem hnj, pow_succ]; ring
  · rw [if_neg hjk, one_mul]; simp only [msgn]
    congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hik, hi⟩ <;> refine ⟨hik, ?_⟩
    · have hij : i ≠ j := fun e => hjk (e ▸ hik); simpa [mflip, hij] using hi
    · have hij : i ≠ j := fun e => hjk (e ▸ hik); simp [mflip, hij, hi]

lemma msgn_mcomp (m : Mask) (k : Fin 4) :
    msgn (mcomp m) k = (-1 : ℤ) ^ k.1 * msgn m k := by
  unfold msgn mcomp
  have hpart : (Finset.univ.filter fun i : Fin 4 => i < k ∧ (!m i) = true).card +
      (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true).card = k.1 := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun i : Fin 4 => i < k ∧ (!m i) = true) ∪
          (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true) =
          Finset.univ.filter fun i : Fin 4 => i < k := by
        ext i; cases hmi : m i <;> simp [hmi]
      rw [this]
      fin_cases k <;> rfl
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h2.2] at h1
  have hle : (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true).card ≤ k.1 := by omega
  have heq : (Finset.univ.filter fun i : Fin 4 => i < k ∧ (!m i) = true).card =
      k.1 - (Finset.univ.filter fun i : Fin 4 => i < k ∧ m i = true).card := by omega
  rw [heq, neg_one_pow_add_sub k.1 _ hle]

lemma mjv_mcomp (m : Mask) : mjv (mcomp m) = mjv m := by
  unfold mjv mcomp
  have hsum : (∑ i : Fin 4, if (!m i) = true then i.1 else 0) +
      (∑ i : Fin 4, if m i = true then i.1 else 0) = 6 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin 4, (if (!m i) = true then i.1 else 0) +
        (if m i = true then i.1 else 0) = i.1 := fun i => by cases m i <;> simp
    simp_rw [hpt]
    simp [Fin.sum_univ_four]
  have hle : (∑ i : Fin 4, if m i = true then i.1 else 0) ≤ 6 := by omega
  have heq : (∑ i : Fin 4, if (!m i) = true then i.1 else 0) =
      6 - (∑ i : Fin 4, if m i = true then i.1 else 0) := by omega
  rw [heq, neg_one_pow_add_sub 6 _ hle]; norm_num

lemma mjv_mflip (m : Mask) (k : Fin 4) : mjv (mflip m k) = (-1 : ℤ) ^ k.1 * mjv m := by
  unfold mjv
  by_cases hmk : m k = true
  · have hsum : (∑ i : Fin 4, if mflip m k i = true then i.1 else 0) + k.1 =
        ∑ i : Fin 4, if m i = true then i.1 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun i : Fin 4 => if m i = true then i.1 else 0)
          (Finset.mem_univ k)]
      have hsame : ∑ i ∈ Finset.univ.erase k, (if mflip m k i = true then i.1 else 0) =
          ∑ i ∈ Finset.univ.erase k, (if m i = true then i.1 else 0) :=
        Finset.sum_congr rfl fun i hi => by simp [mflip, (Finset.mem_erase.mp hi).1]
      rw [hsame]; simp [mflip, hmk, add_comm]
    rw [← hsum, pow_add, mul_comm ((-1 : ℤ) ^ _) ((-1 : ℤ) ^ k.1),
      ← mul_assoc, neg_one_pow_sq, one_mul]
  · have hmk' : m k = false := Bool.eq_false_iff.mpr hmk
    have hsum : (∑ i : Fin 4, if mflip m k i = true then i.1 else 0) =
        k.1 + ∑ i : Fin 4, if m i = true then i.1 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun i : Fin 4 => if m i = true then i.1 else 0)
          (Finset.mem_univ k)]
      have hsame : ∑ i ∈ Finset.univ.erase k, (if mflip m k i = true then i.1 else 0) =
          ∑ i ∈ Finset.univ.erase k, (if m i = true then i.1 else 0) :=
        Finset.sum_congr rfl fun i hi => by simp [mflip, (Finset.mem_erase.mp hi).1]
      rw [hsame]; simp [mflip, hmk']
    rw [hsum, pow_add]

inductive V9Kind
  | zero
  | pin (k : Fin 4) (b : Bool)

def v9Kind : Fin 9 → V9Kind
  | 0 => .zero
  | 1 => .pin 0 false
  | 2 => .pin 1 false
  | 3 => .pin 2 false
  | 4 => .pin 3 false
  | 5 => .pin 0 true
  | 6 => .pin 1 true
  | 7 => .pin 2 true
  | 8 => .pin 3 true

def gammaApp (F : Type) [Field F] (v : Fin 9) (s : Spin16 F) : Spin16 F :=
  match v9Kind v with
  | .zero => fun m => (mpar m : F) * s m
  | .pin k b => fun m => if m k = !b then (msgn m k : F) * s (mflip m k) else 0

def gamma (F : Type) [Field F] (v : Fin 9) : Matrix Mask Mask F :=
  Matrix.of fun q p => gammaApp F v (Pi.single p 1) q

lemma gamma_mulVec (F : Type) [Field F] (v : Fin 9) (s : Spin16 F) :
    (gamma F v).mulVec s = gammaApp F v s := by
  ext q
  simp only [Matrix.mulVec, dotProduct, gamma, Matrix.of_apply]
  cases hv : v9Kind v with
  | zero =>
    simp [gammaApp, hv, Pi.single_apply]
  | pin k b =>
    simp only [gammaApp, hv]
    by_cases hq : q k = !b
    · simp only [if_pos hq]
      rw [Finset.sum_eq_single (mflip q k)]
      · simp
      · intro p _ hp
        have : mflip q k ≠ p := fun e => hp e.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [if_neg hq]

lemma gamma_clifford (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    gamma F u * gamma F w + gamma F w * gamma F u = (2 * soForm F u w) • (1 : Matrix Mask Mask F) := by
  have happ : ∀ s : Spin16 F,
      gammaApp F u (gammaApp F w s) + gammaApp F w (gammaApp F u s) =
        (2 * soForm F u w) • s := by
    intro s; ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : 2 * soForm F u w =
        match v9Kind u, v9Kind w with
        | .zero, .zero => 2
        | .pin k₁ b₁, .pin k₂ b₂ => if k₁ = k₂ ∧ b₁ = !b₂ then 1 else 0
        | _, _ => 0 := by
      have hsf : ∀ a b : Fin 9, soForm F a b =
          if a.1 = (dualV b).1 then (dscale F b)⁻¹ else 0 := fun a b => by
        simp [soForm, Fin.ext_iff]
      fin_cases u <;> fin_cases w <;> norm_num [v9Kind, hsf, dualV, dscale, Fin.ext_iff]
    rw [hcoeff]
    cases hu : v9Kind u with
    | zero =>
      cases hw : v9Kind w with
      | zero =>
        simp only [gammaApp, hu, hw, ← mul_assoc]
        have : (mpar m : F) * (mpar m : F) = 1 := by exact_mod_cast mpar_sq m
        rw [this]; ring
      | pin k b =>
        simp only [gammaApp, hu, hw]
        by_cases hm : m k = !b
        · simp only [if_pos hm, mpar_mflip, Int.cast_neg]; ring
        · simp [if_neg hm]
    | pin k₁ b₁ =>
      cases hw : v9Kind w with
      | zero =>
        simp only [gammaApp, hu, hw]
        by_cases hm : m k₁ = !b₁
        · simp only [if_pos hm, mpar_mflip, Int.cast_neg]; ring
        · simp [if_neg hm]
      | pin k₂ b₂ =>
        simp only [gammaApp, hu, hw]
        by_cases hk : k₁ = k₂
        · subst hk
          by_cases hb : b₁ = !b₂
          · subst hb
            simp only [and_self, ↓reduceIte, one_mul, Bool.not_not]
            cases hmk : m k₁ <;> cases b₂
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mflip, hmk]
              have hsq : (msgn m k₁ : F) * (msgn m k₁ : F) = 1 := by exact_mod_cast msgn_sq m k₁
              simp [msgn_mflip, mflip_self, ← mul_assoc, hsq]
            · simp only [Bool.not_true, ↓reduceIte, mflip, hmk]
              have hsq : (msgn m k₁ : F) * (msgn m k₁ : F) = 1 := by exact_mod_cast msgn_sq m k₁
              simp [msgn_mflip, mflip_self, ← mul_assoc, hsq]
            · simp only [Bool.not_false, ↓reduceIte, mflip, hmk]
              have hsq : (msgn m k₁ : F) * (msgn m k₁ : F) = 1 := by exact_mod_cast msgn_sq m k₁
              simp [msgn_mflip, mflip_self, ← mul_assoc, hsq]
            · simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, mflip, hmk]
              have hsq : (msgn m k₁ : F) * (msgn m k₁ : F) = 1 := by exact_mod_cast msgn_sq m k₁
              simp [msgn_mflip, mflip_self, ← mul_assoc, hsq]
          · have hbeq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> trivial
            subst hbeq
            by_cases hm : m k₁ = !b₁
            · have hfl : mflip m k₁ k₁ = b₁ := by simp [mflip, hm]
              have hne : b₁ ≠ !b₁ := by cases b₁ <;> simp
              simp [hm, hfl, hne]
            · simp [hm]
        · simp only [hk, false_and, ↓reduceIte, zero_mul]
          have hfl1 : mflip m k₁ k₂ = m k₂ := by simp [mflip, Ne.symm hk]
          have hfl2 : mflip m k₂ k₁ = m k₁ := by simp [mflip, hk]
          by_cases hm1 : m k₁ = !b₁ <;> by_cases hm2 : m k₂ = !b₂
          · simp only [if_pos hm1, if_pos hm2, hfl1, hfl2, mflip_comm m hk, msgn_mflip]
            rcases lt_or_gt_of_ne hk with hlt | hgt
            · have hngt : ¬ k₂ < k₁ := not_lt.mpr hlt.le
              simp only [if_pos hlt, if_neg hngt, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring
            · have hnlt : ¬ k₁ < k₂ := not_lt.mpr hgt.le
              simp only [if_pos hgt, if_neg hnlt, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring
          · simp [hm1, hm2, hfl1]
          · simp [hm1, hm2, hfl2]
          · simp [hm1, hm2]
  ext q p
  have := congrFun (happ (Pi.single p 1)) q
  rw [← gamma_mulVec, ← gamma_mulVec, ← gamma_mulVec, ← gamma_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    Matrix.mulVec_single_one] at this
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this

def jForm (F : Type) [Field F] (s₁ s₂ : Spin16 F) : F :=
  ∑ m : Mask, (mjv m : F) * s₁ m * s₂ (mcomp m)

lemma jForm_symm (F : Type) [Field F] (s₁ s₂ : Spin16 F) :
    jForm F s₁ s₂ = jForm F s₂ s₁ := by
  let e : Mask ≃ Mask := ⟨mcomp, mcomp, mcomp_invol, mcomp_invol⟩
  simp only [jForm]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, Equiv.coe_fn_mk, mcomp_invol, mjv_mcomp]; ring

lemma jForm_gamma (F : Type) [Field F] (v : Fin 9) (s₁ s₂ : Spin16 F) :
    jForm F (gammaApp F v s₁) s₂ = jForm F s₁ (gammaApp F v s₂) := by
  simp only [jForm]
  cases hv : v9Kind v with
  | zero =>
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [gammaApp, hv, mpar_mcomp]; ring
  | pin k b =>
    let e : Mask ≃ Mask := ⟨fun m => mflip m k, fun m => mflip m k,
      fun m => mflip_self m k, fun m => mflip_self m k⟩
    conv_lhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [e, Equiv.coe_fn_mk, gammaApp, hv, mflip_self, mcomp_mflip]
    have hcond : (mflip m k k = !b) ↔ (mcomp m k = !b) := by
      simp [mflip, mcomp]
    by_cases hm : mcomp m k = !b
    · rw [if_pos (hcond.mpr hm), if_pos hm, mjv_mflip, msgn_mflip, if_neg (lt_irrefl k),
        one_mul, msgn_mcomp, Int.cast_mul, Int.cast_mul]
      have hsq : (((-1 : ℤ) ^ k.1 : ℤ) : F) * (((-1 : ℤ) ^ k.1 : ℤ) : F) = 1 := by
        rw [← Int.cast_mul, neg_one_pow_sq, Int.cast_one]
      have hsq' : (-1 : F) ^ k.1 * (-1 : F) ^ k.1 = 1 := by simpa using hsq
      push_cast
      calc (-1 : F) ^ k.1 * (mjv m : F) * ((msgn m k : F) * s₁ m) *
            s₂ (mflip (mcomp m) k)
          = ((-1 : F) ^ k.1 * (-1 : F) ^ k.1) *
            ((mjv m : F) * s₁ m * ((-1 : F) ^ k.1 * (msgn m k : F) *
              s₂ (mflip (mcomp m) k))) := by
            rw [hsq', one_mul]; ring
        _ = _ := by rw [hsq', one_mul]
    · rw [if_neg (mt hcond.mp hm), if_neg hm]; ring

def rhoPair (F : Type) [Field F] (u w : Fin 9) : Matrix Mask Mask F :=
  (4⁻¹ : F) • (gamma F u * gamma F w - gamma F w * gamma F u)

lemma rhoPair_swap (F : Type) [Field F] (u w : Fin 9) :
    rhoPair F w u = -rhoPair F u w := by
  simp [rhoPair, ← smul_neg]

lemma rhoPair_eq_of_orth (F : Type) [Field F] [CharZero F] {u w : Fin 9}
    (h : soForm F u w = 0) :
    rhoPair F u w = (2⁻¹ : F) • (gamma F u * gamma F w) := by
  have hc := gamma_clifford F u w
  rw [h, mul_zero, zero_smul] at hc
  have hgw : gamma F w * gamma F u = -(gamma F u * gamma F w) := eq_neg_of_add_eq_zero_right hc
  rw [rhoPair, hgw, sub_neg_eq_add, ← two_smul F, smul_smul]; norm_num

lemma gamma_mul_eq (F : Type) [Field F] [CharZero F] (u w : Fin 9) :
    gamma F u * gamma F w = (2 : F) • rhoPair F u w + soForm F u w • 1 := by
  have hgw : gamma F w * gamma F u = (2 * soForm F u w) • 1 - gamma F u * gamma F w :=
    eq_sub_of_add_eq' (gamma_clifford F u w)
  ext i j
  simp only [rhoPair, hgw, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma rhoPair_comm_gamma (F : Type) [Field F] [CharZero F] (u w x : Fin 9) :
    rhoPair F u w * gamma F x - gamma F x * rhoPair F u w =
      soForm F w x • gamma F u - soForm F u x • gamma F w := by
  have h1 : gamma F w * gamma F x = (2 * soForm F w x) • 1 - gamma F x * gamma F w :=
    eq_sub_of_add_eq (gamma_clifford F w x)
  have h2 : gamma F u * gamma F x = (2 * soForm F u x) • 1 - gamma F x * gamma F u :=
    eq_sub_of_add_eq (gamma_clifford F u x)
  have hux : gamma F u * gamma F w * gamma F x - gamma F x * (gamma F u * gamma F w) =
      (2 * soForm F w x) • gamma F u - (2 * soForm F u x) • gamma F w := by
    calc gamma F u * gamma F w * gamma F x - gamma F x * (gamma F u * gamma F w)
        = gamma F u * (gamma F w * gamma F x) - gamma F x * (gamma F u * gamma F w) := by
          rw [Matrix.mul_assoc]
      _ = gamma F u * ((2 * soForm F w x) • 1 - gamma F x * gamma F w) -
          gamma F x * (gamma F u * gamma F w) := by rw [h1]
      _ = (2 * soForm F w x) • gamma F u - (gamma F u * gamma F x) * gamma F w -
          gamma F x * (gamma F u * gamma F w) := by
          simp [mul_sub, Matrix.mul_assoc]
      _ = (2 * soForm F w x) • gamma F u -
          ((2 * soForm F u x) • 1 - gamma F x * gamma F u) * gamma F w -
          gamma F x * (gamma F u * gamma F w) := by rw [h2]
      _ = (2 * soForm F w x) • gamma F u - (2 * soForm F u x) • gamma F w := by
          simp only [sub_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc]; abel
  have hwu : gamma F w * gamma F u * gamma F x - gamma F x * (gamma F w * gamma F u) =
      (2 * soForm F u x) • gamma F w - (2 * soForm F w x) • gamma F u := by
    calc gamma F w * gamma F u * gamma F x - gamma F x * (gamma F w * gamma F u)
        = gamma F w * (gamma F u * gamma F x) - gamma F x * (gamma F w * gamma F u) := by
          rw [Matrix.mul_assoc]
      _ = gamma F w * ((2 * soForm F u x) • 1 - gamma F x * gamma F u) -
          gamma F x * (gamma F w * gamma F u) := by rw [h2]
      _ = (2 * soForm F u x) • gamma F w - (gamma F w * gamma F x) * gamma F u -
          gamma F x * (gamma F w * gamma F u) := by
          simp [mul_sub, Matrix.mul_assoc]
      _ = (2 * soForm F u x) • gamma F w -
          ((2 * soForm F w x) • 1 - gamma F x * gamma F w) * gamma F u -
          gamma F x * (gamma F w * gamma F u) := by rw [h1]
      _ = (2 * soForm F u x) • gamma F w - (2 * soForm F w x) • gamma F u := by
          simp only [sub_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc]; abel
  have hcomb : rhoPair F u w * gamma F x - gamma F x * rhoPair F u w =
      (4⁻¹ : F) • ((gamma F u * gamma F w * gamma F x - gamma F x * (gamma F u * gamma F w)) -
        (gamma F w * gamma F u * gamma F x - gamma F x * (gamma F w * gamma F u))) := by
    simp only [rhoPair, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    congr 1; abel
  rw [hcomb, hux, hwu]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma rhoPair_comm (F : Type) [Field F] [CharZero F] (u₁ w₁ u₂ w₂ : Fin 9) :
    rhoPair F u₁ w₁ * rhoPair F u₂ w₂ - rhoPair F u₂ w₂ * rhoPair F u₁ w₁ =
      soForm F w₁ u₂ • rhoPair F u₁ w₂ - soForm F u₁ u₂ • rhoPair F w₁ w₂ -
      soForm F w₁ w₂ • rhoPair F u₁ u₂ + soForm F u₁ w₂ • rhoPair F w₁ u₂ := by
  have leib : ∀ R X Y : Matrix Mask Mask F,
      R * (X * Y) - (X * Y) * R = (R * X - X * R) * Y + X * (R * Y - Y * R) := fun R X Y => by
    noncomm_ring
  have h1 : rhoPair F u₁ w₁ * (gamma F u₂ * gamma F w₂) -
      (gamma F u₂ * gamma F w₂) * rhoPair F u₁ w₁ =
      soForm F w₁ u₂ • (gamma F u₁ * gamma F w₂) -
      soForm F u₁ u₂ • (gamma F w₁ * gamma F w₂) +
      soForm F w₁ w₂ • (gamma F u₂ * gamma F u₁) -
      soForm F u₁ w₂ • (gamma F u₂ * gamma F w₁) := by
    rw [leib, rhoPair_comm_gamma, rhoPair_comm_gamma]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    abel
  have h2 : rhoPair F u₁ w₁ * (gamma F w₂ * gamma F u₂) -
      (gamma F w₂ * gamma F u₂) * rhoPair F u₁ w₁ =
      soForm F w₁ w₂ • (gamma F u₁ * gamma F u₂) -
      soForm F u₁ w₂ • (gamma F w₁ * gamma F u₂) +
      soForm F w₁ u₂ • (gamma F w₂ * gamma F u₁) -
      soForm F u₁ u₂ • (gamma F w₂ * gamma F w₁) := by
    rw [leib, rhoPair_comm_gamma, rhoPair_comm_gamma]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hcomb : rhoPair F u₁ w₁ * rhoPair F u₂ w₂ - rhoPair F u₂ w₂ * rhoPair F u₁ w₁ =
      (4⁻¹ : F) • ((rhoPair F u₁ w₁ * (gamma F u₂ * gamma F w₂) -
          (gamma F u₂ * gamma F w₂) * rhoPair F u₁ w₁) -
        (rhoPair F u₁ w₁ * (gamma F w₂ * gamma F u₂) -
          (gamma F w₂ * gamma F u₂) * rhoPair F u₁ w₁)) := by
    conv_lhs => rw [show rhoPair F u₂ w₂ =
      (4⁻¹ : F) • (gamma F u₂ * gamma F w₂ - gamma F w₂ * gamma F u₂) from rfl]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, ← smul_sub]
    congr 1; abel
  rw [hcomb, h1, h2]
  ext i j
  simp only [rhoPair, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma jForm_rhoPair_skew (F : Type) [Field F] (u w : Fin 9) (s₁ s₂ : Spin16 F) :
    jForm F ((rhoPair F u w).mulVec s₁) s₂ = -jForm F s₁ ((rhoPair F u w).mulVec s₂) := by
  have hlin1 : ∀ a b : Spin16 F, jForm F (a - b) s₂ = jForm F a s₂ - jForm F b s₂ :=
    fun a b => by simp only [jForm, Pi.sub_apply, ← Finset.sum_sub_distrib]; congr 1; ext m; ring
  have hlin2 : ∀ a b : Spin16 F, jForm F s₁ (a - b) = jForm F s₁ a - jForm F s₁ b :=
    fun a b => by simp only [jForm, Pi.sub_apply, ← Finset.sum_sub_distrib]; congr 1; ext m; ring
  have hsm1 : ∀ (c : F) (a : Spin16 F), jForm F (c • a) s₂ = c * jForm F a s₂ :=
    fun c a => by simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring
  have hsm2 : ∀ (c : F) (a : Spin16 F), jForm F s₁ (c • a) = c * jForm F s₁ a :=
    fun c a => by simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring
  simp only [rhoPair, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    gamma_mulVec, hsm1, hsm2, hlin1, hlin2, jForm_gamma]
  ring

def rhoMat (F : Type) [Field F] (A : So9 F) : Matrix Mask Mask F :=
  (2⁻¹ : F) • ∑ u : Fin 9, ∑ w : Fin 9,
    (dscale F u * dscale F w * (soForm F * A.1) u w) • rhoPair F (dualV u) (dualV w)

lemma rhoMat_add (F : Type) [Field F] (A B : So9 F) :
    rhoMat F (A + B) = rhoMat F A + rhoMat F B := by
  simp [rhoMat, mul_add, add_smul, Finset.sum_add_distrib, smul_add]

lemma rhoMat_smul (F : Type) [Field F] (c : F) (A : So9 F) :
    rhoMat F (c • A) = c • rhoMat F A := by
  simp only [rhoMat, SetLike.val_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [smul_comm c (2⁻¹ : F)]
  congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]; congr 1; ring

lemma rhoMat_soGen (F : Type) [Field F] [CharZero F] (u₀ w₀ : Fin 9) :
    rhoMat F (soGen F u₀ w₀) = rhoPair F u₀ w₀ := by
  have hba : ∀ u w : Fin 9, (soForm F * soGenMat F u₀ w₀) u w =
      soForm F u u₀ * soForm F w₀ w - soForm F u w₀ * soForm F u₀ w := fun u w => by
    simp [Matrix.mul_apply, soGenMat, mul_sub, mul_ite, Finset.sum_sub_distrib]
  have hsum1 : ∑ u : Fin 9, ∑ w : Fin 9,
      (dscale F u * dscale F w * (soForm F u u₀ * soForm F w₀ w)) •
        rhoPair F (dualV u) (dualV w) = rhoPair F u₀ w₀ := by
    rw [Finset.sum_eq_single (dualV u₀)]
    · rw [Finset.sum_eq_single (dualV w₀)]
      · have h1 := soForm_mul_dscale F u₀ u₀
        have h2 := soForm_mul_dscale F w₀ w₀
        simp only [↓reduceIte] at h1 h2
        rw [soForm_apply_symm F (dualV u₀) u₀, dscale_dualV, dscale_dualV, dualV_invol,
          dualV_invol]
        have hc : dscale F u₀ * dscale F w₀ *
            (soForm F u₀ (dualV u₀) * soForm F w₀ (dualV w₀)) = 1 := by
          calc _ = (soForm F u₀ (dualV u₀) * dscale F u₀) *
                (soForm F w₀ (dualV w₀) * dscale F w₀) := by ring
            _ = 1 := by rw [h1, h2, mul_one]
        rw [hc, one_smul]
      · intro w _ hw
        have : w₀ ≠ dualV w := fun e => hw (by simpa [dualV_invol] using congrArg dualV e.symm)
        simp [soForm, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ => ?_
      have : u ≠ dualV u₀ := hu
      simp [soForm, this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum2 : ∑ u : Fin 9, ∑ w : Fin 9,
      (dscale F u * dscale F w * (soForm F u w₀ * soForm F u₀ w)) •
        rhoPair F (dualV u) (dualV w) = -rhoPair F u₀ w₀ := by
    have := hsum1
    rw [show ∑ u : Fin 9, ∑ w : Fin 9,
        (dscale F u * dscale F w * (soForm F u w₀ * soForm F u₀ w)) •
          rhoPair F (dualV u) (dualV w) = rhoPair F w₀ u₀ from by
      rw [Finset.sum_eq_single (dualV w₀)]
      · rw [Finset.sum_eq_single (dualV u₀)]
        · have h1 := soForm_mul_dscale F w₀ w₀
          have h2 := soForm_mul_dscale F u₀ u₀
          simp only [↓reduceIte] at h1 h2
          rw [soForm_apply_symm F (dualV w₀) w₀, dscale_dualV, dscale_dualV, dualV_invol,
            dualV_invol]
          have hc : dscale F w₀ * dscale F u₀ *
              (soForm F w₀ (dualV w₀) * soForm F u₀ (dualV u₀)) = 1 := by
            calc _ = (soForm F w₀ (dualV w₀) * dscale F w₀) *
                  (soForm F u₀ (dualV u₀) * dscale F u₀) := by ring
              _ = 1 := by rw [h1, h2, mul_one]
          rw [hc, one_smul]
        · intro w _ hw
          have : u₀ ≠ dualV w := fun e => hw (by simpa [dualV_invol] using congrArg dualV e.symm)
          simp [soForm, this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu
        exact Finset.sum_eq_zero fun w _ => by simp [soForm, hu]
      · intro h; exact (h (Finset.mem_univ _)).elim]
    exact rhoPair_swap F u₀ w₀
  simp only [rhoMat, soGen, hba, mul_sub, sub_smul, Finset.sum_sub_distrib, hsum1, hsum2,
    sub_neg_eq_add, ← two_smul F, smul_smul]
  norm_num

lemma rhoMat_lie (F : Type) [Field F] [CharZero F] (A B : So9 F) :
    rhoMat F ⟨A.1 * B.1 - B.1 * A.1, so9_comm_mem A.2 B.2⟩ =
      rhoMat F A * rhoMat F B - rhoMat F B * rhoMat F A := by
  let ρL : So9 F →ₗ[F] Matrix Mask Mask F :=
    { toFun := rhoMat F, map_add' := rhoMat_add F, map_smul' := rhoMat_smul F }
  have hgen : ∀ u₁ w₁ u₂ w₂ : Fin 9,
      ρL ⟨(soGen F u₁ w₁).1 * (soGen F u₂ w₂).1 - (soGen F u₂ w₂).1 * (soGen F u₁ w₁).1,
        so9_comm_mem (soGen F u₁ w₁).2 (soGen F u₂ w₂).2⟩ =
      ρL (soGen F u₁ w₁) * ρL (soGen F u₂ w₂) - ρL (soGen F u₂ w₂) * ρL (soGen F u₁ w₁) := by
    intro u₁ w₁ u₂ w₂
    have heq : (⟨(soGen F u₁ w₁).1 * (soGen F u₂ w₂).1 - (soGen F u₂ w₂).1 * (soGen F u₁ w₁).1,
        so9_comm_mem (soGen F u₁ w₁).2 (soGen F u₂ w₂).2⟩ : So9 F) =
        soForm F w₁ u₂ • soGen F u₁ w₂ - soForm F u₁ u₂ • soGen F w₁ w₂ -
        soForm F w₁ w₂ • soGen F u₁ u₂ + soForm F u₁ w₂ • soGen F w₁ u₂ :=
      Subtype.ext (soGen_comm F u₁ w₁ u₂ w₂)
    rw [heq, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
    simp only [ρL, LinearMap.coe_mk, AddHom.coe_mk, rhoMat_soGen]
    exact (rhoPair_comm F u₁ w₁ u₂ w₂).symm
  have hleft : ∀ u₁ w₁ : Fin 9, ∀ Y : So9 F,
      ρL ⟨(soGen F u₁ w₁).1 * Y.1 - Y.1 * (soGen F u₁ w₁).1,
        so9_comm_mem (soGen F u₁ w₁).2 Y.2⟩ =
      ρL (soGen F u₁ w₁) * ρL Y - ρL Y * ρL (soGen F u₁ w₁) := by
    intro u₁ w₁ Y
    let L₁ : So9 F →ₗ[F] Matrix Mask Mask F :=
      { toFun := fun Z => ρL ⟨(soGen F u₁ w₁).1 * Z.1 - Z.1 * (soGen F u₁ w₁).1,
          so9_comm_mem (soGen F u₁ w₁).2 Z.2⟩
        map_add' := fun Z₁ Z₂ => by
          rw [← map_add]; congr 1; apply Subtype.ext
          simp only [AddMemClass.coe_add]; noncomm_ring
        map_smul' := fun c Z => by
          rw [← map_smul]; congr 1; apply Subtype.ext
          simp [smul_sub] }
    let R₁ : So9 F →ₗ[F] Matrix Mask Mask F :=
      { toFun := fun Z => ρL (soGen F u₁ w₁) * ρL Z - ρL Z * ρL (soGen F u₁ w₁)
        map_add' := fun Z₁ Z₂ => by simp only [map_add]; noncomm_ring
        map_smul' := fun c Z => by simp [smul_sub] }
    change L₁ Y = R₁ Y
    conv_lhs => rw [so9_decomp Y]
    conv_rhs => rw [so9_decomp Y]
    simp only [map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1; exact hgen u₁ w₁ (dualV u) (dualV w)
  let L₂ : So9 F →ₗ[F] Matrix Mask Mask F :=
    { toFun := fun X => ρL ⟨X.1 * B.1 - B.1 * X.1, so9_comm_mem X.2 B.2⟩
      map_add' := fun X₁ X₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext
        simp only [AddMemClass.coe_add]; noncomm_ring
      map_smul' := fun c X => by
        rw [← map_smul]; congr 1; apply Subtype.ext
        simp [smul_sub] }
  let R₂ : So9 F →ₗ[F] Matrix Mask Mask F :=
    { toFun := fun X => ρL X * ρL B - ρL B * ρL X
      map_add' := fun X₁ X₂ => by simp only [map_add]; noncomm_ring
      map_smul' := fun c X => by simp [smul_sub] }
  change L₂ A = R₂ A
  conv_lhs => rw [so9_decomp A]
  conv_rhs => rw [so9_decomp A]
  simp only [map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  congr 1; exact hleft (dualV u) (dualV w) B

lemma jForm_rhoMat_skew (F : Type) [Field F] [CharZero F] (A : So9 F) (s₁ s₂ : Spin16 F) :
    jForm F ((rhoMat F A).mulVec s₁) s₂ = -jForm F s₁ ((rhoMat F A).mulVec s₂) := by
  have hj1 : ∀ {ι : Type} (S : Finset ι) (f : ι → Spin16 F),
      jForm F (∑ i ∈ S, f i) s₂ = ∑ i ∈ S, jForm F (f i) s₂ := by
    classical
    intro ι S f; induction S using Finset.induction_on with
    | empty => simp [jForm]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [jForm, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext m; ring
  have hj2 : ∀ {ι : Type} (S : Finset ι) (f : ι → Spin16 F),
      jForm F s₁ (∑ i ∈ S, f i) = ∑ i ∈ S, jForm F s₁ (f i) := by
    classical
    intro ι S f; induction S using Finset.induction_on with
    | empty => simp [jForm]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [jForm, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext m; ring
  have hs1 : ∀ (c : F) (a : Spin16 F), jForm F (c • a) s₂ = c * jForm F a s₂ :=
    fun c a => by simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring
  have hs2 : ∀ (c : F) (a : Spin16 F), jForm F s₁ (c • a) = c * jForm F s₁ a :=
    fun c a => by simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring
  simp only [rhoMat, Matrix.smul_mulVec, Matrix.sum_mulVec, hs1, hs2, hj1, hj2, jForm_rhoPair_skew,
    mul_neg, Finset.sum_neg_distrib]

def sbracket (F : Type) [Field F] [CharZero F] (s₁ s₂ : Spin16 F) : So9 F :=
  (2⁻¹ : F) • ∑ u : Fin 9, ∑ w : Fin 9,
    (dscale F u * dscale F w * jForm F ((rhoPair F u w).mulVec s₁) s₂) •
      soGen F (dualV w) (dualV u)

lemma sbracket_swap (F : Type) [Field F] [CharZero F] (s₁ s₂ : Spin16 F) :
    sbracket F s₂ s₁ = -sbracket F s₁ s₂ := by
  have hskew : ∀ u w : Fin 9,
      jForm F ((rhoPair F u w).mulVec s₂) s₁ = -jForm F ((rhoPair F u w).mulVec s₁) s₂ := by
    intro u w
    rw [jForm_rhoPair_skew, jForm_symm]
  have hsum : (∑ u : Fin 9, ∑ w : Fin 9,
      (dscale F u * dscale F w * jForm F ((rhoPair F u w).mulVec s₂) s₁) •
        soGen F (dualV w) (dualV u)) =
      -(∑ u : Fin 9, ∑ w : Fin 9,
        (dscale F u * dscale F w * jForm F ((rhoPair F u w).mulVec s₁) s₂) •
          soGen F (dualV w) (dualV u)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [hskew, mul_neg]; apply Subtype.ext; simp
  unfold sbracket; rw [hsum, smul_neg]

lemma sbracket_self (F : Type) [Field F] [CharZero F] (s : Spin16 F) :
    sbracket F s s = 0 := by
  have h := sbracket_swap F s s
  apply Subtype.ext; ext i j
  have hij : (sbracket F s s).1 i j = -((sbracket F s s).1 i j) :=
    congrFun (congrFun (congrArg Subtype.val h) i) j
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (two_ne_zero' F)
    (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hij)

lemma jForm_add_left (F : Type) [Field F] (a b c : Spin16 F) :
    jForm F (a + b) c = jForm F a c + jForm F b c := by
  simp only [jForm, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext m; ring

lemma jForm_add_right (F : Type) [Field F] (a b c : Spin16 F) :
    jForm F a (b + c) = jForm F a b + jForm F a c := by
  simp only [jForm, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext m; ring

lemma jForm_smul_left (F : Type) [Field F] (r : F) (a b : Spin16 F) :
    jForm F (r • a) b = r * jForm F a b := by
  simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring

lemma jForm_smul_right (F : Type) [Field F] (r : F) (a b : Spin16 F) :
    jForm F a (r • b) = r * jForm F a b := by
  simp only [jForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext m; ring

lemma sbracket_add_left (F : Type) [Field F] [CharZero F] (a b c : Spin16 F) :
    sbracket F (a + b) c = sbracket F a c + sbracket F b c := by
  simp [sbracket, Matrix.mulVec_add, jForm_add_left, mul_add, add_smul, Finset.sum_add_distrib,
    smul_add]

lemma sbracket_add_right (F : Type) [Field F] [CharZero F] (a b c : Spin16 F) :
    sbracket F a (b + c) = sbracket F a b + sbracket F a c := by
  simp [sbracket, jForm_add_right, mul_add, add_smul, Finset.sum_add_distrib, smul_add]

lemma sbracket_smul_left (F : Type) [Field F] [CharZero F] (r : F) (a b : Spin16 F) :
    sbracket F (r • a) b = r • sbracket F a b := by
  simp only [sbracket, Matrix.mulVec_smul, jForm_smul_left]
  rw [smul_comm r (2⁻¹ : F)]; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]; congr 1; ring

lemma sbracket_smul_right (F : Type) [Field F] [CharZero F] (r : F) (a b : Spin16 F) :
    sbracket F a (r • b) = r • sbracket F a b := by
  simp only [sbracket, jForm_smul_right]
  rw [smul_comm r (2⁻¹ : F)]; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]; congr 1; ring

lemma soForm_mul_sbracket (F : Type) [Field F] [CharZero F] (s₁ s₂ : Spin16 F) (u w : Fin 9) :
    (soForm F * (sbracket F s₁ s₂).1) w u = jForm F ((rhoPair F u w).mulVec s₁) s₂ := by
  have hskew : ∀ x y : Fin 9,
      jForm F ((rhoPair F y x).mulVec s₁) s₂ = -jForm F ((rhoPair F x y).mulVec s₁) s₂ := by
    intro x y; rw [rhoPair_swap, Matrix.neg_mulVec]
    simpa using jForm_smul_left F (-1) ((rhoPair F x y).mulVec s₁) s₂
  simp only [sbracket, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.smul_apply, Matrix.sum_apply, soGen, smul_eq_mul]
  have hba : ∀ x y : Fin 9, (soForm F * soGenMat F (dualV y) (dualV x)) w u =
      soForm F w (dualV y) * soForm F (dualV x) u -
        soForm F w (dualV x) * soForm F (dualV y) u := fun x y => by
    simp [Matrix.mul_apply, soGenMat, mul_sub, mul_ite, Finset.sum_sub_distrib]
  simp only [hba, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ x : Fin 9, ∑ y : Fin 9,
      dscale F x * dscale F y * jForm F ((rhoPair F x y).mulVec s₁) s₂ *
        (soForm F w (dualV y) * soForm F (dualV x) u)) =
      jForm F ((rhoPair F u w).mulVec s₁) s₂ := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single w]
      · rw [soForm_apply_symm F (dualV u) u]
        have a := soForm_mul_dscale F u u
        have b := soForm_mul_dscale F w w
        simp only [↓reduceIte] at a b
        calc _ = (soForm F u (dualV u) * dscale F u) * (soForm F w (dualV w) * dscale F w) *
              jForm F ((rhoPair F u w).mulVec s₁) s₂ := by ring
          _ = _ := by rw [a, b]; ring
      · intro y _ hy
        have := soForm_mul_dscale F w y; rw [if_neg hy.symm] at this
        calc _ = dscale F u * jForm F ((rhoPair F u y).mulVec s₁) s₂ *
              soForm F (dualV u) u * (soForm F w (dualV y) * dscale F y) := by ring
          _ = 0 := by rw [this, mul_zero]
      · intro h; exact (h (Finset.mem_univ w)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [soForm_apply_symm F (dualV x) u]
      have := soForm_mul_dscale F u x; rw [if_neg hx.symm] at this
      calc _ = (soForm F u (dualV x) * dscale F x) *
            (dscale F y * jForm F ((rhoPair F x y).mulVec s₁) s₂ * soForm F w (dualV y)) := by ring
        _ = 0 := by rw [this, zero_mul]
    · intro h; exact (h (Finset.mem_univ u)).elim
  have h2 : (∑ x : Fin 9, ∑ y : Fin 9,
      dscale F x * dscale F y * jForm F ((rhoPair F x y).mulVec s₁) s₂ *
        (soForm F w (dualV x) * soForm F (dualV y) u)) =
      -jForm F ((rhoPair F u w).mulVec s₁) s₂ := by
    rw [Finset.sum_comm]
    calc ∑ y : Fin 9, ∑ x : Fin 9,
          dscale F x * dscale F y * jForm F ((rhoPair F x y).mulVec s₁) s₂ *
            (soForm F w (dualV x) * soForm F (dualV y) u)
        = -(∑ y : Fin 9, ∑ x : Fin 9,
            dscale F y * dscale F x * jForm F ((rhoPair F y x).mulVec s₁) s₂ *
              (soForm F w (dualV x) * soForm F (dualV y) u)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [hskew y x]; ring
      _ = _ := by rw [h1]
  rw [h1, h2]; ring

lemma so9_eq_of_soForm_mul {F : Type} [Field F] [CharZero F] {A B : So9 F}
    (h : soForm F * A.1 = soForm F * B.1) : A = B := by
  rw [so9_decomp A, so9_decomp B, h]

lemma sbracket_equivariant (F : Type) [Field F] [CharZero F] (A : So9 F) (s₁ s₂ : Spin16 F) :
    (⟨A.1 * (sbracket F s₁ s₂).1 - (sbracket F s₁ s₂).1 * A.1,
      so9_comm_mem A.2 (sbracket F s₁ s₂).2⟩ : So9 F) =
    sbracket F ((rhoMat F A).mulVec s₁) s₂ + sbracket F s₁ ((rhoMat F A).mulVec s₂) := by
  apply so9_eq_of_soForm_mul
  ext w u
  have hrhs : (soForm F * (sbracket F ((rhoMat F A).mulVec s₁) s₂ +
      sbracket F s₁ ((rhoMat F A).mulVec s₂)).1) w u =
      jForm F (((rhoPair F u w * rhoMat F A - rhoMat F A * rhoPair F u w)).mulVec s₁) s₂ := by
    rw [AddMemClass.coe_add, mul_add, Matrix.add_apply, soForm_mul_sbracket, soForm_mul_sbracket,
      show jForm F ((rhoPair F u w).mulVec s₁) ((rhoMat F A).mulVec s₂) = -jForm F ((rhoMat F A).mulVec ((rhoPair F u w).mulVec s₁)) s₂ from neg_eq_iff_eq_neg.mp (jForm_rhoMat_skew F A _ s₂).symm, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : jForm F (-(rhoMat F A).mulVec ((rhoPair F u w).mulVec s₁)) s₂ =
        -jForm F ((rhoMat F A).mulVec ((rhoPair F u w).mulVec s₁)) s₂ := by
      simpa using jForm_smul_left F (-1) ((rhoMat F A).mulVec ((rhoPair F u w).mulVec s₁)) s₂
    rw [← this, ← jForm_add_left, sub_eq_add_neg]
  rw [hrhs, ← rhoMat_soGen F u w, ← rhoMat_lie F (soGen F u w) A]
  let C : So9 F := ⟨(soGen F u w).1 * A.1 - A.1 * (soGen F u w).1,
    so9_comm_mem (soGen F u w).2 A.2⟩
  change (soForm F * (A.1 * (sbracket F s₁ s₂).1 - (sbracket F s₁ s₂).1 * A.1)) w u =
    jForm F ((rhoMat F C).mulVec s₁) s₂
  have hjC : jForm F ((rhoMat F C).mulVec s₁) s₂ =
      (2⁻¹ : F) * ∑ x : Fin 9, ∑ y : Fin 9,
        dscale F x * dscale F y * (soForm F * C.1) x y *
          (soForm F * (sbracket F s₁ s₂).1) (dualV y) (dualV x) := by
    simp only [rhoMat, Matrix.smul_mulVec, jForm_smul_left, Matrix.sum_mulVec]
    congr 1
    have hsumj : ∀ {ι : Type} (S : Finset ι) (f : ι → Spin16 F),
        jForm F (∑ i ∈ S, f i) s₂ = ∑ i ∈ S, jForm F (f i) s₂ := by
      classical
      intro ι S f; induction S using Finset.induction_on with
      | empty => simp [jForm]
      | insert a S ha ih => rw [Finset.sum_insert ha, jForm_add_left, ih, Finset.sum_insert ha]
    rw [hsumj]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsumj]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [jForm_smul_left, soForm_mul_sbracket]
  rw [hjC]
  have htr : ∀ M : So9 F,
      (2⁻¹ : F) * (∑ x : Fin 9, ∑ y : Fin 9,
        dscale F x * dscale F y * (soForm F * C.1) x y *
          (soForm F * M.1) (dualV y) (dualV x)) =
      (soForm F * (A.1 * M.1 - M.1 * A.1)) w u := by
    intro M
    have hAt : soForm F * A.1 = -(A.1ᵀ * soForm F) :=
      eq_neg_of_add_eq_zero_right A.2
    have hMt : soForm F * M.1 = -(M.1ᵀ * soForm F) :=
      eq_neg_of_add_eq_zero_right M.2
    have hinv : ∀ (P Q : Matrix (Fin 9) (Fin 9) F) (a b : Fin 9),
        ∑ y : Fin 9, dscale F y * (P * soForm F) a y * Q (dualV y) b = (P * Q) a b := by
      intro P Q a b
      simp only [Matrix.mul_apply]
      calc ∑ y : Fin 9, dscale F y * (∑ t : Fin 9, P a t * soForm F t y) * Q (dualV y) b
          = ∑ t : Fin 9, P a t *
              ∑ y : Fin 9, (soForm F t (dualV y) * dscale F y) * Q y b := by
            let e : Fin 9 ≃ Fin 9 := ⟨dualV, dualV, dualV_invol, dualV_invol⟩
            conv_lhs => rw [← Equiv.sum_comp e]
            simp only [e, Equiv.coe_fn_mk, dualV_invol, dscale_dualV, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ t : Fin 9, P a t * Q t b := by simp [soForm_mul_dscale]
    have hCM : ∑ x : Fin 9, ∑ y : Fin 9,
        dscale F x * dscale F y * (soForm F * C.1) x y * (soForm F * M.1) (dualV y) (dualV x) =
        (C.1 * M.1).trace := by
      have hCt : soForm F * C.1 = -(C.1ᵀ * soForm F) := eq_neg_of_add_eq_zero_right C.2
      calc _ = -∑ x : Fin 9, dscale F x *
              (∑ y : Fin 9, dscale F y * (C.1ᵀ * soForm F) x y *
                (soForm F * M.1) (dualV y) (dualV x)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [hCt, Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun y _ => by simp only [Matrix.neg_apply]; ring
        _ = -∑ x : Fin 9, dscale F x * (C.1ᵀ * (soForm F * M.1)) x (dualV x) := by
            simp_rw [hinv]
        _ = ∑ t : Fin 9, (M.1 * C.1) t t := by
            rw [hMt]
            have : ∀ x : Fin 9, (C.1ᵀ * -(M.1ᵀ * soForm F)) x (dualV x) =
                -((M.1 * C.1)ᵀ * soForm F) x (dualV x) := fun x => by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
            simp_rw [this, mul_neg, Finset.sum_neg_distrib, neg_neg, Matrix.mul_apply,
              Matrix.transpose_apply]
            calc ∑ x : Fin 9, dscale F x * ∑ t : Fin 9, (M.1 * C.1) t x * soForm F t (dualV x)
                = ∑ t : Fin 9, ∑ x : Fin 9,
                    (M.1 * C.1) t x * (soForm F t (dualV x) * dscale F x) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring
              _ = ∑ t : Fin 9, (M.1 * C.1) t t := by simp [soForm_mul_dscale]
        _ = (C.1 * M.1).trace := by rw [Matrix.trace_mul_comm]; rfl
    have htr_cyc : (C.1 * M.1).trace =
        (soGenMat F u w * (A.1 * M.1 - M.1 * A.1)).trace := by
      change ((soGenMat F u w * A.1 - A.1 * soGenMat F u w) * M.1).trace = _
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
        Matrix.trace_mul_comm (A.1 * soGenMat F u w) M.1, ← Matrix.mul_assoc M.1 A.1,
        Matrix.trace_mul_comm (M.1 * A.1) (soGenMat F u w)]
    have htr_gen : ∀ N : So9 F, (soGenMat F u w * N.1).trace = 2 * (soForm F * N.1) w u := by
      intro N
      change (∑ i : Fin 9, ∑ x : Fin 9,
        ((if i = u then soForm F w x else 0) - (if i = w then soForm F u x else 0)) *
          N.1 x i) = _
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      rw [Finset.sum_eq_single u (fun i _ hi => Finset.sum_eq_zero fun _ _ => if_neg hi)
          (fun h => (h (Finset.mem_univ u)).elim),
        Finset.sum_eq_single w (fun i _ hi => Finset.sum_eq_zero fun _ _ => if_neg hi)
          (fun h => (h (Finset.mem_univ w)).elim)]
      simp only [↓reduceIte]
      change (soForm F * N.1) w u - (soForm F * N.1) u w = _
      rw [so9_skew_entry N u w]; ring
    rw [hCM, htr_cyc, htr_gen ⟨A.1 * M.1 - M.1 * A.1, so9_comm_mem A.2 M.2⟩]; ring
  exact (htr (sbracket F s₁ s₂)).symm

def agreeSet (m n : Mask) : Finset (Fin 4) :=
  Finset.univ.filter fun k : Fin 4 => m k = n k

def vPin (k : Fin 4) (b : Bool) : Fin 9 :=
  if b then ⟨k.1 + 1, by omega⟩ else ⟨k.1 + 5, by omega⟩

lemma v9Kind_vPin (k : Fin 4) (b : Bool) : v9Kind (vPin k b) = .pin k (!b) := by
  fin_cases k <;> cases b <;> rfl

lemma v9Kind_dual_vPin (k : Fin 4) (b : Bool) : v9Kind (dualV (vPin k b)) = .pin k b := by
  fin_cases k <;> cases b <;> rfl

lemma sbracket_basis_closed (F : Type) [Field F] [CharZero F] (m n : Mask) :
    ((rhoMat F (sbracket F (Pi.single m 1) (Pi.single n 1))).mulVec : Spin16 F → Spin16 F) =
      fun s => ∑ p : Mask, s p • (
        if (agreeSet m n).card = 0 then
          ((4⁻¹ : F) * (mjv m : F) *
            (∑ k : Fin 4, if m k = p k then (1 : F) else -1)) • Pi.single p 1
        else if h1 : (agreeSet m n).card = 1 then
          let a := (Finset.card_eq_one.mp h1).choose
          if p a ≠ m a then
            ((2⁻¹ : F) * (mjv n : F) * (mpar (mcomp n) : F) * (msgn m a : F) *
              (mpar p : F) * (msgn p a : F)) • Pi.single (mflip p a) 1
          else 0
        else if h2 : (agreeSet m n).card = 2 then
          let a := (agreeSet m n).min' (Finset.card_pos.mp (by omega))
          let b := (agreeSet m n).max' (Finset.card_pos.mp (by omega))
          if p a ≠ m a ∧ p b ≠ m b then
            (-((mjv n : F) * (msgn m a : F) * (msgn m b : F) *
              (msgn p a : F) * (msgn p b : F))) • Pi.single (mflip (mflip p a) b) 1
          else 0
        else 0) := by
  have hrp_entry : ∀ (u w : Fin 9),
      jForm F ((rhoPair F u w).mulVec (Pi.single m 1)) (Pi.single n 1) =
        (mjv n : F) * rhoPair F u w (mcomp n) m := fun u w => by
    simp only [jForm, Matrix.mulVec_single_one]
    rw [Finset.sum_eq_single (mcomp n)]
    · simp [mcomp_invol, mjv_mcomp]
    · intro x _ hx
      have : mcomp x ≠ n := fun e => hx (by simpa [mcomp_invol] using congrArg mcomp e)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrho_sbr : rhoMat F (sbracket F (Pi.single m 1) (Pi.single n 1)) =
      (2⁻¹ : F) • ∑ u : Fin 9, ∑ w : Fin 9,
        (dscale F u * dscale F w * ((mjv n : F) * rhoPair F u w (mcomp n) m)) •
          rhoPair F (dualV w) (dualV u) := by
    simp only [sbracket, rhoMat_smul, hrp_entry]
    congr 1
    have hlin : ∀ {ι : Type} (S : Finset ι) (f : ι → So9 F),
        rhoMat F (∑ i ∈ S, f i) = ∑ i ∈ S, rhoMat F (f i) := by
      classical
      intro ι S f; induction S using Finset.induction_on with
      | empty => simp [rhoMat]
      | insert x S hx ih => rw [Finset.sum_insert hx, rhoMat_add, ih, Finset.sum_insert hx]
    rw [hlin]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [hlin]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [rhoMat_smul, rhoMat_soGen]
  have hpin_app : ∀ (u : Fin 9) (k : Fin 4) (b : Bool), v9Kind u = .pin k b →
      ∀ x : Mask, gammaApp F u (Pi.single x 1) =
        if x k = b then (msgn x k : F) • Pi.single (mflip x k) 1 else 0 := by
    intro u k b hu x; ext q
    have hfl : (q k = !b ∧ mflip q k = x) ↔ (x k = b ∧ q = mflip x k) := by
      constructor
      · rintro ⟨hq, rfl⟩; refine ⟨by simp [mflip, hq], (mflip_self q k).symm⟩
      · rintro ⟨hx, rfl⟩; refine ⟨by simp [mflip, hx], mflip_self x k⟩
    simp only [gammaApp, hu, Pi.single_apply]
    by_cases hx : x k = b
    · rw [if_pos hx]; simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hq : q = mflip x k
      · subst hq
        have h1 : mflip x k k = !b := by simp [mflip, hx]
        rw [if_pos h1, if_pos (mflip_self x k), if_pos rfl, msgn_mflip, if_neg (lt_irrefl k)]
        simp
      · rw [if_neg hq]
        by_cases h1 : q k = !b
        · rw [if_pos h1, if_neg (fun e => hq (hfl.mp ⟨h1, e⟩).2)]
        · rw [if_neg h1]
    · rw [if_neg hx, Pi.zero_apply]
      by_cases h1 : q k = !b
      · rw [if_pos h1, if_neg (fun e => hx (hfl.mp ⟨h1, e⟩).1), mul_zero]
      · rw [if_neg h1]
  have hrp_val : ∀ (u w : Fin 9) (x : Mask),
      (rhoPair F u w).mulVec (Pi.single x 1) =
        (4⁻¹ : F) • (gammaApp F u (gammaApp F w (Pi.single x 1)) -
          gammaApp F w (gammaApp F u (Pi.single x 1))) := fun u w x => by
    rw [rhoPair, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, gamma_mulVec, gamma_mulVec, gamma_mulVec, gamma_mulVec]
  have hsingle : ∀ p : Mask,
      (rhoMat F (sbracket F (Pi.single m 1) (Pi.single n 1))).mulVec (Pi.single p 1) =
        if (agreeSet m n).card = 0 then
          ((4⁻¹ : F) * (mjv m : F) *
            (∑ k : Fin 4, if m k = p k then (1 : F) else -1)) • Pi.single p 1
        else if h1 : (agreeSet m n).card = 1 then
          let a := (Finset.card_eq_one.mp h1).choose
          if p a ≠ m a then
            ((2⁻¹ : F) * (mjv n : F) * (mpar (mcomp n) : F) * (msgn m a : F) *
              (mpar p : F) * (msgn p a : F)) • Pi.single (mflip p a) 1
          else 0
        else if h2 : (agreeSet m n).card = 2 then
          let a := (agreeSet m n).min' (Finset.card_pos.mp (by omega))
          let b := (agreeSet m n).max' (Finset.card_pos.mp (by omega))
          if p a ≠ m a ∧ p b ≠ m b then
            (-((mjv n : F) * (msgn m a : F) * (msgn m b : F) *
              (msgn p a : F) * (msgn p b : F))) • Pi.single (mflip (mflip p a) b) 1
          else 0
        else 0 := by
    intro p
    have hrp_coeff : ∀ (u w : Fin 9) (x y : Mask),
        rhoPair F u w y x = ((rhoPair F u w).mulVec (Pi.single x 1)) y := fun u w x y => by
      simp
    have hdiff : ∀ k : Fin 4, mcomp n k = m k ↔ k ∉ agreeSet m n := fun k => by
      simp only [mcomp, agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases m k <;> cases n k <;> simp
    have hsupp_rp : ∀ (u w : Fin 9), rhoPair F u w (mcomp n) m ≠ 0 →
        ((agreeSet m n).card = 0 ∧ ∃ k : Fin 4,
          (u = vPin k true ∧ w = vPin k false) ∨ (u = vPin k false ∧ w = vPin k true)) ∨
        ((agreeSet m n).card = 1 ∧ ∃ a ∈ agreeSet m n,
          (u = 0 ∧ w = dualV (vPin a (m a))) ∨ (u = dualV (vPin a (m a)) ∧ w = 0)) ∨
        ((agreeSet m n).card = 2 ∧ ∃ a ∈ agreeSet m n, ∃ b ∈ agreeSet m n, a ≠ b ∧
          u = dualV (vPin a (m a)) ∧ w = dualV (vPin b (m b))) := by
      intro u w hne
      rw [hrp_coeff, hrp_val] at hne
      have hne_uw : u ≠ w := fun e => by subst e; simp at hne
      have hpin_eq : ∀ (x : Fin 9) (k : Fin 4) (b : Bool),
          v9Kind x = .pin k b → x = dualV (vPin k b) := by
        intro x k b hx; fin_cases x <;> cases hx <;> rfl
      have hzero_eq : ∀ x : Fin 9, v9Kind x = .zero → x = 0 := by
        intro x hx; fin_cases x <;> first | rfl | cases hx
      have hflip1 : ∀ a : Fin 4, mcomp n = mflip m a → agreeSet m n = {a} := by
        intro a heq; ext k
        have hk0 : (!n k) = (if k = a then !m k else m k) := congrFun heq k
        simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hk : k = a
        · subst hk; rw [if_pos rfl] at hk0; simp only [iff_true]
          cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;> first | rfl | cases hk0
        · rw [if_neg hk] at hk0; simp only [hk, iff_false]
          cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;> cases hk0 <;> exact Bool.noConfusion
      have hflip2 : ∀ a b : Fin 4, a ≠ b → mcomp n = mflip (mflip m a) b →
          agreeSet m n = {a, b} := by
        intro a b hab heq; ext k
        have hk0 : (!n k) = (if k = b then !(if k = a then !m k else m k)
          else if k = a then !m k else m k) := congrFun heq k
        simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hka : k = a
        · subst hka; rw [if_neg hab, if_pos rfl] at hk0; simp only [true_or, iff_true]
          cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;> first | rfl | cases hk0
        · by_cases hkb : k = b
          · subst hkb; rw [if_pos rfl, if_neg hka] at hk0; simp only [or_true, iff_true]
            cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;> first | rfl | cases hk0
          · rw [if_neg hkb, if_neg hka] at hk0; simp only [hka, hkb, or_self, iff_false]
            cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;>
              first | exact Bool.noConfusion | cases hk0
      cases hu : v9Kind u with
      | zero =>
        cases hw : v9Kind w with
        | zero => exfalso; exact hne_uw ((hzero_eq u hu).trans (hzero_eq w hw).symm)
        | pin a b =>
          rw [hpin_app w a b hw m] at hne
          by_cases hma : m a = b
          · rw [if_pos hma] at hne
            have hmn : mcomp n = mflip m a := by
              by_contra hne_m; apply hne
              have hg0 : ∀ f : Spin16 F, gammaApp F u f (mcomp n) = (mpar (mcomp n) : F) * f (mcomp n) :=
                fun _ => by simp [gammaApp, hu]
              have h00 : gammaApp F w (gammaApp F u (Pi.single m 1)) =
                  (mpar m : F) • ((msgn m a : F) • Pi.single (mflip m a) 1) := by
                have he : gammaApp F u (Pi.single m 1) = (mpar m : F) • Pi.single m 1 := by
                  ext q; by_cases hq : q = m; · subst hq; simp [gammaApp, hu]
                  · simp [gammaApp, hu, hq]
                rw [he]
                have hl : ∀ (c : F) (f : Spin16 F), gammaApp F w (c • f) = c • gammaApp F w f := by
                  intro c f; ext q; simp only [gammaApp, hw, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
                rw [hl, hpin_app w a b hw m, if_pos hma]
              rw [h00]; simp [hg0, hne_m]
            have hag := hflip1 a hmn
            exact Or.inr (Or.inl ⟨by simp [hag], a, by simp [hag],
              Or.inl ⟨hzero_eq u hu, hma ▸ hpin_eq w a b hw⟩⟩)
          · exfalso; apply hne
            have he : gammaApp F u (Pi.single m 1) = (mpar m : F) • Pi.single m 1 := by
              ext q; by_cases hq : q = m
              · subst hq; simp [gammaApp, hu]
              · simp [gammaApp, hu, hq]
            have hl : ∀ (c : F) (f : Spin16 F), gammaApp F w (c • f) = c • gammaApp F w f := by
              intro c f; ext q; simp only [gammaApp, hw, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
            rw [he, hl, hpin_app w a b hw m, if_neg hma]
            have hz0 : gammaApp F u 0 = 0 := by ext q; simp [gammaApp, hu]
            simp [hz0]
      | pin a ba =>
        cases hw : v9Kind w with
        | zero =>
          have hgam0 : gammaApp F w (Pi.single m 1) = (mpar m : F) • Pi.single m 1 := by
            ext q; by_cases hq : q = m; · subst hq; simp [gammaApp, hw]
            · simp [gammaApp, hw, hq]
          have hlin_u : ∀ (c : F) (f : Spin16 F), gammaApp F u (c • f) = c • gammaApp F u f := by
            intro c f; ext q; simp only [gammaApp, hu, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> ring
          rw [hgam0, hlin_u, hpin_app u a ba hu m] at hne
          by_cases hma : m a = ba
          · rw [if_pos hma] at hne
            have hmn : mcomp n = mflip m a := by
              by_contra hne_m
              simp [gammaApp, hw, hne_m] at hne
            have hag := hflip1 a hmn
            exact Or.inr (Or.inl ⟨by simp [hag], a, by simp [hag],
              Or.inr ⟨hma ▸ hpin_eq u a ba hu, hzero_eq w hw⟩⟩)
          · exfalso; apply hne
            have hz0 : gammaApp F w 0 = 0 := by ext q; simp [gammaApp, hw]
            rw [if_neg hma, smul_zero, hz0, sub_zero, smul_zero]; rfl
        | pin b bb =>
          have hlin_u : ∀ (c : F) (f : Spin16 F), gammaApp F u (c • f) = c • gammaApp F u f := by
            intro c f; ext q; simp only [gammaApp, hu, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> ring
          have hlin_w : ∀ (c : F) (f : Spin16 F), gammaApp F w (c • f) = c • gammaApp F w f := by
            intro c f; ext q; simp only [gammaApp, hw, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> ring
          by_cases hab : a = b
          · subst hab
            by_cases hbb : ba = !bb
            · subst hbb
              have hmn : mcomp n = m := by
                by_contra hne_m; apply hne
                rw [hpin_app w a bb hw m, hpin_app u a (!bb) hu m]
                have hu0 : gammaApp F u 0 = 0 := by ext q; simp [gammaApp, hu]
                have hw0 : gammaApp F w 0 = 0 := by ext q; simp [gammaApp, hw]
                cases hma : m a <;> cases bb
                · simp [hma, hlin_u, hpin_app u a true hu, hw0, mflip, mflip_self, hne_m]
                · simp [hma, hlin_w, hpin_app w a true hw, hu0, mflip, mflip_self, hne_m]
                · simp [hma, hlin_w, hpin_app w a false hw, hu0, mflip, mflip_self, hne_m]
                · simp [hma, hlin_u, hpin_app u a false hu, hw0, mflip, mflip_self, hne_m]
              have hag0 : (agreeSet m n).card = 0 := by
                rw [Finset.card_eq_zero]; ext k
                have := congrFun hmn k
                have hk0 : (!n k) = m k := this
                simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                cases h1 : m k <;> cases h2 : n k <;> rw [h1, h2] at hk0 <;>
                  first | exact Bool.noConfusion | cases hk0
              refine Or.inl ⟨hag0, a, ?_⟩
              have hu' := hpin_eq u a (!bb) hu
              have hw' := hpin_eq w a bb hw
              have hdv : ∀ (k : Fin 4) (c : Bool), dualV (vPin k c) = vPin k (!c) := by
                intro k c; fin_cases k <;> cases c <;> rfl
              rw [hdv] at hu' hw'
              cases bb
              · exact Or.inr ⟨hu', hw'⟩
              · exact Or.inl ⟨hu', hw'⟩
            · have hbeq : ba = bb := by cases ba <;> cases bb <;> first | rfl | exact (hbb rfl).elim
              subst hbeq; exfalso; exact hne_uw ((hpin_eq u a ba hu).trans (hpin_eq w a ba hw).symm)
          · have hmn : m a = ba ∧ m b = bb ∧ mcomp n = mflip (mflip m b) a := by
              rw [hpin_app w b bb hw m, hpin_app u a ba hu m] at hne
              by_cases hmb : m b = bb <;> by_cases hma : m a = ba
              · refine ⟨hma, hmb, ?_⟩
                by_contra hne_m; apply hne
                have h1 : mflip m b a = ba := by simp [mflip, hab, hma]
                have h2 : mflip m a b = bb := by simp [mflip, Ne.symm hab, hmb]
                simp [hmb, hma, hlin_u, hlin_w, hpin_app u a ba hu, hpin_app w b bb hw,
                  h1, h2, mflip_comm m hab, hne_m]
              · exfalso; apply hne
                have h1 : mflip m b a ≠ ba := by simpa [mflip, hab] using hma
                have hw0 : gammaApp F w 0 = 0 := by ext q; simp [gammaApp, hw]
                rw [if_pos hmb, if_neg hma, hlin_u, hpin_app u a ba hu, if_neg h1, hw0]; simp
              · exfalso; apply hne
                have h2 : mflip m a b ≠ bb := by simpa [mflip, Ne.symm hab] using hmb
                have hu0 : gammaApp F u 0 = 0 := by ext q; simp [gammaApp, hu]
                rw [if_neg hmb, if_pos hma, hlin_w, hpin_app w b bb hw, if_neg h2, hu0]; simp
              · exfalso; apply hne
                have hu0 : gammaApp F u 0 = 0 := by ext q; simp [gammaApp, hu]
                have hw0 : gammaApp F w 0 = 0 := by ext q; simp [gammaApp, hw]
                rw [if_neg hmb, if_neg hma, hu0, hw0]; simp
            rcases hmn with ⟨hma, hmb, hmn⟩
            have hag := hflip2 b a (Ne.symm hab) hmn
            refine Or.inr (Or.inr ⟨by rw [hag, Finset.card_pair (Ne.symm hab)],
              a, by simp [hag], b, by simp [hag], hab,
              hma ▸ hpin_eq u a ba hu, hmb ▸ hpin_eq w b bb hw⟩)
    rw [hrho_sbr, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hdiag_rp : ∀ (k : Fin 4) (x : Mask),
        (rhoPair F (vPin k true) (vPin k false)).mulVec (Pi.single x 1) =
          ((4⁻¹ : F) * (if x k = true then 1 else -1)) • Pi.single x 1 := by
      intro k x
      rw [hrp_val, hpin_app _ k false (v9Kind_vPin k true) x,
        hpin_app _ k true (v9Kind_vPin k false) x]
      have hlu : ∀ (c : F) (f : Spin16 F),
          gammaApp F (vPin k true) (c • f) = c • gammaApp F (vPin k true) f := fun c f => by
        ext q; simp only [gammaApp, v9Kind_vPin, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      have hlw : ∀ (c : F) (f : Spin16 F),
          gammaApp F (vPin k false) (c • f) = c • gammaApp F (vPin k false) f := fun c f => by
        ext q; simp only [gammaApp, v9Kind_vPin, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      have hsq : (msgn x k : F) * (msgn x k : F) = 1 := by exact_mod_cast msgn_sq x k
      cases hxk : x k
      · simp [hxk, hlw, hpin_app _ k true (v9Kind_vPin k false), mflip, mflip_self,
          msgn_mflip, smul_smul, hsq,
          (show gammaApp F (vPin k true) 0 = 0 by ext; simp [gammaApp, v9Kind_vPin])]
      · simp [hxk, hlu, hpin_app _ k false (v9Kind_vPin k true), mflip, mflip_self,
          msgn_mflip, smul_smul, hsq,
          (show gammaApp F (vPin k false) 0 = 0 by ext; simp [gammaApp, v9Kind_vPin])]
    have hshort_rp : ∀ (a : Fin 4) (b : Bool) (x : Mask),
        (rhoPair F 0 (dualV (vPin a b))).mulVec (Pi.single x 1) =
          if x a = b then (-(2⁻¹ : F) * (mpar x : F) * (msgn x a : F)) • Pi.single (mflip x a) 1
          else 0 := by
      intro a b x
      have horth : soForm F 0 (dualV (vPin a b)) = 0 := by
        have hnz : (0 : Fin 9) ≠ vPin a b := by
          fin_cases a <;> cases b <;> exact fun e => by cases e
        rw [soForm, Matrix.of_apply, dualV_invol, if_neg hnz]
      rw [rhoPair_eq_of_orth F horth, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        gamma_mulVec, gamma_mulVec, hpin_app _ a b (v9Kind_dual_vPin a b) x]
      by_cases hx : x a = b
      · rw [if_pos hx, if_pos hx]; ext q
        let sq : F := (Pi.single (mflip x a) (1 : F) : Spin16 F) q
        change (2⁻¹ : F) * ((mpar q : F) * ((msgn x a : F) * sq)) =
          -(2⁻¹ : F) * (mpar x : F) * (msgn x a : F) * sq
        by_cases hq : q = mflip x a
        · subst hq; rw [mpar_mflip, Int.cast_neg]; ring
        · have hsq0 : sq = 0 := Pi.single_eq_of_ne hq 1
          rw [hsq0]; ring
      · rw [if_neg hx, if_neg hx]; ext q
        change (2⁻¹ : F) * ((mpar q : F) * 0) = 0; ring
    have hlong_rp : ∀ (a b : Fin 4) (hab : a ≠ b) (ba bb : Bool) (x : Mask),
        (rhoPair F (dualV (vPin a ba)) (dualV (vPin b bb))).mulVec (Pi.single x 1) =
          if x a = ba ∧ x b = bb then
            ((2⁻¹ : F) * (if b < a then -1 else 1) * (msgn x a : F) * (msgn x b : F)) •
              Pi.single (mflip (mflip x b) a) 1
          else 0 := by
      intro a b hab ba bb x
      have horth : soForm F (dualV (vPin a ba)) (dualV (vPin b bb)) = 0 := by
        rw [soForm, Matrix.of_apply, dualV_invol, if_neg]
        intro he
        have : vPin a (!ba) = vPin b bb := by
          have hdv : dualV (vPin a ba) = vPin a (!ba) := by fin_cases a <;> cases ba <;> rfl
          exact hdv.symm.trans he
        exact hab (by
          have hv : (if (!ba) = true then a.1 + 1 else a.1 + 5) =
              (if bb = true then b.1 + 1 else b.1 + 5) := by
            have := congrArg Fin.val this
            cases ba <;> cases bb <;> simpa [vPin] using this
          cases ba <;> cases bb <;> simp at hv <;> exact Fin.ext (by omega))
      rw [rhoPair_eq_of_orth F horth, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        gamma_mulVec, gamma_mulVec, hpin_app _ b bb (v9Kind_dual_vPin b bb) x]
      by_cases hxb : x b = bb
      · rw [if_pos hxb]
        have hlu : ∀ (c : F) (f : Spin16 F),
            gammaApp F (dualV (vPin a ba)) (c • f) = c • gammaApp F (dualV (vPin a ba)) f := by
          intro c f; ext q; simp only [gammaApp, v9Kind_dual_vPin, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hlu, hpin_app _ a ba (v9Kind_dual_vPin a ba) (mflip x b)]
        have hfla : mflip x b a = x a := by simp [mflip, hab]
        rw [hfla]
        by_cases hxa : x a = ba
        · simp only [hxa, hxb, and_self, ↓reduceIte, msgn_mflip, smul_smul, Int.cast_mul]
          congr 1
          split_ifs <;> simp <;> ring
        · simp [hxa, hxb]
      · simp [hxb]; ext q; simp [gammaApp, v9Kind_dual_vPin]
    have hdsc_pin : ∀ (k : Fin 4) (b : Bool), dscale F (vPin k b) = 2 := by
      intro k b; fin_cases k <;> cases b <;> rfl
    have hdv_pin : ∀ (k : Fin 4) (b : Bool), dualV (vPin k b) = vPin k (!b) := by
      intro k b; fin_cases k <;> cases b <;> rfl
    have hvpin_inj : ∀ k₁ b₁ k₂ b₂, vPin k₁ b₁ = vPin k₂ b₂ ↔ k₁ = k₂ ∧ b₁ = b₂ := by
      intro k₁ b₁ k₂ b₂; fin_cases k₁ <;> fin_cases k₂ <;> cases b₁ <;> cases b₂ <;>
        simp [vPin]
    by_cases hc0 : (agreeSet m n).card = 0
    · rw [if_pos hc0]
      have hmn : mcomp n = m := by
        ext k
        have hk : k ∉ agreeSet m n := by
          rw [Finset.card_eq_zero.mp hc0]; exact Finset.notMem_empty k
        have := (hdiff k).mpr hk; exact this
      have hmjvn : mjv n = mjv m := by rw [← mjv_mcomp n, hmn]
      let pairs : Finset (Fin 9 × Fin 9) :=
        Finset.univ.biUnion fun k : Fin 4 =>
          {(vPin k true, vPin k false), (vPin k false, vPin k true)}
      have hcollapse : ∑ u : Fin 9, (∑ w : Fin 9,
          (dscale F u * dscale F w * ((mjv n : F) * rhoPair F u w (mcomp n) m)) •
            rhoPair F (dualV w) (dualV u)).mulVec (Pi.single p 1) =
          ∑ x ∈ pairs,
            (dscale F x.1 * dscale F x.2 * ((mjv n : F) * rhoPair F x.1 x.2 (mcomp n) m)) •
              (rhoPair F (dualV x.2) (dualV x.1)).mulVec (Pi.single p 1) := by
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
        rw [← Finset.sum_product']
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        by_cases hz : rhoPair F x.1 x.2 (mcomp n) m = 0
        · simp [hz]
        · rcases hsupp_rp x.1 x.2 hz with ⟨_, k, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exfalso; apply hnx; simp [pairs]; exact ⟨k, Or.inl (Prod.ext h.1 h.2)⟩
          · exfalso; apply hnx; simp [pairs]; exact ⟨k, Or.inr (Prod.ext h.1 h.2)⟩
          · omega
          · omega
      rw [hcollapse, Finset.sum_biUnion]
      · have hpair_ne : ∀ k : Fin 4,
            (vPin k true, vPin k false) ≠ (vPin k false, vPin k true) := fun k h => by
          have := (hvpin_inj k true k false).mp (congrArg Prod.fst h); simp at this
        have hsp : ∀ (k : Fin 4) (f : Fin 9 × Fin 9 → Spin16 F),
            ∑ x ∈ ({(vPin k true, vPin k false), (vPin k false, vPin k true)} : Finset _), f x =
              f (vPin k true, vPin k false) + f (vPin k false, vPin k true) :=
          fun k f => Finset.sum_pair (hpair_ne k)
        simp_rw [hsp]
        have hterm : ∀ k : Fin 4,
            (dscale F (vPin k true) * dscale F (vPin k false) *
              ((mjv n : F) * rhoPair F (vPin k true) (vPin k false) m m)) •
              (rhoPair F (dualV (vPin k false)) (dualV (vPin k true))).mulVec (Pi.single p 1) +
            (dscale F (vPin k false) * dscale F (vPin k true) *
              ((mjv n : F) * rhoPair F (vPin k false) (vPin k true) m m)) •
              (rhoPair F (dualV (vPin k true)) (dualV (vPin k false))).mulVec (Pi.single p 1) =
            ((2⁻¹ : F) * (mjv m : F) * (if m k = p k then (1 : F) else -1)) • Pi.single p 1 := by
          intro k
          have hswap_entry : rhoPair F (vPin k false) (vPin k true) m m =
              -rhoPair F (vPin k true) (vPin k false) m m := by
            rw [rhoPair_swap]; rfl
          have hmm : rhoPair F (vPin k true) (vPin k false) m m =
              (4⁻¹ : F) * (if m k = true then 1 else -1) := by
            rw [hrp_coeff, hdiag_rp]; simp
          simp only [hdsc_pin, hswap_entry, hmm, hdv_pin, Bool.not_false, Bool.not_true, hmjvn]
          rw [rhoPair_swap F (vPin k true) (vPin k false), Matrix.neg_mulVec, hdiag_rp]
          simp only [← neg_smul, smul_smul, ← add_smul]
          congr 1
          cases m k <;> cases p k <;> norm_num <;> ring
        simp only [hmn, hterm, ← Finset.sum_smul, smul_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact hne ((hvpin_inj k₁ true k₂ true).mp (congrArg Prod.fst h)).1
        · exact hne ((hvpin_inj k₁ true k₂ false).mp (congrArg Prod.fst h)).1
        · exact hne ((hvpin_inj k₁ false k₂ true).mp (congrArg Prod.fst h)).1
        · exact hne ((hvpin_inj k₁ false k₂ false).mp (congrArg Prod.fst h)).1
    · rw [if_neg hc0]
      by_cases hc1 : (agreeSet m n).card = 1
      · rw [dif_pos hc1]
        let a := (Finset.card_eq_one.mp hc1).choose
        have hag : agreeSet m n = {a} := (Finset.card_eq_one.mp hc1).choose_spec
        have hmn : mcomp n = mflip m a := by
          ext k
          have := hdiff k; rw [hag, Finset.mem_singleton] at this
          by_cases hk : k = a
          · rw [hk]; simp only [mflip, ↓reduceIte]; rw [← hk]
            have hne : mcomp n k ≠ m k := fun e => (this.mp e) hk
            cases h1 : m k <;> cases h2 : mcomp n k <;> rw [h1, h2] at hne <;>
              first | rfl | exact (hne rfl).elim
          · simp only [mflip, if_neg hk]; exact this.mpr hk
        let w₀ := dualV (vPin a (m a))
        have hw₀_ne : (0 : Fin 9) ≠ w₀ := by
          have : ∀ (k : Fin 4) (b : Bool), (0 : Fin 9) ≠ dualV (vPin k b) := fun k b => by
            fin_cases k <;> cases b <;> exact fun e => by cases e
          exact this a (m a)
        have hcollapse : ∑ u : Fin 9, (∑ w : Fin 9,
            (dscale F u * dscale F w * ((mjv n : F) * rhoPair F u w (mcomp n) m)) •
              rhoPair F (dualV w) (dualV u)).mulVec (Pi.single p 1) =
            ∑ x ∈ ({(0, w₀), (w₀, 0)} : Finset (Fin 9 × Fin 9)),
              (dscale F x.1 * dscale F x.2 * ((mjv n : F) * rhoPair F x.1 x.2 (mcomp n) m)) •
                (rhoPair F (dualV x.2) (dualV x.1)).mulVec (Pi.single p 1) := by
          simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
          rw [← Finset.sum_product']
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
          by_cases hz : rhoPair F x.1 x.2 (mcomp n) m = 0
          · rw [hz, mul_zero, mul_zero, zero_smul]
          · rcases hsupp_rp x.1 x.2 hz with ⟨h, _⟩ | ⟨_, a', ha', h | h⟩ | ⟨h, _⟩
            · omega
            · have : a' = a := Finset.mem_singleton.mp (hag ▸ ha')
              subst this; exact (hnx (by rw [show x = (0, w₀) from Prod.ext h.1 h.2]; simp)).elim
            · have : a' = a := Finset.mem_singleton.mp (hag ▸ ha')
              subst this; exact (hnx (by rw [show x = (w₀, 0) from Prod.ext h.1 h.2]; simp)).elim
            · omega
        rw [hcollapse, Finset.sum_pair (fun h => hw₀_ne (congrArg Prod.fst h))]
        have hsw : rhoPair F w₀ 0 (mcomp n) m = -rhoPair F 0 w₀ (mcomp n) m := by
          rw [rhoPair_swap]; rfl
        have hval : rhoPair F 0 w₀ (mcomp n) m =
            -(2⁻¹ : F) * (mpar m : F) * (msgn m a : F) := by
          rw [hrp_coeff, hshort_rp a (m a) m, if_pos rfl, hmn]; simp
        have hd0 : dscale F 0 = 1 := rfl
        have hdw : dscale F w₀ = 2 := by rw [dscale_dualV, hdsc_pin]
        have hdv_w : dualV w₀ = dualV (vPin a (!m a)) := by
          simp only [w₀, hdv_pin, Bool.not_not]
        have hdv0 : dualV 0 = 0 := rfl
        have hpar_mn : mpar (mcomp n) = -mpar m := by rw [hmn, mpar_mflip]
        simp only [hsw, hval, hd0, hdw, hdv0, hdv_w]
        rw [rhoPair_swap F 0 (dualV (vPin a (!m a))), Matrix.neg_mulVec,
          hshort_rp a (!m a) p, hpar_mn, Int.cast_neg]
        have hpcond : (p a = !m a) ↔ (p a ≠ m a) := by cases p a <;> cases m a <;> simp
        by_cases hp : p a ≠ m a
        · rw [if_pos (hpcond.mpr hp), if_pos hp]
          simp only [← neg_smul, smul_smul, ← add_smul]
          congr 1; ring
        · rw [if_neg (mt hpcond.mp hp), if_neg hp]; simp
      · rw [dif_neg hc1]
        by_cases hc2 : (agreeSet m n).card = 2
        · rw [dif_pos hc2]
          let a := (agreeSet m n).min' (Finset.card_pos.mp (by omega))
          let b := (agreeSet m n).max' (Finset.card_pos.mp (by omega))
          have ha_mem : a ∈ agreeSet m n := Finset.min'_mem _ _
          have hb_mem : b ∈ agreeSet m n := Finset.max'_mem _ _
          have hab_lt : a < b := by
            obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hc2
            have hax : a ≤ x := Finset.min'_le _ x (by simp [hset])
            have hay : a ≤ y := Finset.min'_le _ y (by simp [hset])
            have hxb : x ≤ b := Finset.le_max' _ x (by simp [hset])
            have hyb : y ≤ b := Finset.le_max' _ y (by simp [hset])
            rcases lt_or_gt_of_ne hxy with h | h <;> exact lt_of_le_of_lt (by assumption)
              (lt_of_lt_of_le h (by assumption))
          have hab : a ≠ b := hab_lt.ne
          have hag : agreeSet m n = {a, b} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc2, Finset.card_pair hab])).symm
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hmn : mcomp n = mflip (mflip m b) a := by
            ext k
            have := hdiff k; rw [hag] at this
            by_cases hka : k = a
            · rw [hka]; simp only [mflip, ↓reduceIte, if_neg hab]
              rw [← hka]
              have hne : mcomp n k ≠ m k := fun e => (this.mp e) (by simp [hka])
              cases h1 : m k <;> cases h2 : mcomp n k <;> rw [h1, h2] at hne <;>
                first | rfl | exact (hne rfl).elim
            · by_cases hkb : k = b
              · rw [hkb]; simp only [mflip, if_neg hab.symm, ↓reduceIte]; rw [← hkb]
                have hne : mcomp n k ≠ m k := fun e => (this.mp e) (by simp [hkb])
                cases h1 : m k <;> cases h2 : mcomp n k <;> rw [h1, h2] at hne <;>
                  first | rfl | exact (hne rfl).elim
              · simp only [mflip, if_neg hka, if_neg hkb]
                exact this.mpr (by simp [hka, hkb])
          let ua := dualV (vPin a (m a))
          let ub := dualV (vPin b (m b))
          have huab : ua ≠ ub := fun e => by
            have := congrArg dualV e
            simp only [ua, ub, dualV_invol] at this
            exact hab ((hvpin_inj _ _ _ _).mp this).1
          have hcollapse : ∑ u : Fin 9, (∑ w : Fin 9,
              (dscale F u * dscale F w * ((mjv n : F) * rhoPair F u w (mcomp n) m)) •
                rhoPair F (dualV w) (dualV u)).mulVec (Pi.single p 1) =
              ∑ x ∈ ({(ua, ub), (ub, ua)} : Finset (Fin 9 × Fin 9)),
                (dscale F x.1 * dscale F x.2 * ((mjv n : F) * rhoPair F x.1 x.2 (mcomp n) m)) •
                  (rhoPair F (dualV x.2) (dualV x.1)).mulVec (Pi.single p 1) := by
            simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
            rw [← Finset.sum_product']
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
            by_cases hz : rhoPair F x.1 x.2 (mcomp n) m = 0
            · rw [hz, mul_zero, mul_zero, zero_smul]
            · rcases hsupp_rp x.1 x.2 hz with ⟨h, _⟩ | ⟨h, _⟩ |
                ⟨_, a', ha', b', hb', hab', hx1, hx2⟩
              · omega
              · omega
              · rw [hag] at ha' hb'
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
                exfalso
                rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
                · exact hab' rfl
                · exact hnx (by rw [show x = (ua, ub) from Prod.ext hx1 hx2]; simp)
                · exact hnx (by rw [show x = (ub, ua) from Prod.ext hx1 hx2]; simp)
                · exact hab' rfl
          rw [hcollapse, Finset.sum_pair (fun h => huab (congrArg Prod.fst h))]
          have hsw : rhoPair F ub ua (mcomp n) m = -rhoPair F ua ub (mcomp n) m := by
            rw [rhoPair_swap]; rfl
          have hnba : ¬ b < a := not_lt.mpr hab_lt.le
          have hval : rhoPair F ua ub (mcomp n) m =
              (2⁻¹ : F) * (msgn m a : F) * (msgn m b : F) := by
            rw [hrp_coeff, hlong_rp a b hab (m a) (m b) m, if_pos ⟨rfl, rfl⟩, if_neg hnba, hmn]
            simp
          have hdua : dscale F ua = 2 := by rw [dscale_dualV, hdsc_pin]
          have hdub : dscale F ub = 2 := by rw [dscale_dualV, hdsc_pin]
          have hdva : dualV ua = dualV (vPin a (!m a)) := by
            simp [ua, hdv_pin]
          have hdvb : dualV ub = dualV (vPin b (!m b)) := by
            simp [ub, hdv_pin]
          simp only [hsw, hval, hdua, hdub, hdva, hdvb]
          rw [rhoPair_swap F (dualV (vPin a (!m a))) (dualV (vPin b (!m b))), Matrix.neg_mulVec,
            hlong_rp a b hab (!m a) (!m b) p]
          have hpcond : (p a = !m a ∧ p b = !m b) ↔ (p a ≠ m a ∧ p b ≠ m b) := by
            cases p a <;> cases m a <;> cases p b <;> cases m b <;> simp
          by_cases hp : p a ≠ m a ∧ p b ≠ m b
          · rw [if_pos (hpcond.mpr hp), if_neg hnba, if_pos hp, mflip_comm p hab.symm]
            simp only [← neg_smul, smul_smul, ← add_smul]
            congr 1; ring
          · rw [if_neg (mt hpcond.mp hp), if_neg hp]; simp
        · rw [dif_neg hc2, smul_eq_zero]; right
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Matrix.sum_mulVec]
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hz : rhoPair F u w (mcomp n) m = 0
          · rw [hz, mul_zero, mul_zero, zero_smul, Matrix.zero_mulVec]
          · rcases hsupp_rp u w hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  funext s
  conv_lhs => rw [show s = ∑ p : Mask, s p • Pi.single p 1 from by
    ext q; simp [Pi.single_apply]]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, hsingle p]

lemma jacobi_sign_factor (x y z w : Fin 4)
    (huniv : ({x, y, z, w} : Finset (Fin 4)) = Finset.univ) :
    (-1 : ℤ) ^ z.1 * (if z < x then -1 else 1) * (if z < y then -1 else 1) *
      (if w < z then -1 else 1) = 1 := by
  have hne : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
    have hc : ({x, y, z, w} : Finset (Fin 4)).card = 4 := by rw [huniv]; simp
    have h3le : ∀ a b c : Fin 4, ({a, b, c} : Finset (Fin 4)).card ≤ 3 := fun a b c =>
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have := h3le x z w
      rw [show ({x, x, z, w} : Finset (Fin 4)) = {x, z, w} by ext; simp] at hc; omega
    · rintro rfl; have := h3le x y w
      rw [show ({x, y, x, w} : Finset (Fin 4)) = {x, y, w} by ext; simp; try tauto] at hc; omega
    · rintro rfl; have := h3le x y z
      rw [show ({x, y, z, x} : Finset (Fin 4)) = {x, y, z} by ext; simp; try tauto] at hc; omega
    · rintro rfl; have := h3le x y w
      rw [show ({x, y, y, w} : Finset (Fin 4)) = {x, y, w} by ext; simp; try tauto] at hc; omega
    · rintro rfl; have := h3le x y z
      rw [show ({x, y, z, y} : Finset (Fin 4)) = {x, y, z} by ext; simp; try tauto] at hc; omega
    · rintro rfl; have := h3le x y z
      rw [show ({x, y, z, z} : Finset (Fin 4)) = {x, y, z} by ext; simp; try tauto] at hc; omega
  rcases hne with ⟨h1, h2, h3, h4, h5, _⟩
  have hlt_set : (Finset.univ.filter fun t : Fin 4 => t < z) =
      ({x, y, w} : Finset (Fin 4)).filter (· < z) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun htz => ?_, And.right⟩
    have : t ∈ ({x, y, z, w} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ t
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, htz⟩
    · exact ⟨Or.inr (Or.inl rfl), htz⟩
    · exact (lt_irrefl _ htz).elim
    · exact ⟨Or.inr (Or.inr rfl), htz⟩
  have hcz : (Finset.univ.filter fun t : Fin 4 => t < z).card = z.1 := by fin_cases z <;> rfl
  have hpow_z : (-1 : ℤ) ^ z.1 =
      (if x < z then -1 else 1) * (if y < z then -1 else 1) * (if w < z then -1 else 1) := by
    rw [← hcz, hlt_set, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases hx : x < z <;> by_cases hy : y < z <;> by_cases hw : w < z <;>
      simp [hx, hy, hw, h1, h3, h5]
  have hxz : (if x < z then (-1 : ℤ) else 1) * (if z < x then -1 else 1) = -1 := by
    rcases lt_or_gt_of_ne h2 with h | h <;> simp [h, not_lt.mpr h.le]
  have hyz : (if y < z then (-1 : ℤ) else 1) * (if z < y then -1 else 1) = -1 := by
    rcases lt_or_gt_of_ne h4 with h | h <;> simp [h, not_lt.mpr h.le]
  have hwz : (if w < z then (-1 : ℤ) else 1) * (if w < z then -1 else 1) = 1 := by
    split_ifs <;> norm_num
  rw [hpow_z]
  calc _ = ((if x < z then -1 else 1) * (if z < x then -1 else 1)) *
        ((if y < z then -1 else 1) * (if z < y then -1 else 1)) *
        ((if w < z then -1 else 1) * (if w < z then -1 else 1)) := by ring
    _ = 1 := by rw [hxz, hyz, hwz]; norm_num

lemma jacobi_sign_211 (m n p : Mask) (a b c d : Fin 4) (hab : a < b)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ)
    (hsum6 : a.1 + b.1 + c.1 + d.1 = 6)
    (hn : n = mflip (mflip m c) d) (hp : p = mflip (mflip (mflip m a) b) c) :
    let sgn1 : ℤ := -(mjv n * msgn m a * msgn m b * msgn p a * msgn p b)
    mjv p * mpar (mcomp p) * msgn n c * mpar m * msgn m c = -sgn1 ∧
    mjv m * mpar (mcomp m) * msgn p d * mpar n * msgn n d = -sgn1 := by
  intro sgn1
  have hpow : (-1 : ℤ) ^ a.1 * (-1 : ℤ) ^ b.1 = (-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ d.1 := by
    have h6 : (-1 : ℤ) ^ (a.1 + b.1 + c.1 + d.1) = 1 := by rw [hsum6]; norm_num
    calc (-1 : ℤ) ^ a.1 * (-1 : ℤ) ^ b.1
        = (-1 : ℤ) ^ a.1 * (-1 : ℤ) ^ b.1 *
            ((-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ c.1) *
            ((-1 : ℤ) ^ d.1 * (-1 : ℤ) ^ d.1) := by simp [neg_one_pow_sq]
      _ = (-1 : ℤ) ^ (a.1 + b.1 + c.1 + d.1) * ((-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ d.1) := by
          simp only [pow_add]; ring
      _ = _ := by rw [h6, one_mul]
  have hs1 : -sgn1 = -mjv m * (-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ d.1 *
      (if c < a then -1 else 1) * (if c < b then -1 else 1) := by
    dsimp only [sgn1]
    have h1' : mjv n = (-1 : ℤ) ^ d.1 * ((-1 : ℤ) ^ c.1 * mjv m) := by
      rw [hn, mjv_mflip, mjv_mflip]
    have h2' : msgn p a = (if c < a then -1 else 1) * msgn m a := by
      rw [hp, msgn_mflip, msgn_mflip, if_neg (not_lt.mpr hab.le), one_mul,
        msgn_mflip, if_neg (lt_irrefl a), one_mul]
    have h3' : msgn p b = -(if c < b then -1 else 1) * msgn m b := by
      rw [hp, msgn_mflip, msgn_mflip, if_neg (lt_irrefl b), one_mul,
        msgn_mflip, if_pos hab]; ring
    rw [h1', h2', h3']
    calc _ = -mjv m * (-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ d.1 *
          (if c < a then -1 else 1) * (if c < b then -1 else 1) *
          (msgn m a * msgn m a) * (msgn m b * msgn m b) := by ring
      _ = _ := by simp [msgn_sq]
  have hfc := jacobi_sign_factor a b c d huniv
  have hsq_dc : (if d < c then (-1 : ℤ) else 1) * (if d < c then -1 else 1) = 1 := by
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hs1]
    have h1' : mjv p = (-1 : ℤ) ^ c.1 * ((-1 : ℤ) ^ b.1 * ((-1 : ℤ) ^ a.1 * mjv m)) := by
      rw [hp, mjv_mflip, mjv_mflip, mjv_mflip]
    have h2' : mpar (mcomp p) = -mpar m := by
      rw [mpar_mcomp, hp, mpar_mflip, mpar_mflip, mpar_mflip]; ring
    have h3' : msgn n c = (if d < c then -1 else 1) * msgn m c := by
      rw [hn, msgn_mflip, msgn_mflip, if_neg (lt_irrefl c), one_mul]
    rw [h1', h2', h3']
    calc _ = -mjv m * ((-1 : ℤ) ^ a.1 * (-1 : ℤ) ^ b.1) * (-1 : ℤ) ^ c.1 *
          (if d < c then -1 else 1) * (mpar m * mpar m) * (msgn m c * msgn m c) := by ring
      _ = -mjv m * ((-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ c.1) * (-1 : ℤ) ^ d.1 *
          (if d < c then -1 else 1) * 1 := by rw [mpar_sq, msgn_sq, hpow]; ring
      _ = -mjv m * (-1 : ℤ) ^ d.1 * (if d < c then -1 else 1) *
          ((-1 : ℤ) ^ c.1 * (if c < a then -1 else 1) * (if c < b then -1 else 1) *
            (if d < c then -1 else 1)) := by rw [neg_one_pow_sq, hfc]; ring
      _ = -mjv m * (-1 : ℤ) ^ c.1 * (-1 : ℤ) ^ d.1 *
          (if c < a then -1 else 1) * (if c < b then -1 else 1) *
          ((if d < c then -1 else 1) * (if d < c then -1 else 1)) := by ring
      _ = _ := by rw [hsq_dc]; ring
  · rw [hs1]
    have h1' : mpar n = mpar m := by rw [hn, mpar_mflip, mpar_mflip, neg_neg]
    have h2' : msgn p d = (if c < d then -1 else 1) *
        ((if b < d then -1 else 1) * ((if a < d then -1 else 1) * msgn m d)) := by
      rw [hp, msgn_mflip, msgn_mflip, msgn_mflip]
    have h3' : msgn n d = (if c < d then -1 else 1) * msgn m d := by
      rw [hn, msgn_mflip, if_neg (lt_irrefl d), one_mul, msgn_mflip]
    rw [mpar_mcomp, h1', h2', h3']
    have hcd_flip : (if c < d then (-1 : ℤ) else 1) = -(if d < c then -1 else 1) := by
      rcases lt_or_gt_of_ne hcd with h | h <;> simp [h, not_lt.mpr h.le]
    have huniv' : ({a, b, d, c} : Finset (Fin 4)) = Finset.univ := by
      have hpair : ({d, c} : Finset (Fin 4)) = {c, d} := Finset.pair_comm d c
      simpa only [hpair] using huniv
    have hfd := jacobi_sign_factor a b d c huniv'
    have h1 : (if a < d then (-1 : ℤ) else 1) * (if b < d then -1 else 1) =
        (if d < a then -1 else 1) * (if d < b then -1 else 1) := by
      rcases lt_or_gt_of_ne had with h1 | h1 <;> rcases lt_or_gt_of_ne hbd with h2 | h2 <;>
        simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
    have hsq_da : (if d < a then (-1 : ℤ) else 1) * (if d < a then -1 else 1) = 1 := by
      split_ifs <;> norm_num
    have hsq_db : (if d < b then (-1 : ℤ) else 1) * (if d < b then -1 else 1) = 1 := by
      split_ifs <;> norm_num
    have hsq_cd : (if c < d then (-1 : ℤ) else 1) * (if c < d then -1 else 1) = 1 := by
      split_ifs <;> norm_num
    have hstep : ∀ (jm pm smd sa sb sc sda sdb sdc sca scb pc pd : ℤ),
        pm * pm = 1 → smd * smd = 1 → sa * sb = sda * sdb →
        sc * sc = 1 → pd * sda * sdb * sc = 1 →
        sda * sda = 1 → sdb * sdb = 1 → sc = -sdc →
        pc * sca * scb * sdc = 1 → sdc * sdc = 1 →
        jm * pm * (sc * (sb * (sa * smd))) * pm * (sc * smd) =
          -jm * pc * pd * sca * scb := by
      intro jm pm smd sa sb sc sda sdb sdc sca scb pc pd e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      calc jm * pm * (sc * (sb * (sa * smd))) * pm * (sc * smd)
          = jm * (pm * pm) * (smd * smd) * (sa * sb) * (sc * sc) := by ring
        _ = jm * (sda * sdb) * (pd * sda * sdb * sc) := by rw [e1, e2, e3, e4, e5]; ring
        _ = jm * pd * sc * (sda * sda) * (sdb * sdb) := by ring
        _ = -jm * pd * sdc * (pc * sca * scb * sdc) := by rw [e6, e7, e8, e9]; ring
        _ = -jm * pc * pd * sca * scb * (sdc * sdc) := by ring
        _ = -jm * pc * pd * sca * scb := by rw [e10]; ring
    exact hstep _ _ _ _ _ _ _ _ _ _ _ _ _ (mpar_sq m) (msgn_sq m d) h1 hsq_cd hfd
      hsq_da hsq_db hcd_flip hfc hsq_dc

lemma tri_sum_four (c₁ c₂ c₃ : ℕ) (h : c₁ + c₂ + c₃ = 4) :
    (c₁ = 4 ∧ c₂ = 0 ∧ c₃ = 0) ∨ (c₁ = 0 ∧ c₂ = 4 ∧ c₃ = 0) ∨
    (c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 4) ∨ (c₁ = 0 ∧ c₂ = 1 ∧ c₃ = 3) ∨
    (c₁ = 3 ∧ c₂ = 0 ∧ c₃ = 1) ∨ (c₁ = 1 ∧ c₂ = 3 ∧ c₃ = 0) ∨
    (c₁ = 0 ∧ c₂ = 3 ∧ c₃ = 1) ∨ (c₁ = 1 ∧ c₂ = 0 ∧ c₃ = 3) ∨
    (c₁ = 3 ∧ c₂ = 1 ∧ c₃ = 0) ∨ (c₁ = 0 ∧ c₂ = 2 ∧ c₃ = 2) ∨
    (c₁ = 2 ∧ c₂ = 0 ∧ c₃ = 2) ∨ (c₁ = 2 ∧ c₂ = 2 ∧ c₃ = 0) ∨
    (c₁ = 2 ∧ c₂ = 1 ∧ c₃ = 1) ∨ (c₁ = 1 ∧ c₂ = 2 ∧ c₃ = 1) ∨
    (c₁ = 1 ∧ c₂ = 1 ∧ c₃ = 2) := by
  match c₁, c₂, c₃ with
  | 4, 0, 0 => simp | 0, 4, 0 => simp | 0, 0, 4 => simp
  | 0, 1, 3 => simp | 3, 0, 1 => simp | 1, 3, 0 => simp
  | 0, 3, 1 => simp | 1, 0, 3 => simp | 3, 1, 0 => simp
  | 0, 2, 2 => simp | 2, 0, 2 => simp | 2, 2, 0 => simp
  | 2, 1, 1 => simp | 1, 2, 1 => simp | 1, 1, 2 => simp
  | c₁ + 5, _, _ => omega | _, c₂ + 5, _ => omega | _, _, c₃ + 5 => omega

lemma sbracket_jacobi_expand (F : Type) [Field F] [CharZero F] (a b c : Spin16 F) :
    (rhoMat F (sbracket F a b)).mulVec c =
      ∑ m : Mask, ∑ n : Mask, ∑ p : Mask,
        (a m * b n * c p) •
          (rhoMat F (sbracket F (Pi.single m 1) (Pi.single n 1))).mulVec (Pi.single p 1) := by
  have hdec : ∀ s : Spin16 F, s = ∑ m : Mask, s m • Pi.single m 1 := fun s => by
    ext q; simp [Pi.single_apply]
  have hsbr_sum1 : ∀ (S : Finset Mask) (f : Mask → Spin16 F) (t : Spin16 F),
      sbracket F (∑ m ∈ S, f m) t = ∑ m ∈ S, sbracket F (f m) t := fun S f t => by
    induction S using Finset.induction_on with
    | empty => simpa using sbracket_smul_left F 0 0 t
    | insert x S hx ih => rw [Finset.sum_insert hx, sbracket_add_left, ih, Finset.sum_insert hx]
  have hsbr_sum2 : ∀ (t : Spin16 F) (S : Finset Mask) (f : Mask → Spin16 F),
      sbracket F t (∑ m ∈ S, f m) = ∑ m ∈ S, sbracket F t (f m) := fun t S f => by
    induction S using Finset.induction_on with
    | empty => simpa using sbracket_smul_right F 0 t 0
    | insert x S hx ih => rw [Finset.sum_insert hx, sbracket_add_right, ih, Finset.sum_insert hx]
  have hrho_sum : ∀ (S : Finset Mask) (f : Mask → So9 F),
      rhoMat F (∑ m ∈ S, f m) = ∑ m ∈ S, rhoMat F (f m) := fun S f => by
    induction S using Finset.induction_on with
    | empty => simp [rhoMat]
    | insert x S hx ih => rw [Finset.sum_insert hx, rhoMat_add, ih, Finset.sum_insert hx]
  conv_lhs => rw [hdec a, hdec b, hdec c]
  rw [hsbr_sum1, hrho_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hsbr_sum2, hrho_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sbracket_smul_left, sbracket_smul_right, rhoMat_smul, rhoMat_smul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.mulVec_smul, smul_smul, smul_smul]

lemma sbracket_jacobi (F : Type) [Field F] [CharZero F] (s₁ s₂ s₃ : Spin16 F) :
    (rhoMat F (sbracket F s₁ s₂)).mulVec s₃ +
    (rhoMat F (sbracket F s₂ s₃)).mulVec s₁ +
    (rhoMat F (sbracket F s₃ s₁)).mulVec s₂ = 0 := by
  let term : Mask → Mask → Mask → Spin16 F := fun m n p =>
    (rhoMat F (sbracket F (Pi.single m 1) (Pi.single n 1))).mulVec (Pi.single p 1)
  have hswap : ∀ m n p : Mask, term n m p = -term m n p := fun m n p => by
    dsimp only [term]
    have hs : sbracket F (Pi.single n 1) (Pi.single m 1) =
        (-1 : F) • sbracket F (Pi.single m 1) (Pi.single n 1) :=
      (sbracket_swap F _ _).trans (neg_one_smul F _).symm
    change (rhoMat F (sbracket F (Pi.single n 1) (Pi.single m 1))).mulVec (Pi.single p 1) = _
    rw [hs, rhoMat_smul, Matrix.smul_mulVec, neg_one_smul]
  have hval : ∀ m n p : Mask, term m n p =
      if (agreeSet m n).card = 0 then
        ((4⁻¹ : F) * (mjv m : F) *
          (∑ k : Fin 4, if m k = p k then (1 : F) else -1)) • Pi.single p 1
      else if h1 : (agreeSet m n).card = 1 then
        let a := (Finset.card_eq_one.mp h1).choose
        if p a ≠ m a then
          ((2⁻¹ : F) * (mjv n : F) * (mpar (mcomp n) : F) * (msgn m a : F) *
            (mpar p : F) * (msgn p a : F)) • Pi.single (mflip p a) 1
        else 0
      else if h2 : (agreeSet m n).card = 2 then
        let a := (agreeSet m n).min' (Finset.card_pos.mp (by omega))
        let b := (agreeSet m n).max' (Finset.card_pos.mp (by omega))
        if p a ≠ m a ∧ p b ≠ m b then
          (-((mjv n : F) * (msgn m a : F) * (msgn m b : F) *
            (msgn p a : F) * (msgn p b : F))) • Pi.single (mflip (mflip p a) b) 1
        else 0
      else 0 := fun m n p => by
    have := congrFun (sbracket_basis_closed F m n) (Pi.single p 1)
    dsimp only [term]
    rw [this, Finset.sum_eq_single p]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ p)).elim
  let J3 : Mask → Mask → Mask → Spin16 F := fun m n p =>
    term m n p + term n p m + term p m n
  have hJ_cyc : ∀ m n p, J3 m n p = J3 n p m := fun m n p => by dsimp only [J3]; abel
  have hJ_swap : ∀ m n p, J3 n m p = -J3 m n p := fun m n p => by
    dsimp only [J3]; rw [hswap m n p, hswap p n m, hswap m p n]; abel
  have hcase_310 : ∀ m n p, (agreeSet m n).card = 0 → (agreeSet n p).card = 1 →
      (agreeSet p m).card = 3 → J3 m n p = 0 := by
    intro m n p h0 h1 h3
    let a := (Finset.card_eq_one.mp h1).choose
    have ha : agreeSet n p = {a} := (Finset.card_eq_one.mp h1).choose_spec
    have hn : n = mcomp m := by
      ext k
      have hk : m k ≠ n k := fun e =>
        Finset.notMem_empty k (Finset.card_eq_zero.mp h0 ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, e⟩)
      change n k = !m k
      cases hmk : m k <;> cases hnk : n k <;> rw [hmk, hnk] at hk
      · exact (hk rfl).elim
      · rfl
      · rfl
      · exact (hk rfl).elim
    have hp : p = mflip m a := by
      ext k
      have hk : ((!m k) = p k) ↔ k = a := by
        have hnk : n k = !m k := congrFun hn k
        have h1 : k ∈ agreeSet n p ↔ n k = p k := by
          unfold agreeSet; exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
        have h2 : k ∈ agreeSet n p ↔ k = a := by rw [ha]; exact Finset.mem_singleton
        rw [← hnk]; exact h1.symm.trans h2
      change p k = if k = a then !m k else m k
      by_cases hka : k = a
      · rw [if_pos hka]; exact (hk.mpr hka).symm
      · rw [if_neg hka]
        have hne : (!m k) ≠ p k := mt hk.mp hka
        cases hmk : m k <;> cases hpk : p k <;> rw [hmk, hpk] at hne <;>
          first | rfl | exact (hne rfl).elim
    have ht1 : term m n p = ((2⁻¹ : F) * (mjv m : F)) • Pi.single p 1 := by
      rw [hval, if_pos h0]; congr 1
      have hsum : (∑ k : Fin 4, if m k = p k then (1 : F) else -1) = 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hne : m a ≠ p a := by simp [hp, mflip]
        have heq : ∑ k ∈ Finset.univ.erase a, (if m k = p k then (1 : F) else -1) =
            ∑ _k ∈ Finset.univ.erase a, (1 : F) :=
          Finset.sum_congr rfl fun k hk => by simp [hp, mflip, (Finset.mem_erase.mp hk).1]
        rw [if_neg hne, heq]; simp [Finset.card_erase_of_mem]; norm_num
      rw [hsum]; ring
    have ht2 : term n p m = (-(2⁻¹ : F) * (mjv m : F)) • Pi.single p 1 := by
      rw [hval, if_neg (by omega), dif_pos h1]
      change (if m a ≠ n a then _ else 0) = _
      have hne : m a ≠ n a := by simp [hn, mcomp]
      rw [if_pos hne, ← hp]; congr 1
      have h1' : (mjv p : F) = ((-1 : ℤ) ^ a.1 : F) * (mjv m : F) := by
        rw [hp, mjv_mflip]; push_cast; rfl
      have h2' : (mpar (mcomp p) : F) = -(mpar m : F) := by
        rw [mpar_mcomp, hp, mpar_mflip]; push_cast; rfl
      have h3' : (msgn n a : F) = ((-1 : ℤ) ^ a.1 : F) * (msgn m a : F) := by
        rw [hn, msgn_mcomp]; push_cast; rfl
      have hsq1 : (-1 : F) ^ a.1 * (-1 : F) ^ a.1 = 1 := by
        have : (((-1 : ℤ) ^ a.1 : ℤ) : F) * (((-1 : ℤ) ^ a.1 : ℤ) : F) = 1 := by
          rw [← Int.cast_mul, neg_one_pow_sq, Int.cast_one]
        simpa using this
      have hsq2 : (mpar m : F) * (mpar m : F) = 1 := by exact_mod_cast mpar_sq m
      have hsq3 : (msgn m a : F) * (msgn m a : F) = 1 := by exact_mod_cast msgn_sq m a
      rw [h1', h2', h3']
      push_cast
      calc _ = -(2⁻¹ : F) * (mjv m : F) *
            ((-1 : F) ^ a.1 * (-1 : F) ^ a.1) *
            ((mpar m : F) * (mpar m : F)) * ((msgn m a : F) * (msgn m a : F)) := by ring
        _ = _ := by rw [hsq1, hsq2, hsq3]; ring
    have ht3 : term p m n = 0 := by
      rw [hval, if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    dsimp only [J3]; rw [ht1, ht2, ht3, ← add_smul, add_zero]
    have : (2⁻¹ : F) * (mjv m : F) + -(2⁻¹ : F) * (mjv m : F) = 0 := by ring
    rw [this, zero_smul]
  have hcase_220 : ∀ m n p, (agreeSet m n).card = 0 → (agreeSet n p).card = 2 →
      (agreeSet p m).card = 2 → J3 m n p = 0 := by
    intro m n p h0 h2a h2b
    have hn : n = mcomp m := by
      ext k
      have hk : m k ≠ n k := fun e =>
        Finset.notMem_empty k (Finset.card_eq_zero.mp h0 ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, e⟩)
      change n k = !m k
      cases hmk : m k <;> cases hnk : n k <;> rw [hmk, hnk] at hk <;>
        first | rfl | exact (hk rfl).elim
    have hlt_pair : ∀ s : Finset (Fin 4), (hs : s.card = 2) →
        let x := s.min' (Finset.card_pos.mp (by omega))
        let y := s.max' (Finset.card_pos.mp (by omega))
        x < y ∧ s = {x, y} := by
      intro s hs x y
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs
      have h1 : x ≤ u := Finset.min'_le _ u (by simp)
      have h2 : x ≤ v := Finset.min'_le _ v (by simp)
      have h3 : u ≤ y := Finset.le_max' _ u (by simp)
      have h4 : v ≤ y := Finset.le_max' _ v (by simp)
      have hxy : x < y := by rcases lt_or_gt_of_ne huv with h | h <;> omega
      refine ⟨hxy, (Finset.eq_of_subset_of_card_le ?_ (by rw [hs, Finset.card_pair hxy.ne])).symm⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact Finset.min'_mem _ _; exact Finset.max'_mem _ _
    obtain ⟨hab, hset_np⟩ := hlt_pair (agreeSet n p) h2a
    obtain ⟨hcd, hset_pm⟩ := hlt_pair (agreeSet p m) h2b
    set a := (agreeSet n p).min' (Finset.card_pos.mp (by omega))
    set b := (agreeSet n p).max' (Finset.card_pos.mp (by omega))
    set c := (agreeSet p m).min' (Finset.card_pos.mp (by omega))
    set d := (agreeSet p m).max' (Finset.card_pos.mp (by omega))
    have hp : p = mflip (mflip m a) b := by
      ext k
      have hk : ((!m k) = p k) ↔ (k = a ∨ k = b) := by
        have hnk : n k = !m k := congrFun hn k
        have h1 : k ∈ agreeSet n p ↔ n k = p k := by
          unfold agreeSet; exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
        have h2 : k ∈ agreeSet n p ↔ k = a ∨ k = b := by rw [hset_np]; simp
        rw [← hnk]; exact h1.symm.trans h2
      change p k = if k = b then !(if k = a then !m k else m k) else if k = a then !m k else m k
      by_cases hka : k = a
      · rw [if_neg (hka ▸ hab.ne), if_pos hka]; exact (hk.mpr (Or.inl hka)).symm
      · by_cases hkb : k = b
        · rw [if_pos hkb, if_neg hka]; exact (hk.mpr (Or.inr hkb)).symm
        · rw [if_neg hkb, if_neg hka]
          have hne : (!m k) ≠ p k := mt hk.mp (by tauto)
          cases h1 : m k <;> cases h2 : p k <;> rw [h1, h2] at hne <;>
            first | rfl | exact (hne rfl).elim
    have hpn : p = mflip (mflip n c) d := by
      ext k
      have hk : (p k = m k) ↔ (k = c ∨ k = d) := by
        have hm : k ∈ agreeSet p m ↔ k = c ∨ k = d := by rw [hset_pm]; simp
        simpa only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and] using hm
      have hnk : n k = !m k := congrFun hn k
      by_cases hkc : k = c
      · have hr : mflip (mflip n c) d k = m k := by
          unfold mflip; rw [if_neg (hkc ▸ hcd.ne), if_pos hkc, hnk, Bool.not_not]
        exact (hk.mpr (Or.inl hkc)).trans hr.symm
      · by_cases hkd : k = d
        · have hr : mflip (mflip n c) d k = m k := by
            unfold mflip; rw [if_pos hkd, if_neg hkc, hnk, Bool.not_not]
          exact (hk.mpr (Or.inr hkd)).trans hr.symm
        · have hr : mflip (mflip n c) d k = !m k := by
            unfold mflip; rw [if_neg hkd, if_neg hkc, hnk]
          have hne : p k ≠ m k := mt hk.mp (by tauto)
          rw [hr]; cases h1 : m k <;> cases h2 : p k <;> rw [h1, h2] at hne <;>
            first | rfl | exact (hne rfl).elim
    have ht1 : term m n p = 0 := by
      rw [hval, if_pos h0]
      have hsum : (∑ k : Fin 4, if m k = p k then (1 : F) else -1) = 0 := by
        have hpart : (∑ k : Fin 4, if m k = p k then (1 : F) else -1) =
            (∑ _k ∈ agreeSet p m, (1 : F)) + (∑ _k ∈ (Finset.univ \ agreeSet p m), (-1 : F)) := by
          conv_lhs => rw [show (Finset.univ : Finset (Fin 4)) =
            agreeSet p m ∪ (Finset.univ \ agreeSet p m) by simp]
          rw [Finset.sum_union Finset.disjoint_sdiff]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
            (Finset.sum_congr rfl fun k hk => ?_)
          · simp [(Finset.mem_filter.mp hk).2]
          · have hnk : k ∉ agreeSet p m := (Finset.mem_sdiff.mp hk).2
            have hne : m k ≠ p k := fun e => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, e.symm⟩)
            simp [hne]
        rw [hpart]; simp [Finset.card_sdiff, h2b]
      rw [hsum, mul_zero, zero_smul]
    have ht2 : term n p m = (-(mjv m : F)) • Pi.single p 1 := by
      rw [hval, if_neg (by omega), dif_neg (by omega), dif_pos h2a,
        if_pos ⟨by simp [hn, mcomp], by simp [hn, mcomp]⟩, ← hp]
      congr 1
      have hjvp : mjv p = (-1 : ℤ) ^ a.1 * ((-1 : ℤ) ^ b.1 * mjv m) := by
        rw [hp, mjv_mflip, mjv_mflip]; ring
      have hsna : msgn n a = (-1 : ℤ) ^ a.1 * msgn m a := by rw [hn, msgn_mcomp]
      have hsnb : msgn n b = (-1 : ℤ) ^ b.1 * msgn m b := by rw [hn, msgn_mcomp]
      have hprod : mjv p * msgn n a * msgn n b * msgn m a * msgn m b = mjv m := by
        rw [hjvp, hsna, hsnb]
        calc _ = mjv m * ((-1 : ℤ) ^ a.1 * (-1 : ℤ) ^ a.1) *
              ((-1 : ℤ) ^ b.1 * (-1 : ℤ) ^ b.1) *
              (msgn m a * msgn m a) * (msgn m b * msgn m b) := by ring
          _ = mjv m := by simp [neg_one_pow_sq, msgn_sq]
      exact congrArg Neg.neg (by exact_mod_cast hprod)
    have ht3 : term p m n = (mjv m : F) • Pi.single p 1 := by
      have hpc_ne : n c ≠ p c := by
        have h1 : p c = m c := (Finset.mem_filter.mp (by rw [hset_pm]; simp : c ∈ agreeSet p m)).2
        rw [h1, hn]; simp [mcomp]
      have hpd_ne : n d ≠ p d := by
        have h1 : p d = m d := (Finset.mem_filter.mp (by rw [hset_pm]; simp : d ∈ agreeSet p m)).2
        rw [h1, hn]; simp [mcomp]
      rw [hval, if_neg (by omega), dif_neg (by omega), dif_pos h2b]
      change (if n c ≠ p c ∧ n d ≠ p d then _ else 0) = _
      rw [if_pos ⟨hpc_ne, hpd_ne⟩, ← hpn]
      congr 1
      have hspc : msgn p c = msgn n c := by
        rw [hpn, msgn_mflip, if_neg (not_lt.mpr hcd.le), one_mul, msgn_mflip,
          if_neg (lt_irrefl c), one_mul]
      have hspd : msgn p d = -msgn n d := by
        rw [hpn, msgn_mflip, if_neg (lt_irrefl d), one_mul, msgn_mflip, if_pos hcd, neg_one_mul]
      have hprod : -(mjv m * msgn p c * msgn p d * msgn n c * msgn n d) = mjv m := by
        rw [hspc, hspd]
        calc _ = mjv m * (msgn n c * msgn n c) * (msgn n d * msgn n d) := by ring
          _ = mjv m := by simp [msgn_sq]
      exact_mod_cast hprod
    dsimp only [J3]; rw [ht1, zero_add, ht2, ht3, ← add_smul, neg_add_cancel, zero_smul]
  have hcase_211 : ∀ m n p, (agreeSet m n).card = 2 → (agreeSet n p).card = 1 →
      (agreeSet p m).card = 1 →
      (∀ k : Fin 4, ¬ (m k = n k ∧ n k = p k)) → J3 m n p = 0 := by
    intro m n p h2 h1a h1b hno3
    obtain ⟨u, v, huv, hset_mn⟩ := Finset.card_eq_two.mp h2
    set a := (agreeSet m n).min' (Finset.card_pos.mp (by omega))
    set b := (agreeSet m n).max' (Finset.card_pos.mp (by omega))
    have hab : a < b := by
      have : a ≤ u := Finset.min'_le _ u (by simp [hset_mn])
      have : a ≤ v := Finset.min'_le _ v (by simp [hset_mn])
      have : u ≤ b := Finset.le_max' _ u (by simp [hset_mn])
      have : v ≤ b := Finset.le_max' _ v (by simp [hset_mn])
      rcases lt_or_gt_of_ne huv with h | h <;> omega
    have hag_mn : agreeSet m n = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h2, Finset.card_pair hab.ne])).symm
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact Finset.min'_mem _ _; exact Finset.max'_mem _ _
    set c := (Finset.card_eq_one.mp h1a).choose
    have hag_np : agreeSet n p = {c} := (Finset.card_eq_one.mp h1a).choose_spec
    set d := (Finset.card_eq_one.mp h1b).choose
    have hag_pm : agreeSet p m = {d} := (Finset.card_eq_one.mp h1b).choose_spec
    have hmem_tri : ∀ k : Fin 4, k ∈ agreeSet m n ∨ k ∈ agreeSet n p ∨ k ∈ agreeSet p m := by
      intro k; simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases m k <;> cases n k <;> cases p k <;> simp
    have hdisj : a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d := by
      have hma : m a = n a := (Finset.mem_filter.mp (by rw [hag_mn]; simp : a ∈ agreeSet m n)).2
      have hmb : m b = n b := (Finset.mem_filter.mp (by rw [hag_mn]; simp : b ∈ agreeSet m n)).2
      have hnc : n c = p c := (Finset.mem_filter.mp (by rw [hag_np]; simp : c ∈ agreeSet n p)).2
      have hpd : p d = m d := (Finset.mem_filter.mp (by rw [hag_pm]; simp : d ∈ agreeSet p m)).2
      refine ⟨fun e => hno3 a ⟨hma, e ▸ hnc⟩, fun e => hno3 b ⟨hmb, e ▸ hnc⟩,
        fun e => hno3 a ⟨hma, (hma.symm.trans (e ▸ hpd).symm)⟩,
        fun e => hno3 b ⟨hmb, (hmb.symm.trans (e ▸ hpd).symm)⟩,
        fun e => hno3 c ⟨(e ▸ hpd).symm.trans hnc.symm, hnc⟩⟩
    rcases hdisj with ⟨hac, hbc, had, hbd, hcd⟩
    have hn : n = mflip (mflip m c) d := by
      ext k
      rcases hmem_tri k with hk | hk | hk
      · rw [hag_mn] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ((Finset.mem_filter.mp (by rw [hag_mn]; simp : a ∈ agreeSet m n)).2).symm.trans
            (by simp [mflip, hac, had])
        · exact ((Finset.mem_filter.mp (by rw [hag_mn]; simp : b ∈ agreeSet m n)).2).symm.trans
            (by simp [mflip, hbc, hbd])
      · rw [hag_np, Finset.mem_singleton] at hk; subst hk
        have hnc : n c = p c := (Finset.mem_filter.mp (by rw [hag_np]; simp : c ∈ agreeSet n p)).2
        have hmc : m c ≠ n c := fun e => hno3 c ⟨e, hnc⟩
        change n c = if c = d then !(if c = c then !m c else m c) else if c = c then !m c else m c
        rw [if_neg hcd, if_pos rfl]
        cases h1 : m c <;> cases h2 : n c <;> rw [h1, h2] at hmc <;> first | rfl | exact (hmc rfl).elim
      · rw [hag_pm, Finset.mem_singleton] at hk; subst hk
        have hpd : p d = m d := (Finset.mem_filter.mp (by rw [hag_pm]; simp : d ∈ agreeSet p m)).2
        have hmd : m d ≠ n d := fun e => hno3 d ⟨e, e.symm.trans hpd.symm⟩
        change n d = if d = d then !(if d = c then !m d else m d) else _
        rw [if_pos rfl, if_neg hcd.symm]
        cases h1 : m d <;> cases h2 : n d <;> rw [h1, h2] at hmd <;> first | rfl | exact (hmd rfl).elim
    have hp : p = mflip (mflip (mflip m a) b) c := by
      ext k
      rcases hmem_tri k with hk | hk | hk
      · rw [hag_mn] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · have hma : m a = n a := (Finset.mem_filter.mp (by rw [hag_mn]; simp : a ∈ agreeSet m n)).2
          have hpa : p a ≠ m a := fun e => hno3 a ⟨hma, hma.symm.trans e.symm⟩
          have hfl : mflip (mflip (mflip m a) b) c a = !m a := by
            unfold mflip; rw [if_neg hac, if_neg hab.ne, if_pos rfl]
          have hgoal : p a = !m a := by
            cases h1 : m a <;> cases h2 : p a <;> rw [h1, h2] at hpa <;> first | rfl | exact (hpa rfl).elim
          exact hgoal.trans hfl.symm
        · have hmb : m b = n b := (Finset.mem_filter.mp (by rw [hag_mn]; simp : b ∈ agreeSet m n)).2
          have hpb : p b ≠ m b := fun e => hno3 b ⟨hmb, hmb.symm.trans e.symm⟩
          have hfl : mflip (mflip (mflip m a) b) c b = !m b := by
            unfold mflip; rw [if_neg hbc, if_pos rfl, if_neg hab.ne']
          have hgoal : p b = !m b := by
            cases h1 : m b <;> cases h2 : p b <;> rw [h1, h2] at hpb <;> first | rfl | exact (hpb rfl).elim
          exact hgoal.trans hfl.symm
      · rw [hag_np, Finset.mem_singleton] at hk; subst hk
        have hnc : n c = p c := (Finset.mem_filter.mp (by rw [hag_np]; simp : c ∈ agreeSet n p)).2
        rw [← hnc, hn]; unfold mflip; rw [if_neg hcd, if_pos rfl, if_pos rfl, if_neg hbc.symm, if_neg hac.symm]
      · rw [hag_pm, Finset.mem_singleton] at hk; subst hk
        have hpd : p d = m d := (Finset.mem_filter.mp (by rw [hag_pm]; simp : d ∈ agreeSet p m)).2
        simp [hpd, mflip, hcd.symm, hbd.symm, had.symm]
    let q := mflip m c
    have hq1 : mflip (mflip p a) b = q := by
      ext k; simp only [q, hp, mflip]
      by_cases hka : k = a
      · subst hka; cases m a <;> simp [hab.ne, hac]
      · by_cases hkb : k = b
        · subst hkb; cases m b <;> simp [hka, hbc]
        · by_cases hkc : k = c
          · subst hkc; cases m c <;> simp [hka, hkb]
          · simp [hka, hkb, hkc]
    have hq2 : mflip n d = q := by
      ext k; simp only [q, hn, mflip]
      by_cases hkc : k = c <;> by_cases hkd : k = d <;> cases m k <;> simp [hkc, hkd]
    have hsum6 : a.1 + b.1 + c.1 + d.1 = 6 := by
      have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
        ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        rcases hmem_tri k with hk | hk | hk
        · rw [hag_mn] at hk; simp at hk; tauto
        · rw [hag_np] at hk; simp at hk; tauto
        · rw [hag_pm] at hk; simp at hk; tauto
      have : ∑ k ∈ ({a, b, c, d} : Finset (Fin 4)), k.1 = ∑ k : Fin 4, k.1 := by rw [huniv]
      rw [Finset.sum_insert (by simp [hab.ne, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton, Fin.sum_univ_four] at this
      simpa [add_assoc] using this
    let sgn1 : ℤ := -(mjv n * msgn m a * msgn m b * msgn p a * msgn p b)
    let sgn2 : ℤ := mjv p * mpar (mcomp p) * msgn n c * mpar m * msgn m c
    let sgn3 : ℤ := mjv m * mpar (mcomp m) * msgn p d * mpar n * msgn n d
    have ht1 : term m n p = (sgn1 : F) • Pi.single q 1 := by
      rw [hval, if_neg (by omega), dif_neg (by omega), dif_pos h2]
      change (if p a ≠ m a ∧ p b ≠ m b then _ else 0) = _
      rw [if_pos ⟨by simp [hp, mflip, hac, hab.ne], by simp [hp, mflip, hbc, hab.ne']⟩, hq1]
      push_cast [sgn1]; rfl
    have ht2 : term n p m = ((2⁻¹ : F) * (sgn2 : F)) • Pi.single q 1 := by
      rw [hval, if_neg (by omega), dif_pos h1a]
      change (if m c ≠ n c then _ else 0) = _
      rw [if_pos (by simp [hn, mflip, hcd])]
      congr 1; push_cast [sgn2]; ring
    have ht3 : term p m n = ((2⁻¹ : F) * (sgn3 : F)) • Pi.single q 1 := by
      rw [hval, if_neg (by omega), dif_pos h1b]
      change (if n d ≠ p d then _ else 0) = _
      rw [if_pos (by simp [hn, hp, mflip, hcd.symm, hbd.symm, had.symm]), hq2]
      congr 1; push_cast [sgn3]; ring
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      rcases hmem_tri k with hk | hk | hk
      · rw [hag_mn] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rw [hag_np, Finset.mem_singleton] at hk; exact Or.inr (Or.inr (Or.inl hk))
      · rw [hag_pm, Finset.mem_singleton] at hk; exact Or.inr (Or.inr (Or.inr hk))
    obtain ⟨heq12, heq13⟩ := jacobi_sign_211 m n p a b c d hab had hbd hcd huniv hsum6 hn hp
    change sgn2 = -sgn1 at heq12; change sgn3 = -sgn1 at heq13
    dsimp only [J3]; rw [ht1, ht2, ht3, heq12, heq13, ← add_smul, ← add_smul]
    have : (sgn1 : F) + (2⁻¹ : F) * ((-sgn1 : ℤ) : F) + (2⁻¹ : F) * ((-sgn1 : ℤ) : F) = 0 := by
      push_cast; ring
    rw [this, zero_smul]
  have hcase_400 : ∀ m n p, (agreeSet m n).card = 4 → (agreeSet n p).card = 0 →
      (agreeSet p m).card = 0 → J3 m n p = 0 := by
    intro m n p h4 _ _
    have hmn : m = n := by
      ext k
      have hset : agreeSet m n = Finset.univ := Finset.eq_univ_of_card _ (by simp [h4])
      have hk : k ∈ agreeSet m n := hset.symm ▸ Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    subst hmn
    have := hJ_swap m m p
    ext q
    have hq := congrFun this q
    simp only [Pi.neg_apply, Pi.zero_apply] at hq ⊢
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero (two_ne_zero' F)
      (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hq)
  have hJ_zero : ∀ m n p : Mask, J3 m n p = 0 := by
    intro m n p
    by_cases h3 : ∃ k : Fin 4, m k = n k ∧ n k = p k
    · rcases h3 with ⟨k, hmn, hnp⟩
      have hkill : ∀ x y z : Mask, x k = y k → y k = z k → term x y z = 0 := by
        intro x y z hxy hyz
        have hk : k ∈ agreeSet x y := by simp [agreeSet, hxy]
        have hcpos : 0 < (agreeSet x y).card := Finset.card_pos.mpr ⟨k, hk⟩
        rw [hval, if_neg (by omega)]
        by_cases h1 : (agreeSet x y).card = 1
        · rw [dif_pos h1]
          have hset1 : agreeSet x y = {(Finset.card_eq_one.mp h1).choose} :=
            (Finset.card_eq_one.mp h1).choose_spec
          have hkeq : (Finset.card_eq_one.mp h1).choose = k :=
            (Finset.mem_singleton.mp (by rwa [hset1] at hk)).symm
          change (if z (Finset.card_eq_one.mp h1).choose ≠
            x (Finset.card_eq_one.mp h1).choose then _ else 0) = 0
          rw [hkeq, if_neg (not_not.mpr (hxy.trans hyz).symm)]
        · rw [dif_neg h1]
          by_cases h2 : (agreeSet x y).card = 2
          · rw [dif_pos h2]
            set a := (agreeSet x y).min' (Finset.card_pos.mp (by omega))
            set b := (agreeSet x y).max' (Finset.card_pos.mp (by omega))
            obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp h2
            have hab : a < b := by
              have : a ≤ u := Finset.min'_le _ u (by simp [hset])
              have : a ≤ v := Finset.min'_le _ v (by simp [hset])
              have : u ≤ b := Finset.le_max' _ u (by simp [hset])
              have : v ≤ b := Finset.le_max' _ v (by simp [hset])
              rcases lt_or_gt_of_ne huv with h | h <;> omega
            have hag : agreeSet x y = {a, b} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h2, Finset.card_pair hab.ne])).symm
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl; exact Finset.min'_mem _ _; exact Finset.max'_mem _ _
            have hkab : k = a ∨ k = b := by simpa [hag] using hk
            rw [if_neg]; rintro ⟨hza, hzb⟩
            rcases hkab with rfl | rfl
            · exact hza (hxy.trans hyz).symm
            · exact hzb (hxy.trans hyz).symm
          · rw [dif_neg h2]
      dsimp only [J3]
      rw [hkill m n p hmn hnp, hkill n p m hnp (hmn.trans hnp).symm,
        hkill p m n (hmn.trans hnp).symm hmn, add_zero, add_zero]
    · push Not at h3
      have hno : ∀ k : Fin 4, ¬ (m k = n k ∧ n k = p k) := fun k ⟨a, b⟩ => h3 k a b
      have hsum4 : (agreeSet m n).card + (agreeSet n p).card + (agreeSet p m).card = 4 := by
        have hd1 : Disjoint (agreeSet m n) (agreeSet n p) := Finset.disjoint_left.mpr fun k a b =>
          hno k ⟨(Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2⟩
        have hd2 : Disjoint (agreeSet m n ∪ agreeSet n p) (agreeSet p m) := by
          rw [Finset.disjoint_left]; intro k hk hp'
          have hpm := (Finset.mem_filter.mp hp').2
          rcases Finset.mem_union.mp hk with h | h
          · have hmn := (Finset.mem_filter.mp h).2; exact hno k ⟨hmn, hmn.symm.trans hpm.symm⟩
          · have hnp := (Finset.mem_filter.mp h).2; exact hno k ⟨hpm.symm.trans hnp.symm, hnp⟩
        have huniv : agreeSet m n ∪ agreeSet n p ∪ agreeSet p m = Finset.univ := by
          ext k; simp only [Finset.mem_union, agreeSet, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          cases m k <;> cases n k <;> cases p k <;> simp
        have hc : (agreeSet m n ∪ agreeSet n p ∪ agreeSet p m).card = 4 := by rw [huniv]; simp
        rwa [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
      have hag_symm : ∀ x y : Mask, agreeSet x y = agreeSet y x := fun x y => by
        ext k; simp [agreeSet, eq_comm]
      have h310' : ∀ x y z, (agreeSet x y).card = 0 → (agreeSet y z).card = 3 →
          (agreeSet z x).card = 1 → J3 x y z = 0 := fun x y z a b c => by
        have := hcase_310 y x z (by rwa [hag_symm]) (by rwa [hag_symm]) (by rwa [hag_symm])
        rw [hJ_swap] at this; exact neg_eq_zero.mp this
      rcases tri_sum_four _ _ _ hsum4 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
          ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
          ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact hcase_400 m n p a b c
      · rw [hJ_cyc]; exact hcase_400 n p m b c a
      · rw [hJ_cyc, hJ_cyc]; exact hcase_400 p m n c a b
      · exact hcase_310 m n p a b c
      · rw [hJ_cyc]; exact hcase_310 n p m b c a
      · rw [hJ_cyc, hJ_cyc]; exact hcase_310 p m n c a b
      · exact h310' m n p a b c
      · rw [hJ_cyc]; exact h310' n p m b c a
      · rw [hJ_cyc, hJ_cyc]; exact h310' p m n c a b
      · exact hcase_220 m n p a b c
      · rw [hJ_cyc]; exact hcase_220 n p m b c a
      · rw [hJ_cyc, hJ_cyc]; exact hcase_220 p m n c a b
      · exact hcase_211 m n p a b c hno
      · rw [hJ_cyc]; exact hcase_211 n p m b c a fun k ⟨x, y⟩ => hno k ⟨(x.trans y).symm, x⟩
      · rw [hJ_cyc, hJ_cyc]; exact hcase_211 p m n c a b fun k ⟨x, y⟩ =>
          hno k ⟨y, (x.trans y).symm⟩
  have hmul1 : ∀ x y z : F, y * z * x = x * y * z := fun x y z =>
    (mul_comm (y * z) x).trans (mul_assoc x y z).symm
  have hmul2 : ∀ x y z : F, z * x * y = x * y * z := fun x y z =>
    (mul_assoc z x y).trans (mul_comm z (x * y))
  have h1 : (rhoMat F (sbracket F s₁ s₂)).mulVec s₃ =
      ∑ m : Mask, ∑ n : Mask, ∑ p : Mask, (s₁ m * s₂ n * s₃ p) • term m n p :=
    sbracket_jacobi_expand F s₁ s₂ s₃
  have hsum_rot1 : ∀ (f : Mask → Mask → Mask → Spin16 F),
      (∑ n : Mask, ∑ p : Mask, ∑ m : Mask, f m n p) =
        ∑ m : Mask, ∑ n : Mask, ∑ p : Mask, f m n p := fun f => by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hsum_rot2 : ∀ (f : Mask → Mask → Mask → Spin16 F),
      (∑ p : Mask, ∑ m : Mask, ∑ n : Mask, f m n p) =
        ∑ m : Mask, ∑ n : Mask, ∑ p : Mask, f m n p := fun f => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : (rhoMat F (sbracket F s₂ s₃)).mulVec s₁ =
      ∑ m : Mask, ∑ n : Mask, ∑ p : Mask, (s₁ m * s₂ n * s₃ p) • term n p m :=
    (sbracket_jacobi_expand F s₂ s₃ s₁).trans ((hsum_rot1 _).trans
      (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun p _ => congrArg (· • term n p m) (hmul1 _ _ _)))
  have h3 : (rhoMat F (sbracket F s₃ s₁)).mulVec s₂ =
      ∑ m : Mask, ∑ n : Mask, ∑ p : Mask, (s₁ m * s₂ n * s₃ p) • term p m n :=
    (sbracket_jacobi_expand F s₃ s₁ s₂).trans ((hsum_rot2 _).trans
      (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun p _ => congrArg (· • term p m n) (hmul2 _ _ _)))
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← smul_add, ← smul_add]
  change (s₁ m * s₂ n * s₃ p) • J3 m n p = 0
  rw [hJ_zero m n p, smul_zero]

abbrev F4 (F : Type) [Field F] := So9 F × Spin16 F

instance instLieRingF4 (F : Type) [Field F] [CharZero F] : LieRing (F4 F) where
  bracket x y :=
    (⟨x.1.1 * y.1.1 - y.1.1 * x.1.1, so9_comm_mem x.1.2 y.1.2⟩ + sbracket F x.2 y.2,
      (rhoMat F x.1).mulVec y.2 - (rhoMat F y.1).mulVec x.2)
  add_lie x y z := by
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp only [Prod.fst_add, Prod.snd_add, sbracket_add_left, AddMemClass.coe_add, add_mul,
        mul_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, rhoMat_add, Matrix.add_mulVec, Matrix.mulVec_add]
      abel
  lie_add x y z := by
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp only [Prod.fst_add, Prod.snd_add, sbracket_add_right, AddMemClass.coe_add, add_mul,
        mul_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, rhoMat_add, Matrix.add_mulVec, Matrix.mulVec_add]
      abel
  lie_self x := by
    refine Prod.ext ?_ (sub_self _)
    rw [sbracket_self, add_zero]; apply Subtype.ext; simp
  leibniz_lie x y z := by
    have hsbr_sub_l : ∀ a b c : Spin16 F,
        sbracket F (a - b) c = sbracket F a c - sbracket F b c := fun a b c => by
      rw [sub_eq_add_neg, sbracket_add_left, (neg_one_smul F b).symm,
        sbracket_smul_left, neg_one_smul F (sbracket F b c), ← sub_eq_add_neg]
    have hsbr_sub_r : ∀ c a b : Spin16 F,
        sbracket F c (a - b) = sbracket F c a - sbracket F c b := fun c a b => by
      rw [sub_eq_add_neg, sbracket_add_right, (neg_one_smul F b).symm,
        sbracket_smul_right, neg_one_smul F (sbracket F c b), ← sub_eq_add_neg]
    have hcoe_neg : ∀ A : So9 F, ((-A : So9 F) : Matrix (Fin 9) (Fin 9) F) = -A.1 :=
      fun _ => rfl
    refine Prod.ext ?_ ?_
    · have v1 : x.1.1 * (sbracket F y.2 z.2).1 - (sbracket F y.2 z.2).1 * x.1.1 =
          (sbracket F ((rhoMat F x.1).mulVec y.2) z.2).1 +
          (sbracket F y.2 ((rhoMat F x.1).mulVec z.2)).1 :=
        congrArg Subtype.val (sbracket_equivariant F x.1 y.2 z.2)
      have v2 : (sbracket F x.2 z.2).1 * y.1.1 - y.1.1 * (sbracket F x.2 z.2).1 =
          -((sbracket F ((rhoMat F y.1).mulVec x.2) z.2).1 +
            (sbracket F x.2 ((rhoMat F y.1).mulVec z.2)).1) := by
        have h : y.1.1 * (sbracket F x.2 z.2).1 - (sbracket F x.2 z.2).1 * y.1.1 =
            (sbracket F ((rhoMat F y.1).mulVec x.2) z.2).1 +
            (sbracket F x.2 ((rhoMat F y.1).mulVec z.2)).1 :=
          congrArg Subtype.val (sbracket_equivariant F y.1 x.2 z.2)
        rw [← h]; abel
      have v3 : (sbracket F x.2 y.2).1 * z.1.1 - z.1.1 * (sbracket F x.2 y.2).1 =
          -((sbracket F ((rhoMat F z.1).mulVec x.2) y.2).1 +
            (sbracket F x.2 ((rhoMat F z.1).mulVec y.2)).1) := by
        have h : z.1.1 * (sbracket F x.2 y.2).1 - (sbracket F x.2 y.2).1 * z.1.1 =
            (sbracket F ((rhoMat F z.1).mulVec x.2) y.2).1 +
            (sbracket F x.2 ((rhoMat F z.1).mulVec y.2)).1 :=
          congrArg Subtype.val (sbracket_equivariant F z.1 x.2 y.2)
        rw [← h]; abel
      apply Subtype.ext
      change (x.1.1 * ((y.1.1 * z.1.1 - z.1.1 * y.1.1) + (sbracket F y.2 z.2).1) -
          ((y.1.1 * z.1.1 - z.1.1 * y.1.1) + (sbracket F y.2 z.2).1) * x.1.1) +
          (sbracket F x.2 ((rhoMat F y.1).mulVec z.2 - (rhoMat F z.1).mulVec y.2)).1 =
        ((((x.1.1 * y.1.1 - y.1.1 * x.1.1) + (sbracket F x.2 y.2).1) * z.1.1 -
          z.1.1 * ((x.1.1 * y.1.1 - y.1.1 * x.1.1) + (sbracket F x.2 y.2).1)) +
          (sbracket F ((rhoMat F x.1).mulVec y.2 - (rhoMat F y.1).mulVec x.2) z.2).1) +
        ((y.1.1 * ((x.1.1 * z.1.1 - z.1.1 * x.1.1) + (sbracket F x.2 z.2).1) -
          ((x.1.1 * z.1.1 - z.1.1 * x.1.1) + (sbracket F x.2 z.2).1) * y.1.1) +
          (sbracket F y.2 ((rhoMat F x.1).mulVec z.2 - (rhoMat F z.1).mulVec x.2)).1)
      have hjacA : x.1.1 * (y.1.1 * z.1.1 - z.1.1 * y.1.1) -
          (y.1.1 * z.1.1 - z.1.1 * y.1.1) * x.1.1 =
          ((x.1.1 * y.1.1 - y.1.1 * x.1.1) * z.1.1 - z.1.1 * (x.1.1 * y.1.1 - y.1.1 * x.1.1)) +
          (y.1.1 * (x.1.1 * z.1.1 - z.1.1 * x.1.1) -
            (x.1.1 * z.1.1 - z.1.1 * x.1.1) * y.1.1) := by noncomm_ring
      have hsw_yz : (sbracket F y.2 ((rhoMat F z.1).mulVec x.2)).1 =
          -(sbracket F ((rhoMat F z.1).mulVec x.2) y.2).1 :=
        (congrArg Subtype.val (sbracket_swap F _ _)).trans (hcoe_neg _)
      rw [hsbr_sub_r, hsbr_sub_r, hsbr_sub_l]
      simp only [AddSubgroupClass.coe_sub, mul_add, add_mul, hsw_yz]
      calc _ = (x.1.1 * (y.1.1 * z.1.1 - z.1.1 * y.1.1) -
              (y.1.1 * z.1.1 - z.1.1 * y.1.1) * x.1.1) +
            (x.1.1 * (sbracket F y.2 z.2).1 - (sbracket F y.2 z.2).1 * x.1.1) +
            ((sbracket F x.2 ((rhoMat F y.1).mulVec z.2)).1 -
              (sbracket F x.2 ((rhoMat F z.1).mulVec y.2)).1) := by abel
        _ = (((x.1.1 * y.1.1 - y.1.1 * x.1.1) * z.1.1 -
              z.1.1 * (x.1.1 * y.1.1 - y.1.1 * x.1.1)) +
            ((sbracket F x.2 y.2).1 * z.1.1 - z.1.1 * (sbracket F x.2 y.2).1) +
            ((sbracket F ((rhoMat F x.1).mulVec y.2) z.2).1 -
              (sbracket F ((rhoMat F y.1).mulVec x.2) z.2).1)) +
            ((y.1.1 * (x.1.1 * z.1.1 - z.1.1 * x.1.1) -
              (x.1.1 * z.1.1 - z.1.1 * x.1.1) * y.1.1) -
            ((sbracket F x.2 z.2).1 * y.1.1 - y.1.1 * (sbracket F x.2 z.2).1) +
            ((sbracket F y.2 ((rhoMat F x.1).mulVec z.2)).1 -
              -(sbracket F ((rhoMat F z.1).mulVec x.2) y.2).1)) := by
            rw [hjacA, v1, v2, v3]; abel
        _ = _ := by abel
    · change (rhoMat F x.1).mulVec ((rhoMat F y.1).mulVec z.2 - (rhoMat F z.1).mulVec y.2) -
          (rhoMat F (⟨y.1.1 * z.1.1 - z.1.1 * y.1.1, so9_comm_mem y.1.2 z.1.2⟩ +
            sbracket F y.2 z.2)).mulVec x.2 =
        ((rhoMat F (⟨x.1.1 * y.1.1 - y.1.1 * x.1.1, so9_comm_mem x.1.2 y.1.2⟩ +
            sbracket F x.2 y.2)).mulVec z.2 -
          (rhoMat F z.1).mulVec ((rhoMat F x.1).mulVec y.2 - (rhoMat F y.1).mulVec x.2)) +
        ((rhoMat F y.1).mulVec ((rhoMat F x.1).mulVec z.2 - (rhoMat F z.1).mulVec x.2) -
          (rhoMat F (⟨x.1.1 * z.1.1 - z.1.1 * x.1.1, so9_comm_mem x.1.2 z.1.2⟩ +
            sbracket F x.2 z.2)).mulVec y.2)
      simp only [rhoMat_add, rhoMat_lie, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
      have hj := sbracket_jacobi F x.2 y.2 z.2
      have hsw1 : (rhoMat F (sbracket F x.2 z.2)).mulVec y.2 =
          -(rhoMat F (sbracket F z.2 x.2)).mulVec y.2 := by
        have hs : sbracket F x.2 z.2 = (-1 : F) • sbracket F z.2 x.2 :=
          (sbracket_swap F _ _).trans (neg_one_smul F _).symm
        rw [hs, rhoMat_smul, Matrix.smul_mulVec, neg_one_smul]
      have hsw2 : (rhoMat F (sbracket F y.2 z.2)).mulVec x.2 =
          -((rhoMat F (sbracket F x.2 y.2)).mulVec z.2 +
            (rhoMat F (sbracket F z.2 x.2)).mulVec y.2) := by
        exact eq_neg_of_add_eq_zero_left (by rw [← hj]; abel)
      rw [hsw1, hsw2]; abel

instance instLieAlgebraF4 (F : Type) [Field F] [CharZero F] : LieAlgebra F (F4 F) where
  lie_smul c x y := by
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp [Bracket.bracket, sbracket_smul_right, smul_sub]
    · simp [Bracket.bracket, rhoMat_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_sub]

abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev F4Root := (Fin 4 × Bool) ⊕ (Pair4 × Bool × Bool) ⊕ Mask
abbrev F4Idx := Fin 4 ⊕ F4Root

def bsgn (b : Bool) : ℚ := if b then 1 else -1

lemma bsgn_not (b : Bool) : bsgn (!b) = -bsgn b := by cases b <;> norm_num [bsgn]
lemma bsgn_sq (b : Bool) : bsgn b * bsgn b = 1 := by cases b <;> norm_num [bsgn]
lemma bsgn_ne_zero (b : Bool) : bsgn b ≠ 0 := by cases b <;> norm_num [bsgn]

def hF4 (F : Type) [Field F] [CharZero F] (k : Fin 4) : F4 F :=
  ((2 : F) • soGen F (vPin k true) (vPin k false), 0)

def rootF4 (F : Type) [Field F] [CharZero F] : F4Root → F4 F
  | .inl (i, b) => ((2 : F) • soGen F (vPin i b) 0, 0)
  | .inr (.inl (p, b₁, b₂)) => ((2 : F) • soGen F (vPin p.1.1 b₁) (vPin p.1.2 b₂), 0)
  | .inr (.inr m) => (0, Pi.single m 1)

def f4Vec (F : Type) [Field F] [CharZero F] : F4Idx → F4 F
  | .inl k => hF4 F k
  | .inr r => rootF4 F r

def rootWt : F4Root → Fin 4 → ℚ
  | .inl (i, b), k => if k = i then bsgn b else 0
  | .inr (.inl (p, b₁, b₂)), k =>
      if k = p.1.1 then bsgn b₁ else if k = p.1.2 then bsgn b₂ else 0
  | .inr (.inr m), k => (2⁻¹ : ℚ) * bsgn (m k)

def f4Wt : F4Idx → Fin 4 → ℚ
  | .inl _, _ => 0
  | .inr r, k => rootWt r k

def rootNeg : F4Root → F4Root
  | .inl (i, b) => .inl (i, !b)
  | .inr (.inl (p, b₁, b₂)) => .inr (.inl (p, !b₁, !b₂))
  | .inr (.inr m) => .inr (.inr (mcomp m))

lemma rootNeg_invol (r : F4Root) : rootNeg (rootNeg r) = r := by
  rcases r with ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
  · simp [rootNeg]
  · simp [rootNeg]
  · simp [rootNeg, mcomp_invol]

lemma rootWt_neg (r : F4Root) (k : Fin 4) : rootWt (rootNeg r) k = -rootWt r k := by
  rcases r with ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
  · by_cases h : k = i <;> simp [rootNeg, rootWt, h, bsgn_not]
  · by_cases h1 : k = p.1.1
    · simp [rootNeg, rootWt, h1, bsgn_not]
    · by_cases h2 : k = p.1.2
      · simp only [rootNeg, rootWt, if_neg h1, if_pos h2, bsgn_not]
      · simp only [rootNeg, rootWt, if_neg h1, if_neg h2, neg_zero]
  · simp [rootNeg, rootWt, mcomp, bsgn_not]

lemma rootWt_exists_ne_zero (r : F4Root) : ∃ k : Fin 4, rootWt r k ≠ 0 := by
  rcases r with ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
  · exact ⟨i, by simp only [rootWt, ↓reduceIte]; exact bsgn_ne_zero _⟩
  · exact ⟨p.1.1, by simp only [rootWt, ↓reduceIte]; exact bsgn_ne_zero _⟩
  · refine ⟨0, ?_⟩; cases hm0 : m 0 <;> (change (2⁻¹ : ℚ) * bsgn (m 0) ≠ 0; rw [hm0]; norm_num [bsgn])

lemma rootWt_injective : Function.Injective rootWt := by
  have hkind : ∀ r : F4Root, (∑ k : Fin 4, rootWt r k * rootWt r k) =
      match r with
      | .inl _ => 1
      | .inr (.inl _) => 2
      | .inr (.inr _) => 1 := by
    intro r
    rcases r with ⟨i, b⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩ | m
    · rw [Finset.sum_eq_single i]
      · simp [rootWt, bsgn_sq]
      · intro k _ hk; simp [rootWt, hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · have hne : i ≠ j := hij.ne
      simp only [rootWt]
      have hsq : ∀ k : Fin 4,
          (if k = i then bsgn b₁ else if k = j then bsgn b₂ else 0) *
            (if k = i then bsgn b₁ else if k = j then bsgn b₂ else 0) =
          (if k = i then (1 : ℚ) else 0) + (if k = j then 1 else 0) := fun k => by
        by_cases h1 : k = i <;> by_cases h2 : k = j
        · exact (hne (h1.symm.trans h2)).elim
        · subst h1; simp [hne, bsgn_sq]
        · subst h2; simp [h1, bsgn_sq]
        · simp [h1, h2]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      norm_num
    · have hsq : ∀ k : Fin 4, rootWt (.inr (.inr m)) k * rootWt (.inr (.inr m)) k = 4⁻¹ :=
        fun k => by simp only [rootWt]; cases m k <;> norm_num [bsgn]
      simp_rw [hsq]; norm_num
  have hbsgn_inj : Function.Injective bsgn := fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> norm_num [bsgn] at h <;> rfl
  intro r₁ r₂ h
  have hnorm : (∑ k : Fin 4, rootWt r₁ k * rootWt r₁ k) =
      ∑ k : Fin 4, rootWt r₂ k * rootWt r₂ k := by rw [h]
  rw [hkind r₁, hkind r₂] at hnorm
  rcases r₁ with ⟨i₁, b₁⟩ | ⟨⟨⟨i₁, j₁⟩, h₁⟩, b₁, c₁⟩ | m₁ <;>
    rcases r₂ with ⟨i₂, b₂⟩ | ⟨⟨⟨i₂, j₂⟩, h₂⟩, b₂, c₂⟩ | m₂
  · have hi : i₁ = i₂ := by
      by_contra hne
      have := congrFun h i₁; simp [rootWt, hne, bsgn_ne_zero] at this
    subst hi
    have hb := congrFun h i₁; simp only [rootWt, ↓reduceIte] at hb
    rw [hbsgn_inj hb]
  · norm_num at hnorm
  · exfalso
    have hk := congrFun h i₁
    simp only [rootWt, ↓reduceIte] at hk
    cases hb1 : b₁ <;> cases hm2 : m₂ i₁ <;> rw [hb1, hm2] at hk <;> norm_num [bsgn] at hk
  · norm_num at hnorm
  · have hmem : ∀ k : Fin 4, k = i₁ ∨ k = j₁ ↔ k = i₂ ∨ k = j₂ := fun k => by
      have hk := congrFun h k
      have hnz : ∀ (a b : Fin 4) (ba bb : Bool),
          (if k = a then bsgn ba else if k = b then bsgn bb else 0) ≠ 0 ↔ k = a ∨ k = b := by
        intro a b ba bb
        by_cases ha : k = a; · subst ha; simp [bsgn_ne_zero]
        · by_cases hb : k = b; · subst hb; simp [ha, bsgn_ne_zero]
          · simp [ha, hb]
      rw [← hnz i₁ j₁ b₁ c₁, ← hnz i₂ j₂ b₂ c₂]; exact iff_of_eq (congrArg (· ≠ 0) hk)
    have hi : i₁ = i₂ := by
      have h12 := (hmem i₁).mp (Or.inl rfl)
      have h21 := (hmem i₂).mpr (Or.inl rfl)
      rcases h12 with rfl | rfl
      · rfl
      · rcases h21 with rfl | rfl; · rfl
        exact (lt_asymm h₁ h₂).elim
    have hj : j₁ = j₂ := by
      have h12 := (hmem j₁).mp (Or.inr rfl)
      have h21 := (hmem j₂).mpr (Or.inr rfl)
      subst hi
      rcases h12 with rfl | rfl
      · exact (lt_irrefl _ h₁).elim
      · rfl
    subst hi; subst hj
    have hb := congrFun h i₁; simp only [rootWt, ↓reduceIte] at hb
    have hc := congrFun h j₁; simp only [rootWt, if_neg h₁.ne', ↓reduceIte] at hc
    rw [hbsgn_inj hb, hbsgn_inj hc]
  · norm_num at hnorm
  · exfalso
    have hk := congrFun h i₂
    simp only [rootWt, ↓reduceIte] at hk
    cases hb2 : b₂ <;> cases hm1 : m₁ i₂ <;> rw [hb2, hm1] at hk <;> norm_num [bsgn] at hk
  · norm_num at hnorm
  · congr 2; ext k
    have hk := congrFun h k
    simp only [rootWt] at hk
    exact hbsgn_inj (mul_left_cancel₀ (by norm_num) hk)

lemma vPin_inj {k₁ k₂ : Fin 4} {b₁ b₂ : Bool} (h : vPin k₁ b₁ = vPin k₂ b₂) :
    k₁ = k₂ ∧ b₁ = b₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> cases b₁ <;> cases b₂ <;> simp_all [vPin]

lemma vPin_ne_zero (k : Fin 4) (b : Bool) : vPin k b ≠ 0 := by
  fin_cases k <;> cases b <;> simp [vPin, Fin.ext_iff]

lemma dualV_vPin (k : Fin 4) (b : Bool) : dualV (vPin k b) = vPin k (!b) := by
  fin_cases k <;> cases b <;> rfl

lemma soForm_vPin (F : Type) [Field F] (k₁ k₂ : Fin 4) (b₁ b₂ : Bool) :
    soForm F (vPin k₁ b₁) (vPin k₂ b₂) = if k₁ = k₂ ∧ b₁ = !b₂ then (2⁻¹ : F) else 0 := by
  have h : soForm F (vPin k₁ b₁) (vPin k₂ b₂) =
      if (vPin k₁ b₁).1 = (dualV (vPin k₂ b₂)).1 then (dscale F (vPin k₂ b₂))⁻¹ else 0 := by
    simp [soForm, Fin.ext_iff]
  rw [h]; fin_cases k₁ <;> fin_cases k₂ <;> cases b₁ <;> cases b₂ <;>
    norm_num [vPin, dualV, dscale]

lemma soForm_vPin_zero (F : Type) [Field F] (k : Fin 4) (b : Bool) :
    soForm F (vPin k b) 0 = 0 := by
  rw [soForm, Matrix.of_apply, if_neg (by simpa [dualV] using vPin_ne_zero k b)]

lemma soForm_zero_vPin (F : Type) [Field F] (k : Fin 4) (b : Bool) :
    soForm F 0 (vPin k b) = 0 := by
  rw [soForm, Matrix.of_apply, if_neg (by rw [dualV_vPin]; exact (vPin_ne_zero k (!b)).symm)]

lemma soForm_zero_zero (F : Type) [Field F] : soForm F 0 0 = 1 := by
  simp [soForm, dualV, dscale]

def f4Coord (F : Type) [Field F] [CharZero F] : F4 F →ₗ[F] (F4Idx → F) where
  toFun x idx :=
    match idx with
    | .inl k => x.1.1 (vPin k true) (vPin k true)
    | .inr (.inl (i, b)) => (2⁻¹ : F) * x.1.1 (vPin i b) 0
    | .inr (.inr (.inl (p, b₁, b₂))) => x.1.1 (vPin p.1.1 b₁) (vPin p.1.2 (!b₂))
    | .inr (.inr (.inr m)) => x.2 m
  map_add' x y := by
    ext idx
    rcases idx with k | ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m <;> simp [mul_add]
  map_smul' c x := by
    ext idx
    rcases idx with k | ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m <;> simp [mul_left_comm]

lemma f4Coord_vec (F : Type) [Field F] [CharZero F] (idx idx' : F4Idx) :
    f4Coord F (f4Vec F idx) idx' = if idx = idx' then 1 else 0 := by
  have hvpeq : ∀ (k₁ k₂ : Fin 4) (b₁ b₂ : Bool),
      (vPin k₁ b₁ = vPin k₂ b₂) ↔ (k₁ = k₂ ∧ b₁ = b₂) := fun k₁ k₂ b₁ b₂ =>
    ⟨vPin_inj, fun ⟨a, b⟩ => by rw [a, b]⟩
  rcases idx with k | ⟨i, b⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩ | m <;>
    rcases idx' with k' | ⟨i', b'⟩ | ⟨⟨⟨i', j'⟩, hij'⟩, b₁', b₂'⟩ | m'
  · simp only [f4Coord, f4Vec, hF4, soGen, soGenMat, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvpeq,
      Bool.true_eq_false, and_false, ↓reduceIte, sub_zero, soForm_vPin, Bool.not_true,
      Sum.inl.injEq]
    by_cases hk : k' = k; · subst hk; norm_num
    · simp [hk, Ne.symm hk]
  · simp [f4Coord, f4Vec, hF4, soGen, soGenMat, soForm_vPin_zero]
  · simp only [f4Coord, f4Vec, hF4, soGen, soGenMat, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvpeq, soForm_vPin,
      reduceCtorEq, ↓reduceIte]
    have h1 : ¬ (i' = k ∧ b₁' = true ∧ k = j' ∧ false = !(!b₂')) := by
      rintro ⟨rfl, _, rfl, _⟩; exact lt_irrefl _ hij'
    have h2 : ¬ (i' = k ∧ b₁' = false ∧ k = j' ∧ true = !(!b₂')) := by
      rintro ⟨rfl, _, rfl, _⟩; exact lt_irrefl _ hij'
    by_cases a : i' = k <;> by_cases b : k = j' <;> cases b₁' <;> cases b₂' <;> simp_all
  · simp [f4Coord, f4Vec, hF4]
  · simp [f4Coord, f4Vec, rootF4, soGen, soGenMat, vPin_ne_zero, soForm_zero_vPin]
  · simp only [f4Coord, f4Vec, rootF4, soGen, soGenMat, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvpeq, vPin_ne_zero,
      ↓reduceIte, sub_zero, soForm_zero_zero, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    by_cases h : i' = i ∧ b' = b
    · rcases h with ⟨rfl, rfl⟩; norm_num
    · rw [if_neg h, if_neg (by tauto)]; ring
  · simp [f4Coord, f4Vec, rootF4, soGen, soGenMat, vPin_ne_zero, soForm_zero_vPin]
  · simp [f4Coord, f4Vec, rootF4]
  · simp only [f4Coord, f4Vec, rootF4, soGen, soGenMat, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvpeq, soForm_vPin,
      reduceCtorEq, ↓reduceIte]
    by_cases h1 : k' = i <;> by_cases h2 : k' = j <;>
      cases b₁ <;> cases b₂ <;> simp_all [hij.ne, hij.ne']
  · simp [f4Coord, f4Vec, rootF4, soGen, soGenMat, soForm_vPin_zero]
  · simp only [f4Coord, f4Vec, rootF4, soGen, soGenMat, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvpeq, soForm_vPin,
      Bool.not_not, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq]
    have hno2 : ¬ ((i' = j ∧ b₁' = b₂) ∧ (i = j' ∧ b₁ = b₂')) := by
      rintro ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩; exact lt_asymm hij hij'
    by_cases h1 : i' = i ∧ b₁' = b₁
    · rcases h1 with ⟨rfl, rfl⟩
      have h1' : ¬ (i' = j ∧ b₁' = b₂) := fun ⟨e, _⟩ => hij.ne e
      rw [if_pos ⟨rfl, rfl⟩, if_neg h1', sub_zero]
      by_cases h2 : j = j' ∧ b₂ = b₂'
      · rcases h2 with ⟨rfl, rfl⟩; norm_num
      · rw [if_neg h2, if_neg (by tauto), mul_zero]
    · rw [if_neg h1]
      have hne_rhs : ¬ ((i = i' ∧ j = j') ∧ b₁ = b₁' ∧ b₂ = b₂') := by tauto
      rw [if_neg hne_rhs]
      by_cases h2 : i' = j ∧ b₁' = b₂
      · rw [if_pos h2, if_neg (fun h3 => hno2 ⟨h2, h3⟩), zero_sub, neg_zero, mul_zero]
      · rw [if_neg h2, sub_zero, mul_zero]
  · simp [f4Coord, f4Vec, rootF4]
  · simp [f4Coord, f4Vec, rootF4]
  · simp [f4Coord, f4Vec, rootF4]
  · simp [f4Coord, f4Vec, rootF4]
  · simp [f4Coord, f4Vec, rootF4, Pi.single_apply, eq_comm]

lemma f4Coord_injective (F : Type) [Field F] [CharZero F] :
    Function.Injective (f4Coord F) := by
  have hinj0 : ∀ x : F4 F, f4Coord F x = 0 → x = 0 := by
    intro x hx
    have hs : x.2 = 0 := by
      ext m; exact congrFun hx (.inr (.inr (.inr m)))
    have hA : x.1 = 0 := by
      apply so9_eq_of_soForm_mul
      ext u w
      simp only [ZeroMemClass.coe_zero, mul_zero, Matrix.zero_apply]
      have hdiag : ∀ a : Fin 9, (soForm F * x.1.1) a a = 0 := fun a =>
        eq_zero_of_ne_zero_of_mul_left_eq_zero (two_ne_zero' F)
          (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr (so9_skew_entry x.1 a a))
      have hrow : ∀ a b : Fin 9, (soForm F * x.1.1) a b =
          (dscale F a)⁻¹ * x.1.1 (dualV a) b := fun a b => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (dualV a)]
        · simp [soForm, dualV_invol, dscale_dualV]
        · intro t _ ht
          have : a ≠ dualV t := fun e => ht (by simpa [dualV_invol] using congrArg dualV e.symm)
          simp [soForm, this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hpin_cases : ∀ a : Fin 9, a = 0 ∨ ∃ k b, a = vPin k b := fun a => by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr ⟨0, true, rfl⟩
        · exact Or.inr ⟨1, true, rfl⟩
        · exact Or.inr ⟨2, true, rfl⟩
        · exact Or.inr ⟨3, true, rfl⟩
        · exact Or.inr ⟨0, false, rfl⟩
        · exact Or.inr ⟨1, false, rfl⟩
        · exact Or.inr ⟨2, false, rfl⟩
        · exact Or.inr ⟨3, false, rfl⟩
      rcases hpin_cases u with rfl | ⟨k₁, b₁, rfl⟩ <;>
        rcases hpin_cases w with rfl | ⟨k₂, b₂, rfl⟩
      · exact hdiag 0
      · rw [so9_skew_entry, hrow, dualV_vPin]
        have hc : (2⁻¹ : F) * x.1.1 (vPin k₂ (!b₂)) 0 = 0 :=
          congrFun hx (.inr (.inl (k₂, !b₂)))
        have hx0 : x.1.1 (vPin k₂ (!b₂)) 0 = 0 :=
          (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (two_ne_zero' F))
        simp [hx0]
      · rw [hrow, dualV_vPin]
        have hc : (2⁻¹ : F) * x.1.1 (vPin k₁ (!b₁)) 0 = 0 :=
          congrFun hx (.inr (.inl (k₁, !b₁)))
        have hx0 : x.1.1 (vPin k₁ (!b₁)) 0 = 0 :=
          (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (two_ne_zero' F))
        simp [hx0]
      · by_cases hk : k₁ = k₂
        · subst hk
          cases b₁ <;> cases b₂
          · exact hdiag _
          · rw [hrow, dualV_vPin]
            have hc : x.1.1 (vPin k₁ true) (vPin k₁ true) = 0 := congrFun hx (.inl k₁)
            simp [hc]
          · rw [so9_skew_entry, hrow, dualV_vPin]
            have hc : x.1.1 (vPin k₁ true) (vPin k₁ true) = 0 := congrFun hx (.inl k₁)
            simp [hc]
          · exact hdiag _
        · rcases lt_or_gt_of_ne hk with hlt | hgt
          · rw [hrow, dualV_vPin]
            have hc : x.1.1 (vPin k₁ (!b₁)) (vPin k₂ (!(!b₂))) = 0 :=
              congrFun hx (.inr (.inr (.inl (⟨(k₁, k₂), hlt⟩, !b₁, !b₂))))
            simp only [Bool.not_not] at hc; simp [hc]
          · rw [so9_skew_entry, hrow, dualV_vPin]
            have hc : x.1.1 (vPin k₂ (!b₂)) (vPin k₁ (!(!b₁))) = 0 :=
              congrFun hx (.inr (.inr (.inl (⟨(k₂, k₁), hgt⟩, !b₂, !b₁))))
            simp only [Bool.not_not] at hc; simp [hc]
    exact Prod.ext hA hs
  intro x y hxy
  exact sub_eq_zero.mp (hinj0 (x - y) (by rw [map_sub, hxy, sub_self]))

noncomputable def f4Basis (F : Type) [Field F] [CharZero F] :
    Module.Basis F4Idx F (F4 F) :=
  Module.Basis.ofEquivFun
    { toFun := f4Coord F
      map_add' := (f4Coord F).map_add
      map_smul' := (f4Coord F).map_smul
      invFun := fun c => ∑ idx : F4Idx, c idx • f4Vec F idx
      left_inv := fun x => f4Coord_injective F (by
        ext idx'
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, f4Coord_vec,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single idx' (fun j _ hj => if_neg hj)
          (fun h => (h (Finset.mem_univ idx')).elim), if_pos rfl])
      right_inv := fun c => by
        ext idx'
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, f4Coord_vec,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single idx' (fun j _ hj => if_neg hj)
          (fun h => (h (Finset.mem_univ idx')).elim), if_pos rfl] }

lemma f4Basis_apply (F : Type) [Field F] [CharZero F] (idx : F4Idx) :
    f4Basis F idx = f4Vec F idx := by
  apply f4Coord_injective F; ext idx'
  change (f4Basis F).repr (f4Basis F idx) idx' = f4Coord F (f4Vec F idx) idx'
  simp [Module.Basis.repr_self, Finsupp.single_apply, f4Coord_vec]

lemma f4Basis_repr (F : Type) [Field F] [CharZero F] (x : F4 F) (idx : F4Idx) :
    (f4Basis F).repr x idx = f4Coord F x idx := rfl

lemma lie_hF4_vec (F : Type) [Field F] [CharZero F] (k : Fin 4) (idx : F4Idx) :
    ⁅hF4 F k, f4Vec F idx⁆ = (f4Wt idx k : F) • f4Vec F idx := by
  have hso : ∀ u w : Fin 9,
      ⁅hF4 F k, ((2 : F) • soGen F u w, (0 : Spin16 F))⁆ =
        ((4 : F) • (soForm F (vPin k false) u • soGen F (vPin k true) w -
          soForm F (vPin k true) u • soGen F (vPin k false) w -
          soForm F (vPin k false) w • soGen F (vPin k true) u +
          soForm F (vPin k true) w • soGen F (vPin k false) u), 0) := fun u w => by
    refine Prod.ext ?_ (by simp [Bracket.bracket, hF4])
    apply Subtype.ext
    change (2 • soGenMat F (vPin k true) (vPin k false)) * (2 • soGenMat F u w) -
      (2 • soGenMat F u w) * (2 • soGenMat F (vPin k true) (vPin k false)) +
      (sbracket F 0 0).1 = _
    rw [sbracket_self, ZeroMemClass.coe_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← smul_sub,
      show (2 : F) * 2 = 4 by norm_num, soGen_comm]
    rfl
  rcases idx with k' | ⟨i, b⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩ | m
  · simp only [f4Vec, f4Wt, Rat.cast_zero, zero_smul]
    change ⁅hF4 F k, ((2 : F) • soGen F (vPin k' true) (vPin k' false), (0 : Spin16 F))⁆ = 0
    rw [hso]
    simp only [soForm_vPin, Bool.not_false, Bool.not_true, and_true,
      Bool.false_eq_true, Bool.true_eq_false, and_false, ↓reduceIte, zero_smul, sub_zero]
    by_cases hk : k = k'
    · subst hk; rw [soGen_swap F (vPin k false) (vPin k true)]; simp
    · simp [hk]
  · simp only [f4Vec, rootF4, f4Wt, rootWt]
    rw [hso]
    simp only [soForm_vPin, soForm_vPin_zero, zero_smul, sub_zero]
    by_cases hk : k = i
    · subst hk
      cases b
      · refine Prod.ext ?_ (by simp); simp [bsgn, smul_smul]; norm_num
      · refine Prod.ext ?_ (by simp); simp [bsgn, smul_smul]; norm_num
    · simp [hk]
  · simp only [f4Vec, rootF4, f4Wt, rootWt]
    rw [hso]
    simp only [soForm_vPin]
    by_cases h1 : k = i
    · subst h1
      simp only [hij.ne, false_and, ↓reduceIte, zero_smul, sub_zero, true_and]
      cases b₁ <;> (refine Prod.ext ?_ (by simp); simp [bsgn, smul_smul]; norm_num)
    · simp only [h1, false_and, ↓reduceIte, zero_smul, zero_sub, sub_zero]
      by_cases h2 : k = j
      · subst h2
        simp only [true_and]
        cases b₂
        · refine Prod.ext ?_ (by simp)
          rw [soGen_swap F (vPin k false) (vPin i b₁)]
          simp only [Prod.smul_fst, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bsgn,
            Rat.cast_neg, Rat.cast_one, zero_smul, neg_zero, zero_add, smul_neg, smul_smul]
          norm_num
        · refine Prod.ext ?_ (by simp)
          rw [soGen_swap F (vPin k true) (vPin i b₁)]
          simp only [Prod.smul_fst, Bool.not_true, Bool.true_eq_false, ↓reduceIte, bsgn,
            Rat.cast_one, zero_smul, add_zero, smul_neg, smul_smul]
          norm_num
      · simp [h2]
  · simp only [f4Vec, rootF4, f4Wt, rootWt]
    refine Prod.ext ?_ ?_
    · have hs0 : sbracket F 0 (Pi.single m 1) = 0 := by
        simpa using sbracket_smul_left F 0 0 (Pi.single m 1)
      have hfst0 : ∀ (A : So9 F) (s : Spin16 F),
          (⁅(A, (0 : Spin16 F)), ((0 : So9 F), s)⁆ : F4 F).1.1 = 0 := fun A s => by
        have h0s : sbracket F 0 s = 0 := by simpa using sbracket_smul_left F 0 0 s
        change (A.1 * 0 - 0 * A.1) + (sbracket F 0 s).1 = 0
        rw [h0s]; simp
      exact Subtype.ext ((hfst0 _ _).trans (by change 0 = ((_ : F) • (0 : So9 F)).1; simp))
    · change (rhoMat F ((2 : F) • soGen F (vPin k true) (vPin k false))).mulVec (Pi.single m 1) -
        (rhoMat F 0).mulVec 0 = ((2⁻¹ * bsgn (m k) : ℚ) : F) • Pi.single m 1
      push_cast
      rw [Matrix.mulVec_zero, sub_zero, rhoMat_smul, rhoMat_soGen, Matrix.smul_mulVec,
        rhoPair, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, gamma_mulVec, gamma_mulVec, gamma_mulVec, gamma_mulVec]
      ext q
      simp only [gammaApp, v9Kind_vPin, Bool.not_true, Bool.not_false, Pi.smul_apply,
        Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      have hfl : ∀ x : Mask, mflip x k = m ↔ x = mflip m k := fun x =>
        ⟨fun e => e ▸ (mflip_self x k).symm, fun e => e ▸ mflip_self m k⟩
      by_cases hq : q = m
      · subst hq
        have hsq : (msgn q k : F) * (msgn q k : F) = 1 := by exact_mod_cast msgn_sq q k
        cases hqk : q k
        · simp only [hqk, mflip, ↓reduceIte, Bool.false_eq_true,
            mflip_self, msgn_mflip, if_neg (lt_irrefl k), one_mul, bsgn, mul_one, zero_sub]
          push_cast
          calc (2 : F) * (4⁻¹ * -((msgn q k : F) * (msgn q k : F)))
              = -(2⁻¹ : F) * ((msgn q k : F) * (msgn q k : F)) := by ring
            _ = _ := by rw [hsq]; ring
        · simp only [hqk, mflip, ↓reduceIte, Bool.true_eq_false,
            mflip_self, msgn_mflip, if_neg (lt_irrefl k), one_mul, bsgn, mul_one, sub_zero]
          push_cast
          calc (2 : F) * (4⁻¹ * ((msgn q k : F) * (msgn q k : F)))
              = (2⁻¹ : F) * ((msgn q k : F) * (msgn q k : F)) := by ring
            _ = _ := by rw [hsq]
      · have hne_fl : mflip (mflip q k) k ≠ m := by rwa [mflip_self]
        cases hqk : q k <;> simp [hq, hqk, mflip, hne_fl]

def oppScale : F4Root → ℚ
  | .inl _ => -2
  | .inr (.inl _) => -1
  | .inr (.inr m) => (mjv m : ℚ)

lemma oppScale_ne_zero (r : F4Root) : oppScale r ≠ 0 := by
  rcases r with _ | _ | m
  · norm_num [oppScale]
  · norm_num [oppScale]
  · simp only [oppScale, ne_eq, Int.cast_eq_zero]
    intro hz; have := mjv_sq m; rw [hz, mul_zero] at this; omega

lemma lie_root_neg (F : Type) [Field F] [CharZero F] (r : F4Root) :
    ⁅rootF4 F r, rootF4 F (rootNeg r)⁆ =
      ∑ k : Fin 4, ((oppScale r * rootWt r k : ℚ) : F) • hF4 F k := by
  have hso : ∀ u₁ w₁ u₂ w₂ : Fin 9,
      ⁅((2 : F) • soGen F u₁ w₁, (0 : Spin16 F)),
        ((2 : F) • soGen F u₂ w₂, (0 : Spin16 F))⁆ =
      ((4 : F) • (soForm F w₁ u₂ • soGen F u₁ w₂ - soForm F u₁ u₂ • soGen F w₁ w₂ -
        soForm F w₁ w₂ • soGen F u₁ u₂ + soForm F u₁ w₂ • soGen F w₁ u₂), 0) :=
    fun u₁ w₁ u₂ w₂ => by
      refine Prod.ext ?_ (by simp [Bracket.bracket])
      apply Subtype.ext
      change (2 • soGenMat F u₁ w₁) * (2 • soGenMat F u₂ w₂) -
        (2 • soGenMat F u₂ w₂) * (2 • soGenMat F u₁ w₁) + (sbracket F 0 0).1 = _
      rw [sbracket_self, ZeroMemClass.coe_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← smul_sub,
        show (2 : F) * 2 = 4 by norm_num, soGen_comm]
      rfl
  rcases r with ⟨i, b⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩ | m
  · rw [Finset.sum_eq_single i]
    · simp only [rootF4, rootNeg, oppScale, rootWt, ↓reduceIte, hso, soForm_zero_vPin,
        soForm_vPin_zero, soForm_zero_zero, soForm_vPin, Bool.not_not, and_self,
        show soGen F (0 : Fin 9) 0 = 0 by apply Subtype.ext; ext; simp [soGen, soGenMat],
        smul_zero, zero_smul, sub_zero, add_zero, zero_sub, hF4]
      cases b
      · rw [soGen_swap F (vPin i false) (vPin i true)]
        refine Prod.ext (Subtype.ext (Matrix.ext fun a c => ?_)) (by simp)
        simp only [Prod.smul_fst, SetLike.val_smul, NegMemClass.coe_neg, Matrix.smul_apply,
          Matrix.neg_apply, smul_eq_mul, bsgn]; norm_num; ring
      · refine Prod.ext (Subtype.ext (Matrix.ext fun a c => ?_)) (by simp)
        simp only [Prod.smul_fst, SetLike.val_smul, NegMemClass.coe_neg, Matrix.smul_apply,
          Matrix.neg_apply, smul_eq_mul, bsgn]; norm_num; ring
    · intro k _ hk; simp [rootWt, hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · have hsum_ij : ∑ k : Fin 4, ((oppScale (.inr (.inl (⟨(i, j), hij⟩, b₁, b₂))) *
        rootWt (.inr (.inl (⟨(i, j), hij⟩, b₁, b₂))) k : ℚ) : F) • hF4 F k =
        (-(bsgn b₁ : F)) • hF4 F i + (-(bsgn b₂ : F)) • hF4 F j := by
      rw [← Finset.sum_subset (show ({i, j} : Finset (Fin 4)) ⊆ Finset.univ from
        Finset.subset_univ _), Finset.sum_pair hij.ne]
      · simp [oppScale, rootWt, hij.ne']
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [rootWt, hk.1, hk.2]
    rw [hsum_ij]
    simp only [rootF4, rootNeg, hso, soForm_vPin, hij.ne, hij.ne', Bool.not_not, and_self,
      false_and, ↓reduceIte, zero_smul, zero_sub, add_zero, hF4]
    cases b₁ <;> cases b₂ <;>
      (refine Prod.ext ?_ (by simp)
       rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
       simp only [soGen_swap F (vPin i false) (vPin i true),
         soGen_swap F (vPin j false) (vPin j true), bsgn, Rat.cast_one,
         Bool.not_true, Bool.not_false, ↓reduceIte, smul_sub, smul_neg, neg_neg, smul_smul]
       norm_num; abel)
  · simp only [rootF4, rootNeg, oppScale, rootWt]
    have hfst : sbracket F (Pi.single m 1) (Pi.single (mcomp m) 1) =
        ∑ k : Fin 4, (((mjv m : ℚ) * (2⁻¹ * bsgn (m k)) : ℚ) : F) •
          ((2 : F) • soGen F (vPin k true) (vPin k false)) := by
      have hrho_inj : ∀ A : So9 F,
          (∀ p : Mask, (rhoMat F A).mulVec (Pi.single p 1) = 0) → A = 0 := by
        intro A hA
        have htr0 : ∀ u w : Fin 9, (rhoPair F u w * rhoMat F A).trace = 0 := fun u w => by
          have h0 : rhoMat F A = 0 := by
            ext q p; simpa using congrFun (hA p) q
          simp [h0]
        have h4 : ∀ u w : Fin 9, (soForm F * A.1) w u = 0 := fun u w => by
          have hcomm : ∀ s : Spin16 F,
              ((rhoMat F ⟨(soGen F u w).1 * A.1 - A.1 * (soGen F u w).1,
                so9_comm_mem (soGen F u w).2 A.2⟩)).mulVec s = 0 := fun s => by
            have h0 : rhoMat F A = 0 := by ext q p; simpa using congrFun (hA p) q
            rw [rhoMat_lie, h0]; simp
          exact (htr0 u w ▸ rfl : (0 : F) = 0) ▸ by
            have h0 : rhoMat F A = 0 := by ext q p; simpa using congrFun (hA p) q
            have : ∀ B : So9 F, (soForm F * B.1) w u =
                (4⁻¹ : F) * (rhoPair F u w * rhoMat F B).trace := fun B => by
              have hrp_tr : ∀ a b x y : Fin 9, (rhoPair F a b * rhoPair F x y).trace =
                  4 * (soForm F b x * soForm F a y - soForm F a x * soForm F b y) := by
                intro a b x y
                have htr_gam : ∀ c d : Fin 9, (gamma F c * gamma F d).trace =
                    16 * soForm F c d := fun c d => by
                  have := congrArg Matrix.trace (gamma_clifford F c d)
                  rw [Matrix.trace_add, Matrix.trace_mul_comm (gamma F d), Matrix.trace_smul,
                    Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
                  simp only [smul_eq_mul] at this
                  have h2 : (2 : F) * (gamma F c * gamma F d).trace = 2 * (16 * soForm F c d) := by
                    calc (2 : F) * (gamma F c * gamma F d).trace
                        = (gamma F c * gamma F d).trace + (gamma F c * gamma F d).trace :=
                          two_mul _
                      _ = 2 * soForm F c d * ((2 ^ 4 : ℕ) : F) := this
                      _ = 2 * (16 * soForm F c d) := by norm_num; ring
                  exact mul_left_cancel₀ (two_ne_zero' F) h2
                have htr_rp : ∀ c d : Fin 9, (rhoPair F c d).trace = 0 := fun c d => by
                  simp [rhoPair, Matrix.trace_mul_comm (gamma F d)]
                have hprod : rhoPair F a b * (gamma F x * gamma F y) =
                    (rhoPair F a b * gamma F x - gamma F x * rhoPair F a b) * gamma F y +
                    gamma F x * (rhoPair F a b * gamma F y) := by noncomm_ring
                have htr1 : (rhoPair F a b * (gamma F x * gamma F y)).trace =
                    8 * (soForm F b x * soForm F a y - soForm F a x * soForm F b y) := by
                  have hcyc : (gamma F x * (rhoPair F a b * gamma F y)).trace =
                      ((gamma F y * gamma F x) * rhoPair F a b).trace := by
                    calc (gamma F x * (rhoPair F a b * gamma F y)).trace
                        = ((rhoPair F a b * gamma F y) * gamma F x).trace :=
                          Matrix.trace_mul_comm _ _
                      _ = (rhoPair F a b * (gamma F y * gamma F x)).trace := by
                          rw [Matrix.mul_assoc]
                      _ = ((gamma F y * gamma F x) * rhoPair F a b).trace :=
                          Matrix.trace_mul_comm _ _
                  have hswap_xy : gamma F y * gamma F x =
                      (2 * soForm F x y) • 1 - gamma F x * gamma F y :=
                    eq_sub_of_add_eq' (gamma_clifford F x y)
                  have ht_tail : (gamma F x * (rhoPair F a b * gamma F y)).trace =
                      -(rhoPair F a b * (gamma F x * gamma F y)).trace := by
                    rw [hcyc, hswap_xy, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub,
                      Matrix.trace_smul, htr_rp, smul_zero, zero_sub,
                      Matrix.trace_mul_comm (gamma F x * gamma F y)]
                  have ht_head : ((rhoPair F a b * gamma F x - gamma F x * rhoPair F a b) *
                      gamma F y).trace =
                      16 * (soForm F b x * soForm F a y - soForm F a x * soForm F b y) := by
                    rw [rhoPair_comm_gamma, sub_mul, smul_mul_assoc, smul_mul_assoc,
                      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr_gam, htr_gam,
                      smul_eq_mul, smul_eq_mul]; ring
                  have h := congrArg Matrix.trace hprod
                  rw [Matrix.trace_add, ht_head, ht_tail] at h
                  refine mul_left_cancel₀ (two_ne_zero' F) ?_
                  calc (2 : F) * (rhoPair F a b * (gamma F x * gamma F y)).trace
                      = (rhoPair F a b * (gamma F x * gamma F y)).trace +
                          (rhoPair F a b * (gamma F x * gamma F y)).trace := two_mul _
                    _ = 16 * (soForm F b x * soForm F a y - soForm F a x * soForm F b y) := by
                        conv_lhs => arg 1; rw [h]
                        ring
                    _ = 2 * (8 * (soForm F b x * soForm F a y - soForm F a x * soForm F b y)) := by
                        ring
                have htr2 : (rhoPair F a b * (gamma F y * gamma F x)).trace =
                    8 * (soForm F b y * soForm F a x - soForm F a y * soForm F b x) := by
                  have hswap_xy : gamma F y * gamma F x =
                      (2 * soForm F x y) • 1 - gamma F x * gamma F y :=
                    eq_sub_of_add_eq' (gamma_clifford F x y)
                  rw [hswap_xy, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub,
                    Matrix.trace_smul, htr_rp, smul_zero, zero_sub, htr1]; ring
                conv_lhs => rw [show rhoPair F x y =
                  (4⁻¹ : F) • (gamma F x * gamma F y - gamma F y * gamma F x) from rfl]
                rw [mul_smul_comm, mul_sub, Matrix.trace_smul, Matrix.trace_sub, htr1, htr2,
                  smul_eq_mul]; ring
              unfold rhoMat
              simp_rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
                Matrix.mul_smul, Matrix.trace_smul, hrp_tr, smul_eq_mul, mul_sub,
                Finset.sum_sub_distrib]
              have hs1 : (∑ x : Fin 9, ∑ y : Fin 9,
                  dscale F x * dscale F y * (soForm F * B.1) x y *
                    (4 * (soForm F w (dualV x) * soForm F u (dualV y)))) =
                  4 * (soForm F * B.1) w u := by
                rw [Finset.sum_eq_single w]
                · rw [Finset.sum_eq_single u]
                  · have a := soForm_mul_dscale F w w
                    have b := soForm_mul_dscale F u u
                    simp only [↓reduceIte] at a b
                    calc _ = 4 * (soForm F * B.1) w u *
                          (soForm F w (dualV w) * dscale F w) *
                          (soForm F u (dualV u) * dscale F u) := by ring
                      _ = _ := by rw [a, b]; ring
                  · intro y _ hy
                    have b := soForm_mul_dscale F u y; rw [if_neg hy.symm] at b
                    calc _ = 4 * dscale F w * (soForm F * B.1) w y * soForm F w (dualV w) *
                          (soForm F u (dualV y) * dscale F y) := by ring
                      _ = 0 := by rw [b, mul_zero]
                  · intro h; exact (h (Finset.mem_univ u)).elim
                · intro x _ hx
                  refine Finset.sum_eq_zero fun y _ => ?_
                  have a := soForm_mul_dscale F w x; rw [if_neg hx.symm] at a
                  calc _ = (soForm F w (dualV x) * dscale F x) *
                        (4 * dscale F y * (soForm F * B.1) x y * soForm F u (dualV y)) := by ring
                    _ = 0 := by rw [a, zero_mul]
                · intro h; exact (h (Finset.mem_univ w)).elim
              have hs2 : (∑ x : Fin 9, ∑ y : Fin 9,
                  dscale F x * dscale F y * (soForm F * B.1) x y *
                    (4 * (soForm F u (dualV x) * soForm F w (dualV y)))) =
                  -4 * (soForm F * B.1) w u := by
                rw [Finset.sum_eq_single u]
                · rw [Finset.sum_eq_single w]
                  · have a := soForm_mul_dscale F u u
                    have b := soForm_mul_dscale F w w
                    simp only [↓reduceIte] at a b
                    rw [so9_skew_entry B u w]
                    calc _ = -4 * (soForm F * B.1) w u *
                          (soForm F u (dualV u) * dscale F u) *
                          (soForm F w (dualV w) * dscale F w) := by ring
                      _ = _ := by rw [a, b]; ring
                  · intro y _ hy
                    have b := soForm_mul_dscale F w y; rw [if_neg hy.symm] at b
                    calc _ = 4 * dscale F u * (soForm F * B.1) u y * soForm F u (dualV u) *
                          (soForm F w (dualV y) * dscale F y) := by ring
                      _ = 0 := by rw [b, mul_zero]
                  · intro h; exact (h (Finset.mem_univ w)).elim
                · intro x _ hx
                  refine Finset.sum_eq_zero fun y _ => ?_
                  have a := soForm_mul_dscale F u x; rw [if_neg hx.symm] at a
                  calc _ = (soForm F u (dualV x) * dscale F x) *
                        (4 * dscale F y * (soForm F * B.1) x y * soForm F w (dualV y)) := by ring
                    _ = 0 := by rw [a, zero_mul]
                · intro h; exact (h (Finset.mem_univ u)).elim
              rw [hs1, hs2]; ring
            rw [this A, h0]; simp
        apply so9_eq_of_soForm_mul
        ext a b; simp [h4 b a]
      refine sub_eq_zero.mp (hrho_inj _ fun p => ?_)
      have hrho_sub : ∀ X Y : So9 F, rhoMat F (X - Y) = rhoMat F X - rhoMat F Y := fun X Y => by
        rw [sub_eq_add_neg, rhoMat_add, (neg_one_smul F Y).symm, rhoMat_smul, neg_one_smul, ← sub_eq_add_neg]
      rw [hrho_sub, Matrix.sub_mulVec, sub_eq_zero]
      have hag0 : (agreeSet m (mcomp m)).card = 0 := by
        rw [Finset.card_eq_zero]; ext k; simp [agreeSet, mcomp]
      have hlhs := congrFun (sbracket_basis_closed F m (mcomp m)) (Pi.single p 1)
      rw [Finset.sum_eq_single p (fun x _ hx => by simp [hx])
        (fun h => (h (Finset.mem_univ p)).elim), Pi.single_eq_same, one_smul, if_pos hag0] at hlhs
      rw [hlhs]
      have hrhs_k : ∀ k : Fin 4,
          (rhoMat F ((2 : F) • soGen F (vPin k true) (vPin k false))).mulVec (Pi.single p 1) =
            ((2⁻¹ : F) * (bsgn (p k) : F)) • Pi.single p 1 := fun k => by
        have := congrArg Prod.snd (lie_hF4_vec F k (.inr (.inr (.inr p))))
        simpa [Bracket.bracket, hF4, f4Vec, rootF4, f4Wt, rootWt] using this
      have hrho_sum : ∀ (S : Finset (Fin 4)) (f : Fin 4 → So9 F),
          rhoMat F (∑ k ∈ S, f k) = ∑ k ∈ S, rhoMat F (f k) := fun S f => by
        induction S using Finset.induction_on with
        | empty => simp [rhoMat]
        | insert a S ha ih => rw [Finset.sum_insert ha, rhoMat_add, ih, Finset.sum_insert ha]
      rw [hrho_sum Finset.univ, Matrix.sum_mulVec]
      have hterm_eq : ∀ k : Fin 4,
          (rhoMat F ((((mjv m : ℚ) * (2⁻¹ * bsgn (m k)) : ℚ) : F) •
            ((2 : F) • soGen F (vPin k true) (vPin k false)))).mulVec (Pi.single p 1) =
          ((((mjv m : ℚ) * (2⁻¹ * bsgn (m k)) : ℚ) : F) *
            ((2⁻¹ : F) * (bsgn (p k) : F))) • Pi.single p 1 := fun k => by
        rw [rhoMat_smul, Matrix.smul_mulVec, hrhs_k, smul_smul]
      simp_rw [hterm_eq]
      rw [← Finset.sum_smul]; congr 1
      push_cast
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hbp : (if m k = p k then (1 : F) else -1) = (bsgn (m k) : F) * (bsgn (p k) : F) := by
        cases hm : m k <;> cases hp : p k <;> simp only [bsgn] <;> norm_num
      rw [hbp]; ring
    refine Prod.ext ?_ ?_
    · change (⟨0 * 0 - 0 * 0, _⟩ : So9 F) + sbracket F (Pi.single m 1) (Pi.single (mcomp m) 1) =
        (∑ k : Fin 4, (((mjv m : ℚ) * (2⁻¹ * bsgn (m k)) : ℚ) : F) • hF4 F k).1
      have hz : (⟨(0 : Matrix (Fin 9) (Fin 9) F) * 0 - 0 * 0,
          so9_comm_mem (So9Sub F).zero_mem (So9Sub F).zero_mem⟩ : So9 F) = 0 := by
        apply Subtype.ext; simp
      rw [hz, zero_add, hfst, Prod.fst_sum]; rfl
    · have h0 : rhoMat F 0 = 0 := by simp [rhoMat]
      change (rhoMat F 0).mulVec _ - (rhoMat F 0).mulVec _ = _
      rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec, sub_self, Prod.snd_sum]
      exact (Finset.sum_eq_zero fun _ _ => by simp [hF4]).symm

lemma lie_f4_weight (F : Type) [Field F] [CharZero F] (p q : F4Idx) (k : Fin 4) :
    ⁅hF4 F k, ⁅f4Vec F p, f4Vec F q⁆⁆ = ((f4Wt p k + f4Wt q k : ℚ) : F) • ⁅f4Vec F p, f4Vec F q⁆ := by
  rw [leibniz_lie, lie_hF4_vec, lie_hF4_vec, smul_lie, lie_smul, ← add_smul]
  push_cast; rfl

lemma f4_repr_zero_of_wt_ne (F : Type) [Field F] [CharZero F] {x : F4 F} {w : Fin 4 → ℚ}
    (hx : ∀ k : Fin 4, ⁅hF4 F k, x⁆ = (w k : F) • x) (idx : F4Idx) (hne : f4Wt idx ≠ w) :
    (f4Basis F).repr x idx = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, f4Wt idx k ≠ w k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have h1 : (f4Basis F).repr ⁅hF4 F k, x⁆ idx = (w k : F) * (f4Basis F).repr x idx := by
    rw [hx k, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h2 : (f4Basis F).repr ⁅hF4 F k, x⁆ idx = (f4Wt idx k : F) * (f4Basis F).repr x idx := by
    conv_lhs => rw [← (f4Basis F).sum_repr x, lie_sum]
    simp_rw [lie_smul, f4Basis_apply, lie_hF4_vec, ← f4Basis_apply, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single idx]
    · simp [mul_comm]
    · intro j _ hj; simp [Finsupp.single_eq_of_ne' hj]
    · intro h; exact (h (Finset.mem_univ idx)).elim
  have hsub : ((f4Wt idx k - w k : ℚ) : F) * (f4Basis F).repr x idx = 0 := by
    push_cast; rw [sub_mul, ← h2, h1, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (by exact_mod_cast sub_ne_zero.mpr hk)

lemma f4_center_eq_bot (F : Type) [Field F] [CharZero F] :
    LieAlgebra.center F (F4 F) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have hx' : ∀ y : F4 F, ⁅y, x⁆ = 0 := hx
  have h0 : ∀ idx : F4Idx, (f4Basis F).repr x idx = 0 := by
    have hwt0 : ∀ k : Fin 4, ⁅hF4 F k, x⁆ = ((0 : ℚ) : F) • x := fun k => by simp [hx']
    have hr : ∀ r : F4Root, (f4Basis F).repr x (.inr r) = 0 := fun r =>
      f4_repr_zero_of_wt_ne F hwt0 (.inr r) fun e => by
        obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r
        exact hk (congrFun e k)
    have hsum : x = ∑ k : Fin 4, (f4Basis F).repr x (.inl k) • hF4 F k := by
      conv_lhs => rw [← (f4Basis F).sum_repr x, Fintype.sum_sum_type]
      simp [f4Basis_apply, f4Vec, hr]
    intro idx
    rcases idx with k | r
    · have hbr : ⁅x, f4Vec F (.inr (.inl (k, true)))⁆ = 0 := by
        rw [← lie_skew, hx', neg_zero]
      conv_lhs at hbr => rw [hsum, sum_lie]
      simp_rw [smul_lie, lie_hF4_vec] at hbr
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [f4Wt, rootWt, hj])
        (fun h => (h (Finset.mem_univ k)).elim)] at hbr
      simp only [f4Wt, rootWt, ↓reduceIte, bsgn, Rat.cast_one, one_smul] at hbr
      have := congrArg (fun z => f4Coord F z (.inr (.inl (k, true)))) hbr
      simpa [f4Coord_vec] using this
    · exact hr r
  rw [← (f4Basis F).sum_repr x]
  simp [h0]

lemma f4_derived_eq_top (F : Type) [Field F] [CharZero F] :
    LieAlgebra.derivedSeries F (F4 F) 1 = ⊤ := by
  have hmem_lie : ∀ u v : F4 F, ⁅u, v⁆ ∈ LieAlgebra.derivedSeries F (F4 F) 1 := fun u v =>
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← (f4Basis F).sum_repr x]
  refine sum_mem fun idx _ => Submodule.smul_mem _ _ ?_
  rw [f4Basis_apply]
  rcases idx with k | r
  · have h := lie_root_neg F (.inl (k, true))
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [rootWt, hj])
      (fun hn => (hn (Finset.mem_univ k)).elim)] at h
    simp only [oppScale, rootWt, ↓reduceIte, bsgn, mul_one, Rat.cast_neg, Rat.cast_ofNat] at h
    have heq : hF4 F k = (-(2⁻¹ : F)) • ⁅rootF4 F (.inl (k, true)),
        rootF4 F (rootNeg (.inl (k, true)))⁆ := by
      rw [h, smul_smul]; norm_num
    rw [f4Vec, heq]
    exact Submodule.smul_mem _ _ (hmem_lie _ _)
  · obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r
    have heq : f4Vec F (.inr r) = ((rootWt r k : F)⁻¹) • ⁅hF4 F k, f4Vec F (.inr r)⁆ := by
      rw [lie_hF4_vec, f4Wt, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk), one_smul]
    rw [heq]; exact Submodule.smul_mem _ _ (hmem_lie _ _)

lemma f4_rootWt_gram (k i : Fin 4) :
    (∑ r : F4Root, rootWt r k * rootWt r i) = if k = i then 18 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : (∑ x : Fin 4 × Bool, rootWt (.inl x) k * rootWt (.inl x) i) =
      if k = i then 2 else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases h : k = i
    · subst h; rw [Finset.sum_eq_single k]
      · norm_num [rootWt, bsgn]
      · intro j _ hj; simp [rootWt, Ne.symm hj]
      · intro hn; exact (hn (Finset.mem_univ k)).elim
    · refine (if_neg h ▸ Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_)
      by_cases hj : k = j
      · subst hj; simp [rootWt, Ne.symm h]
      · simp [rootWt, hj]
  have hs2 : (∑ x : Pair4 × Bool × Bool, rootWt (.inr (.inl x)) k * rootWt (.inr (.inl x)) i) =
      if k = i then 12 else 0 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Pair4,
        (∑ bb : Bool × Bool, rootWt (.inr (.inl (p, bb))) k * rootWt (.inr (.inl (p, bb))) i) =
          if k = i ∧ (k = p.1.1 ∨ k = p.1.2) then 4 else 0 := fun ⟨⟨a, b⟩, hab⟩ => by
      rw [Fintype.sum_prod_type]
      by_cases hki : k = i
      · subst hki
        by_cases hka : k = a
        · subst hka; norm_num [rootWt, bsgn]
        · by_cases hkb : k = b
          · subst hkb; norm_num [hka, rootWt, bsgn]
          · simp [hka, hkb, rootWt]
      · simp only [hki, false_and, ↓reduceIte]
        by_cases hka : k = a <;> by_cases hkb : k = b <;>
          by_cases hia : i = a <;> by_cases hib : i = b <;>
          simp_all [rootWt, bsgn]
    simp_rw [hinner]
    by_cases h : k = i
    · subst h; simp only [true_and]
      have hcard : (Finset.univ.filter fun p : Pair4 => k = p.1.1 ∨ k = p.1.2).card = 3 := by
        have hbij : (Finset.univ.filter fun p : Pair4 => k = p.1.1 ∨ k = p.1.2).card =
            (Finset.univ.erase k).card := by
          refine Finset.card_bij (fun p _ => if k = p.1.1 then p.1.2 else p.1.1) ?_ ?_ ?_
          · rintro ⟨⟨a, b⟩, hab⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with rfl | rfl
            · simp [hab.ne']
            · simp [if_neg hab.ne', hab.ne]
          · rintro ⟨⟨a₁, b₁⟩, h₁⟩ hp₁ ⟨⟨a₂, b₂⟩, h₂⟩ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            apply Subtype.ext
            rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
            · simp at heq; simp [heq]
            · simp [if_neg h₂.ne'] at heq; exact (lt_asymm h₁ (heq ▸ h₂)).elim
            · simp [if_neg h₁.ne'] at heq; exact (lt_asymm h₁ (heq ▸ h₂)).elim
            · simp [if_neg h₁.ne', if_neg h₂.ne'] at heq; simp [heq]
          · intro j hj
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · exact ⟨⟨(j, k), hlt⟩, by simp, by simp [hlt.ne']⟩
            · exact ⟨⟨(k, j), hgt⟩, by simp, by simp⟩
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
    · simp [h]
  have hs3 : (∑ m : Mask, rootWt (.inr (.inr m)) k * rootWt (.inr (.inr m)) i) =
      if k = i then 4 else 0 := by
    by_cases h : k = i
    · subst h
      have hpt : ∀ m : Mask, rootWt (.inr (.inr m)) k * rootWt (.inr (.inr m)) k = 4⁻¹ :=
        fun m => by simp only [rootWt]; cases m k <;> norm_num [bsgn]
      simp_rw [hpt]; simp; norm_num
    · rw [if_neg h]
      let e : Mask ≃ Mask := ⟨fun m => mflip m k, fun m => mflip m k,
        fun m => mflip_self m k, fun m => mflip_self m k⟩
      have hneg : (∑ m : Mask, rootWt (.inr (.inr m)) k * rootWt (.inr (.inr m)) i) =
          -(∑ m : Mask, rootWt (.inr (.inr m)) k * rootWt (.inr (.inr m)) i) := by
        conv_lhs => rw [← Equiv.sum_comp e]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [e, Equiv.coe_fn_mk, rootWt, mflip, ↓reduceIte, if_neg (Ne.symm h), bsgn_not]
        ring
      linarith
  rw [hs1, hs2, hs3]
  by_cases h : k = i; · simp [h]; norm_num
  · simp [h]

lemma isKilling_F4 (F : Type) [Field F] [CharZero F] :
    LieAlgebra.IsKilling F (F4 F) := by
  have : FiniteDimensional F (F4 F) := Module.Finite.of_basis (f4Basis F)
  let B := killingForm F (F4 F)
  have hB : ∀ x y : F4 F, B x y =
      LinearMap.trace F (F4 F) (LieAlgebra.ad F (F4 F) x ∘ₗ LieAlgebra.ad F (F4 F) y) :=
    fun x y => killingForm_apply_apply F (F4 F) x y
  have hB_inv : ∀ x y z : F4 F, B ⁅x, y⁆ z = B x ⁅y, z⁆ := fun x y z => by
    have had_lie : ∀ u v : F4 F, LieAlgebra.ad F (F4 F) ⁅u, v⁆ =
        LieAlgebra.ad F (F4 F) u ∘ₗ LieAlgebra.ad F (F4 F) v -
          LieAlgebra.ad F (F4 F) v ∘ₗ LieAlgebra.ad F (F4 F) u := fun u v => by
      apply LinearMap.ext; intro w
      change ⁅⁅u, v⁆, w⁆ = ⁅u, ⁅v, w⁆⁆ - ⁅v, ⁅u, w⁆⁆
      have := leibniz_lie u v w
      exact eq_sub_of_add_eq' (by rw [add_comm, ← this])
    have htr_comm : ∀ S T : F4 F →ₗ[F] F4 F,
        LinearMap.trace F (F4 F) (S ∘ₗ T) = LinearMap.trace F (F4 F) (T ∘ₗ S) :=
      fun S T => LinearMap.trace_mul_comm F S T
    rw [hB, hB, had_lie, had_lie, LinearMap.sub_comp, LinearMap.comp_sub, map_sub, map_sub,
      LinearMap.comp_assoc, LinearMap.comp_assoc,
      htr_comm (LieAlgebra.ad F (F4 F) y)
        (LieAlgebra.ad F (F4 F) x ∘ₗ LieAlgebra.ad F (F4 F) z),
      LinearMap.comp_assoc]
  have htr_basis : ∀ T : F4 F →ₗ[F] F4 F,
      LinearMap.trace F (F4 F) T = ∑ idx : F4Idx, f4Coord F (T (f4Vec F idx)) idx := by
    classical
    intro T; rw [LinearMap.trace_eq_matrix_trace F (f4Basis F)]
    exact Finset.sum_congr rfl fun idx _ => by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, f4Basis_apply, f4Basis_repr]
  have hB_wt_zero : ∀ p q : F4Idx, f4Wt p + f4Wt q ≠ 0 → B (f4Vec F p) (f4Vec F q) = 0 := by
    intro p q hne
    rw [hB, htr_basis]
    refine Finset.sum_eq_zero fun idx _ =>
      f4_repr_zero_of_wt_ne F (w := f4Wt p + (f4Wt q + f4Wt idx)) (fun k => ?_) idx ?_
    · change ⁅hF4 F k, ⁅f4Vec F p, ⁅f4Vec F q, f4Vec F idx⁆⁆⁆ = _
      rw [leibniz_lie, lie_hF4_vec, lie_f4_weight, smul_lie, lie_smul, ← add_smul]
      congr 1; simp only [Pi.add_apply, Rat.cast_add]
    · intro heq; apply hne; ext k
      have hk := congrFun heq k
      simp only [Pi.add_apply] at hk
      exact add_eq_zero_iff_eq_neg.mpr (by
        have : f4Wt p k + f4Wt q k = 0 := by
          calc f4Wt p k + f4Wt q k = (f4Wt p k + (f4Wt q k + f4Wt idx k)) - f4Wt idx k := by ring
            _ = f4Wt idx k - f4Wt idx k := by rw [← hk]
            _ = 0 := sub_self _
        exact eq_neg_of_add_eq_zero_left this)
  have hB_hh : ∀ k i : Fin 4, B (hF4 F k) (hF4 F i) = if k = i then 18 else 0 := fun k i => by
    rw [hB, htr_basis, Fintype.sum_sum_type]
    have h1 : (∑ j : Fin 4, f4Coord F ⁅hF4 F k, ⁅hF4 F i, f4Vec F (.inl j)⁆⁆ (.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [lie_hF4_vec, f4Wt]
    have h2 : (∑ r : F4Root, f4Coord F ⁅hF4 F k, ⁅hF4 F i, f4Vec F (.inr r)⁆⁆ (.inr r)) =
        ((∑ r : F4Root, rootWt r k * rootWt r i : ℚ) : F) := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [lie_hF4_vec, lie_smul, lie_hF4_vec, smul_smul, map_smul, Pi.smul_apply,
        f4Coord_vec, if_pos rfl]
      simp only [f4Wt, smul_eq_mul, one_mul, mul_comm]
    dsimp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    rw [h1, zero_add, h2, f4_rootWt_gram]
    by_cases h : k = i <;> simp [h]
  have hB_root : ∀ r : F4Root, B (rootF4 F r) (rootF4 F (rootNeg r)) ≠ 0 := fun r => by
    intro hz
    let hr := ⁅rootF4 F r, rootF4 F (rootNeg r)⁆
    have hlhs : B hr hr = ((18 * (oppScale r) ^ 2 * ∑ k : Fin 4, (rootWt r k) ^ 2 : ℚ) : F) := by
      simp only [hr, lie_root_neg, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, hB_hh]
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi])
        (fun hn => (hn (Finset.mem_univ k)).elim)]
      simp; ring
    have hrhs : B hr hr = 0 := by
      dsimp only [hr]
      rw [hB_inv, lie_root_neg, lie_sum]
      have hlk : ∀ k : Fin 4, ⁅rootF4 F (rootNeg r), hF4 F k⁆ =
          (rootWt r k : F) • rootF4 F (rootNeg r) := fun k => by
        rw [← lie_skew]; change -⁅hF4 F k, f4Vec F (.inr (rootNeg r))⁆ = _
        rw [lie_hF4_vec, f4Wt, rootWt_neg, Rat.cast_neg, neg_smul, neg_neg]; rfl
      simp_rw [lie_smul, hlk, smul_smul]
      rw [map_sum]; exact Finset.sum_eq_zero fun k _ => by rw [map_smul, smul_eq_mul, hz, mul_zero]
    have hq0 : (18 : ℚ) * (oppScale r) ^ 2 * ∑ k : Fin 4, (rootWt r k) ^ 2 = 0 := by
      exact_mod_cast hlhs.symm.trans hrhs
    obtain ⟨k₀, hk₀⟩ := rootWt_exists_ne_zero r
    have hpos : 0 < ∑ k : Fin 4, (rootWt r k) ^ 2 :=
      Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    have : (18 : ℚ) * (oppScale r) ^ 2 * ∑ k : Fin 4, (rootWt r k) ^ 2 > 0 :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (oppScale_ne_zero r))) hpos
    exact this.ne' hq0
  refine ⟨eq_bot_iff.mpr fun x hx => ?_⟩
  have hxB : ∀ y : F4 F, B x y = 0 := fun y => by
    have h1 : B y x = 0 := hx y (LieSubmodule.mem_top y)
    rw [hB]; exact (LinearMap.trace_mul_comm F (LieAlgebra.ad F (F4 F) x)
      (LieAlgebra.ad F (F4 F) y)).trans ((hB y x).symm.trans h1)
  have hrep0 : ∀ idx : F4Idx, (f4Basis F).repr x idx = 0 := fun idx => by
    rcases idx with i | r
    · have h0 := hxB (hF4 F i)
      conv_lhs at h0 => rw [← (f4Basis F).sum_repr x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        f4Basis_apply] at h0
      rw [Fintype.sum_sum_type] at h0
      have hr0 : (∑ r : F4Root, (f4Basis F).repr x (.inr r) * B (f4Vec F (.inr r)) (hF4 F i)) =
          0 := Finset.sum_eq_zero fun r _ => by
        rw [show hF4 F i = f4Vec F (.inl i) from rfl, hB_wt_zero (.inr r) (.inl i) (fun e => by
          obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r
          exact hk (by simpa [f4Wt] using congrFun e k)), mul_zero]
      rw [hr0, add_zero, Finset.sum_eq_single i
        (fun k _ hk => by rw [show f4Vec F (.inl k) = hF4 F k from rfl, hB_hh, if_neg hk, mul_zero])
        (fun hn => (hn (Finset.mem_univ i)).elim)] at h0
      simp only [f4Vec, hB_hh, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by norm_num)
    · have h0 := hxB (f4Vec F (.inr (rootNeg r)))
      conv_lhs at h0 => rw [← (f4Basis F).sum_repr x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        f4Basis_apply] at h0
      rw [Finset.sum_eq_single (.inr r)] at h0
      · exact (mul_eq_zero.mp h0).resolve_right (hB_root r)
      · intro idx' _ hne
        rw [hB_wt_zero idx' (.inr (rootNeg r)) (fun e => hne (by
          rcases idx' with k' | r'
          · exfalso; obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r
            have := congrFun e k; simp [f4Wt, rootWt_neg, hk] at this
          · congr 1; apply rootWt_injective; ext k
            have := congrFun e k; simp only [Pi.add_apply, Pi.zero_apply, f4Wt, rootWt_neg] at this
            linarith)), mul_zero]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
  rw [← (f4Basis F).sum_repr x]; simp [hrep0]

lemma isReductive_F4 (F : Type) [Field F] [CharZero F] :
    IsReductiveLieAlgebra F (F4 F) := by
  refine ⟨Module.Finite.of_basis (f4Basis F), ?_, ?_⟩
  · have hc : (LieAlgebra.center F (F4 F)).toSubmodule = ⊥ :=
      congrArg LieSubmodule.toSubmodule (f4_center_eq_bot F)
    have hd : (LieAlgebra.derivedSeries F (F4 F) 1).toSubmodule = ⊤ :=
      congrArg LieSubmodule.toSubmodule (f4_derived_eq_top F)
    rw [hc, hd]; exact isCompl_bot_top
  · have : LieAlgebra.IsKilling F (F4 F) := isKilling_F4 F
    let topSub : LieSubalgebra F (F4 F) := (⊤ : LieIdeal F (F4 F)).toLieSubalgebra
    let e1 : (F4 F) ≃ₗ⁅F⁆ (LieAlgebra.derivedSeries F (F4 F) 1) :=
      { toFun := fun x => ⟨x, (f4_derived_eq_top F).symm ▸ trivial⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    exact LieAlgebra.isKilling_of_equiv e1

def aM (F : Type) [Field F] [CharZero F] : LieSubalgebra F (F4 F) where
  carrier := {x | ∃ c₀ c₁ : F, x = c₀ • hF4 F 0 + c₁ • hF4 F 1}
  add_mem' := by
    rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
    exact ⟨a₀ + b₀, a₁ + b₁, by simp [add_smul]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨a₀, a₁, rfl⟩
    exact ⟨c * a₀, c * a₁, by simp [smul_add, smul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
    refine ⟨0, 0, ?_⟩
    have hh : ∀ i j : Fin 4, ⁅hF4 F i, hF4 F j⁆ = 0 := fun i j => by
      simpa [f4Vec, f4Wt] using lie_hF4_vec F i (.inl j)
    simp [add_lie, lie_add, smul_lie, lie_smul, hh]

def h0M (F : Type) [Field F] [CharZero F] : aM F := ⟨hF4 F 0, 1, 0, by simp⟩
def h1M (F : Type) [Field F] [CharZero F] : aM F := ⟨hF4 F 1, 0, 1, by simp⟩

def eps0 (F : Type) [Field F] [CharZero F] : Module.Dual F (aM F) where
  toFun h := f4Coord F h.1 (.inl 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def eps1 (F : Type) [Field F] [CharZero F] : Module.Dual F (aM F) where
  toFun h := f4Coord F h.1 (.inl 1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma aM_decomp {F : Type} [Field F] [CharZero F] (h : aM F) :
    h = eps0 F h • h0M F + eps1 F h • h1M F := by
  rcases h with ⟨x, c₀, c₁, rfl⟩
  have h0 : eps0 F ⟨c₀ • hF4 F 0 + c₁ • hF4 F 1, c₀, c₁, rfl⟩ = c₀ := by
    change f4Coord F (c₀ • f4Vec F (.inl 0) + c₁ • f4Vec F (.inl 1)) (.inl 0) = c₀
    simp [f4Coord_vec]
  have h1 : eps1 F ⟨c₀ • hF4 F 0 + c₁ • hF4 F 1, c₀, c₁, rfl⟩ = c₁ := by
    change f4Coord F (c₀ • f4Vec F (.inl 0) + c₁ • f4Vec F (.inl 1)) (.inl 1) = c₁
    simp [f4Coord_vec]
  apply Subtype.ext; simp [h0, h1, h0M, h1M]

lemma dual_aM_ext {F : Type} [Field F] [CharZero F] {γ₁ γ₂ : Module.Dual F (aM F)}
    (h0 : γ₁ (h0M F) = γ₂ (h0M F)) (h1 : γ₁ (h1M F) = γ₂ (h1M F)) : γ₁ = γ₂ := by
  ext h; rw [aM_decomp h]; simp [h0, h1]

lemma eps0_h0 (F : Type) [Field F] [CharZero F] : eps0 F (h0M F) = 1 := by
  simpa [eps0, h0M, f4Vec] using f4Coord_vec F (.inl 0) (.inl 0)
lemma eps0_h1 (F : Type) [Field F] [CharZero F] : eps0 F (h1M F) = 0 := by
  simpa [eps0, h1M, f4Vec] using f4Coord_vec F (.inl 1) (.inl 0)
lemma eps1_h0 (F : Type) [Field F] [CharZero F] : eps1 F (h0M F) = 0 := by
  simpa [eps1, h0M, f4Vec] using f4Coord_vec F (.inl 0) (.inl 1)
lemma eps1_h1 (F : Type) [Field F] [CharZero F] : eps1 F (h1M F) = 1 := by
  simpa [eps1, h1M, f4Vec] using f4Coord_vec F (.inl 1) (.inl 1)

def mkDual (F : Type) [Field F] [CharZero F] (p : ℚ × ℚ) : Module.Dual F (aM F) :=
  (p.1 : F) • eps0 F + (p.2 : F) • eps1 F

lemma mkDual_inj (F : Type) [Field F] [CharZero F] : Function.Injective (mkDual F) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : (a₁ : F) = (a₂ : F) := by simpa [mkDual, eps0_h0, eps1_h0] using congrArg (· (h0M F)) h
  have hb : (b₁ : F) = (b₂ : F) := by simpa [mkDual, eps0_h1, eps1_h1] using congrArg (· (h1M F)) h
  exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)

def relWt (idx : F4Idx) : ℚ × ℚ := (f4Wt idx 0, f4Wt idx 1)

lemma mem_weightSubspace_f4Vec (F : Type) [Field F] [CharZero F] (idx : F4Idx) :
    f4Vec F idx ∈ weightSubspace F (F4 F) (aM F) (mkDual F (relWt idx)) := by
  intro h
  have hh := congrArg Subtype.val (aM_decomp h)
  simp only [AddMemClass.coe_add, SetLike.val_smul, h0M, h1M] at hh
  rw [hh, add_lie, smul_lie, smul_lie, lie_hF4_vec, lie_hF4_vec, smul_smul, smul_smul, ← add_smul]
  simp [mkDual, relWt, mul_comm]

lemma mem_weightSubspace_iff (F : Type) [Field F] [CharZero F]
    (γ : Module.Dual F (aM F)) (x : F4 F) :
    x ∈ weightSubspace F (F4 F) (aM F) γ ↔
      ∀ idx : F4Idx, mkDual F (relWt idx) ≠ γ → (f4Basis F).repr x idx = 0 := by
  constructor
  · intro hx idx hne
    have h01 : (f4Wt idx 0 : F) ≠ γ (h0M F) ∨ (f4Wt idx 1 : F) ≠ γ (h1M F) := by
      by_contra hall; push Not at hall; apply hne
      apply dual_aM_ext; · simp [mkDual, relWt, eps0_h0, eps1_h0, hall.1]
      · simp [mkDual, relWt, eps0_h1, eps1_h1, hall.2]
    have hcomp : ∀ (k : Fin 4) (c : F), ⁅hF4 F k, x⁆ = c • x →
        ((f4Wt idx k : F) - c) * (f4Basis F).repr x idx = 0 := fun k c hkx => by
      have h1 : (f4Basis F).repr ⁅hF4 F k, x⁆ idx = c * (f4Basis F).repr x idx := by
        rw [hkx, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h2 : (f4Basis F).repr ⁅hF4 F k, x⁆ idx = (f4Wt idx k : F) * (f4Basis F).repr x idx := by
        conv_lhs => rw [← (f4Basis F).sum_repr x, lie_sum]
        simp_rw [lie_smul, f4Basis_apply, lie_hF4_vec, ← f4Basis_apply, map_sum, map_smul,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
        rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Finsupp.single_eq_of_ne' hj])
          (fun hn => (hn (Finset.mem_univ idx)).elim)]
        simp [mul_comm]
      rw [sub_mul, ← h2, h1, sub_self]
    rcases h01 with h0 | h1
    · exact (mul_eq_zero.mp (hcomp 0 _ (hx (h0M F)))).resolve_left (sub_ne_zero.mpr h0)
    · exact (mul_eq_zero.mp (hcomp 1 _ (hx (h1M F)))).resolve_left (sub_ne_zero.mpr h1)
  · intro hsupp
    rw [← (f4Basis F).sum_repr x]
    refine sum_mem fun idx _ => ?_
    by_cases heq : mkDual F (relWt idx) = γ
    · rw [← heq, f4Basis_apply]
      exact Submodule.smul_mem _ _ (mem_weightSubspace_f4Vec F idx)
    · rw [hsupp idx heq, zero_smul]; exact zero_mem _

lemma finrank_weightSubspace (F : Type) [Field F] [CharZero F] (γ : Module.Dual F (aM F))
    [DecidablePred fun idx : F4Idx => mkDual F (relWt idx) = γ] :
    Module.finrank F (weightSubspace F (F4 F) (aM F) γ) =
      (Finset.univ.filter fun idx : F4Idx => mkDual F (relWt idx) = γ).card := by
  let S : Finset F4Idx := Finset.univ.filter fun idx : F4Idx => mkDual F (relWt idx) = γ
  have : Fintype (↥S) := Finset.fintypeCoeSort S
  let vS : S → weightSubspace F (F4 F) (aM F) γ := fun i =>
    ⟨f4Vec F i.1, (Finset.mem_filter.mp i.2).2 ▸ mem_weightSubspace_f4Vec F i.1⟩
  have hli : LinearIndependent F vS := Fintype.linearIndependent_iff.mpr fun (c : ↥S → F) hc i => by
    have h0 := congrArg (fun z : weightSubspace F (F4 F) (aM F) γ => f4Coord F z.1 i.1) hc
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero, vS,
      map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, f4Coord_vec,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Subtype.coe_ne_coe.mpr hj))
      (fun hn => (hn (Finset.mem_univ i)).elim), if_pos rfl] at h0
    exact h0
  have hsp : ⊤ ≤ Submodule.span F (Set.range vS) := by
    rintro ⟨x, hx⟩ _
    have hsupp := (mem_weightSubspace_iff F γ x).mp hx
    have hxeq : (⟨x, hx⟩ : weightSubspace F (F4 F) (aM F) γ) =
        ∑ i : S, f4Coord F x i.1 • vS i := Subtype.ext (by
      have hlhs : x = ∑ idx : F4Idx, f4Coord F x idx • f4Vec F idx := by
        conv_lhs => rw [← (f4Basis F).sum_repr x]
        exact Finset.sum_congr rfl fun idx _ => by rw [f4Basis_apply]; rfl
      have hsub : (∑ idx ∈ S, f4Coord F x idx • f4Vec F idx) =
          ∑ idx : F4Idx, f4Coord F x idx • f4Vec F idx :=
        Finset.sum_subset (Finset.subset_univ _) fun idx _ hni => by
          have hz : f4Coord F x idx = 0 :=
            hsupp idx fun e => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          rw [hz, zero_smul]
      have hcoe : (∑ i : S, f4Coord F x i.1 • vS i).1 =
          ∑ idx ∈ S, f4Coord F x idx • f4Vec F idx := by
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, vS]
        exact Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2) (fun _ _ _ _ => Subtype.ext)
          (fun idx hidx => ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      exact (hlhs.trans hsub.symm).trans hcoe.symm)
    rw [hxeq]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bS : Module.Basis (↥S) F (weightSubspace F (F4 F) (aM F) γ) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bS, Fintype.card_coe]

def relRootFinset : Finset (ℚ × ℚ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1),
   (2⁻¹, 2⁻¹), (2⁻¹, -2⁻¹), (-2⁻¹, 2⁻¹), (-2⁻¹, -2⁻¹)}

def reducedFinset : Finset (ℚ × ℚ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1),
   (2⁻¹, 2⁻¹), (2⁻¹, -2⁻¹), (-2⁻¹, 2⁻¹), (-2⁻¹, -2⁻¹)}

lemma relWt_mem (idx : F4Idx) : relWt idx = (0, 0) ∨ relWt idx ∈ relRootFinset := by
  rcases idx with k | ⟨i, b⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩ | m
  · exact Or.inl rfl
  · fin_cases i <;> cases b <;> simp [relWt, f4Wt, rootWt, bsgn, relRootFinset]
  · fin_cases i <;> fin_cases j <;>
      (first | omega | (cases b₁ <;> cases b₂ <;> simp [relWt, f4Wt, rootWt, bsgn, relRootFinset]))
  · cases h0 : m 0 <;> cases h1 : m 1 <;>
      simp [relWt, f4Wt, rootWt, h0, h1, bsgn, relRootFinset]

lemma relRootFinset_witness (p : ℚ × ℚ) (hp : p ∈ relRootFinset) :
    ∃ idx : F4Idx, relWt idx = p := by
  let p01 : Pair4 := ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩
  simp only [relRootFinset, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.inr (.inl (0, true)), by simp [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inl (0, false)), by simp [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inl (1, true)), by simp [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inl (1, false)), by simp [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inr (.inl (p01, true, true))), by simp [relWt, f4Wt, rootWt, bsgn, p01]⟩
  · exact ⟨.inr (.inr (.inl (p01, true, false))), by simp [relWt, f4Wt, rootWt, bsgn, p01]⟩
  · exact ⟨.inr (.inr (.inl (p01, false, true))), by simp [relWt, f4Wt, rootWt, bsgn, p01]⟩
  · exact ⟨.inr (.inr (.inl (p01, false, false))), by simp [relWt, f4Wt, rootWt, bsgn, p01]⟩
  · exact ⟨.inr (.inr (.inr fun _ => true)), by norm_num [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inr (.inr fun k => k = 0)), by norm_num [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inr (.inr fun k => k = 1)), by norm_num [relWt, f4Wt, rootWt, bsgn]⟩
  · exact ⟨.inr (.inr (.inr fun _ => false)), by norm_num [relWt, f4Wt, rootWt, bsgn]⟩

lemma mem_relRoots_iff (F : Type) [Field F] [CharZero F] (γ : Module.Dual F (aM F)) :
    γ ∈ relRoots F (F4 F) (aM F) ↔ ∃ p ∈ relRootFinset, γ = mkDual F p := by
  constructor
  · rintro ⟨hγ0, hne⟩
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ weightSubspace F (F4 F) (aM F) γ, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun x hx => hall x hx)
    obtain ⟨idx, hidx⟩ : ∃ idx : F4Idx, (f4Basis F).repr x idx ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx0 (by rw [← (f4Basis F).sum_repr x]; simp [hall])
    have heq : mkDual F (relWt idx) = γ := by
      by_contra h
      exact hidx (((mem_weightSubspace_iff F γ x).mp hx) idx h)
    rcases relWt_mem idx with hz | hmem
    · exfalso; apply hγ0; rw [← heq, hz]; simp [mkDual]
    · exact ⟨relWt idx, hmem, heq.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨idx, rfl⟩ := relRootFinset_witness p hp
    refine ⟨fun hz => ?_, fun hb => ?_⟩
    · have : relWt idx = (0, 0) := mkDual_inj F (by rw [hz]; simp [mkDual])
      rw [this] at hp; norm_num [relRootFinset] at hp
    · have hmem := mem_weightSubspace_f4Vec F idx
      rw [hb] at hmem
      have := congrArg (fun z => f4Coord F z idx) hmem
      simp [f4Coord_vec] at this

lemma mem_reducedRelRoots_iff (F : Type) [Field F] [CharZero F] (γ : Module.Dual F (aM F)) :
    γ ∈ reducedRelRoots F (F4 F) (aM F) ↔ ∃ p ∈ reducedFinset, γ = mkDual F p := by
  have hsmul : ∀ (q : ℚ) (p : ℚ × ℚ), (q : F) • mkDual F p = mkDual F (q * p.1, q * p.2) :=
    fun q p => by refine dual_aM_ext (by simp [mkDual, eps0_h0, eps1_h0]) (by simp [mkDual, eps0_h1, eps1_h1])
  constructor
  · rintro ⟨hrel, hred⟩
    obtain ⟨p, hp, rfl⟩ := (mem_relRoots_iff F γ).mp hrel
    by_cases hpr : p ∈ reducedFinset
    · exact ⟨p, hpr, rfl⟩
    · exfalso; apply hred (2⁻¹) (by norm_num) (by norm_num)
      rw [hsmul, mem_relRoots_iff]
      simp only [relRootFinset, reducedFinset, Finset.mem_insert, Finset.mem_singleton] at hp hpr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (exfalso; apply hpr; norm_num; done))
      · exact ⟨(2⁻¹, 2⁻¹), by simp [relRootFinset], by congr 1; norm_num⟩
      · exact ⟨(2⁻¹, -2⁻¹), by simp [relRootFinset], by congr 1; norm_num⟩
      · exact ⟨(-2⁻¹, 2⁻¹), by simp [relRootFinset], by congr 1; norm_num⟩
      · exact ⟨(-2⁻¹, -2⁻¹), by simp [relRootFinset], by congr 1; norm_num⟩
  · rintro ⟨p, hp, rfl⟩
    have hprel : p ∈ relRootFinset := by
      simp only [reducedFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [relRootFinset]
    refine ⟨(mem_relRoots_iff F _).mpr ⟨p, hprel, rfl⟩, fun q hq0 hq1 hmem => ?_⟩
    rw [hsmul, mem_relRoots_iff] at hmem
    obtain ⟨p', hp', heq⟩ := hmem
    have hpq : (q * p.1, q * p.2) = p' := mkDual_inj F heq
    rw [← hpq] at hp'
    simp only [reducedFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [relRootFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp'
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      linarith

lemma card_relWt_eq_five_iff (p : ℚ × ℚ) :
    (Finset.univ.filter fun idx : F4Idx => relWt idx = p).card = 5 ↔
      p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1) := by
  have hcount : ∀ q : ℚ × ℚ,
      (Finset.univ.filter fun idx : F4Idx => relWt idx = q).card =
        if q = (0, 0) then 12
        else if q = (1, 0) ∨ q = (-1, 0) ∨ q = (0, 1) ∨ q = (0, -1) then 5
        else if q = (1, 1) ∨ q = (1, -1) ∨ q = (-1, 1) ∨ q = (-1, -1) then 1
        else if q = (2⁻¹, 2⁻¹) ∨ q = (2⁻¹, -2⁻¹) ∨ q = (-2⁻¹, 2⁻¹) ∨ q = (-2⁻¹, -2⁻¹) then 4
        else 0 := by
    intro q
    have hsplit : (Finset.univ.filter fun idx : F4Idx => relWt idx = q).card =
        (Finset.univ.filter fun k : Fin 4 => relWt (.inl k) = q).card +
        (Finset.univ.filter fun x : Fin 4 × Bool => relWt (.inr (.inl x)) = q).card +
        (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
          relWt (.inr (.inr (.inl x))) = q).card +
        (Finset.univ.filter fun m : Mask => relWt (.inr (.inr (.inr m))) = q).card := by
      have hcard_sum : ∀ {A B : Type} [Fintype A] [Fintype B] (P : A ⊕ B → Prop)
          [DecidablePred P],
          (Finset.univ.filter P).card =
            (Finset.univ.filter (fun a => P (.inl a))).card +
            (Finset.univ.filter (fun b => P (.inr b))).card := by
        intro A B _ _ P _
        simp only [Finset.card_filter, Fintype.sum_sum_type]
      rw [hcard_sum, hcard_sum, hcard_sum]; omega
    have h6 : (Finset.univ : Finset Pair4) =
        {⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩,
         ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩, ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩} := by
      ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    have hc_spin : ∀ b₀ b₁ : Bool,
        (Finset.univ.filter fun m : Mask => m 0 = b₀ ∧ m 1 = b₁).card = 4 := fun b₀ b₁ => by
      let e : {m : Mask // m 0 = b₀ ∧ m 1 = b₁} ≃ Bool × Bool :=
        { toFun := fun m => (m.1 2, m.1 3)
          invFun := fun bb => ⟨fun k => match k with
            | 0 => b₀ | 1 => b₁ | 2 => bb.1 | 3 => bb.2, rfl, rfl⟩
          left_inv := fun ⟨m, h0, h1⟩ => Subtype.ext (by ext k; fin_cases k <;> simp [h0, h1])
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e]; simp
    have hcases : q = (0, 0) ∨ q ∈ relRootFinset ∨ (q ≠ (0, 0) ∧ q ∉ relRootFinset) := by tauto
    rcases hcases with rfl | hq | ⟨hne0, hnotin⟩
    · rw [hsplit]
      have c1 : (Finset.univ.filter fun k : Fin 4 => relWt (.inl k) = (0, 0)).card = 4 := by
        simp [relWt, f4Wt]
      have c2 : (Finset.univ.filter fun x : Fin 4 × Bool =>
          relWt (.inr (.inl x)) = (0, 0)).card = 4 := by
        rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
        simp only [Fintype.sum_bool, relWt, f4Wt, rootWt, bsgn, Fin.ext_iff]; norm_num
      have c3 : (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
          relWt (.inr (.inr (.inl x))) = (0, 0)).card = 4 := by
        have hsumP : ∀ f : Pair4 → ℕ, (∑ x : Pair4, f x) =
            f ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩ +
            f ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩ +
            f ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩ := by
          intro f; rw [h6]
          have hp_ne : ∀ (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂),
              (a₁.1 ≠ a₂.1 ∨ b₁.1 ≠ b₂.1) → (⟨(a₁, b₁), h₁⟩ : Pair4) ≠ ⟨(a₂, b₂), h₂⟩ := by
            rintro a₁ b₁ a₂ b₂ _ _ h he; have := Prod.mk.inj (Subtype.mk.inj he)
            rcases h with h | h; exact h (congrArg Fin.val this.1); exact h (congrArg Fin.val this.2)
          repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat first | refine ⟨?_, ?_⟩ | exact hp_ne _ _ _ _ _ _ (by norm_num))]
          rw [Finset.sum_singleton]; omega
        rw [Finset.card_filter, Fintype.sum_prod_type, hsumP]
        simp only [relWt, f4Wt, rootWt, bsgn, Fin.ext_iff]; norm_num
      have c4 : (Finset.univ.filter fun m : Mask =>
          relWt (.inr (.inr (.inr m))) = (0, 0)).card = 0 := by
        rw [Finset.card_eq_zero]; ext m
        cases h0 : m 0 <;> simp [relWt, f4Wt, rootWt, h0, bsgn]
      rw [c1, c2, c3, c4]; norm_num
    · rw [hsplit]
      have hspin_eq : ∀ (b₀ b₁ : Bool),
          (Finset.univ.filter fun m : Mask =>
            relWt (.inr (.inr (.inr m))) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)) =
          Finset.univ.filter fun m : Mask => m 0 = b₀ ∧ m 1 = b₁ := fun b₀ b₁ => by
        ext m; cases h0 : m 0 <;> cases h1 : m 1 <;> cases b₀ <;> cases b₁ <;>
          norm_num [relWt, f4Wt, rootWt, h0, h1, bsgn]
      have hspin_zero : ∀ q' : ℚ × ℚ,
          q' ≠ (2⁻¹, 2⁻¹) → q' ≠ (2⁻¹, -2⁻¹) → q' ≠ (-2⁻¹, 2⁻¹) → q' ≠ (-2⁻¹, -2⁻¹) →
          (Finset.univ.filter fun m : Mask => relWt (.inr (.inr (.inr m))) = q').card = 0 := by
        intro q' a b c d; rw [Finset.card_eq_zero]; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        cases h0 : m 0 <;> cases h1 : m 1
        · exact fun e => d (e.symm.trans (by norm_num [relWt, f4Wt, rootWt, h0, h1, bsgn]))
        · exact fun e => c (e.symm.trans (by norm_num [relWt, f4Wt, rootWt, h0, h1, bsgn]))
        · exact fun e => b (e.symm.trans (by norm_num [relWt, f4Wt, rootWt, h0, h1, bsgn]))
        · exact fun e => a (e.symm.trans (by norm_num [relWt, f4Wt, rootWt, h0, h1, bsgn]))
      have hc1 : ∀ r : ℚ × ℚ, r ≠ (0, 0) →
          (Finset.univ.filter fun k : Fin 4 => relWt (.inl k) = r).card = 0 := fun r hr => by
        rw [Finset.card_eq_zero]; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun e => hr e.symm
      have h23_zero : ∀ b₀ b₁ : Bool,
          (Finset.univ.filter fun x : Fin 4 × Bool =>
            relWt (.inr (.inl x)) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)).card = 0 ∧
          (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
            relWt (.inr (.inr (.inl x))) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)).card = 0 := by
        intro b₀ b₁; refine ⟨?_, ?_⟩
        · rw [Finset.card_eq_zero]; ext ⟨i, b⟩
          fin_cases i <;> cases b <;> cases b₀ <;> cases b₁ <;>
            norm_num [relWt, f4Wt, rootWt, bsgn]
        · rw [Finset.card_eq_zero]; ext ⟨⟨⟨i, j⟩, hij⟩, b, b'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro he
          have h0 : rootWt (.inr (.inl (⟨(i, j), hij⟩, b, b'))) 0 = 2⁻¹ * bsgn b₀ :=
            (Prod.mk.inj he).1
          by_cases h1 : (0 : Fin 4) = i
          · cases b <;> cases b₀ <;>
              (simp only [rootWt, if_pos h1, bsgn] at h0; norm_num at h0)
          · by_cases h2 : (0 : Fin 4) = j
            · cases b' <;> cases b₀ <;>
                (simp only [rootWt, if_neg h1, if_pos h2, bsgn] at h0; norm_num at h0)
            · cases b₀ <;> (simp only [rootWt, if_neg h1, if_neg h2, bsgn] at h0; norm_num at h0)
      have hspin_case : ∀ b₀ b₁ : Bool,
          (Finset.univ.filter fun x : Fin 4 × Bool =>
            relWt (.inr (.inl x)) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)).card +
          (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
            relWt (.inr (.inr (.inl x))) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)).card +
          (Finset.univ.filter fun m : Mask =>
            relWt (.inr (.inr (.inr m))) = (2⁻¹ * bsgn b₀, 2⁻¹ * bsgn b₁)).card = 4 := by
        intro b₀ b₁; rw [(h23_zero b₀ b₁).1, (h23_zero b₀ b₁).2, hspin_eq b₀ b₁, hc_spin b₀ b₁]
      have hsumP : ∀ f : Pair4 → ℕ, (∑ x : Pair4, f x) =
          f ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩ := by
        intro f; rw [h6]
        have hp_ne : ∀ (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂),
            (a₁.1 ≠ a₂.1 ∨ b₁.1 ≠ b₂.1) → (⟨(a₁, b₁), h₁⟩ : Pair4) ≠ ⟨(a₂, b₂), h₂⟩ := by
          rintro a₁ b₁ a₂ b₂ _ _ h he; have := Prod.mk.inj (Subtype.mk.inj he)
          rcases h with h | h; exact h (congrArg Fin.val this.1); exact h (congrArg Fin.val this.2)
        repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat first | refine ⟨?_, ?_⟩ | exact hp_ne _ _ _ _ _ _ (by norm_num))]
        rw [Finset.sum_singleton]; omega
      have hnonspin : ∀ q' : ℚ × ℚ,
          q' = (1, 0) ∨ q' = (-1, 0) ∨ q' = (0, 1) ∨ q' = (0, -1) ∨
          q' = (1, 1) ∨ q' = (1, -1) ∨ q' = (-1, 1) ∨ q' = (-1, -1) →
          (Finset.univ.filter fun x : Fin 4 × Bool => relWt (.inr (.inl x)) = q').card +
          (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
            relWt (.inr (.inr (.inl x))) = q').card +
          (Finset.univ.filter fun m : Mask => relWt (.inr (.inr (.inr m))) = q').card =
          if q' = (1, 0) ∨ q' = (-1, 0) ∨ q' = (0, 1) ∨ q' = (0, -1) then 5 else 1 := by
        rintro q' (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          (rw [hspin_zero _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), add_zero,
             Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
             Fin.sum_univ_four, hsumP];
           simp only [Fintype.sum_prod_type, Fintype.sum_bool, relWt, f4Wt, rootWt, bsgn,
             Fin.ext_iff];
           norm_num)
      simp only [relRootFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [hc1 _ (by norm_num), zero_add]
      · simpa using hnonspin (1, 0) (by simp)
      · simpa using hnonspin (-1, 0) (by simp)
      · simpa using hnonspin (0, 1) (by simp)
      · simpa using hnonspin (0, -1) (by simp)
      · simpa using hnonspin (1, 1) (by simp)
      · simpa using hnonspin (1, -1) (by simp)
      · simpa using hnonspin (-1, 1) (by simp)
      · simpa using hnonspin (-1, -1) (by simp)
      · have h := hspin_case true true; norm_num [bsgn] at h ⊢; exact h
      · have h := hspin_case true false; norm_num [bsgn] at h ⊢; exact h
      · have h := hspin_case false true; norm_num [bsgn] at h ⊢; exact h
      · have h := hspin_case false false; norm_num [bsgn] at h ⊢; exact h
    · have hc0 : (Finset.univ.filter fun idx : F4Idx => relWt idx = q).card = 0 := by
        rw [Finset.card_eq_zero]; ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; rcases relWt_mem idx with h | h; exact hne0 h; exact hnotin h
      rw [hc0, if_neg hne0]
      simp only [relRootFinset, Finset.mem_insert, Finset.mem_singleton] at hnotin
      rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
  rw [hcount p]
  split_ifs with h0 h5 h1 h4
  · norm_num [h0]
  · simp [h5]
  · refine ⟨by omega, fun h => ?_⟩; rcases h with rfl | rfl | rfl | rfl <;> norm_num at h1
  · refine ⟨by omega, fun h => ?_⟩; rcases h with rfl | rfl | rfl | rfl <;> norm_num at h4
  · simp [h5]

def αF4 (F : Type) [Field F] [CharZero F] : Module.Dual F (aM F) := eps1 F
def βF4 (F : Type) [Field F] [CharZero F] : Module.Dual F (aM F) :=
  (2⁻¹ : F) • (eps0 F - eps1 F)

def SαF4 (F : Type) [Field F] [CharZero F] :
    Module.Dual F (aM F) ≃ₗ[F] Module.Dual F (aM F) where
  toFun γ := γ (h0M F) • eps0 F - γ (h1M F) • eps1 F
  invFun γ := γ (h0M F) • eps0 F - γ (h1M F) • eps1 F
  map_add' γ₁ γ₂ := by refine dual_aM_ext (by simp [eps0_h0, eps1_h0]) (by simp [eps0_h1, eps1_h1]; abel)
  map_smul' c γ := by refine dual_aM_ext (by simp [eps0_h0, eps1_h0]) (by simp [eps0_h1, eps1_h1])
  left_inv γ := dual_aM_ext (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring) (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring)
  right_inv γ := dual_aM_ext (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring) (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring)

def SβF4 (F : Type) [Field F] [CharZero F] :
    Module.Dual F (aM F) ≃ₗ[F] Module.Dual F (aM F) where
  toFun γ := γ (h1M F) • eps0 F + γ (h0M F) • eps1 F
  invFun γ := γ (h1M F) • eps0 F + γ (h0M F) • eps1 F
  map_add' γ₁ γ₂ := by refine dual_aM_ext (by simp [eps0_h0, eps1_h0]) (by simp [eps0_h1, eps1_h1])
  map_smul' c γ := by refine dual_aM_ext (by simp [eps0_h0, eps1_h0]) (by simp [eps0_h1, eps1_h1])
  left_inv γ := dual_aM_ext (by simp only [LinearMap.add_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring) (by simp only [LinearMap.add_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring)
  right_inv γ := dual_aM_ext (by simp only [LinearMap.add_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring) (by simp only [LinearMap.add_apply, LinearMap.smul_apply, eps0_h0, eps0_h1, eps1_h0, eps1_h1, smul_eq_mul]; ring)

lemma expAd3_mem_innerAut (F : Type) [Field F] [CharZero F]
    (g : Type) [LieRing g] [LieAlgebra F g] (x : g)
    (hnil : LieAlgebra.ad F g x ^ 3 = 0) :
    ∃ φ : g ≃ₗ[F] g, φ ∈ innerAutGroup F g ∧
      ∀ y : g, φ y = y + ⁅x, y⁆ + (2⁻¹ : F) • ⁅x, ⁅x, y⁆⁆ := by
  let D : Module.End F g := LieAlgebra.ad F g x
  have hD3 : ∀ y : g, D (D (D y)) = 0 := fun y => by
    simpa [D, pow_succ, Module.End.mul_apply] using LinearMap.congr_fun hnil y
  let E : g →ₗ[F] g := LinearMap.id + D + (2⁻¹ : F) • (D ^ 2)
  let Em : g →ₗ[F] g := LinearMap.id - D + (2⁻¹ : F) • (D ^ 2)
  have hE_app : ∀ y : g, E y = y + D y + (2⁻¹ : F) • D (D y) := fun y => by
    simp [E, sq, Module.End.mul_apply]
  have hEm_app : ∀ y : g, Em y = y - D y + (2⁻¹ : F) • D (D y) := fun y => by
    simp [Em, sq, Module.End.mul_apply]
  have hinv1 : ∀ y : g, Em (E y) = y := fun y => by
    simp only [hE_app, hEm_app, map_add, map_smul, hD3, smul_zero, add_zero]
    module
  have hinv2 : ∀ y : g, E (Em y) = y := fun y => by
    simp only [hE_app, hEm_app, map_add, map_sub, map_smul, hD3, smul_zero, add_zero, sub_zero]
    module
  let φ : g ≃ₗ[F] g :=
    { toFun := E, invFun := Em, map_add' := E.map_add, map_smul' := E.map_smul,
      left_inv := hinv1, right_inv := hinv2 }
  have hD_lie : ∀ y z : g, D ⁅y, z⁆ = ⁅D y, z⁆ + ⁅y, D z⁆ := fun y z => leibniz_lie x y z
  have hD2_lie : ∀ y z : g, D (D ⁅y, z⁆) =
      ⁅D (D y), z⁆ + (2 : F) • ⁅D y, D z⁆ + ⁅y, D (D z)⁆ := fun y z => by
    rw [hD_lie, map_add, hD_lie, hD_lie, two_smul]; abel
  have hD3_rel : ∀ y z : g, ⁅D (D y), D z⁆ + ⁅D y, D (D z)⁆ = 0 := fun y z => by
    have h0 : D (D (D ⁅y, z⁆)) = 0 := hD3 ⁅y, z⁆
    rw [hD2_lie, map_add, map_add, map_smul, hD_lie, hD_lie, hD_lie, hD3 y, hD3 z,
      zero_lie, lie_zero, zero_add, add_zero] at h0
    have h3 : (3 : F) • (⁅D (D y), D z⁆ + ⁅D y, D (D z)⁆) = 0 := by
      rw [← h0]; module
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hD4_rel : ∀ y z : g, ⁅D (D y), D (D z)⁆ = 0 := fun y z => by
    have h0 := congrArg D (hD3_rel y z)
    rw [map_zero, map_add, hD_lie, hD_lie, hD3 y, hD3 z, zero_lie, lie_zero, zero_add,
      add_zero, ← two_smul F] at h0
    exact (smul_eq_zero.mp h0).resolve_left (two_ne_zero' F)
  have hlie : ∀ y z : g, φ ⁅y, z⁆ = ⁅φ y, φ z⁆ := fun y z => by
    change E ⁅y, z⁆ = ⁅E y, E z⁆
    rw [hE_app ⁅y, z⁆, hE_app y, hE_app z, hD2_lie, hD_lie]
    simp only [add_lie, lie_add, smul_lie, lie_smul, hD4_rel, smul_zero, add_zero]
    have hrel : (2⁻¹ : F) • ⁅D (D y), D z⁆ + (2⁻¹ : F) • ⁅D y, D (D z)⁆ = 0 := by
      rw [← smul_add, hD3_rel, smul_zero]
    calc ⁅y, z⁆ + (⁅D y, z⁆ + ⁅y, D z⁆) +
          (2⁻¹ : F) • (⁅D (D y), z⁆ + (2 : F) • ⁅D y, D z⁆ + ⁅y, D (D z)⁆)
        = (⁅y, z⁆ + (⁅D y, z⁆ + ⁅y, D z⁆) +
            (2⁻¹ : F) • (⁅D (D y), z⁆ + (2 : F) • ⁅D y, D z⁆ + ⁅y, D (D z)⁆)) +
          ((2⁻¹ : F) • ⁅D (D y), D z⁆ + (2⁻¹ : F) • ⁅D y, D (D z)⁆) := by
          rw [hrel, add_zero]
      _ = _ := by module
  refine ⟨φ, Subgroup.subset_closure ⟨hlie, x, 3, hnil, fun y => ?_⟩, fun y => hE_app y⟩
  change E y = _
  rw [hE_app, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one,
    sq, Module.End.one_apply, Module.End.mul_apply, D]
  norm_num

lemma innerAutGroup_map_lie {F : Type} [Field F] {g : Type} [LieRing g] [LieAlgebra F g]
    {φ : g ≃ₗ[F] g} (hφ : φ ∈ innerAutGroup F g) (y z : g) :
    φ ⁅y, z⁆ = ⁅φ y, φ z⁆ := by
  have : ∀ y z : g, φ ⁅y, z⁆ = ⁅φ y, φ z⁆ :=
    Subgroup.closure_induction (fun ψ hψ y z => hψ.1 y z) (fun _ _ => rfl)
      (fun ψ₁ ψ₂ _ _ h₁ h₂ y z => (congrArg ψ₁ (h₂ y z)).trans (h₁ (ψ₂ y) (ψ₂ z)))
      (fun ψ _ h y z => ψ.injective (by
        have h1 : ψ (ψ⁻¹ ⁅y, z⁆) = ⁅y, z⁆ := ψ.apply_symm_apply _
        have h2 : ψ ⁅ψ⁻¹ y, ψ⁻¹ z⁆ = ⁅y, z⁆ := by
          rw [h]; change ⁅ψ (ψ.symm y), ψ (ψ.symm z)⁆ = _
          rw [ψ.apply_symm_apply, ψ.apply_symm_apply]
        exact h1.trans h2.symm)) hφ
  exact this y z

lemma sl2_weyl_mem_innerAut (F : Type) [Field F] [CharZero F]
    (g : Type) [LieRing g] [LieAlgebra F g] (H E K : g)
    (hE3 : LieAlgebra.ad F g E ^ 3 = 0) (hK3 : LieAlgebra.ad F g (-K) ^ 3 = 0)
    (hHE : ⁅H, E⁆ = (2 : F) • E) (hHK : ⁅H, K⁆ = -(2 : F) • K) (hEK : ⁅E, K⁆ = H) :
    ∃ φ : g ≃ₗ[F] g, φ ∈ innerAutGroup F g ∧ φ H = -H ∧
      ∀ Z : g, ⁅E, Z⁆ = 0 → ⁅K, Z⁆ = 0 → φ Z = Z := by
  obtain ⟨φE, hφE, happE⟩ := expAd3_mem_innerAut F g E hE3
  obtain ⟨φK, hφK, happK⟩ := expAd3_mem_innerAut F g (-K) hK3
  refine ⟨φE * φK * φE, mul_mem (mul_mem hφE hφK) hφE, ?_, fun Z hEZ hKZ => ?_⟩
  · have hEH : ⁅E, H⁆ = -(2 : F) • E := by rw [← lie_skew, hHE, neg_smul]
    have hmKH : ⁅-K, H⁆ = -(2 : F) • K := by rw [neg_lie, ← lie_skew, hHK, neg_neg]
    have hmKE : ⁅-K, E⁆ = H := by rw [neg_lie, ← lie_skew, hEK, neg_neg]
    change φE (φK (φE H)) = -H
    have s1 : φE H = H - (2 : F) • E := by
      rw [happE, hEH, lie_smul, lie_self, smul_zero, smul_zero, add_zero, neg_smul, sub_eq_add_neg]
    have s2 : φK (H - (2 : F) • E) = -H - (2 : F) • E := by
      rw [map_sub, map_smul, happK H, happK E, hmKH, lie_smul, neg_lie, lie_self, neg_zero,
        smul_zero, smul_zero, add_zero, hmKE, hmKH]
      module
    have s3 : φE (-H - (2 : F) • E) = -H := by
      rw [map_sub, map_neg, map_smul, s1, happE E, lie_self, lie_zero, smul_zero, add_zero,
        add_zero]
      module
    rw [s1, s2, s3]
  · have hEfix : φE Z = Z := by rw [happE, hEZ, lie_zero, smul_zero, add_zero, add_zero]
    have hKfix : φK Z = Z := by
      rw [happK, neg_lie, hKZ, neg_zero, lie_zero, smul_zero, add_zero, add_zero]
    change φE (φK (φE Z)) = Z
    rw [hEfix, hKfix, hEfix]

lemma levi_map_of_aM_map {F : Type} [Field F] [CharZero F] {φ : F4 F ≃ₗ[F] F4 F}
    (hφ : φ ∈ innerAutGroup F (F4 F))
    (ha : (aM F).toSubmodule.map (φ : F4 F →ₗ[F] F4 F) = (aM F).toSubmodule) :
    (leviSubalgebra F (F4 F) (aM F)).toSubmodule.map (φ : F4 F →ₗ[F] F4 F) =
      (leviSubalgebra F (F4 F) (aM F)).toSubmodule := by
  have hlie := innerAutGroup_map_lie hφ
  have hlie_inv := innerAutGroup_map_lie (inv_mem hφ)
  have ha_mem : ∀ s ∈ aM F, φ s ∈ aM F ∧ φ.symm s ∈ aM F := fun s hs => by
    refine ⟨?_, ?_⟩
    · change φ s ∈ (aM F).toSubmodule; rw [← ha]; exact ⟨s, hs, rfl⟩
    · have hs' : s ∈ (aM F).toSubmodule.map (φ : F4 F →ₗ[F] F4 F) := ha.symm ▸ hs
      rcases hs' with ⟨t, ht, rfl⟩; simpa using ht
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    intro s hs
    have : ⁅φ (φ.symm s), φ x⁆ = 0 := by rw [← hlie, hx _ (ha_mem s hs).2, map_zero]
    simpa using this
  · intro hy
    refine ⟨φ.symm y, fun s hs => ?_, φ.apply_symm_apply y⟩
    have : ⁅φ.symm (φ s), φ.symm y⁆ = 0 := by
      have h0 : φ⁻¹ ⁅φ s, y⁆ = 0 := by rw [hy _ (ha_mem s hs).1, map_zero]
      rwa [hlie_inv] at h0
    simpa using this

lemma ad_pow3_eq_zero_of_wt (F : Type) [Field F] [CharZero F] (r : F4Root)
    (hno : ∀ idx idx' : F4Idx, f4Wt idx' ≠ f4Wt (.inr r) + (f4Wt (.inr r) + (f4Wt (.inr r) + f4Wt idx))) :
    LieAlgebra.ad F (F4 F) (rootF4 F r) ^ 3 = 0 := by
  apply (f4Basis F).ext; intro idx
  change ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), f4Basis F idx⁆⁆⁆ = 0
  rw [f4Basis_apply]
  set z := ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), f4Vec F idx⁆⁆⁆
  have hz : ∀ k : Fin 4,
      ⁅hF4 F k, z⁆ = ((f4Wt (.inr r) k + (f4Wt (.inr r) k +
        (f4Wt (.inr r) k + f4Wt idx k)) : ℚ) : F) • z := fun k => by
    have h1 := lie_f4_weight F (.inr r) idx k
    have h2 : ⁅hF4 F k, ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), f4Vec F idx⁆⁆⁆ =
        ((f4Wt (.inr r) k + (f4Wt (.inr r) k + f4Wt idx k) : ℚ) : F) •
          ⁅f4Vec F (.inr r), ⁅f4Vec F (.inr r), f4Vec F idx⁆⁆ := by
      rw [leibniz_lie, lie_hF4_vec, h1, smul_lie, lie_smul, ← add_smul]; push_cast; rfl
    dsimp only [z]
    rw [leibniz_lie, lie_hF4_vec, h2, smul_lie, lie_smul, ← add_smul]; push_cast; rfl
  rw [← (f4Basis F).sum_repr z]
  exact Finset.sum_eq_zero fun idx' _ => by
    rw [f4_repr_zero_of_wt_ne F hz idx' (hno idx idx'), zero_smul]

lemma f4Wt_abs_le_one (idx : F4Idx) (k : Fin 4) : -1 ≤ f4Wt idx k ∧ f4Wt idx k ≤ 1 := by
  rcases idx with _ | ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
  · norm_num [f4Wt]
  · by_cases h : k = i <;> cases b <;> norm_num [f4Wt, rootWt, h, bsgn]
  · by_cases h1 : k = p.1.1
    · cases b₁ <;> norm_num [f4Wt, rootWt, h1, bsgn]
    · by_cases h2 : k = p.1.2
      · simp only [f4Wt, rootWt, if_neg h1, if_pos h2, bsgn]; cases b₂ <;> norm_num
      · simp only [f4Wt, rootWt, if_neg h1, if_neg h2]; norm_num
  · cases hm : m k <;> norm_num [f4Wt, rootWt, hm, bsgn]

lemma isRelRankTwo_alpha_weyl (F : Type) [Field F] [CharZero F] :
    SαF4 F ∈ relWeylSet F (F4 F) (aM F) := by
    let rP : F4Root := .inl (1, true)
    let rM : F4Root := .inl (1, false)
    have hE3 : LieAlgebra.ad F (F4 F) (rootF4 F rP) ^ 3 = 0 :=
      ad_pow3_eq_zero_of_wt F rP fun idx idx' heq => by
        have h1 := congrFun heq 1
        have b1 := f4Wt_abs_le_one idx 1
        have b2 := f4Wt_abs_le_one idx' 1
        change f4Wt idx' 1 = 1 + (1 + (1 + f4Wt idx 1)) at h1; linarith
    have hK3 : LieAlgebra.ad F (F4 F) (-(-rootF4 F rM)) ^ 3 = 0 := by
      rw [neg_neg]
      exact ad_pow3_eq_zero_of_wt F rM fun idx idx' heq => by
        have h1 := congrFun heq 1
        have b1 := f4Wt_abs_le_one idx 1
        have b2 := f4Wt_abs_le_one idx' 1
        change f4Wt idx' 1 = -1 + (-1 + (-1 + f4Wt idx 1)) at h1; linarith
    have hHE : ⁅(2 : F) • hF4 F 1, rootF4 F rP⁆ = (2 : F) • rootF4 F rP := by
      rw [smul_lie]; have := lie_hF4_vec F 1 (.inr rP)
      change ⁅hF4 F 1, rootF4 F rP⁆ = ((1 : ℚ) : F) • rootF4 F rP at this
      rw [this, Rat.cast_one, one_smul]
    have hHK : ⁅(2 : F) • hF4 F 1, -rootF4 F rM⁆ = -(2 : F) • (-rootF4 F rM) := by
      rw [smul_lie, lie_neg]
      have := lie_hF4_vec F 1 (.inr rM)
      change ⁅hF4 F 1, rootF4 F rM⁆ = ((-1 : ℚ) : F) • rootF4 F rM at this
      rw [this, Rat.cast_neg, Rat.cast_one, neg_one_smul, neg_neg, neg_smul, smul_neg, neg_neg]
    have hEK : ⁅rootF4 F rP, -rootF4 F rM⁆ = (2 : F) • hF4 F 1 := by
      rw [lie_neg]
      have := lie_root_neg F rP
      rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [rootWt, rP, hk])
        (fun hn => (hn (Finset.mem_univ 1)).elim)] at this
      simpa [rP, rM, rootNeg, oppScale, rootWt, bsgn] using congrArg Neg.neg this
    obtain ⟨φ, hφ, hφH, hφZ⟩ := sl2_weyl_mem_innerAut F (F4 F)
      ((2 : F) • hF4 F 1) (rootF4 F rP) (-rootF4 F rM) hE3 hK3 hHE hHK hEK
    have hφ1 : φ (hF4 F 1) = -hF4 F 1 := by
      rw [map_smul, ← smul_neg] at hφH
      exact smul_right_injective (F4 F) (two_ne_zero' F) hφH
    have hφ0 : φ (hF4 F 0) = hF4 F 0 := hφZ (hF4 F 0)
      (by rw [← lie_skew]; simpa [f4Vec, f4Wt, rootWt, rP] using
        congrArg Neg.neg (lie_hF4_vec F 0 (.inr rP)))
      (by rw [neg_lie, ← lie_skew, neg_neg]; simpa [f4Vec, f4Wt, rootWt, rM] using
        lie_hF4_vec F 0 (.inr rM))
    have hsymm0 : φ.symm (hF4 F 0) = hF4 F 0 := φ.injective (by simp [hφ0])
    have hsymm1 : φ.symm (hF4 F 1) = -hF4 F 1 := φ.injective (by simp [hφ1])
    have ha_inv : ∀ h : aM F, φ.symm h.1 ∈ aM F := by
      rintro ⟨_, c₀, c₁, rfl⟩
      exact ⟨c₀, -c₁, by simp [hsymm0, hsymm1]⟩
    have ha_map : (aM F).toSubmodule.map (φ : F4 F →ₗ[F] F4 F) = (aM F).toSubmodule := by
      ext y; constructor
      · rintro ⟨_, ⟨c₀, c₁, rfl⟩, rfl⟩; exact ⟨c₀, -c₁, by simp [hφ0, hφ1]⟩
      · rintro ⟨c₀, c₁, rfl⟩
        exact ⟨c₀ • hF4 F 0 + (-c₁) • hF4 F 1, ⟨c₀, -c₁, rfl⟩, by simp [hφ0, hφ1]⟩
    refine ⟨φ, hφ, levi_map_of_aM_map hφ ha_map, ha_inv, ha_map, fun γ h => ?_⟩
    rw [aM_decomp h]
    simp only [map_add, map_smul, SαF4, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sub_apply, LinearMap.smul_apply, eps0_h0, eps1_h0,
      eps0_h1, eps1_h1, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, mul_neg]
    have hk0 : (⟨φ.symm (h0M F).1, ha_inv (h0M F)⟩ : aM F) = h0M F := Subtype.ext hsymm0
    have hk1 : (⟨φ.symm (h1M F).1, ha_inv (h1M F)⟩ : aM F) = -h1M F := Subtype.ext hsymm1
    have hsub : ∀ c₀ c₁ : F,
        (⟨φ.symm (c₀ • h0M F + c₁ • h1M F).1, ha_inv _⟩ : aM F) =
          c₀ • ⟨φ.symm (h0M F).1, ha_inv _⟩ + c₁ • ⟨φ.symm (h1M F).1, ha_inv _⟩ :=
      fun c₀ c₁ => Subtype.ext (by simp)
    rw [hsub, hk0, hk1, map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul, mul_neg]
lemma isRelRankTwo_beta_weyl (F : Type) [Field F] [CharZero F] :
    SβF4 F ∈ relWeylSet F (F4 F) (aM F) := by
    let p01 : Pair4 := ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩
    let rP : F4Root := .inr (.inl (p01, true, false))
    let rM : F4Root := .inr (.inl (p01, false, true))
    have hE3 : LieAlgebra.ad F (F4 F) (rootF4 F rP) ^ 3 = 0 :=
      ad_pow3_eq_zero_of_wt F rP fun idx idx' heq => by
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have a0 := f4Wt_abs_le_one idx 0; have a1 := f4Wt_abs_le_one idx 1
        have b0 := f4Wt_abs_le_one idx' 0; have b1 := f4Wt_abs_le_one idx' 1
        change f4Wt idx' 0 = 1 + (1 + (1 + f4Wt idx 0)) at h0; linarith
    have hK3 : LieAlgebra.ad F (F4 F) (-(-rootF4 F rM)) ^ 3 = 0 := by
      rw [neg_neg]
      exact ad_pow3_eq_zero_of_wt F rM fun idx idx' heq => by
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have a0 := f4Wt_abs_le_one idx 0; have a1 := f4Wt_abs_le_one idx 1
        have b0 := f4Wt_abs_le_one idx' 0; have b1 := f4Wt_abs_le_one idx' 1
        change f4Wt idx' 0 = -1 + (-1 + (-1 + f4Wt idx 0)) at h0; linarith
    have hHE : ⁅hF4 F 0 - hF4 F 1, rootF4 F rP⁆ = (2 : F) • rootF4 F rP := by
      rw [sub_lie]
      have a := lie_hF4_vec F 0 (.inr rP); have b := lie_hF4_vec F 1 (.inr rP)
      change ⁅hF4 F 0, rootF4 F rP⁆ = ((1 : ℚ) : F) • rootF4 F rP at a
      change ⁅hF4 F 1, rootF4 F rP⁆ = ((-1 : ℚ) : F) • rootF4 F rP at b
      simp only [Rat.cast_one, Rat.cast_neg, one_smul, neg_one_smul] at a b
      rw [a, b, sub_neg_eq_add, two_smul]
    have hHK : ⁅hF4 F 0 - hF4 F 1, -rootF4 F rM⁆ = -(2 : F) • (-rootF4 F rM) := by
      rw [sub_lie, lie_neg, lie_neg]
      have a := lie_hF4_vec F 0 (.inr rM); have b := lie_hF4_vec F 1 (.inr rM)
      change ⁅hF4 F 0, rootF4 F rM⁆ = ((-1 : ℚ) : F) • rootF4 F rM at a
      change ⁅hF4 F 1, rootF4 F rM⁆ = ((1 : ℚ) : F) • rootF4 F rM at b
      simp only [Rat.cast_one, Rat.cast_neg, one_smul, neg_one_smul] at a b
      rw [a, b]; module
    have hEK : ⁅rootF4 F rP, -rootF4 F rM⁆ = hF4 F 0 - hF4 F 1 := by
      rw [lie_neg]
      have := lie_root_neg F rP
      simp only [rP, rootNeg, Bool.not_true, Bool.not_false, Fin.sum_univ_four, oppScale,
        rootWt, p01, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 4) ≠ 0 from Fin.ne_of_val_ne (by norm_num),
        show (2 : Fin 4) ≠ 1 from Fin.ne_of_val_ne (by norm_num),
        show (3 : Fin 4) ≠ 0 from Fin.ne_of_val_ne (by norm_num),
        show (3 : Fin 4) ≠ 1 from Fin.ne_of_val_ne (by norm_num),
        bsgn] at this
      have hlr := lie_root_neg F rP
      rw [Fin.sum_univ_four] at hlr
      have h0 : oppScale rP * rootWt rP 0 = -1 := by norm_num [oppScale, rootWt, rP, p01, bsgn]
      have h1 : oppScale rP * rootWt rP 1 = 1 := by norm_num [oppScale, rootWt, rP, p01, bsgn]
      have h2 : oppScale rP * rootWt rP 2 = 0 := by
        simp [oppScale, rootWt, rP, p01, Fin.ext_iff]
      have h3 : oppScale rP * rootWt rP 3 = 0 := by
        simp [oppScale, rootWt, rP, p01, Fin.ext_iff]
      rw [h0, h1, h2, h3] at hlr
      change -⁅rootF4 F rP, rootF4 F (rootNeg rP)⁆ = _
      rw [hlr]; simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, neg_one_smul, one_smul,
        zero_smul, add_zero, sub_eq_add_neg]; abel
    obtain ⟨φ, hφ, hφH, hφZ⟩ := sl2_weyl_mem_innerAut F (F4 F)
      (hF4 F 0 - hF4 F 1) (rootF4 F rP) (-rootF4 F rM) hE3 hK3 hHE hHK hEK
    have hφS : φ (hF4 F 0 + hF4 F 1) = hF4 F 0 + hF4 F 1 := hφZ _
      (by
        rw [← lie_skew, add_lie]
        have a := lie_hF4_vec F 0 (.inr rP); have b := lie_hF4_vec F 1 (.inr rP)
        change ⁅hF4 F 0, rootF4 F rP⁆ = ((1 : ℚ) : F) • rootF4 F rP at a
        change ⁅hF4 F 1, rootF4 F rP⁆ = ((-1 : ℚ) : F) • rootF4 F rP at b
        simp only [Rat.cast_one, Rat.cast_neg, one_smul, neg_one_smul] at a b
        rw [a, b]; simp)
      (by
        rw [neg_lie, ← lie_skew, neg_neg, add_lie]
        have a := lie_hF4_vec F 0 (.inr rM); have b := lie_hF4_vec F 1 (.inr rM)
        change ⁅hF4 F 0, rootF4 F rM⁆ = ((-1 : ℚ) : F) • rootF4 F rM at a
        change ⁅hF4 F 1, rootF4 F rM⁆ = ((1 : ℚ) : F) • rootF4 F rM at b
        simp only [Rat.cast_one, Rat.cast_neg, one_smul, neg_one_smul] at a b
        rw [a, b]; simp)
    have hφ0 : φ (hF4 F 0) = hF4 F 1 := by
      have : (2 : F) • φ (hF4 F 0) = (2 : F) • hF4 F 1 := by
        calc (2 : F) • φ (hF4 F 0) = φ (hF4 F 0 + hF4 F 1) + φ (hF4 F 0 - hF4 F 1) := by
              rw [← map_add, two_smul, ← map_add]; congr 1; abel
          _ = (hF4 F 0 + hF4 F 1) + -(hF4 F 0 - hF4 F 1) := by rw [hφS, hφH]
          _ = (2 : F) • hF4 F 1 := by rw [two_smul]; abel
      exact smul_right_injective (F4 F) (two_ne_zero' F) this
    have hφ1 : φ (hF4 F 1) = hF4 F 0 := by
      have : (2 : F) • φ (hF4 F 1) = (2 : F) • hF4 F 0 := by
        calc (2 : F) • φ (hF4 F 1) = φ (hF4 F 0 + hF4 F 1) - φ (hF4 F 0 - hF4 F 1) := by
              rw [← map_sub, two_smul, ← map_add]; congr 1; abel
          _ = (hF4 F 0 + hF4 F 1) - -(hF4 F 0 - hF4 F 1) := by rw [hφS, hφH]
          _ = (2 : F) • hF4 F 0 := by rw [two_smul]; abel
      exact smul_right_injective (F4 F) (two_ne_zero' F) this
    have hsymm0 : φ.symm (hF4 F 0) = hF4 F 1 := φ.injective (by simp [hφ1])
    have hsymm1 : φ.symm (hF4 F 1) = hF4 F 0 := φ.injective (by simp [hφ0])
    have ha_inv : ∀ h : aM F, φ.symm h.1 ∈ aM F := by
      rintro ⟨_, c₀, c₁, rfl⟩
      exact ⟨c₁, c₀, by simp [hsymm0, hsymm1, add_comm]⟩
    have ha_map : (aM F).toSubmodule.map (φ : F4 F →ₗ[F] F4 F) = (aM F).toSubmodule := by
      ext y; constructor
      · rintro ⟨_, ⟨c₀, c₁, rfl⟩, rfl⟩; exact ⟨c₁, c₀, by simp [hφ0, hφ1, add_comm]⟩
      · rintro ⟨c₀, c₁, rfl⟩
        exact ⟨c₁ • hF4 F 0 + c₀ • hF4 F 1, ⟨c₁, c₀, rfl⟩, by simp [hφ0, hφ1, add_comm]⟩
    refine ⟨φ, hφ, levi_map_of_aM_map hφ ha_map, ha_inv, ha_map, fun γ h => ?_⟩
    rw [aM_decomp h]
    have hk0 : (⟨φ.symm (h0M F).1, ha_inv (h0M F)⟩ : aM F) = h1M F := Subtype.ext hsymm0
    have hk1 : (⟨φ.symm (h1M F).1, ha_inv (h1M F)⟩ : aM F) = h0M F := Subtype.ext hsymm1
    have hsub : ∀ c₀ c₁ : F,
        (⟨φ.symm (c₀ • h0M F + c₁ • h1M F).1, ha_inv _⟩ : aM F) =
          c₀ • ⟨φ.symm (h0M F).1, ha_inv _⟩ + c₁ • ⟨φ.symm (h1M F).1, ha_inv _⟩ :=
      fun c₀ c₁ => Subtype.ext (by simp)
    rw [hsub, hk0, hk1]; simp [SβF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1]; ring

lemma isRelRankTwo_F4 (F : Type) [Field F] [CharZero F] :
    IsRelativeRankTwoParabolic F (F4 F) (aM F) (αF4 F) (βF4 F) (SαF4 F) (SβF4 F) := by
  have hα_mk : αF4 F = mkDual F (0, 1) :=
    dual_aM_ext (by simp [αF4, mkDual, eps1_h0]) (by simp [αF4, mkDual, eps1_h1])
  have hβ_mk : βF4 F = mkDual F (2⁻¹, -2⁻¹) :=
    dual_aM_ext (by simp [βF4, mkDual, eps0_h0, eps1_h0]) (by simp [βF4, mkDual, eps0_h1, eps1_h1])
  have hSα_mk : ∀ p : ℚ × ℚ, SαF4 F (mkDual F p) = mkDual F (p.1, -p.2) := fun p =>
    dual_aM_ext (by simp [SαF4, mkDual, eps0_h0, eps1_h0]) (by simp [SαF4, mkDual, eps0_h1, eps1_h1])
  have hSβ_mk : ∀ p : ℚ × ℚ, SβF4 F (mkDual F p) = mkDual F (p.2, p.1) := fun p =>
    dual_aM_ext (by simp [SβF4, mkDual, eps0_h0, eps0_h1, eps1_h0, eps1_h1])
      (by simp [SβF4, mkDual, eps0_h0, eps0_h1, eps1_h0, eps1_h1])
  have hα_weyl := isRelRankTwo_alpha_weyl F
  have hβ_weyl := isRelRankTwo_beta_weyl F
  refine
    { reductive := isReductive_F4 F
      splitToral := ⟨?_, ?_⟩
      fullSplitCenter := ?_
      simplePair := ⟨?_, ?_, ?_, ?_⟩
      refl_alpha := ⟨?_, ?_, ?_⟩
      refl_beta := ⟨?_, ?_, ?_⟩
      preserves_reduced := ?_
      irreducible := ?_
      alpha_mem_weyl := hα_weyl
      beta_mem_weyl := hβ_weyl
      weyl_generated := ?_ }
  · rintro ⟨_, a₀, a₁, rfl⟩ ⟨_, b₀, b₁, rfl⟩
    have hh : ∀ i j : Fin 4, ⁅hF4 F i, hF4 F j⁆ = 0 := fun i j => by
      simpa [f4Vec, f4Wt] using lie_hF4_vec F i (.inl j)
    simp [add_lie, lie_add, smul_lie, lie_smul, hh]
  · refine eq_top_iff.mpr fun x _ => ?_
    rw [← (f4Basis F).sum_repr x]
    exact sum_mem fun idx _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (mkDual F (relWt idx))
        (f4Basis_apply F idx ▸ mem_weightSubspace_f4Vec F idx))
  · intro z hz hcent _
    have hmem_levi : ∀ idx : F4Idx, relWt idx = (0, 0) →
        f4Vec F idx ∈ leviSubalgebra F (F4 F) (aM F) := fun idx h0 s hs => by
      have := mem_weightSubspace_f4Vec F idx ⟨s, hs⟩
      have hmk0 : mkDual F (relWt idx) = 0 := by rw [h0]; simp [mkDual]
      simpa [hmk0] using this
    have hz_wt : ∀ idx : F4Idx, f4Wt idx ≠ 0 → (f4Basis F).repr z idx = 0 := fun idx hne =>
      f4_repr_zero_of_wt_ne F (w := 0) (fun k => by
        fin_cases k
        · simpa using hz (hF4 F 0) (h0M F).2
        · simpa using hz (hF4 F 1) (h1M F).2
        · change ⁅f4Vec F (.inl 2), z⁆ = _; rw [← lie_skew, hcent _ (hmem_levi (.inl 2) rfl)]; simp
        · change ⁅f4Vec F (.inl 3), z⁆ = _; rw [← lie_skew, hcent _ (hmem_levi (.inl 3) rfl)]; simp) idx hne
    have hz_cart : z = ∑ k : Fin 4, (f4Basis F).repr z (.inl k) • hF4 F k := by
      conv_lhs => rw [← (f4Basis F).sum_repr z, Fintype.sum_sum_type]
      have hr : ∀ r : F4Root, (f4Basis F).repr z (.inr r) = 0 := fun r =>
        hz_wt (.inr r) fun e => by
          obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r; exact hk (congrFun e k)
      simp [f4Basis_apply, f4Vec, hr]
    have hkill : ∀ k : Fin 4, k = 2 ∨ k = 3 → (f4Basis F).repr z (.inl k) = 0 := fun k hk => by
      have hrl : relWt (.inr (.inl (k, true))) = (0, 0) := by
        rcases hk with rfl | rfl <;> rfl
      have h0 := hcent _ (hmem_levi (.inr (.inl (k, true))) hrl)
      conv_lhs at h0 => rw [hz_cart, sum_lie]
      simp_rw [smul_lie, lie_hF4_vec] at h0
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [f4Wt, rootWt, hj])
        (fun hn => (hn (Finset.mem_univ k)).elim)] at h0
      simp only [f4Wt, rootWt, ↓reduceIte, bsgn, Rat.cast_one, one_smul] at h0
      simpa [f4Coord_vec] using congrArg (fun u => f4Coord F u (.inr (.inl (k, true)))) h0
    set c₀ := (f4Basis F).repr z (.inl 0)
    set c₁ := (f4Basis F).repr z (.inl 1)
    refine ⟨c₀, c₁, ?_⟩
    exact (hz_cart.trans (Fin.sum_univ_four _)).trans (by
      rw [hkill 2 (Or.inl rfl), hkill 3 (Or.inr rfl), zero_smul, zero_smul, add_zero, add_zero])
  · rw [hα_mk, mem_reducedRelRoots_iff]; exact ⟨(0, 1), by simp [reducedFinset], rfl⟩
  · rw [hβ_mk, mem_reducedRelRoots_iff]; exact ⟨(2⁻¹, -2⁻¹), by simp [reducedFinset], rfl⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (· (h0M F)) hc
    have h1 := congrArg (· (h1M F)) hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, αF4, βF4, LinearMap.sub_apply,
      eps0_h0, eps1_h0, eps0_h1, eps1_h1, smul_eq_mul, mul_zero, mul_one, zero_add,
      sub_zero, zero_sub] at h0 h1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h0).resolve_right (by norm_num)
    have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at h1; exact h1
    intro i; fin_cases i; exact hc0; exact hc1
  · intro γ hγ
    obtain ⟨p, hp, rfl⟩ := (mem_relRoots_iff F γ).mp hγ
    have hpos : ∀ c₁ c₂ : ℕ, (c₁ : F) • αF4 F + (c₂ : F) • βF4 F =
        mkDual F ((2⁻¹ : ℚ) * c₂, (c₁ : ℚ) - (2⁻¹ : ℚ) * c₂) := fun c₁ c₂ => by
      exact dual_aM_ext (by simp [αF4, βF4, mkDual, eps0_h0, eps1_h0]; ring) (by simp [αF4, βF4, mkDual, eps0_h1, eps1_h1]; ring)
    have hneg : ∀ c₁ c₂ : ℕ, -((c₁ : F) • αF4 F + (c₂ : F) • βF4 F) =
        mkDual F (-((2⁻¹ : ℚ) * c₂), -((c₁ : ℚ) - (2⁻¹ : ℚ) * c₂)) := fun c₁ c₂ => by
      rw [hpos]; refine dual_aM_ext (by simp [mkDual, eps0_h0, eps1_h0]) (by simp [mkDual, eps0_h1, eps1_h1])
    simp only [relRootFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, 2, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inr ⟨1, 2, by rw [hneg]; congr 1; norm_num⟩
    · exact Or.inl ⟨1, 0, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inr ⟨1, 0, by rw [hneg]; congr 1; norm_num⟩
    · exact Or.inl ⟨2, 2, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inl ⟨0, 2, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inr ⟨0, 2, by rw [hneg]; congr 1; norm_num⟩
    · exact Or.inr ⟨2, 2, by rw [hneg]; congr 1; norm_num⟩
    · exact Or.inl ⟨1, 1, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inl ⟨0, 1, by rw [hpos]; congr 1; norm_num⟩
    · exact Or.inr ⟨0, 1, by rw [hneg]; congr 1; norm_num⟩
    · exact Or.inr ⟨1, 1, by rw [hneg]; congr 1; norm_num⟩
  · exact dual_aM_ext (by simp [SαF4, αF4, eps1_h0])
      (by simp [SαF4, αF4, eps0_h1, eps1_h1])
  · apply LinearEquiv.ext; intro γ; apply dual_aM_ext
    · change SαF4 F (SαF4 F γ) (h0M F) = γ (h0M F)
      simp [SαF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1]
    · change SαF4 F (SαF4 F γ) (h1M F) = γ (h1M F)
      simp [SαF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1]
  · refine ⟨{ toFun := fun γ => 2 * γ (h1M F)
              map_add' := fun _ _ => by simp [mul_add]
              map_smul' := fun _ _ => by simp [mul_left_comm] }, fun γ => ?_⟩
    exact dual_aM_ext (by simp [SαF4, αF4, eps0_h0, eps1_h0]) (by simp [SαF4, αF4, eps0_h1, eps1_h1]; ring)
  · exact dual_aM_ext (by simp [SβF4, βF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1])
      (by simp [SβF4, βF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1])
  · apply LinearEquiv.ext; intro γ; apply dual_aM_ext
    · change SβF4 F (SβF4 F γ) (h0M F) = γ (h0M F)
      simp [SβF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1]
    · change SβF4 F (SβF4 F γ) (h1M F) = γ (h1M F)
      simp [SβF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1]
  · refine ⟨{ toFun := fun γ => 2 * (γ (h0M F) - γ (h1M F))
              map_add' := fun _ _ => by simp; ring
              map_smul' := fun _ _ => by simp; ring }, fun γ => ?_⟩
    exact dual_aM_ext (by simp [SβF4, βF4, eps0_h0, eps1_h0]; ring) (by simp [SβF4, βF4, eps0_h1, eps1_h1]; ring)
  · intro γ hγ
    obtain ⟨p, hp, rfl⟩ := (mem_reducedRelRoots_iff F γ).mp hγ
    rw [hSα_mk, hSβ_mk, mem_reducedRelRoots_iff, mem_reducedRelRoots_iff]
    refine ⟨⟨(p.1, -p.2), ?_, rfl⟩, ⟨(p.2, p.1), ?_, rfl⟩⟩ <;>
      (simp only [reducedFinset, Finset.mem_insert, Finset.mem_singleton] at hp ⊢;
       rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · intro heq
    have := congrArg (· (h0M F)) heq
    simp [SβF4, αF4, eps0_h0, eps1_h0, eps1_h1] at this
  · let G := Subgroup.closure ({SαF4 F, SβF4 F} :
      Set (Module.Dual F (aM F) ≃ₗ[F] Module.Dual F (aM F)))
    have hW_one : (1 : Module.Dual F (aM F) ≃ₗ[F] Module.Dual F (aM F)) ∈
        relWeylSet F (F4 F) (aM F) :=
      ⟨1, one_mem _, Submodule.map_id _, fun h => h.2, Submodule.map_id _, fun _ _ => rfl⟩
    have hW_mul : ∀ {w₁ w₂}, w₁ ∈ relWeylSet F (F4 F) (aM F) →
        w₂ ∈ relWeylSet F (F4 F) (aM F) → w₁ * w₂ ∈ relWeylSet F (F4 F) (aM F) := by
      rintro w₁ w₂ ⟨φ₁, h₁, hl₁, ha₁, hm₁, hw₁⟩ ⟨φ₂, h₂, hl₂, ha₂, hm₂, hw₂⟩
      refine ⟨φ₁ * φ₂, mul_mem h₁ h₂, ?_, fun h => ha₂ ⟨φ₁.symm h.1, ha₁ h⟩, ?_, fun γ h => ?_⟩
      · change ((leviSubalgebra F (F4 F) (aM F)).toSubmodule.map
          ((φ₁ : F4 F →ₗ[F] F4 F) ∘ₗ (φ₂ : F4 F →ₗ[F] F4 F))) = _
        rw [Submodule.map_comp, hl₂, hl₁]
      · change ((aM F).toSubmodule.map ((φ₁ : F4 F →ₗ[F] F4 F) ∘ₗ (φ₂ : F4 F →ₗ[F] F4 F))) = _
        rw [Submodule.map_comp, hm₂, hm₁]
      · change w₁ (w₂ γ) h = _; rw [hw₁, hw₂]; rfl
    have hW_inv : ∀ {w}, w ∈ relWeylSet F (F4 F) (aM F) → w⁻¹ ∈ relWeylSet F (F4 F) (aM F) := by
      rintro w ⟨φ, hφ, hl, ha, hm, hw⟩
      have ha' : ∀ h : aM F, φ h.1 ∈ aM F := fun h =>
        show φ h.1 ∈ (aM F).toSubmodule from hm ▸ ⟨h.1, h.2, rfl⟩
      have hmap_inv : ∀ (U : Submodule F (F4 F)),
          U.map (φ : F4 F →ₗ[F] F4 F) = U → U.map (φ.symm : F4 F →ₗ[F] F4 F) = U := by
        intro U hU; ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          rw [← hU] at hx; rcases hx with ⟨z, hz, rfl⟩
          change φ.symm (φ z) ∈ U; rwa [φ.symm_apply_apply]
        · intro hy
          exact ⟨φ y, hU ▸ ⟨y, hy, rfl⟩, φ.symm_apply_apply y⟩
      refine ⟨φ.symm, inv_mem hφ, hmap_inv _ hl, ha', hmap_inv _ hm, fun γ h => ?_⟩
      change w.symm γ h = _
      have h1 : w (w.symm γ) ⟨φ h.1, ha' h⟩ =
          (w.symm γ) ⟨φ.symm (φ h.1), ha ⟨φ h.1, ha' h⟩⟩ := hw (w.symm γ) ⟨φ h.1, ha' h⟩
      have h2 : w (w.symm γ) ⟨φ h.1, ha' h⟩ = γ ⟨φ h.1, ha' h⟩ := by rw [w.apply_symm_apply]
      have h3 : (⟨φ.symm (φ h.1), ha ⟨φ h.1, ha' h⟩⟩ : aM F) = h :=
        Subtype.ext (φ.symm_apply_apply h.1)
      rw [h2, h3] at h1
      exact h1.symm
    refine Set.Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
    · exact Subgroup.closure_induction
        (fun s hs => by rcases hs with rfl | rfl; exact hα_weyl; exact hβ_weyl)
        hW_one (fun _ _ _ _ => hW_mul) (fun _ _ => hW_inv) hw
    · rcases hw with ⟨φ, hφ, _, ha, hm, hw⟩
      have hdim_eq : ∀ γ : Module.Dual F (aM F),
          Module.finrank F (weightSubspace F (F4 F) (aM F) (w γ)) =
            Module.finrank F (weightSubspace F (F4 F) (aM F) γ) := fun γ => by
        have hlie := innerAutGroup_map_lie hφ
        have hlie_inv := innerAutGroup_map_lie (inv_mem hφ)
        have hmap : ∀ x ∈ weightSubspace F (F4 F) (aM F) γ,
            φ x ∈ weightSubspace F (F4 F) (aM F) (w γ) := fun x hx h => by
          rw [hw γ h]
          have := congrArg φ (hx ⟨φ.symm h.1, ha h⟩)
          rwa [hlie, φ.apply_symm_apply, map_smul] at this
        have hinv_map : ∀ y ∈ weightSubspace F (F4 F) (aM F) (w γ),
            φ.symm y ∈ weightSubspace F (F4 F) (aM F) γ := fun y hy h => by
          have ha' : φ h.1 ∈ aM F := show φ h.1 ∈ (aM F).toSubmodule from hm ▸ ⟨h.1, h.2, rfl⟩
          have h1 := hy ⟨φ h.1, ha'⟩
          rw [hw γ ⟨φ h.1, ha'⟩] at h1
          have h2 : φ⁻¹ ⁅φ h.1, y⁆ = φ⁻¹ (γ ⟨φ.symm (φ h.1), ha ⟨φ h.1, ha'⟩⟩ • y) :=
            congrArg (φ⁻¹ : F4 F ≃ₗ[F] F4 F) h1
          rw [hlie_inv, map_smul] at h2
          simpa using h2
        let eW : weightSubspace F (F4 F) (aM F) γ ≃ₗ[F]
            weightSubspace F (F4 F) (aM F) (w γ) :=
          { toFun := fun x => ⟨φ x.1, hmap x.1 x.2⟩
            invFun := fun y => ⟨φ.symm y.1, hinv_map y.1 y.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _)
            left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
        exact eW.finrank_eq.symm
      have hmk_e : eps0 F = mkDual F (1, 0) ∧ -eps0 F = mkDual F (-1, 0) ∧
          eps1 F = mkDual F (0, 1) ∧ -eps1 F = mkDual F (0, -1) :=
        ⟨by simp [mkDual],
         dual_aM_ext (by simp [mkDual, eps0_h0]) (by simp [mkDual, eps0_h1]),
         by simp [mkDual],
         dual_aM_ext (by simp [mkDual, eps1_h0]) (by simp [mkDual, eps1_h1])⟩
      have hdim5 : ∀ γ : Module.Dual F (aM F),
          Module.finrank F (weightSubspace F (F4 F) (aM F) γ) = 5 ↔
            γ = eps0 F ∨ γ = -eps0 F ∨ γ = eps1 F ∨ γ = -eps1 F := fun γ => by
        classical
        rw [finrank_weightSubspace, hmk_e.2.1, hmk_e.2.2.2, hmk_e.1, hmk_e.2.2.1]
        by_cases hq : ∃ p : ℚ × ℚ, γ = mkDual F p
        · rcases hq with ⟨p, rfl⟩
          have hfeq : (Finset.univ.filter fun idx : F4Idx => mkDual F (relWt idx) = mkDual F p) =
              Finset.univ.filter fun idx : F4Idx => relWt idx = p := by
            ext idx; simp [(mkDual_inj F).eq_iff]
          rw [hfeq, card_relWt_eq_five_iff]
          simp [(mkDual_inj F).eq_iff]
        · have hc0 : (Finset.univ.filter fun idx : F4Idx => mkDual F (relWt idx) = γ).card = 0 := by
            rw [Finset.card_eq_zero]; ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro e; exact hq ⟨relWt idx, e.symm⟩
          rw [hc0]; constructor
          · intro h; omega
          · rintro (rfl | rfl | rfl | rfl) <;> exact (hq ⟨_, rfl⟩).elim
      have hw0 : w (eps0 F) = eps0 F ∨ w (eps0 F) = -eps0 F ∨
          w (eps0 F) = eps1 F ∨ w (eps0 F) = -eps1 F :=
        (hdim5 _).mp ((hdim_eq _).trans ((hdim5 _).mpr (Or.inl rfl)))
      have hw1 : w (eps1 F) = eps0 F ∨ w (eps1 F) = -eps0 F ∨
          w (eps1 F) = eps1 F ∨ w (eps1 F) = -eps1 F :=
        (hdim5 _).mp ((hdim_eq _).trans ((hdim5 _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
      have hwa : SαF4 F ∈ G := Subgroup.subset_closure (by simp)
      have hwb : SβF4 F ∈ G := Subgroup.subset_closure (by simp)
      have hext : ∀ g₁ g₂ : Module.Dual F (aM F) ≃ₗ[F] Module.Dual F (aM F),
          g₁ (eps0 F) = g₂ (eps0 F) → g₁ (eps1 F) = g₂ (eps1 F) → g₁ = g₂ := by
        intro g₁ g₂ e0 e1; ext γ
        have hγ : γ = γ (h0M F) • eps0 F + γ (h1M F) • eps1 F := by refine dual_aM_ext (by simp [eps0_h0, eps1_h0]) (by simp [eps0_h1, eps1_h1])
        conv_lhs => rw [hγ]; rw [map_add, map_smul, map_smul, e0, e1]
        conv_rhs => rw [hγ]; rw [map_add, map_smul, map_smul]
      have hne01 : eps0 F ≠ eps1 F := fun e => by simpa [eps0_h0, eps1_h0] using congrArg (· (h0M F)) e
      have hne01n : eps0 F ≠ -eps1 F := fun e => by simpa [eps0_h0, eps1_h0] using congrArg (· (h0M F)) e
      have ha0 : SαF4 F (eps0 F) = eps0 F := by
        rw [hmk_e.1, hSα_mk]; norm_num
      have ha1 : SαF4 F (eps1 F) = -eps1 F := by
        rw [hmk_e.2.2.2, hmk_e.2.2.1, hSα_mk]
      have hb0 : SβF4 F (eps0 F) = eps1 F := by
        rw [hmk_e.1, hSβ_mk, hmk_e.2.2.1]
      have hb1 : SβF4 F (eps1 F) = eps0 F := by
        rw [hmk_e.2.2.1, hSβ_mk, hmk_e.1]
      have hbad_neg : ∀ u v : Module.Dual F (aM F), w u = -w v → u ≠ -v → False :=
        fun u v he hne => hne (w.injective (by rw [map_neg, he]))
      rcases hw0 with e0 | e0 | e0 | e0 <;> rcases hw1 with e1 | e1 | e1 | e1
      · exact False.elim (hne01 (w.injective (e0.trans e1.symm)))
      · exact (hbad_neg _ _ (by rw [e0, e1, neg_neg]) hne01n).elim
      · rw [hext w 1 e0 e1]; exact one_mem G
      · rw [hext w (SαF4 F) (e0.trans ha0.symm) (e1.trans ha1.symm)]; exact hwa
      · exact (hbad_neg _ _ (by rw [e0, e1]) hne01n).elim
      · exact False.elim (hne01 (w.injective (e0.trans e1.symm)))
      · rw [hext w (SβF4 F * SαF4 F * SβF4 F)
          (by simp only [e0, LinearEquiv.mul_apply, map_neg, ha1, hb0, hb1])
          (by simp only [e1, LinearEquiv.mul_apply, ha0, hb0, hb1])]
        exact mul_mem (mul_mem hwb hwa) hwb
      · rw [hext w (SαF4 F * SβF4 F * SαF4 F * SβF4 F)
          (by simp only [e0, LinearEquiv.mul_apply, map_neg, ha0, ha1, hb0, hb1])
          (by simp only [e1, LinearEquiv.mul_apply, ha0, ha1, hb0, hb1])]
        exact mul_mem (mul_mem (mul_mem hwa hwb) hwa) hwb
      · rw [hext w (SβF4 F) (e0.trans hb0.symm) (e1.trans hb1.symm)]; exact hwb
      · rw [hext w (SβF4 F * SαF4 F)
          (by simp only [e0, LinearEquiv.mul_apply, ha0, hb0])
          (by simp only [e1, LinearEquiv.mul_apply, map_neg, ha1, hb1])]
        exact mul_mem hwb hwa
      · exact False.elim (hne01 (w.injective (e0.trans e1.symm)))
      · exact (hbad_neg _ _ (by rw [e0, e1, neg_neg]) hne01n).elim
      · rw [hext w (SαF4 F * SβF4 F)
          (by simp only [e0, LinearEquiv.mul_apply, ha1, hb0])
          (by simp only [e1, LinearEquiv.mul_apply, ha0, hb1])]
        exact mul_mem hwa hwb
      · rw [hext w (SαF4 F * SβF4 F * SαF4 F)
          (by simp only [e0, LinearEquiv.mul_apply, ha0, ha1, hb0])
          (by simp only [e1, LinearEquiv.mul_apply, map_neg, ha0, ha1, hb1])]
        exact mul_mem (mul_mem hwa hwb) hwa
      · exact (hbad_neg _ _ (by rw [e0, e1]) hne01n).elim
      · exact False.elim (hne01 (w.injective (e0.trans e1.symm)))

lemma isSimpleLie_of_rootSystem (K : Type) [Field K] [CharZero K]
    (L : Type) [LieRing L] [LieAlgebra K L]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Fin 3 ⊕ ι) K L)
    (wt : ι → Fin 3 → ℚ) (neg : ι → ι) (d : Fin 3 → ℚ)
    (hh : ∀ a₁ a₂ : Fin 3, ⁅b (.inl a₁), b (.inl a₂)⁆ = 0)
    (hhr : ∀ (a : Fin 3) (r : ι), ⁅b (.inl a), b (.inr r)⁆ = (wt r a : K) • b (.inr r))
    (hwt_nz : ∀ r : ι, ∃ a : Fin 3, wt r a ≠ 0)
    (hwt_inj : Function.Injective wt)
    (hwt_bdd : ∀ (r : ι) (a : Fin 3), ∃ n : ℤ, -4 ≤ n ∧ n ≤ 4 ∧ 2 * wt r a = n)
    (haxis : ∀ a : Fin 3, ∃ (r : ι) (s : ℚ), s ≠ 0 ∧ ∀ a' : Fin 3, wt r a' = if a' = a then s else 0)
    (hopp : ∀ r : ι, ∃ s : ℚ, s ≠ 0 ∧
      ⁅b (.inr r), b (.inr (neg r))⁆ = ∑ a : Fin 3, ((s * d a * wt r a : ℚ) : K) • b (.inl a))
    (hspread : ∀ (J : LieIdeal K L),
      (∀ r : ι, b (.inr r) ∈ J → (∑ a : Fin 3, ((d a * wt r a : ℚ) : K) • b (.inl a)) ∈ J) →
      (∀ (u : Fin 3 → ℚ) (r : ι), (∑ a : Fin 3, (u a : K) • b (.inl a)) ∈ J →
        (∑ a : Fin 3, u a * wt r a) ≠ 0 → b (.inr r) ∈ J) →
      (∃ r₀ : ι, b (.inr r₀) ∈ J) → ∀ a : Fin 3, b (.inl a) ∈ J) :
    IsSimpleLie K L := by
  have hnt : Nontrivial L := ⟨⟨b (.inl 0), 0, b.ne_zero (.inl 0)⟩⟩
  refine ⟨hnt, fun J => ?_⟩
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJ (eq_bot_iff.mpr fun x hx => hall x hx)
    let eval : ι → ℚ := fun r => 100 * wt r 0 + 10 * wt r 1 + wt r 2
    have heval_eq : ∀ r : ι, 2 * eval r = 100 * (2 * wt r 0) + 10 * (2 * wt r 1) + 2 * wt r 2 :=
      fun r => by dsimp only [eval]; ring
    have heval_inj : Function.Injective eval := fun r₁ r₂ he => by
      apply hwt_inj; ext a
      obtain ⟨n₀, l₀, u₀, e₀⟩ := hwt_bdd r₁ 0
      obtain ⟨n₁, l₁, u₁, e₁⟩ := hwt_bdd r₁ 1
      obtain ⟨n₂, l₂, u₂, e₂⟩ := hwt_bdd r₁ 2
      obtain ⟨m₀, k₀, v₀, f₀⟩ := hwt_bdd r₂ 0
      obtain ⟨m₁, k₁, v₁, f₁⟩ := hwt_bdd r₂ 1
      obtain ⟨m₂, k₂, v₂, f₂⟩ := hwt_bdd r₂ 2
      have hz : 100 * n₀ + 10 * n₁ + n₂ = 100 * m₀ + 10 * m₁ + m₂ := by
        have hq : (2 : ℚ) * eval r₁ = 2 * eval r₂ := by rw [he]
        rw [heval_eq, heval_eq, e₀, e₁, e₂, f₀, f₁, f₂] at hq
        exact_mod_cast hq
      have hn0 : (n₀ : ℚ) = m₀ := by exact_mod_cast (show n₀ = m₀ by omega)
      have hn1 : (n₁ : ℚ) = m₁ := by exact_mod_cast (show n₁ = m₁ by omega)
      have hn2 : (n₂ : ℚ) = m₂ := by exact_mod_cast (show n₂ = m₂ by omega)
      have hw0 : wt r₁ 0 = wt r₂ 0 := by linarith
      have hw1 : wt r₁ 1 = wt r₂ 1 := by linarith
      have hw2 : wt r₁ 2 = wt r₂ 2 := by linarith
      fin_cases a; exact hw0; exact hw1; exact hw2
    have heval_nz : ∀ r : ι, eval r ≠ 0 := fun r he => by
      obtain ⟨n₀, l₀, u₀, e₀⟩ := hwt_bdd r 0
      obtain ⟨n₁, l₁, u₁, e₁⟩ := hwt_bdd r 1
      obtain ⟨n₂, l₂, u₂, e₂⟩ := hwt_bdd r 2
      have hz : 100 * n₀ + 10 * n₁ + n₂ = 0 := by
        have hq : (2 : ℚ) * eval r = 0 := by rw [he, mul_zero]
        rw [heval_eq, e₀, e₁, e₂] at hq
        exact_mod_cast hq
      have hw0 : wt r 0 = 0 := by
        have : n₀ = 0 := by omega
        rw [this, Int.cast_zero] at e₀; linarith
      have hw1 : wt r 1 = 0 := by
        have : n₁ = 0 := by omega
        rw [this, Int.cast_zero] at e₁; linarith
      have hw2 : wt r 2 = 0 := by
        have : n₂ = 0 := by omega
        rw [this, Int.cast_zero] at e₂; linarith
      obtain ⟨a, ha⟩ := hwt_nz r
      fin_cases a; exact ha hw0; exact ha hw1; exact ha hw2
    let hreg : L := (100 : K) • b (.inl 0) + (10 : K) • b (.inl 1) + b (.inl 2)
    have hhreg_h : ∀ a : Fin 3, ⁅hreg, b (.inl a)⁆ = 0 := fun a => by
      simp [hreg, add_lie, smul_lie, hh]
    have hhreg_r : ∀ r : ι, ⁅hreg, b (.inr r)⁆ = (eval r : K) • b (.inr r) := fun r => by
      simp only [hreg, add_lie, smul_lie, hhr, smul_smul, ← add_smul, eval]; push_cast; rfl
    have hex_root : ∃ r₀ : ι, b (.inr r₀) ∈ J := by
      by_cases hcr : ∃ r₀ : ι, b.repr x (.inr r₀) ≠ 0
      · rcases hcr with ⟨r₀, hr₀⟩
        have hy₀_mem : (∑ r : ι, ((eval r : K) * b.repr x (.inr r)) • b (.inr r)) ∈ J := by
          have heq : ⁅hreg, x⁆ = ∑ r : ι, ((eval r : K) * b.repr x (.inr r)) • b (.inr r) := by
            conv_lhs => rw [← b.sum_repr x, Fintype.sum_sum_type, lie_add, lie_sum, lie_sum]
            simp_rw [lie_smul, hhreg_h, hhreg_r, smul_zero, Finset.sum_const_zero, zero_add,
              smul_smul, mul_comm (b.repr x _)]
          rw [← heq]; exact J.lie_mem hxJ
        have hfilt : ∀ (S : Finset ι) (f : ι → K),
            (∑ r ∈ S, f r • b (.inr r)) ∈ J → r₀ ∈ S →
            (∏ s ∈ S.erase r₀, ((eval r₀ - eval s : ℚ) : K)) • (f r₀ • b (.inr r₀)) ∈ J := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _ _ h; exact (Finset.notMem_empty _ h).elim
          | insert t S ht ih =>
            intro f hmem hrS
            by_cases htr : t = r₀
            · subst htr
              rw [Finset.erase_insert ht]
              rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
              · simpa using hmem
              · have hstep : (∑ r ∈ insert t (S.erase u),
                    (((eval r - eval u : ℚ) : K) * f r) • b (.inr r)) ∈ J := by
                  have hJ' : ⁅hreg, ∑ r ∈ insert t S, f r • b (.inr r)⁆ -
                      (eval u : K) • ∑ r ∈ insert t S, f r • b (.inr r) ∈ J :=
                    sub_mem (J.lie_mem hmem) (J.smul_mem _ hmem)
                  have heq : ⁅hreg, ∑ r ∈ insert t S, f r • b (.inr r)⁆ -
                      (eval u : K) • ∑ r ∈ insert t S, f r • b (.inr r) =
                      ∑ r ∈ insert t (S.erase u),
                        (((eval r - eval u : ℚ) : K) * f r) • b (.inr r) := by
                    rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
                    simp_rw [lie_smul, hhreg_r, smul_smul, mul_comm (f _), ← sub_smul, ← sub_mul]
                    push_cast
                    symm; refine Finset.sum_subset
                      (Finset.insert_subset_insert t (Finset.erase_subset u S)) fun r hr hnr => ?_
                    have hru : r = u := by
                      simp only [Finset.mem_insert, Finset.mem_erase] at hr hnr; tauto
                    subst hru; rw [sub_self, zero_mul, zero_smul]
                  rwa [← heq]
                have hcard_ih : ∀ (T : Finset ι), t ∉ T → ∀ (g : ι → K),
                    (∑ r ∈ insert t T, g r • b (.inr r)) ∈ J →
                    (∏ s ∈ T, ((eval t - eval s : ℚ) : K)) • (g t • b (.inr t)) ∈ J := by
                  intro T; induction T using Finset.induction_on with
                  | empty => intro _ g hg; simpa using hg
                  | insert v T hv ihT =>
                    intro hnt g hg
                    have htv : t ≠ v := fun e => hnt (e ▸ Finset.mem_insert_self v T)
                    have hnt' : t ∉ T := fun m => hnt (Finset.mem_insert_of_mem m)
                    have hJ' : ⁅hreg, ∑ r ∈ insert t (insert v T), g r • b (.inr r)⁆ -
                        (eval v : K) • ∑ r ∈ insert t (insert v T), g r • b (.inr r) ∈ J :=
                      sub_mem (J.lie_mem hg) (J.smul_mem _ hg)
                    have heq : ⁅hreg, ∑ r ∈ insert t (insert v T), g r • b (.inr r)⁆ -
                        (eval v : K) • ∑ r ∈ insert t (insert v T), g r • b (.inr r) =
                        ∑ r ∈ insert t T, (((eval r - eval v : ℚ) : K) * g r) • b (.inr r) := by
                      rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
                      simp_rw [lie_smul, hhreg_r, smul_smul, mul_comm (g _), ← sub_smul, ← sub_mul]
                      push_cast
                      symm; refine Finset.sum_subset
                        (Finset.insert_subset_insert t (Finset.subset_insert v T))
                        fun r hr hnr => ?_
                      have hrv : r = v := by simp only [Finset.mem_insert] at hr hnr; tauto
                      subst hrv; rw [sub_self, zero_mul, zero_smul]
                    rw [heq] at hJ'
                    have hres := ihT hnt' _ hJ'
                    rw [Finset.prod_insert hv]
                    simp only [smul_smul] at hres ⊢
                    convert hres using 2; ring
                exact hcard_ih S ht f hmem
            · have hrS' : r₀ ∈ S := (Finset.mem_insert.mp hrS).resolve_left (Ne.symm htr)
              have hJ' : ⁅hreg, ∑ r ∈ insert t S, f r • b (.inr r)⁆ -
                  (eval t : K) • ∑ r ∈ insert t S, f r • b (.inr r) ∈ J :=
                sub_mem (J.lie_mem hmem) (J.smul_mem _ hmem)
              have heq : ⁅hreg, ∑ r ∈ insert t S, f r • b (.inr r)⁆ -
                  (eval t : K) • ∑ r ∈ insert t S, f r • b (.inr r) =
                  ∑ r ∈ S, (((eval r - eval t : ℚ) : K) * f r) • b (.inr r) := by
                rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
                simp_rw [lie_smul, hhreg_r, smul_smul, mul_comm (f _), ← sub_smul, ← sub_mul]
                push_cast
                rw [Finset.sum_insert ht, sub_self, zero_mul, zero_smul, zero_add]
              rw [heq] at hJ'
              have hres := ih _ hJ' hrS'
              have hnt' : t ∉ S.erase r₀ := fun m => ht (Finset.mem_of_mem_erase m)
              have her : (insert t S).erase r₀ = insert t (S.erase r₀) :=
                Finset.erase_insert_of_ne htr
              rw [her, Finset.prod_insert hnt', smul_smul]
              rw [smul_smul] at hres
              convert hres using 2; ring
        have hgot := hfilt Finset.univ (fun r => (eval r : K) * b.repr x (.inr r))
          hy₀_mem (Finset.mem_univ r₀)
        rw [smul_smul] at hgot
        have hprod_ne : (∏ s ∈ Finset.univ.erase r₀, ((eval r₀ - eval s : ℚ) : K)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun s hs => by
            exact_mod_cast sub_ne_zero.mpr fun e =>
              (Finset.mem_erase.mp hs).1 (heval_inj e).symm
        have hc_ne : (∏ s ∈ Finset.univ.erase r₀, ((eval r₀ - eval s : ℚ) : K)) *
            ((eval r₀ : K) * b.repr x (.inr r₀)) ≠ 0 :=
          mul_ne_zero hprod_ne (mul_ne_zero (by exact_mod_cast heval_nz r₀) hr₀)
        have hres := J.smul_mem ((∏ s ∈ Finset.univ.erase r₀, ((eval r₀ - eval s : ℚ) : K)) *
          ((eval r₀ : K) * b.repr x (.inr r₀)))⁻¹ hgot
        rw [inv_smul_smul₀ hc_ne] at hres; exact ⟨r₀, hres⟩
      · push Not at hcr
        have hxc : x = ∑ a : Fin 3, b.repr x (.inl a) • b (.inl a) := by
          conv_lhs => rw [← b.sum_repr x, Fintype.sum_sum_type]
          simp [hcr]
        obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, b.repr x (.inl a₀) ≠ 0 := by
          by_contra hall; push Not at hall; apply hx0; rw [hxc]; simp [hall]
        obtain ⟨r₀, s, hs, hwt_r₀⟩ := haxis a₀
        have hbr : ⁅x, b (.inr r₀)⁆ = (b.repr x (.inl a₀) * (s : K)) • b (.inr r₀) := by
          conv_lhs => rw [hxc]
          rw [sum_lie]; simp_rw [smul_lie, hhr, hwt_r₀]
          rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha])
            (fun hn => (hn (Finset.mem_univ a₀)).elim), if_pos rfl, smul_smul]
        have hmem : (b.repr x (.inl a₀) * (s : K)) • b (.inr r₀) ∈ J := by
          rw [← hbr]; rw [← lie_skew]; exact neg_mem (J.lie_mem hxJ)
        have hc_ne : b.repr x (.inl a₀) * (s : K) ≠ 0 :=
          mul_ne_zero ha₀ (by exact_mod_cast hs)
        have hres := J.smul_mem (b.repr x (.inl a₀) * (s : K))⁻¹ hmem
        rw [inv_smul_smul₀ hc_ne] at hres; exact ⟨r₀, hres⟩
    have hall_h : ∀ a : Fin 3, b (.inl a) ∈ J := hspread J
      (fun r hr => by
        obtain ⟨s, hs, hop⟩ := hopp r
        have hm : ⁅b (.inr (neg r)), b (.inr r)⁆ ∈ J := J.lie_mem hr
        rw [← lie_skew, hop] at hm
        have hm' := J.smul_mem ((s : K)⁻¹) (neg_mem hm)
        rw [neg_neg, Finset.smul_sum] at hm'
        have hsK : (s : K) ≠ 0 := by exact_mod_cast hs
        have hsum_eq : (∑ a : Fin 3, (s : K)⁻¹ • ((s * d a * wt r a : ℚ) : K) • b (.inl a)) =
            ∑ a : Fin 3, ((d a * wt r a : ℚ) : K) • b (.inl a) :=
          Finset.sum_congr rfl fun a _ => by
            rw [smul_smul]; congr 1; push_cast; field_simp [hsK]
        rwa [hsum_eq] at hm')
      (fun u r hu hnz => by
        have hm : ⁅∑ a : Fin 3, (u a : K) • b (.inl a), b (.inr r)⁆ ∈ J := by
          rw [← lie_skew]; exact neg_mem (J.lie_mem hu)
        rw [sum_lie] at hm
        simp_rw [smul_lie, hhr, smul_smul, ← Finset.sum_smul] at hm
        have hc_ne : (∑ a : Fin 3, (u a : K) * (wt r a : K)) ≠ 0 := by exact_mod_cast hnz
        have hres := J.smul_mem (∑ a : Fin 3, (u a : K) * (wt r a : K))⁻¹ hm
        rwa [inv_smul_smul₀ hc_ne] at hres)
      hex_root
    have hall_r : ∀ r : ι, b (.inr r) ∈ J := fun r => by
      obtain ⟨a, ha⟩ := hwt_nz r
      have hm : (wt r a : K) • b (.inr r) ∈ J := by
        rw [← hhr, ← lie_skew]; exact neg_mem (J.lie_mem (hall_h a))
      have haK : (wt r a : K) ≠ 0 := by exact_mod_cast ha
      have hres := J.smul_mem ((wt r a : K)⁻¹) hm
      rwa [inv_smul_smul₀ haK] at hres
    refine eq_top_iff.mpr fun y _ => ?_
    rw [← b.sum_repr y, Fintype.sum_sum_type]
    exact add_mem (sum_mem fun a _ => J.smul_mem _ (hall_h a))
      (sum_mem fun r _ => J.smul_mem _ (hall_r r))

noncomputable def f4Struct (p q t : F4Idx) : ℚ :=
  f4Coord ℚ ⁅f4Vec ℚ p, f4Vec ℚ q⁆ t

lemma soForm_eq_rat (F : Type) [Field F] [CharZero F] (i j : Fin 9) :
    soForm F i j = (soForm ℚ i j : F) := by
  dsimp only [soForm, Matrix.of_apply]
  by_cases h : i = dualV j
  · rw [if_pos h, if_pos h]; fin_cases j <;> norm_num [dscale]
  · rw [if_neg h, if_neg h]; norm_num

def ratMapSo9 (F : Type) [Field F] [CharZero F] (A : So9 ℚ) : So9 F :=
  ⟨Matrix.of fun i j => (A.1 i j : F), by
    change (Matrix.of fun i j => (A.1 i j : F))ᵀ * soForm F +
      soForm F * (Matrix.of fun i j => (A.1 i j : F)) = 0
    ext i j
    have hij := congrFun (congrFun A.2 i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.zero_apply, soForm_eq_rat F] at hij ⊢
    exact_mod_cast hij⟩

lemma ratMapF4_lie (F : Type) [Field F] [CharZero F] (x y : F4 ℚ) :
    (ratMapSo9 F ⁅x, y⁆.1, fun m => (⁅x, y⁆.2 m : F)) =
      (⁅(ratMapSo9 F x.1, fun m => (x.2 m : F)),
        (ratMapSo9 F y.1, fun m => (y.2 m : F))⁆ : F4 F) := by
  have hdsc : ∀ u : Fin 9, dscale F u = (dscale ℚ u : F) := fun u => by
    fin_cases u <;> norm_num [dscale]
  have hsf := soForm_eq_rat F
  have hsgen : ∀ u w i j : Fin 9, soGenMat F u w i j = (soGenMat ℚ u w i j : F) :=
    fun u w i j => by simp only [soGenMat, Matrix.of_apply, hsf]; split_ifs <;> push_cast <;> rfl
  have hgam : ∀ (v : Fin 9) (q p : Mask), gamma F v q p = (gamma ℚ v q p : F) := fun v q p => by
    dsimp only [gamma, Matrix.of_apply, gammaApp]
    cases v9Kind v with
    | zero => dsimp only; by_cases hqp : q = p <;> simp [hqp]
    | pin k b =>
      dsimp only
      by_cases hqk : q k = !b
      · rw [if_pos hqk, if_pos hqk]; by_cases hqp : mflip q k = p <;> simp [hqp]
      · rw [if_neg hqk, if_neg hqk]; simp
  have hrp : ∀ (u w : Fin 9) (q p : Mask), rhoPair F u w q p = (rhoPair ℚ u w q p : F) :=
    fun u w q p => by
      simp only [rhoPair, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, hgam, smul_eq_mul]
      push_cast; rfl
  have hjf : ∀ a b : Spin16 ℚ,
      jForm F (fun m => (a m : F)) (fun m => (b m : F)) = (jForm ℚ a b : F) := fun a b => by
    simp [jForm]
  have hrho : ∀ (A : So9 ℚ) (q p : Mask),
      rhoMat F (ratMapSo9 F A) q p = (rhoMat ℚ A q p : F) := fun A q p => by
    simp only [rhoMat, ratMapSo9, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.of_apply, hdsc, hsf, hrp, smul_eq_mul]
    push_cast; rfl
  have hsbr : ∀ (a b : Spin16 ℚ) (i j : Fin 9),
      (sbracket F (fun m => (a m : F)) (fun m => (b m : F))).1 i j =
        ((sbracket ℚ a b).1 i j : F) := fun a b i j => by
    have hmv : ∀ (u w : Fin 9),
        (rhoPair F u w).mulVec (fun m => (a m : F)) =
          fun q => (((rhoPair ℚ u w).mulVec a) q : F) := fun u w => by
      ext q; simp [Matrix.mulVec, dotProduct, hrp]
    simp only [sbracket, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Matrix.smul_apply,
      Matrix.sum_apply, soGen, smul_eq_mul, hdsc, hmv, hjf, hsgen]
    push_cast; rfl
  refine Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_)) (funext fun m => ?_)
  · change (((x.1.1 * y.1.1 - y.1.1 * x.1.1) i j + (sbracket ℚ x.2 y.2).1 i j : ℚ) : F) =
      ((ratMapSo9 F x.1).1 * (ratMapSo9 F y.1).1 -
        (ratMapSo9 F y.1).1 * (ratMapSo9 F x.1).1) i j +
      (sbracket F (fun q => (x.2 q : F)) (fun q => (y.2 q : F))).1 i j
    rw [hsbr]; simp [ratMapSo9, Matrix.mul_apply]
  · change (((rhoMat ℚ x.1).mulVec y.2 m - (rhoMat ℚ y.1).mulVec x.2 m : ℚ) : F) =
      (rhoMat F (ratMapSo9 F x.1)).mulVec (fun q => (y.2 q : F)) m -
      (rhoMat F (ratMapSo9 F y.1)).mulVec (fun q => (x.2 q : F)) m
    simp [Matrix.mulVec, dotProduct, hrho]

lemma lie_f4Vec_struct (F : Type) [Field F] [CharZero F] (p q : F4Idx) :
    ⁅f4Vec F p, f4Vec F q⁆ = ∑ t : F4Idx, (f4Struct p q t : F) • f4Vec F t := by
  have hvec : ∀ idx : F4Idx,
      (ratMapSo9 F (f4Vec ℚ idx).1, fun m => ((f4Vec ℚ idx).2 m : F)) = f4Vec F idx := by
    have hsf := soForm_eq_rat F
    intro idx
    rcases idx with k | ⟨i, b⟩ | ⟨pr, b₁, b₂⟩ | m
    · refine Prod.ext (Subtype.ext (Matrix.ext fun a c => ?_)) (funext fun _ => by simp [f4Vec, hF4])
      simp only [ratMapSo9, f4Vec, hF4, soGen, soGenMat, SetLike.val_smul, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, hsf]; split_ifs <;> push_cast <;> rfl
    · refine Prod.ext (Subtype.ext (Matrix.ext fun a c => ?_)) (funext fun _ => by simp [f4Vec, rootF4])
      simp only [ratMapSo9, f4Vec, rootF4, soGen, soGenMat, SetLike.val_smul, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, hsf]; split_ifs <;> push_cast <;> rfl
    · refine Prod.ext (Subtype.ext (Matrix.ext fun a c => ?_)) (funext fun _ => by simp [f4Vec, rootF4])
      simp only [ratMapSo9, f4Vec, rootF4, soGen, soGenMat, SetLike.val_smul, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, hsf]; split_ifs <;> push_cast <;> rfl
    · refine Prod.ext (Subtype.ext (Matrix.ext fun _ _ => by simp [ratMapSo9, f4Vec, rootF4]))
        (funext fun q => by dsimp only [f4Vec, rootF4]; by_cases h : q = m <;> simp [h])
  have hcoord : ∀ (z : F4 ℚ) (t : F4Idx),
      f4Coord F (ratMapSo9 F z.1, fun m => (z.2 m : F)) t = (f4Coord ℚ z t : F) := by
    intro z t
    rcases t with k | ⟨i, b⟩ | ⟨pr, b₁, b₂⟩ | m <;> simp [f4Coord, ratMapSo9]
  apply f4Coord_injective F; ext t
  rw [← hvec p, ← hvec q, ← ratMapF4_lie, hcoord, map_sum]
  simp [f4Coord_vec, f4Struct]

noncomputable def f4BaseChange (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] : K ⊗[F] F4 F →ₗ[K] F4 K :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c => c • (f4Basis F).constr F (fun idx => f4Vec K idx)
      map_add' := fun a b => LinearMap.ext fun _ => add_smul a b _
      map_smul' := fun a b => LinearMap.ext fun _ => mul_smul a b _ }

lemma f4BaseChange_tmul_vec (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] (c : K) (idx : F4Idx) :
    f4BaseChange F K (c ⊗ₜ[F] f4Vec F idx) = c • f4Vec K idx := by
  change c • ((f4Basis F).constr F (fun j => f4Vec K j)) (f4Vec F idx) = _
  rw [← f4Basis_apply, Module.Basis.constr_basis]

lemma f4BaseChange_map_lie (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] (u v : K ⊗[F] F4 F) :
    f4BaseChange F K ⁅u, v⁆ = ⁅f4BaseChange F K u, f4BaseChange F K v⁆ := by
  have htmul_f : ∀ (c : K) (x : F4 F),
      f4BaseChange F K (c ⊗ₜ[F] x) =
        ∑ idx : F4Idx, (c * algebraMap F K ((f4Basis F).repr x idx)) • f4Vec K idx := by
    intro c x
    conv_lhs => rw [← (f4Basis F).sum_repr x]
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [f4Basis_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      f4BaseChange_tmul_vec, Algebra.smul_def, mul_comm]
  have htmul : ∀ (c₁ c₂ : K) (x₁ x₂ : F4 F),
      f4BaseChange F K ((c₁ * c₂) ⊗ₜ[F] ⁅x₁, x₂⁆) =
        ⁅f4BaseChange F K (c₁ ⊗ₜ[F] x₁), f4BaseChange F K (c₂ ⊗ₜ[F] x₂)⁆ := by
    intro c₁ c₂ x₁ x₂
    have hmap : ∀ q : ℚ, algebraMap F K (q : F) = (q : K) := map_ratCast (algebraMap F K)
    rw [htmul_f c₁ x₁, htmul_f c₂ x₂]
    conv_lhs => rw [← (f4Basis F).sum_repr x₁, ← (f4Basis F).sum_repr x₂]
    simp_rw [f4Basis_apply, sum_lie, lie_sum, smul_lie, lie_smul, lie_f4Vec_struct,
      Finset.smul_sum, smul_smul, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', f4BaseChange_tmul_vec,
      Algebra.smul_def, map_mul, map_mul, hmap]; congr 1; ring
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [show ⁅(0 : K ⊗[F] F4 F), v⁆ = 0 from zero_lie v, map_zero, zero_lie]
  | add u₁ u₂ h₁ h₂ =>
    rw [show ⁅u₁ + u₂, v⁆ = ⁅u₁, v⁆ + ⁅u₂, v⁆ from add_lie u₁ u₂ v,
      map_add, map_add, add_lie, h₁, h₂]
  | tmul c₁ x₁ =>
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [show ⁅c₁ ⊗ₜ[F] x₁, (0 : K ⊗[F] F4 F)⁆ = 0 from lie_zero (c₁ ⊗ₜ[F] x₁),
        map_zero, lie_zero]
    | add v₁ v₂ h₁ h₂ =>
      rw [show ⁅c₁ ⊗ₜ[F] x₁, v₁ + v₂⁆ = ⁅c₁ ⊗ₜ[F] x₁, v₁⁆ + ⁅c₁ ⊗ₜ[F] x₁, v₂⁆ from
        lie_add (c₁ ⊗ₜ[F] x₁) v₁ v₂, map_add, map_add, lie_add, h₁, h₂]
    | tmul c₂ x₂ => exact htmul c₁ c₂ x₁ x₂

lemma subalg_isSimple_spread {F : Type} [Field F] {G : Type} [LieRing G] [LieAlgebra F G]
    (S M : LieSubalgebra F G) (hSM : ∀ z : S, z.1 ∈ M)
    (hsimp : IsSimpleLie F S)
    {x₀ : S} (hx₀_ne : x₀ ≠ 0) (hx₀_mem : (⟨x₀.1, hSM x₀⟩ : M) ∈ LieAlgebra.derivedSeries F M 1)
    (y : S) : (⟨y.1, hSM y⟩ : M) ∈ LieAlgebra.derivedSeries F M 1 := by
  let M' := LieAlgebra.derivedSeries F M 1
  let J : LieIdeal F S :=
    { carrier := {z | (⟨z.1, hSM z⟩ : M) ∈ M'}
      add_mem' := fun {u v} hu hv => M'.add_mem hu hv
      zero_mem' := M'.zero_mem
      smul_mem' := fun c {u} hu => M'.smul_mem c hu
      lie_mem := fun {u v} _ => by
        change (⟨(⁅u, v⁆ : S).1, hSM ⁅u, v⁆⟩ : M) ∈ M'
        have heq : (⟨(⁅u, v⁆ : S).1, hSM ⁅u, v⁆⟩ : M) = ⁅(⟨u.1, hSM u⟩ : M), (⟨v.1, hSM v⟩ : M)⁆ :=
          Subtype.ext rfl
        rw [heq]; exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _) }
  have hJne : J ≠ ⊥ := fun hb => hx₀_ne (by have : x₀ ∈ J := hx₀_mem; rwa [hb] at this)
  have hJtop : J = ⊤ := (hsimp.2 J).resolve_left hJne
  exact show y ∈ J from hJtop.symm ▸ trivial

lemma subalg_smul_lie_mem_derived {F : Type} [Field F] {G : Type} [LieRing G] [LieAlgebra F G]
    (M : LieSubalgebra F G) {a b : G} (ha : a ∈ M) (hb : b ∈ M) {c : F} (hc : c ≠ 0)
    (hbr : ⁅a, b⁆ = c • b) :
    (⟨b, hb⟩ : M) ∈ LieAlgebra.derivedSeries F M 1 := by
  have hm := (LieAlgebra.derivedSeries F M 1).smul_mem c⁻¹
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨a, ha⟩ : M))
      (LieSubmodule.mem_top (⟨b, hb⟩ : M)))
  have heq : c⁻¹ • ⁅(⟨a, ha⟩ : M), (⟨b, hb⟩ : M)⁆ = ⟨b, hb⟩ :=
    Subtype.ext (by change c⁻¹ • ⁅a, b⁆ = b; rw [hbr, inv_smul_smul₀ hc])
  rwa [heq] at hm

lemma subalg_derived_subset {F : Type} [Field F] {G : Type} [LieRing G] [LieAlgebra F G]
    (S M : LieSubalgebra F G) (hlie : ∀ u v : M, ⁅u.1, v.1⁆ ∈ S)
    {m : M} (hm : m ∈ LieAlgebra.derivedSeries F M 1) : m.1 ∈ S := by
  let Nsub : LieIdeal F M :=
    { carrier := {w : M | w.1 ∈ S}
      add_mem' := fun {u v} hu hv => S.add_mem hu hv
      zero_mem' := S.zero_mem
      smul_mem' := fun c {u} hu => S.smul_mem c hu
      lie_mem := fun {u v} _ => hlie u v }
  have hle : LieAlgebra.derivedSeries F M 1 ≤ Nsub := by
    change ⁅(⊤ : LieIdeal F M), (⊤ : LieIdeal F M)⁆ ≤ Nsub
    rw [LieSubmodule.lie_le_iff]
    exact fun u _ v _ => hlie u v
  exact hle hm

lemma f4_z_decomp (F : Type) [Field F] [CharZero F] (z0 : Fin 4 → ℚ) (hz0_nz : ∃ k, z0 k ≠ 0)
    (w : F4 F) (hw : ⁅∑ k : Fin 4, (z0 k : F) • hF4 F k, w⁆ = 0) :
    ∃ (c : F) (y : F4 F),
      (⁅∑ k : Fin 4, (z0 k : F) • hF4 F k, y⁆ = 0 ∧
        ∑ k : Fin 4, (z0 k : F) * (f4Basis F).repr y (.inl k) = 0) ∧
      w = c • (∑ k : Fin 4, (z0 k : F) • hF4 F k) + y := by
  obtain ⟨k₀, hk₀⟩ := hz0_nz
  have hnorm : (∑ k : Fin 4, (z0 k : F) * (z0 k : F)) ≠ 0 := by
    have hpos : (0 : ℚ) < ∑ k : Fin 4, z0 k * z0 k :=
      Finset.sum_pos' (fun k _ => mul_self_nonneg _)
        ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
    exact_mod_cast hpos.ne'
  let c : F := (∑ k : Fin 4, (z0 k : F) * (f4Basis F).repr w (.inl k)) *
    (∑ k : Fin 4, (z0 k : F) * (z0 k : F))⁻¹
  let zw : F4 F := ∑ k : Fin 4, (z0 k : F) • hF4 F k
  have hzw_rep : ∀ k : Fin 4, (f4Basis F).repr zw (.inl k) = (z0 k : F) := fun k => by
    simp [zw, map_sum, map_smul, f4Basis_repr,
      show ∀ j, hF4 F j = f4Vec F (.inl j) from fun _ => rfl, f4Coord_vec]
  refine ⟨c, w - c • zw, ⟨?_, ?_⟩, by simp [zw]⟩
  · rw [lie_sub, hw, lie_smul, lie_self, smul_zero, sub_zero]
  · simp_rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hzw_rep,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
      mul_comm (z0 _ : F) c, mul_assoc, ← Finset.mul_sum]
    simp [c, inv_mul_cancel_right₀ hnorm]

lemma isSimpleLie_of_linearEquiv {K : Type} [Field K]
    {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ[K] L₂) (hlie : ∀ u v : L₁, e ⁅u, v⁆ = ⁅e u, e v⁆)
    (h₂ : IsSimpleLie K L₂) : IsSimpleLie K L₁ := by
  have : Nontrivial L₂ := h₂.1
  refine ⟨e.toEquiv.nontrivial, fun I => ?_⟩
  let IK : LieIdeal K L₂ :=
    { carrier := {y | e.symm y ∈ I}
      add_mem' := fun {a b} ha hb => show e.symm (a + b) ∈ I from (map_add e.symm a b) ▸ I.add_mem ha hb
      zero_mem' := show e.symm 0 ∈ I from (map_zero e.symm) ▸ I.zero_mem
      smul_mem' := fun c {a} ha => show e.symm (c • a) ∈ I from (map_smul e.symm c a) ▸ I.smul_mem c ha
      lie_mem := fun {a b} hb => show e.symm ⁅a, b⁆ ∈ I by
        have h : e.symm ⁅a, b⁆ = ⁅e.symm a, e.symm b⁆ :=
          e.injective (by rw [e.apply_symm_apply, hlie, e.apply_symm_apply, e.apply_symm_apply])
        rw [h]; exact I.lie_mem hb }
  rcases h₂.2 IK with hb | ht
  · left; refine eq_bot_iff.mpr fun u hu => ?_
    have hm : e u ∈ IK := by change e.symm (e u) ∈ I; rwa [e.symm_apply_apply]
    rw [hb] at hm; exact e.injective (hm.trans (map_zero e).symm)
  · right; refine eq_top_iff.mpr fun u _ => ?_
    have hm : e u ∈ IK := ht.symm ▸ trivial
    change e.symm (e u) ∈ I at hm; rwa [e.symm_apply_apply] at hm

lemma baseChange_map_lie {F K : Type} [Field F] [Field K] [Algebra F K]
    {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (f : L₁ →ₗ⁅F⁆ L₂) (u v : K ⊗[F] L₁) :
    f.toLinearMap.baseChange K ⁅u, v⁆ =
      ⁅f.toLinearMap.baseChange K u, f.toLinearMap.baseChange K v⁆ := by
  induction u using TensorProduct.induction_on with
  | zero => rw [show ⁅(0 : K ⊗[F] L₁), v⁆ = 0 from zero_lie v, map_zero, zero_lie]
  | add u₁ u₂ h₁ h₂ =>
    rw [show ⁅u₁ + u₂, v⁆ = ⁅u₁, v⁆ + ⁅u₂, v⁆ from add_lie u₁ u₂ v,
      map_add, map_add, add_lie, h₁, h₂]
  | tmul c₁ x₁ =>
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [show ⁅c₁ ⊗ₜ[F] x₁, (0 : K ⊗[F] L₁)⁆ = 0 from lie_zero _, map_zero, lie_zero]
    | add v₁ v₂ h₁ h₂ =>
      rw [show ⁅c₁ ⊗ₜ[F] x₁, v₁ + v₂⁆ = ⁅c₁ ⊗ₜ[F] x₁, v₁⁆ + ⁅c₁ ⊗ₜ[F] x₁, v₂⁆ from
        lie_add _ v₁ v₂, map_add, map_add, lie_add, h₁, h₂]
    | tmul c₂ x₂ =>
      change (c₁ * c₂) ⊗ₜ[F] f ⁅x₁, x₂⁆ = (c₁ * c₂) ⊗ₜ[F] ⁅f x₁, f x₂⁆
      rw [f.map_lie]

lemma basis_equiv_sub_eq {K I V W U : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (b₁ : Module.Basis I K V) (b₂ : Module.Basis I K W)
    (sub : W →ₗ[K] U) (f : V →ₗ[K] U) (h : ∀ s : I, f (b₁ s) = sub (b₂ s)) (u : V) :
    sub ((b₁.equiv b₂ (Equiv.refl I)) u) = f u := by
  have heq : sub.comp (b₁.equiv b₂ (Equiv.refl I)).toLinearMap = f := b₁.ext fun s => by
    change sub ((b₁.equiv b₂ (Equiv.refl I)) (b₁ s)) = f (b₁ s)
    rw [b₁.equiv_apply, Equiv.refl_apply, h]
  exact congrArg (· u) heq

lemma levi_derived_absSimple_dim21 (F : Type) [Field F] [CharZero F]
    (γ : Module.Dual F (aM F))
    (z0 : Fin 4 → ℚ) (hz0_nz : ∃ k : Fin 4, z0 k ≠ 0)
    (hker : ∀ (x : F4 F), x ∈ maxParabolicLevi F (F4 F) (aM F) γ ↔
      ⁅∑ k : Fin 4, (z0 k : F) • hF4 F k, x⁆ = 0)
    (h3c : Fin 3 → Fin 4 → ℚ)
    (horth : ∀ a : Fin 3, ∑ k : Fin 4, z0 k * h3c a k = 0)
    (hli4 : ∀ (c : F) (cs : Fin 3 → F),
      (∀ k : Fin 4, c * (z0 k : F) + ∑ a : Fin 3, cs a * (h3c a k : F) = 0) →
        c = 0 ∧ ∀ a : Fin 3, cs a = 0)
    (d : Fin 3 → ℚ)
    (hopp_h3 : ∀ r : F4Root, (∑ k : Fin 4, z0 k * rootWt r k) = 0 →
      ∀ k : Fin 4, rootWt r k =
        ∑ a : Fin 3, d a * (∑ j : Fin 4, h3c a j * rootWt r j) * h3c a k)
    (hcard18 : (Finset.univ.filter fun r : F4Root =>
      (∑ k : Fin 4, z0 k * rootWt r k) = 0).card = 18)
    (hwt_bdd : ∀ (r : F4Root), (∑ k : Fin 4, z0 k * rootWt r k) = 0 →
      ∀ a : Fin 3, ∃ n : ℤ, -4 ≤ n ∧ n ≤ 4 ∧ 2 * (∑ j : Fin 4, h3c a j * rootWt r j) = n)
    (haxis : ∀ a : Fin 3, ∃ (r : F4Root), (∑ k : Fin 4, z0 k * rootWt r k) = 0 ∧
      ∃ s : ℚ, s ≠ 0 ∧ ∀ a' : Fin 3, (∑ j : Fin 4, h3c a' j * rootWt r j) =
        if a' = a then s else 0)
    (hspread : ∀ (K : Type) [Field K] [CharZero K]
      (L : Type) [LieRing L] [LieAlgebra K L]
      (b : Module.Basis (Fin 3 ⊕ {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0}) K L)
      (J : LieIdeal K L),
      (∀ r : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0}, b (.inr r) ∈ J →
        (∑ a : Fin 3, ((d a * (∑ j : Fin 4, h3c a j * rootWt r.1 j) : ℚ) : K) • b (.inl a)) ∈ J) →
      (∀ (u : Fin 3 → ℚ) (r : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0}),
        (∑ a : Fin 3, (u a : K) • b (.inl a)) ∈ J →
        (∑ a : Fin 3, u a * (∑ j : Fin 4, h3c a j * rootWt r.1 j)) ≠ 0 → b (.inr r) ∈ J) →
      (∃ r₀, b (.inr r₀) ∈ J) → ∀ a : Fin 3, b (.inl a) ∈ J) :
    Module.finrank F (LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) γ) 1) = 21 ∧
    IsSimpleLie (AlgebraicClosure F)
      (AlgebraicClosure F ⊗[F]
        LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) γ) 1) := by
  let P : F4Root → Prop := fun r => (∑ k : Fin 4, z0 k * rootWt r k) = 0
  let ι := {r : F4Root // P r}
  let wt : ι → Fin 3 → ℚ := fun r a => ∑ j : Fin 4, h3c a j * rootWt r.1 j
  let neg : ι → ι := fun r => ⟨rootNeg r.1, by
    simp only [P, rootWt_neg, mul_neg, Finset.sum_neg_distrib, r.2, neg_zero]⟩
  have hli4Q : ∀ (E : Type) [Field E] [CharZero E] (c : E) (cs : Fin 3 → E),
      (∀ k : Fin 4, c * (z0 k : E) + ∑ a : Fin 3, cs a * (h3c a k : E) = 0) →
        c = 0 ∧ ∀ a : Fin 3, cs a = 0 := by
    have hspan4 : ∀ v : Fin 4 → ℚ, ∃ (c : ℚ) (cs : Fin 3 → ℚ),
        ∀ k : Fin 4, v k = c * z0 k + ∑ a : Fin 3, cs a * h3c a k := by
      let T : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
        { toFun := fun u k => u 0 * z0 k +
            (u 1 * h3c 0 k + u 2 * h3c 1 k + u 3 * h3c 2 k)
          map_add' := fun _ _ => by ext; simp; ring
          map_smul' := fun _ _ => by ext; simp; ring }
      have hinjT : Function.Injective T := fun u₁ u₂ he => by
        have hsub : ∀ k : Fin 4, ((u₁ 0 - u₂ 0 : ℚ) : F) * (z0 k : F) +
            ∑ a : Fin 3, ((![u₁ 1 - u₂ 1, u₁ 2 - u₂ 2, u₁ 3 - u₂ 3] a : ℚ) : F) *
              (h3c a k : F) = 0 := fun k => by
          have hk := congrFun he k
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hk
          rw [Fin.sum_univ_three]
          have hq : (u₁ 0 - u₂ 0) * z0 k +
              ((u₁ 1 - u₂ 1) * h3c 0 k + (u₁ 2 - u₂ 2) * h3c 1 k +
                (u₁ 3 - u₂ 3) * h3c 2 k) = 0 := by linarith
          exact_mod_cast hq
        obtain ⟨hc0, hcs⟩ := hli4 _ _ hsub
        ext i; fin_cases i
        · exact sub_eq_zero.mp (by exact_mod_cast hc0)
        · exact sub_eq_zero.mp (by exact_mod_cast hcs 0)
        · exact sub_eq_zero.mp (by exact_mod_cast hcs 1)
        · exact sub_eq_zero.mp (by exact_mod_cast hcs 2)
      intro v
      obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.mp hinjT v
      exact ⟨u 0, ![u 1, u 2, u 3], fun k => by simp [T, Fin.sum_univ_three, add_assoc]⟩
    intro E _ _ c cs h
    have hpair : ∀ v : Fin 4 → ℚ,
        c * (∑ k : Fin 4, (z0 k * v k : ℚ)) +
          ∑ a : Fin 3, cs a * (∑ k : Fin 4, (h3c a k * v k : ℚ)) = 0 := fun v => by
      have hz : (∑ k : Fin 4, (v k : E) *
          (c * (z0 k : E) + ∑ a : Fin 3, cs a * (h3c a k : E))) = 0 := by simp [h]
      rw [← hz]; push_cast
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun k _ => by ring
    have hc : c = 0 := by
      have hp := hpair z0
      simp_rw [mul_comm (h3c _ _) (z0 _), horth, Rat.cast_zero, mul_zero,
        Finset.sum_const_zero, add_zero] at hp
      obtain ⟨k₀, hk₀⟩ := hz0_nz
      have hpos : (0 : ℚ) < ∑ k : Fin 4, z0 k * z0 k :=
        Finset.sum_pos' (fun k _ => mul_self_nonneg _)
          ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
      exact (mul_eq_zero.mp hp).resolve_right (by exact_mod_cast hpos.ne')
    refine ⟨hc, fun a₀ => ?_⟩
    obtain ⟨r₀, _, s, hs, hax⟩ := haxis a₀
    have hp := hpair (rootWt r₀)
    rw [hc, zero_mul, zero_add] at hp
    have hsum_ax : (∑ a : Fin 3, cs a * ((∑ k : Fin 4, h3c a k * rootWt r₀ k : ℚ) : E)) =
        cs a₀ * (s : E) := by
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [hax a, if_neg ha, Rat.cast_zero, mul_zero])
        (fun hn => (hn (Finset.mem_univ a₀)).elim), hax a₀, if_pos rfl]
    rw [hsum_ax] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by exact_mod_cast hs)
  have hwt_nz : ∀ r : ι, ∃ a : Fin 3, wt r a ≠ 0 := fun r => by
    by_contra hall; push Not at hall
    obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r.1
    apply hk; rw [hopp_h3 r.1 r.2 k]
    exact Finset.sum_eq_zero fun a _ => by change d a * wt r a * h3c a k = 0; rw [hall a]; ring
  have hwt_inj : Function.Injective wt := fun r₁ r₂ he => Subtype.ext (rootWt_injective (by
    ext k; rw [hopp_h3 r₁.1 r₁.2 k, hopp_h3 r₂.1 r₂.2 k]
    exact Finset.sum_congr rfl fun a _ => by
      have := congrFun he a; dsimp only [wt] at this; rw [this]))
  let mkSub (E : Type) [Field E] [CharZero E] : LieSubalgebra E (F4 E) :=
    { carrier := {x | ⁅∑ k : Fin 4, (z0 k : E) • hF4 E k, x⁆ = 0 ∧
        ∑ k : Fin 4, (z0 k : E) * (f4Basis E).repr x (.inl k) = 0}
      add_mem' := fun {x y} hx hy =>
        ⟨by rw [lie_add, hx.1, hy.1, add_zero],
         by simp_rw [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hx.2, hy.2,
           add_zero]⟩
      zero_mem' := ⟨lie_zero _, by simp⟩
      smul_mem' := fun c {x} hx =>
        ⟨by rw [lie_smul, hx.1, smul_zero],
         by simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc,
           mul_comm (z0 _ : E) c, mul_assoc, ← Finset.mul_sum, hx.2, mul_zero]⟩
      lie_mem' := fun {x y} hx hy => by
        refine ⟨by rw [leibniz_lie, hx.1, hy.1, zero_lie, lie_zero, add_zero], ?_⟩
        have hpair : ∀ p q : F4Idx,
            (∑ k : Fin 4, z0 k * f4Wt p k) = 0 → (∑ k : Fin 4, z0 k * f4Wt q k) = 0 →
            ∑ k : Fin 4, (z0 k : E) * (f4Basis E).repr ⁅f4Vec E p, f4Vec E q⁆ (.inl k) = 0 := by
          intro p q hp hq
          by_cases hsum : f4Wt p + f4Wt q = 0
          · rcases p with kp | rp <;> rcases q with kq | rq
            · have : ⁅f4Vec E (.inl kp), f4Vec E (.inl kq)⁆ = 0 := by
                simpa [f4Vec, f4Wt] using lie_hF4_vec E kp (.inl kq)
              simp [this]
            · exfalso; obtain ⟨k, hk⟩ := rootWt_exists_ne_zero rq
              exact hk (by simpa [f4Wt] using congrFun hsum k)
            · exfalso; obtain ⟨k, hk⟩ := rootWt_exists_ne_zero rp
              exact hk (by simpa [f4Wt] using congrFun hsum k)
            · have hrq : rq = rootNeg rp := rootWt_injective (by
                ext k; have := congrFun hsum k
                simp only [Pi.add_apply, Pi.zero_apply, f4Wt, rootWt_neg] at this ⊢
                linarith)
              subst hrq
              change ∑ k : Fin 4, (z0 k : E) *
                (f4Basis E).repr ⁅rootF4 E rp, rootF4 E (rootNeg rp)⁆ (.inl k) = 0
              rw [lie_root_neg]
              have hrep : ∀ k : Fin 4,
                  (f4Basis E).repr (∑ j : Fin 4, ((oppScale rp * rootWt rp j : ℚ) : E) • hF4 E j)
                    (.inl k) = ((oppScale rp * rootWt rp k : ℚ) : E) := fun k => by
                simp [map_sum, map_smul, f4Basis_repr, show ∀ j, hF4 E j = f4Vec E (.inl j) from
                  fun _ => rfl, f4Coord_vec]
              simp_rw [hrep]
              have hq0 : ∑ k : Fin 4, z0 k * (oppScale rp * rootWt rp k) = 0 := by
                dsimp only [f4Wt] at hp
                calc _ = oppScale rp * ∑ k : Fin 4, z0 k * rootWt rp k := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                  _ = 0 := by rw [hp, mul_zero]
              exact_mod_cast hq0
          · refine Finset.sum_eq_zero fun k _ => ?_
            rw [f4_repr_zero_of_wt_ne E (fun j => lie_f4_weight E p q j) (.inl k)
              (fun e => hsum (by ext j; simpa [f4Wt] using (congrFun e j).symm)), mul_zero]
        have hsupp_z : ∀ u : F4 E, ⁅∑ k : Fin 4, (z0 k : E) • hF4 E k, u⁆ = 0 →
            ∀ idx : F4Idx, (∑ k : Fin 4, z0 k * f4Wt idx k) ≠ 0 →
              (f4Basis E).repr u idx = 0 := fun u hu idx hnz => by
          have h1 : (f4Basis E).repr ⁅∑ k : Fin 4, (z0 k : E) • hF4 E k, u⁆ idx = 0 := by
            rw [hu, map_zero, Finsupp.zero_apply]
          conv_lhs at h1 => rw [← (f4Basis E).sum_repr u, lie_sum]
          simp_rw [lie_smul, sum_lie, smul_lie, f4Basis_apply, lie_hF4_vec, ← f4Basis_apply,
            smul_smul, ← Finset.sum_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul] at h1
          rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Finsupp.single_eq_of_ne' hj])
            (fun hn => (hn (Finset.mem_univ idx)).elim)] at h1
          simp only [Finsupp.single_eq_same, mul_one] at h1
          exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hnz)
        conv_lhs => rw [← (f4Basis E).sum_repr x, ← (f4Basis E).sum_repr y]
        simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hp : (∑ k : Fin 4, z0 k * f4Wt p k) = 0
        · by_cases hq : (∑ k : Fin 4, z0 k * f4Wt q k) = 0
          · have hfac : (∑ k : Fin 4, (z0 k : E) * ((f4Basis E).repr x p *
                ((f4Basis E).repr y q * (f4Basis E).repr ⁅(f4Basis E) p, (f4Basis E) q⁆ (.inl k)))) =
                (f4Basis E).repr x p * (f4Basis E).repr y q *
                  ∑ k : Fin 4, (z0 k : E) * (f4Basis E).repr ⁅f4Vec E p, f4Vec E q⁆ (.inl k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [f4Basis_apply, f4Basis_apply]; ring
            rw [hfac, hpair p q hp hq, mul_zero]
          · simp [hsupp_z y hy.1 q hq]
        · simp [hsupp_z x hx.1 p hp] }
  let subVec (E : Type) [Field E] [CharZero E] : Fin 3 ⊕ ι → mkSub E
    | .inl a => ⟨∑ k : Fin 4, (h3c a k : E) • hF4 E k,
        by
          have hh : ∀ i j : Fin 4, ⁅hF4 E i, hF4 E j⁆ = 0 := fun i j => by
            simpa [f4Vec, f4Wt] using lie_hF4_vec E i (.inl j)
          simp [sum_lie, lie_sum, smul_lie, lie_smul, hh],
        by
          have hrep : ∀ k : Fin 4,
              (f4Basis E).repr (∑ j : Fin 4, (h3c a j : E) • hF4 E j) (.inl k) = (h3c a k : E) :=
            fun k => by
              simp [map_sum, map_smul, f4Basis_repr,
                show ∀ j, hF4 E j = f4Vec E (.inl j) from fun _ => rfl, f4Coord_vec]
          simp_rw [hrep]; exact_mod_cast horth a⟩
    | .inr r => ⟨rootF4 E r.1,
        by
          simp only [sum_lie, smul_lie, show rootF4 E r.1 = f4Vec E (.inr r.1) from rfl,
            lie_hF4_vec, f4Wt, smul_smul, ← Finset.sum_smul]
          have : (∑ k : Fin 4, (z0 k : E) * (rootWt r.1 k : E)) = 0 := by exact_mod_cast r.2
          rw [this, zero_smul],
        by simp [f4Basis_repr, show rootF4 E r.1 = f4Vec E (.inr r.1) from rfl, f4Coord_vec]⟩
  have hsubBasis : ∀ (E : Type) [Field E] [CharZero E],
      ∃ b : Module.Basis (Fin 3 ⊕ ι) E (mkSub E), ∀ s, b s = subVec E s := by
    intro E _ _
    have hli : LinearIndependent E (subVec E) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hval := congrArg Subtype.val hc
      rw [Fintype.sum_sum_type] at hval
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
        AddMemClass.coe_add, subVec] at hval
      have hr : ∀ r : ι, c (.inr r) = 0 := fun r => by
        have := congrArg (fun u => f4Coord E u (.inr r.1)) hval
        simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_zero, Pi.zero_apply,
          show ∀ j, hF4 E j = f4Vec E (.inl j) from fun _ => rfl,
          show ∀ r' : ι, rootF4 E r'.1 = f4Vec E (.inr r'.1) from fun _ => rfl,
          f4Coord_vec] at this
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
          Sum.inr.injEq] at this
        rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Subtype.coe_ne_coe.mpr hr'])
          (fun hn => (hn (Finset.mem_univ r)).elim)] at this
        simpa using this
      have hcart : ∀ k : Fin 4, (0 : E) * (z0 k : E) +
          ∑ a : Fin 3, c (.inl a) * (h3c a k : E) = 0 := fun k => by
        rw [zero_mul, zero_add]
        have := congrArg (fun u => f4Coord E u (.inl k)) hval
        simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_zero, Pi.zero_apply,
          show ∀ j, hF4 E j = f4Vec E (.inl j) from fun _ => rfl,
          show ∀ r' : ι, rootF4 E r'.1 = f4Vec E (.inr r'.1) from fun _ => rfl,
          f4Coord_vec, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, add_zero] at this
        simpa using this
      have ha := (hli4Q E 0 (fun a => c (.inl a)) hcart).2
      rintro (a | r); exact ha a; exact hr r
    have hsp : ⊤ ≤ Submodule.span E (Set.range (subVec E)) := by
      have hspan3 : ∀ u : Fin 4 → E, (∑ k : Fin 4, (z0 k : E) * u k) = 0 →
          ∃ cs : Fin 3 → E, ∀ k : Fin 4, u k = ∑ a : Fin 3, cs a * (h3c a k : E) := by
        let V : Submodule E (Fin 4 → E) :=
          { carrier := {u | ∑ k : Fin 4, (z0 k : E) * u k = 0}
            add_mem' := fun {x y} hx hy => by
              change (∑ k : Fin 4, (z0 k : E) * (x k + y k)) = 0
              simp_rw [mul_add]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
            zero_mem' := by simp
            smul_mem' := fun c {x} hx => by
              change (∑ k : Fin 4, (z0 k : E) * (c * x k)) = 0
              have : (∑ k : Fin 4, (z0 k : E) * (c * x k)) = c * ∑ k : Fin 4, (z0 k : E) * x k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [this, hx, mul_zero] }
        let g3 : Fin 3 → V := fun a => ⟨fun k => (h3c a k : E), by
          change (∑ k : Fin 4, (z0 k : E) * (h3c a k : E)) = 0; exact_mod_cast horth a⟩
        have hli3 : LinearIndependent E g3 := Fintype.linearIndependent_iff.mpr fun cs hcs =>
          (hli4Q E 0 cs fun k => by
            simpa [g3] using congrFun (congrArg Subtype.val hcs) k).2
        have hdimV : Module.finrank E V = 3 := by
          let fz : (Fin 4 → E) →ₗ[E] E :=
            { toFun := fun u => ∑ k : Fin 4, (z0 k : E) * u k
              map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun _ _ => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring }
          have hsurj : Function.Surjective fz := fun r => by
            obtain ⟨k₀, hk₀⟩ := hz0_nz
            have hkE : (z0 k₀ : E) ≠ 0 := by exact_mod_cast hk₀
            refine ⟨Pi.single k₀ ((z0 k₀ : E)⁻¹ * r), ?_⟩
            simp [fz, Pi.single_apply, mul_inv_cancel_left₀ hkE]
          have hrl := LinearMap.finrank_range_add_finrank_ker fz
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
            Module.finrank_pi, Fintype.card_fin] at hrl
          change Module.finrank E (LinearMap.ker fz) = 3; omega
        have hsp3 : Submodule.span E (Set.range g3) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hli3).trans (by rw [Fintype.card_fin, hdimV]))
        intro u hu
        have hm : (⟨u, hu⟩ : V) ∈ Submodule.span E (Set.range g3) := hsp3.symm ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        rcases hm with ⟨cs, hcs⟩
        exact ⟨cs, fun k => by simpa [g3, smul_eq_mul] using
          (congrFun (congrArg Subtype.val hcs) k).symm⟩
      rintro ⟨x, hx1, hx2⟩ _
      obtain ⟨cs, hcs⟩ := hspan3 (fun k => (f4Basis E).repr x (.inl k)) hx2
      have hnr : ∀ r : F4Root, ¬ P r → (f4Basis E).repr x (.inr r) = 0 := fun r hnr => by
        have h1 : (f4Basis E).repr ⁅∑ k : Fin 4, (z0 k : E) • hF4 E k, x⁆ (.inr r) = 0 := by
          rw [hx1, map_zero, Finsupp.zero_apply]
        conv_lhs at h1 => rw [← (f4Basis E).sum_repr x, lie_sum]
        simp_rw [lie_smul, sum_lie, smul_lie, f4Basis_apply, lie_hF4_vec, ← f4Basis_apply,
          smul_smul, ← Finset.sum_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul] at h1
        rw [Finset.sum_eq_single (.inr r) (fun j _ hj => by simp [Finsupp.single_eq_of_ne' hj])
          (fun hn => (hn (Finset.mem_univ _)).elim)] at h1
        simp only [Finsupp.single_eq_same, mul_one, f4Wt] at h1
        exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hnr)
      have hx_eq : (⟨x, hx1, hx2⟩ : mkSub E) =
          (∑ a : Fin 3, cs a • subVec E (.inl a)) +
          (∑ r : ι, (f4Basis E).repr x (.inr r.1) • subVec E (.inr r)) := by
        apply Subtype.ext; change x = _
        conv_lhs => rw [← (f4Basis E).sum_repr x, Fintype.sum_sum_type]
        simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
          f4Basis_apply, f4Vec, subVec]
        congr 1
        · simp_rw [hcs, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        · classical
          let S := Finset.univ.filter fun r : F4Root => P r
          have hrhs : (∑ r : ι, (f4Basis E).repr x (.inr r.1) • rootF4 E r.1) =
              ∑ r ∈ S, (f4Basis E).repr x (.inr r) • rootF4 E r := by
            refine Finset.sum_bij (fun r _ => r.1) (fun r _ => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, r.2⟩) (fun _ _ _ _ => Subtype.ext)
              (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hrhs]; symm
          exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
            rw [hnr r (fun hp => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)), zero_smul]
      rw [hx_eq]
      exact add_mem
        (sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩))
        (sum_mem fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr r, rfl⟩))
    exact ⟨Module.Basis.mk hli hsp, fun s => Module.Basis.mk_apply hli hsp s⟩
  have hsimple_sub : ∀ (E : Type) [Field E] [CharZero E], IsSimpleLie E (mkSub E) := by
    classical
    intro E _ _
    obtain ⟨bE, hbE⟩ := hsubBasis E
    refine isSimpleLie_of_rootSystem E (mkSub E) ι bE wt neg d
      (fun a₁ a₂ => Subtype.ext (by
        have hh : ∀ i j : Fin 4, ⁅hF4 E i, hF4 E j⁆ = 0 := fun i j => by
          simpa [f4Vec, f4Wt] using lie_hF4_vec E i (.inl j)
        rw [hbE, hbE]; change ⁅(subVec E (.inl a₁)).1, (subVec E (.inl a₂)).1⁆ = 0
        simp [subVec, sum_lie, lie_sum, smul_lie, lie_smul, hh]))
      (fun a r => Subtype.ext (by
        rw [hbE, hbE]
        change ⁅∑ k : Fin 4, (h3c a k : E) • hF4 E k, f4Vec E (.inr r.1)⁆ =
          (wt r a : E) • f4Vec E (.inr r.1)
        simp only [sum_lie, smul_lie, lie_hF4_vec, f4Wt, smul_smul, ← Finset.sum_smul, wt]
        push_cast; rfl))
      hwt_nz hwt_inj (fun r a => hwt_bdd r.1 r.2 a)
      (fun a => by
        obtain ⟨r, hr, s, hs, hax⟩ := haxis a
        exact ⟨⟨r, hr⟩, s, hs, hax⟩)
      (fun r => ⟨oppScale r.1, oppScale_ne_zero r.1, Subtype.ext (by
        simp_rw [hbE]
        change ⁅rootF4 E r.1, rootF4 E (rootNeg r.1)⁆ =
          ∑ a : Fin 3, ((oppScale r.1 * d a * wt r a : ℚ) : E) •
            ∑ k : Fin 4, (h3c a k : E) • hF4 E k
        rw [lie_root_neg]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul]; congr 1
        conv_lhs => rw [hopp_h3 r.1 r.2 k]
        push_cast [wt]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring)⟩)
      (hspread E (mkSub E) bE)
  let M := maxParabolicLevi F (F4 F) (aM F) γ
  let M' := LieAlgebra.derivedSeries F M 1
  have hM'_eq : ∀ x : F4 F, (∃ hx : x ∈ M, (⟨x, hx⟩ : M) ∈ M') ↔ x ∈ mkSub F := by
    have hsub_le : ∀ y : mkSub F, ∃ hy : y.1 ∈ M, (⟨y.1, hy⟩ : M) ∈ M' := fun y => by
      have hM : ∀ z : mkSub F, z.1 ∈ M := fun z => (hker z.1).mpr z.2.1
      obtain ⟨r₀, hr₀, _, _, _⟩ := haxis 0
      let r : ι := ⟨r₀, hr₀⟩
      obtain ⟨a, ha⟩ := hwt_nz r
      have hbr : ⁅(subVec F (.inl a)).1, (subVec F (.inr r)).1⁆ =
          (wt r a : F) • (subVec F (.inr r)).1 := by
        change ⁅∑ k : Fin 4, (h3c a k : F) • hF4 F k, f4Vec F (.inr r.1)⁆ = _
        simp only [sum_lie, smul_lie, lie_hF4_vec, f4Wt, smul_smul, ← Finset.sum_smul, wt]
        push_cast; rfl
      have hrM : (⟨(subVec F (.inr r)).1, hM _⟩ : M) ∈ M' :=
        subalg_smul_lie_mem_derived M (hM (subVec F (.inl a))) (hM (subVec F (.inr r)))
          (by exact_mod_cast ha) hbr
      have hr_ne : subVec F (.inr r) ≠ 0 := fun hb => by
        have := congrArg (fun u => f4Coord F u.1 (.inr r₀)) hb
        simp [r, subVec, show rootF4 F r₀ = f4Vec F (.inr r₀) from rfl, f4Coord_vec] at this
      exact ⟨hM y, subalg_isSimple_spread (mkSub F) M hM (hsimple_sub F) hr_ne hrM y⟩
    intro x; constructor
    · rintro ⟨hxM, hxM'⟩
      have hlie_in : ∀ u v : M, ⁅u.1, v.1⁆ ∈ mkSub F := fun u v => by
        obtain ⟨cu, yu, hyu, hu⟩ := f4_z_decomp F z0 hz0_nz u.1 ((hker u.1).mp u.2)
        obtain ⟨cv, yv, hyv, hv⟩ := f4_z_decomp F z0 hz0_nz v.1 ((hker v.1).mp v.2)
        have hzu : ⁅∑ k : Fin 4, (z0 k : F) • hF4 F k, v.1⁆ = 0 := (hker v.1).mp v.2
        have hzv : ⁅yu, ∑ k : Fin 4, (z0 k : F) • hF4 F k⁆ = 0 := by
          rw [← lie_skew, hyu.1, neg_zero]
        rw [hu, add_lie, smul_lie, hzu, smul_zero, zero_add, hv, lie_add, lie_smul, hzv,
          smul_zero, zero_add]
        exact (mkSub F).lie_mem hyu hyv
      exact @subalg_derived_subset F _ (F4 F) _ _ (mkSub F) M hlie_in ⟨x, hxM⟩ hxM'
    · intro hx; exact hsub_le ⟨x, hx⟩
  let eM' : M' ≃ₗ⁅F⁆ mkSub F :=
    { toFun := fun x => ⟨x.1.1, (hM'_eq x.1.1).mp ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, ((hM'_eq y.1).mpr y.2).choose⟩,
        ((hM'_eq y.1).mpr y.2).choose_spec⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  obtain ⟨bF, hbF⟩ := hsubBasis F
  have hdim21 : Module.finrank F M' = 21 := by
    classical
    rw [eM'.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis bF, Fintype.card_sum,
      Fintype.card_fin]
    have hcι : Fintype.card ι = 18 := by
      rw [← hcard18]; exact Fintype.card_subtype P
    omega
  let K := AlgebraicClosure F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let bcF4 : K ⊗[F] F4 F →ₗ[K] F4 K := f4BaseChange F K
  have hbc_vec := f4BaseChange_tmul_vec F K
  have hbc_lie := f4BaseChange_map_lie F K
  have hbc_sub : ∀ s : Fin 3 ⊕ ι, bcF4 (1 ⊗ₜ[F] (subVec F s).1) = (subVec K s).1 := by
    rintro (a | r)
    · change bcF4 (1 ⊗ₜ[F] ∑ k : Fin 4, (h3c a k : F) • f4Vec F (.inl k)) =
        ∑ k : Fin 4, (h3c a k : K) • f4Vec K (.inl k)
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hbc_vec, Algebra.smul_def,
        map_ratCast, mul_one]
    · simpa [subVec, show rootF4 F r.1 = f4Vec F (.inr r.1) from rfl,
        show rootF4 K r.1 = f4Vec K (.inr r.1) from rfl] using hbc_vec 1 (.inr r.1)
  obtain ⟨bK, hbK⟩ := hsubBasis K
  let bFK : Module.Basis (Fin 3 ⊕ ι) K (K ⊗[F] M') :=
    (bF.map eM'.symm.toLinearEquiv).baseChange K
  let eKM' : (K ⊗[F] M') ≃ₗ[K] mkSub K := bFK.equiv bK (Equiv.refl _)
  let inc : M' →ₗ⁅F⁆ F4 F := (mkSub F).incl.comp eM'.toLieHom
  let fKM' : (K ⊗[F] M') →ₗ[K] F4 K := bcF4.comp (inc.toLinearMap.baseChange K)
  have hf_bFK : ∀ s : Fin 3 ⊕ ι, fKM' (bFK s) = (bK s).1 := fun s => by
    have hb : bFK s = (1 : K) ⊗ₜ[F] eM'.symm (bF s) :=
      ((bF.map eM'.symm.toLinearEquiv).baseChange_apply K s).trans
        (congrArg ((1 : K) ⊗ₜ[F] ·) (bF.map_apply eM'.symm.toLinearEquiv s))
    change bcF4 (inc.toLinearMap.baseChange K (bFK s)) = (bK s).1
    rw [hb, LinearMap.baseChange_tmul, hbK]
    change bcF4 ((1 : K) ⊗ₜ[F] (eM' (eM'.symm (bF s))).1) = (subVec K s).1
    rw [eM'.apply_symm_apply, hbF, hbc_sub]
  have heKM'_val : ∀ u : K ⊗[F] M', (eKM' u).1 = fKM' u :=
    basis_equiv_sub_eq bFK bK (mkSub K).subtype fKM' hf_bFK
  have heKM'_lie : ∀ u v : K ⊗[F] M', eKM' ⁅u, v⁆ = ⁅eKM' u, eKM' v⁆ := fun u v =>
    Subtype.ext (by
      change (eKM' ⁅u, v⁆).1 = ⁅(eKM' u).1, (eKM' v).1⁆
      rw [heKM'_val, heKM'_val, heKM'_val]
      exact (congrArg bcF4 (baseChange_map_lie inc u v)).trans (hbc_lie _ _))
  exact ⟨hdim21, isSimpleLie_of_linearEquiv eKM' heKM'_lie (hsimple_sub K)⟩

lemma alpha_levi_dim21_simple (F : Type) [Field F] [CharZero F] :
    Module.finrank F
      (LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) (αF4 F)) 1) = 21 ∧
    IsSimpleLie (AlgebraicClosure F)
      (AlgebraicClosure F ⊗[F]
        LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) (αF4 F)) 1) := by
  let z0 : Fin 4 → ℚ := ![1, 0, 0, 0]
  let h3c : Fin 3 → Fin 4 → ℚ := fun a k => if k.1 = a.1 + 1 then 1 else 0
  have hz0_sum : ∀ r : F4Root, (∑ k : Fin 4, z0 k * rootWt r k) = rootWt r 0 := fun r => by
    simp [Fin.sum_univ_four, z0]
  have hh3_sum : ∀ (a : Fin 3) (r : F4Root),
      (∑ j : Fin 4, h3c a j * rootWt r j) = rootWt r ⟨a.1 + 1, by omega⟩ := fun a r => by
    fin_cases a <;> simp [Fin.sum_univ_four, h3c]
  refine levi_derived_absSimple_dim21 F (αF4 F) z0 ⟨0, by simp [z0]⟩ ?_ h3c ?_ ?_ (fun _ => 1)
    ?_ ?_ ?_ ?_ ?_
  · intro x
    have hsum : (∑ k : Fin 4, (z0 k : F) • hF4 F k) = hF4 F 0 := by simp [Fin.sum_univ_four, z0]
    rw [hsum]; constructor
    · intro hx; exact hx (hF4 F 0) ⟨h0M F, by simp [αF4, eps1_h0], rfl⟩
    · rintro hx _ ⟨h, hγ, rfl⟩
      have h1 : eps1 F h = 0 := hγ
      have hh := congrArg Subtype.val (aM_decomp h)
      simp only [h1, zero_smul, add_zero, SetLike.val_smul, h0M] at hh
      rw [hh, smul_lie, hx, smul_zero]
  · intro a; fin_cases a <;> simp [Fin.sum_univ_four, z0, h3c]
  · intro c cs h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.sum_univ_three, z0, h3c] at h0 h1 h2 h3
    change c * ((1 : ℚ) : F) +
      (cs 0 * ((0 : ℚ) : F) + cs 1 * ((0 : ℚ) : F) + cs 2 * ((0 : ℚ) : F)) = 0 at h0
    change c * ((0 : ℚ) : F) +
      (cs 0 * ((1 : ℚ) : F) + cs 1 * ((0 : ℚ) : F) + cs 2 * ((0 : ℚ) : F)) = 0 at h1
    change c * ((0 : ℚ) : F) +
      (cs 0 * ((0 : ℚ) : F) + cs 1 * ((1 : ℚ) : F) + cs 2 * ((0 : ℚ) : F)) = 0 at h2
    change c * ((0 : ℚ) : F) +
      (cs 0 * ((0 : ℚ) : F) + cs 1 * ((0 : ℚ) : F) + cs 2 * ((1 : ℚ) : F)) = 0 at h3
    simp only [Rat.cast_one, Rat.cast_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
    refine ⟨h0, fun a => by fin_cases a; exact h1; exact h2; exact h3⟩
  · intro r hr k
    rw [hz0_sum] at hr
    simp_rw [one_mul, hh3_sum]
    fin_cases k <;> simp [Fin.sum_univ_three, h3c, hr]
  · simp_rw [hz0_sum]
    have h6 : (Finset.univ : Finset Pair4) =
        {⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩,
         ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩, ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩} := by
      ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    have hsplit : (Finset.univ.filter fun r : F4Root => rootWt r 0 = 0).card =
        (Finset.univ.filter fun x : Fin 4 × Bool => rootWt (.inl x) 0 = 0).card +
        (Finset.univ.filter fun x : Pair4 × Bool × Bool => rootWt (.inr (.inl x)) 0 = 0).card +
        (Finset.univ.filter fun m : Mask => rootWt (.inr (.inr m)) 0 = 0).card := by
      simp only [Finset.card_filter, Fintype.sum_sum_type]; omega
    rw [hsplit]
    have c1 : (Finset.univ.filter fun x : Fin 4 × Bool => rootWt (.inl x) 0 = 0).card = 6 := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fintype.sum_bool, rootWt, bsgn, Fin.ext_iff]; norm_num
    have c2 : (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
        rootWt (.inr (.inl x)) 0 = 0).card = 12 := by
      have hsumP : ∀ f : Pair4 → ℕ, (∑ x : Pair4, f x) =
          f ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩ := by
        intro f; change (∑ p ∈ (Finset.univ : Finset Pair4), f p) = _; rw [h6]
        have hp_ne : ∀ (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂),
            (a₁.1 ≠ a₂.1 ∨ b₁.1 ≠ b₂.1) → (⟨(a₁, b₁), h₁⟩ : Pair4) ≠ ⟨(a₂, b₂), h₂⟩ := by
          rintro a₁ b₁ a₂ b₂ _ _ h he; have := Prod.mk.inj (Subtype.mk.inj he)
          rcases h with h | h; exact h (congrArg Fin.val this.1); exact h (congrArg Fin.val this.2)
        repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat first | refine ⟨?_, ?_⟩ | exact hp_ne _ _ _ _ _ _ (by norm_num))]
        rw [Finset.sum_singleton]; omega
      rw [Finset.card_filter, Fintype.sum_prod_type, hsumP]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, rootWt, bsgn, Fin.ext_iff]; norm_num
    have c3 : (Finset.univ.filter fun m : Mask => rootWt (.inr (.inr m)) 0 = 0).card = 0 := by
      rw [Finset.card_eq_zero]; ext m; cases h : m 0 <;> norm_num [rootWt, h, bsgn]
    rw [c1, c2, c3]
  · have h2int : ∀ (r : F4Root) (k : Fin 4), ∃ n : ℤ, -4 ≤ n ∧ n ≤ 4 ∧ 2 * rootWt r k = n := by
      intro r k; rcases r with ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
      · by_cases h : k = i
        · cases b
          · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_pos h, bsgn]; norm_num⟩
          · exact ⟨2, by omega, by omega, by simp only [rootWt, if_pos h, bsgn]; norm_num⟩
        · exact ⟨0, by omega, by omega, by simp only [rootWt, if_neg h]; norm_num⟩
      · by_cases h1 : k = p.1.1
        · cases b₁
          · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_pos h1, bsgn]; norm_num⟩
          · exact ⟨2, by omega, by omega, by simp only [rootWt, if_pos h1, bsgn]; norm_num⟩
        · by_cases h2 : k = p.1.2
          · cases b₂
            · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_neg h1, if_pos h2, bsgn]; norm_num⟩
            · exact ⟨2, by omega, by omega, by simp only [rootWt, if_neg h1, if_pos h2, bsgn]; norm_num⟩
          · exact ⟨0, by omega, by omega, by simp only [rootWt, if_neg h1, if_neg h2]; norm_num⟩
      · cases h : m k
        · exact ⟨-1, by omega, by omega, by norm_num [rootWt, h, bsgn]⟩
        · exact ⟨1, by omega, by omega, by norm_num [rootWt, h, bsgn]⟩
    intro r _ a; rw [hh3_sum]; exact h2int r ⟨a.1 + 1, by omega⟩
  · intro a
    have h0ne : (0 : Fin 4) ≠ ⟨a.1 + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by change 0 ≠ a.1 + 1; omega)
    refine ⟨.inl (⟨a.1 + 1, by omega⟩, true), ?_, 1, one_ne_zero, fun a' => ?_⟩
    · rw [hz0_sum]; simp only [rootWt, if_neg h0ne]
    · rw [hh3_sum]; by_cases h : a' = a
      · subst h; simp only [rootWt, ↓reduceIte, bsgn]
      · have hne : (⟨a'.1 + 1, by omega⟩ : Fin 4) ≠ ⟨a.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by change a'.1 + 1 ≠ a.1 + 1; intro e; exact h (Fin.ext (by omega)))
        simp only [rootWt, if_neg hne, if_neg h]
  · intro K _ _ L _ _ b J hopp hact ⟨r₀, hr₀⟩
    have hh0 := hopp r₀ hr₀
    simp_rw [one_mul, hh3_sum] at hh0 hopp hact
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, rootWt r₀.1 ⟨a₀.1 + 1, by omega⟩ ≠ 0 := by
      obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r₀.1
      have hr0z : rootWt r₀.1 0 = 0 := hz0_sum r₀.1 ▸ r₀.2
      fin_cases k
      · exact (hk hr0z).elim
      · exact ⟨0, hk⟩
      · exact ⟨1, hk⟩
      · exact ⟨2, hk⟩
    let rs : Fin 3 → {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} := fun a =>
      ⟨.inl (⟨a.1 + 1, by omega⟩, true), by
        have h0ne : (0 : Fin 4) ≠ ⟨a.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by change 0 ≠ a.1 + 1; omega)
        rw [hz0_sum]; simp only [rootWt, if_neg h0ne]⟩
    have hrs_wt : ∀ a a' : Fin 3, rootWt (rs a).1 ⟨a'.1 + 1, by omega⟩ =
        if a' = a then 1 else 0 := fun a a' => by
      by_cases h : a' = a
      · subst h; simp only [rs, rootWt, ↓reduceIte, bsgn]
      · have hne : (⟨a'.1 + 1, by omega⟩ : Fin 4) ≠ ⟨a.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by change a'.1 + 1 ≠ a.1 + 1; intro e; exact h (Fin.ext (by omega)))
        simp only [rs, rootWt, if_neg hne, if_neg h]
    have hrs_in : b (.inr (rs a₀)) ∈ J := hact _ (rs a₀) hh0 (by
      simp_rw [hrs_wt]; simpa using ha₀)
    have hha₀ : b (.inl a₀) ∈ J := by
      have := hopp (rs a₀) hrs_in; simp_rw [hrs_wt] at this
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha])
        (fun hn => (hn (Finset.mem_univ a₀)).elim)] at this
      simpa using this
    intro a₁
    by_cases heq : a₁ = a₀
    · exact heq ▸ hha₀
    · let i := min a₀.1 a₁.1 + 1
      let j := max a₀.1 a₁.1 + 1
      let rl : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} :=
        ⟨.inr (.inl (⟨(⟨i, by omega⟩, ⟨j, by omega⟩), Fin.lt_def.mpr (by dsimp [i, j]; omega)⟩,
          true, true)), by
          rw [hz0_sum]
          have h1 : (0 : Fin 4) ≠ ⟨i, by omega⟩ := Fin.ne_of_val_ne (by change 0 ≠ i; omega)
          have h2 : (0 : Fin 4) ≠ ⟨j, by omega⟩ := Fin.ne_of_val_ne (by change 0 ≠ j; omega)
          simp only [rootWt, if_neg h1, if_neg h2]⟩
      have hrl_wt : ∀ a : Fin 3, rootWt rl.1 ⟨a.1 + 1, by omega⟩ =
          if a = a₀ ∨ a = a₁ then 1 else 0 := fun a => by
        fin_cases a <;> fin_cases a₀ <;> fin_cases a₁ <;>
          (try exact (heq rfl).elim) <;> simp [rl, i, j, rootWt, bsgn]
      let u0 : Fin 3 → ℚ := fun a => if a = a₀ then 1 else 0
      have hu0 : (∑ a : Fin 3, (u0 a : K) • b (.inl a)) ∈ J := by
        rwa [Finset.sum_eq_single a₀ (fun a _ ha => by simp [u0, ha])
          (fun hn => (hn (Finset.mem_univ a₀)).elim), show (u0 a₀ : K) = 1 by simp [u0], one_smul]
      have hrl_in : b (.inr rl) ∈ J := hact u0 rl hu0 (by
        rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [u0, ha])
          (fun hn => (hn (Finset.mem_univ a₀)).elim)]
        simp [u0, hrl_wt])
      have hsum_in := hopp rl hrl_in
      simp_rw [hrl_wt] at hsum_in
      have hpair_eq : (∑ a : Fin 3, ((if a = a₀ ∨ a = a₁ then (1 : ℚ) else 0) : K) • b (.inl a)) =
          b (.inl a₀) + b (.inl a₁) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ a₁⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase a₀).erase a₁,
            ((if a = a₀ ∨ a = a₁ then (1 : ℚ) else 0) : K) • b (.inl a) = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have h1 : a ≠ a₁ := (Finset.mem_erase.mp ha).1
            have h0 : a ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [h0, h1]
        rw [hrest, add_zero]; simp [heq]
      have hsum_in' : b (.inl a₀) + b (.inl a₁) ∈ J := by
        rw [← hpair_eq]
        convert hsum_in using 2 with a _
        by_cases h : a = a₀ ∨ a = a₁ <;> simp [h]
      simpa using sub_mem hsum_in' hha₀

lemma beta_levi_dim21_simple (F : Type) [Field F] [CharZero F] :
    Module.finrank F
      (LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) (βF4 F)) 1) = 21 ∧
    IsSimpleLie (AlgebraicClosure F)
      (AlgebraicClosure F ⊗[F]
        LieAlgebra.derivedSeries F (maxParabolicLevi F (F4 F) (aM F) (βF4 F)) 1) := by
  let z0 : Fin 4 → ℚ := ![1, 1, 0, 0]
  let h3c : Fin 3 → Fin 4 → ℚ := ![![1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let d : Fin 3 → ℚ := ![2⁻¹, 1, 1]
  have hz0_sum : ∀ r : F4Root, (∑ k : Fin 4, z0 k * rootWt r k) =
      rootWt r 0 + rootWt r 1 := fun r => by simp [Fin.sum_univ_four, z0]
  have hh3_sum : ∀ (r : F4Root),
      (∑ j : Fin 4, h3c 0 j * rootWt r j) = rootWt r 0 - rootWt r 1 ∧
      (∑ j : Fin 4, h3c 1 j * rootWt r j) = rootWt r 2 ∧
      (∑ j : Fin 4, h3c 2 j * rootWt r j) = rootWt r 3 := fun r =>
    ⟨by simp [Fin.sum_univ_four, h3c]; ring,
     by simp [Fin.sum_univ_four, h3c],
     by simp [Fin.sum_univ_four, h3c]⟩
  have hd_val : d 0 = 2⁻¹ ∧ d 1 = 1 ∧ d 2 = 1 := ⟨rfl, rfl, rfl⟩
  refine levi_derived_absSimple_dim21 F (βF4 F) z0 ⟨0, by simp [z0]⟩ ?_ h3c ?_ ?_ d
    ?_ ?_ ?_ ?_ ?_
  · intro x
    have hsum : (∑ k : Fin 4, (z0 k : F) • hF4 F k) = hF4 F 0 + hF4 F 1 := by
      simp [Fin.sum_univ_four, z0]
    rw [hsum]; constructor
    · intro hx
      exact hx (hF4 F 0 + hF4 F 1)
        ⟨h0M F + h1M F, by simp [βF4, eps0_h0, eps0_h1, eps1_h0, eps1_h1], rfl⟩
    · rintro hx _ ⟨h, hγ, rfl⟩
      have heq01 : eps0 F h = eps1 F h := by
        simp only [βF4, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at hγ
        exact sub_eq_zero.mp ((mul_eq_zero.mp hγ).resolve_left (by norm_num))
      have hh := congrArg Subtype.val (aM_decomp h)
      simp only [heq01, AddMemClass.coe_add, SetLike.val_smul, h0M, h1M, ← smul_add] at hh
      rw [hh, smul_lie, hx, smul_zero]
  · intro a; fin_cases a <;> simp [Fin.sum_univ_four, z0, h3c]
  · intro c cs h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.sum_univ_three, Fin.isValue, z0, h3c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Rat.cast_one, Rat.cast_neg, Rat.cast_zero,
      mul_one, mul_neg, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
    have hc : c = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero (two_ne_zero' F) (by
      calc (2 : F) * c = (c + cs 0) + (c + -cs 0) := by ring
        _ = 0 := by rw [h0, h1, add_zero])
    have hcs0 : cs 0 = 0 := by rw [hc, zero_add] at h0; exact h0
    refine ⟨hc, fun a => by fin_cases a; exact hcs0; exact h2; exact h3⟩
  · intro r hr k
    rw [hz0_sum] at hr
    obtain ⟨s0, s1, s2⟩ := hh3_sum r
    rw [Fin.sum_univ_three, s0, s1, s2, hd_val.1, hd_val.2.1, hd_val.2.2]
    have hc0 : h3c 0 0 = 1 ∧ h3c 0 1 = -1 ∧ h3c 0 2 = 0 ∧ h3c 0 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hc1 : h3c 1 0 = 0 ∧ h3c 1 1 = 0 ∧ h3c 1 2 = 1 ∧ h3c 1 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hc2 : h3c 2 0 = 0 ∧ h3c 2 1 = 0 ∧ h3c 2 2 = 0 ∧ h3c 2 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        hc0, hc1, hc2]; linarith)
  · simp_rw [hz0_sum]
    have h6 : (Finset.univ : Finset Pair4) =
        {⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩,
         ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩, ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩, ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩} := by
      ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    have hsplit : (Finset.univ.filter fun r : F4Root => rootWt r 0 + rootWt r 1 = 0).card =
        (Finset.univ.filter fun x : Fin 4 × Bool =>
          rootWt (.inl x) 0 + rootWt (.inl x) 1 = 0).card +
        (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
          rootWt (.inr (.inl x)) 0 + rootWt (.inr (.inl x)) 1 = 0).card +
        (Finset.univ.filter fun m : Mask =>
          rootWt (.inr (.inr m)) 0 + rootWt (.inr (.inr m)) 1 = 0).card := by
      simp only [Finset.card_filter, Fintype.sum_sum_type]; omega
    rw [hsplit]
    have c1 : (Finset.univ.filter fun x : Fin 4 × Bool =>
        rootWt (.inl x) 0 + rootWt (.inl x) 1 = 0).card = 4 := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fintype.sum_bool, rootWt, bsgn, Fin.ext_iff]; norm_num
    have c2 : (Finset.univ.filter fun x : Pair4 × Bool × Bool =>
        rootWt (.inr (.inl x)) 0 + rootWt (.inr (.inl x)) 1 = 0).card = 6 := by
      have hsumP : ∀ f : Pair4 → ℕ, (∑ x : Pair4, f x) =
          f ⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(0, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(0, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(1, 2), Fin.lt_def.mpr (by norm_num)⟩ +
          f ⟨(1, 3), Fin.lt_def.mpr (by norm_num)⟩ + f ⟨(2, 3), Fin.lt_def.mpr (by norm_num)⟩ := by
        intro f; change (∑ p ∈ (Finset.univ : Finset Pair4), f p) = _; rw [h6]
        have hp_ne : ∀ (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂),
            (a₁.1 ≠ a₂.1 ∨ b₁.1 ≠ b₂.1) → (⟨(a₁, b₁), h₁⟩ : Pair4) ≠ ⟨(a₂, b₂), h₂⟩ := by
          rintro a₁ b₁ a₂ b₂ _ _ h he; have := Prod.mk.inj (Subtype.mk.inj he)
          rcases h with h | h; exact h (congrArg Fin.val this.1); exact h (congrArg Fin.val this.2)
        repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat first | refine ⟨?_, ?_⟩ | exact hp_ne _ _ _ _ _ _ (by norm_num))]
        rw [Finset.sum_singleton]; omega
      rw [Finset.card_filter, Fintype.sum_prod_type, hsumP]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, rootWt, bsgn, Fin.ext_iff]; norm_num
    have c3 : (Finset.univ.filter fun m : Mask =>
        rootWt (.inr (.inr m)) 0 + rootWt (.inr (.inr m)) 1 = 0).card = 8 := by
      let e : {m : Mask // rootWt (.inr (.inr m)) 0 + rootWt (.inr (.inr m)) 1 = 0} ≃
          Bool × Bool × Bool :=
        { toFun := fun m => (m.1 0, m.1 2, m.1 3)
          invFun := fun t => ⟨fun k => match k with
            | 0 => t.1 | 1 => !t.1 | 2 => t.2.1 | 3 => t.2.2,
            by cases t.1 <;> norm_num [rootWt, bsgn]⟩
          left_inv := fun ⟨m, hm⟩ => Subtype.ext (by
            have h1 : m 1 = !m 0 := by
              cases h0 : m 0 <;> cases h1' : m 1 <;> simp [rootWt, h0, h1', bsgn] at hm ⊢
            ext k; fin_cases k <;> simp [h1])
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e]; simp
    rw [c1, c2, c3]
  · intro r _ a
    have h2int : ∀ k : Fin 4, ∃ n : ℤ, -2 ≤ n ∧ n ≤ 2 ∧ 2 * rootWt r k = n := fun k => by
      rcases r with ⟨i, b⟩ | ⟨p, b₁, b₂⟩ | m
      · by_cases h : k = i
        · cases b
          · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_pos h, bsgn]; norm_num⟩
          · exact ⟨2, by omega, by omega, by simp only [rootWt, if_pos h, bsgn]; norm_num⟩
        · exact ⟨0, by omega, by omega, by simp only [rootWt, if_neg h]; norm_num⟩
      · by_cases h1 : k = p.1.1
        · cases b₁
          · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_pos h1, bsgn]; norm_num⟩
          · exact ⟨2, by omega, by omega, by simp only [rootWt, if_pos h1, bsgn]; norm_num⟩
        · by_cases h2 : k = p.1.2
          · cases b₂
            · exact ⟨-2, by omega, by omega, by simp only [rootWt, if_neg h1, if_pos h2, bsgn]; norm_num⟩
            · exact ⟨2, by omega, by omega, by simp only [rootWt, if_neg h1, if_pos h2, bsgn]; norm_num⟩
          · exact ⟨0, by omega, by omega, by simp only [rootWt, if_neg h1, if_neg h2]; norm_num⟩
      · cases h : m k
        · exact ⟨-1, by omega, by omega, by norm_num [rootWt, h, bsgn]⟩
        · exact ⟨1, by omega, by omega, by norm_num [rootWt, h, bsgn]⟩
    obtain ⟨s0, s1, s2⟩ := hh3_sum r
    fin_cases a
    · obtain ⟨n0, _, _, e0⟩ := h2int 0; obtain ⟨n1, _, _, e1⟩ := h2int 1
      exact ⟨n0 - n1, by omega, by omega, by
        change 2 * (∑ j : Fin 4, h3c 0 j * rootWt r j) = _; rw [s0]; push_cast; linarith⟩
    · obtain ⟨n2, _, _, e2⟩ := h2int 2
      exact ⟨n2, by omega, by omega, by
        change 2 * (∑ j : Fin 4, h3c 1 j * rootWt r j) = _; rwa [s1]⟩
    · obtain ⟨n3, _, _, e3⟩ := h2int 3
      exact ⟨n3, by omega, by omega, by
        change 2 * (∑ j : Fin 4, h3c 2 j * rootWt r j) = _; rwa [s2]⟩
  · have hr0_wt : let r : F4Root := .inr (.inl (⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, true, false))
        rootWt r 0 = 1 ∧ rootWt r 1 = -1 ∧ rootWt r 2 = 0 ∧ rootWt r 3 = 0 :=
      ⟨by simp [rootWt, bsgn], by simp [rootWt, bsgn],
       by simp [rootWt, Fin.ext_iff], by simp [rootWt, Fin.ext_iff]⟩
    have hr1_wt : rootWt (.inl (2, true)) 0 = 0 ∧ rootWt (.inl (2, true)) 1 = 0 ∧
        rootWt (.inl (2, true)) 2 = 1 ∧ rootWt (.inl (2, true)) 3 = 0 :=
      ⟨by simp [rootWt, Fin.ext_iff], by simp [rootWt, Fin.ext_iff],
       by simp [rootWt, bsgn], by simp [rootWt, Fin.ext_iff]⟩
    have hr2_wt : rootWt (.inl (3, true)) 0 = 0 ∧ rootWt (.inl (3, true)) 1 = 0 ∧
        rootWt (.inl (3, true)) 2 = 0 ∧ rootWt (.inl (3, true)) 3 = 1 :=
      ⟨by simp [rootWt, Fin.ext_iff], by simp [rootWt, Fin.ext_iff],
       by simp [rootWt, Fin.ext_iff], by simp [rootWt, bsgn]⟩
    intro a; fin_cases a
    · let r0x : F4Root := .inr (.inl (⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, true, false))
      refine ⟨r0x, by rw [hz0_sum, hr0_wt.1, hr0_wt.2.1]; norm_num, 2, by norm_num, fun a' => ?_⟩
      obtain ⟨s0, s1, s2⟩ := hh3_sum r0x
      fin_cases a'
      · simp only [r0x, Fin.zero_eta, Fin.isValue, ↓reduceIte, s0, hr0_wt.1, hr0_wt.2.1]; norm_num
      · simp only [r0x, Fin.mk_one, Fin.isValue, s1, hr0_wt.2.2.1]; rfl
      · simp only [r0x, Fin.reduceFinMk, Fin.isValue, s2, hr0_wt.2.2.2]; rfl
    · refine ⟨.inl (2, true), by rw [hz0_sum, hr1_wt.1, hr1_wt.2.1]; norm_num,
        1, one_ne_zero, fun a' => ?_⟩
      obtain ⟨s0, s1, s2⟩ := hh3_sum (.inl (2, true))
      fin_cases a' <;> simp [s0, s1, s2, hr1_wt.1, hr1_wt.2.1, hr1_wt.2.2.1, hr1_wt.2.2.2]
    · refine ⟨.inl (3, true), by rw [hz0_sum, hr2_wt.1, hr2_wt.2.1]; norm_num,
        1, one_ne_zero, fun a' => ?_⟩
      obtain ⟨s0, s1, s2⟩ := hh3_sum (.inl (3, true))
      fin_cases a' <;> simp [s0, s1, s2, hr2_wt.1, hr2_wt.2.1, hr2_wt.2.2.1, hr2_wt.2.2.2]
  · classical
    intro K _ _ L _ _ b J hopp hact ⟨r₀, hr₀⟩
    let u₀ : Fin 3 → ℚ := fun a => d a * ∑ j : Fin 4, h3c a j * rootWt r₀.1 j
    have hu₀_in : (∑ a : Fin 3, (u₀ a : K) • b (.inl a)) ∈ J := hopp r₀ hr₀
    have hu₀_nz : u₀ 0 ≠ 0 ∨ u₀ 1 ≠ 0 ∨ u₀ 2 ≠ 0 := by
      obtain ⟨s0, s1, s2⟩ := hh3_sum r₀.1
      have hz := (hz0_sum r₀.1).symm.trans r₀.2
      obtain ⟨k, hk⟩ := rootWt_exists_ne_zero r₀.1
      by_contra hall; push Not at hall
      rcases hall with ⟨e0, e1, e2⟩
      have v0 : u₀ 0 = 2⁻¹ * (rootWt r₀.1 0 - rootWt r₀.1 1) := by dsimp [u₀]; rw [hd_val.1, s0]
      have v1 : u₀ 1 = rootWt r₀.1 2 := by dsimp [u₀]; rw [hd_val.2.1, one_mul, s1]
      have v2 : u₀ 2 = rootWt r₀.1 3 := by dsimp [u₀]; rw [hd_val.2.2, one_mul, s2]
      rw [v0] at e0; rw [v1] at e1; rw [v2] at e2
      have rz0 : rootWt r₀.1 0 = 0 := by linarith
      have rz1 : rootWt r₀.1 1 = 0 := by linarith
      fin_cases k
      · exact hk rz0
      · exact hk rz1
      · exact hk e1
      · exact hk e2
    let qpos : ℚ → Bool := fun q => if 0 ≤ q then true else false
    let b₀ : Bool := qpos (u₀ 0)
    let b₂ : Bool := qpos (u₀ 1)
    let b₃ : Bool := qpos (u₀ 2)
    let m : Mask := fun k => match k with | 0 => b₀ | 1 => !b₀ | 2 => b₂ | 3 => b₃
    have hm0 : m 0 = b₀ := rfl
    have hm1 : m 1 = !b₀ := rfl
    let rm : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} :=
      ⟨.inr (.inr m), by
        rw [hz0_sum]; change 2⁻¹ * bsgn (m 0) + 2⁻¹ * bsgn (m 1) = 0
        rw [hm0, hm1]; cases hb : b₀ <;> norm_num [bsgn]⟩
    have hrm_wt : (∑ j : Fin 4, h3c 0 j * rootWt rm.1 j) = bsgn b₀ ∧
        (∑ j : Fin 4, h3c 1 j * rootWt rm.1 j) = 2⁻¹ * bsgn b₂ ∧
        (∑ j : Fin 4, h3c 2 j * rootWt rm.1 j) = 2⁻¹ * bsgn b₃ := by
      obtain ⟨s0, s1, s2⟩ := hh3_sum rm.1
      rw [s0, s1, s2]
      refine ⟨?_, rfl, rfl⟩
      change 2⁻¹ * bsgn (m 0) - 2⁻¹ * bsgn (m 1) = bsgn b₀
      rw [hm0, hm1]; cases hb : b₀ <;> norm_num [bsgn]
    have hpos_term : ∀ q : ℚ, 0 ≤ q * bsgn (qpos q) ∧
        (q ≠ 0 → 0 < q * bsgn (qpos q)) := fun q => by
      by_cases h : 0 ≤ q
      · have h1 : bsgn (qpos q) = 1 := by rw [show qpos q = true from if_pos h]; rfl
        rw [h1, mul_one]; exact ⟨h, fun hne => lt_of_le_of_ne h hne.symm⟩
      · have h1 : bsgn (qpos q) = -1 := by rw [show qpos q = false from if_neg h]; rfl
        rw [h1, mul_neg, mul_one]; exact ⟨by linarith, fun _ => by linarith⟩
    have hrm_in : b (.inr rm) ∈ J := hact u₀ rm hu₀_in (by
      rw [Fin.sum_univ_three, hrm_wt.1, hrm_wt.2.1, hrm_wt.2.2]
      have p0 := hpos_term (u₀ 0); have p1 := hpos_term (u₀ 1); have p2 := hpos_term (u₀ 2)
      have hgt : 0 < u₀ 0 * bsgn b₀ + u₀ 1 * (2⁻¹ * bsgn b₂) + u₀ 2 * (2⁻¹ * bsgn b₃) := by
        rcases hu₀_nz with h | h | h
        · have := p0.2 h; linarith [p1.1, p2.1]
        · have := p1.2 h; linarith [p0.1, p2.1]
        · have := p2.2 h; linarith [p0.1, p1.1]
      exact hgt.ne')
    let um : Fin 3 → ℚ := fun a => d a * ∑ j : Fin 4, h3c a j * rootWt rm.1 j
    have hum_in : (∑ a : Fin 3, (um a : K) • b (.inl a)) ∈ J := hopp rm hrm_in
    have hum_val : um 0 = 2⁻¹ * bsgn b₀ ∧ um 1 = 2⁻¹ * bsgn b₂ ∧ um 2 = 2⁻¹ * bsgn b₃ :=
      ⟨by dsimp [um]; rw [hd_val.1, hrm_wt.1],
       by dsimp [um]; rw [hd_val.2.1, one_mul, hrm_wt.2.1],
       by dsimp [um]; rw [hd_val.2.2, one_mul, hrm_wt.2.2]⟩
    intro a; fin_cases a
    · let r0 : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} :=
        ⟨.inr (.inl (⟨(0, 1), Fin.lt_def.mpr (by norm_num)⟩, true, false)),
          by rw [hz0_sum]; norm_num [rootWt, bsgn]⟩
      have hw0 : (∑ j : Fin 4, h3c 0 j * rootWt r0.1 j) = 2 ∧
          (∑ j : Fin 4, h3c 1 j * rootWt r0.1 j) = 0 ∧
          (∑ j : Fin 4, h3c 2 j * rootWt r0.1 j) = 0 := by
        obtain ⟨s0, s1, s2⟩ := hh3_sum r0.1
        refine ⟨by rw [s0]; norm_num [r0, rootWt, bsgn],
          by rw [s1]; simp [r0, rootWt, Fin.ext_iff],
          by rw [s2]; simp [r0, rootWt, Fin.ext_iff]⟩
      have hr0_in : b (.inr r0) ∈ J := hact um r0 hum_in (by
        rw [Fin.sum_univ_three, hum_val.1, hum_val.2.1, hum_val.2.2, hw0.1, hw0.2.1, hw0.2.2]
        simpa using bsgn_ne_zero b₀)
      have := hopp r0 hr0_in
      rw [Fin.sum_univ_three, hw0.1, hw0.2.1, hw0.2.2, hd_val.1] at this
      simpa using this
    · let r1 : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} :=
        ⟨.inl (2, true), by rw [hz0_sum]; simp [rootWt, Fin.ext_iff]⟩
      have hw1 : (∑ j : Fin 4, h3c 0 j * rootWt r1.1 j) = 0 ∧
          (∑ j : Fin 4, h3c 1 j * rootWt r1.1 j) = 1 ∧
          (∑ j : Fin 4, h3c 2 j * rootWt r1.1 j) = 0 := by
        obtain ⟨s0, s1, s2⟩ := hh3_sum r1.1
        refine ⟨by rw [s0]; simp [r1, rootWt, Fin.ext_iff],
          by rw [s1]; simp [r1, rootWt, bsgn],
          by rw [s2]; simp [r1, rootWt, Fin.ext_iff]⟩
      have hr1_in : b (.inr r1) ∈ J := hact um r1 hum_in (by
        rw [Fin.sum_univ_three, hum_val.1, hum_val.2.1, hum_val.2.2, hw1.1, hw1.2.1, hw1.2.2]
        simpa using bsgn_ne_zero b₂)
      have := hopp r1 hr1_in
      rw [Fin.sum_univ_three, hw1.1, hw1.2.1, hw1.2.2, hd_val.2.1] at this
      simpa using this
    · let r2 : {r : F4Root // (∑ k : Fin 4, z0 k * rootWt r k) = 0} :=
        ⟨.inl (3, true), by rw [hz0_sum]; simp [rootWt, Fin.ext_iff]⟩
      have hw2 : (∑ j : Fin 4, h3c 0 j * rootWt r2.1 j) = 0 ∧
          (∑ j : Fin 4, h3c 1 j * rootWt r2.1 j) = 0 ∧
          (∑ j : Fin 4, h3c 2 j * rootWt r2.1 j) = 1 := by
        obtain ⟨s0, s1, s2⟩ := hh3_sum r2.1
        refine ⟨by rw [s0]; simp [r2, rootWt, Fin.ext_iff],
          by rw [s1]; simp [r2, rootWt, Fin.ext_iff],
          by rw [s2]; simp [r2, rootWt, bsgn]⟩
      have hr2_in : b (.inr r2) ∈ J := hact um r2 hum_in (by
        rw [Fin.sum_univ_three, hum_val.1, hum_val.2.1, hum_val.2.2, hw2.1, hw2.2.1, hw2.2.2]
        simpa using bsgn_ne_zero b₃)
      have := hopp r2 hr2_in
      rw [Fin.sum_univ_three, hw2.1, hw2.2.1, hw2.2.2, hd_val.2.2] at this
      simpa using this

theorem main_disproof : ¬ (type_of% @OMA.S_mo_347699.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrel := isRelRankTwo_F4 ℚ_[2]
  obtain ⟨hdα, hsα⟩ := alpha_levi_dim21_simple ℚ_[2]
  obtain ⟨hdβ, hsβ⟩ := beta_levi_dim21_simple ℚ_[2]
  have : FiniteDimensional ℚ_[2] (F4 ℚ_[2]) := Module.Finite.of_basis (f4Basis ℚ_[2])
  rcases hmain 2 ℚ_[2] (F4 ℚ_[2]) (aM ℚ_[2]) (αF4 ℚ_[2]) (βF4 ℚ_[2])
      (SαF4 ℚ_[2]) (SβF4 ℚ_[2]) hrel with hα | hβ
  · exact not_isIsogenousToSLnD_of_absSimple_dim21 ℚ_[2] _ hdα hsα hα
  · exact not_isIsogenousToSLnD_of_absSimple_dim21 ℚ_[2] _ hdβ hsβ hβ

end SplitF4

end MO347699

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347699.main) := MO347699.main_disproof
