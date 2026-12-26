import OMAStatements.S_mo_159043
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Solution to MathOverflow 159043

Affirmative proof that for every field `K` (of arbitrary characteristic), every Lie algebra `L`
over `K` (of arbitrary dimension), every Lie ideal `I` of `L`, and every `n : Nat`, every
Chevalley-Eilenberg `n`-cocycle `phi : Lambda^n L -> U(I)` lifts to a restriction-compatible
total `n`-cocycle in `bigoplus_{p + q = n} Hom_K(Lambda^p L, Hom_K(U(I)^{otimes q}, U(I)))`.

## Proof outline

1. Establish the adjoint-derivation `L`-action on `N = U(I)` and a self-contained
   characteristic-free Poincare-Birkhoff-Witt linear equivalence `U(G) ~= (Mono A ->_0 K)` for
   any well-ordered `K`-basis of a Lie algebra `G`.
2. Construct the Chevalley-Eilenberg and Hochschild differentials (`d_CE^2 = 0`, `d_H^2 = 0`),
   the total differential `D` (`D^2 = 0`), and the shuffle-contraction operators `shMap`
   satisfying `(shMap u)^2 = 0`, the Cartan homotopy identity with `d_H`, and closure of the
   restriction-compatible subcomplex `E^*` under `D`.
3. Build the two-sided Koszul `U(I)`-bimodule resolution `K_*` with PBW-filtered contracting
   homotopy, bar-to-Koszul bimodule chain map `psiK`, and universal `U(I)`-bimodule bar chain
   homotopy between `psiCochain . altUea` and `id`, proving that every Hochschild `(r + 1)`-cocycle
   in `ker(altUea)` is `d_H f` for some Hochschild `r`-cochain `f` in `ker(altUea)`.
4. Choose a `K`-linear complement `L = I + Q` and well-ordered Hamel bases of `I` and `Q`, define
   a recursive shuffle-wedge extension into `E^*`, lift `phi` inductively along the `Q`-degree
   filtration to `c_0 in E^n` with top component `phi`, and inductively trivialize the obstruction
   cocycle `D c_0 in Z^{n+1}(ker(topAlt))` as `D u` with `u in ker(topAlt)`, yielding `c = c_0 - u`.
-/

namespace OMA.P_mo_159043

open OMA.S_mo_159043

section EnvelopingAct

variable {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L] (I : LieIdeal K L)

lemma uea_ι_lie {G : Type} [LieRing G] [LieAlgebra K G] (x y : G) :
    UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K y -
        UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K x :=
  @LieHom.map_lie K G _ _ _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
    (UniversalEnvelopingAlgebra.ι K) x y

lemma uea_adjoin_range_ι (K G : Type) [CommRing K] [LieRing G] [LieAlgebra K G] :
    Algebra.adjoin K (Set.range (UniversalEnvelopingAlgebra.ι K (L := G))) = ⊤ := by
  rw [eq_top_iff]
  rintro x _
  refine Quot.inductionOn x fun t => ?_
  change UniversalEnvelopingAlgebra.mkAlgHom K G t ∈ _
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | ι b => exact Algebra.subset_adjoin ⟨b, rfl⟩
  | mul u v hu hv => rw [map_mul]; exact Subalgebra.mul_mem _ hu hv
  | add u v hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv

lemma uea_deriv_ext {G : Type} [LieRing G] [LieAlgebra K G]
    (D₁ D₂ : UniversalEnvelopingAlgebra K G →ₗ[K] UniversalEnvelopingAlgebra K G)
    (h1 : D₁ 1 = D₂ 1)
    (hmul : ∀ x y, D₁ (x * y) = D₁ x * y + x * D₁ y)
    (hmul₂ : ∀ x y, D₂ (x * y) = D₂ x * y + x * D₂ y)
    (hι : ∀ b : G, D₁ (UniversalEnvelopingAlgebra.ι K b) =
      D₂ (UniversalEnvelopingAlgebra.ι K b)) :
    D₁ = D₂ := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K G) :=
    { carrier := {x | D₁ x = D₂ x}
      mul_mem' := fun {x y} hx hy => by
        change D₁ (x * y) = D₂ (x * y)
        change D₁ x = D₂ x at hx; change D₁ y = D₂ y at hy
        rw [hmul, hmul₂, hx, hy]
      one_mem' := h1
      add_mem' := fun {x y} hx hy => by
        change D₁ (x + y) = D₂ (x + y)
        rw [map_add, map_add, hx, hy]
      zero_mem' := by change D₁ 0 = D₂ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun r => by
        change D₁ (algebraMap K _ r) = D₂ (algebraMap K _ r)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1] }
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : Algebra.adjoin K (Set.range (UniversalEnvelopingAlgebra.ι K (L := G))) ≤ S := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      exact hι b
    exact hle (uea_adjoin_range_ι K G ▸ Algebra.mem_top)
  ext x
  have hx : x ∈ S := htop ▸ Algebra.mem_top
  exact hx

lemma adjointBlockAlgHom_apply (a : L) (x : UniversalEnvelopingAlgebra K I)
    (p : UniversalEnvelopingAlgebra K I × UniversalEnvelopingAlgebra K I) :
    adjointBlockAlgHom I a x p = (x * p.1, x * p.2 + envelopingAct I a x * p.1) := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K I) :=
    { carrier := {y | ∀ q : UniversalEnvelopingAlgebra K I × UniversalEnvelopingAlgebra K I,
        adjointBlockAlgHom I a y q = (y * q.1, y * q.2 + envelopingAct I a y * q.1)}
      mul_mem' := fun {y z} hy hz q => by
        have hmul : adjointBlockAlgHom I a (y * z) q =
            adjointBlockAlgHom I a y (adjointBlockAlgHom I a z q) := by
          rw [map_mul]; rfl
        have hact : envelopingAct I a (y * z) =
            y * envelopingAct I a z + envelopingAct I a y * z := by
          change (adjointBlockAlgHom I a (y * z) (1, 0)).2 = _
          rw [map_mul]
          change (adjointBlockAlgHom I a y (adjointBlockAlgHom I a z (1, 0))).2 = _
          rw [hz (1, 0), hy]
          simp
        rw [hmul, hz q, hy, hact]
        refine Prod.ext (by simp [mul_assoc]) (by simp only [mul_add, add_mul, mul_assoc]; abel)
      one_mem' := fun q => by
        have h0 : envelopingAct I a 1 = 0 := by
          change (adjointBlockAlgHom I a 1 (1, 0)).2 = 0
          rw [map_one]; rfl
        rw [map_one, h0]; simp
      add_mem' := fun {y z} hy hz q => by
        rw [map_add, LinearMap.add_apply, hy q, hz q, map_add]
        refine Prod.ext (by simp [add_mul]) (by dsimp only [Prod.snd_add]; simp only [add_mul]; abel)
      zero_mem' := fun q => by
        rw [map_zero, map_zero]; exact Prod.ext (by simp) (by simp)
      algebraMap_mem' := fun r q => by
        have h0 : envelopingAct I a 1 = 0 := by
          change (adjointBlockAlgHom I a 1 (1, 0)).2 = 0
          rw [map_one]; rfl
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, h0]
        ext <;> simp }
  have hle : Algebra.adjoin K (Set.range (UniversalEnvelopingAlgebra.ι K (L := I))) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩ q
    have hb : ∀ q', adjointBlockAlgHom I a (UniversalEnvelopingAlgebra.ι K b) q' =
        derivBlockEnd (UniversalEnvelopingAlgebra.ι K b)
          (UniversalEnvelopingAlgebra.ι K ⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩) q' := fun q' => by
      unfold adjointBlockAlgHom
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    have he : envelopingAct I a (UniversalEnvelopingAlgebra.ι K b) =
        UniversalEnvelopingAlgebra.ι K ⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩ := by
      change (adjointBlockAlgHom I a (UniversalEnvelopingAlgebra.ι K b) (1, 0)).2 = _
      rw [hb]; simp [derivBlockEnd]
    rw [hb, he]; rfl
  exact hle (uea_adjoin_range_ι K I ▸ Algebra.mem_top) p

lemma envelopingAct_one (a : L) : envelopingAct I a 1 = 0 := by
  change (adjointBlockAlgHom I a 1 (1, 0)).2 = 0
  rw [map_one]; rfl

lemma envelopingAct_algebraMap (a : L) (r : K) :
    envelopingAct I a (algebraMap K _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, envelopingAct_one, smul_zero]

lemma envelopingAct_mul (a : L) (x y : UniversalEnvelopingAlgebra K I) :
    envelopingAct I a (x * y) = envelopingAct I a x * y + x * envelopingAct I a y := by
  change (adjointBlockAlgHom I a (x * y) (1, 0)).2 = _
  rw [map_mul]
  change (adjointBlockAlgHom I a x (adjointBlockAlgHom I a y (1, 0))).2 = _
  rw [adjointBlockAlgHom_apply, adjointBlockAlgHom_apply]
  simp [add_comm]

lemma envelopingAct_ι (a : L) (b : I) :
    envelopingAct I a (UniversalEnvelopingAlgebra.ι K b) =
      UniversalEnvelopingAlgebra.ι K ⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩ := by
  change (adjointBlockAlgHom I a (UniversalEnvelopingAlgebra.ι K b) (1, 0)).2 = _
  unfold adjointBlockAlgHom
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  simp [derivBlockEnd]

lemma envelopingAct_add_left (a₁ a₂ : L) :
    envelopingAct I (a₁ + a₂) = envelopingAct I a₁ + envelopingAct I a₂ := by
  refine uea_deriv_ext _ _ ?_ (envelopingAct_mul I _) ?_ ?_
  · simp [envelopingAct_one]
  · intro x y; simp [envelopingAct_mul, add_mul, mul_add]; abel
  · intro b
    simp only [LinearMap.add_apply, envelopingAct_ι, ← map_add]
    exact congrArg (UniversalEnvelopingAlgebra.ι K) (Subtype.ext (add_lie a₁ a₂ (b : L)))

lemma envelopingAct_smul_left (r : K) (a : L) :
    envelopingAct I (r • a) = r • envelopingAct I a := by
  refine uea_deriv_ext _ _ ?_ (envelopingAct_mul I _) ?_ ?_
  · simp [envelopingAct_one]
  · intro x y; simp only [LinearMap.smul_apply, envelopingAct_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  · intro b
    simp only [LinearMap.smul_apply, envelopingAct_ι, ← map_smul]
    exact congrArg (UniversalEnvelopingAlgebra.ι K) (Subtype.ext (smul_lie r a (b : L)))

lemma envelopingAct_lie (a₁ a₂ : L) (x : UniversalEnvelopingAlgebra K I) :
    envelopingAct I ⁅a₁, a₂⁆ x =
      envelopingAct I a₁ (envelopingAct I a₂ x) -
        envelopingAct I a₂ (envelopingAct I a₁ x) := by
  let D₂ : UniversalEnvelopingAlgebra K I →ₗ[K] UniversalEnvelopingAlgebra K I :=
    (envelopingAct I a₁).comp (envelopingAct I a₂) -
      (envelopingAct I a₂).comp (envelopingAct I a₁)
  suffices h : envelopingAct I ⁅a₁, a₂⁆ = D₂ from congrArg (fun f => f x) h
  refine uea_deriv_ext _ _ ?_ (envelopingAct_mul I _) ?_ ?_
  · simp [D₂, envelopingAct_one]
  · intro u v
    simp only [D₂, LinearMap.sub_apply, LinearMap.comp_apply, envelopingAct_mul, map_add,
      sub_mul, mul_sub]
    abel
  · intro b
    simp only [D₂, LinearMap.sub_apply, LinearMap.comp_apply, envelopingAct_ι, ← map_sub]
    refine congrArg (UniversalEnvelopingAlgebra.ι K) (Subtype.ext ?_)
    change ⁅⁅a₁, a₂⁆, (b : L)⁆ = ⁅a₁, ⁅a₂, (b : L)⁆⁆ - ⁅a₂, ⁅a₁, (b : L)⁆⁆
    rw [leibniz_lie a₁ a₂ (b : L)]; abel

lemma envelopingAct_ideal (b : I) (x : UniversalEnvelopingAlgebra K I) :
    envelopingAct I (b : L) x =
      UniversalEnvelopingAlgebra.ι K b * x - x * UniversalEnvelopingAlgebra.ι K b := by
  let u := UniversalEnvelopingAlgebra.ι K b
  let D₂ : UniversalEnvelopingAlgebra K I →ₗ[K] UniversalEnvelopingAlgebra K I :=
    { toFun := fun y => u * y - y * u
      map_add' := fun y z => by simp only [mul_add, add_mul]; abel
      map_smul' := fun r y => by simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  suffices h : envelopingAct I (b : L) = D₂ from congrArg (fun f => f x) h
  refine uea_deriv_ext _ _ ?_ (envelopingAct_mul I _) ?_ ?_
  · simp [D₂, envelopingAct_one]
  · intro y z; simp only [D₂, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, sub_mul, mul_sub]; abel
  · intro b'
    simp only [D₂, LinearMap.coe_mk, AddHom.coe_mk, envelopingAct_ι, u, ← uea_ι_lie]
    rfl

end EnvelopingAct

section PBW

abbrev Mono (A : Type) [LinearOrder A] : Type :=
  { l : List A // l.Pairwise (· ≤ ·) }

def emptyMono (A : Type) [LinearOrder A] : Mono A := ⟨[], List.Pairwise.nil⟩

def singleMono {A : Type} [LinearOrder A] (a : A) : Mono A :=
  ⟨[a], List.pairwise_singleton _ a⟩

def consMono {A : Type} [LinearOrder A] (a : A) (m : Mono A)
    (ha : ∀ x ∈ m.1, a ≤ x) : Mono A :=
  ⟨a :: m.1, List.pairwise_cons.mpr ⟨ha, m.2⟩⟩

lemma consMono_of_head {A : Type} [LinearOrder A] (a b : A) (rest : List A)
    (hm : (b :: rest).Pairwise (· ≤ ·)) (hab : a ≤ b) :
    ∀ x ∈ b :: rest, a ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hxr
  · exact hab
  · exact le_trans hab ((List.pairwise_cons.mp hm).1 x hxr)

def ordInsList {A : Type} [LinearOrder A] (a : A) : List A → List A
  | [] => [a]
  | b :: rest => if a ≤ b then a :: b :: rest else b :: ordInsList a rest

lemma mem_ordInsList {A : Type} [LinearOrder A] (a : A) :
    ∀ (l : List A) (x : A), x ∈ ordInsList a l ↔ x = a ∨ x ∈ l
  | [], x => by simp [ordInsList]
  | b :: rest, x => by
      simp only [ordInsList]
      split_ifs with h
      · simp
      · simp only [List.mem_cons, mem_ordInsList a rest x]; tauto

lemma ordInsList_pairwise {A : Type} [LinearOrder A] (a : A) :
    ∀ {l : List A}, l.Pairwise (· ≤ ·) → (ordInsList a l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ a
  | b :: rest, hl => by
      rcases List.pairwise_cons.mp hl with ⟨hb, hrest⟩
      simp only [ordInsList]
      split_ifs with h
      · exact List.pairwise_cons.mpr ⟨consMono_of_head a b rest hl h, hl⟩
      · have hba : b ≤ a := le_of_not_ge h
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ordInsList_pairwise a hrest⟩
        rcases (mem_ordInsList a rest x).mp hx with rfl | hxr
        · exact hba
        · exact hb x hxr

lemma ordInsList_length {A : Type} [LinearOrder A] (a : A) :
    ∀ l : List A, (ordInsList a l).length = l.length + 1
  | [] => rfl
  | b :: rest => by
      simp only [ordInsList]
      split_ifs <;> simp [ordInsList_length a rest]

def ordIns {A : Type} [LinearOrder A] (a : A) (m : Mono A) : Mono A :=
  ⟨ordInsList a m.1, ordInsList_pairwise a m.2⟩

lemma ordIns_le_all {A : Type} [LinearOrder A] {c a : A} {m : Mono A}
    (hca : c ≤ a) (hcm : ∀ x ∈ m.1, c ≤ x) :
    ∀ x ∈ (ordIns a m).1, c ≤ x := by
  intro x hx
  rcases (mem_ordInsList a m.1 x).mp hx with rfl | hxm
  · exact hca
  · exact hcm x hxm

lemma le_all_of_head_eq {A : Type} [LinearOrder A] {a b : A} {rest : List A}
    {m : Mono A} (hm : m.1 = b :: rest) (hab : a ≤ b) :
    ∀ x ∈ m.1, a ≤ x := by
  have hmp : List.Pairwise (· ≤ ·) (b :: rest) := hm ▸ m.2
  intro x hx; rw [hm] at hx
  rcases List.mem_cons.mp hx with rfl | hxr
  · exact hab
  · exact le_trans hab ((List.pairwise_cons.mp hmp).1 x hxr)

noncomputable def pbwMulGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) : ℕ → A → Mono A → (Mono A →₀ K)
  | 0, a, _ => Finsupp.single (singleMono a) 1
  | k + 1, a, m =>
      match hm : m.1 with
      | [] => Finsupp.single (singleMono a) 1
      | b :: rest =>
          if hab : a ≤ b then
            Finsupp.single (consMono a m (le_all_of_head_eq hm hab)) 1
          else
            let mr : Mono A := ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
            let step := pbwMulGen β k a mr
            let term1 := step.sum fun m' c =>
              c • (match hm' : m'.1 with
                | [] => Finsupp.single (singleMono b) 1
                | b' :: _ =>
                    if hbb' : b ≤ b' then
                      Finsupp.single (consMono b m' (le_all_of_head_eq hm' hbb')) 1
                    else
                      pbwMulGen β k b m')
            let term2 := (β.repr ⁅β a, β b⁆).sum fun d c => c • pbwMulGen β k d mr
            term1 + term2

lemma pbwMulGen_leading {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    ∀ (k : ℕ) (a : A) (m : Mono A), m.1.length ≤ k →
      ∀ m' ∈ (pbwMulGen β k a m - Finsupp.single (ordIns a m) 1).support,
        m'.1.length ≤ m.1.length
  | 0, a, m, hk => by
      have hnil : m = emptyMono A := Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk))
      subst hnil
      have heq : ordIns a (emptyMono A) = singleMono a := rfl
      simp [pbwMulGen, heq]
  | k + 1, a, m, hk => by
      classical
      have hsub_supp : ∀ {X : Type} [DecidableEq X] (u v : X →₀ K) {x : X},
          x ∈ (u + v).support → x ∈ u.support ∨ x ∈ v.support := by
        intro X _ u v x hx
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
        by_cases hu : u x = 0
        · right; rw [Finsupp.mem_support_iff]; intro hv; exact hx (by rw [hu, hv, add_zero])
        · left; exact Finsupp.mem_support_iff.mpr hu
      have hsum_supp : ∀ {X Y : Type} [DecidableEq Y] (f : X →₀ K) (g : X → K → (Y →₀ K)) {y : Y},
          y ∈ (f.sum g).support → ∃ x ∈ f.support, y ∈ (g x (f x)).support := by
        intro X Y _ f g y hy
        rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hy
        obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        exact ⟨x, hx, Finsupp.mem_support_iff.mpr hne⟩
      have hdeg_of : ∀ (a₀ : A) (m₀ : Mono A) (hm₀ : m₀.1.length ≤ k) (w : Mono A),
          w ∈ (pbwMulGen β k a₀ m₀).support → w.1.length ≤ m₀.1.length + 1 := by
        intro a₀ m₀ hm₀ w hw
        by_cases hwo : w = ordIns a₀ m₀
        · rw [hwo]; simp [ordIns, ordInsList_length]
        · have hw' : w ∈ (pbwMulGen β k a₀ m₀ - Finsupp.single (ordIns a₀ m₀) 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hwo, sub_zero]
            exact Finsupp.mem_support_iff.mp hw
          exact le_trans (pbwMulGen_leading β k a₀ m₀ hm₀ w hw') (Nat.le_succ _)
      rcases m with ⟨_ | ⟨b, rest⟩, hmp⟩
      · have heq : ordIns a ⟨[], hmp⟩ = singleMono a := rfl
        dsimp only [pbwMulGen]; rw [heq]; simp
      · have hm : (⟨b :: rest, hmp⟩ : Mono A).1 = b :: rest := rfl
        let m : Mono A := ⟨b :: rest, hmp⟩
        exact (by
          have hmr_le : rest.length ≤ k := Nat.le_of_succ_le_succ hk
          have hmlen : m.1.length = rest.length + 1 := rfl
          dsimp only [pbwMulGen]
          split_ifs with hab
          · have ho : ordIns a ⟨b :: rest, hmp⟩ = consMono a ⟨b :: rest, hmp⟩ (le_all_of_head_eq rfl hab) :=
              Subtype.ext (by dsimp [ordIns, consMono, ordInsList]; rw [if_pos hab])
            rw [ho, sub_self, Finsupp.support_zero]; intro _ h; exact absurd h (Finset.notMem_empty _)
          · let mr : Mono A := ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
            have hba : b ≤ a := le_of_not_ge hab
            have hbmr : ∀ x ∈ mr.1, b ≤ x := (List.pairwise_cons.mp (hm ▸ m.2)).1
            have hbo : ∀ x ∈ (ordIns a mr).1, b ≤ x := ordIns_le_all hba hbmr
            have hcons_o : consMono b (ordIns a mr) hbo = ordIns a m :=
              Subtype.ext (by dsimp [consMono, ordIns, mr, m, ordInsList]; rw [if_neg hab])
            let low := pbwMulGen β k a mr - Finsupp.single (ordIns a mr) 1
            have hstep : pbwMulGen β k a mr = Finsupp.single (ordIns a mr) 1 + low := by
              simp [low]
            let g : Mono A → (Mono A →₀ K) := fun m₁ =>
              match hm₁ : m₁.1 with
              | [] => Finsupp.single (singleMono b) 1
              | b' :: _ =>
                  if hbb' : b ≤ b' then
                    Finsupp.single (consMono b m₁ (le_all_of_head_eq hm₁ hbb')) 1
                  else
                    pbwMulGen β k b m₁
            have hgo : g (ordIns a mr) = Finsupp.single (ordIns a m) 1 := by
              dsimp only [g]
              rcases ho_eq : ordIns a mr with ⟨_ | ⟨b', rest'⟩, hop⟩
              · have := ordInsList_length a mr.1
                change (ordIns a mr).1.length = _ at this; rw [ho_eq] at this; simp at this
              · have hbb' : b ≤ b' := hbo b' (ho_eq ▸ List.mem_cons_self)
                dsimp only; rw [dif_pos hbb']
                have he : consMono b ⟨b' :: rest', hop⟩ (le_all_of_head_eq rfl hbb') = ordIns a m := by
                  rw [← hcons_o]; exact Subtype.ext (congrArg (b :: ·) (congrArg Subtype.val ho_eq.symm))
                rw [he]
            have hlin : (pbwMulGen β k a mr).sum (fun m₁ c => c • g m₁) =
                Finsupp.single (ordIns a m) 1 + low.sum (fun m₁ c => c • g m₁) := by
              have h0s : ∀ m₁ : Mono A, (0 : K) • g m₁ = 0 := fun _ => zero_smul _ _
              have has : ∀ (m₁ : Mono A) (c₁ c₂ : K), (c₁ + c₂) • g m₁ = c₁ • g m₁ + c₂ • g m₁ :=
                fun _ c₁ c₂ => add_smul c₁ c₂ _
              rw [hstep, Finsupp.sum_add_index' h0s has,
                Finsupp.sum_single_index (h0s _), one_smul, hgo]
            have hgoal_eq : (pbwMulGen β k a ⟨rest, (List.pairwise_cons.mp hmp).2⟩).sum
                (fun m' c => c • (match hm' : m'.1 with
                  | [] => Finsupp.single (singleMono b) 1
                  | b' :: _ =>
                      if hbb' : b ≤ b' then
                        Finsupp.single (consMono b m' (le_all_of_head_eq hm' hbb')) 1
                      else pbwMulGen β k b m')) =
                (pbwMulGen β k a mr).sum (fun m₁ c => c • g m₁) := rfl
            rw [hgoal_eq]
            have hcancel : Finsupp.single (ordIns a m) (1 : K) + low.sum (fun m₁ c => c • g m₁) +
                ((β.repr ⁅β a, β b⁆).sum fun d c => c • pbwMulGen β k d mr) -
                Finsupp.single (ordIns a m) 1 =
                low.sum (fun m₁ c => c • g m₁) +
                ((β.repr ⁅β a, β b⁆).sum fun d c => c • pbwMulGen β k d mr) := by abel
            rw [hlin, hcancel]
            intro w hw
            rcases hsub_supp _ _ hw with hw1 | hw2
            · obtain ⟨m₁, hm₁, hwm₁⟩ := hsum_supp _ _ hw1
              have hm₁_len : m₁.1.length ≤ rest.length :=
                pbwMulGen_leading β k a mr hmr_le m₁ hm₁
              have hwg : w ∈ (g m₁).support := Finsupp.support_smul hwm₁
              dsimp only [g] at hwg
              rcases m₁ with ⟨_ | ⟨b', rest'⟩, hm₁p⟩
              · dsimp only at hwg
                have hw_eq : w = singleMono b :=
                  Finset.mem_singleton.mp (Finsupp.support_single_subset hwg)
                rw [hw_eq, hmlen]; simp [singleMono]
              · dsimp only at hwg
                split_ifs at hwg with hbb'
                · have hw_eq : w = consMono b ⟨b' :: rest', hm₁p⟩ (le_all_of_head_eq rfl hbb') :=
                    Finset.mem_singleton.mp (Finsupp.support_single_subset hwg)
                  have hm₁l : rest'.length + 1 ≤ rest.length := hm₁_len
                  rw [hw_eq, hmlen]; change rest'.length + 1 + 1 ≤ rest.length + 1; omega
                · rw [hmlen]
                  exact le_trans (hdeg_of b ⟨b' :: rest', hm₁p⟩ (le_trans hm₁_len hmr_le) w hwg)
                    (Nat.succ_le_succ hm₁_len)
            · obtain ⟨d, _, hwd⟩ := hsum_supp _ _ hw2
              rw [hmlen]; exact hdeg_of d mr hmr_le w (Finsupp.support_smul hwd)
        )

lemma pbwMulGen_fuel {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    ∀ (k₁ k₂ : ℕ) (a : A) (m : Mono A), m.1.length ≤ k₁ → m.1.length ≤ k₂ →
      pbwMulGen β k₁ a m = pbwMulGen β k₂ a m
  | 0, 0, _, _, _, _ => rfl
  | 0, k₂ + 1, a, ⟨[], _⟩, _, _ => rfl
  | 0, _ + 1, _, ⟨_ :: _, _⟩, h1, _ => by simp at h1
  | k₁ + 1, 0, a, ⟨[], _⟩, _, _ => rfl
  | _ + 1, 0, _, ⟨_ :: _, _⟩, _, h2 => by simp at h2
  | k₁ + 1, k₂ + 1, a, ⟨[], _⟩, _, _ => rfl
  | k₁ + 1, k₂ + 1, a, ⟨b :: rest, hmp⟩, h1, h2 => by
      classical
      have hr1 : rest.length ≤ k₁ := Nat.le_of_succ_le_succ h1
      have hr2 : rest.length ≤ k₂ := Nat.le_of_succ_le_succ h2
      let mr : Mono A := ⟨rest, (List.pairwise_cons.mp hmp).2⟩
      exact (by
          dsimp only [pbwMulGen]
          split_ifs with hab
          · rfl
          · have hmr := pbwMulGen_fuel β k₁ k₂ a mr hr1 hr2
            refine congrArg₂ (· + ·) ?_ ?_
            · change (pbwMulGen β k₁ a mr).sum _ = (pbwMulGen β k₂ a mr).sum _
              rw [hmr]
              refine Finsupp.sum_congr fun m' hm' => congrArg _ ?_
              rcases m' with ⟨_ | ⟨b', rest'⟩, hm'p⟩
              · rfl
              · dsimp only
                split_ifs with hbb'
                · rfl
                · have hne : (⟨b' :: rest', hm'p⟩ : Mono A) ≠ ordIns a mr := fun he => by
                    apply hbb'
                    have hmem : b' ∈ (ordIns a mr).1 := he ▸ List.mem_cons_self
                    exact ordIns_le_all (le_of_not_ge hab) ((List.pairwise_cons.mp hmp).1) b' hmem
                  have hlow : ⟨b' :: rest', hm'p⟩ ∈ (pbwMulGen β k₂ a mr -
                      Finsupp.single (ordIns a mr) 1).support := by
                    rw [Finsupp.mem_support_iff, Finsupp.sub_apply,
                      Finsupp.single_eq_of_ne hne, sub_zero]
                    exact Finsupp.mem_support_iff.mp hm'
                  have hlen : (⟨b' :: rest', hm'p⟩ : Mono A).1.length ≤ rest.length :=
                    pbwMulGen_leading β k₂ a mr hr2 _ hlow
                  exact pbwMulGen_fuel β k₁ k₂ b _ (le_trans hlen hr1) (le_trans hlen hr2)
            · exact Finsupp.sum_congr fun d _ =>
                congrArg _ (pbwMulGen_fuel β k₁ k₂ d mr hr1 hr2)
      )

noncomputable def mulGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m : Mono A) : Mono A →₀ K :=
  pbwMulGen β m.1.length a m

noncomputable def mulGenLin {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) :
    (Mono A →₀ K) →ₗ[K] (Mono A →₀ K) :=
  Finsupp.linearCombination K (mulGen β a)

lemma mulGenLin_single {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m : Mono A) (r : K) :
    mulGenLin β a (Finsupp.single m r) = r • mulGen β a m := by
  simp [mulGenLin]

noncomputable def lieGenLin {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    G →ₗ[K] Module.End K (Mono A →₀ K) :=
  (Finsupp.linearCombination K (mulGenLin β)).comp β.repr.toLinearMap

lemma lieGenLin_basis {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) :
    lieGenLin β (β a) = mulGenLin β a := by
  simp [lieGenLin]

lemma mulGen_of_le {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m : Mono A)
    (ha : ∀ x ∈ m.1, a ≤ x) :
    mulGen β a m = Finsupp.single (consMono a m ha) 1 := by
  rw [mulGen, pbwMulGen_fuel β m.1.length (m.1.length + 1) a m (le_refl _) (Nat.le_succ _)]
  rcases m with ⟨_ | ⟨b, rest⟩, hmp⟩
  · rfl
  · have hab : a ≤ b := ha b List.mem_cons_self
    dsimp only [pbwMulGen]; rw [dif_pos hab]

lemma mulGen_of_gt {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a b : A) (mr : Mono A)
    (hb : ∀ x ∈ mr.1, b ≤ x) (hba : b < a) :
    mulGen β a (consMono b mr hb) =
      mulGenLin β b (mulGen β a mr) + lieGenLin β ⁅β a, β b⁆ (Finsupp.single mr 1) := by
  classical
  have hab : ¬ a ≤ b := not_le.mpr hba
  change pbwMulGen β (mr.1.length + 1) a ⟨b :: mr.1, List.pairwise_cons.mpr ⟨hb, mr.2⟩⟩ = _
  dsimp only [pbwMulGen]
  rw [dif_neg hab]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [mulGenLin, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun m' hm' => congrArg _ ?_
    rcases m' with ⟨_ | ⟨b', rest'⟩, hm'p⟩
    · dsimp only; symm; exact mulGen_of_le β b ⟨[], hm'p⟩ (by simp)
    · dsimp only
      split_ifs with hbb'
      · symm; exact mulGen_of_le β b ⟨b' :: rest', hm'p⟩ (le_all_of_head_eq rfl hbb')
      · have hne : (⟨b' :: rest', hm'p⟩ : Mono A) ≠ ordIns a mr := fun he => by
          apply hbb'
          have hmem : b' ∈ (ordIns a mr).1 := he ▸ List.mem_cons_self
          exact ordIns_le_all (le_of_lt hba) hb b' hmem
        have hlow : ⟨b' :: rest', hm'p⟩ ∈ (pbwMulGen β mr.1.length a mr -
            Finsupp.single (ordIns a mr) 1).support := by
          rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]
          exact Finsupp.mem_support_iff.mp hm'
        exact pbwMulGen_fuel β mr.1.length (b' :: rest').length b _
          (pbwMulGen_leading β mr.1.length a mr (le_refl _) _ hlow) (le_refl _)
  · simp only [lieGenLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply, LinearMap.smul_apply,
      mulGenLin_single, one_smul, mulGen]

lemma mulGen_leading {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m : Mono A) :
    ∀ m' ∈ (mulGen β a m - Finsupp.single (ordIns a m) 1).support,
      m'.1.length ≤ m.1.length :=
  pbwMulGen_leading β m.1.length a m (le_refl _)

lemma mulGen_support_length {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m m' : Mono A)
    (hm' : m' ∈ (mulGen β a m).support) :
    m' = ordIns a m ∨ m'.1.length ≤ m.1.length := by
  classical
  by_cases h : m' = ordIns a m
  · exact Or.inl h
  · refine Or.inr (mulGen_leading β a m m' ?_)
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne h, sub_zero]
    exact Finsupp.mem_support_iff.mp hm'

lemma mulGenLin_comm {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    ∀ (k : ℕ) (a c : A) (m : Mono A), m.1.length ≤ k →
      mulGenLin β a (mulGen β c m) - mulGenLin β c (mulGen β a m) =
        lieGenLin β ⁅β a, β c⁆ (Finsupp.single m 1) := by
  classical
  intro k
  induction k with
  | zero =>
      intro a c m hk
      have hm : m = emptyMono A :=
        Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk))
      subst hm
      have h0 : ∀ x : A, ∀ y ∈ (emptyMono A).1, x ≤ y := by simp [emptyMono]
      rcases lt_trichotomy a c with hac | rfl | hca
      · have h1 : mulGen β c (emptyMono A) = Finsupp.single (consMono c (emptyMono A) (h0 c)) 1 :=
          mulGen_of_le β c _ (h0 c)
        have h2 : mulGen β a (emptyMono A) = Finsupp.single (consMono a (emptyMono A) (h0 a)) 1 :=
          mulGen_of_le β a _ (h0 a)
        have hac_all : ∀ y ∈ (consMono c (emptyMono A) (h0 c)).1, a ≤ y := by
          simp [consMono, emptyMono, le_of_lt hac]
        rw [h1, h2, mulGenLin_single, mulGenLin_single, one_smul, one_smul,
          mulGen_of_le β a _ hac_all, mulGen_of_gt β c a (emptyMono A) (h0 a) hac,
          h1, mulGenLin_single, one_smul, mulGen_of_le β a _ hac_all,
          ← lie_skew (β a) (β c), map_neg, LinearMap.neg_apply]
        abel
      · simp
      · have h1 : mulGen β a (emptyMono A) = Finsupp.single (consMono a (emptyMono A) (h0 a)) 1 :=
          mulGen_of_le β a _ (h0 a)
        have h2 : mulGen β c (emptyMono A) = Finsupp.single (consMono c (emptyMono A) (h0 c)) 1 :=
          mulGen_of_le β c _ (h0 c)
        have hca_all : ∀ y ∈ (consMono a (emptyMono A) (h0 a)).1, c ≤ y := by
          simp [consMono, emptyMono, le_of_lt hca]
        rw [h1, h2, mulGenLin_single, mulGenLin_single, one_smul, one_smul,
          mulGen_of_le β c _ hca_all, mulGen_of_gt β a c (emptyMono A) (h0 c) hca,
          h1, mulGenLin_single, one_smul, mulGen_of_le β c _ hca_all]
        abel
  | succ k ih =>
      intro a c m hk
      have hstep_le : ∀ (u v : A) (w : Mono A), (∀ x ∈ w.1, v ≤ x) →
          mulGenLin β u (mulGen β v w) - mulGenLin β v (mulGen β u w) =
            lieGenLin β ⁅β u, β v⁆ (Finsupp.single w 1) := by
        intro u v w hvw
        rcases lt_trichotomy u v with huv | rfl | hvu
        · have huw : ∀ x ∈ w.1, u ≤ x := fun x hx => le_trans (le_of_lt huv) (hvw x hx)
          have huvw : ∀ x ∈ (consMono v w hvw).1, u ≤ x := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hxw
            · exact le_of_lt huv
            · exact huw x hxw
          rw [mulGen_of_le β v w hvw, mulGen_of_le β u w huw, mulGenLin_single, mulGenLin_single,
            one_smul, one_smul, mulGen_of_le β u _ huvw, mulGen_of_gt β v u w huw huv,
            mulGen_of_le β v w hvw, mulGenLin_single, one_smul, mulGen_of_le β u _ huvw,
            ← lie_skew (β u) (β v), map_neg, LinearMap.neg_apply]
          abel
        · simp
        · rw [mulGen_of_le β v w hvw, mulGenLin_single, one_smul, mulGen_of_gt β u v w hvw hvu]
          abel
      cases hm : m.1 with
      | nil => exact ih a c m (by simp [hm])
      | cons d rest =>
          have hmr_le : rest.length ≤ k := by simp [hm] at hk; omega
          let mr : Mono A := ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
          have hdmr : ∀ x ∈ mr.1, d ≤ x := (List.pairwise_cons.mp (hm ▸ m.2)).1
          have hm_eq : m = consMono d mr hdmr := Subtype.ext hm
          by_cases had : a ≤ d
          · have h := hstep_le c a m (le_all_of_head_eq hm had)
            rw [← lie_skew (β c) (β a), map_neg, LinearMap.neg_apply] at h
            calc mulGenLin β a (mulGen β c m) - mulGenLin β c (mulGen β a m)
                = -(mulGenLin β c (mulGen β a m) - mulGenLin β a (mulGen β c m)) := by abel
              _ = -(-lieGenLin β ⁅β a, β c⁆ (Finsupp.single m 1)) := by rw [h]
              _ = _ := neg_neg _
          · by_cases hcd : c ≤ d
            · exact hstep_le a c m (le_all_of_head_eq hm hcd)
            ·
              have hda : d < a := lt_of_not_ge had
              have hdc : d < c := lt_of_not_ge hcd
              have ih_lin : ∀ (u v : G) (w : Mono A), w.1.length ≤ k →
                  lieGenLin β u (lieGenLin β v (Finsupp.single w 1)) -
                    lieGenLin β v (lieGenLin β u (Finsupp.single w 1)) =
                    lieGenLin β ⁅u, v⁆ (Finsupp.single w 1) := by
                intro u v w hw
                have hbase : ∀ (p q : A),
                    mulGenLin β p (mulGenLin β q (Finsupp.single w 1)) -
                      mulGenLin β q (mulGenLin β p (Finsupp.single w 1)) =
                      lieGenLin β ⁅β p, β q⁆ (Finsupp.single w 1) := fun p q => by
                  simp only [mulGenLin_single, one_smul]; exact ih p q w hw
                have hu : u = (β.repr u).sum (fun p r => r • β p) := (β.linearCombination_repr u).symm
                have hv : v = (β.repr v).sum (fun q s => s • β q) := (β.linearCombination_repr v).symm
                conv_lhs => rw [hu, hv]
                conv_rhs => rw [hu, hv]
                simp only [Finsupp.sum, sum_lie, smul_lie, lie_sum, lie_smul, map_sum, map_smul]
                simp only [LinearMap.sum_apply, LinearMap.smul_apply, lieGenLin_basis,
                  map_sum, map_smul, Finset.smul_sum]
                rw [Finset.sum_comm (s := (β.repr u).support), ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [smul_comm (β.repr u p) (β.repr v q), ← smul_sub, ← smul_sub, hbase p q]
              have hswap : ∀ (u v : A), d < u → d < v →
                  mulGenLin β u (mulGenLin β d (mulGen β v mr)) =
                    mulGenLin β d (mulGenLin β u (mulGen β v mr)) +
                      lieGenLin β ⁅β u, β d⁆ (mulGen β v mr) := by
                intro u v hdu hdv
                have hpt : ∀ m' ∈ (mulGen β v mr).support,
                    mulGenLin β u (mulGen β d m') =
                      mulGenLin β d (mulGen β u m') +
                        lieGenLin β ⁅β u, β d⁆ (Finsupp.single m' 1) := by
                  intro m' hm'
                  rcases mulGen_support_length β v mr m' hm' with rfl | hlen
                  · have h := hstep_le u d (ordIns v mr) (ordIns_le_all (le_of_lt hdv) hdmr)
                    exact eq_of_sub_eq_zero (by rw [← h]; abel)
                  · have h := ih u d m' (le_trans hlen hmr_le)
                    exact eq_of_sub_eq_zero (by rw [← h]; abel)
                have hexp : mulGen β v mr =
                    ∑ m' ∈ (mulGen β v mr).support, (mulGen β v mr m') • Finsupp.single m' 1 := by
                  conv_lhs => rw [← Finsupp.sum_single (mulGen β v mr)]
                  simp [Finsupp.sum, Finsupp.smul_single]
                conv_lhs => rw [hexp]
                conv_rhs => rw [hexp]
                simp only [map_sum, map_smul, mulGenLin_single, one_smul, ← Finset.sum_add_distrib,
                  ← smul_add]
                exact Finset.sum_congr rfl fun m' hm' => congrArg _ (hpt m' hm')
              have hlie_cons : ∀ x : G,
                  lieGenLin β x (Finsupp.single m 1) =
                    mulGenLin β d (lieGenLin β x (Finsupp.single mr 1)) +
                      lieGenLin β ⁅x, β d⁆ (Finsupp.single mr 1) := by
                intro x
                have hx : x = (β.repr x).sum (fun p r => r • β p) := (β.linearCombination_repr x).symm
                rw [hm_eq, hx]
                simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
                  LinearMap.smul_apply, lieGenLin_basis, sum_lie, smul_lie,
                  ← Finset.sum_add_distrib, ← smul_add]
                refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
                have h := hstep_le p d mr hdmr
                rw [mulGen_of_le β d mr hdmr, mulGenLin_single, one_smul] at h
                simp only [mulGenLin_single, one_smul]
                exact eq_of_sub_eq_zero (by rw [← h]; abel)
              have hexp1 : mulGenLin β a (mulGen β c m) =
                  mulGenLin β d (mulGenLin β a (mulGen β c mr)) +
                    lieGenLin β ⁅β a, β d⁆ (lieGenLin β (β c) (Finsupp.single mr 1)) +
                    lieGenLin β (β a) (lieGenLin β ⁅β c, β d⁆ (Finsupp.single mr 1)) := by
                rw [hm_eq, mulGen_of_gt β c d mr hdmr hdc, map_add, hswap a c hda hdc]
                simp only [lieGenLin_basis, mulGenLin_single, one_smul]
              have hexp2 : mulGenLin β c (mulGen β a m) =
                  mulGenLin β d (mulGenLin β c (mulGen β a mr)) +
                    lieGenLin β ⁅β c, β d⁆ (lieGenLin β (β a) (Finsupp.single mr 1)) +
                    lieGenLin β (β c) (lieGenLin β ⁅β a, β d⁆ (Finsupp.single mr 1)) := by
                rw [hm_eq, mulGen_of_gt β a d mr hdmr hda, map_add, hswap c a hdc hda]
                simp only [lieGenLin_basis, mulGenLin_single, one_smul]
              have ht1 : mulGenLin β d (mulGenLin β a (mulGen β c mr)) -
                  mulGenLin β d (mulGenLin β c (mulGen β a mr)) =
                  mulGenLin β d (lieGenLin β ⁅β a, β c⁆ (Finsupp.single mr 1)) := by
                rw [← map_sub, ih a c mr hmr_le]
              have ht2 := ih_lin ⁅β a, β d⁆ (β c) mr hmr_le
              have ht3 := ih_lin (β a) ⁅β c, β d⁆ mr hmr_le
              have hjac : ⁅⁅β a, β c⁆, β d⁆ = ⁅⁅β a, β d⁆, β c⁆ + ⁅β a, ⁅β c, β d⁆⁆ := by
                have h1 := leibniz_lie (β d) (β a) (β c)
                calc ⁅⁅β a, β c⁆, β d⁆ = -⁅β d, ⁅β a, β c⁆⁆ := (lie_skew _ _).symm
                  _ = -(⁅⁅β d, β a⁆, β c⁆ + ⁅β a, ⁅β d, β c⁆⁆) := by rw [h1]
                  _ = -(⁅-⁅β a, β d⁆, β c⁆ + ⁅β a, -⁅β c, β d⁆⁆) := by
                      rw [← lie_skew (β d) (β a), ← lie_skew (β d) (β c)]
                  _ = ⁅⁅β a, β d⁆, β c⁆ + ⁅β a, ⁅β c, β d⁆⁆ := by
                      simp only [neg_lie, lie_neg, neg_add_rev, neg_neg]; exact add_comm _ _
              rw [hexp1, hexp2, hlie_cons ⁅β a, β c⁆, hjac, map_add, LinearMap.add_apply,
                ← ht1, ← ht2, ← ht3]
              abel

noncomputable def monoToU {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (m : Mono A) :
    UniversalEnvelopingAlgebra K G :=
  (m.1.map fun a => UniversalEnvelopingAlgebra.ι K (β a)).prod

noncomputable def pbwRealize {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    (Mono A →₀ K) →ₗ[K] UniversalEnvelopingAlgebra K G :=
  Finsupp.linearCombination K (monoToU β)

lemma pbwRealize_mulGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    ∀ (k : ℕ) (a : A) (m : Mono A), m.1.length ≤ k →
      pbwRealize β (mulGen β a m) =
        UniversalEnvelopingAlgebra.ι K (β a) * monoToU β m := by
  intro k
  induction k with
  | zero =>
      intro a m hk
      have hm : m = emptyMono A :=
        Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk))
      subst hm
      have h0 : ∀ x ∈ (emptyMono A).1, a ≤ x := by simp [emptyMono]
      rw [mulGen_of_le β a _ h0]
      simp [pbwRealize, monoToU, consMono, emptyMono]
  | succ k ih =>
      intro a m hk
      cases hm : m.1 with
      | nil => exact ih a m (by simp [hm])
      | cons b rest =>
          have hmr_le : rest.length ≤ k := by simp [hm] at hk; omega
          let mr : Mono A := ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
          have hbmr : ∀ x ∈ mr.1, b ≤ x := (List.pairwise_cons.mp (hm ▸ m.2)).1
          have hm_eq : m = consMono b mr hbmr := Subtype.ext hm
          by_cases hab : a ≤ b
          · rw [mulGen_of_le β a m (le_all_of_head_eq hm hab)]
            simp [pbwRealize, monoToU, consMono]
          · have hba : b < a := lt_of_not_ge hab
            rw [hm_eq, mulGen_of_gt β a b mr hbmr hba, map_add]
            have ht1 : pbwRealize β (mulGenLin β b (mulGen β a mr)) =
                UniversalEnvelopingAlgebra.ι K (β b) *
                  (UniversalEnvelopingAlgebra.ι K (β a) * monoToU β mr) := by
              have hpt : ∀ m' ∈ (mulGen β a mr).support,
                  pbwRealize β (mulGen β b m') =
                    UniversalEnvelopingAlgebra.ι K (β b) * monoToU β m' := by
                intro m' hm'
                rcases mulGen_support_length β a mr m' hm' with rfl | hlen
                · rw [mulGen_of_le β b _ (ordIns_le_all (le_of_lt hba) hbmr)]
                  simp [pbwRealize, monoToU, consMono]
                · exact ih b m' (le_trans hlen hmr_le)
              rw [← ih a mr hmr_le]
              simp only [mulGenLin, pbwRealize, Finsupp.linearCombination_apply,
                map_finsuppSum, map_smul, Finsupp.mul_sum]
              refine Finsupp.sum_congr fun m' hm' => ?_
              rw [mul_smul_comm]; exact congrArg _ (hpt m' hm')
            have ht2 : pbwRealize β (lieGenLin β ⁅β a, β b⁆ (Finsupp.single mr 1)) =
                UniversalEnvelopingAlgebra.ι K ⁅β a, β b⁆ * monoToU β mr := by
              have hexp : ⁅β a, β b⁆ = (β.repr ⁅β a, β b⁆).sum (fun d r => r • β d) :=
                (β.linearCombination_repr ⁅β a, β b⁆).symm
              conv_rhs => rw [hexp]
              simp only [lieGenLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply, LinearMap.smul_apply,
                mulGenLin_single, one_smul, map_finsuppSum, map_smul, Finsupp.sum_mul,
                smul_mul_assoc]
              exact Finsupp.sum_congr fun d _ => congrArg _ (ih d mr hmr_le)
            rw [ht1, ht2, uea_ι_lie]
            have hmc : monoToU β (consMono b mr hbmr) =
                UniversalEnvelopingAlgebra.ι K (β b) * monoToU β mr := by
              simp [monoToU, consMono]
            rw [hmc, sub_mul, mul_assoc, mul_assoc]; abel

lemma lieGenLin_comm {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (x y : G) (p : Mono A →₀ K) :
    lieGenLin β ⁅x, y⁆ p =
      lieGenLin β x (lieGenLin β y p) - lieGenLin β y (lieGenLin β x p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | single m r =>
      have hr : Finsupp.single m r = r • Finsupp.single m (1 : K) := by simp [Finsupp.smul_single]
      rw [hr, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
      refine congrArg (r • ·) ?_
      have hx : x = (β.repr x).sum (fun a s => s • β a) := (β.linearCombination_repr x).symm
      have hy : y = (β.repr y).sum (fun c t => t • β c) := (β.linearCombination_repr y).symm
      conv_lhs => rw [hx, hy]
      conv_rhs => rw [hx, hy]
      simp only [Finsupp.sum, sum_lie, smul_lie, lie_sum, lie_smul, map_sum, map_smul]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, lieGenLin_basis,
        map_sum, map_smul, mulGenLin_single, one_smul, Finset.smul_sum]
      rw [Finset.sum_comm (s := (β.repr x).support), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm (β.repr x a) (β.repr y c), ← smul_sub, ← smul_sub,
        mulGenLin_comm β m.1.length a c m (le_refl _)]

noncomputable def pbwAction {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Module.End K (Mono A →₀ K) :=
  UniversalEnvelopingAlgebra.lift K
    (@LieHom.mk K G (Module.End K (Mono A →₀ K)) _ _ _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra (lieGenLin β)
      fun {x y} => LinearMap.ext (lieGenLin_comm β x y))

noncomputable def pbwEquiv {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    UniversalEnvelopingAlgebra K G ≃ₗ[K] (Mono A →₀ K) :=
  let toP : UniversalEnvelopingAlgebra K G →ₗ[K] (Mono A →₀ K) :=
    { toFun := fun u => pbwAction β u (Finsupp.single (emptyMono A) 1)
      map_add' := fun u v => by simp
      map_smul' := fun r u => by
        change (pbwAction β).toLinearMap (r • u) _ = _
        rw [map_smul]; rfl }
  have hact_ι : ∀ a : A, pbwAction β (UniversalEnvelopingAlgebra.ι K (β a)) = mulGenLin β a :=
    fun a => by
      change UniversalEnvelopingAlgebra.lift K _ (UniversalEnvelopingAlgebra.ι K (β a)) = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact lieGenLin_basis β a
  have hright : ∀ m : Mono A, toP (monoToU β m) = Finsupp.single m 1 := by
    intro ⟨l, hl⟩
    induction l with
    | nil =>
        change pbwAction β 1 (Finsupp.single (emptyMono A) 1) = Finsupp.single (emptyMono A) 1
        rw [map_one]; rfl
    | cons a rest ih =>
        rcases List.pairwise_cons.mp hl with ⟨ha, hrest⟩
        have hmc : monoToU β ⟨a :: rest, hl⟩ =
            UniversalEnvelopingAlgebra.ι K (β a) * monoToU β ⟨rest, hrest⟩ := rfl
        change pbwAction β (monoToU β ⟨a :: rest, hl⟩) _ = _
        have hih : pbwAction β (monoToU β ⟨rest, hrest⟩) (Finsupp.single (emptyMono A) 1) =
            Finsupp.single ⟨rest, hrest⟩ 1 := ih hrest
        rw [hmc, map_mul, Module.End.mul_apply, hih, hact_ι a, mulGenLin_single, one_smul,
          mulGen_of_le β a ⟨rest, hrest⟩ ha]
        rfl
  have hreal_act : ∀ (u : UniversalEnvelopingAlgebra K G) (p : Mono A →₀ K),
      pbwRealize β (pbwAction β u p) = u * pbwRealize β p := by
    let S : Subalgebra K (UniversalEnvelopingAlgebra K G) :=
      { carrier := {u | ∀ p, pbwRealize β (pbwAction β u p) = u * pbwRealize β p}
        mul_mem' := fun {u v} hu hv p => by
          rw [map_mul, Module.End.mul_apply]
          rw [hu, hv, mul_assoc]
        one_mem' := fun p => by simp
        add_mem' := fun {u v} hu hv p => by
          rw [map_add, LinearMap.add_apply]
          rw [map_add, hu, hv, add_mul]
        zero_mem' := fun p => by simp
        algebraMap_mem' := fun r p => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
          change pbwRealize β (r • p) = (r • 1) * pbwRealize β p
          rw [map_smul, smul_mul_assoc, one_mul] }
    have hle : Algebra.adjoin K (Set.range (UniversalEnvelopingAlgebra.ι K (L := G))) ≤ S := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ p
      have hx : x = (β.repr x).sum (fun a r => r • β a) := (β.linearCombination_repr x).symm
      rw [hx]
      simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_mul, smul_mul_assoc, hact_ι]
      refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, mul_add]
      | single m r =>
          rw [mulGenLin_single, map_smul, pbwRealize_mulGen β m.1.length a m (le_refl _)]
          simp [pbwRealize]
    exact fun u => hle (uea_adjoin_range_ι K G ▸ Algebra.mem_top)
  { toFun := toP
    map_add' := toP.map_add
    map_smul' := toP.map_smul
    invFun := pbwRealize β
    left_inv := fun u => by
      change pbwRealize β (pbwAction β u (Finsupp.single (emptyMono A) 1)) = u
      rw [hreal_act]
      have h1 : pbwRealize β (Finsupp.single (emptyMono A) 1) = 1 := by
        simp [pbwRealize, monoToU, emptyMono]
      rw [h1, mul_one]
    right_inv := fun p => by
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | single m r =>
          have hs : pbwRealize β (Finsupp.single m r) = r • monoToU β m := by simp [pbwRealize]
          rw [hs, map_smul, hright m, Finsupp.smul_single, smul_eq_mul, mul_one] }

lemma pbwEquiv_mono {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (m : Mono A) :
    pbwEquiv β (monoToU β m) = Finsupp.single m 1 := by
  have h : (pbwEquiv β).symm (Finsupp.single m 1) = monoToU β m := by
    change pbwRealize β (Finsupp.single m 1) = monoToU β m; simp [pbwRealize]
  rw [← h, LinearEquiv.apply_symm_apply]

lemma pbwEquiv_one {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    pbwEquiv β 1 = Finsupp.single (emptyMono A) 1 :=
  pbwEquiv_mono β (emptyMono A)

lemma pbwEquiv_ι_basis {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) :
    pbwEquiv β (UniversalEnvelopingAlgebra.ι K (β a)) = Finsupp.single (singleMono a) 1 := by
  have h : monoToU β (singleMono a) = UniversalEnvelopingAlgebra.ι K (β a) := by
    simp [monoToU, singleMono]
  rw [← h, pbwEquiv_mono]

lemma pbwEquiv_ι_mul_mono {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) (m : Mono A) :
    pbwEquiv β (UniversalEnvelopingAlgebra.ι K (β a) * monoToU β m) = mulGen β a m := by
  apply (pbwEquiv β).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (pbwRealize_mulGen β m.1.length a m (le_refl _)).symm

noncomputable def coordGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (x : UniversalEnvelopingAlgebra K G) : A →₀ K :=
  (pbwEquiv β x).sum fun m r =>
    match m.1 with
    | [a] => Finsupp.single a r
    | _ => 0

lemma coordGen_add {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (x y : UniversalEnvelopingAlgebra K G) :
    coordGen β (x + y) = coordGen β x + coordGen β y := by
  simp only [coordGen, map_add]
  refine Finsupp.sum_add_index' (fun m => ?_) (fun m r₁ r₂ => ?_)
  · cases hm : m.1 with
    | nil => rfl
    | cons a t => cases t <;> simp
  · cases hm : m.1 with
    | nil => simp
    | cons a t => cases t <;> simp [Finsupp.single_add]

lemma coordGen_smul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (c : K) (x : UniversalEnvelopingAlgebra K G) :
    coordGen β (c • x) = c • coordGen β x := by
  let g : Mono A → K → (A →₀ K) := fun m r =>
    match m.1 with | [a] => Finsupp.single a r | _ => 0
  unfold coordGen; rw [map_smul]
  change (c • pbwEquiv β x).sum g = c • (pbwEquiv β x).sum g
  rw [Finsupp.sum_smul_index' (fun m => by
    dsimp [g]; cases m.1 with | nil => rfl | cons a t => cases t <;> simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ => ?_
  dsimp [g]; cases m.1 with | nil => simp | cons a t => cases t <;> simp [Finsupp.smul_single]

lemma coordGen_ι_basis {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (a : A) :
    coordGen β (UniversalEnvelopingAlgebra.ι K (β a)) = Finsupp.single a 1 := by
  unfold coordGen
  rw [pbwEquiv_ι_basis, Finsupp.sum_single_index (by simp [singleMono])]; rfl

end PBW

section Bicomplex

lemma neg_one_pow_succ (n : ℕ) : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by
  rw [pow_succ, mul_neg_one]

lemma neg_one_pow_two_mul (n : ℕ) : (-1 : ℤ) ^ (2 * n) = 1 := by
  rw [pow_mul]; norm_num

lemma neg_one_pow_add (a b : ℕ) : (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b :=
  pow_add (-1 : ℤ) a b

lemma neg_one_pow_eq_neg {a b : ℕ} (h : (a + b) % 2 = 1) :
    (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
  have ha : (-1 : ℤ) ^ a = if a % 2 = 0 then 1 else -1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · rw [if_pos h0, ← Nat.div_add_mod a 2, h0, add_zero, neg_one_pow_two_mul]
    · rw [if_neg (by omega), ← Nat.div_add_mod a 2, h1, neg_one_pow_succ, neg_one_pow_two_mul]
  have hb : (-1 : ℤ) ^ b = if b % 2 = 0 then 1 else -1 := by
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [if_pos h0, ← Nat.div_add_mod b 2, h0, add_zero, neg_one_pow_two_mul]
    · rw [if_neg (by omega), ← Nat.div_add_mod b 2, h1, neg_one_pow_succ, neg_one_pow_two_mul]
  rw [ha, hb]
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · have hb1 : b % 2 = 1 := by omega
    rw [if_pos ha0, if_neg (by omega : b % 2 ≠ 0)]; simp
  · have hb0 : b % 2 = 0 := by omega
    rw [if_neg (by omega : a % 2 ≠ 0), if_pos hb0]

lemma neg_one_pow_eq {a b : ℕ} (h : (a + b) % 2 = 0) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ a = -((-1 : ℤ) ^ (b + 1)) := neg_one_pow_eq_neg (by omega)
  rw [h1, neg_one_pow_succ, neg_neg]

lemma upd_self {α β : Type} {dec : DecidableEq α} (f : α → β) (a : α) (v : β) :
    @Function.update _ _ dec f a v a = v := @Function.update_self _ _ dec a v f

lemma upd_ne {α β : Type} {dec : DecidableEq α} (f : α → β) {a b : α} (v : β) (h : b ≠ a) :
    @Function.update _ _ dec f a v b = f b := @Function.update_of_ne _ _ dec b a h v f

lemma update_tail_zero {X : Type} {q : ℕ} {dec : DecidableEq (Fin (q + 1))}
    (x : Fin (q + 1) → X) (w : X) :
    Fin.tail (@Function.update _ _ dec x 0 w) = Fin.tail x :=
  funext fun r => upd_ne x w (Fin.succ_ne_zero r)

lemma update_tail_succ {X : Type} {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → X) (j : Fin q) (w : X) :
    Fin.tail (@Function.update _ _ dec1 x j.succ w) = @Function.update _ _ dec0 (Fin.tail x) j w :=
  funext fun r => by
    by_cases hr : r = j
    · subst hr; change @Function.update _ _ dec1 x r.succ w r.succ = _; rw [upd_self, upd_self]
    · change @Function.update _ _ dec1 x j.succ w r.succ = _
      rw [upd_ne _ _ (Fin.succ_inj.not.mpr hr), upd_ne _ _ hr]; rfl

lemma update_init_last {X : Type} {q : ℕ} {dec : DecidableEq (Fin (q + 1))}
    (x : Fin (q + 1) → X) (w : X) :
    Fin.init (@Function.update _ _ dec x (Fin.last q) w) = Fin.init x :=
  funext fun r => upd_ne x w (Fin.castSucc_ne_last r)

lemma update_init_castSucc {X : Type} {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → X) (j : Fin q) (w : X) :
    Fin.init (@Function.update _ _ dec1 x j.castSucc w) =
      @Function.update _ _ dec0 (Fin.init x) j w :=
  funext fun r => by
    by_cases hr : r = j
    · subst hr; change @Function.update _ _ dec1 x r.castSucc w r.castSucc = _; rw [upd_self, upd_self]
    · change @Function.update _ _ dec1 x j.castSucc w r.castSucc = _
      rw [upd_ne _ _ (Fin.castSucc_inj.not.mpr hr), upd_ne _ _ hr]; rfl

lemma contractAdj_update_lt {N : Type} [Mul N] {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → N)
    (i : Fin q) (k : Fin (q + 1)) (h : k.1 < i.1) (w : N) :
    contractAdj i (@Function.update _ _ dec1 x k w) =
      @Function.update _ _ dec0 (contractAdj i x) ⟨k.1, lt_trans h i.2⟩ w := by
  let k' : Fin q := ⟨k.1, lt_trans h i.2⟩
  funext j
  by_cases hj : j = k'
  · subst hj; rw [upd_self]; dsimp only [contractAdj]; rw [if_pos h]
    have hk : k'.castSucc = k := Fin.ext rfl; rw [hk, upd_self]
  · have hjv : j.1 ≠ k.1 := fun e => hj (Fin.ext e)
    rw [upd_ne _ _ hj]; dsimp only [contractAdj]
    by_cases h1 : j.1 < i.1
    · rw [if_pos h1, if_pos h1, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.1 = i.1
      · rw [if_pos h2, if_pos h2, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega)),
          upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
      · rw [if_neg h2, if_neg h2, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]

lemma contractAdj_update_castSucc {N : Type} [Mul N] {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → N) (i : Fin q) (w : N) :
    contractAdj i (@Function.update _ _ dec1 x i.castSucc w) =
      @Function.update _ _ dec0 (contractAdj i x) i (w * x i.succ) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [upd_self]; dsimp only [contractAdj]
    rw [if_neg (lt_irrefl _), if_pos rfl, upd_self, upd_ne _ _ (Fin.ne_of_val_ne (by simp))]
  · have hjv : j.1 ≠ i.1 := fun e => hj (Fin.ext e)
    rw [upd_ne _ _ hj]; dsimp only [contractAdj]
    by_cases h1 : j.1 < i.1
    · rw [if_pos h1, if_pos h1, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
    · rw [if_neg h1, if_neg h1, if_neg hjv, if_neg hjv,
        upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]

lemma contractAdj_update_succ {N : Type} [Mul N] {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → N) (i : Fin q) (w : N) :
    contractAdj i (@Function.update _ _ dec1 x i.succ w) =
      @Function.update _ _ dec0 (contractAdj i x) i (x i.castSucc * w) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [upd_self]; dsimp only [contractAdj]
    rw [if_neg (lt_irrefl _), if_pos rfl, upd_ne _ _ (Fin.ne_of_val_ne (by simp)), upd_self]
  · have hjv : j.1 ≠ i.1 := fun e => hj (Fin.ext e)
    rw [upd_ne _ _ hj]; dsimp only [contractAdj]
    by_cases h1 : j.1 < i.1
    · rw [if_pos h1, if_pos h1, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
    · rw [if_neg h1, if_neg h1, if_neg hjv, if_neg hjv,
        upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]

lemma contractAdj_update_gt {N : Type} [Mul N] {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (x : Fin (q + 1) → N)
    (i : Fin q) (k : Fin (q + 1)) (h : i.1 + 1 < k.1) (w : N) :
    contractAdj i (@Function.update _ _ dec1 x k w) =
      @Function.update _ _ dec0 (contractAdj i x) ⟨k.1 - 1, by omega⟩ w := by
  let k' : Fin q := ⟨k.1 - 1, by omega⟩
  funext j
  by_cases hj : j = k'
  · subst hj; rw [upd_self]; dsimp only [contractAdj]
    rw [if_neg (by dsimp [k']; omega), if_neg (by dsimp [k']; omega)]
    have hk : k'.succ = k := Fin.ext (by simp [k']; omega); rw [hk, upd_self]
  · have hjv : j.1 ≠ k.1 - 1 := fun e => hj (Fin.ext e)
    rw [upd_ne _ _ hj]; dsimp only [contractAdj]
    by_cases h1 : j.1 < i.1
    · rw [if_pos h1, if_pos h1, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.1 = i.1
      · rw [if_pos h2, if_pos h2, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega)),
          upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]
      · rw [if_neg h2, if_neg h2, upd_ne _ _ (Fin.ne_of_val_ne (by simp; omega))]

lemma insertNth_update_succAbove {X : Type} {q : ℕ} {dec1 : DecidableEq (Fin (q + 1))}
    {dec0 : DecidableEq (Fin q)} (u : X) (k : Fin (q + 1))
    (x : Fin q → X) (i : Fin q) (w : X) :
    @Fin.insertNth _ (fun _ => X) k u (@Function.update _ _ dec0 x i w) =
      @Function.update _ _ dec1 (@Fin.insertNth _ (fun _ => X) k u x) (k.succAbove i) w := by
  funext j
  by_cases hj : j = k.succAbove i
  · subst hj; rw [upd_self, Fin.insertNth_apply_succAbove, upd_self]
  · rw [upd_ne _ _ hj]
    by_cases hjk : j = k
    · subst hjk; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
      have hi' : i' ≠ i := fun e => hj (congrArg k.succAbove e)
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, upd_ne _ _ hi']

lemma insertNth_update_self {X : Type} {q : ℕ} {dec : DecidableEq (Fin (q + 1))}
    (u w : X) (k : Fin (q + 1)) (x : Fin q → X) :
    @Fin.insertNth _ (fun _ => X) k w x =
      @Function.update _ _ dec (@Fin.insertNth _ (fun _ => X) k u x) k w := by
  funext j
  by_cases hj : j = k
  · subst hj; rw [upd_self, Fin.insertNth_apply_same]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [upd_ne _ _ (Fin.succAbove_ne k i), Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

def hochschildDiff {K N : Type} [CommRing K] [Ring N] [Algebra K N] (q : ℕ) :
    HochschildCochain K N q →ₗ[K] HochschildCochain K N (q + 1) where
  toFun f :=
    { toFun := hochschildDiffEval f
      map_update_add' := fun x k u v => by
        classical
        have hhead : (Function.update x k (u + v)) 0 * f (Fin.tail (Function.update x k (u + v))) =
            (Function.update x k u) 0 * f (Fin.tail (Function.update x k u)) +
              (Function.update x k v) 0 * f (Fin.tail (Function.update x k v)) := by
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Function.update_self, update_tail_zero, add_mul]
          · simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, update_tail_succ]; rw [f.map_update_add, mul_add]
        have htail : f (Fin.init (Function.update x k (u + v))) *
              (Function.update x k (u + v)) (Fin.last q) =
            f (Fin.init (Function.update x k u)) * (Function.update x k u) (Fin.last q) +
              f (Fin.init (Function.update x k v)) * (Function.update x k v) (Fin.last q) := by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Function.update_self, update_init_last, mul_add]
          · simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, update_init_castSucc]; rw [f.map_update_add, add_mul]
        have hmid : ∀ i : Fin q, f (contractAdj i (Function.update x k (u + v))) =
            f (contractAdj i (Function.update x k u)) +
              f (contractAdj i (Function.update x k v)) := fun i => by
          by_cases h1 : k.1 < i.1
          · simp only [contractAdj_update_lt x i k h1, f.map_update_add]
          · by_cases h2 : k = i.castSucc
            · subst h2; simp only [contractAdj_update_castSucc, add_mul, f.map_update_add]
            · by_cases h3 : k = i.succ
              · subst h3; simp only [contractAdj_update_succ, mul_add, f.map_update_add]
              · have h4 : i.1 + 1 < k.1 := by
                  have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
                  have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
                  omega
                simp only [contractAdj_update_gt x i k h4, f.map_update_add]
        simp only [hochschildDiffEval, hhead, htail, hmid, smul_add, Finset.sum_add_distrib]; abel
      map_update_smul' := fun x k r u => by
        classical
        have hhead : (Function.update x k (r • u)) 0 * f (Fin.tail (Function.update x k (r • u))) =
            r • ((Function.update x k u) 0 * f (Fin.tail (Function.update x k u))) := by
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Function.update_self, update_tail_zero, smul_mul_assoc]
          · simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, update_tail_succ]; rw [f.map_update_smul, mul_smul_comm]
        have htail : f (Fin.init (Function.update x k (r • u))) *
              (Function.update x k (r • u)) (Fin.last q) =
            r • (f (Fin.init (Function.update x k u)) * (Function.update x k u) (Fin.last q)) := by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Function.update_self, update_init_last, mul_smul_comm]
          · simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, update_init_castSucc]; rw [f.map_update_smul, smul_mul_assoc]
        have hmid : ∀ i : Fin q, f (contractAdj i (Function.update x k (r • u))) =
            r • f (contractAdj i (Function.update x k u)) := fun i => by
          by_cases h1 : k.1 < i.1
          · simp only [contractAdj_update_lt x i k h1, f.map_update_smul]
          · by_cases h2 : k = i.castSucc
            · subst h2; simp only [contractAdj_update_castSucc, smul_mul_assoc, f.map_update_smul]
            · by_cases h3 : k = i.succ
              · subst h3; simp only [contractAdj_update_succ, mul_smul_comm, f.map_update_smul]
              · have h4 : i.1 + 1 < k.1 := by
                  have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
                  have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
                  omega
                simp only [contractAdj_update_gt x i k h4, f.map_update_smul]
        simp only [hochschildDiffEval, hhead, htail, hmid, smul_comm (_ : ℤ) r, ← Finset.smul_sum,
          smul_add] }
  map_add' f₁ f₂ := by
    ext x
    change hochschildDiffEval (f₁ + f₂) x = hochschildDiffEval f₁ x + hochschildDiffEval f₂ x
    dsimp only [hochschildDiffEval]
    have ha : ∀ y, (f₁ + f₂) y = f₁ y + f₂ y := fun _ => rfl
    simp only [ha, mul_add, add_mul, smul_add, Finset.sum_add_distrib]; abel
  map_smul' r f := by
    ext x
    change hochschildDiffEval (r • f) x = r • hochschildDiffEval f x
    dsimp only [hochschildDiffEval]
    have hs : ∀ y, (r • f) y = r • f y := fun _ => rfl
    simp only [hs, mul_smul_comm, smul_mul_assoc, smul_comm (_ : ℤ) r, ← Finset.smul_sum,
      smul_add]

lemma tail_contractAdj_zero {N : Type} [Mul N] {q : ℕ} (x : Fin (q + 2) → N) :
    Fin.tail (contractAdj 0 x) = Fin.tail (Fin.tail x) :=
  funext fun j => by simp [Fin.tail, contractAdj]

lemma tail_contractAdj_succ {N : Type} [Mul N] {q : ℕ} (i : Fin q) (x : Fin (q + 2) → N) :
    Fin.tail (contractAdj i.succ x) = contractAdj i (Fin.tail x) :=
  funext fun j => by
    simp only [Fin.tail, contractAdj, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq]
    rfl

lemma init_contractAdj_last {N : Type} [Mul N] {q : ℕ} (x : Fin (q + 2) → N) :
    Fin.init (contractAdj (Fin.last q) x) = Fin.init (Fin.init x) :=
  funext fun j => by simp [Fin.init, contractAdj, j.2]

lemma init_contractAdj_castSucc {N : Type} [Mul N] {q : ℕ} (i : Fin q) (x : Fin (q + 2) → N) :
    Fin.init (contractAdj i.castSucc x) = contractAdj i (Fin.init x) :=
  funext fun j => by
    simp only [Fin.init, contractAdj, Fin.val_castSucc]
    rfl

lemma contractAdj_comm {N : Type} [Semigroup N] {q : ℕ} (i : Fin q) (j : Fin (q + 1))
    (hij : i.1 < j.1) (x : Fin (q + 2) → N) :
    contractAdj i (contractAdj j x) =
      contractAdj ⟨j.1 - 1, by omega⟩ (contractAdj i.castSucc x) := by
  funext r
  have hl : contractAdj i (contractAdj j x) r =
      if r.1 < i.1 then x ⟨r.1, by omega⟩
      else if r.1 = i.1 then
        (if i.1 + 1 = j.1 then x ⟨i.1, by omega⟩ * (x ⟨i.1 + 1, by omega⟩ * x ⟨i.1 + 2, by omega⟩)
         else x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩)
      else if r.1 + 1 < j.1 then x ⟨r.1 + 1, by omega⟩
      else if r.1 + 1 = j.1 then x ⟨r.1 + 1, by omega⟩ * x ⟨r.1 + 2, by omega⟩
      else x ⟨r.1 + 2, by omega⟩ := by
    dsimp only [contractAdj, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : r.1 < i.1
    · rw [if_pos h1, if_pos h1, if_pos (by omega : r.1 < j.1)]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : r.1 = i.1
      · rw [if_pos h2, if_pos h2, if_pos hij]
        by_cases h3 : i.1 + 1 = j.1
        · rw [if_neg (by omega), if_pos h3, if_pos h3]
          exact congrArg (x _ * ·) (congrArg₂ (· * ·) (congrArg x (Fin.ext h3.symm))
            (congrArg x (Fin.ext (by dsimp; omega))))
        · rw [if_pos (by omega), if_neg h3]; rfl
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : r.1 + 1 < j.1
        · rw [if_pos h3, if_pos h3]; rfl
        · rw [if_neg h3, if_neg h3]
          by_cases h4 : r.1 + 1 = j.1
          · rw [if_pos h4, if_pos h4]
            exact congrArg₂ (· * ·) (congrArg x (Fin.ext h4.symm))
              (congrArg x (Fin.ext (by dsimp; omega)))
          · rw [if_neg h4, if_neg h4]; rfl
  have hr : contractAdj ⟨j.1 - 1, by omega⟩ (contractAdj i.castSucc x) r =
      if r.1 < i.1 then x ⟨r.1, by omega⟩
      else if r.1 = i.1 then
        (if i.1 + 1 = j.1 then (x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) * x ⟨i.1 + 2, by omega⟩
         else x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩)
      else if r.1 + 1 < j.1 then x ⟨r.1 + 1, by omega⟩
      else if r.1 + 1 = j.1 then x ⟨r.1 + 1, by omega⟩ * x ⟨r.1 + 2, by omega⟩
      else x ⟨r.1 + 2, by omega⟩ := by
    dsimp only [contractAdj, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : r.1 < i.1
    · rw [if_pos (by omega : r.1 < j.1 - 1), if_pos h1, if_pos h1]; rfl
    · by_cases h2 : r.1 = i.1
      · by_cases h3 : i.1 + 1 = j.1
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg h1, if_pos h2, if_pos h3]
          refine congrArg ((x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) * ·) (congrArg x (Fin.ext ?_))
          change j.1 - 1 + 1 + 1 = i.1 + 2; omega
        · rw [if_pos (by omega), if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h3]; rfl
      · by_cases h3 : r.1 + 1 < j.1
        · rw [if_pos (by omega), if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_pos h3]; rfl
        · by_cases h4 : r.1 + 1 = j.1
          · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            refine congrArg₂ (· * ·) (congrArg x (Fin.ext ?_)) (congrArg x (Fin.ext ?_))
            · change j.1 - 1 + 1 = r.1 + 1; omega
            · change j.1 - 1 + 1 + 1 = r.1 + 2; omega
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg h1, if_neg h2, if_neg h3, if_neg h4]; rfl
  rw [hl, hr]
  split_ifs <;> first | rfl | exact (mul_assoc _ _ _).symm

lemma hochschildDiff_comp_zero {K N : Type} [CommRing K] [Ring N] [Algebra K N]
    (q : ℕ) (f : HochschildCochain K N q) :
    hochschildDiff (q + 1) (hochschildDiff q f) = 0 := by
  classical
  ext x
  change hochschildDiffEval (hochschildDiff q f) x = 0
  simp only [hochschildDiffEval, hochschildDiff, LinearMap.coe_mk, AddHom.coe_mk,
    MultilinearMap.coe_mk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    ← neg_one_pow_add]
  have hpair1 : (∑ j : Fin (q + 1),
      ((-1 : ℤ) ^ (j.1 + 1)) • ((contractAdj j x) 0 * f (Fin.tail (contractAdj j x)))) =
      -(x 0 * (Fin.tail x 0 * f (Fin.tail (Fin.tail x)))) -
        ∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • (x 0 * f (contractAdj i (Fin.tail x))) := by
    rw [Fin.sum_univ_succ]
    have h0 : (contractAdj (0 : Fin (q + 1)) x) 0 = x 0 * x 1 := by simp [contractAdj]
    have hs : ∀ i : Fin q, (contractAdj i.succ x) 0 = x 0 := fun i => by simp [contractAdj]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, h0, tail_contractAdj_zero,
      hs, tail_contractAdj_succ, Fin.val_succ]
    have hx1 : x 1 = Fin.tail x 0 := rfl
    rw [hx1]
    have hsum : (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + 1)) • (x 0 * f (contractAdj i (Fin.tail x)))) =
        -(∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • (x 0 * f (contractAdj i (Fin.tail x)))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [neg_one_pow_succ, neg_smul]
    rw [hsum, mul_assoc]; abel
  have hpair2 : (∑ j : Fin (q + 1),
      ((-1 : ℤ) ^ (j.1 + 1 + (q + 1))) •
        (f (Fin.init (contractAdj j x)) * (contractAdj j x) (Fin.last q))) =
      -(((-1 : ℤ) ^ (q + 1 + (q + 2))) •
          (f (Fin.init (Fin.init x)) * Fin.init x (Fin.last q) * x (Fin.last (q + 1)))) -
        ∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + (q + 2))) •
          (f (contractAdj i (Fin.init x)) * x (Fin.last (q + 1))) := by
    rw [Fin.sum_univ_castSucc]
    have hl : (contractAdj (Fin.last q) x) (Fin.last q) =
        x (Fin.last q).castSucc * x (Fin.last (q + 1)) := by simp [contractAdj]
    have hc : ∀ i : Fin q, (contractAdj i.castSucc x) (Fin.last q) = x (Fin.last (q + 1)) :=
      fun i => by
        have h1 : ¬ q < i.1 := by omega
        have h2 : ¬ q = i.1 := by omega
        dsimp only [contractAdj, Fin.val_last, Fin.val_castSucc]; rw [if_neg h1, if_neg h2]; rfl
    simp only [hl, init_contractAdj_last, hc, init_contractAdj_castSucc, Fin.val_castSucc,
      Fin.val_last]
    have hs1 : (-1 : ℤ) ^ (q + 1 + (q + 1)) = -((-1 : ℤ) ^ (q + 1 + (q + 2))) :=
      neg_one_pow_eq_neg (by omega)
    have hsum : (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + (q + 1))) •
          (f (contractAdj i (Fin.init x)) * x (Fin.last (q + 1)))) =
        -(∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + (q + 2))) •
          (f (contractAdj i (Fin.init x)) * x (Fin.last (q + 1)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_one_pow_eq_neg (a := i.1 + 1 + (q + 1)) (b := i.1 + 1 + (q + 2)) (by omega),
        neg_smul]
    rw [hsum, hs1, neg_smul, mul_assoc]
    have hinit_last : Fin.init x (Fin.last q) = x (Fin.last q).castSucc := rfl
    rw [hinit_last]; abel
  have hpair3 : (∑ j : Fin (q + 1), ∑ i : Fin q,
      ((-1 : ℤ) ^ (j.1 + 1 + (i.1 + 1))) • f (contractAdj i (contractAdj j x))) = 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_involution
      (fun p _ => if h : p.2.1 < p.1.1 then
        (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
      else
        (p.2.succ, ⟨p.1.1, by omega⟩))
      (fun ⟨j, i⟩ _ => ?_) (fun ⟨j, i⟩ _ _ => ?_) (fun ⟨j, i⟩ _ => Finset.mem_univ _)
      (fun ⟨j, i⟩ _ => ?_)
    · dsimp only
      split_ifs with h
      · have hs : (-1 : ℤ) ^ (i.1 + 1 + (j.1 - 1 + 1)) = -((-1 : ℤ) ^ (j.1 + 1 + (i.1 + 1))) :=
          neg_one_pow_eq_neg (by omega)
        dsimp only [Fin.val_castSucc]; rw [← contractAdj_comm i j h x, hs, neg_smul, add_neg_cancel]
      · have hlt : j.1 < i.1 + 1 := by omega
        have hcc := contractAdj_comm (⟨j.1, by omega⟩ : Fin q) i.succ hlt x
        have he1 : (⟨j.1, by omega⟩ : Fin q).castSucc = j := Fin.ext rfl
        have he2 : (⟨i.succ.1 - 1, by omega⟩ : Fin q) = i := Fin.ext (by simp)
        rw [he1, he2] at hcc
        have hs : (-1 : ℤ) ^ (i.1 + 1 + 1 + (j.1 + 1)) = -((-1 : ℤ) ^ (j.1 + 1 + (i.1 + 1))) :=
          neg_one_pow_eq_neg (by omega)
        dsimp only [Fin.val_succ]; rw [hcc, hs, neg_smul, add_neg_cancel]
    · dsimp only
      split_ifs with h
      · intro heq; have := congrArg (fun p => p.1.1) heq; dsimp at this; omega
      · intro heq; have := congrArg (fun p => p.1.1) heq; dsimp at this; omega
    · dsimp only
      split_ifs with h h2 h2
      · change j.1 - 1 < i.1 at h2; omega
      · exact Prod.ext (Fin.ext (by change j.1 - 1 + 1 = j.1; omega)) (Fin.ext rfl)
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by change i.1 + 1 - 1 = i.1; omega))
      · change ¬ j.1 < i.1 + 1 at h2; omega
  rw [hpair1, hpair2, hpair3]
  have hfin1 : Fin.tail x (Fin.last q) = x (Fin.last (q + 1)) := rfl
  have hfin2 : Fin.init x 0 = x 0 := rfl
  rw [hfin1, hfin2]
  calc x 0 * (Fin.tail x 0 * f (Fin.tail (Fin.tail x))) +
        (∑ x_1 : Fin q, ((-1 : ℤ) ^ (x_1.1 + 1)) • (x 0 * f (contractAdj x_1 (Fin.tail x)))) +
        ((-1 : ℤ) ^ (q + 1)) • (x 0 * (f (Fin.init (Fin.tail x)) * x (Fin.last (q + 1)))) +
        (-(x 0 * (Fin.tail x 0 * f (Fin.tail (Fin.tail x)))) -
          (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • (x 0 * f (contractAdj i (Fin.tail x)))) +
          0 +
          (-(((-1 : ℤ) ^ (q + 1 + (q + 2))) •
              (f (Fin.init (Fin.init x)) * Fin.init x (Fin.last q) * x (Fin.last (q + 1)))) -
            ∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + (q + 2))) •
              (f (contractAdj i (Fin.init x)) * x (Fin.last (q + 1))))) +
        (((-1 : ℤ) ^ (q + 2)) • (x 0 * f (Fin.tail (Fin.init x)) * x (Fin.last (q + 1))) +
          (∑ x_1 : Fin q, ((-1 : ℤ) ^ (q + 2 + (x_1.1 + 1))) •
            (f (contractAdj x_1 (Fin.init x)) * x (Fin.last (q + 1)))) +
          ((-1 : ℤ) ^ (q + 2 + (q + 1))) •
            (f (Fin.init (Fin.init x)) * Fin.init x (Fin.last q) * x (Fin.last (q + 1))))
      = ((-1 : ℤ) ^ (q + 2)) • (x 0 * f (Fin.tail (Fin.init x)) * x (Fin.last (q + 1))) +
          ((-1 : ℤ) ^ (q + 1)) • (x 0 * (f (Fin.init (Fin.tail x)) * x (Fin.last (q + 1)))) := by
        simp only [add_comm (q + 2) _]; abel
    _ = 0 := by
        have hit : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := rfl
        rw [hit, mul_assoc, neg_one_pow_succ, neg_smul, neg_add_cancel]

def shMap {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ} (u : N) :
    HochschildCochain K N (q + 1) →ₗ[K] HochschildCochain K N q where
  toFun f :=
    { toFun := fun x => ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)
      map_update_add' := fun x i v₁ v₂ => by
        classical
        have hins : ∀ (k : Fin (q + 1)) (w : N),
            @Fin.insertNth _ (fun _ => N) k u (Function.update x i w) =
              Function.update (@Fin.insertNth _ (fun _ => N) k u x) (k.succAbove i) w :=
          fun k w => insertNth_update_succAbove u k x i w
        simp only [hins, f.map_update_add, smul_add, Finset.sum_add_distrib]
      map_update_smul' := fun x i r v => by
        classical
        have hins : ∀ (k : Fin (q + 1)) (w : N),
            @Fin.insertNth _ (fun _ => N) k u (Function.update x i w) =
              Function.update (@Fin.insertNth _ (fun _ => N) k u x) (k.succAbove i) w :=
          fun k w => insertNth_update_succAbove u k x i w
        simp only [hins, f.map_update_smul, smul_comm (_ : ℤ) r, ← Finset.smul_sum] }
  map_add' f₁ f₂ := by
    ext x; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext x; simp [smul_comm (_ : ℤ) r, ← Finset.smul_sum]

lemma shMap_add_left {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (u v : N) (f : HochschildCochain K N (q + 1)) :
    shMap (u + v) f = shMap u f + shMap v f := by
  ext x
  have h : ∀ k : Fin (q + 1), f (k.insertNth (u + v) x) =
      f (k.insertNth u x) + f (k.insertNth v x) := fun k => by
    rw [@insertNth_update_self N q _ u (u + v) k x, f.map_update_add,
      ← @insertNth_update_self N q _ u u k x, ← @insertNth_update_self N q _ u v k x]
  change (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth (u + v) x)) =
    (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)) +
      ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth v x)
  simp only [h, smul_add, Finset.sum_add_distrib]

lemma shMap_smul_left {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (r : K) (u : N) (f : HochschildCochain K N (q + 1)) :
    shMap (r • u) f = r • shMap u f := by
  ext x
  have h : ∀ k : Fin (q + 1), f (k.insertNth (r • u) x) = r • f (k.insertNth u x) := fun k => by
    rw [@insertNth_update_self N q _ u (r • u) k x, f.map_update_smul,
      ← @insertNth_update_self N q _ u u k x]
  simp [shMap, h, ← Finset.smul_sum]

lemma insertNth_val {X : Type} {m : ℕ} (p : Fin (m + 1)) (w : X) (y : Fin m → X)
    (j : Fin (m + 1)) :
    @Fin.insertNth _ (fun _ => X) p w y j =
      if h1 : j.1 < p.1 then y ⟨j.1, by omega⟩
      else if h2 : j.1 = p.1 then w
      else y ⟨j.1 - 1, by omega⟩ := by
  by_cases hj : j = p
  · subst hj; rw [Fin.insertNth_apply_same, dif_neg (lt_irrefl _), dif_pos rfl]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]
    by_cases hi : i.1 < p.1
    · have hs : p.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hi)
      have h1 : (p.succAbove i).1 < p.1 := by rw [hs]; exact hi
      rw [dif_pos h1]; exact congrArg y (Fin.ext (by simp [hs])).symm
    · have : p.1 ≤ i.1 := not_lt.mp hi
      have hs : p.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr this)
      have hn1 : ¬ (p.succAbove i).1 < p.1 := by rw [hs]; simp; omega
      have hn2 : ¬ (p.succAbove i).1 = p.1 := by rw [hs]; simp; omega
      rw [dif_neg hn1, dif_neg hn2]; exact congrArg y (Fin.ext (by simp [hs])).symm

lemma insertNth_comm {X : Type} {q : ℕ} (u v : X) (k : Fin (q + 1)) (l : Fin (q + 2))
    (hlk : l.1 ≤ k.1) (x : Fin q → X) :
    @Fin.insertNth _ (fun _ => X) l u (@Fin.insertNth _ (fun _ => X) k v x) =
      @Fin.insertNth _ (fun _ => X) k.succ v
        (@Fin.insertNth _ (fun _ => X) ⟨l.1, by omega⟩ u x) := by
  funext j
  simp only [insertNth_val, Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma shMap_self {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (u : N) (f : HochschildCochain K N (q + 2)) :
    shMap u (shMap u f) = 0 := by
  classical
  ext x
  change (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) •
    ∑ l : Fin (q + 2), ((-1 : ℤ) ^ l.1) • f (l.insertNth u (k.insertNth u x))) = 0
  simp only [Finset.smul_sum, smul_smul, ← neg_one_pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun p _ => if h : p.2.1 ≤ p.1.1 then (⟨p.2.1, by omega⟩, p.1.succ)
      else (⟨p.2.1 - 1, by omega⟩, p.1.castSucc))
    (fun ⟨k, l⟩ _ => ?_) (fun ⟨k, l⟩ _ _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun ⟨k, l⟩ _ => ?_)
  · dsimp only; split_ifs with h
    · simp only [Fin.val_succ,
        neg_one_pow_eq_neg (a := l.1 + (k.1 + 1)) (b := k.1 + l.1) (by omega), neg_smul]
      rw [show f (l.insertNth u (k.insertNth u x)) =
        f (k.succ.insertNth u ((⟨l.1, by omega⟩ : Fin (q + 1)).insertNth u x)) from
        congrArg f (insertNth_comm u u k l h x), add_neg_cancel]
    · have hle : k.1 ≤ l.1 - 1 := by omega
      have hc := congrArg f
        (insertNth_comm u u (⟨l.1 - 1, by omega⟩ : Fin (q + 1)) k.castSucc hle x)
      have hs : (⟨l.1 - 1, by omega⟩ : Fin (q + 1)).succ = l := by
        have : 0 < l.1 := by omega
        apply Fin.ext; change l.1 - 1 + 1 = l.1; omega
      have hk : (⟨k.castSucc.1, k.2⟩ : Fin (q + 1)) = k := Fin.ext rfl
      rw [hs, hk] at hc
      simp only [Fin.val_castSucc,
        neg_one_pow_eq_neg (a := l.1 - 1 + k.1) (b := k.1 + l.1) (by omega), neg_smul]
      rw [← hc, add_neg_cancel]
  · dsimp only; split_ifs <;> (intro he; have := congrArg (fun p => p.2.1) he; dsimp at this; omega)
  · dsimp only; split_ifs with h h2 h2
    · change k.1 + 1 ≤ l.1 at h2; omega
    · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · exact Prod.ext (Fin.ext rfl) (Fin.ext (by change l.1 - 1 + 1 = l.1; omega))
    · change ¬ k.1 ≤ l.1 - 1 at h2; omega

lemma shMap_comm {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (u v : N) (f : HochschildCochain K N (q + 2)) :
    shMap u (shMap v f) = -shMap v (shMap u f) := by
  have h := shMap_self (u + v) f
  simp only [shMap_add_left, map_add, shMap_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

noncomputable def hochschildAct {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (q : ℕ) :
    L →ₗ[K] Module.End K (HochschildCochain K (UniversalEnvelopingAlgebra K I) q) where
  toFun a :=
    { toFun := fun f =>
        { toFun := hochschildActEval I a f
          map_update_add' := fun {dec} x k u v => by
            cases Subsingleton.elim dec (instDecidableEqFin q)
            dsimp only [hochschildActEval]; rw [f.map_update_add, map_add]
            have hsum : (∑ i : Fin q, f (Function.update (Function.update x k (u + v)) i
                (envelopingAct I a (Function.update x k (u + v) i)))) =
                (∑ i : Fin q, f (Function.update (Function.update x k u) i
                  (envelopingAct I a (Function.update x k u i)))) +
                (∑ i : Fin q, f (Function.update (Function.update x k v) i
                  (envelopingAct I a (Function.update x k v i)))) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hik : i = k
              · subst hik; simp only [Function.update_self, Function.update_idem, map_add, f.map_update_add]
              · rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
                  Function.update_comm (Ne.symm hik), Function.update_comm (Ne.symm hik),
                  Function.update_comm (Ne.symm hik), f.map_update_add]
            exact (by
              have : (∑ i : Fin q, f (Function.update (Function.update x k (u + v)) i
                  (envelopingAct I a (Function.update x k (u + v) i)))) = _ := hsum
              convert (show ∀ A B C D : UniversalEnvelopingAlgebra K I,
                A + B - (C + D) = A - C + (B - D) from fun _ _ _ _ => by abel)
                (envelopingAct I a (f (Function.update x k u)))
                (envelopingAct I a (f (Function.update x k v))) _ _ using 2; exact hsum)
          map_update_smul' := fun {dec} x k r u => by
            cases Subsingleton.elim dec (instDecidableEqFin q)
            dsimp only [hochschildActEval]
            rw [f.map_update_smul, map_smul, smul_sub, Finset.smul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i = k
            · subst hik
              simp only [Function.update_self, map_smul, Function.update_idem, f.map_update_smul]
            · have hc1 : Function.update (Function.update x k (r • u)) i
                  (envelopingAct I a (Function.update x k (r • u) i)) =
                  Function.update (Function.update x i (envelopingAct I a (x i))) k (r • u) := by
                rw [Function.update_of_ne hik, Function.update_comm (Ne.symm hik)]
              have hc2 : Function.update (Function.update x k u) i
                  (envelopingAct I a (Function.update x k u i)) =
                  Function.update (Function.update x i (envelopingAct I a (x i))) k u := by
                rw [Function.update_of_ne hik, Function.update_comm (Ne.symm hik)]
              rw [hc1, hc2, f.map_update_smul] }
      map_add' := fun f₁ f₂ => by
        ext x
        change envelopingAct I a (f₁ x + f₂ x) -
            (∑ i : Fin q, (f₁ (Function.update x i _) + f₂ (Function.update x i _))) =
          (envelopingAct I a (f₁ x) - ∑ i, f₁ _) + (envelopingAct I a (f₂ x) - ∑ i, f₂ _)
        rw [map_add, Finset.sum_add_distrib]; abel
      map_smul' := fun r f => by
        ext x; simp [hochschildActEval, smul_sub, Finset.smul_sum] }
  map_add' a₁ a₂ := by
    classical
    ext f x
    change envelopingAct I (a₁ + a₂) (f x) -
        (∑ i : Fin q, f (Function.update x i (envelopingAct I (a₁ + a₂) (x i)))) =
      (envelopingAct I a₁ (f x) - ∑ i, f (Function.update x i (envelopingAct I a₁ (x i)))) +
        (envelopingAct I a₂ (f x) - ∑ i, f (Function.update x i (envelopingAct I a₂ (x i))))
    have h1 : envelopingAct I (a₁ + a₂) (f x) = envelopingAct I a₁ (f x) + envelopingAct I a₂ (f x) :=
      congrArg (fun T => T (f x)) (envelopingAct_add_left I a₁ a₂)
    have h2 : (∑ i : Fin q, f (Function.update x i (envelopingAct I (a₁ + a₂) (x i)))) =
        (∑ i : Fin q, f (Function.update x i (envelopingAct I a₁ (x i)))) +
          (∑ i : Fin q, f (Function.update x i (envelopingAct I a₂ (x i)))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [envelopingAct_add_left, LinearMap.add_apply, f.map_update_add]
    rw [h1, h2]; abel
  map_smul' r a := by
    ext f x; simp [hochschildActEval, envelopingAct_smul_left, smul_sub, Finset.smul_sum]

lemma hochschildAct_lie {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (q : ℕ) (a₁ a₂ : L)
    (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) q) :
    hochschildAct I q ⁅a₁, a₂⁆ f =
      hochschildAct I q a₁ (hochschildAct I q a₂ f) -
        hochschildAct I q a₂ (hochschildAct I q a₁ f) := by
  classical
  ext x
  change hochschildActEval I ⁅a₁, a₂⁆ f x =
    hochschildActEval I a₁ (hochschildAct I q a₂ f) x -
      hochschildActEval I a₂ (hochschildAct I q a₁ f) x
  simp only [hochschildActEval]
  change envelopingAct I ⁅a₁, a₂⁆ (f x) - _ =
    (envelopingAct I a₁ (envelopingAct I a₂ (f x) - _) -
      ∑ i : Fin q, (envelopingAct I a₂ (f (Function.update x i (envelopingAct I a₁ (x i)))) -
        ∑ j : Fin q, f (Function.update (Function.update x i (envelopingAct I a₁ (x i))) j
          (envelopingAct I a₂ (Function.update x i (envelopingAct I a₁ (x i)) j))))) -
    (envelopingAct I a₂ (envelopingAct I a₁ (f x) - _) -
      ∑ i : Fin q, (envelopingAct I a₁ (f (Function.update x i (envelopingAct I a₂ (x i)))) -
        ∑ j : Fin q, f (Function.update (Function.update x i (envelopingAct I a₂ (x i))) j
          (envelopingAct I a₁ (Function.update x i (envelopingAct I a₂ (x i)) j)))))
  simp only [map_sub, map_sum, Finset.sum_sub_distrib, envelopingAct_lie]
  have hdbl : (∑ i : Fin q, ∑ j : Fin q,
        f (Function.update (Function.update x i (envelopingAct I a₁ (x i))) j
          (envelopingAct I a₂ (Function.update x i (envelopingAct I a₁ (x i)) j)))) -
      (∑ i : Fin q, ∑ j : Fin q,
        f (Function.update (Function.update x i (envelopingAct I a₂ (x i))) j
          (envelopingAct I a₁ (Function.update x i (envelopingAct I a₂ (x i)) j)))) =
      ∑ i : Fin q,
        (f (Function.update x i (envelopingAct I a₂ (envelopingAct I a₁ (x i)))) -
          f (Function.update x i (envelopingAct I a₁ (envelopingAct I a₂ (x i))))) := by
    have hsw : (∑ i : Fin q, ∑ j : Fin q,
        f (Function.update (Function.update x i (envelopingAct I a₂ (x i))) j
          (envelopingAct I a₁ (Function.update x i (envelopingAct I a₂ (x i)) j)))) =
        ∑ i : Fin q, ∑ j : Fin q,
        f (Function.update (Function.update x j (envelopingAct I a₂ (x j))) i
          (envelopingAct I a₁ (Function.update x j (envelopingAct I a₂ (x j)) i))) :=
      Finset.sum_comm
    rw [hsw, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Function.update_apply, if_neg hji, Function.update_apply, if_neg (Ne.symm hji),
        Function.update_comm (Ne.symm hji), sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlin : (∑ i : Fin q,
      f (Function.update x i
        (envelopingAct I a₁ (envelopingAct I a₂ (x i)) -
          envelopingAct I a₂ (envelopingAct I a₁ (x i))))) =
      -(∑ i : Fin q,
        (f (Function.update x i (envelopingAct I a₂ (envelopingAct I a₁ (x i)))) -
          f (Function.update x i (envelopingAct I a₁ (envelopingAct I a₂ (x i)))))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [f.map_update_sub]; abel
  rw [hlin, ← hdbl]; abel

lemma hochschildAct_comm_diff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (q : ℕ) (a : L)
    (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) q) :
    hochschildAct I (q + 1) a (hochschildDiff q f) =
      hochschildDiff q (hochschildAct I q a f) := by
  let D := envelopingAct I a
  ext x
  change D (hochschildDiffEval f x) -
      (∑ k : Fin (q + 1), hochschildDiffEval f (Function.update x k (D (x k)))) =
    hochschildDiffEval (hochschildAct I q a f) x
  simp only [hochschildDiffEval]
  change D _ - _ =
    x 0 * (D (f (Fin.tail x)) - ∑ i : Fin q, f (Function.update (Fin.tail x) i (D (Fin.tail x i)))) +
    (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) •
      (D (f (contractAdj i x)) -
        ∑ j : Fin q, f (Function.update (contractAdj i x) j (D (contractAdj i x j))))) +
    ((-1 : ℤ) ^ (q + 1)) •
      ((D (f (Fin.init x)) - ∑ i : Fin q, f (Function.update (Fin.init x) i (D (Fin.init x i)))) *
        x (Fin.last q))
  have hhead : (∑ k : Fin (q + 1),
      (Function.update x k (D (x k))) 0 * f (Fin.tail (Function.update x k (D (x k))))) =
      D (x 0) * f (Fin.tail x) +
        x 0 * ∑ i : Fin q, f (Function.update (Fin.tail x) i (D (Fin.tail x i))) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Function.update_self, update_tail_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have ht : Fin.tail (Function.update x i.succ (D (x i.succ))) =
          Function.update (Fin.tail x) i (D (Fin.tail x i)) := funext fun r => by
        by_cases hr : r = i
        · subst hr; simp [Fin.tail]
        · simp [Fin.tail, hr, Fin.succ_inj.not.mpr hr]
      rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, ht]
  have htail : (∑ k : Fin (q + 1),
      f (Fin.init (Function.update x k (D (x k)))) *
        (Function.update x k (D (x k))) (Fin.last q)) =
      (∑ i : Fin q, f (Function.update (Fin.init x) i (D (Fin.init x i)))) * x (Fin.last q) +
        f (Fin.init x) * D (x (Fin.last q)) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : Fin.init (Function.update x i.castSucc (D (x i.castSucc))) =
          Function.update (Fin.init x) i (D (Fin.init x i)) := funext fun r => by
        by_cases hr : r = i
        · subst hr; simp [Fin.init]
        · simp [Fin.init, hr, Fin.castSucc_inj.not.mpr hr]
      simp [hi, (Fin.castSucc_ne_last _).symm]
    · have hi : Fin.init (Function.update x (Fin.last q) (D (x (Fin.last q)))) = Fin.init x :=
        funext fun r => by simp [Fin.init, Fin.castSucc_ne_last]
      simp [hi]
  have hmid : ∀ i : Fin q,
      (∑ k : Fin (q + 1), f (contractAdj i (Function.update x k (D (x k))))) =
        ∑ j : Fin q, f (Function.update (contractAdj i x) j (D (contractAdj i x j))) := fun i => by
    rw [Fin.sum_univ_succAbove _ i.succ]
    have h1 : contractAdj i (Function.update x i.succ (D (x i.succ))) =
        Function.update (contractAdj i x) i (x i.castSucc * D (x i.succ)) :=
      contractAdj_update_succ x i (D (x i.succ))
    have h2 : ∀ j : Fin q,
        contractAdj i (Function.update x (i.succ.succAbove j) (D (x (i.succ.succAbove j)))) =
          if j = i then Function.update (contractAdj i x) i (D (x i.castSucc) * x i.succ)
          else Function.update (contractAdj i x) j (D (contractAdj i x j)) := fun j => by
      by_cases hji : j = i
      · rw [hji]
        have hsa : i.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)
        rw [if_pos rfl, hsa]; exact contractAdj_update_castSucc x i _
      · rw [if_neg hji]
        by_cases hlt : j.1 < i.1
        · have hsa : i.succ.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
          have hcj : contractAdj i x j = x j.castSucc := by dsimp [contractAdj]; rw [if_pos hlt]
          rw [hsa, hcj]; exact contractAdj_update_lt x i j.castSucc (by change j.1 < i.1; exact hlt) _
        · have hgt : i.1 < j.1 := by have : j.1 ≠ i.1 := fun e => hji (Fin.ext e); omega
          have hsa : i.succ.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
          have hcj : contractAdj i x j = x j.succ := by
            dsimp [contractAdj]; rw [if_neg hlt, if_neg (by omega)]
          have hgt' : i.1 + 1 < j.succ.1 := by change i.1 + 1 < j.1 + 1; omega
          rw [hsa, hcj]
          exact (contractAdj_update_gt x i j.succ hgt' (D (x j.succ))).trans (by congr 1)
    have hsp : (∑ j : Fin q, f (contractAdj i (Function.update x (i.succ.succAbove j) (D (x (i.succ.succAbove j)))))) = f (contractAdj i (Function.update x (i.succ.succAbove i) (D (x (i.succ.succAbove i))))) + ∑ j ∈ Finset.univ.erase i, f (contractAdj i (Function.update x (i.succ.succAbove j) (D (x (i.succ.succAbove j))))) := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [h1, hsp, h2 i, if_pos rfl,
      ← add_assoc, ← f.map_update_add, add_comm (x i.castSucc * D (x i.succ))]
    have hci : D (contractAdj i x i) = D (x i.castSucc) * x i.succ + x i.castSucc * D (x i.succ) := by
      have : contractAdj i x i = x i.castSucc * x i.succ := by simp [contractAdj]
      rw [this]; exact envelopingAct_mul I a _ _
    rw [← hci]
    symm; rw [← Finset.add_sum_erase Finset.univ (fun j : Fin q => f (Function.update (contractAdj i x) j (D (contractAdj i x j)))) (Finset.mem_univ i)]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    rw [h2 j, if_neg (Finset.ne_of_mem_erase hj)]
  simp only [map_add, map_sum, map_zsmul, Finset.sum_add_distrib, ← Finset.smul_sum, hhead, htail]
  rw [Finset.sum_comm (f := fun (k : Fin (q + 1)) (i : Fin q) => _)]
  simp only [← Finset.smul_sum, hmid, D, envelopingAct_mul, mul_sub, sub_mul, smul_sub,
    smul_add, Finset.sum_sub_distrib]
  abel

lemma shMap_hochschildDiff_zero {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (b : I)
    (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) 0) :
    shMap (UniversalEnvelopingAlgebra.ι K b) (hochschildDiff 0 f) =
      hochschildAct I 0 (b : L) f := by
  ext x
  have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hx
  change (∑ k : Fin 1, ((-1 : ℤ) ^ k.1) •
      hochschildDiffEval f (k.insertNth (UniversalEnvelopingAlgebra.ι K b) Fin.elim0)) =
    hochschildActEval I (b : L) f Fin.elim0
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hochschildDiffEval,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
    neg_one_smul, hochschildActEval, sub_zero, envelopingAct_ideal, Fin.insertNth_apply_same]
  have ht : Fin.tail (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) 0
      (UniversalEnvelopingAlgebra.ι K b) Fin.elim0) = Fin.elim0 := funext fun i => Fin.elim0 i
  have hi : Fin.init (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) 0
      (UniversalEnvelopingAlgebra.ι K b) Fin.elim0) = Fin.elim0 := funext fun i => Fin.elim0 i
  have hl : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [ht, hi, hl, Fin.insertNth_apply_same, sub_eq_add_neg]

lemma contractAdj_insertNth_comm {N : Type} [Mul N] {r : ℕ}
    (u : N) (x : Fin (r + 1) → N) (j : Fin r) (l : Fin (r + 1)) :
    let k : Fin (r + 2) := if l.1 ≤ j.1 then l.castSucc else l.succ
    let i : Fin (r + 1) := if l.1 ≤ j.1 then j.succ else j.castSucc
    contractAdj i (k.insertNth u x) = l.insertNth u (contractAdj j x) := by
  dsimp only; funext t
  by_cases h : l.1 ≤ j.1
  · simp only [if_pos h]
    conv_lhs => dsimp only [contractAdj, Fin.val_succ]
    conv_rhs => rw [insertNth_val]
    by_cases c1 : t.1 < l.1
    · rw [if_pos (by omega), insertNth_val, dif_pos (by simp; omega), dif_pos c1]
      dsimp only [contractAdj]; rw [if_pos (by omega)]; rfl
    · by_cases c2 : t.1 = l.1
      · rw [if_pos (by omega), insertNth_val, dif_neg (by simp; omega), dif_pos (by simp; omega),
          dif_neg c1, dif_pos c2]
      · rw [dif_neg c1, dif_neg c2]; dsimp only [contractAdj]
        by_cases c3 : t.1 < j.1 + 1
        · rw [if_pos c3, insertNth_val, dif_neg (by simp; omega), dif_neg (by simp; omega),
            if_pos (by omega)]
          exact congrArg x (Fin.ext (by simp))
        · by_cases c4 : t.1 = j.1 + 1
          · rw [if_neg c3, if_pos c4, insertNth_val, insertNth_val,
              dif_neg (by simp; omega), dif_neg (by simp; omega),
              dif_neg (by simp; omega), dif_neg (by simp; omega),
              if_neg (by omega), if_pos (by omega)]
            exact congrArg₂ (· * ·) (congrArg x (Fin.ext (by simp)))
              (congrArg x (Fin.ext (by simp)))
          · rw [if_neg c3, if_neg c4, insertNth_val, dif_neg (by simp; omega),
              dif_neg (by simp; omega), if_neg (by omega), if_neg (by omega)]
            exact congrArg x (Fin.ext (by simp; omega))
  · simp only [if_neg h]
    conv_lhs => dsimp only [contractAdj, Fin.val_castSucc]
    conv_rhs => rw [insertNth_val]
    by_cases c1 : t.1 < j.1
    · rw [if_pos c1, insertNth_val, dif_pos (by simp; omega), dif_pos (by omega)]
      dsimp only [contractAdj]; rw [if_pos c1]; rfl
    · by_cases c2 : t.1 = j.1
      · rw [if_neg c1, if_pos c2, insertNth_val, insertNth_val,
          dif_pos (by simp; omega), dif_pos (by simp; omega), dif_pos (by omega)]
        dsimp only [contractAdj]; rw [if_neg c1, if_pos c2]; rfl
      · rw [if_neg c1, if_neg c2]
        by_cases c3 : t.1 < l.1
        · rw [insertNth_val, dif_pos (by simp; omega), dif_pos c3]
          dsimp only [contractAdj]; rw [if_neg (by omega), if_neg (by omega)]; rfl
        · by_cases c4 : t.1 = l.1
          · rw [insertNth_val, dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg c3, dif_pos c4]
          · rw [insertNth_val, dif_neg (by simp; omega), dif_neg (by simp; omega),
              dif_neg c3, dif_neg c4]
            dsimp only [contractAdj]; rw [if_neg (by omega), if_neg (by omega)]
            exact congrArg x (Fin.ext (by simp; omega))

lemma contractAdj_insertNth_diag1 {N : Type} [Mul N] {r : ℕ} {dec : DecidableEq (Fin (r + 1))}
    (u : N) (x : Fin (r + 1) → N) (i : Fin (r + 1)) :
    contractAdj i (i.castSucc.insertNth u x) = @Function.update _ _ dec x i (u * x i) := by
  funext t
  by_cases ht : t = i
  · subst ht; rw [upd_self]; dsimp only [contractAdj]
    rw [if_neg (lt_irrefl _), if_pos rfl, insertNth_val, insertNth_val,
      dif_neg (lt_irrefl _), dif_pos rfl,
      dif_neg (show ¬ t.succ.1 < t.castSucc.1 by simp),
      dif_neg (show ¬ t.succ.1 = t.castSucc.1 by simp)]; rfl
  · have htv : t.1 ≠ i.1 := fun e => ht (Fin.ext e)
    rw [upd_ne _ _ ht]; dsimp only [contractAdj]
    by_cases h1 : t.1 < i.1
    · rw [if_pos h1, insertNth_val, dif_pos (show t.castSucc.1 < i.castSucc.1 from h1)]; rfl
    · rw [if_neg h1, if_neg htv, insertNth_val,
        dif_neg (show ¬ t.succ.1 < i.castSucc.1 by change ¬ t.1 + 1 < i.1; omega),
        dif_neg (show ¬ t.succ.1 = i.castSucc.1 by change ¬ t.1 + 1 = i.1; omega)]; rfl

lemma contractAdj_insertNth_diag2 {N : Type} [Mul N] {r : ℕ} {dec : DecidableEq (Fin (r + 1))}
    (u : N) (x : Fin (r + 1) → N) (i : Fin (r + 1)) :
    contractAdj i (i.succ.insertNth u x) = @Function.update _ _ dec x i (x i * u) := by
  funext t
  by_cases ht : t = i
  · subst ht; rw [upd_self]; dsimp only [contractAdj]
    rw [if_neg (lt_irrefl _), if_pos rfl, insertNth_val, insertNth_val,
      dif_pos (show t.castSucc.1 < t.succ.1 from Nat.lt_succ_self t.1),
      dif_neg (lt_irrefl _), dif_pos rfl]; rfl
  · have htv : t.1 ≠ i.1 := fun e => ht (Fin.ext e)
    rw [upd_ne _ _ ht]; dsimp only [contractAdj]
    by_cases h1 : t.1 < i.1
    · rw [if_pos h1, insertNth_val,
        dif_pos (show t.castSucc.1 < i.succ.1 from lt_trans h1 (Nat.lt_succ_self i.1))]; rfl
    · rw [if_neg h1, if_neg htv, insertNth_val,
        dif_neg (show ¬ t.succ.1 < i.succ.1 by change ¬ t.1 + 1 < i.1 + 1; omega),
        dif_neg (show ¬ t.succ.1 = i.succ.1 by change ¬ t.1 + 1 = i.1 + 1; omega)]; rfl

lemma shMap_hochschildDiff_mid {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (r : ℕ) (b : I) {M : Type} [AddCommGroup M] [Module K M]
    (f : MultilinearMap K (fun _ : Fin (r + 1) => UniversalEnvelopingAlgebra K I) M)
    (x : Fin (r + 1) → UniversalEnvelopingAlgebra K I) :
    (∑ k : Fin (r + 2), ∑ i : Fin (r + 1),
      ((-1 : ℤ) ^ (k.1 + (i.1 + 1))) •
        f (contractAdj i (k.insertNth (UniversalEnvelopingAlgebra.ι K b) x))) =
    -(∑ i : Fin (r + 1), f (Function.update x i (envelopingAct I (b : L) (x i)))) -
      ∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1)) •
        ∑ l : Fin (r + 1), ((-1 : ℤ) ^ l.1) •
          f (l.insertNth (UniversalEnvelopingAlgebra.ι K b) (contractAdj j x)) := by
  classical
  let u := UniversalEnvelopingAlgebra.ι K b
  let term : Fin (r + 2) × Fin (r + 1) → M := fun p =>
    ((-1 : ℤ) ^ (p.1.1 + (p.2.1 + 1))) • f (contractAdj p.2 (p.1.insertNth u x))
  let Dset : Finset (Fin (r + 2) × Fin (r + 1)) :=
    Finset.univ.filter fun p => p.1 = p.2.castSucc ∨ p.1 = p.2.succ
  let Oset : Finset (Fin (r + 2) × Fin (r + 1)) :=
    Finset.univ.filter fun p => ¬ (p.1 = p.2.castSucc ∨ p.1 = p.2.succ)
  rw [← Finset.sum_product', show (∑ p ∈ Finset.univ ×ˢ Finset.univ, term p) =
      (∑ p ∈ Dset, term p) + (∑ p ∈ Oset, term p) by
    rw [Finset.univ_product_univ, Finset.sum_filter_add_sum_filter_not]]
  have hdiag : (∑ p ∈ Dset, term p) =
      -(∑ i : Fin (r + 1), f (Function.update x i (envelopingAct I (b : L) (x i)))) := by
    have hD : Dset = (Finset.univ.image fun i : Fin (r + 1) => (i.castSucc, i)) ∪
        (Finset.univ.image fun i : Fin (r + 1) => (i.succ, i)) := by
      ext ⟨k, i⟩; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => h.imp (fun e => ⟨i, e.symm, rfl⟩) (fun e => ⟨i, e.symm, rfl⟩),
        fun h => h.elim (fun ⟨_, e1, e2⟩ => Or.inl (e2 ▸ e1.symm))
          (fun ⟨_, e1, e2⟩ => Or.inr (e2 ▸ e1.symm))⟩
    have hdisj : Disjoint (Finset.univ.image fun i : Fin (r + 1) => (i.castSucc, i))
        (Finset.univ.image fun i : Fin (r + 1) => (i.succ, i)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨i2, _, he⟩
      rcases Prod.mk.inj he with ⟨e1, rfl⟩
      exact (Fin.ne_of_val_ne (by simp) : i2.succ ≠ i2.castSucc) e1
    rw [hD, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term, Fin.val_castSucc, Fin.val_succ]
    rw [contractAdj_insertNth_diag1, contractAdj_insertNth_diag2,
      neg_one_pow_eq_neg (a := i.1 + (i.1 + 1)) (b := 0) (by omega), pow_zero, neg_one_smul,
      neg_one_pow_eq (a := i.1 + 1 + (i.1 + 1)) (b := 0) (by omega), pow_zero, one_smul,
      envelopingAct_ideal, sub_eq_add_neg, f.map_update_add]
    have hn : f (Function.update x i (-(x i * u))) = -f (Function.update x i (x i * u)) := by
      have := f.map_update_smul x i (-1 : K) (x i * u); rwa [neg_one_smul, neg_one_smul] at this
    rw [hn]; abel
  have hoff : (∑ p ∈ Oset, term p) =
      -(∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1)) •
        ∑ l : Fin (r + 1), ((-1 : ℤ) ^ l.1) • f (l.insertNth u (contractAdj j x))) := by
    simp only [Finset.smul_sum, smul_smul, ← neg_one_pow_add]
    rw [← Finset.sum_product', ← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij
      (fun jl _ => if jl.2.1 ≤ jl.1.1 then (jl.2.castSucc, jl.1.succ)
        else (jl.2.succ, jl.1.castSucc))
      (fun ⟨j, l⟩ _ => by
        simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        split_ifs with h <;> exact ⟨Fin.ne_of_val_ne (by simp; omega),
          Fin.ne_of_val_ne (by simp; omega)⟩)
      (fun ⟨j1, l1⟩ _ ⟨j2, l2⟩ _ he => by
        dsimp only at he
        by_cases h1 : l1.1 ≤ j1.1 <;> by_cases h2 : l2.1 ≤ j2.1
        · rw [if_pos h1, if_pos h2] at he
          exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj he).2)
            (Fin.castSucc_injective _ (Prod.mk.inj he).1)
        · rw [if_pos h1, if_neg h2] at he
          have e1 := congrArg Fin.val (Prod.mk.inj he).1
          have e2 := congrArg Fin.val (Prod.mk.inj he).2
          simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2; omega
        · rw [if_neg h1, if_pos h2] at he
          have e1 := congrArg Fin.val (Prod.mk.inj he).1
          have e2 := congrArg Fin.val (Prod.mk.inj he).2
          simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2; omega
        · rw [if_neg h1, if_neg h2] at he
          exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj he).2)
            (Fin.succ_injective _ (Prod.mk.inj he).1))
      (fun ⟨k, i⟩ hp => by
        simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
        have h1 : k.1 ≠ i.1 := fun e => hp.1 (Fin.ext e)
        have h2 : k.1 ≠ i.1 + 1 := fun e => hp.2 (Fin.ext e)
        by_cases hlt : k.1 < i.1
        · refine ⟨(⟨i.1 - 1, by omega⟩, ⟨k.1, by omega⟩), Finset.mem_univ _, ?_⟩
          dsimp only; rw [if_pos (by omega)]
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
        · refine ⟨(⟨i.1, by omega⟩, ⟨k.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          dsimp only; rw [if_neg (by omega)]
          exact Prod.ext (Fin.ext (by change k.1 - 1 + 1 = k.1; omega)) (Fin.ext rfl))
      (fun ⟨j, l⟩ _ => by
        have hcc := contractAdj_insertNth_comm u x j l
        dsimp only at hcc ⊢
        by_cases h : l.1 ≤ j.1
        · simp only [if_pos h, term, Fin.val_castSucc, Fin.val_succ] at hcc ⊢
          rw [hcc, neg_one_pow_eq_neg (a := j.1 + 1 + l.1) (b := l.1 + (j.1 + 1 + 1)) (by omega),
            neg_smul, neg_neg]
        · simp only [if_neg h, term, Fin.val_castSucc, Fin.val_succ] at hcc ⊢
          rw [hcc, neg_one_pow_eq_neg (a := j.1 + 1 + l.1) (b := l.1 + 1 + (j.1 + 1)) (by omega),
            neg_smul, neg_neg])
  rw [hdiag, hoff, sub_eq_add_neg]

lemma shMap_diff_head {K N : Type} [CommRing K] [Ring N] [Algebra K N] (r : ℕ) (u : N)
    (f : HochschildCochain K N (r + 1)) (x : Fin (r + 1) → N) :
    (∑ k : Fin (r + 2), ((-1 : ℤ) ^ k.1) •
      (@Fin.insertNth _ (fun _ => N) k u x 0 * f (Fin.tail (@Fin.insertNth _ (fun _ => N) k u x)))) =
    u * f x - x 0 * shMap u f (Fin.tail x) := by
  rw [Fin.sum_univ_succ]
  have ht0 : Fin.tail (@Fin.insertNth _ (fun _ => N) 0 u x) = x := funext fun j =>
    by change (@Fin.insertNth _ (fun _ => N) 0 u x) j.succ = x j; rw [insertNth_val, dif_neg (by simp), dif_neg (by simp)]; rfl
  have hts : ∀ j : Fin (r + 1), Fin.tail (@Fin.insertNth _ (fun _ => N) j.succ u x) =
      @Fin.insertNth _ (fun _ => N) j u (Fin.tail x) := fun j => funext fun s => by
    by_cases hs : s = j
    · subst hs; simp [Fin.tail]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
      rw [Fin.insertNth_apply_succAbove]
      change (@Fin.insertNth _ (fun _ => N) j.succ u x) (j.succAbove t).succ = x t.succ
      rw [← Fin.succ_succAbove_succ j t, Fin.insertNth_apply_succAbove]
  have hs0 : ∀ j : Fin (r + 1), @Fin.insertNth _ (fun _ => N) j.succ u x 0 = x 0 := fun j => by
    rw [← Fin.succ_succAbove_zero j, Fin.insertNth_apply_succAbove]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.insertNth_apply_same, ht0, Fin.val_succ,
    neg_one_pow_succ, neg_smul, Finset.sum_neg_distrib, hts, hs0]
  change u * f x + _ = u * f x - x 0 * ∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.1) • f (j.insertNth u (Fin.tail x))
  simp only [Finset.mul_sum, mul_smul_comm, sub_eq_add_neg]

lemma shMap_diff_tail {K N : Type} [CommRing K] [Ring N] [Algebra K N] (r : ℕ) (u : N)
    (f : HochschildCochain K N (r + 1)) (x : Fin (r + 1) → N) :
    (∑ k : Fin (r + 2), ((-1 : ℤ) ^ (k.1 + (r + 2))) •
      (f (Fin.init (@Fin.insertNth _ (fun _ => N) k u x)) * @Fin.insertNth _ (fun _ => N) k u x (Fin.last (r + 1)))) =
    -(f x * u) - ((-1 : ℤ) ^ (r + 1)) • (shMap u f (Fin.init x) * x (Fin.last r)) := by
  rw [Fin.sum_univ_castSucc]
  have hil : Fin.init (@Fin.insertNth _ (fun _ => N) (Fin.last (r + 1)) u x) = x :=
    funext fun j => by
      change (@Fin.insertNth _ (fun _ => N) (Fin.last (r + 1)) u x) j.castSucc = x j
      rw [insertNth_val, dif_pos (by simp [j.2])]; rfl
  have hic : ∀ j : Fin (r + 1), Fin.init (@Fin.insertNth _ (fun _ => N) j.castSucc u x) =
      @Fin.insertNth _ (fun _ => N) j u (Fin.init x) := fun j => funext fun s => by
    by_cases hs : s = j
    · subst hs; simp [Fin.init]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
      rw [Fin.insertNth_apply_succAbove]
      change (@Fin.insertNth _ (fun _ => N) j.castSucc u x) (j.succAbove t).castSucc = x t.castSucc
      rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove]
  have hcl : ∀ j : Fin (r + 1),
      @Fin.insertNth _ (fun _ => N) j.castSucc u x (Fin.last (r + 1)) = x (Fin.last r) :=
    fun j => by
      rw [insertNth_val, dif_neg (by simp), dif_neg (by simp; omega)]; rfl
  simp only [Fin.val_last, hil, Fin.insertNth_apply_same, Fin.val_castSucc, hic, hcl,
    neg_one_pow_eq_neg (a := r + 1 + (r + 2)) (b := 0) (by omega), pow_zero, neg_one_smul]
  change (∑ j : Fin (r + 1), ((-1 : ℤ) ^ (j.1 + (r + 2))) • (f (j.insertNth u (Fin.init x)) * x (Fin.last r))) +
      -(f x * u) =
    -(f x * u) - ((-1 : ℤ) ^ (r + 1)) •
      ((∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.1) • f (j.insertNth u (Fin.init x))) * x (Fin.last r))
  simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, ← neg_one_pow_add]
  have hss : (∑ j : Fin (r + 1), ((-1 : ℤ) ^ (j.1 + (r + 2))) •
        (f (j.insertNth u (Fin.init x)) * x (Fin.last r))) =
      -(∑ j : Fin (r + 1), ((-1 : ℤ) ^ (r + 1 + j.1)) •
        (f (j.insertNth u (Fin.init x)) * x (Fin.last r))) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_one_pow_eq_neg (a := j.1 + (r + 2)) (b := r + 1 + j.1) (by omega), neg_smul]
  rw [hss]; abel

lemma shMap_hochschildDiff_succ {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (r : ℕ) (b : I)
    (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + 1)) :
    shMap (UniversalEnvelopingAlgebra.ι K b) (hochschildDiff (r + 1) f) +
      hochschildDiff r (shMap (UniversalEnvelopingAlgebra.ι K b) f) =
      hochschildAct I (r + 1) (b : L) f := by
  let u := UniversalEnvelopingAlgebra.ι K b
  ext x
  change (∑ k : Fin (r + 2), ((-1 : ℤ) ^ k.1) • hochschildDiffEval f (k.insertNth u x)) +
    hochschildDiffEval (shMap u f) x = hochschildActEval I (b : L) f x
  simp only [hochschildDiffEval, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, ← neg_one_pow_add]
  rw [shMap_diff_head r u f x, shMap_diff_tail r u f x]
  have hmid : (∑ k : Fin (r + 2), ∑ i : Fin (r + 1),
      ((-1 : ℤ) ^ (k.1 + (i.1 + 1))) • f (contractAdj i (k.insertNth u x))) =
      -(∑ i : Fin (r + 1), f (Function.update x i (envelopingAct I (b : L) (x i)))) -
        ∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1)) • shMap u f (contractAdj j x) :=
    shMap_hochschildDiff_mid I r b f x
  rw [hmid]; dsimp only [hochschildActEval]; rw [envelopingAct_ideal]; abel

lemma hochschildAct_shMap {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {q : ℕ} (a : L) (b : I)
    (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) (q + 1)) :
    hochschildAct I q a (shMap (UniversalEnvelopingAlgebra.ι K b) f) -
      shMap (UniversalEnvelopingAlgebra.ι K b) (hochschildAct I (q + 1) a f) =
      shMap (UniversalEnvelopingAlgebra.ι K ⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩) f := by
  let D := envelopingAct I a
  let u := UniversalEnvelopingAlgebra.ι K b
  let ub := UniversalEnvelopingAlgebra.ι K (⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩ : I)
  ext x
  have hsplit : ∀ k : Fin (q + 1),
      (∑ l : Fin (q + 1), f (Function.update (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) k u x) l (D (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) k u x l)))) =
        f (k.insertNth ub x) + ∑ i : Fin q, f (k.insertNth u (Function.update x i (D (x i)))) :=
    fun k => by
      rw [Fin.sum_univ_succAbove _ k]; congr 1
      · rw [Fin.insertNth_apply_same, show D u = ub from envelopingAct_ι I a b]
        rw [← @insertNth_update_self _ q _ u ub k x]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.insertNth_apply_succAbove, ← @insertNth_update_succAbove _ q _ _ u k x i (D (x i))]
  have hl : (hochschildAct I q a (shMap u f)) x =
      D (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)) -
        ∑ i : Fin q, ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) •
          f (k.insertNth u (Function.update x i (D (x i)))) := rfl
  have hr : (shMap u (hochschildAct I (q + 1) a f)) x =
      ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) •
        (D (f (k.insertNth u x)) -
          (f (k.insertNth ub x) + ∑ i : Fin q, f (k.insertNth u (Function.update x i (D (x i)))))) := by
    change ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • (D (f (k.insertNth u x)) - _) = _
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (((-1 : ℤ) ^ k.1) • ·) (congrArg (_ - ·) (hsplit k))
  change (hochschildAct I q a (shMap u f)) x - (shMap u (hochschildAct I (q + 1) a f)) x =
    ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth ub x)
  rw [hl, hr, map_sum]
  simp only [map_zsmul, smul_sub, smul_add, Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))]; abel

end Bicomplex

section CEDiff

def remTwo {X : Type} {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) (a : Fin (k + 2) → X) :
    Fin k → X :=
  (⟨i.1, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩ : Fin (k + 1)).removeNth (j.removeNth a)

lemma remTwo_apply {X : Type} {k : ℕ} (i j : Fin (k + 2)) (hij : i < j)
    (a : Fin (k + 2) → X) (r : Fin k) :
    remTwo i j hij a r =
      if r.1 < i.1 then a ⟨r.1, by omega⟩
      else if r.1 + 1 < j.1 then a ⟨r.1 + 1, by omega⟩
      else a ⟨r.1 + 2, by omega⟩ := by
  let i' : Fin (k + 1) := ⟨i.1, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩
  change a (j.succAbove (i'.succAbove r)) = _
  by_cases h1 : r.1 < i.1
  · have hs1 : i'.succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h1)
    have hs2 : j.succAbove r.castSucc = ⟨r.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (lt_trans h1 hij))
    rw [hs1, hs2, if_pos h1]
  · have hs1 : i'.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h1))
    rw [hs1, if_neg h1]
    by_cases h2 : r.1 + 1 < j.1
    · have hs2 : j.succAbove r.succ = ⟨r.1 + 1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h2)
      rw [hs2, if_pos h2]
    · have hs2 : j.succAbove r.succ = ⟨r.1 + 2, by omega⟩ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h2))
      rw [hs2, if_neg h2]

lemma removeNth_apply_val {X : Type} {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → X) (r : Fin k) :
    i.removeNth a r = if r.1 < i.1 then a ⟨r.1, by omega⟩ else a ⟨r.1 + 1, by omega⟩ := by
  change a (i.succAbove r) = _
  by_cases h : r.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h), if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h)), if_neg h]; rfl

lemma removeNth_removeNth_lt {X : Type} {k : ℕ} (i j : Fin (k + 2)) (hij : i < j)
    (a : Fin (k + 2) → X) :
    (⟨j.1 - 1, by omega⟩ : Fin (k + 1)).removeNth (i.removeNth a) = remTwo i j hij a := by
  funext r
  simp only [removeNth_apply_val, remTwo_apply]
  by_cases h1 : r.1 < i.1
  · have : r.1 < j.1 - 1 := by omega
    simp [*]
  · by_cases h2 : r.1 + 1 < j.1
    · have : r.1 < j.1 - 1 := by omega
      simp [*]
    · have h3 : ¬ r.1 < j.1 - 1 := by omega
      have h4 : ¬ r.1 + 1 < i.1 := by omega
      simp [h1, h2, h3, h4]

def mkAltOfAdj {K G M : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] {m : ℕ}
    (F : MultilinearMap K (fun _ : Fin (m + 1) => G) M)
    (hadj : ∀ (a : Fin (m + 1) → G) (i : Fin m), a i.castSucc = a i.succ → F a = 0) :
    AlternatingMap K G M (Fin (m + 1)) where
  toFun := F
  map_update_add' := F.map_update_add'
  map_update_smul' := F.map_update_smul'
  map_eq_zero_of_eq' a u v huv hne := by
    classical
    have hsw : ∀ (b : Fin (m + 1) → G) (i : Fin m),
        F (b ∘ Equiv.swap i.castSucc i.succ) = -F b := fun b i => by
      have hne_i : i.castSucc ≠ i.succ := Fin.ne_of_val_ne (by simp)
      have h0 : F (Function.update (Function.update b i.castSucc (b i.castSucc + b i.succ))
          i.succ (b i.castSucc + b i.succ)) = 0 :=
        hadj _ i (by simp [Function.update_of_ne hne_i])
      have hsp1 := F.map_update_add
        (Function.update b i.castSucc (b i.castSucc + b i.succ)) i.succ (b i.castSucc) (b i.succ)
      have hsp2 : ∀ w, F (Function.update (Function.update b i.castSucc (b i.castSucc + b i.succ))
          i.succ w) = F (Function.update (Function.update b i.castSucc (b i.castSucc)) i.succ w) +
            F (Function.update (Function.update b i.castSucc (b i.succ)) i.succ w) := fun w => by
        rw [Function.update_comm hne_i, F.map_update_add,
          Function.update_comm hne_i.symm, Function.update_comm hne_i.symm]
      rw [hsp1, hsp2, hsp2] at h0
      have hd1 : F (Function.update (Function.update b i.castSucc (b i.castSucc))
          i.succ (b i.castSucc)) = 0 := hadj _ i (by simp [Function.update_of_ne hne_i])
      have hd2 : F (Function.update (Function.update b i.castSucc (b i.succ))
          i.succ (b i.succ)) = 0 := hadj _ i (by simp [Function.update_of_ne hne_i])
      have he1 : Function.update (Function.update b i.castSucc (b i.castSucc))
          i.succ (b i.succ) = b := by simp
      have he2 : Function.update (Function.update b i.castSucc (b i.succ))
          i.succ (b i.castSucc) = b ∘ Equiv.swap i.castSucc i.succ := funext fun r => by
        by_cases h1 : r = i.succ
        · subst h1; simp
        · by_cases h2 : r = i.castSucc
          · subst h2; simp [h1]
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
      rw [hd1, hd2, he1, he2, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hgap : ∀ (d : ℕ) (b : Fin (m + 1) → G) (p q : Fin (m + 1)),
        p.1 < q.1 → q.1 - p.1 = d + 1 → b p = b q → F b = 0 := by
      intro d; induction d with
      | zero =>
          intro b p q hpq hd hbq
          let i : Fin m := ⟨p.1, by omega⟩
          have ep : i.castSucc = p := Fin.ext rfl
          have eq' : i.succ = q := Fin.ext (by change p.1 + 1 = q.1; omega)
          exact hadj b i (by rw [ep, eq', hbq])
      | succ d ih =>
          intro b p q hpq hd hbq
          let i : Fin m := ⟨p.1, by omega⟩
          have hneg : F (b ∘ Equiv.swap i.castSucc i.succ) = 0 := by
            refine ih (b ∘ Equiv.swap i.castSucc i.succ) i.succ q
              (by change p.1 + 1 < q.1; omega) (by change q.1 - (p.1 + 1) = d + 1; omega) ?_
            have hq1 : q ≠ i.castSucc := Fin.ne_of_val_ne (by change q.1 ≠ p.1; omega)
            have hq2 : q ≠ i.succ := Fin.ne_of_val_ne (by change q.1 ≠ p.1 + 1; omega)
            simp only [Function.comp_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hq1 hq2]
            exact hbq
          exact neg_eq_zero.mp ((hsw b i).symm.trans hneg)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hgap (v.1 - u.1 - 1) a u v h (by omega) huv
    · exact hgap (u.1 - v.1 - 1) a v u h (by omega) huv.symm

lemma cons_update_zero {X : Type} {m : ℕ} {dec : DecidableEq (Fin (m + 1))}
    (w₀ w : X) (y : Fin m → X) :
    @Fin.cons m (fun _ => X) w y = @Function.update _ _ dec (@Fin.cons m (fun _ => X) w₀ y) 0 w :=
  funext fun s => Fin.cases (upd_self _ _ _).symm
    (fun r => (upd_ne _ _ (Fin.succ_ne_zero r)).symm) s

lemma cons_update_succ {X : Type} {m : ℕ} {dec1 : DecidableEq (Fin (m + 1))}
    {dec0 : DecidableEq (Fin m)} (u w : X) (y : Fin m → X) (i : Fin m) :
    @Fin.cons m (fun _ => X) u (@Function.update _ _ dec0 y i w) =
      @Function.update _ _ dec1 (@Fin.cons m (fun _ => X) u y) i.succ w :=
  funext fun s => Fin.cases (upd_ne _ _ (Fin.succ_ne_zero i).symm).symm (fun r => by
    change @Function.update _ _ dec0 y i w r =
      @Function.update _ _ dec1 (@Fin.cons m (fun _ => X) u y) i.succ w r.succ
    by_cases h : r = i
    · subst h; rw [upd_self, upd_self]
    · rw [upd_ne _ _ h, upd_ne _ _ (Fin.succ_inj.not.mpr h)]; rfl) s

lemma remTwo_update_other_unif {X : Type} {k : ℕ} {dec1 : DecidableEq (Fin (k + 2))}
    {dec0 : DecidableEq (Fin k)} (i j t : Fin (k + 2)) (hij : i < j)
    (hti : t ≠ i) (htj : t ≠ j) (a : Fin (k + 2) → X) :
    ∃ r₀ : Fin k, ∀ w : X, remTwo i j hij (@Function.update _ _ dec1 a t w) =
      @Function.update _ _ dec0 (remTwo i j hij a) r₀ w := by
  have hlt : i.1 < j.1 := hij
  have hvi : t.1 ≠ i.1 := fun e => hti (Fin.ext e)
  have hvj : t.1 ≠ j.1 := fun e => htj (Fin.ext e)
  by_cases c1 : t.1 < i.1
  · refine ⟨⟨t.1, by omega⟩, fun w => funext fun r => ?_⟩
    by_cases hr : r = ⟨t.1, by omega⟩
    · subst hr; rw [upd_self, remTwo_apply, if_pos c1]; exact upd_self a t w
    · have hrv : r.1 ≠ t.1 := fun e => hr (Fin.ext e)
      rw [upd_ne _ _ hr, remTwo_apply, remTwo_apply]
      split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
  · by_cases c2 : t.1 < j.1
    · refine ⟨⟨t.1 - 1, by omega⟩, fun w => funext fun r => ?_⟩
      by_cases hr : r = ⟨t.1 - 1, by omega⟩
      · subst hr; rw [upd_self, remTwo_apply, if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
        have et : (⟨t.1 - 1 + 1, by omega⟩ : Fin (k + 2)) = t :=
          Fin.ext (by change t.1 - 1 + 1 = t.1; omega)
        rw [et, upd_self]
      · have hrv : r.1 ≠ t.1 - 1 := fun e => hr (Fin.ext e)
        rw [upd_ne _ _ hr, remTwo_apply, remTwo_apply]
        split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
    · refine ⟨⟨t.1 - 2, by omega⟩, fun w => funext fun r => ?_⟩
      by_cases hr : r = ⟨t.1 - 2, by omega⟩
      · subst hr; rw [upd_self, remTwo_apply, if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
        have et : (⟨t.1 - 2 + 2, by omega⟩ : Fin (k + 2)) = t :=
          Fin.ext (by change t.1 - 2 + 2 = t.1; omega)
        rw [et, upd_self]
      · have hrv : r.1 ≠ t.1 - 2 := fun e => hr (Fin.ext e)
        rw [upd_ne _ _ hr, remTwo_apply, remTwo_apply]
        split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))

lemma ceDiffEval_adj_zero {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M) (k : ℕ)
    (φ : AlternatingMap K G M (Fin (k + 1))) (a : Fin (k + 2) → G) (p : Fin (k + 1))
    (heq : a p.castSucc = a p.succ) :
    ceDiffEval (fun x m => act x m) (k + 1) φ a = 0 := by
  classical
  dsimp only [ceDiffEval]
  have h1 : (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • act (a i) (φ (i.removeNth a))) = 0 := by
    have hsub : (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • act (a i) (φ (i.removeNth a))) =
        ((-1 : ℤ) ^ p.castSucc.1) • act (a p.castSucc) (φ (p.castSucc.removeNth a)) +
          ((-1 : ℤ) ^ p.succ.1) • act (a p.succ) (φ (p.succ.removeNth a)) := by
      have hpr : ({p.castSucc, p.succ} : Finset (Fin (k + 2))).sum
          (fun i => ((-1 : ℤ) ^ i.1) • act (a i) (φ (i.removeNth a))) =
          ((-1 : ℤ) ^ p.castSucc.1) • act (a p.castSucc) (φ (p.castSucc.removeNth a)) +
            ((-1 : ℤ) ^ p.succ.1) • act (a p.succ) (φ (p.succ.removeNth a)) :=
        Finset.sum_pair (Fin.ne_of_val_ne (by simp))
      rw [← hpr]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hvi1 : i.1 ≠ p.1 := fun e => hi.1 (Fin.ext e)
      have hvi2 : i.1 ≠ p.1 + 1 := fun e => hi.2 (Fin.ext e)
      have hz : φ (i.removeNth a) = 0 := by
        by_cases hlt : i.1 < p.1
        · refine φ.map_eq_zero_of_eq _ (i := ⟨p.1 - 1, by omega⟩) (j := ⟨p.1, by omega⟩)
            ?_ (Fin.ne_of_val_ne (by dsimp; omega))
          rw [removeNth_apply_val, removeNth_apply_val, if_neg (by dsimp; omega),
            if_neg (by dsimp; omega)]
          have e1 : (⟨p.1 - 1 + 1, by omega⟩ : Fin (k + 2)) = p.castSucc :=
            Fin.ext (by change p.1 - 1 + 1 = p.1; omega)
          rw [e1]; exact heq
        · refine φ.map_eq_zero_of_eq _ (i := ⟨p.1, by omega⟩) (j := ⟨p.1 + 1, by omega⟩)
            ?_ (Fin.ne_of_val_ne (by dsimp; omega))
          rw [removeNth_apply_val, removeNth_apply_val, if_pos (by dsimp; omega),
            if_pos (by dsimp; omega)]; exact heq
      rw [hz, map_zero, smul_zero]
    have hrem : p.castSucc.removeNth a = p.succ.removeNth a := funext fun r => by
      rw [removeNth_apply_val, removeNth_apply_val, Fin.val_castSucc, Fin.val_succ]
      by_cases c1 : r.1 < p.1
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1]
        by_cases c2 : r.1 = p.1
        · rw [if_pos (by omega)]
          exact (congrArg a (Fin.ext (by change r.1 + 1 = p.1 + 1; omega))).trans
            (heq.symm.trans (congrArg a (Fin.ext (by change p.1 = r.1; omega))))
        · rw [if_neg (by omega)]
    rw [hsub, hrem, heq, Fin.val_castSucc, Fin.val_succ, neg_one_pow_succ, neg_smul,
      add_neg_cancel]
  have h2 : (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
      ((-1 : ℤ) ^ (i.1 + j.1.1)) • φ (insertBracket i j.1 j.2 a)) = 0 := by
    let Pset : Finset (Fin (k + 2) × Fin (k + 2)) := Finset.univ.filter fun ij => ij.1 < ij.2
    let Gf : Fin (k + 2) × Fin (k + 2) → M := fun ij =>
      if h : ij.1 < ij.2 then ((-1 : ℤ) ^ (ij.1.1 + ij.2.1)) • φ (insertBracket ij.1 ij.2 h a)
      else 0
    have hrew : (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
        ((-1 : ℤ) ^ (i.1 + j.1.1)) • φ (insertBracket i j.1 j.2 a)) = ∑ ij ∈ Pset, Gf ij := by
      simp only [Pset, Gf, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_attach (s := Finset.univ.filter (i < ·))]
      exact Finset.sum_bij
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun j _ => ⟨⟨j.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => by dsimp only; rw [dif_pos j.2])
    rw [hrew]
    let p1 := p.castSucc; let p2 := p.succ
    let sw : Equiv.Perm (Fin (k + 2)) := Equiv.swap p1 p2
    have hne12 : p1 ≠ p2 := Fin.ne_of_val_ne (by simp [p1, p2])
    have hdiag : Gf (p1, p2) = 0 := by
      have hlt12 : p1 < p2 := Fin.castSucc_lt_succ
      dsimp only [Gf]; rw [dif_pos hlt12]
      have h0 : ⁅a p1, a p2⁆ = 0 := by rw [heq, lie_self]
      have hc : insertBracket p1 p2 hlt12 a = Function.update (insertBracket p1 p2 hlt12 a) 0 0 :=
        funext fun s => Fin.cases (by rw [upd_self]; exact h0)
          (fun r => (upd_ne _ _ (Fin.succ_ne_zero r)).symm) s
      rw [hc, φ.map_update_zero, smul_zero]
    rw [← Finset.add_sum_erase Pset Gf (show (p1, p2) ∈ Pset from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ⟩),
      hdiag, zero_add]
    let Pone := (Pset.erase (p1, p2)).filter fun ij =>
      ij.1 = p1 ∨ ij.1 = p2 ∨ ij.2 = p1 ∨ ij.2 = p2
    have hsub : (∑ ij ∈ Pset.erase (p1, p2), Gf ij) = ∑ ij ∈ Pone, Gf ij := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨i, j⟩ hij hn => ?_
      simp only [Pone, Finset.mem_filter, hij, true_and, not_or] at hn
      have hlt : i < j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hij)).2
      have hltv : i.1 < j.1 := hlt
      have hi1 : i.1 ≠ p.1 := fun e => hn.1 (Fin.ext e)
      have hi2 : i.1 ≠ p.1 + 1 := fun e => hn.2.1 (Fin.ext e)
      have hj1 : j.1 ≠ p.1 := fun e => hn.2.2.1 (Fin.ext e)
      have hj2 : j.1 ≠ p.1 + 1 := fun e => hn.2.2.2 (Fin.ext e)
      dsimp only [Gf]; rw [dif_pos hlt]
      have hrt : ∃ r₁ r₂ : Fin k, r₁ ≠ r₂ ∧
          remTwo i j hlt a r₁ = a p1 ∧ remTwo i j hlt a r₂ = a p2 := by
        by_cases c1 : p.1 < i.1
        · refine ⟨⟨p.1, by omega⟩, ⟨p.1 + 1, by omega⟩,
            Fin.ne_of_val_ne (by dsimp; omega), ?_, ?_⟩
          · rw [remTwo_apply, if_pos c1]; rfl
          · rw [remTwo_apply, if_pos (by dsimp; omega)]; rfl
        · by_cases c2 : p.1 < j.1
          · refine ⟨⟨p.1 - 1, by omega⟩, ⟨p.1, by omega⟩,
              Fin.ne_of_val_ne (by dsimp; omega), ?_, ?_⟩
            · rw [remTwo_apply, if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
              exact congrArg a (Fin.ext (by change p.1 - 1 + 1 = p.1; omega))
            · rw [remTwo_apply, if_neg (by dsimp; omega), if_pos (by dsimp; omega)]; rfl
          · refine ⟨⟨p.1 - 2, by omega⟩, ⟨p.1 - 1, by omega⟩,
              Fin.ne_of_val_ne (by dsimp; omega), ?_, ?_⟩
            · rw [remTwo_apply, if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
              exact congrArg a (Fin.ext (by change p.1 - 2 + 2 = p.1; omega))
            · rw [remTwo_apply, if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
              exact congrArg a (Fin.ext (by change p.1 - 1 + 2 = p.1 + 1; omega))
      rcases hrt with ⟨r₁, r₂, hne_r, hr₁, hr₂⟩
      rw [φ.map_eq_zero_of_eq _ (i := r₁.succ) (j := r₂.succ)
        (by change remTwo i j hlt a r₁ = remTwo i j hlt a r₂; rw [hr₁, hr₂, heq])
        (Fin.succ_inj.not.mpr hne_r), smul_zero]
    rw [hsub]
    have hsw_lt : ∀ {i j : Fin (k + 2)}, i < j → (i, j) ≠ (p1, p2) → sw i < sw j := by
      intro i j hij hne_p
      have hltv : i.1 < j.1 := hij
      by_cases a1 : i = p1
      · subst a1; have hj2 : j ≠ p2 := fun e => hne_p (Prod.ext rfl e)
        have : j.1 ≠ p.1 + 1 := fun e => hj2 (Fin.ext e)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij).symm hj2]
        exact Fin.lt_def.mpr (by change p.1 + 1 < j.1; change p.1 < j.1 at hltv; omega)
      · by_cases a2 : i = p2
        · subst a2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by change j.1 ≠ p.1; change p.1 + 1 < j.1 at hltv; omega))
            (ne_of_lt hij).symm]
          exact Fin.lt_def.mpr (by change p.1 < j.1; change p.1 + 1 < j.1 at hltv; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne a1 a2]
          by_cases b1 : j = p1
          · subst b1; rw [Equiv.swap_apply_left]
            exact Fin.lt_def.mpr (by change i.1 < p.1 + 1; change i.1 < p.1 at hltv; omega)
          · by_cases b2 : j = p2
            · subst b2; rw [Equiv.swap_apply_right]
              have : i.1 ≠ p.1 := fun e => a1 (Fin.ext e)
              exact Fin.lt_def.mpr (by change i.1 < p.1; change i.1 < p.1 + 1 at hltv; omega)
            · rw [Equiv.swap_apply_of_ne_of_ne b1 b2]; exact hij
    have hsw_a : ∀ i, a (sw i) = a i := fun i => by
      by_cases c1 : i = p1
      · rw [c1, Equiv.swap_apply_left]; exact heq.symm
      · by_cases c2 : i = p2
        · rw [c2, Equiv.swap_apply_right]; exact heq
        · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
    refine Finset.sum_involution (fun ij _ => (sw ij.1, sw ij.2))
      (fun ⟨i, j⟩ hij => ?_) (fun ⟨i, j⟩ hij _ heq' => ?_) (fun ⟨i, j⟩ hij => ?_)
      (fun ⟨i, j⟩ _ => Prod.ext (Equiv.swap_apply_self _ _ _) (Equiv.swap_apply_self _ _ _))
    · have he := (Finset.mem_filter.mp hij).1
      have hor := (Finset.mem_filter.mp hij).2
      have hlt : i < j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
      have hne_p : (i, j) ≠ (p1, p2) := Finset.ne_of_mem_erase he
      have hlt' : sw i < sw j := hsw_lt hlt hne_p
      dsimp only [Gf]; rw [dif_pos hlt, dif_pos hlt']
      have hib : insertBracket (sw i) (sw j) hlt' a = insertBracket i j hlt a := by
        funext s; refine Fin.cases
          (by change ⁅a (sw i), a (sw j)⁆ = ⁅a i, a j⁆; rw [hsw_a, hsw_a]) (fun r => ?_) s
        change remTwo (sw i) (sw j) hlt' a r = remTwo i j hlt a r
        rw [remTwo_apply, remTwo_apply]
        have hltv : i.1 < j.1 := hlt
        rcases hor with ei | ei | ej | ej
        · subst ei; have hj2 : j ≠ p2 := fun e => hne_p (Prod.ext rfl e)
          have : j.1 ≠ p.1 + 1 := fun e => hj2 (Fin.ext e)
          have : p.1 + 1 < j.1 := by change p.1 < j.1 at hltv; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt).symm hj2]
          dsimp only [p1, p2, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | omega |
            exact (congrArg a (Fin.ext (by change r.1 = p.1; omega))).trans
              (heq.trans (congrArg a (Fin.ext (by change p.1 + 1 = r.1 + 1; omega))))
        · subst ei; have : p.1 + 1 < j.1 := hltv
          have hj1 : j ≠ p1 := Fin.ne_of_val_ne (by change j.1 ≠ p.1; omega)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 (ne_of_lt hlt).symm]
          dsimp only [p1, p2, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | omega |
            exact (congrArg a (Fin.ext (by change r.1 + 1 = p.1 + 1; omega))).trans
              (heq.symm.trans (congrArg a (Fin.ext (by change p.1 = r.1; omega))))
        · subst ej; have : i.1 < p.1 := hltv
          have hi2 : i ≠ p2 := Fin.ne_of_val_ne (by change i.1 ≠ p.1 + 1; omega)
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt) hi2, Equiv.swap_apply_left]
          dsimp only [p1, p2, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | omega |
            exact (congrArg a (Fin.ext (by change r.1 + 1 = p.1; omega))).trans
              (heq.trans (congrArg a (Fin.ext (by change p.1 + 1 = r.1 + 2; omega))))
        · subst ej; have hi1 : i ≠ p1 := fun e => hne_p (Prod.ext e rfl)
          have : i.1 ≠ p.1 := fun e => hi1 (Fin.ext e)
          have : i.1 < p.1 := by change i.1 < p.1 + 1 at hltv; omega
          rw [Equiv.swap_apply_of_ne_of_ne hi1 (ne_of_lt hlt), Equiv.swap_apply_right]
          dsimp only [p1, p2, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | omega |
            exact (congrArg a (Fin.ext (by change r.1 + 2 = p.1 + 1; omega))).trans
              (heq.symm.trans (congrArg a (Fin.ext (by change p.1 = r.1 + 1; omega))))
      have hparity : ((sw i).1 + (sw j).1 + (i.1 + j.1)) % 2 = 1 := by
        have hltv : i.1 < j.1 := hlt
        rcases hor with ei | ei | ej | ej
        · subst ei; have hj2 : j ≠ p2 := fun e => hne_p (Prod.ext rfl e)
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt).symm hj2]
          change (p.1 + 1 + j.1 + (p.1 + j.1)) % 2 = 1; omega
        · subst ei; have hj1 : j ≠ p1 := Fin.ne_of_val_ne (by
            change j.1 ≠ p.1; change p.1 + 1 < j.1 at hltv; omega)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 (ne_of_lt hlt).symm]
          change (p.1 + j.1 + (p.1 + 1 + j.1)) % 2 = 1; omega
        · subst ej; have hi2 : i ≠ p2 := Fin.ne_of_val_ne (by
            change i.1 ≠ p.1 + 1; change i.1 < p.1 at hltv; omega)
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt) hi2, Equiv.swap_apply_left]
          change (i.1 + (p.1 + 1) + (i.1 + p.1)) % 2 = 1; omega
        · subst ej; have hi1 : i ≠ p1 := fun e => hne_p (Prod.ext e rfl)
          rw [Equiv.swap_apply_of_ne_of_ne hi1 (ne_of_lt hlt), Equiv.swap_apply_right]
          change (i.1 + p.1 + (i.1 + (p.1 + 1))) % 2 = 1; omega
      rw [hib, neg_one_pow_eq_neg hparity, neg_smul, add_neg_cancel]
    · rcases (Finset.mem_filter.mp hij).2 with rfl | rfl | rfl | rfl
      · rw [Equiv.swap_apply_left] at heq'; exact hne12 (Prod.mk.inj heq').1.symm
      · rw [Equiv.swap_apply_right] at heq'; exact hne12 (Prod.mk.inj heq').1
      · rw [Equiv.swap_apply_left] at heq'; exact hne12 (Prod.mk.inj heq').2.symm
      · rw [Equiv.swap_apply_right] at heq'; exact hne12 (Prod.mk.inj heq').2
    · have he := (Finset.mem_filter.mp hij).1
      have hor := (Finset.mem_filter.mp hij).2
      have hlt : i < j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
      have hne_p : (i, j) ≠ (p1, p2) := Finset.ne_of_mem_erase he
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_lt hlt hne_p⟩⟩, ?_⟩
      · rcases Prod.mk.inj h with ⟨h1', h2'⟩
        have e1 : i = p2 := by have := congrArg sw h1'; simpa [sw] using this
        have e2 : j = p1 := by have := congrArg sw h2'; simpa [sw] using this
        rw [e1, e2] at hlt; exact absurd hlt (not_lt.mpr (le_of_lt Fin.castSucc_lt_succ))
      · rcases hor with e | e | e | e <;> rw [e] <;> simp [sw]
  rw [h1, h2, add_zero]

def ceDiffLin {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M) :
    (p : ℕ) → AlternatingMap K G M (Fin p) →ₗ[K] AlternatingMap K G M (Fin (p + 1))
  | 0 =>
      { toFun := fun φ =>
          { toFun := ceDiffEval (fun x m => act x m) 0 φ
            map_update_add' := fun _ i _ _ => by cases Fin.eq_zero i; simp [ceDiffEval]
            map_update_smul' := fun _ i _ _ => by cases Fin.eq_zero i; simp [ceDiffEval]
            map_eq_zero_of_eq' := fun _ i j _ h =>
              absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h }
        map_add' := fun _ _ => by ext a; simp [ceDiffEval]
        map_smul' := fun _ _ => by ext a; simp [ceDiffEval] }
  | k + 1 =>
      { toFun := fun φ => mkAltOfAdj
          { toFun := ceDiffEval (fun x m => act x m) (k + 1) φ
            map_update_add' := fun a t u v => by
              classical
              have h1 : ∀ i : Fin (k + 2),
                  act (Function.update a t (u + v) i) (φ (i.removeNth (Function.update a t (u + v)))) =
                    act (Function.update a t u i) (φ (i.removeNth (Function.update a t u))) +
                      act (Function.update a t v i) (φ (i.removeNth (Function.update a t v))) :=
                fun i => by
                  by_cases hit : i = t
                  · subst hit
                    have hr : ∀ w, i.removeNth (Function.update a i w) = i.removeNth a := fun _ =>
                      funext fun r => upd_ne a _ (Fin.succAbove_ne i r)
                    simp [hr]
                  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hit)
                    have hru : ∀ w, i.removeNth (Function.update a t w) =
                        Function.update (i.removeNth a) r w := fun w => funext fun s => by
                      by_cases hs : s = r
                      · subst hs; change Function.update a t w (i.succAbove s) = _
                        rw [hr, upd_self, upd_self]
                      · change Function.update a t w (i.succAbove s) = _
                        rw [upd_ne a w (fun e => hs (Fin.succAbove_right_injective (e.trans hr.symm))),
                          upd_ne _ _ hs]; rfl
                    simp [hit, hru, φ.map_update_add]
              have h2 : ∀ (i j : Fin (k + 2)) (hij : i < j),
                  φ (insertBracket i j hij (Function.update a t (u + v))) =
                    φ (insertBracket i j hij (Function.update a t u)) +
                      φ (insertBracket i j hij (Function.update a t v)) := fun i j hij => by
                have hlt : i.1 < j.1 := hij
                by_cases hti : t = i
                · subst hti
                  have hr : ∀ w, remTwo t j hij (Function.update a t w) = remTwo t j hij a :=
                    fun w => funext fun r => by
                      rw [remTwo_apply, remTwo_apply]
                      split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
                  change φ (Fin.cons _ (remTwo t j hij _)) =
                    φ (Fin.cons _ (remTwo t j hij _)) + φ (Fin.cons _ (remTwo t j hij _))
                  simp only [hr, Function.update_self, Function.update_of_ne (ne_of_lt hij).symm, add_lie]
                  let d1 := Classical.decEq (Fin (k + 1))
                  exact (congrArg φ (@cons_update_zero G k d1 0 (⁅u, a j⁆ + ⁅v, a j⁆) _)).trans
                    ((φ.map_update_add _ 0 _ _).trans (congrArg₂ (· + ·)
                      (congrArg φ (@cons_update_zero G k d1 0 ⁅u, a j⁆ _).symm)
                      (congrArg φ (@cons_update_zero G k d1 0 ⁅v, a j⁆ _).symm)))
                · by_cases htj : t = j
                  · subst htj
                    have hr : ∀ w, remTwo i t hij (Function.update a t w) = remTwo i t hij a :=
                      fun w => funext fun r => by
                        rw [remTwo_apply, remTwo_apply]
                        split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
                    change φ (Fin.cons _ (remTwo i t hij _)) =
                      φ (Fin.cons _ (remTwo i t hij _)) + φ (Fin.cons _ (remTwo i t hij _))
                    simp only [hr, Function.update_self, Function.update_of_ne (ne_of_lt hij), lie_add]
                    let d1 := Classical.decEq (Fin (k + 1))
                    exact (congrArg φ (@cons_update_zero G k d1 0 (⁅a i, u⁆ + ⁅a i, v⁆) _)).trans
                      ((φ.map_update_add _ 0 _ _).trans (congrArg₂ (· + ·)
                        (congrArg φ (@cons_update_zero G k d1 0 ⁅a i, u⁆ _).symm)
                        (congrArg φ (@cons_update_zero G k d1 0 ⁅a i, v⁆ _).symm)))
                  · obtain ⟨r₀, hr₀⟩ := @remTwo_update_other_unif G k _ (Classical.decEq _) i j t hij hti htj a
                    have huw : ∀ w, insertBracket i j hij (Function.update a t w) =
                        Function.update (insertBracket i j hij a) r₀.succ w := fun w => by
                      change @Fin.cons k (fun _ => G) ⁅Function.update a t w i, Function.update a t w j⁆
                        (remTwo i j hij (Function.update a t w)) = _
                      rw [Function.update_of_ne (Ne.symm hti), Function.update_of_ne (Ne.symm htj), hr₀ w]
                      exact @cons_update_succ G k _ (Classical.decEq _) ⁅a i, a j⁆ w (remTwo i j hij a) r₀
                    rw [huw (u + v), huw u, huw v, φ.map_update_add]
              simp only [ceDiffEval, h1, h2, smul_add, Finset.sum_add_distrib]; abel
            map_update_smul' := fun a t c u => by
              classical
              have h1 : ∀ i : Fin (k + 2),
                  act (Function.update a t (c • u) i) (φ (i.removeNth (Function.update a t (c • u)))) =
                    c • act (Function.update a t u i) (φ (i.removeNth (Function.update a t u))) :=
                fun i => by
                  by_cases hit : i = t
                  · subst hit
                    have hr : ∀ w, i.removeNth (Function.update a i w) = i.removeNth a := fun _ =>
                      funext fun r => upd_ne a _ (Fin.succAbove_ne i r)
                    simp [hr]
                  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hit)
                    have hru : ∀ w, i.removeNth (Function.update a t w) =
                        Function.update (i.removeNth a) r w := fun w => funext fun s => by
                      by_cases hs : s = r
                      · subst hs; change Function.update a t w (i.succAbove s) = _
                        rw [hr, upd_self, upd_self]
                      · change Function.update a t w (i.succAbove s) = _
                        rw [upd_ne a w (fun e => hs (Fin.succAbove_right_injective (e.trans hr.symm))),
                          upd_ne _ _ hs]; rfl
                    simp [hit, hru, φ.map_update_smul]
              have h2 : ∀ (i j : Fin (k + 2)) (hij : i < j),
                  φ (insertBracket i j hij (Function.update a t (c • u))) =
                    c • φ (insertBracket i j hij (Function.update a t u)) := fun i j hij => by
                have hlt : i.1 < j.1 := hij
                by_cases hti : t = i
                · subst hti
                  have hr : ∀ w, remTwo t j hij (Function.update a t w) = remTwo t j hij a :=
                    fun w => funext fun r => by
                      rw [remTwo_apply, remTwo_apply]
                      split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
                  change φ (Fin.cons _ (remTwo t j hij _)) = c • φ (Fin.cons _ (remTwo t j hij _))
                  simp only [hr, Function.update_self, Function.update_of_ne (ne_of_lt hij).symm, smul_lie]
                  let d1 := Classical.decEq (Fin (k + 1))
                  exact (congrArg φ (@cons_update_zero G k d1 0 (c • ⁅u, a j⁆) _)).trans
                    ((φ.map_update_smul _ 0 _ _).trans
                      (congrArg (c • ·) (congrArg φ (@cons_update_zero G k d1 0 ⁅u, a j⁆ _).symm)))
                · by_cases htj : t = j
                  · subst htj
                    have hr : ∀ w, remTwo i t hij (Function.update a t w) = remTwo i t hij a :=
                      fun w => funext fun r => by
                        rw [remTwo_apply, remTwo_apply]
                        split_ifs <;> exact upd_ne a w (Fin.ne_of_val_ne (by dsimp; omega))
                    change φ (Fin.cons _ (remTwo i t hij _)) = c • φ (Fin.cons _ (remTwo i t hij _))
                    simp only [hr, Function.update_self, Function.update_of_ne (ne_of_lt hij), lie_smul]
                    let d1 := Classical.decEq (Fin (k + 1))
                    exact (congrArg φ (@cons_update_zero G k d1 0 (c • ⁅a i, u⁆) _)).trans
                      ((φ.map_update_smul _ 0 _ _).trans
                        (congrArg (c • ·) (congrArg φ (@cons_update_zero G k d1 0 ⁅a i, u⁆ _).symm)))
                  · obtain ⟨r₀, hr₀⟩ := @remTwo_update_other_unif G k _ (Classical.decEq _) i j t hij hti htj a
                    have huw : ∀ w, insertBracket i j hij (Function.update a t w) =
                        Function.update (insertBracket i j hij a) r₀.succ w := fun w => by
                      change @Fin.cons k (fun _ => G) ⁅Function.update a t w i, Function.update a t w j⁆
                        (remTwo i j hij (Function.update a t w)) = _
                      rw [Function.update_of_ne (Ne.symm hti), Function.update_of_ne (Ne.symm htj), hr₀ w]
                      exact @cons_update_succ G k _ (Classical.decEq _) ⁅a i, a j⁆ w (remTwo i j hij a) r₀
                    rw [huw (c • u), huw u, φ.map_update_smul]
              simp only [ceDiffEval, h1, h2, smul_comm (_ : ℤ) c, ← Finset.smul_sum, smul_add] }
          (ceDiffEval_adj_zero act k φ)
        map_add' := fun φ₁ φ₂ => by
          ext a; change ceDiffEval (fun x m => act x m) (k + 1) (fun b => φ₁ b + φ₂ b) a =
            ceDiffEval (fun x m => act x m) (k + 1) φ₁ a + ceDiffEval (fun x m => act x m) (k + 1) φ₂ a
          simp only [ceDiffEval, map_add, smul_add,
            Finset.sum_add_distrib]; abel
        map_smul' := fun c φ => by
          ext a; change ceDiffEval (fun x m => act x m) (k + 1) (fun b => c • φ b) a =
            c • ceDiffEval (fun x m => act x m) (k + 1) φ a
          simp only [ceDiffEval, map_smul, smul_comm (_ : ℤ) c,
            ← Finset.smul_sum, smul_add] }

end CEDiff

section TotalComplex

def ceInt {K G M : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] {p : ℕ} (z : G) (φ : AlternatingMap K G M (Fin (p + 1))) :
    AlternatingMap K G M (Fin p) where
  toFun a := φ (Fin.cons z a)
  map_update_add' a i u v := by
    classical
    have hc : ∀ w, @Fin.cons p (fun _ => G) z (Function.update a i w) =
        Function.update (@Fin.cons p (fun _ => G) z a) i.succ w := fun w => cons_update_succ z w a i
    exact (congrArg φ (hc (u + v))).trans ((φ.map_update_add _ i.succ u v).trans
      (congrArg₂ (· + ·) (congrArg φ (hc u).symm) (congrArg φ (hc v).symm)))
  map_update_smul' a i r u := by
    classical
    have hc : ∀ w, @Fin.cons p (fun _ => G) z (Function.update a i w) =
        Function.update (@Fin.cons p (fun _ => G) z a) i.succ w := fun w => cons_update_succ z w a i
    exact (congrArg φ (hc (r • u))).trans ((φ.map_update_smul _ i.succ r u).trans
      (congrArg (r • ·) (congrArg φ (hc u).symm)))
  map_eq_zero_of_eq' a i j hij hne :=
    φ.map_eq_zero_of_eq _ (by simpa using hij) (Fin.succ_inj.not.mpr hne)

lemma alt_comp_swap {K G M ι : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] [Fintype ι] [DecidableEq ι]
    (φ : AlternatingMap K G M ι) (b : ι → G) (i j : ι) (h : i ≠ j) :
    φ (b ∘ Equiv.swap i j) = -φ b := by
  rw [φ.map_perm, Equiv.Perm.sign_swap h, Units.neg_smul, one_smul]

def ceLie {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M) {p : ℕ} (z : G)
    (φ : AlternatingMap K G M (Fin p)) : AlternatingMap K G M (Fin p) where
  toFun a := act z (φ a) - ∑ i : Fin p, φ (Function.update a i ⁅z, a i⁆)
  map_update_add' {dec} a k u v := by
    cases Subsingleton.elim dec (instDecidableEqFin p)
    simp only [φ.map_update_add, map_add]
    have hs : (∑ i : Fin p, φ (Function.update (Function.update a k (u + v)) i
          ⁅z, Function.update a k (u + v) i⁆)) =
        (∑ i : Fin p, φ (Function.update (Function.update a k u) i
          ⁅z, Function.update a k u i⁆)) +
        (∑ i : Fin p, φ (Function.update (Function.update a k v) i
          ⁅z, Function.update a k v i⁆)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik; simp [lie_add, φ.map_update_add]
      · rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
          Function.update_comm (Ne.symm hik), Function.update_comm (Ne.symm hik),
          Function.update_comm (Ne.symm hik), φ.map_update_add]
    exact (by
      convert (show ∀ A B C D : M, A + B - (C + D) = A - C + (B - D) from fun _ _ _ _ => by abel)
        (act z (φ (Function.update a k u))) (act z (φ (Function.update a k v))) _ _ using 2
      exact hs)
  map_update_smul' {dec} a k r u := by
    cases Subsingleton.elim dec (instDecidableEqFin p)
    simp only [φ.map_update_smul, map_smul, smul_sub, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self, lie_smul, Function.update_idem, φ.map_update_smul]
    · have hc1 : Function.update (Function.update a k (r • u)) i
          ⁅z, Function.update a k (r • u) i⁆ =
          Function.update (Function.update a i ⁅z, a i⁆) k (r • u) := by
        rw [Function.update_of_ne hik, Function.update_comm (Ne.symm hik)]
      have hc2 : Function.update (Function.update a k u) i ⁅z, Function.update a k u i⁆ =
          Function.update (Function.update a i ⁅z, a i⁆) k u := by
        rw [Function.update_of_ne hik, Function.update_comm (Ne.symm hik)]
      rw [hc1, hc2, φ.map_update_smul]
  map_eq_zero_of_eq' a u v huv hne := by
    rw [φ.map_eq_zero_of_eq a huv hne, map_zero, zero_sub, neg_eq_zero]
    have hother : ∀ i : Fin p, i ≠ u → i ≠ v → φ (Function.update a i ⁅z, a i⁆) = 0 :=
      fun i hiu hiv => φ.map_eq_zero_of_eq _
        (by rw [Function.update_of_ne hiu.symm, Function.update_of_ne hiv.symm, huv]) hne
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin p))) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2), Finset.sum_pair hne]
    have hsw : Function.update a v ⁅z, a v⁆ = Function.update a u ⁅z, a u⁆ ∘ Equiv.swap u v := by
      funext s; dsimp only [Function.comp_apply]
      by_cases hsu : s = u
      · subst hsu; rw [Equiv.swap_apply_left, Function.update_of_ne hne, Function.update_of_ne hne.symm, huv]
      · by_cases hsv : s = v
        · subst hsv; rw [Equiv.swap_apply_right, Function.update_self, Function.update_self, huv]
        · rw [Equiv.swap_apply_of_ne_of_ne hsu hsv, Function.update_of_ne hsv,
            Function.update_of_ne hsu]
    rw [hsw, alt_comp_swap φ _ u v hne, add_neg_cancel]

lemma alt_cons_removeNth {K G M : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] {p : ℕ} (φ : AlternatingMap K G M (Fin (p + 1)))
    (j : Fin (p + 1)) (w : G) (a : Fin (p + 1) → G) :
    φ (Fin.cons w (j.removeNth a)) = ((-1 : ℤ) ^ j.1) • φ (Function.update a j w) := by
  induction p with
  | zero =>
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1; funext s; have hs : s = 0 := Fin.eq_zero s; subst hs; simp
  | succ p ih =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, pow_zero, one_smul]
        congr 1; funext s; exact Fin.cases (upd_self a 0 w).symm (fun r => (upd_ne a w (Fin.succ_ne_zero r)).symm) s
      · let b : Fin (p + 2) → G := Fin.cons (a 0) (Fin.cons w (j'.removeNth (Fin.tail a)))
        have h1 : (@Fin.cons (p + 1) (fun _ => G) w (j'.succ.removeNth a)) =
            b ∘ Equiv.swap 0 1 := funext fun s => by
          rcases s with ⟨_ | _ | m, hm⟩
          · change w = b (Equiv.swap 0 1 0); rw [Equiv.swap_apply_left]; rfl
          · change a (j'.succ.succAbove 0) = b (Equiv.swap 0 1 1)
            rw [Equiv.swap_apply_right, Fin.succ_succAbove_zero]; rfl
          · have hsw : Equiv.swap (0 : Fin (p + 2)) 1 ⟨m + 2, hm⟩ = ⟨m + 2, hm⟩ :=
              Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
            change a (j'.succ.succAbove (⟨m, by omega⟩ : Fin p).succ) =
              b (Equiv.swap 0 1 ⟨m + 2, hm⟩)
            rw [hsw, Fin.succ_succAbove_succ]; rfl
        rw [show φ (Fin.cons w (j'.succ.removeNth a)) = -φ b from
          (congrArg φ h1).trans (alt_comp_swap φ b 0 1 (Fin.ne_of_val_ne (by simp)))]
        have h2 := ih (ceInt (a 0) φ) j' (Fin.tail a)
        change φ (Fin.cons (a 0) (Fin.cons w (j'.removeNth (Fin.tail a)))) =
          ((-1 : ℤ) ^ j'.1) • φ (Fin.cons (a 0) (Function.update (Fin.tail a) j' w)) at h2
        have h3 : Fin.cons (a 0) (Function.update (Fin.tail a) j' w) =
            Function.update a j'.succ w := funext fun s =>
          Fin.cases (Function.update_of_ne (Fin.succ_ne_zero j').symm _ _).symm (fun r => by
            by_cases hr : r = j'
            · subst hr; simp
            · simp [Fin.tail, hr, Fin.succ_inj.not.mpr hr]) s
        rw [h2, h3, Fin.val_succ, neg_one_pow_succ, neg_smul]

lemma ceInt_ceDiff_zero {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M) (z : G)
    (φ : AlternatingMap K G M (Fin 0)) :
    ceInt z (ceDiffLin act 0 φ) = ceLie act z φ := by
  ext a
  have ha : a = Fin.elim0 := funext fun i => Fin.elim0 i
  subst ha
  change act z (φ Fin.elim0) = act z (φ Fin.elim0) - ∑ i : Fin 0, _
  simp

lemma ceInt_ceDiff_succ {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M) (p : ℕ) (z : G)
    (φ : AlternatingMap K G M (Fin (p + 1))) :
    ceInt z (ceDiffLin act (p + 1) φ) + ceDiffLin act p (ceInt z φ) = ceLie act z φ := by
  classical
  ext a
  have hde : ∀ (m : ℕ) (ψ : AlternatingMap K G M (Fin m)) (b : Fin (m + 1) → G),
      ceDiffLin act m ψ b = ceDiffEval (fun x y => act x y) m ψ b := fun m ψ b => by
    cases m <;> rfl
  change ceDiffLin act (p + 1) φ (Fin.cons z a) + ceDiffLin act p (ceInt z φ) a =
    act z (φ a) - ∑ j : Fin (p + 1), φ (Function.update a j ⁅z, a j⁆)
  rw [hde, hde]
  cases p with
  | zero =>
      simp only [ceDiffEval]
      have hact : (∑ i : Fin 2, ((-1 : ℤ) ^ i.1) •
          act (@Fin.cons 1 (fun _ => G) z a i) (φ (i.removeNth (@Fin.cons 1 (fun _ => G) z a)))) =
          act z (φ a) - act (a 0) (φ (Fin.cons z Fin.elim0)) := by
        rw [Fin.sum_univ_two]
        have hr0 : (0 : Fin 2).removeNth (@Fin.cons 1 (fun _ => G) z a) = a :=
          funext fun s => by cases Fin.eq_zero s; rfl
        have hr1 : (1 : Fin 2).removeNth (@Fin.cons 1 (fun _ => G) z a) = Fin.cons z Fin.elim0 :=
          funext fun s => by cases Fin.eq_zero s; rfl
        simp [hr0, hr1, sub_eq_add_neg]
      have hbr : (∑ i : Fin 2, ∑ j : {j : Fin 2 // i < j},
          ((-1 : ℤ) ^ (i.1 + j.1.1)) • φ (insertBracket i j.1 j.2 (Fin.cons z a))) =
          -φ (Function.update a 0 ⁅z, a 0⁆) := by
        rw [Fin.sum_univ_two]
        have he1 : IsEmpty {j : Fin 2 // (1 : Fin 2) < j} := ⟨fun ⟨j, hj⟩ => by omega⟩
        have h0 : (∑ j : {j : Fin 2 // (0 : Fin 2) < j},
            ((-1 : ℤ) ^ (0 + j.1.1)) • φ (insertBracket 0 j.1 j.2 (Fin.cons z a))) =
            -φ (Function.update a 0 ⁅z, a 0⁆) := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩
            (fun ⟨j, hj⟩ _ hne => absurd (Subtype.ext (show j = 1 by omega)) hne)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [zero_add, Fin.val_one, pow_one, neg_one_smul, neg_inj]
          congr 1; funext s; cases Fin.eq_zero s; rfl
        simp only [Fin.val_zero, h0, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [hact, hbr, Fin.sum_univ_one]
      change act z (φ a) - act (a 0) (φ (Fin.cons z Fin.elim0)) + -φ (Function.update a 0 ⁅z, a 0⁆) +
        act (a 0) (φ (Fin.cons z Fin.elim0)) = _
      abel
  | succ k =>
      simp only [ceDiffEval]
      have hact : (∑ i : Fin (k + 3), ((-1 : ℤ) ^ i.1) •
          act (@Fin.cons (k + 2) (fun _ => G) z a i) (φ (i.removeNth (@Fin.cons (k + 2) (fun _ => G) z a)))) =
          act z (φ a) - ∑ j : Fin (k + 2),
            ((-1 : ℤ) ^ j.1) • act (a j) ((ceInt z φ) (j.removeNth a)) := by
        rw [Fin.sum_univ_succ]
        have hr0 : (0 : Fin (k + 3)).removeNth (@Fin.cons (k + 2) (fun _ => G) z a) = a :=
          funext fun _ => rfl
        have hrs : ∀ j : Fin (k + 2),
            j.succ.removeNth (@Fin.cons (k + 2) (fun _ => G) z a) =
              @Fin.cons (k + 1) (fun _ => G) z (j.removeNth a) := fun j => funext fun s =>
          Fin.cases rfl (fun _ => by simp [Fin.removeNth, Fin.succ_succAbove_succ]) s
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, hr0, Fin.val_succ,
          neg_one_pow_succ, neg_smul, Finset.sum_neg_distrib, Fin.cons_succ, hrs, ← sub_eq_add_neg]
        rfl
      have hbr : (∑ i : Fin (k + 3), ∑ j : {j : Fin (k + 3) // i < j},
          ((-1 : ℤ) ^ (i.1 + j.1.1)) • φ (insertBracket i j.1 j.2 (Fin.cons z a))) =
          -(∑ j : Fin (k + 2), φ (Function.update a j ⁅z, a j⁆)) -
            ∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
              ((-1 : ℤ) ^ (i.1 + j.1.1)) • (ceInt z φ) (insertBracket i j.1 j.2 a) := by
        rw [Fin.sum_univ_succ, sub_eq_add_neg]; congr 1
        ·
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun (j : {j : Fin (k + 3) // 0 < j}) _ =>
              (⟨j.1.1 - 1, by omega⟩ : Fin (k + 2)))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Subtype.ext (Fin.ext (by
              have h0 := congrArg Fin.val h; have h1 := Fin.lt_def.mp j₁.2; have h2 := Fin.lt_def.mp j₂.2; dsimp at h0 h1 h2; omega)))
            (fun l _ => ⟨⟨l.succ, Fin.succ_pos l⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
            (fun ⟨⟨j0, hj0⟩, hj⟩ _ => ?_)
          rcases j0 with _ | l0
          · exact absurd hj (lt_irrefl _)
          let l : Fin (k + 2) := ⟨l0, Nat.lt_of_succ_lt_succ hj0⟩
          change ((-1 : ℤ) ^ ((0 : Fin (k + 3)).1 + l.succ.1)) •
            φ (insertBracket 0 l.succ hj (Fin.cons z a)) = _
          have hib : insertBracket 0 l.succ hj (Fin.cons z a) =
              Fin.cons ⁅z, a l⁆ (l.removeNth a) := by
            funext s; refine Fin.cases rfl (fun r => ?_) s
            change remTwo 0 l.succ hj (Fin.cons z a) r = l.removeNth a r
            simp only [remTwo_apply, removeNth_apply_val, Fin.val_zero, Fin.val_succ,
              Nat.not_lt_zero, ↓reduceIte, Nat.add_lt_add_iff_right]
            split_ifs <;> rfl
          rw [hib, alt_cons_removeNth φ l ⁅z, a l⁆ a, smul_smul, ← neg_one_pow_add,
            Fin.val_zero, zero_add, Fin.val_succ]
          have hs : (-1 : ℤ) ^ (l.1 + 1 + l.1) = -1 := by
            simp [neg_one_pow_eq_neg (a := l.1 + 1 + l.1) (b := 0) (by omega)]
          rw [hs, neg_one_smul]; rfl
        ·
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij
            (fun (j : {j : Fin (k + 3) // i'.succ < j}) _ =>
              (⟨⟨j.1.1 - 1, by omega⟩, by
                rw [Fin.lt_def]; have := Fin.lt_def.mp j.2; simp at this ⊢; omega⟩ :
                {j' : Fin (k + 2) // i' < j'}))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Subtype.ext (Fin.ext (by
              have := congrArg (fun x => x.1.1) h
              have h1 := Fin.lt_def.mp j₁.2; have h2 := Fin.lt_def.mp j₂.2
              simp at this h1 h2; omega)))
            (fun j' _ => ⟨⟨j'.1.succ, Fin.succ_lt_succ_iff.mpr j'.2⟩, Finset.mem_univ _,
              Subtype.ext (Fin.ext (by simp))⟩)
            (fun ⟨⟨j0, hj0⟩, hj⟩ _ => ?_)
          rcases j0 with _ | j0'
          · exact absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _)
          let j' : Fin (k + 2) := ⟨j0', Nat.lt_of_succ_lt_succ hj0⟩
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hj
          change ((-1 : ℤ) ^ (i'.succ.1 + j'.succ.1)) •
            φ (insertBracket i'.succ j'.succ hj (Fin.cons z a)) = _
          have hsw : insertBracket i'.succ j'.succ hj (Fin.cons z a) =
              Fin.cons z (insertBracket i' j' hij' a) ∘ Equiv.swap 0 1 := by
            funext s
            rcases s with ⟨_ | _ | n, hn⟩
            · change _ = (@Fin.cons (k + 1) (fun _ => G) z (insertBracket i' j' hij' a))
                  (Equiv.swap (0 : Fin (k + 2)) 1 0)
              rw [Equiv.swap_apply_left]; rfl
            · change _ = (@Fin.cons (k + 1) (fun _ => G) z (insertBracket i' j' hij' a))
                  (Equiv.swap (0 : Fin (k + 2)) 1 1)
              rw [Equiv.swap_apply_right]
              change remTwo i'.succ j'.succ hj (Fin.cons z a) 0 = z
              simp [remTwo_apply]
            · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
              change remTwo i'.succ j'.succ hj (Fin.cons z a) ⟨n + 1, by omega⟩ =
                remTwo i' j' hij' a ⟨n, by omega⟩
              simp only [remTwo_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
              split_ifs <;> rfl
          change ((-1 : ℤ) ^ (i'.succ.1 + j'.succ.1)) •
              φ (insertBracket i'.succ j'.succ hj (Fin.cons z a)) =
            -(((-1 : ℤ) ^ (i'.1 + j'.1)) • φ (Fin.cons z (insertBracket i' j' hij' a)))
          rw [hsw, alt_comp_swap φ _ 0 1 (Fin.ne_of_val_ne (by simp)),
            smul_neg, Fin.val_succ, Fin.val_succ,
            neg_one_pow_eq (a := i'.1 + 1 + (j'.1 + 1)) (b := i'.1 + j'.1) (by omega)]
      rw [hact, hbr]; abel

lemma ceDiff_ceLie {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M)
    (hlie : ∀ (x y : G) (m : M), act ⁅x, y⁆ m = act x (act y m) - act y (act x m))
    (p : ℕ) (z : G) (φ : AlternatingMap K G M (Fin p)) :
    ceDiffLin act p (ceLie act z φ) = ceLie act z (ceDiffLin act p φ) := by
  classical
  cases p with
  | zero =>
      ext a
      change act (a 0) (act z (φ Fin.elim0) - ∑ i : Fin 0, _) =
        act z (act (a 0) (φ Fin.elim0)) - ∑ i : Fin 1, act (Function.update a i ⁅z, a i⁆ 0) (φ Fin.elim0)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        Fin.sum_univ_one, Function.update_self, hlie z (a 0) (φ Fin.elim0)]
      abel
  | succ k =>
      ext a
      change ceDiffEval (fun x m => act x m) (k + 1) (ceLie act z φ) a =
        act z (ceDiffEval (fun x m => act x m) (k + 1) φ a) -
          ∑ t : Fin (k + 2), ceDiffEval (fun x m => act x m) (k + 1) φ
            (Function.update a t ⁅z, a t⁆)
      simp only [ceDiffEval, map_add, map_sum, map_zsmul, Finset.sum_add_distrib]
      have hact_part : (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            act (a i) (act z (φ (i.removeNth a)) -
              ∑ r : Fin (k + 1), φ (Function.update (i.removeNth a) r ⁅z, (i.removeNth a) r⁆))) =
          (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • act z (act (a i) (φ (i.removeNth a)))) -
            ∑ t : Fin (k + 2), ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
              act (Function.update a t ⁅z, a t⁆ i)
                (φ (i.removeNth (Function.update a t ⁅z, a t⁆))) := by
        rw [Finset.sum_comm (f := fun (t : Fin (k + 2)) (i : Fin (k + 2)) => _),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.smul_sum, ← smul_sub]; congr 1
        rw [Fin.sum_univ_succAbove _ i]
        have hsame : i.removeNth (Function.update a i ⁅z, a i⁆) = i.removeNth a :=
          funext fun r => by simp [Fin.removeNth, Fin.succAbove_ne]
        have hdiff : ∀ r : Fin (k + 1),
            i.removeNth (Function.update a (i.succAbove r) ⁅z, a (i.succAbove r)⁆) =
              Function.update (i.removeNth a) r ⁅z, (i.removeNth a) r⁆ := fun r =>
          funext fun s => by
            by_cases hs : s = r
            · subst hs; simp [Fin.removeNth]
            · simp [Fin.removeNth, hs, Fin.succAbove_right_injective.ne hs]
        simp only [Function.update_self, hsame, Function.update_of_ne (Fin.succAbove_ne i _).symm,
          hdiff, map_sub, map_sum, hlie z (a i)]
        abel
      have hbr_part : (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
            ((-1 : ℤ) ^ (i.1 + j.1.1)) •
              (act z (φ (insertBracket i j.1 j.2 a)) -
                ∑ s : Fin (k + 1), φ (Function.update (insertBracket i j.1 j.2 a) s
                  ⁅z, insertBracket i j.1 j.2 a s⁆))) =
          (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
            ((-1 : ℤ) ^ (i.1 + j.1.1)) • act z (φ (insertBracket i j.1 j.2 a))) -
          (∑ t : Fin (k + 2), ∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
            ((-1 : ℤ) ^ (i.1 + j.1.1)) •
              φ (insertBracket i j.1 j.2 (Function.update a t ⁅z, a t⁆))) := by
        rw [Finset.sum_comm (f := fun (t : Fin (k + 2)) (i : Fin (k + 2)) => _),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm (f := fun (t : Fin (k + 2)) (j : {j : Fin (k + 2) // i < j}) => _),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ⟨j, hij⟩ _ => ?_
        rw [← Finset.smul_sum, smul_sub]; congr 1
        let i' : Fin (k + 1) := ⟨i.1, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove _ i']
        have hji' : j.succAbove i' = i := Fin.succAbove_of_castSucc_lt _ _ hij
        rw [hji', ← add_assoc]
        congr 1; refine congrArg₂ ((· + ·) : M → M → M) ?_ ?_
        · have hj_ib : insertBracket i j hij (Function.update a j ⁅z, a j⁆) =
              Function.update (insertBracket i j hij a) 0 ⁅a i, ⁅z, a j⁆⁆ := by
            funext s; refine Fin.cases ?_ (fun r => ?_) s
            · simp [insertBracket, ne_of_lt hij]
            · simp [insertBracket, Fin.removeNth]
          have hi_ib : insertBracket i j hij (Function.update a i ⁅z, a i⁆) =
              Function.update (insertBracket i j hij a) 0 ⁅⁅z, a i⁆, a j⁆ := by
            funext s; refine Fin.cases ?_ (fun r => ?_) s
            · simp [insertBracket, (ne_of_lt hij).symm]
            · change Function.update a i _ (j.succAbove (i'.succAbove r)) = _
              rw [upd_ne _ _ (Fin.succ_ne_zero r), upd_ne a _ (by
                rw [← hji']; exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne i' r))]; rfl
          have h0 : insertBracket i j hij a 0 = ⁅a i, a j⁆ := rfl
          rw [h0, leibniz_lie z (a i) (a j), φ.map_update_add, ← hj_ib, ← hi_ib, add_comm]
        · refine Finset.sum_congr rfl fun r _ => ?_
          let t := j.succAbove (i'.succAbove r)
          have htj : t ≠ j := Fin.succAbove_ne j _
          have hti : t ≠ i := by
            rw [← hji']; exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne i' r)
          congr 1; funext s
          refine Fin.cases ?_ (fun r' => ?_) s
          · change Function.update (insertBracket i j hij a) r.succ _ 0 =
              ⁅Function.update a t ⁅z, a t⁆ i, Function.update a t ⁅z, a t⁆ j⁆
            rw [upd_ne _ _ (Fin.succ_ne_zero r).symm, upd_ne a _ hti.symm, upd_ne a _ htj.symm]; rfl
          · by_cases hrr : r' = r
            · subst hrr
              change Function.update (insertBracket i j hij a) r'.succ _ r'.succ =
                Function.update a t ⁅z, a t⁆ t
              rw [upd_self, upd_self]; rfl
            · have hne : j.succAbove (i'.succAbove r') ≠ t :=
                Fin.succAbove_right_injective.ne (Fin.succAbove_right_injective.ne hrr)
              change Function.update (insertBracket i j hij a) r.succ _ r'.succ =
                Function.update a t ⁅z, a t⁆ (j.succAbove (i'.succAbove r'))
              rw [upd_ne _ _ (Fin.succ_inj.not.mpr hrr), upd_ne a _ hne]; rfl
      change (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            act (a i) (act z (φ (i.removeNth a)) -
              ∑ r : Fin (k + 1), φ (Function.update (i.removeNth a) r ⁅z, (i.removeNth a) r⁆))) +
          (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
            ((-1 : ℤ) ^ (i.1 + j.1.1)) •
              (act z (φ (insertBracket i j.1 j.2 a)) -
                ∑ s : Fin (k + 1), φ (Function.update (insertBracket i j.1 j.2 a) s
                  ⁅z, insertBracket i j.1 j.2 a s⁆))) = _
      rw [hact_part, hbr_part]; abel

lemma ceDiff_comp_zero {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M)
    (hlie : ∀ (x y : G) (m : M), act ⁅x, y⁆ m = act x (act y m) - act y (act x m)) :
    ∀ (p : ℕ) (φ : AlternatingMap K G M (Fin p)),
      ceDiffLin act (p + 1) (ceDiffLin act p φ) = 0
  | 0, φ => by
      ext a
      have h1 : ceInt (a 0) (ceDiffLin act 1 (ceDiffLin act 0 φ)) =
          ceLie act (a 0) (ceDiffLin act 0 φ) - ceDiffLin act 0 (ceInt (a 0) (ceDiffLin act 0 φ)) :=
        eq_sub_of_add_eq (ceInt_ceDiff_succ act 0 (a 0) (ceDiffLin act 0 φ))
      rw [ceInt_ceDiff_zero, ceDiff_ceLie act hlie 0 (a 0) φ, sub_self] at h1
      have hcons : Fin.cons (a 0) (Fin.tail a) = a := Fin.cons_self_tail a
      rw [← hcons]; exact congrArg (fun ψ => ψ (Fin.tail a)) h1
  | p + 1, φ => by
      ext a
      have h1 : ceInt (a 0) (ceDiffLin act (p + 2) (ceDiffLin act (p + 1) φ)) =
          ceLie act (a 0) (ceDiffLin act (p + 1) φ) -
            ceDiffLin act (p + 1) (ceInt (a 0) (ceDiffLin act (p + 1) φ)) :=
        eq_sub_of_add_eq (ceInt_ceDiff_succ act (p + 1) (a 0) (ceDiffLin act (p + 1) φ))
      have h2 : ceInt (a 0) (ceDiffLin act (p + 1) φ) =
          ceLie act (a 0) φ - ceDiffLin act p (ceInt (a 0) φ) :=
        eq_sub_of_add_eq (ceInt_ceDiff_succ act p (a 0) φ)
      rw [h2, map_sub, ceDiff_ceLie act hlie (p + 1) (a 0) φ,
        ceDiff_comp_zero act hlie p (ceInt (a 0) φ), sub_zero, sub_self] at h1
      rw [← Fin.cons_self_tail a]
      exact congrArg (fun ψ => ψ (Fin.tail a)) h1

def hCast {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q₁ q₂ : ℕ} (h : q₁ = q₂) :
    HochschildCochain K N q₁ →ₗ[K] HochschildCochain K N q₂ :=
  h ▸ LinearMap.id

lemma hCast_apply {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q₁ q₂ : ℕ} (h : q₁ = q₂)
    (f : HochschildCochain K N q₁) (x : Fin q₂ → N) :
    hCast h f x = f (x ∘ Fin.cast h) := by
  subst h; rfl

lemma hCast_hCast {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q₁ q₂ q₃ : ℕ}
    (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (f : HochschildCochain K N q₁) :
    hCast h₂ (hCast h₁ f) = hCast (h₁.trans h₂) f := by
  subst h₁; subst h₂; rfl

lemma hCast_rfl {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (h : q = q) (f : HochschildCochain K N q) : hCast h f = f := rfl

lemma hCast_shMap {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q₁ q₂ : ℕ}
    (h : q₁ = q₂) (u : N) (f : HochschildCochain K N (q₁ + 1)) :
    hCast h (shMap u f) = shMap u (hCast (congrArg (· + 1) h) f) := by
  subst h; rfl

noncomputable def totalDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) : TotalCochain K L I (n + 1) :=
  fun
    | ⟨0, _⟩ =>
        (hochschildDiff n).compAlternatingMap (c ⟨0, Nat.zero_lt_succ n⟩)
    | ⟨p + 1, hp⟩ =>
        (hCast (Nat.succ_sub_succ n p).symm).compAlternatingMap
          (ceDiffLin (hochschildAct I (n - p)) p (c ⟨p, Nat.lt_of_succ_lt_succ hp⟩) +
            (if hpn : p < n then
              ((-1 : ℤ) ^ (p + 1)) • (((hCast (by omega : n - (p + 1) + 1 = n - p)).comp
                (hochschildDiff (n - (p + 1)))).compAlternatingMap
                  (c ⟨p + 1, Nat.succ_lt_succ hpn⟩))
            else 0))

lemma totalDiff_apply_zero {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) {h0 : 0 < n + 2} (c : TotalCochain K L I n) (a : Fin 0 → L) :
    totalDiff I n c ⟨0, h0⟩ a =
      hochschildDiff n (c ⟨0, Nat.zero_lt_succ n⟩ a) := rfl

lemma totalDiff_apply_mid {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n p : ℕ) (hp : p < n) {hp' : p + 1 < n + 2} (c : TotalCochain K L I n)
    (a : Fin (p + 1) → L) :
    totalDiff I n c ⟨p + 1, hp'⟩ a =
      hCast (Nat.succ_sub_succ n p).symm
        (ceDiffLin (hochschildAct I (n - p)) p (c ⟨p, by omega⟩) a +
          ((-1 : ℤ) ^ (p + 1)) •
            hCast (by omega : n - (p + 1) + 1 = n - p)
              (hochschildDiff (n - (p + 1)) (c ⟨p + 1, by omega⟩ a))) := by
  dsimp only [totalDiff]; rw [dif_pos hp]; rfl

lemma totalDiff_apply_top {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) {ht : n + 1 < n + 2} (c : TotalCochain K L I n) (a : Fin (n + 1) → L) :
    totalDiff I n c ⟨n + 1, ht⟩ a =
      hCast (Nat.succ_sub_succ n n).symm
        (ceDiffLin (hochschildAct I (n - n)) n (c ⟨n, Nat.lt_succ_self n⟩) a) := by
  dsimp only [totalDiff]; rw [dif_neg (lt_irrefl n), add_zero]; rfl

lemma isTotalCocycle_iff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) :
    IsTotalCocycle I n c ↔ ∀ p : Fin (n + 2), totalDiff I n c p = 0 := by
  have hce_pt : ∀ (p q : ℕ)
      (φ : AlternatingMap K L (HochschildCochain K (UniversalEnvelopingAlgebra K I) q) (Fin p))
      (a : Fin (p + 1) → L) (z : Fin q → UniversalEnvelopingAlgebra K I),
      ceDiffLin (hochschildAct I q) p φ a z =
        ceDiffEval (fun y g => hochschildActEval I y g) p (fun b w => φ b w) a z := by
    intro p q φ a z; cases p with
    | zero => rfl
    | succ k =>
        have hev_h : ∀ {α : Type} (s : Finset α)
            (F : α → HochschildCochain K (UniversalEnvelopingAlgebra K I) q),
            (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := fun s F => by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni]; exact congrArg (_ + ·) ih
        have hev_p : ∀ {α : Type} (s : Finset α)
            (F : α → (Fin q → UniversalEnvelopingAlgebra K I) → UniversalEnvelopingAlgebra K I),
            (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := fun s F => by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni]; exact congrArg (_ + ·) ih
        change (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • hochschildAct I q (a i) (φ (i.removeNth a))) z +
            (∑ i : Fin (k + 2), ∑ j : {j // i < j}, ((-1 : ℤ) ^ (i.1 + j.1.1)) •
              φ (insertBracket i j.1 j.2 a)) z =
          (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • hochschildActEval I (a i) (fun w => φ (i.removeNth a) w)) z +
            (∑ i : Fin (k + 2), ∑ j : {j // i < j}, ((-1 : ℤ) ^ (i.1 + j.1.1)) •
              (fun w => φ (insertBracket i j.1 j.2 a) w)) z
        rw [hev_h Finset.univ, hev_h Finset.univ, hev_p Finset.univ, hev_p Finset.univ]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
          (Finset.sum_congr rfl fun i _ => ?_)
        rw [hev_h Finset.univ, hev_p Finset.univ]; exact Finset.sum_congr rfl fun _ _ => rfl
  have htop_eq : ∀ a : Fin (n + 1) → L,
      ceDiffEval (fun y g => hochschildActEval I y g) n
        (fun b w => c ⟨n, Nat.lt_succ_self n⟩ b w) a (Fin.elim0 ∘ Fin.cast (Nat.sub_self n)) =
      ceDiffEval (fun y u => envelopingAct I y u) n (topComponentEval I n c) a := fun a => by
    have hact0 : ∀ (y : L) (g : (Fin (n - n) → UniversalEnvelopingAlgebra K I) → UniversalEnvelopingAlgebra K I),
        hochschildActEval I y g (Fin.elim0 ∘ Fin.cast (Nat.sub_self n)) =
          envelopingAct I y (g (Fin.elim0 ∘ Fin.cast (Nat.sub_self n))) := fun y g => by
      dsimp only [hochschildActEval]
      classical
      let z0 : Fin (n - n) → UniversalEnvelopingAlgebra K I := Fin.elim0 ∘ Fin.cast (Nat.sub_self n)
      have : (∑ i : Fin (n - n), g (Function.update z0 i (envelopingAct I y (z0 i)))) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 (Fin.cast (Nat.sub_self n) i)
      rw [this, sub_zero]
    cases n with
    | zero => exact hact0 (a 0) _
    | succ k =>
        have hev_s : ∀ {α : Type} (s : Finset α)
            (F : α → (Fin (k + 1 - (k + 1)) → UniversalEnvelopingAlgebra K I) → UniversalEnvelopingAlgebra K I),
            (∑ i ∈ s, F i) (Fin.elim0 ∘ Fin.cast (Nat.sub_self (k + 1))) =
              ∑ i ∈ s, F i (Fin.elim0 ∘ Fin.cast (Nat.sub_self (k + 1))) := fun s F => by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert _ _ hni ih => simp only [Finset.sum_insert hni, Pi.add_apply, ih]
        let z0 : Fin (k + 1 - (k + 1)) → UniversalEnvelopingAlgebra K I :=
          Fin.elim0 ∘ Fin.cast (Nat.sub_self (k + 1))
        change (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • hochschildActEval I (a i)
            (fun w => c ⟨k + 1, _⟩ (i.removeNth a) w)) z0 +
          (∑ i : Fin (k + 2), ∑ j : {j // i < j}, ((-1 : ℤ) ^ (i.1 + j.1.1)) •
            (fun w => c ⟨k + 1, _⟩ (insertBracket i j.1 j.2 a) w)) z0 =
          (∑ i, _) + (∑ i, ∑ j, _)
        rw [hev_s Finset.univ, hev_s Finset.univ]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℤ) ^ i.1) • ·) (hact0 (a i) _))
          (Finset.sum_congr rfl fun i _ => ?_)
        rw [hev_s Finset.univ]; exact Finset.sum_congr rfl fun _ _ => rfl
  constructor
  · rintro ⟨h0, hmid, htop⟩ ⟨p, hp⟩
    ext a x
    rcases p with _ | p
    · rw [totalDiff_apply_zero]; cases (show a = Fin.elim0 from funext fun i => Fin.elim0 i)
      exact h0 x
    · by_cases hpn : p < n
      · rw [totalDiff_apply_mid I n p hpn c a, hCast_apply]
        let x0 : Fin (n - p) → _ := x ∘ Fin.cast (Nat.succ_sub_succ n p).symm
        change (ceDiffLin (hochschildAct I (n - p)) p (c ⟨p, by omega⟩) a) x0 +
          ((-1 : ℤ) ^ (p + 1)) • (hCast (by omega : n - (p + 1) + 1 = n - p) _) x0 = 0
        rw [hCast_apply, hce_pt]; exact hmid p hpn a (x0 ∘ Fin.cast (by omega))
      · have hpe : p = n := by omega
        subst hpe
        rw [totalDiff_apply_top, hCast_apply, hce_pt]
        have hx0 : x ∘ Fin.cast (Nat.succ_sub_succ p p).symm =
            Fin.elim0 ∘ Fin.cast (Nat.sub_self p) :=
          funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self p) i)
        rw [hx0, htop_eq]; exact htop a
  · intro hall
    refine ⟨fun x => ?_, fun p hp a x => ?_, fun a => ?_⟩
    · have := congrArg (fun ψ => ψ Fin.elim0 x) (hall ⟨0, Nat.zero_lt_succ _⟩)
      rwa [totalDiff_apply_zero] at this
    · have h0 : totalDiff I n c ⟨p + 1, by omega⟩ a = 0 :=
        congrArg (fun ψ => ψ a) (hall ⟨p + 1, by omega⟩)
      rw [totalDiff_apply_mid I n p hp c a] at h0
      have h0' := congrArg (hCast (by omega : n + 1 - (p + 1) = n - (p + 1) + 1)) h0
      rw [hCast_hCast, map_zero, map_add, map_zsmul, hCast_hCast, hCast_rfl] at h0'
      have := congrArg (fun f : HochschildCochain K _ (n - (p + 1) + 1) => f x) h0'
      change (hCast _ _) x + ((-1 : ℤ) ^ (p + 1)) • (hochschildDiff _ _) x = 0 at this
      rw [hCast_apply, hce_pt] at this; exact this
    · have h0 : totalDiff I n c ⟨n + 1, Nat.lt_succ_self _⟩ a = 0 :=
        congrArg (fun ψ => ψ a) (hall ⟨n + 1, Nat.lt_succ_self _⟩)
      rw [totalDiff_apply_top] at h0
      have h0' := congrArg (hCast (Nat.succ_sub_succ n n)) h0
      rw [hCast_hCast, hCast_rfl, map_zero] at h0'
      have := congrArg (fun f : HochschildCochain K _ (n - n) =>
        f (Fin.elim0 ∘ Fin.cast (Nat.sub_self n))) h0'
      rw [hce_pt, htop_eq] at this; exact this

lemma ceDiff_hochschildDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (p q : ℕ)
    (φ : AlternatingMap K L (HochschildCochain K (UniversalEnvelopingAlgebra K I) q) (Fin p))
    (a : Fin (p + 1) → L) :
    ceDiffLin (hochschildAct I (q + 1)) p ((hochschildDiff q).compAlternatingMap φ) a =
      hochschildDiff q (ceDiffLin (hochschildAct I q) p φ a) := by
  cases p with
  | zero =>
      exact hochschildAct_comm_diff I q (a 0) (φ Fin.elim0)
  | succ k =>
      have hl : ceDiffLin (hochschildAct I (q + 1)) (k + 1) ((hochschildDiff q).compAlternatingMap φ) a =
          ceDiffEval (fun x m => hochschildAct I (q + 1) x m) (k + 1)
            (fun b => hochschildDiff q (φ b)) a := rfl
      have hr : ceDiffLin (hochschildAct I q) (k + 1) φ a =
          ceDiffEval (fun x m => hochschildAct I q x m) (k + 1) φ a := rfl
      rw [hl, hr]
      simp only [ceDiffEval, hochschildAct_comm_diff, map_add, map_sum, map_zsmul]

lemma ceDiff_hCast {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (φ : AlternatingMap K L (HochschildCochain K (UniversalEnvelopingAlgebra K I) q₁) (Fin p))
    (a : Fin (p + 1) → L) :
    ceDiffLin (hochschildAct I q₂) p ((hCast hq).compAlternatingMap φ) a =
      hCast hq (ceDiffLin (hochschildAct I q₁) p φ a) := by
  subst hq; rfl

lemma hochschildDiff_hCast {K N : Type} [CommRing K] [Ring N] [Algebra K N]
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) (f : HochschildCochain K N q₁) :
    hochschildDiff q₂ (hCast hq f) = hCast (congrArg (· + 1) hq) (hochschildDiff q₁ f) := by
  subst hq; rfl

lemma ceDiffLin_zero_apply {K G M : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] (act : G →ₗ[K] Module.End K M)
    (φ : AlternatingMap K G M (Fin 0)) (a : Fin 1 → G) :
    ceDiffLin act 0 φ a = act (a 0) (φ Fin.elim0) :=
  congrArg (fun f => act (a 0) (φ f)) (funext fun i => Fin.elim0 i)

lemma totalDiff_comp_zero {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) (p : Fin (n + 3)) :
    totalDiff I (n + 1) (totalDiff I n c) p = 0 := by
  have hkill : ∀ {q₁ q₂ : ℕ} (h : q₁ = q₂)
      (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) q₁),
      f = 0 → hCast h f = 0 := fun h _ hf => by rw [hf, map_zero]
  rcases p with ⟨p, hp⟩
  apply AlternatingMap.ext; intro a
  rcases p with _ | p
  · rw [totalDiff_apply_zero, totalDiff_apply_zero, hochschildDiff_comp_zero]; rfl
  · rcases p with _ | p
    · rw [totalDiff_apply_mid I (n + 1) 0 (by omega) _ a]
      refine hkill _ _ ?_
      have h0 : totalDiff I n c ⟨0, by omega⟩ =
          (hochschildDiff n).compAlternatingMap (c ⟨0, by omega⟩) := by
        apply AlternatingMap.ext; intro b; exact totalDiff_apply_zero I n c b
      rw [h0]; change hochschildAct I (n + 1) (a 0) (hochschildDiff n (c ⟨0, _⟩ Fin.elim0)) + _ = 0
      rw [hochschildAct_comm_diff I n (a 0), pow_one, neg_one_smul]
      by_cases hn0 : 0 < n
      · rw [totalDiff_apply_mid I n 0 hn0 c a, hochschildDiff_hCast, map_add, map_zsmul,
          hochschildDiff_hCast, hochschildDiff_comp_zero, map_zero, smul_zero, add_zero,
          hCast_rfl]
        rw [ceDiffLin_zero_apply]; exact add_neg_cancel _
      · have hne : n = 0 := by omega
        subst hne
        rw [totalDiff_apply_top I 0 c a, hochschildDiff_hCast, hCast_rfl]
        rw [ceDiffLin_zero_apply]; exact add_neg_cancel _
    · by_cases hpn : p + 1 < n + 1
      · rw [totalDiff_apply_mid I (n + 1) (p + 1) hpn _ a]
        refine hkill _ _ ?_
        have hm1 : totalDiff I n c ⟨p + 1, by omega⟩ =
            (hCast (Nat.succ_sub_succ n p).symm).compAlternatingMap
              (ceDiffLin (hochschildAct I (n - p)) p (c ⟨p, by omega⟩) +
                ((-1 : ℤ) ^ (p + 1)) • ((hCast (by omega : n - (p + 1) + 1 = n - p)).compAlternatingMap
                  ((hochschildDiff (n - (p + 1))).compAlternatingMap (c ⟨p + 1, by omega⟩)))) := by
          apply AlternatingMap.ext; intro b; exact totalDiff_apply_mid I n p (by omega) c b
        rw [hm1, ceDiff_hCast, map_add, AlternatingMap.add_apply, map_zsmul,
          AlternatingMap.smul_apply,
          ceDiff_comp_zero (hochschildAct I (n - p)) (hochschildAct_lie I (n - p)) p,
          AlternatingMap.zero_apply, zero_add, ceDiff_hCast, ceDiff_hochschildDiff,
          map_zsmul, hCast_hCast, neg_one_pow_succ (p + 1), neg_smul]
        by_cases hpn' : p + 1 < n
        · rw [totalDiff_apply_mid I n (p + 1) hpn' c a, hochschildDiff_hCast, map_add,
            map_zsmul, hochschildDiff_hCast, hochschildDiff_comp_zero, map_zero, smul_zero,
            add_zero, hCast_hCast, add_neg_cancel]
        · have hpe : p + 1 = n := by omega
          subst hpe
          rw [totalDiff_apply_top I (p + 1) c a, hochschildDiff_hCast, hCast_hCast,
            add_neg_cancel]
      · have hpt : p + 1 = n + 1 := by omega
        have hpe : p = n := by omega
        subst hpe
        rw [totalDiff_apply_top I (p + 1) _ a]
        refine hkill _ _ ?_
        have ht : totalDiff I p c ⟨p + 1, Nat.lt_succ_self _⟩ =
            (hCast (Nat.succ_sub_succ p p).symm).compAlternatingMap
              (ceDiffLin (hochschildAct I (p - p)) p (c ⟨p, Nat.lt_succ_self p⟩)) := by
          apply AlternatingMap.ext; intro b; exact totalDiff_apply_top I p c b
        rw [ht, ceDiff_hCast,
          ceDiff_comp_zero (hochschildAct I (p - p)) (hochschildAct_lie I (p - p)) p,
          AlternatingMap.zero_apply, map_zero]

lemma isCompatible_iff_shMap {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) :
    IsCompatible I n c ↔
      ∀ (p : ℕ) (hp : p + 1 ≤ n) (a : Fin p → L) (b : I),
        c ⟨p + 1, Nat.lt_succ_of_le hp⟩ (Fin.snoc a (b : L)) =
          shMap (UniversalEnvelopingAlgebra.ι K b)
            (hCast (by omega : n - p = n - (p + 1) + 1)
              (c ⟨p, Nat.lt_succ_of_lt hp⟩ a)) := by
  constructor
  · intro hc p hp a b; ext x
    change _ = ∑ k : Fin (n - (p + 1) + 1), ((-1 : ℤ) ^ k.1) • hCast _ _ (k.insertNth _ x)
    simp only [hCast_apply]; exact hc p hp a b x
  · intro hc p hp a b x
    have := congrArg (fun f => f x) (hc p hp a b)
    change _ = ∑ k : Fin (n - (p + 1) + 1), ((-1 : ℤ) ^ k.1) • hCast _ _ (k.insertNth _ x) at this
    simpa only [hCast_apply] using this

lemma alt_snoc_eq_cons {K G M : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] {p : ℕ} (φ : AlternatingMap K G M (Fin (p + 1)))
    (a : Fin p → G) (z : G) :
    φ (Fin.snoc a z) = ((-1 : ℤ) ^ p) • φ (Fin.cons z a) := by
  have h := alt_cons_removeNth φ (Fin.last p) z (Fin.snoc a z)
  classical
  have hrem : (Fin.last p).removeNth (@Fin.snoc p (fun _ => G) a z) = a := funext fun i => by
    change (@Fin.snoc p (fun _ => G) a z) ((Fin.last p).succAbove i) = a i
    rw [Fin.succAbove_last]; simp [Fin.snoc]
  have hupd : Function.update (@Fin.snoc p (fun _ => G) a z) (Fin.last p) z =
      @Fin.snoc p (fun _ => G) a z := funext fun i => by
    by_cases hi : i = Fin.last p
    · subst hi; simp [Fin.snoc]
    · exact Function.update_of_ne hi _ _
  rw [hrem, hupd, Fin.val_last] at h
  rw [h, smul_smul, ← neg_one_pow_add, neg_one_pow_eq (a := p + p) (b := 0) (by omega),
    pow_zero, one_smul]

lemma isCompatible_totalDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) (hc : IsCompatible I n c) :
    IsCompatible I (n + 1) (totalDiff I n c) := by
  rw [isCompatible_iff_shMap] at hc ⊢
  intro p hp a b
  let u := UniversalEnvelopingAlgebra.ι K b
  have hce_snoc : ∀ (hpn : p ≤ n),
      ceDiffLin (hochschildAct I (n - p)) p (c ⟨p, by omega⟩) (Fin.snoc a (b : L)) =
        ((-1 : ℤ) ^ p) • hochschildAct I (n - p) (b : L) (c ⟨p, by omega⟩ a) +
          (if hp0 : 0 < p then
            shMap u (hCast (by omega : n - (p - 1) = n - p + 1)
              (ceDiffLin (hochschildAct I (n - (p - 1))) (p - 1)
                (c ⟨p - 1, by omega⟩) (by exact (show p - 1 + 1 = p by omega) ▸ a)))
          else 0) := by
    intro hpn
    rcases p with _ | k
    · simp only [lt_irrefl, ↓reduceDIte, add_zero, pow_zero, one_smul]
      have ha : a = Fin.elim0 := funext fun i => Fin.elim0 i
      subst ha; rfl
    · simp only [Nat.succ_pos, ↓reduceDIte]
      rw [alt_snoc_eq_cons]
      have hcart := eq_sub_of_add_eq (congrArg (fun ψ => ψ a)
        (ceInt_ceDiff_succ (hochschildAct I (n - (k + 1))) k (b : L) (c ⟨k + 1, by omega⟩)))
      change (ceDiffLin _ (k + 1) (c ⟨k + 1, by omega⟩)) (Fin.cons (b : L) a) = _ at hcart
      have hce_int : ceInt (b : L) (c ⟨k + 1, by omega⟩) =
          ((-1 : ℤ) ^ k) • (((shMap u).comp
            (hCast (by omega : n - k = n - (k + 1) + 1))).compAlternatingMap
              (c ⟨k, by omega⟩)) := by
        apply AlternatingMap.ext; intro a'
        change c ⟨k + 1, by omega⟩ (Fin.cons (b : L) a') =
          ((-1 : ℤ) ^ k) • shMap u (hCast _ (c ⟨k, by omega⟩ a'))
        have hs := alt_snoc_eq_cons (c ⟨k + 1, by omega⟩) a' (b : L)
        rw [hc k hpn a' b] at hs
        have := congrArg (((-1 : ℤ) ^ k) • ·) hs
        rw [smul_smul, ← neg_one_pow_add,
          neg_one_pow_eq (a := k + k) (b := 0) (by omega), pow_zero, one_smul] at this
        exact this.symm
      have hcart' : (ceDiffLin (hochschildAct I (n - (k + 1))) (k + 1) (c ⟨k + 1, by omega⟩))
          (Fin.cons (b : L) a) =
          ceLie (hochschildAct I (n - (k + 1))) (b : L) (c ⟨k + 1, by omega⟩) a -
            ((-1 : ℤ) ^ k) • (ceDiffLin (hochschildAct I (n - (k + 1))) k
              (((shMap u).comp (hCast (by omega : n - k = n - (k + 1) + 1))).compAlternatingMap
                (c ⟨k, by omega⟩))) a := by
        rw [hcart, hce_int, map_zsmul]; rfl
      have hlie_def : ceLie (hochschildAct I (n - (k + 1))) (b : L) (c ⟨k + 1, by omega⟩) a =
          hochschildAct I (n - (k + 1)) (b : L) (c ⟨k + 1, by omega⟩ a) -
            ∑ i : Fin (k + 1), c ⟨k + 1, by omega⟩ (Function.update a i ⁅(b : L), a i⁆) := rfl
      rw [hcart', hlie_def, smul_sub, smul_smul, ← neg_one_pow_add,
        neg_one_pow_eq (a := k + 1 + k) (b := 1) (by omega), pow_one, neg_one_smul, sub_neg_eq_add,
        smul_sub, sub_eq_add_neg, add_assoc]; congr 1; abel
      have hupd_term : ∀ i : Fin (k + 1),
          ((-1 : ℤ) ^ (k + 1)) • c ⟨k + 1, by omega⟩ (Function.update a i ⁅(b : L), a i⁆) =
            ((-1 : ℤ) ^ i.1) • shMap
              (UniversalEnvelopingAlgebra.ι K ⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩)
              (hCast (by omega : n - k = n - (k + 1) + 1) (c ⟨k, by omega⟩ (i.removeNth a))) :=
        fun i => by
          have h1 := alt_cons_removeNth (c ⟨k + 1, by omega⟩) i ⁅(b : L), a i⁆ a
          have h2 := alt_snoc_eq_cons (c ⟨k + 1, by omega⟩) (i.removeNth a) ⁅(b : L), a i⁆
          let bi : I := ⟨-⁅a i, (b : L)⁆, I.neg_mem (I.lie_mem b.2)⟩
          have hbi : (bi : L) = ⁅(b : L), a i⁆ := by change -⁅a i, (b : L)⁆ = _; rw [lie_skew]
          rw [← hbi, hc k hpn (i.removeNth a) bi] at h2
          have hmap_neg : UniversalEnvelopingAlgebra.ι K bi =
              -UniversalEnvelopingAlgebra.ι K (⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩ : I) :=
            map_neg (UniversalEnvelopingAlgebra.ι K) (⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩ : I)
          have hsh_neg : ∀ {q : ℕ} (v : UniversalEnvelopingAlgebra K I)
              (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) (q + 1)),
              shMap (-v) g = -shMap v g := fun v g => by
            have h := shMap_smul_left (-1 : K) v g
            rw [neg_one_smul K v, neg_one_smul K (shMap v g)] at h; exact h
          rw [hmap_neg, hsh_neg, hbi, h1] at h2
          have := congrArg (((-1 : ℤ) ^ (k + i.1)) • ·) h2
          simp only [smul_neg, smul_smul, ← neg_one_pow_add,
            neg_one_pow_eq (a := k + i.1 + (k + i.1)) (b := 0) (by omega), pow_zero, one_smul]
            at this
          rw [← this, smul_neg, smul_smul, ← neg_one_pow_add,
            neg_one_pow_eq_neg (a := k + 1 + (k + i.1)) (b := i.1) (by omega), neg_smul, neg_neg]
      have hsum_upd : ((-1 : ℤ) ^ (k + 1)) •
          (∑ i : Fin (k + 1), c ⟨k + 1, by omega⟩ (Function.update a i ⁅(b : L), a i⁆)) =
          ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
            shMap (UniversalEnvelopingAlgebra.ι K ⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩)
              (hCast (by omega : n - k = n - (k + 1) + 1) (c ⟨k, by omega⟩ (i.removeNth a))) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => hupd_term i
      have hns : (-1 : ℤ) • ((-1 : ℤ) • (1 : ℤ)) ^ (k + 1) = -((-1 : ℤ) ^ (k + 1)) := by simp
      rw [← smul_assoc, hns, neg_smul, hsum_upd]
      cases k with
      | zero =>
          rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
            ceDiffLin_zero_apply, ceDiffLin_zero_apply,
            show (0 : Fin 1).removeNth a = Fin.elim0 from funext fun i => Fin.elim0 i,
            LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, ← sub_eq_neg_add]
          have hact_cast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
              (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) q₁),
              hCast hq (hochschildAct I q₁ (a 0) g) = hochschildAct I q₂ (a 0) (hCast hq g) := by
            rintro q₁ _ rfl _; rfl
          rw [hact_cast]
          have heq := hochschildAct_shMap I (a 0) b
            (hCast (by omega : n - 0 = n - 1 + 1) (c ⟨0, by omega⟩ Fin.elim0))
          exact eq_of_sub_eq_zero (by rw [← heq]; abel)
      | succ k' =>
          have he : n - (k' + 1) = n - (k' + 2) + 1 := by omega
          have hce_ap : ∀ {M' : Type} [AddCommGroup M'] [Module K M']
              (act : L →ₗ[K] Module.End K M') (φ : AlternatingMap K L M' (Fin (k' + 1)))
              (b' : Fin (k' + 2) → L),
              ceDiffLin act (k' + 1) φ b' = ceDiffEval (fun x g => act x g) (k' + 1) φ b' :=
            fun _ _ _ => rfl
          change -_ + ceDiffLin _ (k' + 1) _ a = shMap u (hCast he (ceDiffLin _ (k' + 1) _ a))
          rw [hce_ap, hce_ap, ← sub_eq_neg_add]
          simp only [ceDiffEval, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
            map_add, map_sum, map_zsmul]
          have hact_cast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (y : L)
              (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) q₁),
              hCast hq (hochschildAct I q₁ y g) = hochschildAct I q₂ y (hCast hq g) := by
            rintro q₁ _ rfl _ _; rfl
          have hact_diff : ∀ i : Fin (k' + 2),
              hochschildAct I (n - (k' + 2)) (a i)
                (shMap u (hCast he (c ⟨k' + 1, by omega⟩ (i.removeNth a)))) -
              shMap (UniversalEnvelopingAlgebra.ι K ⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩)
                (hCast he (c ⟨k' + 1, by omega⟩ (i.removeNth a))) =
              shMap u (hCast he (hochschildAct I (n - (k' + 1)) (a i)
                (c ⟨k' + 1, by omega⟩ (i.removeNth a)))) := fun i => by
            rw [hact_cast]
            have h := hochschildAct_shMap I (a i) b
              (hCast he (c ⟨k' + 1, by omega⟩ (i.removeNth a)))
            exact eq_of_sub_eq_zero (by rw [← h]; abel)
          have hsub_sum : (∑ i : Fin (k' + 2), ((-1 : ℤ) ^ i.1) •
                hochschildAct I (n - (k' + 2)) (a i)
                  (shMap u (hCast he (c ⟨k' + 1, by omega⟩ (i.removeNth a))))) -
              (∑ i : Fin (k' + 2), ((-1 : ℤ) ^ i.1) •
                shMap (UniversalEnvelopingAlgebra.ι K ⟨⁅a i, (b : L)⁆, I.lie_mem b.2⟩)
                  (hCast he (c ⟨k' + 1, by omega⟩ (i.removeNth a)))) =
              ∑ i : Fin (k' + 2), ((-1 : ℤ) ^ i.1) •
                shMap u (hCast he (hochschildAct I (n - (k' + 1)) (a i)
                  (c ⟨k' + 1, by omega⟩ (i.removeNth a)))) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [← hact_diff i, smul_sub]
          rw [add_sub_right_comm, hsub_sum]; rfl
  by_cases hpn : p < n
  · rw [totalDiff_apply_mid I n p hpn c (Fin.snoc a (b : L)), hce_snoc (Nat.le_of_lt hpn)]
    have hc1 := hc p (by omega) a b
    rw [hc1]
    have hq : n - p = n - (p + 1) + 1 := by omega
    have hcart : hochschildAct I (n - p) (b : L) (c ⟨p, by omega⟩ a) -
          hCast hq.symm (hochschildDiff (n - (p + 1)) (shMap u (hCast hq (c ⟨p, by omega⟩ a)))) =
        shMap u (hochschildDiff (n - p) (c ⟨p, by omega⟩ a)) := by
      have h := shMap_hochschildDiff_succ I (n - (p + 1)) b (hCast hq (c ⟨p, by omega⟩ a))
      have hh : ∀ (m : ℕ) (hm : m = n - (p + 1) + 1)
          (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) m),
          shMap u (hochschildDiff (n - (p + 1) + 1) (hCast hm f)) +
              hochschildDiff (n - (p + 1)) (shMap u (hCast hm f)) =
            hochschildAct I (n - (p + 1) + 1) (b : L) (hCast hm f) →
          hochschildAct I m (b : L) f -
              hCast hm.symm (hochschildDiff (n - (p + 1)) (shMap u (hCast hm f))) =
            shMap u (hochschildDiff m f) := by
        intro m hm f hf; subst hm; exact (eq_sub_of_add_eq hf).symm
      exact hh (n - p) hq (c ⟨p, by omega⟩ a) h
    rcases p with _ | k
    · simp only [lt_irrefl, ↓reduceDIte, add_zero, pow_zero, one_smul]
      rw [show (-1 : ℤ) ^ (0 + 1) = -1 from rfl, neg_one_smul, ← sub_eq_add_neg, hcart,
        hCast_shMap, totalDiff_apply_zero]; rfl
    · simp only [Nat.succ_pos, ↓reduceDIte]
      have hsub : ((-1 : ℤ) ^ (k + 1)) • hochschildAct I (n - (k + 1)) (b : L)
            (c ⟨k + 1, by omega⟩ a) +
          ((-1 : ℤ) ^ (k + 1 + 1)) • hCast hq.symm
            (hochschildDiff (n - (k + 1 + 1)) (shMap u (hCast hq (c ⟨k + 1, by omega⟩ a)))) =
          ((-1 : ℤ) ^ (k + 1)) • shMap u (hochschildDiff (n - (k + 1)) (c ⟨k + 1, by omega⟩ a)) := by
        have hps : (-1 : ℤ) ^ (k + 1 + 1) = -((-1 : ℤ) ^ (k + 1)) := neg_one_pow_succ (k + 1)
        rw [hps, neg_smul, ← sub_eq_add_neg, ← hcart, smul_sub]
      have hlhs : hCast (Nat.succ_sub_succ n (k + 1)).symm
          (((-1 : ℤ) ^ (k + 1)) • hochschildAct I (n - (k + 1)) (b : L) (c ⟨k + 1, by omega⟩ a) +
            shMap u (hCast (by omega : n - k = n - (k + 1) + 1)
              (ceDiffLin (hochschildAct I (n - k)) k (c ⟨k, by omega⟩) a)) +
            ((-1 : ℤ) ^ (k + 1 + 1)) • hCast hq.symm
              (hochschildDiff (n - (k + 1 + 1)) (shMap u (hCast hq (c ⟨k + 1, by omega⟩ a))))) =
          hCast (Nat.succ_sub_succ n (k + 1)).symm
            (shMap u (hCast (by omega : n - k = n - (k + 1) + 1)
              (ceDiffLin (hochschildAct I (n - k)) k (c ⟨k, by omega⟩) a)) +
              ((-1 : ℤ) ^ (k + 1)) • shMap u
                (hochschildDiff (n - (k + 1)) (c ⟨k + 1, by omega⟩ a))) := by
        congr 1; rw [← hsub]; abel
      refine Eq.trans ?_ (hlhs.trans ?_)
      · rfl
      · rw [totalDiff_apply_mid I n k (by omega) c a, hCast_hCast,
          map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
          hCast_shMap, hCast_shMap, hCast_hCast, hCast_hCast]
  · have hpe : p = n := by omega
    subst hpe
    rw [totalDiff_apply_top I p c (Fin.snoc a (b : L)), hce_snoc (le_refl p)]
    have he1 : hCast (Nat.succ_sub_succ p p).symm
        (hochschildAct I (p - p) (b : L) (c ⟨p, Nat.lt_succ_self p⟩ a)) =
        shMap u (hCast (by omega : p - p + 1 = p + 1 - (p + 1) + 1)
          (hochschildDiff (p - p) (c ⟨p, Nat.lt_succ_self p⟩ a))) := by
      have hh : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ = 0) (h₂ : m₂ = 0)
          (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) m₁),
          hCast (h₁.trans h₂.symm) (hochschildAct I m₁ (b : L) f) =
            shMap u (hCast (congrArg (· + 1) (h₁.trans h₂.symm)) (hochschildDiff m₁ f)) := by
        intro m₁ m₂ h₁ h₂ f; subst h₁; subst h₂
        exact (shMap_hochschildDiff_zero I b f).symm
      exact hh (p - p) (p + 1 - (p + 1)) (Nat.sub_self p) (Nat.sub_self (p + 1)) _
    rcases p with _ | k
    · simp only [lt_irrefl, ↓reduceDIte, add_zero, pow_zero, one_smul]
      rw [totalDiff_apply_zero]; exact he1
    · simp only [Nat.succ_pos, ↓reduceDIte, map_add, map_zsmul]
      change ((-1 : ℤ) ^ (k + 1)) • hCast _ (hochschildAct I _ (b : L) _) +
        hCast _ (shMap u (hCast (by omega : k + 1 - k = k + 1 - (k + 1) + 1)
          (ceDiffLin (hochschildAct I (k + 1 - k)) k (c ⟨k, by omega⟩) a))) = _
      rw [he1, hCast_shMap, hCast_hCast,
        totalDiff_apply_mid I (k + 1) k (Nat.lt_succ_self k) c a, hCast_hCast,
        map_add, map_add, map_zsmul, map_zsmul, hCast_hCast]; exact add_comm _ _

def shIter {K N : Type} [CommRing K] [Ring N] [Algebra K N] (r : ℕ) :
    (q : ℕ) → (Fin q → N) → HochschildCochain K N (r + q) →ₗ[K] HochschildCochain K N r
  | 0, _ => LinearMap.id
  | q + 1, b => (shMap (b (Fin.last q))).comp (shIter (r + 1) q (Fin.init b) ∘ₗ
      hCast (by omega : r + (q + 1) = r + 1 + q))

lemma shIter_snoc {K N : Type} [CommRing K] [Ring N] [Algebra K N] (r q : ℕ)
    (b : Fin q → N) (u : N) (f : HochschildCochain K N (r + (q + 1))) :
    shIter r (q + 1) (Fin.snoc b u) f =
      shMap u (shIter (r + 1) q b (hCast (by omega) f)) := by
  simp only [shIter, Fin.snoc_last, LinearMap.comp_apply]
  have hi : Fin.init (@Fin.snoc q (fun _ => N) b u) = b := funext fun j =>
    @Fin.snoc_castSucc q (fun _ => N) u b j
  rw [hi]

lemma shIter_alt_adj {K N : Type} [CommRing K] [Ring N] [Algebra K N] :
    ∀ (q r : ℕ) (f : HochschildCochain K N (r + (q + 1)))
      (b : Fin (q + 1) → N) (i : Fin q), b i.castSucc = b i.succ →
      shIter r (q + 1) b f = 0
  | 0, _, _, _, i, _ => Fin.elim0 i
  | q' + 1, r, f, b, i, heq => by
      by_cases hil : i = Fin.last q'
      · subst hil
        change shMap (b (Fin.last (q' + 1)))
          (shMap (b (Fin.last q').castSucc)
            (shIter (r + 2) q' (Fin.init (Fin.init b))
              (hCast (by omega) (hCast (by omega) f)))) = 0
        have he : b (Fin.last q').castSucc = b (Fin.last (q' + 1)) := heq
        rw [he, shMap_self]
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hil
        change shMap (b (Fin.last (q' + 1)))
          (shIter (r + 1) (q' + 1) (Fin.init b) (hCast (by omega) f)) = 0
        rw [shIter_alt_adj q' (r + 1) _ (Fin.init b) j heq, map_zero]

def shIter_alt_aux {K N : Type} [CommRing K] [Ring N] [Algebra K N] :
    (q : ℕ) → ∀ (r : ℕ) (f : HochschildCochain K N (r + q)),
      { ψ : AlternatingMap K N (HochschildCochain K N r) (Fin q) //
        ∀ b, ψ b = shIter r q b f }
  | 0 => fun _ f =>
      ⟨{ toFun := fun _ => f
         map_update_add' := fun _ i => Fin.elim0 i
         map_update_smul' := fun _ i => Fin.elim0 i
         map_eq_zero_of_eq' := fun _ i => Fin.elim0 i },
       fun _ => rfl⟩
  | q + 1 => fun r f =>
      let ⟨ψ, hψ⟩ := shIter_alt_aux q (r + 1) (hCast (by omega : r + (q + 1) = r + 1 + q) f)
      have hval : ∀ b : Fin (q + 1) → N,
          shMap (b (Fin.last q)) (ψ (Fin.init b)) = shIter r (q + 1) b f :=
        fun b => congrArg (shMap (b (Fin.last q))) (hψ (Fin.init b))
      ⟨mkAltOfAdj
        { toFun := fun b => shMap (b (Fin.last q)) (ψ (Fin.init b))
          map_update_add' := fun {dec} b i u v => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Function.update_self, update_init_last, shMap_add_left]
            · simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, update_init_castSucc,
                ψ.map_update_add, map_add]
          map_update_smul' := fun {dec} b i c u => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Function.update_self, update_init_last, shMap_smul_left]
            · simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, update_init_castSucc,
                ψ.map_update_smul, map_smul] }
        (fun b i heq => (hval b).trans (shIter_alt_adj q r f b i heq)),
       hval⟩

def shIter_alt {K N : Type} [CommRing K] [Ring N] [Algebra K N] (q r : ℕ)
    (f : HochschildCochain K N (r + q)) :
    AlternatingMap K N (HochschildCochain K N r) (Fin q) :=
  (shIter_alt_aux q r f).1

lemma shIter_alt_apply {K N : Type} [CommRing K] [Ring N] [Algebra K N]
    (q r : ℕ) (f : HochschildCochain K N (r + q)) (b : Fin q → N) :
    shIter_alt q r f b = shIter r q b f :=
  (shIter_alt_aux q r f).2 b

lemma shIter_cons {K N : Type} [CommRing K] [Ring N] [Algebra K N] :
    ∀ (q r : ℕ) (u : N) (b : Fin q → N) (f : HochschildCochain K N (r + (q + 1))),
      shIter r (q + 1) (Fin.cons u b) f =
        shIter r q b (shMap u (hCast (by omega : r + (q + 1) = r + q + 1) f))
  | 0, r, u, b, f => by
      have hb : b = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hb
      simp only [shIter, Fin.last, LinearMap.comp_apply, LinearMap.id_apply]
      rfl
  | q + 1, r, u, b, f => by
      have hinit : Fin.init (@Fin.cons (q + 1) (fun _ => N) u b) = @Fin.cons q (fun _ => N) u (Fin.init b) :=
        funext fun s => Fin.cases (by rfl) (fun _ => rfl) s
      have hlast : (@Fin.cons (q + 1) (fun _ => N) u b) (Fin.last (q + 1)) = b (Fin.last q) := rfl
      change shMap ((@Fin.cons (q + 1) (fun _ => N) u b) (Fin.last (q + 1)))
          (shIter (r + 1) (q + 1) (Fin.init (@Fin.cons (q + 1) (fun _ => N) u b))
            (hCast (by omega : r + (q + 2) = r + 1 + (q + 1)) f)) =
        shMap (b (Fin.last q))
          (shIter (r + 1) q (Fin.init b)
            (hCast (by omega : r + (q + 1) = r + 1 + q)
              (shMap u (hCast (by omega : r + (q + 2) = r + (q + 1) + 1) f))))
      rw [hlast, hinit, shIter_cons q (r + 1) u (Fin.init b)]
      congr 2
      have hhc : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (g : HochschildCochain K N (m₁ + 1)),
          hCast hm (shMap u g) = shMap u (hCast (congrArg (· + 1) hm) g) := by
        intro m₁ m₂ hm g; subst hm; rfl
      rw [hCast_hCast, hhc, hCast_hCast]

def evalZeroH {K N : Type} [CommRing K] [Ring N] [Algebra K N] :
    HochschildCochain K N 0 →ₗ[K] N where
  toFun f := f Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def selfUeaAct {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G] :
    G →ₗ[K] Module.End K (UniversalEnvelopingAlgebra K G) where
  toFun b :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K b * x - x * UniversalEnvelopingAlgebra.ι K b
      map_add' := fun _ _ => by simp only [mul_add, add_mul]; abel
      map_smul' := fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  map_add' _ _ := by
    ext x; simp only [map_add, add_mul, mul_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]; abel
  map_smul' _ _ := by
    ext x; simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]

lemma selfUeaAct_lie {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    (x y : G) (u : UniversalEnvelopingAlgebra K G) :
    selfUeaAct ⁅x, y⁆ u = selfUeaAct x (selfUeaAct y u) - selfUeaAct y (selfUeaAct x u) := by
  simp only [selfUeaAct, LinearMap.coe_mk, AddHom.coe_mk, uea_ι_lie,
    sub_mul, mul_sub, mul_assoc]
  abel

noncomputable def altUea {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G] (q : ℕ) :
    HochschildCochain K (UniversalEnvelopingAlgebra K G) q →ₗ[K]
      AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q) where
  toFun g :=
    let ψ := evalZeroH.compAlternatingMap (shIter_alt q 0 (hCast (Nat.zero_add q).symm g))
    let ιL : G →ₗ[K] UniversalEnvelopingAlgebra K G := ⟨⟨UniversalEnvelopingAlgebra.ι K, fun _ _ => map_add _ _ _⟩, fun _ _ => map_smul _ _ _⟩
    { toFun := fun b => ψ (fun i => ιL (b i))
      map_update_add' := fun b i u v => by
        classical
        have hu : ∀ w, (fun j => ιL (Function.update b i w j)) =
            Function.update (fun j => ιL (b j)) i (ιL w) :=
          fun w => funext fun j => by by_cases h : j = i <;> simp [h]
        rw [hu, hu, hu, map_add, ψ.map_update_add]
      map_update_smul' := fun b i r u => by
        classical
        have hu : ∀ w, (fun j => ιL (Function.update b i w j)) =
            Function.update (fun j => ιL (b j)) i (ιL w) :=
          fun w => funext fun j => by by_cases h : j = i <;> simp [h]
        rw [hu, hu, map_smul, ψ.map_update_smul]
      map_eq_zero_of_eq' := fun b i j hij hne =>
        ψ.map_eq_zero_of_eq _ (congrArg ιL hij) hne }
  map_add' g₁ g₂ := by
    ext b; dsimp only [AlternatingMap.coe_mk, LinearMap.compAlternatingMap_apply, evalZeroH,
      LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.add_apply]
    simp only [shIter_alt_apply, map_add]; rfl
  map_smul' r g := by
    ext b; dsimp only [AlternatingMap.coe_mk, LinearMap.compAlternatingMap_apply, evalZeroH,
      LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.smul_apply]
    simp only [shIter_alt_apply, map_smul]; rfl

lemma altUea_apply {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G] (q : ℕ)
    (g : HochschildCochain K (UniversalEnvelopingAlgebra K G) q) (b : Fin q → G) :
    altUea q g b =
      shIter 0 q (fun i => UniversalEnvelopingAlgebra.ι K (b i))
        (hCast (Nat.zero_add q).symm g) Fin.elim0 :=
  congrArg (fun f : HochschildCochain K _ 0 => f Fin.elim0) (shIter_alt_apply q 0 _ _)

lemma altUea_cons {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G] (q : ℕ)
    (g : HochschildCochain K (UniversalEnvelopingAlgebra K G) (q + 1)) (b0 : G) (bt : Fin q → G) :
    altUea (q + 1) g (Fin.cons b0 bt) =
      altUea q (shMap (UniversalEnvelopingAlgebra.ι K b0) g) bt := by
  simp only [altUea_apply]
  have hfn : (fun i : Fin (q + 1) => UniversalEnvelopingAlgebra.ι K (@Fin.cons q (fun _ => G) b0 bt i)) =
      @Fin.cons q (fun _ => UniversalEnvelopingAlgebra K G) (UniversalEnvelopingAlgebra.ι K b0)
        (fun j : Fin q => UniversalEnvelopingAlgebra.ι K (bt j)) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hfn, shIter_cons q 0]
  congr 2; rw [hCast_hCast]
  have hhc : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : HochschildCochain K (UniversalEnvelopingAlgebra K G) (m₁ + 1)),
      shMap (UniversalEnvelopingAlgebra.ι K b0) (hCast (congrArg (· + 1) hm) f) =
        hCast hm (shMap (UniversalEnvelopingAlgebra.ι K b0) f) := by
    intro m₁ m₂ hm f; subst hm; rfl
  exact hhc (Nat.zero_add q).symm g

lemma altUea_hochschildAct {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) :
    ∀ (p : ℕ) (b0 : I) (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) p),
      altUea p (hochschildAct I p (b0 : L) f) = ceLie selfUeaAct b0 (altUea p f)
  | 0, b0, f => by
      ext c
      change (hochschildActEval I (b0 : L) f) Fin.elim0 =
        selfUeaAct b0 (f Fin.elim0) - ∑ i : Fin 0, _
      simp only [hochschildActEval, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        envelopingAct_ideal]; rfl
  | p + 1, b0, f => by
      ext c
      let c0 := c 0; let ct := Fin.tail c
      have hc : c = Fin.cons c0 ct := (Fin.cons_self_tail c).symm
      have hcomm := eq_add_of_sub_eq (hochschildAct_shMap I (b0 : L) c0 f)
      have hbr : (⟨⁅(b0 : L), (c0 : L)⁆, I.lie_mem c0.2⟩ : I) = ⁅b0, c0⁆ := rfl
      rw [hbr] at hcomm
      have hsh_act : shMap (UniversalEnvelopingAlgebra.ι K c0)
          (hochschildAct I (p + 1) (b0 : L) f) =
          hochschildAct I p (b0 : L) (shMap (UniversalEnvelopingAlgebra.ι K c0) f) -
            shMap (UniversalEnvelopingAlgebra.ι K ⁅b0, c0⁆) f :=
        by rw [hcomm]; abel
      rw [hc, altUea_cons, hsh_act, map_sub, AlternatingMap.sub_apply,
        altUea_hochschildAct I p b0]
      change (selfUeaAct b0 (altUea p _ ct) - ∑ j : Fin p, altUea p _ (Function.update ct j _)) -
          altUea p (shMap _ f) ct =
        selfUeaAct b0 (altUea (p + 1) f (Fin.cons c0 ct)) -
          ∑ i : Fin (p + 1), altUea (p + 1) f (Function.update (Fin.cons c0 ct) i _)
      rw [altUea_cons, Fin.sum_univ_succ]
      have h0 : altUea (p + 1) f (Function.update (@Fin.cons p (fun _ => I) c0 ct) 0 ⁅b0, @Fin.cons p (fun _ => I) c0 ct 0⁆) =
          altUea p (shMap (UniversalEnvelopingAlgebra.ι K ⁅b0, c0⁆) f) ct := by
        have he : Function.update (@Fin.cons p (fun _ => I) c0 ct) 0 ⁅b0, c0⁆ =
            Fin.cons ⁅b0, c0⁆ ct := (cons_update_zero c0 ⁅b0, c0⁆ ct).symm
        change altUea (p + 1) f (Function.update (Fin.cons c0 ct) 0 ⁅b0, c0⁆) = _
        rw [he, altUea_cons]
      have hs : ∀ j : Fin p,
          altUea (p + 1) f (Function.update (@Fin.cons p (fun _ => I) c0 ct) j.succ ⁅b0, @Fin.cons p (fun _ => I) c0 ct j.succ⁆) =
            altUea p (shMap (UniversalEnvelopingAlgebra.ι K c0) f)
              (Function.update ct j ⁅b0, ct j⁆) := fun j => by
        have he : Function.update (@Fin.cons p (fun _ => I) c0 ct) j.succ ⁅b0, ct j⁆ =
            Fin.cons c0 (Function.update ct j ⁅b0, ct j⁆) :=
          (cons_update_succ c0 ⁅b0, ct j⁆ ct j).symm
        change altUea (p + 1) f (Function.update (Fin.cons c0 ct) j.succ ⁅b0, ct j⁆) = _
        rw [he, altUea_cons]
      simp only [h0, hs]; abel

lemma altUea_hochschildDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) :
    ∀ (q : ℕ) (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) q),
      altUea (q + 1) (hochschildDiff q g) = ceDiffLin selfUeaAct q (altUea q g)
  | 0, g => by
      ext b
      have hb : b = Fin.cons (b 0) Fin.elim0 := funext fun i => by cases Fin.eq_zero i; rfl
      rw [hb, altUea_cons, shMap_hochschildDiff_zero I (b 0) g, altUea_hochschildAct I 0 (b 0) g]
      change selfUeaAct (b 0) (altUea 0 g Fin.elim0) - ∑ i : Fin 0, _ =
        selfUeaAct (b 0) (altUea 0 g Fin.elim0)
      simp
  | r + 1, g => by
      ext b
      let b0 := b 0; let bt := Fin.tail b
      have hb : b = Fin.cons b0 bt := (Fin.cons_self_tail b).symm
      have hcart := eq_sub_of_add_eq (shMap_hochschildDiff_succ I r b0 g)
      have hce := congrArg (fun ψ => ψ bt)
        (ceInt_ceDiff_succ selfUeaAct r b0 (altUea (r + 1) g))
      have hint : ceInt b0 (altUea (r + 1) g) =
          altUea r (shMap (UniversalEnvelopingAlgebra.ι K b0) g) := by
        ext c; exact altUea_cons r g b0 c
      rw [hb, altUea_cons, hcart, map_sub, AlternatingMap.sub_apply,
        altUea_hochschildAct I (r + 1) b0 g, altUea_hochschildDiff I r]
      rw [hint, AlternatingMap.add_apply] at hce
      exact (eq_sub_of_add_eq hce).symm

end TotalComplex

section CartanEilenberg

abbrev ExtIdx (A : Type) [LinearOrder A] (q : ℕ) : Type :=
  { s : Fin q → A // StrictMono s }

lemma extIdx_zero_unique {A : Type} [LinearOrder A] (s₁ s₂ : ExtIdx A 0) : s₁ = s₂ :=
  Subtype.ext (funext fun i => Fin.elim0 i)

def emptyExt (A : Type) [LinearOrder A] : ExtIdx A 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

def remExt {A : Type} [LinearOrder A] {q : ℕ} (i : Fin (q + 1)) (s : ExtIdx A (q + 1)) :
    ExtIdx A q :=
  ⟨i.removeNth s.1, fun _ _ h => s.2 (Fin.succAbove_lt_succAbove_iff.mpr h)⟩

def consExt {A : Type} [LinearOrder A] {q : ℕ} (a : A) (s : ExtIdx A q)
    (ha : ∀ i : Fin q, a < s.1 i) : ExtIdx A (q + 1) :=
  ⟨Fin.cons a s.1, fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ha j') j
    · exact Fin.cases (fun h => absurd (Fin.lt_def.mp h) (Nat.not_lt_zero _))
        (fun j' h => s.2 (Fin.succ_lt_succ_iff.mp h)) j⟩

noncomputable def extSupp {A : Type} [LinearOrder A] (S : Finset A) (q : ℕ) :
    Finset (ExtIdx A q) := by
  classical
  let raw : Finset (Fin q → A) :=
    (Fintype.piFinset fun _ : Fin q => S).filter StrictMono
  exact raw.attach.image fun f => ⟨f.1, (Finset.mem_filter.mp f.2).2⟩

lemma mem_extSupp {A : Type} [LinearOrder A] (S : Finset A) (q : ℕ) (s : ExtIdx A q) :
    s ∈ extSupp S q ↔ ∀ i : Fin q, s.1 i ∈ S := by
  classical
  simp only [extSupp, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, ⟨hf, _⟩, rfl⟩ i; exact hf i
  · intro hs; exact ⟨s.1, ⟨hs, s.2⟩, rfl⟩

noncomputable def detCoeff {K G A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [LinearOrder A] (β : Module.Basis A K G) {q : ℕ} (s : ExtIdx A q) (v : Fin q → G) : K :=
  ∑ σ : Equiv.Perm (Fin q),
    (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin q, β.repr (v r) (s.1 (σ r))

lemma detCoeff_eq_zero_of_notMem {K G A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [LinearOrder A] [DecidableEq A] (β : Module.Basis A K G) {q : ℕ}
    (s : ExtIdx A q) (v : Fin q → G)
    (hs : s ∉ extSupp (Finset.univ.biUnion fun r : Fin q => (β.repr (v r)).support) q) :
    detCoeff β s v = 0 := by
  rw [mem_extSupp] at hs
  have hex : ∃ i : Fin q, ∀ r : Fin q, β.repr (v r) (s.1 i) = 0 := by
    by_contra hall
    apply hs; intro i
    have hne : ∃ r : Fin q, β.repr (v r) (s.1 i) ≠ 0 := by
      by_contra h0; exact hall ⟨i, fun r => Classical.not_not.mp fun h => h0 ⟨r, h⟩⟩
    rcases hne with ⟨r, hr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finsupp.mem_support_iff.mpr hr⟩
  rcases hex with ⟨i, hi⟩
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hp : (∏ r : Fin q, β.repr (v r) (s.1 (σ r))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simp [hi])
  rw [hp, smul_zero]

lemma detCoeff_basis {K G A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [LinearOrder A] (β : Module.Basis A K G) {q : ℕ} (s t : ExtIdx A q) :
    detCoeff β s (fun r => β (t.1 r)) = if s = t then 1 else 0 := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin q),
      (∏ r : Fin q, β.repr (β (t.1 r)) (s.1 (σ r))) =
        if σ = 1 ∧ s = t then 1 else 0 := fun σ => by
    by_cases hall : ∀ r : Fin q, t.1 r = s.1 (σ r)
    · have hmono : StrictMono σ := fun r₁ r₂ hr => by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
        · exact (ne_of_lt (t.2 hr)) (by have e1 := hall r₁; have e2 := hall r₂; rw [e1, e2, he])
        · exact not_lt.mpr (le_of_lt (s.2 hlt)) (by rw [← hall r₁, ← hall r₂]; exact t.2 hr)
      have hσ1 : σ = 1 := by
        have hle : ∀ r : Fin q, r ≤ σ r := fun ⟨n, hn⟩ => by
          induction n with
          | zero => exact Fin.le_def.mpr (Nat.zero_le _)
          | succ n ih =>
              exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn))
                (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))))
        have hge : ∀ r : Fin q, σ r ≤ r := fun r => by
          have htop : ∀ d : ℕ, ∀ x : Fin q, q - 1 - x.1 ≤ d → σ x ≤ x := by
            intro d; induction d with
            | zero =>
                intro x _; exact Fin.le_def.mpr (by have := (σ x).2; have := x.2; omega)
            | succ d ihd =>
                intro x hx
                by_cases hlast : x.1 + 1 = q
                · exact Fin.le_def.mpr (by have := (σ x).2; omega)
                · let x' : Fin q := ⟨x.1 + 1, by omega⟩
                  have hlt : σ x < σ x' := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self x.1))
                  have hle' : σ x' ≤ x' := ihd x' (by dsimp [x']; omega)
                  exact Fin.le_def.mpr (by
                    have := Fin.lt_def.mp hlt; have := Fin.le_def.mp hle'; dsimp [x'] at *; omega)
          exact htop (q - 1 - r.1) r (le_refl _)
        exact Equiv.ext fun r => le_antisymm (hge r) (hle r)
      have hst : s = t := Subtype.ext (funext fun r => by rw [hall r, hσ1]; rfl)
      rw [if_pos ⟨hσ1, hst⟩]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [β.repr_self, hall r, Finsupp.single_eq_same]
    · have hex : ∃ r : Fin q, t.1 r ≠ s.1 (σ r) := by
        by_contra h0; exact hall fun r => Classical.not_not.mp fun h => h0 ⟨r, h⟩
      rcases hex with ⟨r, hr⟩
      have hnot : ¬ (σ = 1 ∧ s = t) := fun ⟨h1, h2⟩ => hr (by rw [h1, h2]; rfl)
      rw [if_neg hnot]
      exact Finset.prod_eq_zero (Finset.mem_univ r)
        (by rw [β.repr_self, Finsupp.single_eq_of_ne hr.symm])
  dsimp only [detCoeff]
  by_cases hst : s = t
  · rw [if_pos hst, Finset.sum_eq_single (1 : Equiv.Perm (Fin q))]
    · rw [hterm 1, if_pos ⟨rfl, hst⟩, Equiv.Perm.sign_one, Units.val_one, one_smul]
    · intro σ _ hne; rw [hterm σ, if_neg (fun h => hne h.1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hst]
    exact Finset.sum_eq_zero fun σ _ => by rw [hterm σ, if_neg (fun h => hst h.2), smul_zero]

noncomputable def altFromBasis {K G M A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G) {q : ℕ}
    (F : ExtIdx A q → M) : AlternatingMap K G M (Fin q) where
  toFun v := by
    classical
    exact ∑ s ∈ extSupp (Finset.univ.biUnion fun r : Fin q => (β.repr (v r)).support) q,
      detCoeff β s v • F s
  map_update_add' v k u₁ u₂ := by
    classical
    let S : Finset A := (Finset.univ.biUnion fun r : Fin q => (β.repr (v r)).support) ∪
      (β.repr u₁).support ∪ (β.repr u₂).support
    have hsup : ∀ w : G, (β.repr w).support ⊆ S →
        (∑ s ∈ extSupp (Finset.univ.biUnion fun r => (β.repr (Function.update v k w r)).support) q,
          detCoeff β s (Function.update v k w) • F s) =
        ∑ s ∈ extSupp S q, detCoeff β s (Function.update v k w) • F s := fun w hw => by
      refine Finset.sum_subset (fun s hs => (mem_extSupp S q s).mpr fun i => ?_)
        (fun s _ hns => by rw [detCoeff_eq_zero_of_notMem β s _ hns, zero_smul])
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ((mem_extSupp _ q s).mp hs i)
      by_cases hrk : r = k
      · subst hrk; rw [Function.update_self] at hr; exact hw hr
      · rw [Function.update_of_ne hrk] at hr
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩))
    have h1 : (β.repr u₁).support ⊆ S :=
      fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
    have h2 : (β.repr u₂).support ⊆ S := fun _ h => Finset.mem_union_right _ h
    have h12 : (β.repr (u₁ + u₂)).support ⊆ S := fun x hx => by
      rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply] at hx
      by_cases hx1 : β.repr u₁ x = 0
      · exact h2 (Finsupp.mem_support_iff.mpr fun hx2 => hx (by rw [hx1, hx2, add_zero]))
      · exact h1 (Finsupp.mem_support_iff.mpr hx1)
    rw [hsup (u₁ + u₂) h12, hsup u₁ h1, hsup u₂ h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← add_smul]; congr 1
    simp only [detCoeff, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have heq_p : ∀ w, (∏ x ∈ Finset.univ.erase k, β.repr (Function.update v k w x) (s.1 (σ x))) =
        ∏ x ∈ Finset.univ.erase k, β.repr (v x) (s.1 (σ x)) := fun w =>
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [heq_p, Function.update_self, map_add, Finsupp.add_apply, mul_add]
  map_update_smul' v k c u := by
    classical
    let S : Finset A := (Finset.univ.biUnion fun r : Fin q => (β.repr (v r)).support) ∪
      (β.repr u).support
    have hsup : ∀ w : G, (β.repr w).support ⊆ S →
        (∑ s ∈ extSupp (Finset.univ.biUnion fun r => (β.repr (Function.update v k w r)).support) q,
          detCoeff β s (Function.update v k w) • F s) =
        ∑ s ∈ extSupp S q, detCoeff β s (Function.update v k w) • F s := fun w hw => by
      refine Finset.sum_subset (fun s hs => (mem_extSupp S q s).mpr fun i => ?_)
        (fun s _ hns => by rw [detCoeff_eq_zero_of_notMem β s _ hns, zero_smul])
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ((mem_extSupp _ q s).mp hs i)
      by_cases hrk : r = k
      · subst hrk; rw [Function.update_self] at hr; exact hw hr
      · rw [Function.update_of_ne hrk] at hr
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩)
    have hu : (β.repr u).support ⊆ S := Finset.subset_union_right
    have hcu : (β.repr (c • u)).support ⊆ S := fun x hx => by
      rw [map_smul] at hx; exact hu (Finsupp.support_smul hx)
    rw [hsup (c • u) hcu, hsup u hu, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1
    simp only [detCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_smul_comm]; congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have heq_p : ∀ w, (∏ x ∈ Finset.univ.erase k, β.repr (Function.update v k w x) (s.1 (σ x))) =
        ∏ x ∈ Finset.univ.erase k, β.repr (v x) (s.1 (σ x)) := fun w =>
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [heq_p, Function.update_self, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  map_eq_zero_of_eq' v i j hij hne := by
    classical
    refine Finset.sum_eq_zero fun s _ => ?_
    suffices hd : detCoeff β s v = 0 by rw [hd, zero_smul]
    dsimp only [detCoeff]
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap i j)
      (fun σ _ => ?_)
      (fun σ _ _ he => by
        have h1 : Equiv.swap i j = 1 := mul_left_cancel (he.trans (mul_one σ).symm)
        exact hne.symm (by simpa using Equiv.Perm.ext_iff.mp h1 i))
      (fun _ _ => Finset.mem_univ _)
      (fun σ _ => by ext x; simp [mul_assoc])
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap i j) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one]
    have hprod : (∏ r : Fin q, β.repr (v r) (s.1 ((σ * Equiv.swap i j) r))) =
        ∏ r : Fin q, β.repr (v r) (s.1 (σ r)) := by
      have hbij : (∏ r : Fin q, β.repr (v r) (s.1 ((σ * Equiv.swap i j) r))) =
          ∏ r : Fin q, β.repr (v (Equiv.swap i j r)) (s.1 (σ r)) :=
        by simpa [Equiv.Perm.mul_apply] using Equiv.prod_comp (Equiv.swap i j) (fun r => β.repr (v (Equiv.swap i j r)) (s.1 (σ r)))
      rw [hbij]; refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hri : r = i
      · subst hri; simp [hij]
      · by_cases hrj : r = j
        · subst hrj; simp [hij]
        · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
    rw [hsign, hprod, neg_smul, add_neg_cancel]

lemma altFromBasis_basis {K G M A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G) {q : ℕ}
    (F : ExtIdx A q → M) (t : ExtIdx A q) :
    altFromBasis β F (fun r => β (t.1 r)) = F t := by
  classical
  change (∑ s ∈ extSupp _ q, detCoeff β s (fun r => β (t.1 r)) • F s) = F t
  by_cases h10 : (1 : K) = 0
  · have hM : ∀ m : M, m = 0 := fun m => by rw [← one_smul K m, h10, zero_smul]
    exact (hM _).trans (hM _).symm
  · have hmem : t ∈ extSupp
        (Finset.univ.biUnion fun r : Fin q => (β.repr (β (t.1 r))).support) q := by
      rw [mem_extSupp]; intro i
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
        rw [β.repr_self, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact h10⟩
    rw [Finset.sum_eq_single t]
    · rw [detCoeff_basis, if_pos rfl, one_smul]
    · intro s _ hst; rw [detCoeff_basis, if_neg hst, zero_smul]
    · intro hn; exact absurd hmem hn

lemma alt_ext_basis {K G M A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G) {q : ℕ}
    {φ₁ φ₂ : AlternatingMap K G M (Fin q)}
    (h : ∀ t : ExtIdx A q, φ₁ (fun r => β (t.1 r)) = φ₂ (fun r => β (t.1 r))) :
    φ₁ = φ₂ := by
  classical
  have hall_idx : ∀ f : Fin q → A, φ₁ (fun r => β (f r)) = φ₂ (fun r => β (f r)) := fun f => by
    by_cases hinj : Function.Injective f
    · let S : Finset A := Finset.univ.image f
      have hcard : S.card = q := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let iso : Fin q ≃o S := S.orderIsoOfFin hcard
      let t : ExtIdx A q := ⟨fun r => (iso r).1, fun r₁ r₂ hr => iso.strictMono hr⟩
      let σf : Fin q → Fin q := fun r =>
        iso.symm ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      have hσ_inj : Function.Injective σf := fun r₁ r₂ he =>
        hinj (congrArg Subtype.val (iso.symm.injective he))
      let σ : Equiv.Perm (Fin q) := Equiv.ofBijective σf
        ((Finite.injective_iff_bijective).mp hσ_inj)
      have hcomp : (fun r => β (f r)) = (fun r => β (t.1 r)) ∘ σ := funext fun r => by
        change β (f r) = β (iso (iso.symm ⟨f r, _⟩)).1
        rw [OrderIso.apply_symm_apply]
      rw [hcomp, φ₁.map_perm, φ₂.map_perm, h t]
    · have hex : ∃ i j : Fin q, f i = f j ∧ i ≠ j := by
        by_contra h0; apply hinj; intro i j hij
        exact Classical.not_not.mp fun hne => h0 ⟨i, j, hij, hne⟩
      rcases hex with ⟨i, j, hij, hne⟩
      rw [φ₁.map_eq_zero_of_eq _ (congrArg β hij) hne,
        φ₂.map_eq_zero_of_eq _ (congrArg β hij) hne]
  ext v
  have hslot : ∀ (m : ℕ) (hm : m ≤ q) (w : Fin q → G),
      (∀ r : Fin q, m ≤ r.1 → ∃ a : A, w r = β a) → φ₁ w = φ₂ w := by
    intro m; induction m with
    | zero =>
        intro _ w hw
        choose f hf using fun r : Fin q => hw r (Nat.zero_le r.1)
        have hwe : w = fun r => β (f r) := funext hf
        rw [hwe]; exact hall_idx f
    | succ m ihm =>
        intro hm w hw
        let k : Fin q := ⟨m, hm⟩
        have hwk : w k = ∑ a ∈ (β.repr (w k)).support, (β.repr (w k) a) • β a :=
          (β.linearCombination_repr (w k)).symm
        have hu : w = Function.update w k (∑ a ∈ (β.repr (w k)).support, (β.repr (w k) a) • β a) :=
          by rw [← hwk, Function.update_eq_self]
        have hms : ∀ (φ : AlternatingMap K G M (Fin q)) (S : Finset A) (F : A → G),
            φ (Function.update w k (∑ a ∈ S, F a)) = ∑ a ∈ S, φ (Function.update w k (F a)) :=
          fun φ S F => by
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S hni ih => rw [Finset.sum_insert hni, φ.map_update_add, Finset.sum_insert hni, ih]
        rw [hu, hms φ₁, hms φ₂]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [φ₁.map_update_smul, φ₂.map_update_smul]
        refine congrArg _ (ihm (le_of_lt hm) (Function.update w k (β a)) fun r hr => ?_)
        by_cases hrk : r = k
        · subst hrk; exact ⟨a, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hrk]
          exact hw r (by have : r.1 ≠ m := fun e => hrk (Fin.ext e); omega)
  exact hslot q (le_refl q) v (fun r hr => absurd hr (not_le.mpr r.2))

lemma altFromBasis_eq_self {K G M A : Type} [CommRing K] [AddCommGroup G] [Module K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G) {q : ℕ}
    (φ : AlternatingMap K G M (Fin q)) :
    altFromBasis β (fun t : ExtIdx A q => φ (fun r => β (t.1 r))) = φ :=
  alt_ext_basis β fun t => altFromBasis_basis β _ t

noncomputable def sectAlt {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (q : ℕ)
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) :
    HochschildCochain K (UniversalEnvelopingAlgebra K G) q where
  toFun x := by
    classical
    exact ∑ s ∈ extSupp (Finset.univ.biUnion fun r : Fin q => (coordGen β (x r)).support) q,
      (∏ r : Fin q, coordGen β (x r) (s.1 r)) • f (fun r => β (s.1 r))
  map_update_add' x k u₁ u₂ := by
    classical
    let S : Finset A := (Finset.univ.biUnion fun r : Fin q => (coordGen β (x r)).support) ∪
      (coordGen β u₁).support ∪ (coordGen β u₂).support
    have hsup : ∀ w, (coordGen β w).support ⊆ S →
        (∑ s ∈ extSupp (Finset.univ.biUnion fun r =>
            (coordGen β (Function.update x k w r)).support) q,
          (∏ r : Fin q, coordGen β (Function.update x k w r) (s.1 r)) • f (fun r => β (s.1 r))) =
        ∑ s ∈ extSupp S q,
          (∏ r : Fin q, coordGen β (Function.update x k w r) (s.1 r)) • f (fun r => β (s.1 r)) :=
      fun w hw => by
        refine Finset.sum_subset (fun s hs => (mem_extSupp S q s).mpr fun i => ?_)
          (fun s _ hns => ?_)
        · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ((mem_extSupp _ q s).mp hs i)
          by_cases hrk : r = k
          · subst hrk; rw [Function.update_self] at hr; exact hw hr
          · rw [Function.update_of_ne hrk] at hr
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩))
        · rw [mem_extSupp] at hns
          have hex : ∃ i : Fin q, coordGen β (Function.update x k w i) (s.1 i) = 0 := by
            by_contra h0; apply hns; intro i
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr
              fun hi => h0 ⟨i, hi⟩⟩
          rcases hex with ⟨i, hi⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
    have h1 : (coordGen β u₁).support ⊆ S :=
      fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
    have h2 : (coordGen β u₂).support ⊆ S := Finset.subset_union_right
    have h12 : (coordGen β (u₁ + u₂)).support ⊆ S := fun a ha => by
      rw [coordGen_add, Finsupp.mem_support_iff, Finsupp.add_apply] at ha
      by_cases ha1 : coordGen β u₁ a = 0
      · exact h2 (Finsupp.mem_support_iff.mpr fun ha2 => ha (by rw [ha1, ha2, add_zero]))
      · exact h1 (Finsupp.mem_support_iff.mpr ha1)
    rw [hsup (u₁ + u₂) h12, hsup u₁ h1, hsup u₂ h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← add_smul]; congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have hp : ∀ w, (∏ r ∈ Finset.univ.erase k, coordGen β (Function.update x k w r) (s.1 r)) =
        ∏ r ∈ Finset.univ.erase k, coordGen β (x r) (s.1 r) := fun w =>
      Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    simp only [hp, Function.update_self, coordGen_add, Finsupp.add_apply, mul_add]
  map_update_smul' x k c u := by
    classical
    let S : Finset A := (Finset.univ.biUnion fun r : Fin q => (coordGen β (x r)).support) ∪
      (coordGen β u).support
    have hsup : ∀ w, (coordGen β w).support ⊆ S →
        (∑ s ∈ extSupp (Finset.univ.biUnion fun r =>
            (coordGen β (Function.update x k w r)).support) q,
          (∏ r : Fin q, coordGen β (Function.update x k w r) (s.1 r)) • f (fun r => β (s.1 r))) =
        ∑ s ∈ extSupp S q,
          (∏ r : Fin q, coordGen β (Function.update x k w r) (s.1 r)) • f (fun r => β (s.1 r)) :=
      fun w hw => by
        refine Finset.sum_subset (fun s hs => (mem_extSupp S q s).mpr fun i => ?_)
          (fun s _ hns => ?_)
        · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ((mem_extSupp _ q s).mp hs i)
          by_cases hrk : r = k
          · subst hrk; rw [Function.update_self] at hr; exact hw hr
          · rw [Function.update_of_ne hrk] at hr
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩)
        · rw [mem_extSupp] at hns
          have hex : ∃ i : Fin q, coordGen β (Function.update x k w i) (s.1 i) = 0 := by
            by_contra h0; apply hns; intro i
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr
              fun hi => h0 ⟨i, hi⟩⟩
          rcases hex with ⟨i, hi⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
    have hu : (coordGen β u).support ⊆ S := Finset.subset_union_right
    have hcu : (coordGen β (c • u)).support ⊆ S := fun a ha => by
      rw [coordGen_smul] at ha; exact hu (Finsupp.support_smul ha)
    rw [hsup (c • u) hcu, hsup u hu, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have hp : ∀ w, (∏ r ∈ Finset.univ.erase k, coordGen β (Function.update x k w r) (s.1 r)) =
        ∏ r ∈ Finset.univ.erase k, coordGen β (x r) (s.1 r) := fun w =>
      Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    simp only [hp, Function.update_self, coordGen_smul, Finsupp.smul_apply, smul_eq_mul]
    ring

lemma altUea_sectAlt {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    ∀ (q : ℕ) (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)),
      altUea q (sectAlt β q f) = f
  | 0, f => alt_ext_basis β fun t => by
      classical
      dsimp only [altUea, sectAlt, shIter_alt, shIter_alt_aux, evalZeroH, hCast, LinearMap.id_apply, LinearMap.compAlternatingMap_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hmem : t ∈ extSupp (∅ : Finset A) 0 := (mem_extSupp _ 0 t).mpr fun i => Fin.elim0 i
      exact (Finset.sum_eq_single t (fun s _ h => absurd (extIdx_zero_unique s t) h)
        (fun h => absurd hmem h)).trans (one_smul K _)
  | q + 1, f => alt_ext_basis β fun t => by
      classical
      by_cases h10 : (1 : K) = 0
      · have h0 : ∀ u : UniversalEnvelopingAlgebra K G, u = 0 := fun u => by
          rw [← one_smul K u, h10, zero_smul]
        exact (h0 _).trans (h0 _).symm
      let a₀ := t.1 0
      let t' : ExtIdx A q := ⟨Fin.tail t.1, fun i j h => t.2 (Fin.succ_lt_succ_iff.mpr h)⟩
      let u₀ := UniversalEnvelopingAlgebra.ι K (β a₀)
      have hsh_gt : ∀ y : Fin q → UniversalEnvelopingAlgebra K G,
          (∀ r : Fin q, ∃ c : A, a₀ < c ∧ y r = UniversalEnvelopingAlgebra.ι K (β c)) →
          shMap u₀ (sectAlt β (q + 1) f) y = sectAlt β q (ceInt (β a₀) f) y := by
        intro y hy
        choose cy hlt hyeq using hy
        change (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • sectAlt β (q + 1) f (k.insertNth u₀ y)) = _
        rw [Fin.sum_univ_succ]
        have hrest : ∀ j : Fin q, sectAlt β (q + 1) f (j.succ.insertNth u₀ y) = 0 := fun j => by
          let zq : Fin q := ⟨0, lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases h1 : s.1 0 = cy zq
          · by_cases h2 : s.1 j.succ = a₀
            · exact absurd (h1 ▸ h2 ▸ s.2 (Fin.succ_pos j)) (not_lt.mpr (le_of_lt (hlt zq)))
            · have hz : coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G)
                  j.succ u₀ y) j.succ) (s.1 j.succ) = 0 := by
                rw [Fin.insertNth_apply_same]; dsimp only [u₀]
                rw [coordGen_ι_basis, Finsupp.single_eq_of_ne h2]
              rw [Finset.prod_eq_zero (Finset.mem_univ j.succ) hz, zero_smul]
          · have hy0 : (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G) j.succ u₀ y) 0 =
                y zq := by
              have hsz : j.succ.succAbove zq = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
              rw [← hsz, Fin.insertNth_apply_succAbove]
            have hz : coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G)
                j.succ u₀ y) 0) (s.1 0) = 0 := by
              rw [hy0, hyeq zq, coordGen_ι_basis, Finsupp.single_eq_of_ne h1]
            rw [Finset.prod_eq_zero (Finset.mem_univ 0) hz, zero_smul]
        simp only [hrest, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
          one_smul]
        let Sy : Finset A := Finset.univ.biUnion fun r : Fin q => (coordGen β (y r)).support
        let S0 : Finset A := Finset.univ.biUnion fun r : Fin (q + 1) =>
          (coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G) 0 u₀ y) r)).support
        change (∑ s ∈ extSupp S0 (q + 1),
            (∏ r : Fin (q + 1), coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G) 0 u₀ y) r) (s.1 r)) •
              f (fun r => β (s.1 r))) =
          ∑ s' ∈ extSupp Sy q,
            (∏ r : Fin q, coordGen β (y r) (s'.1 r)) • f (Fin.cons (β a₀) (fun r => β (s'.1 r)))
        have hfilt : (∑ s ∈ extSupp S0 (q + 1),
            (∏ r : Fin (q + 1), coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G) 0 u₀ y) r) (s.1 r)) •
              f (fun r => β (s.1 r))) =
            ∑ s ∈ (extSupp S0 (q + 1)).filter (fun s => s.1 0 = a₀),
              (∏ r : Fin q, coordGen β (y r) (s.1 r.succ)) • f (fun r => β (s.1 r)) := by
          rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun s _ hns => by
            simp only [Finset.mem_filter, not_and] at hns
            by_cases hm : s ∈ extSupp S0 (q + 1)
            · have hne := hns hm
              rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by
                rw [Fin.insertNth_apply_same, coordGen_ι_basis, Finsupp.single_eq_of_ne hne]), zero_smul]
            · exact absurd hm (not_not.mpr (by exact False.elim (by tauto))))]
          refine Finset.sum_congr rfl fun s hs => congrArg (· • _) ?_
          rw [Fin.prod_univ_succ, Fin.insertNth_apply_same, (Finset.mem_filter.mp hs).2]
          simp only [u₀, coordGen_ι_basis, Finsupp.single_eq_same, one_mul]
          exact Finset.prod_congr rfl fun r _ => rfl
        rw [hfilt]
        have hSy_gt : ∀ s' ∈ extSupp Sy q, ∀ r : Fin q, a₀ < s'.1 r := fun s' hs' r => by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((mem_extSupp Sy q s').mp hs' r)
          rw [hyeq i, coordGen_ι_basis, Finsupp.mem_support_iff] at hi
          by_cases he : s'.1 r = cy i
          · rw [he]; exact hlt i
          · exact absurd (Finsupp.single_eq_of_ne he) hi
        symm
        refine Finset.sum_bij
          (fun s' hs' => consExt a₀ s' (hSy_gt s' hs'))
          (fun s' hs' => by
            rw [Finset.mem_filter, mem_extSupp]
            refine ⟨fun i => Fin.cases ?_ (fun r => ?_) i, rfl⟩
            · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by
                change a₀ ∈ (coordGen β ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K G) 0 u₀ y) 0)).support
                rw [Fin.insertNth_apply_same, coordGen_ι_basis, Finsupp.mem_support_iff, Finsupp.single_eq_same]
                exact h10⟩
            · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ((mem_extSupp Sy q s').mp hs' r)
              exact Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ j.succ, hj⟩)
          (fun s₁ _ s₂ _ he => Subtype.ext (funext fun r =>
            congrArg (fun s : ExtIdx A (q + 1) => s.1 r.succ) he))
          (fun s hs => by
            rcases Finset.mem_filter.mp hs with ⟨hs0, hsa⟩
            let s' : ExtIdx A q := ⟨Fin.tail s.1, fun i j h => s.2 (Fin.succ_lt_succ_iff.mpr h)⟩
            have hmem' : s' ∈ extSupp Sy q := (mem_extSupp Sy q s').mpr fun r => by
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((mem_extSupp S0 (q + 1) s).mp hs0 r.succ)
              refine Fin.cases ?_ (fun j hj => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩) i hi
              intro hi0
              have he : s.1 r.succ = a₀ := by
                by_contra hne
                rw [Fin.insertNth_apply_same, coordGen_ι_basis,
                  Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hi0
                exact hi0 rfl
              exact absurd (hsa ▸ s.2 (Fin.succ_pos r)) (by rw [he]; exact lt_irrefl _)
            exact ⟨s', hmem', Subtype.ext (funext fun i => Fin.cases hsa.symm (fun _ => rfl) i)⟩)
          (fun s' _ => by
            congr 2; funext i; exact Fin.cases rfl (fun _ => rfl) i)
      have hiter_eq : ∀ (m r : ℕ) (b : Fin m → UniversalEnvelopingAlgebra K G)
          (g₁ g₂ : HochschildCochain K (UniversalEnvelopingAlgebra K G) (r + m)),
          (∀ i : Fin m, ∃ c : A, a₀ < c ∧ b i = UniversalEnvelopingAlgebra.ι K (β c)) →
          (∀ z : Fin (r + m) → UniversalEnvelopingAlgebra K G,
            (∀ k, ∃ c : A, a₀ < c ∧ z k = UniversalEnvelopingAlgebra.ι K (β c)) → g₁ z = g₂ z) →
          ∀ y : Fin r → UniversalEnvelopingAlgebra K G,
            (∀ k, ∃ c : A, a₀ < c ∧ y k = UniversalEnvelopingAlgebra.ι K (β c)) →
            shIter r m b g₁ y = shIter r m b g₂ y := by
        intro m; induction m with
        | zero => intro r _ g₁ g₂ _ hg y hy; exact hg y hy
        | succ m ihm =>
            intro r b g₁ g₂ hb hg y hy
            change (∑ k : Fin (r + 1), ((-1 : ℤ) ^ k.1) •
                shIter (r + 1) m (Fin.init b) (hCast _ g₁) (k.insertNth (b (Fin.last m)) y)) =
              ∑ k : Fin (r + 1), ((-1 : ℤ) ^ k.1) •
                shIter (r + 1) m (Fin.init b) (hCast _ g₂) (k.insertNth (b (Fin.last m)) y)
            refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
            have hca : r + (m + 1) = r + 1 + m := by omega
            refine ihm (r + 1) (Fin.init b) (hCast hca g₁) (hCast hca g₂) (fun i => hb i.castSucc)
              (fun z hz => by
                simp only [hCast_apply]
                exact hg (z ∘ Fin.cast hca) fun j => hz (Fin.cast hca j)) _ fun j => ?_
            by_cases hjk : j = k
            · subst hjk; rw [Fin.insertNth_apply_same]; exact hb (Fin.last m)
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
              rw [Fin.insertNth_apply_succAbove]; exact hy i
      have hcons_t : (fun i : Fin (q + 1) => UniversalEnvelopingAlgebra.ι K (β (t.1 i))) =
          Fin.cons u₀ (fun j : Fin q => UniversalEnvelopingAlgebra.ι K (β (t'.1 j))) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      rw [altUea_apply, hcons_t, shIter_cons q 0 u₀,
        hiter_eq q 0 _ _ (hCast (Nat.zero_add q).symm (sectAlt β q (ceInt (β a₀) f)))
          (fun j => ⟨t'.1 j, t.2 (Fin.succ_pos j), rfl⟩)
          (fun z hz => by
            have hsc : ∀ (q' : ℕ) (hq : q' = q) (w : Fin q' → UniversalEnvelopingAlgebra K G),
                (∀ j, ∃ a, a₀ < a ∧ w j = UniversalEnvelopingAlgebra.ι K (β a)) →
                shMap u₀ (hCast (congrArg (· + 1) hq.symm) (sectAlt β (q + 1) f)) w =
                  hCast hq.symm (sectAlt β q (ceInt (β a₀) f)) w := by
              rintro _ rfl w hw; simpa only [hCast_rfl] using hsh_gt w hw
            rw [hCast_hCast]; exact hsc (0 + q) (Nat.zero_add q) z hz)
          Fin.elim0 (fun k => Fin.elim0 k)]
      rw [← altUea_apply]
      rw [altUea_sectAlt β q (ceInt (β a₀) f)]
      change f (Fin.cons (β a₀) (fun j => β (t'.1 j))) = f (fun i => β (t.1 i))
      congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

abbrev KMod (K G A : Type) [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A] (q : ℕ) :
    Type :=
  (ExtIdx A q × Mono A) →₀ UniversalEnvelopingAlgebra K G

noncomputable def kMulLeft {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] {q : ℕ} (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    KMod K G A q :=
  z.sum fun sm w => Finsupp.single sm (u * w)

noncomputable def kMulRight {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) {q : ℕ} (z : KMod K G A q)
    (v : UniversalEnvelopingAlgebra K G) : KMod K G A q :=
  z.sum fun sm w =>
    (pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => Finsupp.single (sm.1, m') (r • w)

lemma kMulLeft_add {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u : UniversalEnvelopingAlgebra K G) (z₁ z₂ : KMod K G A q) :
    kMulLeft u (z₁ + z₂) = kMulLeft u z₁ + kMulLeft u z₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add, Finsupp.single_add])

lemma kMulLeft_zero {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u : UniversalEnvelopingAlgebra K G) : kMulLeft u (0 : KMod K G A q) = 0 :=
  Finsupp.sum_zero_index

lemma kMulLeft_add_left {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u₁ u₂ : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    kMulLeft (u₁ + u₂) z = kMulLeft u₁ z + kMulLeft u₂ z := by
  simp only [kMulLeft, add_mul, Finsupp.single_add, Finsupp.sum_add]

lemma kMulLeft_smul_left {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (r : K) (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    kMulLeft (r • u) z = r • kMulLeft u z := by
  simp only [kMulLeft, smul_mul_assoc, Finsupp.smul_sum, Finsupp.smul_single]

lemma kMulLeft_smul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u : UniversalEnvelopingAlgebra K G) (r : K) (z : KMod K G A q) :
    kMulLeft u (r • z) = r • kMulLeft u z := by
  unfold kMulLeft
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [Finsupp.smul_single, mul_smul_comm]

lemma kMulLeft_single {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u w : UniversalEnvelopingAlgebra K G) (sm : ExtIdx A q × Mono A) :
    kMulLeft u (Finsupp.single sm w) = Finsupp.single sm (u * w) :=
  Finsupp.sum_single_index (by simp)

lemma kMulLeft_one {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (z : KMod K G A q) : kMulLeft 1 z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero]
  | add z₁ z₂ h₁ h₂ => rw [kMulLeft_add, h₁, h₂]
  | single sm w => rw [kMulLeft_single, one_mul]

lemma kMulLeft_mul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (u₁ u₂ : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    kMulLeft (u₁ * u₂) z = kMulLeft u₁ (kMulLeft u₂ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulLeft_add, h₁, h₂]
  | single sm w => simp only [kMulLeft_single, mul_assoc]

lemma kMulRight_zero {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (v : UniversalEnvelopingAlgebra K G) :
    kMulRight β (0 : KMod K G A q) v = 0 := Finsupp.sum_zero_index

lemma kMulRight_add {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (z₁ z₂ : KMod K G A q) (v : UniversalEnvelopingAlgebra K G) :
    kMulRight β (z₁ + z₂) v = kMulRight β z₁ v + kMulRight β z₂ v :=
  Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum])
    (fun _ _ _ => by simp [smul_add, Finsupp.single_add, Finsupp.sum_add])

lemma kMulRight_smul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (c : K) (z : KMod K G A q)
    (v : UniversalEnvelopingAlgebra K G) :
    kMulRight β (c • z) v = c • kMulRight β z v := by
  unfold kMulRight
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum]), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun sm _ => ?_
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun m' _ => by rw [Finsupp.smul_single, smul_comm]

lemma kMulRight_add_right {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (z : KMod K G A q)
    (v₁ v₂ : UniversalEnvelopingAlgebra K G) :
    kMulRight β z (v₁ + v₂) = kMulRight β z v₁ + kMulRight β z v₂ := by
  simp only [kMulRight, mul_add, map_add]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun sm _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul, Finsupp.single_add])

lemma kMulRight_smul_right {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (z : KMod K G A q) (c : K)
    (v : UniversalEnvelopingAlgebra K G) :
    kMulRight β z (c • v) = c • kMulRight β z v := by
  unfold kMulRight
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun sm _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun m' r => by rw [Finsupp.smul_single, smul_eq_mul, smul_smul]

lemma kMulRight_single {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (s : ExtIdx A q) (m : Mono A)
    (w v : UniversalEnvelopingAlgebra K G) :
    kMulRight β (Finsupp.single (s, m) w) v =
      (pbwEquiv β (monoToU β m * v)).sum fun m' r => Finsupp.single (s, m') (r • w) :=
  Finsupp.sum_single_index (by simp [Finsupp.sum])

lemma kMulRight_one {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (z : KMod K G A q) : kMulRight β z 1 = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact kMulRight_zero β 1
  | add z₁ z₂ h₁ h₂ => rw [kMulRight_add, h₁, h₂]
  | single sm w =>
      rw [kMulRight_single, mul_one, pbwEquiv_mono, Finsupp.sum_single_index (by simp), one_smul]

lemma kMulLeft_kMulRight {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (u v : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    kMulLeft u (kMulRight β z v) = kMulRight β (kMulLeft u z) v := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero, kMulRight_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulRight_add, kMulLeft_add, h₁, h₂]
  | single sm w =>
      rw [kMulLeft_single, kMulRight_single, kMulRight_single]
      let fL : KMod K G A q →+ KMod K G A q := ⟨⟨kMulLeft u, kMulLeft_zero u⟩, kMulLeft_add u⟩
      exact (map_finsuppSum fL _ _).trans
        (Finsupp.sum_congr fun m' _ => by dsimp [fL]; rw [kMulLeft_single, mul_smul_comm])

lemma kMulRight_mul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (z : KMod K G A q)
    (v₁ v₂ : UniversalEnvelopingAlgebra K G) :
    kMulRight β (kMulRight β z v₁) v₂ = kMulRight β z (v₁ * v₂) := by
  have hpbw_expand : ∀ y : UniversalEnvelopingAlgebra K G,
      (pbwEquiv β y).sum (fun m' r => r • monoToU β m') = y := fun y =>
    (pbwEquiv β).left_inv y
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulRight_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulRight_add, h₁, h₂]
  | single sm w =>
      let fR : KMod K G A q →+ KMod K G A q :=
        ⟨⟨fun t => kMulRight β t v₂, kMulRight_zero β v₂⟩, fun t₁ t₂ => kMulRight_add β t₁ t₂ v₂⟩
      rw [kMulRight_single, kMulRight_single]
      have h1 : fR ((pbwEquiv β (monoToU β sm.2 * v₁)).sum fun m' r =>
          Finsupp.single (sm.1, m') (r • w)) =
          (pbwEquiv β (monoToU β sm.2 * v₁)).sum fun m' r =>
            kMulRight β (Finsupp.single (sm.1, m') (r • w)) v₂ :=
        map_finsuppSum fR _ _
      change fR _ = _; rw [h1]
      have hexp : monoToU β sm.2 * (v₁ * v₂) =
          ((pbwEquiv β (monoToU β sm.2 * v₁)).sum fun m' r => r • monoToU β m') * v₂ := by
        rw [hpbw_expand, mul_assoc]
      rw [hexp, Finsupp.sum_mul, map_finsuppSum,
        Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul, Finsupp.single_add])]
      refine Finsupp.sum_congr fun m' _ => ?_
      rw [kMulRight_single, smul_mul_assoc, map_smul,
        Finsupp.sum_smul_index' (fun _ => by simp)]
      exact Finsupp.sum_congr fun m'' _ => by simp only [smul_eq_mul, smul_smul, mul_comm]

noncomputable def kGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    {q : ℕ} (s : ExtIdx A q) : KMod K G A q :=
  Finsupp.single (s, emptyMono A) 1

lemma kSingle_eq_bimod {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ} (s : ExtIdx A q) (m : Mono A)
    (u : UniversalEnvelopingAlgebra K G) :
    kMulLeft u (kMulRight β (kGen s) (monoToU β m)) = Finsupp.single (s, m) u := by
  have hm0 : monoToU β (emptyMono A) = 1 := rfl
  rw [kGen, kMulRight_single, hm0, one_mul, pbwEquiv_mono, Finsupp.sum_single_index (by simp),
    one_smul, kMulLeft_single, mul_one]

noncomputable def kBimodLift {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) {q₁ q₂ : ℕ}
    (F : ExtIdx A q₁ → KMod K G A q₂) : KMod K G A q₁ →ₗ[K] KMod K G A q₂ where
  toFun z := z.sum fun sm u => kMulLeft u (kMulRight β (F sm.1) (monoToU β sm.2))
  map_add' z₁ z₂ := Finsupp.sum_add_index' (fun _ => by simp [kMulLeft])
    (fun _ _ _ => kMulLeft_add_left _ _ _)
  map_smul' r z := by
    rw [Finsupp.sum_smul_index' (fun _ => by simp [kMulLeft]), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => kMulLeft_smul_left r _ _

lemma kBimodLift_kGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q₁ q₂ : ℕ} (F : ExtIdx A q₁ → KMod K G A q₂) (s : ExtIdx A q₁) :
    kBimodLift β F (kGen s) = F s := by
  dsimp only [kBimodLift, kGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by simp [kMulLeft])]
  have hm0 : monoToU β (emptyMono A) = 1 := rfl
  rw [hm0, kMulRight_one, kMulLeft_one]

lemma kBimodLift_mulLeft {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q₁ q₂ : ℕ} (F : ExtIdx A q₁ → KMod K G A q₂)
    (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q₁) :
    kBimodLift β F (kMulLeft u z) = kMulLeft u (kBimodLift β F z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂]
  | single sm w =>
      rw [kMulLeft_single]
      dsimp only [kBimodLift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp [kMulLeft]),
        Finsupp.sum_single_index (by simp [kMulLeft]), kMulLeft_mul]

lemma kBimodLift_mulRight {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q₁ q₂ : ℕ} (F : ExtIdx A q₁ → KMod K G A q₂)
    (z : KMod K G A q₁) (v : UniversalEnvelopingAlgebra K G) :
    kBimodLift β F (kMulRight β z v) = kMulRight β (kBimodLift β F z) v := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulRight_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulRight_add, map_add, h₁, h₂]
  | single sm w =>
      rw [kMulRight_single, map_finsuppSum]
      change _ = kMulRight β ((Finsupp.single sm w).sum _) v
      rw [Finsupp.sum_single_index (by simp [kMulLeft]), ← kMulLeft_kMulRight, kMulRight_mul]
      have hexp : monoToU β sm.2 * v =
          (pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => r • monoToU β m' :=
        ((pbwEquiv β).left_inv _).symm
      conv_rhs => rw [hexp]
      have hsumR : kMulRight β (F sm.1)
          ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => r • monoToU β m') =
          (pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r =>
            r • kMulRight β (F sm.1) (monoToU β m') := by
        let gR : UniversalEnvelopingAlgebra K G →ₗ[K] KMod K G A q₂ :=
          ⟨⟨fun y => kMulRight β (F sm.1) y, kMulRight_add_right β _⟩,
            fun c y => kMulRight_smul_right β _ c y⟩
        change gR _ = _; rw [map_finsuppSum]; exact Finsupp.sum_congr fun _ _ => map_smul gR _ _
      let gL : KMod K G A q₂ →ₗ[K] KMod K G A q₂ :=
        ⟨⟨kMulLeft w, kMulLeft_add w⟩, kMulLeft_smul w⟩
      rw [hsumR]
      change _ = gL _; rw [map_finsuppSum]
      refine Finsupp.sum_congr fun m' _ => ?_
      dsimp only [kBimodLift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp [kMulLeft]), kMulLeft_smul_left]; exact (kMulLeft_smul _ _ _).symm

noncomputable def kWedge {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) : AlternatingMap K G (KMod K G A q) (Fin q) :=
  altFromBasis β kGen

noncomputable def dKGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) : (q : ℕ) → ExtIdx A (q + 1) → KMod K G A q
  | 0, s =>
      let u := UniversalEnvelopingAlgebra.ι K (β (s.1 0))
      kMulLeft u (kGen (emptyExt A)) - kMulRight β (kGen (emptyExt A)) u
  | k + 1, s =>
      (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
        (kMulLeft (UniversalEnvelopingAlgebra.ι K (β (s.1 i))) (kGen (remExt i s)) -
          kMulRight β (kGen (remExt i s)) (UniversalEnvelopingAlgebra.ι K (β (s.1 i))))) +
      (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
        ((-1 : ℤ) ^ (i.1 + j.1.1)) •
          kWedge β (k + 1) (insertBracket i j.1 j.2 (fun r => β (s.1 r))))

noncomputable def dK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) : KMod K G A (q + 1) →ₗ[K] KMod K G A q :=
  kBimodLift β (dKGen β q)

noncomputable def epsK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) : KMod K G A 0 →ₗ[K] UniversalEnvelopingAlgebra K G where
  toFun z := z.sum fun sm u => u * monoToU β sm.2
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r z := by
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => smul_mul_assoc r _ _

noncomputable def etaK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A] :
    UniversalEnvelopingAlgebra K G →ₗ[K] KMod K G A 0 :=
  Finsupp.lsingle (emptyExt A, emptyMono A)

lemma epsK_dK_zero {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (z : KMod K G A 1) : epsK β (dK β 0 z) = 0 := by
  have heps_lr : ∀ (u v : UniversalEnvelopingAlgebra K G) (w : KMod K G A 0),
      epsK β (kMulLeft u (kMulRight β w v)) = u * epsK β w * v := fun u v w => by
    induction w using Finsupp.induction_linear with
    | zero => simp [kMulRight_zero, kMulLeft_zero]
    | add w₁ w₂ h₁ h₂ => simp only [kMulRight_add, kMulLeft_add, map_add, h₁, h₂, mul_add, add_mul]
    | single sm y =>
        rw [kMulRight_single]
        let kL : KMod K G A 0 →ₗ[K] KMod K G A 0 :=
          { toFun := kMulLeft u, map_add' := kMulLeft_add u, map_smul' := fun r z => kMulLeft_smul u r z }
        let gL : KMod K G A 0 →ₗ[K] UniversalEnvelopingAlgebra K G := (epsK β).comp kL
        change gL _ = u * ((Finsupp.single sm y).sum fun p w => w * monoToU β p.2) * v
        rw [map_finsuppSum gL, Finsupp.sum_single_index (zero_mul _)]
        have hsum : ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r =>
            gL (Finsupp.single (sm.1, m') (r • y))) =
            u * y * ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => r • monoToU β m') := by
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun m' _ => ?_
          change epsK β (kMulLeft u (Finsupp.single (sm.1, m') (_ • y))) = _
          rw [kMulLeft_single]
          dsimp only [epsK, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.sum_single_index (zero_mul _), mul_smul_comm, smul_mul_assoc, mul_smul_comm]
        rw [hsum, show ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => r • monoToU β m') = monoToU β sm.2 * v from (pbwEquiv β).left_inv _]
        simp only [mul_assoc]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single sm w =>
      rw [← kSingle_eq_bimod β sm.1 sm.2 w, dK, kBimodLift_mulLeft, kBimodLift_mulRight,
        kBimodLift_kGen, heps_lr]
      have h0 : epsK β (dKGen β 0 sm.1) = 0 := by
        dsimp only [dKGen]; rw [map_sub]
        have h1 := heps_lr (UniversalEnvelopingAlgebra.ι K (β (sm.1.1 0))) 1 (kGen (emptyExt A))
        have h2 := heps_lr 1 (UniversalEnvelopingAlgebra.ι K (β (sm.1.1 0))) (kGen (emptyExt A))
        rw [kMulRight_one] at h1; rw [kMulLeft_one] at h2
        have hg : epsK β (kGen (emptyExt A)) = 1 := by
          dsimp only [epsK, kGen, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.sum_single_index (zero_mul _)]; exact mul_one 1
        simp only [h1, h2, hg, mul_one, one_mul, sub_self]
      rw [h0, mul_zero, zero_mul]

noncomputable def kPair {K G M A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G)
    (lmul : UniversalEnvelopingAlgebra K G → M →ₗ[K] M)
    (rmul : M →ₗ[K] UniversalEnvelopingAlgebra K G →ₗ[K] M)
    (hl1 : ∀ x, lmul 1 x = x)
    (hlm : ∀ u₁ u₂ x, lmul (u₁ * u₂) x = lmul u₁ (lmul u₂ x))
    (hla : ∀ u₁ u₂ x, lmul (u₁ + u₂) x = lmul u₁ x + lmul u₂ x)
    (hls : ∀ (c : K) u x, lmul (c • u) x = c • lmul u x)
    {q : ℕ} (f : AlternatingMap K G M (Fin q)) : KMod K G A q →ₗ[K] M where
  toFun z := z.sum fun sm u => lmul u (rmul (f (fun r => β (sm.1.1 r))) (monoToU β sm.2))
  map_add' _ _ := Finsupp.sum_add_index'
    (fun _ => by have := hls 0 1; simpa using this _)
    (fun _ _ _ => hla _ _ _)
  map_smul' c z := by
    let _ := hl1; let _ := hlm
    rw [Finsupp.sum_smul_index' (fun _ => by simpa using hls 0 1 _), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => hls c _ _

lemma kPair_dK {K G M A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LinearOrder A] (β : Module.Basis A K G)
    (lmul : UniversalEnvelopingAlgebra K G → M →ₗ[K] M)
    (rmul : M →ₗ[K] UniversalEnvelopingAlgebra K G →ₗ[K] M)
    (hl1 : ∀ x, lmul 1 x = x)
    (hlm : ∀ u₁ u₂ x, lmul (u₁ * u₂) x = lmul u₁ (lmul u₂ x))
    (hla : ∀ u₁ u₂ x, lmul (u₁ + u₂) x = lmul u₁ x + lmul u₂ x)
    (hls : ∀ (c : K) u x, lmul (c • u) x = c • lmul u x)
    (hr1 : ∀ x, rmul x 1 = x)
    (hrm : ∀ x v₁ v₂, rmul (rmul x v₁) v₂ = rmul x (v₁ * v₂))
    (hlr : ∀ u x v, lmul u (rmul x v) = rmul (lmul u x) v)
    (act : G →ₗ[K] Module.End K M)
    (hact : ∀ b x, act b x = lmul (UniversalEnvelopingAlgebra.ι K b) x -
      rmul x (UniversalEnvelopingAlgebra.ι K b))
    (q : ℕ) (f : AlternatingMap K G M (Fin q)) (z : KMod K G A (q + 1)) :
    kPair β lmul rmul hl1 hlm hla hls f (dK β q z) =
      kPair β lmul rmul hl1 hlm hla hls (ceDiffLin act q f) z := by
  have hP_l : ∀ {r : ℕ} (g : AlternatingMap K G M (Fin r)) u w,
      kPair β lmul rmul hl1 hlm hla hls g (kMulLeft u w) =
        lmul u (kPair β lmul rmul hl1 hlm hla hls g w) := fun g u w => by
    induction w using Finsupp.induction_linear with
    | zero => simp [kMulLeft_zero]
    | add w₁ w₂ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂]
    | single sm y =>
        rw [kMulLeft_single]
        dsimp only [kPair, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simpa using hls 0 1 _),
          Finsupp.sum_single_index (by simpa using hls 0 1 _), hlm]
  have hP_r : ∀ {r : ℕ} (g : AlternatingMap K G M (Fin r)) w v,
      kPair β lmul rmul hl1 hlm hla hls g (kMulRight β w v) =
        rmul (kPair β lmul rmul hl1 hlm hla hls g w) v := fun g w v => by
    induction w using Finsupp.induction_linear with
    | zero => simp [kMulRight_zero]
    | add w₁ w₂ h₁ h₂ => simp only [kMulRight_add, map_add, LinearMap.add_apply, h₁, h₂]
    | single sm y =>
        rw [kMulRight_single, map_finsuppSum]
        dsimp only [kPair, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simpa using hls 0 1 _), hlr, hrm]
        have hms := map_finsuppSum (rmul (lmul y (g fun i => β (sm.1.1 i))))
            (pbwEquiv β (monoToU β sm.2 * v)) (fun m' r => r • monoToU β m')
        rw [show ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' r => r • monoToU β m') = monoToU β sm.2 * v from (pbwEquiv β).left_inv _] at hms
        refine (Finsupp.sum_congr fun m' _ => ?_).trans hms.symm
        rw [Finsupp.sum_single_index (by simpa using hls 0 1 _), hls, map_smul, hlr]
  have hP_gen : ∀ {r : ℕ} (g : AlternatingMap K G M (Fin r)) (s : ExtIdx A r),
      kPair β lmul rmul hl1 hlm hla hls g (kGen s) = g (fun i => β (s.1 i)) := fun g s => by
    dsimp only [kPair, kGen, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finsupp.sum_single_index (by simpa using hls 0 1 _)]
    have hm0 : monoToU β (emptyMono A) = 1 := rfl
    rw [hm0, hr1, hl1]
  have hP_wedge : ∀ {r : ℕ} (g : AlternatingMap K G M (Fin r)) (v : Fin r → G),
      kPair β lmul rmul hl1 hlm hla hls g (kWedge β r v) = g v := fun {r} g v => by
    have heq : (kPair β lmul rmul hl1 hlm hla hls g).compAlternatingMap (kWedge β r) = g :=
      alt_ext_basis β fun s => by
        change kPair β lmul rmul hl1 hlm hla hls g (altFromBasis β kGen _) = _
        rw [altFromBasis_basis, hP_gen]
    exact congrArg (fun ψ => ψ v) heq
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single sm w =>
      rw [← kSingle_eq_bimod β sm.1 sm.2 w, dK, kBimodLift_mulLeft, kBimodLift_mulRight,
        kBimodLift_kGen, hP_l, hP_r, hP_l, hP_r, hP_gen]
      congr 2
      cases q with
      | zero =>
          dsimp only [dKGen]
          rw [map_sub, hP_l, hP_r, hP_gen, ← hact]
          congr 1; exact congrArg (fun x => act (β (sm.1.1 0)) (f x)) (funext fun i => Fin.elim0 i)
      | succ k =>
          dsimp only [dKGen]
          simp only [map_add, map_sum, map_zsmul, map_sub, hP_l, hP_r, hP_gen, hP_wedge, ← hact]
          have hce : (ceDiffLin act (k + 1) f) (fun i => β (sm.1.1 i)) =
              ceDiffEval (fun x m => act x m) (k + 1) f (fun i => β (sm.1.1 i)) := rfl
          rw [hce]; simp only [ceDiffEval, map_add, map_sum, map_zsmul]
          congr 1

noncomputable def evalK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ}
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) :
    KMod K G A q →ₗ[K] UniversalEnvelopingAlgebra K G :=
  kPair β
    (fun u => LinearMap.mulLeft K u)
    (LinearMap.mul K (UniversalEnvelopingAlgebra K G))
    one_mul mul_assoc add_mul smul_mul_assoc f

lemma evalK_dK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ)
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q))
    (z : KMod K G A (q + 1)) :
    evalK β f (dK β q z) = evalK β (ceDiffLin selfUeaAct q f) z :=
  kPair_dK β _ _ one_mul mul_assoc add_mul smul_mul_assoc mul_one
    (fun x v₁ v₂ => mul_assoc x v₁ v₂) (fun u x v => (mul_assoc u x v).symm)
    selfUeaAct (fun _ _ => rfl) q f z

lemma evalK_mulLeft {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ}
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q))
    (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    evalK β f (kMulLeft u z) = u * evalK β f z := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂, mul_add]
  | single sm w =>
      rw [kMulLeft_single]
      change (Finsupp.single sm (u * w)).sum _ = u * (Finsupp.single sm w).sum _
      change (Finsupp.single sm (u * w)).sum (fun p y => y * (f (fun i => β (p.1.1 i)) * monoToU β p.2)) =
        u * (Finsupp.single sm w).sum (fun p y => y * (f (fun i => β (p.1.1 i)) * monoToU β p.2))
      rw [Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
      exact mul_assoc u w _

lemma evalK_mulRight {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ}
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q))
    (z : KMod K G A q) (v : UniversalEnvelopingAlgebra K G) :
    evalK β f (kMulRight β z v) = evalK β f z * v := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulRight_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulRight_add, map_add, h₁, h₂, add_mul]
  | single sm w =>
      rw [kMulRight_single, map_finsuppSum]
      change _ = (Finsupp.single sm w).sum _ * v
      change _ = (Finsupp.single sm w).sum (fun p y => y * (f (fun i => β (p.1.1 i)) * monoToU β p.2)) * v
      rw [Finsupp.sum_single_index (zero_mul _)]
      change _ = w * (f (fun r => β (sm.1.1 r)) * monoToU β sm.2) * v
      rw [show w * (f (fun r => β (sm.1.1 r)) * monoToU β sm.2) * v =
          w * (f (fun r => β (sm.1.1 r)) * (monoToU β sm.2 * v)) by simp only [mul_assoc]]
      have hev : monoToU β sm.2 * v =
          (pbwEquiv β (monoToU β sm.2 * v)).sum (fun m' r => r • monoToU β m') :=
        ((pbwEquiv β).left_inv _).symm
      conv_rhs => rw [hev, Finsupp.mul_sum, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun m' _ => ?_
      change (Finsupp.single (sm.1, m') (_ • w)).sum (fun p y => y * (f (fun i => β (p.1.1 i)) * monoToU β p.2)) = _
      rw [Finsupp.sum_single_index (zero_mul _)]
      change (_ • w) * (f _ * monoToU β m') = w * (f _ * (_ • monoToU β m'))
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm]

lemma evalK_kGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) {q : ℕ}
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) (s : ExtIdx A q) :
    evalK β f (kGen s) = f (fun r => β (s.1 r)) := by
  change (Finsupp.single (s, emptyMono A) 1).sum _ = _
  change (Finsupp.single (s, emptyMono A) (1 : UniversalEnvelopingAlgebra K G)).sum
      (fun p y => y * (f (fun i => β (p.1.1 i)) * monoToU β p.2)) = _
  rw [Finsupp.sum_single_index (zero_mul _)]
  change 1 * (f _ * 1) = _; rw [mul_one, one_mul]

lemma dK_comp_zero {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) (z : KMod K G A (q + 2)) :
    dK β q (dK β (q + 1) z) = 0 := by
  classical
  let lmul : UniversalEnvelopingAlgebra K G → KMod K G A 0 →ₗ[K] KMod K G A 0 :=
    fun u => { toFun := kMulLeft u, map_add' := kMulLeft_add u, map_smul' := fun r z => kMulLeft_smul u r z }
  let rmul : KMod K G A 0 →ₗ[K] UniversalEnvelopingAlgebra K G →ₗ[K] KMod K G A 0 :=
    { toFun := fun w => { toFun := kMulRight β w, map_add' := kMulRight_add_right β w, map_smul' := kMulRight_smul_right β w }
      map_add' := fun w₁ w₂ => LinearMap.ext fun v => kMulRight_add β w₁ w₂ v
      map_smul' := fun c w => LinearMap.ext fun v => kMulRight_smul β c w v }
  let act : G →ₗ[K] Module.End K (KMod K G A 0) :=
    { toFun := fun b => lmul (UniversalEnvelopingAlgebra.ι K b) -
        rmul.flip (UniversalEnvelopingAlgebra.ι K b)
      map_add' := fun b₁ b₂ => LinearMap.ext fun w => by
        change kMulLeft (UniversalEnvelopingAlgebra.ι K (b₁ + b₂)) w -
            kMulRight β w (UniversalEnvelopingAlgebra.ι K (b₁ + b₂)) =
          (kMulLeft _ w - kMulRight β w _) + (kMulLeft _ w - kMulRight β w _)
        rw [map_add, kMulLeft_add_left, kMulRight_add_right]; abel
      map_smul' := fun c b => LinearMap.ext fun w => by
        change kMulLeft (UniversalEnvelopingAlgebra.ι K (c • b)) w -
            kMulRight β w (UniversalEnvelopingAlgebra.ι K (c • b)) =
          c • (kMulLeft _ w - kMulRight β w _)
        rw [map_smul, kMulLeft_smul_left, kMulRight_smul_right, smul_sub] }
  have hlie : ∀ (x y : G) (w : KMod K G A 0), act ⁅x, y⁆ w = act x (act y w) - act y (act x w) :=
    fun x y w => by
      have hl_sub : ∀ (u v : UniversalEnvelopingAlgebra K G) (t : KMod K G A 0),
          kMulLeft (u - v) t = kMulLeft u t - kMulLeft v t := fun u v t => by
        rw [sub_eq_add_neg, kMulLeft_add_left,
          show kMulLeft (-v) t = -kMulLeft v t by simpa using kMulLeft_smul_left (-1 : K) v t,
          ← sub_eq_add_neg]
      have hr_sub : ∀ (t : KMod K G A 0) (u v : UniversalEnvelopingAlgebra K G),
          kMulRight β t (u - v) = kMulRight β t u - kMulRight β t v := fun t u v => by
        rw [sub_eq_add_neg, kMulRight_add_right,
          show kMulRight β t (-v) = -kMulRight β t v by simpa using kMulRight_smul_right β t (-1 : K) v,
          ← sub_eq_add_neg]
      have hl_sub2 : ∀ (u : UniversalEnvelopingAlgebra K G) (t₁ t₂ : KMod K G A 0),
          kMulLeft u (t₁ - t₂) = kMulLeft u t₁ - kMulLeft u t₂ := fun u t₁ t₂ => by
        rw [sub_eq_add_neg, kMulLeft_add,
          show kMulLeft u (-t₂) = -kMulLeft u t₂ by simpa using kMulLeft_smul u (-1 : K) t₂,
          ← sub_eq_add_neg]
      have hr_sub2 : ∀ (t₁ t₂ : KMod K G A 0) (u : UniversalEnvelopingAlgebra K G),
          kMulRight β (t₁ - t₂) u = kMulRight β t₁ u - kMulRight β t₂ u := fun t₁ t₂ u => by
        rw [sub_eq_add_neg, kMulRight_add,
          show kMulRight β (-t₂) u = -kMulRight β t₂ u by simpa using kMulRight_smul β (-1 : K) t₂ u,
          ← sub_eq_add_neg]
      let ux := UniversalEnvelopingAlgebra.ι K x
      let uy := UniversalEnvelopingAlgebra.ι K y
      change kMulLeft (UniversalEnvelopingAlgebra.ι K ⁅x, y⁆) w -
          kMulRight β w (UniversalEnvelopingAlgebra.ι K ⁅x, y⁆) =
        (kMulLeft ux (kMulLeft uy w - kMulRight β w uy) -
          kMulRight β (kMulLeft uy w - kMulRight β w uy) ux) -
        (kMulLeft uy (kMulLeft ux w - kMulRight β w ux) -
          kMulRight β (kMulLeft ux w - kMulRight β w ux) uy)
      rw [uea_ι_lie, hl_sub, hr_sub, hl_sub2, hl_sub2, hr_sub2, hr_sub2]
      simp only [ux, uy, kMulLeft_mul, kMulRight_mul, kMulLeft_kMulRight]; abel
  ext ⟨t, m⟩
  let ft : AlternatingMap K G (KMod K G A 0) (Fin q) :=
    altFromBasis β fun s => if s = t then kGen (emptyExt A) else 0
  have hpair_zero : kPair β lmul rmul (fun _ => kMulLeft_one _) (fun _ _ _ => kMulLeft_mul _ _ _)
      (fun _ _ _ => kMulLeft_add_left _ _ _) (fun _ _ _ => kMulLeft_smul_left _ _ _)
      ft (dK β q (dK β (q + 1) z)) = 0 := by
    rw [kPair_dK β lmul rmul _ _ _ _ (kMulRight_one β) (kMulRight_mul β)
        (fun u x v => kMulLeft_kMulRight β u v x) act (fun _ _ => rfl),
      kPair_dK β lmul rmul _ _ _ _ (kMulRight_one β) (kMulRight_mul β)
        (fun u x v => kMulLeft_kMulRight β u v x) act (fun _ _ => rfl),
      ceDiff_comp_zero act hlie q ft]
    exact Finset.sum_eq_zero fun _ _ => by simp [lmul, kMulLeft_zero]
  have hproj : ∀ w : KMod K G A q,
      (kPair β lmul rmul (fun _ => kMulLeft_one _) (fun _ _ _ => kMulLeft_mul _ _ _)
        (fun _ _ _ => kMulLeft_add_left _ _ _) (fun _ _ _ => kMulLeft_smul_left _ _ _) ft w)
        (emptyExt A, m) = w (t, m) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single sm u =>
        dsimp only [kPair, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp [lmul, kMulLeft])]
        change (kMulLeft u (kMulRight β (altFromBasis β _ _) (monoToU β sm.2))) _ = _
        rw [altFromBasis_basis]
        by_cases hst : sm.1 = t
        · rw [if_pos hst, kSingle_eq_bimod β (emptyExt A) sm.2 u]
          rcases sm with ⟨s, m'⟩; dsimp only at hst ⊢; subst hst
          by_cases hmm : m' = m
          · subst hmm; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          · have h1 : (emptyExt A, m) ≠ (emptyExt A, m') := fun h => hmm (Prod.mk.inj h).2.symm
            have h2 : (s, m) ≠ (s, m') := fun h => hmm (Prod.mk.inj h).2.symm
            simp [h1, h2]
        · have h1 : (t, m) ≠ sm := fun h => hst (Prod.mk.inj h).1.symm
          simp [hst, kMulRight_zero, kMulLeft_zero, h1]
  rw [← hproj, hpair_zero, Finsupp.zero_apply, Finsupp.zero_apply]

noncomputable def s0KTerm {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] {q : ℕ} (s : ExtIdx A q) (m : Mono A)
    (u : UniversalEnvelopingAlgebra K G) : KMod K G A (q + 1) := by
  classical
  exact match hm : m.1 with
  | [] => 0
  | a :: rest =>
      if ha : ∀ i : Fin q, a < s.1 i then
        -Finsupp.single (consExt a s ha, ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩) u
      else 0

noncomputable def s0K {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (q : ℕ) : KMod K G A q →ₗ[K] KMod K G A (q + 1) where
  toFun z := z.sum fun sm u => s0KTerm sm.1 sm.2 u
  map_add' _ _ := Finsupp.sum_add_index'
    (fun sm => by
      dsimp only [s0KTerm]; rcases sm.2 with ⟨_ | ⟨a, r⟩, _⟩
      · rfl
      · dsimp only; split_ifs <;> simp)
    (fun sm _ _ => by
      dsimp only [s0KTerm]; rcases sm.2 with ⟨_ | ⟨a, r⟩, _⟩
      · simp
      · dsimp only; split_ifs <;> simp [Finsupp.single_add, add_comm])
  map_smul' c z := by
    rw [Finsupp.sum_smul_index' (fun sm => by
      dsimp only [s0KTerm]; rcases sm.2 with ⟨_ | ⟨a, r⟩, _⟩
      · rfl
      · dsimp only; split_ifs <;> simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun sm _ => ?_
    dsimp only [s0KTerm]; rcases sm.2 with ⟨_ | ⟨a, r⟩, _⟩
    · simp
    · dsimp only; split_ifs <;> simp [Finsupp.smul_single]

lemma s0K_mulLeft {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (q : ℕ) (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    s0K q (kMulLeft u z) = kMulLeft u (s0K q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [kMulLeft_zero]
  | add z₁ z₂ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂]
  | single sm w =>
      rw [kMulLeft_single]
      dsimp only [s0K, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by rcases sm with ⟨_, ⟨_ | _, _⟩⟩ <;> simp [s0KTerm]),
        Finsupp.sum_single_index (by rcases sm with ⟨_, ⟨_ | _, _⟩⟩ <;> simp [s0KTerm])]
      rcases sm with ⟨s, ⟨_ | ⟨a, rest⟩, hmp⟩⟩
      · simp [s0KTerm, kMulLeft_zero]
      · dsimp only [s0KTerm]; split_ifs
        · have : ∀ x : KMod K G A (q + 1), kMulLeft u (-x) = -kMulLeft u x := fun x => by
            simpa using kMulLeft_smul u (-1 : K) x
          rw [this, kMulLeft_single]
        · rw [kMulLeft_zero]

lemma s0K_support_deg {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (q d : ℕ) (z : KMod K G A q)
    (hz : ∀ sm ∈ z.support, q + sm.2.1.length ≤ d) :
    ∀ sm' ∈ (s0K q z).support, (q + 1) + sm'.2.1.length ≤ d := by
  intro sm' hsm'
  change sm' ∈ (z.sum fun sm u => s0KTerm sm.1 sm.2 u).support at hsm'
  rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hsm'
  obtain ⟨⟨s, ⟨_ | ⟨a, rest⟩, hmp⟩⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsm'
  · exact absurd rfl hne
  · dsimp only [s0KTerm] at hne
    split_ifs at hne with ha
    · rw [Finsupp.neg_apply, neg_ne_zero] at hne
      have heq : sm' = (consExt a s ha, ⟨rest, (List.pairwise_cons.mp hmp).2⟩) := by
        by_contra h; exact hne (Finsupp.single_eq_of_ne h)
      have hd := hz _ hmem
      have hd' : q + (rest.length + 1) ≤ d := hd; have hl : sm'.2.1.length = rest.length := by rw [heq]
      omega
    · exact absurd rfl hne

noncomputable def errK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) : (q : ℕ) → KMod K G A q →ₗ[K] KMod K G A q
  | 0 => (dK β 0).comp (s0K 0) + etaK.comp (epsK β) - LinearMap.id
  | r + 1 => (dK β (r + 1)).comp (s0K (r + 1)) + (s0K r).comp (dK β r) - LinearMap.id

lemma errK_deg_drop {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) (s : ExtIdx A q) (m : Mono A)
    (u : UniversalEnvelopingAlgebra K G) :
    ∀ sm' ∈ (errK β q (Finsupp.single (s, m) u)).support,
      q + sm'.2.1.length < q + m.1.length := by
  classical
  have hmem_add : ∀ {r : ℕ} {w₁ w₂ : KMod K G A r} {p} (P : ExtIdx A r × Mono A → Prop),
      (∀ x ∈ w₁.support, P x) → (∀ x ∈ w₂.support, P x) → p ∈ (w₁ + w₂).support → P p :=
    fun {r w₁ w₂ p} P h1 h2 hp => by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hp
      by_cases hx : w₁ p = 0
      · exact h2 p (Finsupp.mem_support_iff.mpr fun hy => hp (by rw [hx, hy, add_zero]))
      · exact h1 p (Finsupp.mem_support_iff.mpr hx)
  have hmem_neg : ∀ {r : ℕ} {w : KMod K G A r} {p}, p ∈ (-w).support → p ∈ w.support :=
    fun hp => by rwa [Finsupp.support_neg] at hp
  have hmem_zsmul : ∀ {r : ℕ} (n : ℤ) {w : KMod K G A r} {p},
      p ∈ (n • w).support → p ∈ w.support := fun {r} n {w p} hp => by
    by_contra h0; have hw0 : w p = 0 := Finsupp.notMem_support_iff.mp h0
    have hnw : (n • w) p = 0 := by change n • w p = 0; rw [hw0, smul_zero]
    exact (Finsupp.mem_support_iff.mp hp) hnw
  have hmem_sum : ∀ {r : ℕ} {ι : Type} (S : Finset ι) (f : ι → KMod K G A r)
      (P : ExtIdx A r × Mono A → Prop),
      (∀ i ∈ S, ∀ x ∈ (f i).support, P x) → ∀ p ∈ (∑ i ∈ S, f i).support, P p :=
    fun S f P hf p hp => by
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact hf i hi p (Finsupp.mem_support_iff.mpr hne)
  have hdK_split : ∀ (r : ℕ) (t : ExtIdx A (r + 1)) (n : Mono A)
      (w : UniversalEnvelopingAlgebra K G),
      let top : KMod K G A r :=
        -(∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.1) •
            Finsupp.single (remExt i t, ordIns (t.1 i) n) w)
      ∀ sm' ∈ (dK β r (Finsupp.single (t, n) w) - top).support,
        sm'.2.1.length ≤ n.1.length := by
    intro r t n w
    have hlow_one : ∀ (i : Fin (r + 1)),
        ∀ sm' ∈ (kMulLeft w (kMulRight β (kMulLeft (UniversalEnvelopingAlgebra.ι K (β (t.1 i)))
            (kGen (remExt i t)) -
            kMulRight β (kGen (remExt i t)) (UniversalEnvelopingAlgebra.ι K (β (t.1 i))))
          (monoToU β n)) +
          Finsupp.single (remExt i t, ordIns (t.1 i) n) w).support,
          sm'.2.1.length ≤ n.1.length := fun i => by
      have hsub : ∀ x y : KMod K G A r, kMulRight β (x - y) (monoToU β n) =
          kMulRight β x (monoToU β n) - kMulRight β y (monoToU β n) := fun x y => by
        rw [sub_eq_add_neg, kMulRight_add]
        have : kMulRight β (-y) (monoToU β n) = -kMulRight β y (monoToU β n) := by
          simpa using kMulRight_smul β (-1 : K) y (monoToU β n)
        rw [this, ← sub_eq_add_neg]
      have hsubL : ∀ x y : KMod K G A r, kMulLeft w (x - y) = kMulLeft w x - kMulLeft w y :=
        fun x y => by
          rw [sub_eq_add_neg, kMulLeft_add]
          have : kMulLeft w (-y) = -kMulLeft w y := by simpa using kMulLeft_smul w (-1 : K) y
          rw [this, ← sub_eq_add_neg]
      rw [hsub, hsubL, ← kMulLeft_kMulRight, kSingle_eq_bimod, kMulLeft_single,
        kMulRight_mul, kGen, kMulRight_single]
      have hm0 : monoToU β (emptyMono A) = 1 := rfl
      rw [hm0, one_mul, pbwEquiv_ι_mul_mono]
      let lowP := mulGen β (t.1 i) n - Finsupp.single (ordIns (t.1 i) n) 1
      have hmg : mulGen β (t.1 i) n = Finsupp.single (ordIns (t.1 i) n) 1 + lowP := by simp [lowP]
      have hexpR : kMulLeft w ((mulGen β (t.1 i) n).sum fun m' c =>
          Finsupp.single (remExt i t, m') (c • (1 : UniversalEnvelopingAlgebra K G))) =
          Finsupp.single (remExt i t, ordIns (t.1 i) n) w +
            lowP.sum fun m' c => Finsupp.single (remExt i t, m') (c • w) := by
        rw [hmg, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [add_smul, Finsupp.single_add]),
          Finsupp.sum_single_index (by simp), one_smul, kMulLeft_add, kMulLeft_single, mul_one]
        congr 1
        let gL : KMod K G A r →ₗ[K] KMod K G A r := ⟨⟨kMulLeft w, kMulLeft_add w⟩, kMulLeft_smul w⟩
        change gL _ = _; rw [map_finsuppSum]
        refine Finsupp.sum_congr fun m' _ => ?_
        change kMulLeft w (Finsupp.single _ _) = _
        rw [kMulLeft_single, mul_smul_comm, mul_one]
      rw [hexpR]
      have hab : Finsupp.single (remExt i t, n) (w * UniversalEnvelopingAlgebra.ι K (β (t.1 i))) -
          (Finsupp.single (remExt i t, ordIns (t.1 i) n) w +
            lowP.sum fun m' c => Finsupp.single (remExt i t, m') (c • w)) +
          Finsupp.single (remExt i t, ordIns (t.1 i) n) w =
          Finsupp.single (remExt i t, n) (w * UniversalEnvelopingAlgebra.ι K (β (t.1 i))) +
            -(lowP.sum fun m' c => Finsupp.single (remExt i t, m') (c • w)) := by abel
      rw [hab]
      intro sm' hsm'
      refine hmem_add (fun p => p.2.1.length ≤ n.1.length) (fun p hp => ?_) (fun p hp => ?_) hsm'
      · have : p = (remExt i t, n) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
        rw [this]
      · have hp' := hmem_neg hp
        rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hp'
        obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
        have : p = (remExt i t, m') := by
          by_contra hc; exact hne (Finsupp.single_eq_of_ne hc)
        rw [this]; exact mulGen_leading β (t.1 i) n m' hm'
    rw [← kSingle_eq_bimod β t n w, dK, kBimodLift_mulLeft, kBimodLift_mulRight, kBimodLift_kGen]
    cases r with
    | zero =>
        dsimp only [dKGen]
        intro sm' hsm'; have hre : remExt 0 t = emptyExt A := extIdx_zero_unique _ _
        have hte : -(∑ i : Fin 1, ((-1 : ℤ) ^ i.1) •
            Finsupp.single (remExt i t, ordIns (t.1 i) n) w) =
            -Finsupp.single (emptyExt A, ordIns (t.1 0) n) w := by
          rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hre]
        rw [hte, sub_neg_eq_add] at hsm'
        exact hlow_one 0 sm' (by simpa [hre] using hsm')     | succ k =>
        dsimp only [dKGen]
        let gL : KMod K G A (k + 1) →ₗ[K] KMod K G A (k + 1) :=
          { toFun := kMulLeft w, map_add' := kMulLeft_add w, map_smul' := fun c y => kMulLeft_smul w c y }
        let gR : KMod K G A (k + 1) →ₗ[K] KMod K G A (k + 1) :=
          { toFun := fun y => kMulRight β y (monoToU β n),
            map_add' := fun y₁ y₂ => kMulRight_add β y₁ y₂ _,
            map_smul' := fun c y => kMulRight_smul β c y _ }
        let gLR : KMod K G A (k + 1) →ₗ[K] KMod K G A (k + 1) := gL.comp gR
        change ∀ sm' ∈ (gLR (_ + _) - _).support, _
        simp only [map_add, map_sum, map_zsmul, sub_neg_eq_add]
        have hrearr : ∀ (a b c : KMod K G A (k + 1)), a + b + c = (a + c) + b :=
          fun a b c => by abel
        rw [hrearr, ← Finset.sum_add_distrib]
        intro sm' hsm'
        refine hmem_add (fun p => p.2.1.length ≤ n.1.length)
          (hmem_sum Finset.univ _ _ fun i _ p hp => by
            rw [← smul_add] at hp
            exact hlow_one i p (hmem_zsmul _ hp))
          (hmem_sum Finset.univ _ _ fun i _ =>
            hmem_sum Finset.univ _ _ fun j _ p hp => by
              have hp' := hmem_zsmul _ hp
              change p ∈ (gLR (altFromBasis β kGen _)).support at hp'
              change p ∈ (gLR (∑ s' ∈ _, _ • kGen s')).support at hp'
              rw [map_sum] at hp'
              refine hmem_sum _ _ (fun p => p.2.1.length ≤ n.1.length) (fun s' _ q' hq' => ?_) p hp'
              rw [map_smul] at hq'
              have hq'' : q' ∈ (gLR (kGen s')).support := Finsupp.support_smul hq'
              change q' ∈ (kMulLeft w (kMulRight β (kGen s') (monoToU β n))).support at hq''
              rw [kSingle_eq_bimod] at hq''
              rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq'')]) hsm'
  cases q with
  | zero =>
      rcases m with ⟨_ | ⟨a, rest⟩, hmp⟩
      ·
        have he0 : errK β 0 (Finsupp.single (s, emptyMono A) u) = 0 := by
          change dK β 0 (s0K 0 _) + etaK (epsK β _) - _ = 0
          have hs0 : s0K 0 (Finsupp.single (s, emptyMono A) u) = 0 :=
            Finsupp.sum_single_index rfl
          have heps : epsK β (Finsupp.single (s, emptyMono A) u) = u := by
            dsimp only [epsK, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finsupp.sum_single_index (by simp)]; exact mul_one u
          have hs_eq : s = emptyExt A := extIdx_zero_unique s _
          rw [hs0, map_zero, zero_add, heps, hs_eq]; exact sub_self _
        change ∀ sm' ∈ (errK β 0 (Finsupp.single (s, emptyMono A) u)).support, _
        rw [he0, Finsupp.support_zero]; intro _ h; exact absurd h (Finset.notMem_empty _)
      ·
        let mr : Mono A := ⟨rest, (List.pairwise_cons.mp hmp).2⟩
        have ha0 : ∀ i : Fin 0, a < s.1 i := fun i => Fin.elim0 i
        have hs0 : s0K 0 (Finsupp.single (s, ⟨a :: rest, hmp⟩) u) =
            -Finsupp.single (consExt a s ha0, mr) u := by
          change (Finsupp.single _ u).sum _ = _
          rw [Finsupp.sum_single_index (by simp [s0KTerm])]
          dsimp only [s0KTerm, mr]; rw [dif_pos ha0]
        have ho : ordIns a mr = ⟨a :: rest, hmp⟩ := Subtype.ext (by
          rcases rest with _ | ⟨b, r'⟩
          · rfl
          · have hab : a ≤ b := (List.pairwise_cons.mp hmp).1 b List.mem_cons_self
            dsimp [ordIns, mr, ordInsList]; rw [if_pos hab])
        have hre : remExt 0 (consExt a s ha0) = s := extIdx_zero_unique _ _
        let top : KMod K G A 0 := -Finsupp.single (s, ⟨a :: rest, hmp⟩) u
        have hlow := hdK_split 0 (consExt a s ha0) mr u
        have hlow' : ∀ sm' ∈ (dK β 0 (Finsupp.single (consExt a s ha0, mr) u) - top).support,
            sm'.2.1.length ≤ mr.1.length := fun sm' hsm' => hlow sm' (by
          have hte : -(∑ i : Fin 1, ((-1 : ℤ) ^ i.1) •
              Finsupp.single (remExt i (consExt a s ha0), ordIns ((consExt a s ha0).1 i) mr) u) = top := by
            rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hre]
            change -Finsupp.single (s, ordIns a mr) u = top; rw [ho]
          rwa [hte])
        clear hlow; rename' hlow' => hlow
        dsimp only [errK, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
        rw [hs0, map_neg]
        have hrew : -dK β 0 (Finsupp.single (consExt a s ha0, mr) u) +
            etaK (epsK β (Finsupp.single (s, ⟨a :: rest, hmp⟩) u)) -
            Finsupp.single (s, ⟨a :: rest, hmp⟩) u =
            -(dK β 0 (Finsupp.single (consExt a s ha0, mr) u) - top) +
            etaK (epsK β (Finsupp.single (s, ⟨a :: rest, hmp⟩) u)) := by simp only [top]; abel
        rw [hrew]
        intro sm' hsm'
        simp only [zero_add, List.length_cons]
        refine hmem_add (fun p => p.2.1.length < rest.length + 1)
          (fun p hp => Nat.lt_succ_of_le (hlow p (hmem_neg hp)))
          (fun p hp => by
            have hp' : p ∈ (Finsupp.single (emptyExt A, emptyMono A)
                (epsK β (Finsupp.single (s, ⟨a :: rest, hmp⟩) u))).support := hp
            have : p = (emptyExt A, emptyMono A) :=
              Finset.mem_singleton.mp (Finsupp.support_single_subset hp')
            rw [this]; exact Nat.zero_lt_succ _) hsm'
  | succ r =>
      let topD : ∀ {p : ℕ} (t : ExtIdx A (p + 1)) (n : Mono A), KMod K G A p :=
        fun t n => -(∑ i : Fin _, ((-1 : ℤ) ^ i.1) •
          Finsupp.single (remExt i t, ordIns (t.1 i) n) u)
      have htop_cancel :
          (match hm : m.1 with
           | [] => 0
           | a :: rest =>
               if ha : ∀ i : Fin (r + 1), a < s.1 i then
                 -topD (consExt a s ha) ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
               else 0) +
          s0K r (topD s m) - Finsupp.single (s, m) u = 0 := by
        have hs0_top : s0K r (topD s m) =
            -(∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.1) •
              s0KTerm (remExt i s) (ordIns (s.1 i) m) u) := by
          simp only [topD, map_neg, map_sum, map_zsmul]
          congr 1; refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
          exact Finsupp.sum_single_index (by
            dsimp only [s0KTerm]; rcases ordIns (s.1 i) m with ⟨_ | ⟨a, t⟩, _⟩
            · rfl
            · dsimp only; split_ifs <;> simp)
        rw [hs0_top]
        rcases m with ⟨_ | ⟨a, rest⟩, hmp⟩
        · dsimp only [s0KTerm]; rw [zero_add, Fin.sum_univ_succ]
          have h0 : s0KTerm (remExt 0 s) (ordIns (s.1 0) (emptyMono A)) u =
              -Finsupp.single (s, emptyMono A) u := by
            have ha0 : ∀ j : Fin r, s.1 0 < (remExt 0 s).1 j := fun j => s.2 (Fin.succ_pos j)
            change s0KTerm (remExt 0 s) ⟨[s.1 0], _⟩ u = _
            dsimp only [s0KTerm]; rw [dif_pos ha0]
            have hce : consExt (s.1 0) (remExt 0 s) ha0 = s :=
              Subtype.ext (funext fun k => Fin.cases rfl (fun _ => rfl) k)
            rw [hce]; rfl
          have hrest : ∀ j : Fin r,
              s0KTerm (remExt j.succ s) (ordIns (s.1 j.succ) (emptyMono A)) u = 0 := fun j => by
            have hna : ¬ ∀ l : Fin r, s.1 j.succ < (remExt j.succ s).1 l := fun h => by
              have h0l := h ⟨0, lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩
              have hrem0 : (remExt j.succ s).1 ⟨0, lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩ = s.1 0 := by
                change s.1 (j.succ.succAbove ⟨0, _⟩) = s.1 0; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos _)]; rfl
              rw [hrem0] at h0l
              exact not_lt.mpr (le_of_lt (s.2 (Fin.succ_pos j))) h0l
            change s0KTerm (remExt j.succ s) ⟨[s.1 j.succ], _⟩ u = 0
            dsimp only [s0KTerm]; rw [dif_neg hna]
          change -(((-1 : ℤ) ^ (0 : ℕ)) • s0KTerm (remExt 0 s) (ordIns (s.1 0) (emptyMono A)) u +
            ∑ j : Fin r, ((-1 : ℤ) ^ j.succ.1) •
              s0KTerm (remExt j.succ s) (ordIns (s.1 j.succ) (emptyMono A)) u) -
            Finsupp.single (s, emptyMono A) u = 0
          simp only [h0, hrest, smul_zero, Finset.sum_const_zero, add_zero, pow_zero, one_smul,
            neg_neg, sub_self]
        · let mr : Mono A := ⟨rest, (List.pairwise_cons.mp hmp).2⟩
          dsimp only [s0KTerm]
          by_cases ha : ∀ i : Fin (r + 1), a < s.1 i
          ·
            rw [dif_pos ha]
            dsimp only [topD]; rw [neg_neg, Fin.sum_univ_succ]
            have ho0 : ordIns a mr = ⟨a :: rest, hmp⟩ := Subtype.ext (by
              rcases rest with _ | ⟨b, r'⟩
              · rfl
              · have hab : a ≤ b := (List.pairwise_cons.mp hmp).1 b List.mem_cons_self
                dsimp [ordIns, mr, ordInsList]; rw [if_pos hab])
            have hre0 : remExt 0 (consExt a s ha) = s :=
              Subtype.ext (funext fun k => rfl)
            have hterm_s : ∀ i : Fin (r + 1),
                s0KTerm (remExt i s) (ordIns (s.1 i) ⟨a :: rest, hmp⟩) u =
                  -Finsupp.single (remExt i.succ (consExt a s ha), ordIns (s.1 i) mr) u :=
              fun i => by
                have hns : ¬ s.1 i ≤ a := not_le.mpr (ha i)
                have hoi : (ordIns (s.1 i) ⟨a :: rest, hmp⟩).1 = a :: (ordIns (s.1 i) mr).1 := by
                  dsimp [ordIns, mr, ordInsList]; rw [if_neg hns]
                have hai : ∀ l : Fin r, a < (remExt i s).1 l := fun l => ha (i.succAbove l)
                rcases ho_eq : ordIns (s.1 i) ⟨a :: rest, hmp⟩ with ⟨_ | ⟨b, t⟩, hop⟩
                · rw [ho_eq] at hoi; simp at hoi
                · rw [ho_eq] at hoi
                  rcases List.cons.inj hoi with ⟨rfl, ht⟩
                  dsimp only [s0KTerm]; rw [dif_pos hai]
                  congr 2; apply Prod.ext
                  · exact Subtype.ext (funext fun l => Fin.cases rfl
                      (fun l' => by
                        change s.1 (i.succAbove l') = (consExt _ s ha).1 (i.succ.succAbove l'.succ)
                        rw [Fin.succ_succAbove_succ]; rfl) l)
                  · exact Subtype.ext ht
            have hca0 : (consExt a s ha).1 0 = a := rfl
            have hcas : ∀ i : Fin (r + 1), (consExt a s ha).1 i.succ = s.1 i := fun _ => rfl
            rw [hre0, hca0, ho0]
            have hsum_eq : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.succ.1) •
                Finsupp.single (remExt i.succ (consExt a s ha), ordIns ((consExt a s ha).1 i.succ) mr) u) =
              -(∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.1) •
                Finsupp.single (remExt i.succ (consExt a s ha), ordIns (s.1 i) mr) u) := by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.val_succ, neg_one_pow_succ, neg_smul, hcas]
            have hsum2 : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.1) •
                  s0KTerm (remExt i s) (ordIns (s.1 i) ⟨a :: rest, hmp⟩) u) =
                -(∑ i : Fin (r + 1), ((-1 : ℤ) ^ i.1) •
                  Finsupp.single (remExt i.succ (consExt a s ha), ordIns (s.1 i) mr) u) := by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [hterm_s i, smul_neg]
            have hsum2' := hsum2; dsimp only [s0KTerm] at hsum2'
            change _ + -_ - _ = 0
            rw [Fin.val_zero, pow_zero, one_smul, hsum_eq, hsum2']; abel
          ·
            have hs0a : s.1 0 ≤ a := by
              by_contra hlt; apply ha; intro i
              exact lt_of_lt_of_le (lt_of_not_ge hlt)
                (if hi : i = 0 then hi ▸ le_refl _ else le_of_lt (s.2 (Fin.pos_of_ne_zero hi)))
            rw [dif_neg ha, zero_add, Fin.sum_univ_succ]
            have h0 : s0KTerm (remExt 0 s) (ordIns (s.1 0) ⟨a :: rest, hmp⟩) u =
                -Finsupp.single (s, ⟨a :: rest, hmp⟩) u := by
              have ha0 : ∀ j : Fin r, s.1 0 < (remExt 0 s).1 j := fun j => s.2 (Fin.succ_pos j)
              have ho0 : ordIns (s.1 0) ⟨a :: rest, hmp⟩ =
                  ⟨s.1 0 :: a :: rest,
                    List.pairwise_cons.mpr ⟨consMono_of_head _ a rest hmp hs0a, hmp⟩⟩ :=
                Subtype.ext (by dsimp [ordIns, ordInsList]; rw [if_pos hs0a])
              rw [ho0]; dsimp only [s0KTerm]; rw [dif_pos ha0]
              have hce : consExt (s.1 0) (remExt 0 s) ha0 = s :=
                Subtype.ext (funext fun k => Fin.cases rfl (fun _ => rfl) k)
              rw [hce]
            have hrest : ∀ j : Fin r,
                s0KTerm (remExt j.succ s) (ordIns (s.1 j.succ) ⟨a :: rest, hmp⟩) u = 0 := fun j => by
              have hrem0 : (remExt j.succ s).1 ⟨0, lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩ = s.1 0 := by
                change s.1 (j.succ.succAbove ⟨0, _⟩) = s.1 0; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos _)]; rfl
              rcases ho_eq : ordIns (s.1 j.succ) ⟨a :: rest, hmp⟩ with ⟨_ | ⟨b, t⟩, hop⟩
              · rfl
              · have hge : s.1 0 ≤ b := by
                  have hbm : b = s.1 j.succ ∨ b = a := by
                    have : (ordIns (s.1 j.succ) ⟨a :: rest, hmp⟩).1 = b :: t := by rw [ho_eq]
                    change (if s.1 j.succ ≤ a then s.1 j.succ :: a :: rest
                      else a :: ordInsList (s.1 j.succ) rest) = b :: t at this
                    split_ifs at this
                    · exact Or.inl (List.cons.inj this).1.symm
                    · exact Or.inr (List.cons.inj this).1.symm
                  rcases hbm with rfl | rfl
                  · exact le_of_lt (s.2 (Fin.succ_pos j))
                  · exact hs0a
                dsimp only [s0KTerm]
                rw [dif_neg (fun hall => not_lt.mpr hge (hrem0 ▸ hall _))]
            have h0' := h0; dsimp only [s0KTerm] at h0'
            rw [h0', Finset.sum_eq_zero fun j _ => by
              have hj := hrest j; dsimp only [s0KTerm] at hj
              rw [hj, smul_zero], add_zero]
            dsimp only [Fin.val_zero]; rw [pow_zero, one_smul, neg_neg, sub_self]
      let low2 := dK β r (Finsupp.single (s, m) u) - topD s m
      have hlow2 : ∀ sm' ∈ (s0K r low2).support, r + 1 + sm'.2.1.length < r + 1 + m.1.length := by
        intro sm' hsm'
        have := s0K_support_deg r (r + m.1.length) low2
          (fun p hp => Nat.add_le_add_left (hdK_split r s m u p hp) r) sm' hsm'
        omega
      have hs0_m : s0K (r + 1) (Finsupp.single (s, m) u) = s0KTerm s m u :=
        Finsupp.sum_single_index (by
          dsimp only [s0KTerm]; rcases m with ⟨_ | ⟨a, t⟩, _⟩
          · rfl
          · dsimp only; split_ifs <;> simp)
      let low1 : KMod K G A (r + 1) := dK β (r + 1) (s0KTerm s m u) -
        (match hm : m.1 with
         | [] => 0
         | a :: rest =>
             if ha : ∀ i : Fin (r + 1), a < s.1 i then
               -topD (consExt a s ha) ⟨rest, (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
             else 0)
      have hlow1 : ∀ sm' ∈ low1.support, r + 1 + sm'.2.1.length < r + 1 + m.1.length := by
        dsimp only [low1, s0KTerm]
        rcases m with ⟨_ | ⟨a, rest⟩, hmp⟩
        · simp
        · dsimp only; split_ifs with ha
          · rw [map_neg, sub_neg_eq_add]
            intro sm' hsm'
            have hpr : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hmp).2
            have hrew : -dK β (r + 1) (Finsupp.single (consExt a s ha, ⟨rest, hpr⟩) u) +
                topD (consExt a s ha) ⟨rest, hpr⟩ =
                -(dK β (r + 1) (Finsupp.single (consExt a s ha, ⟨rest, hpr⟩) u) -
                  topD (consExt a s ha) ⟨rest, hpr⟩) := by abel
            rw [hrew] at hsm'
            have := hdK_split (r + 1) (consExt a s ha) ⟨rest, hpr⟩ u sm' (hmem_neg hsm')
            simp only [List.length_cons] at this ⊢; omega
          · simp
      have herr_eq : errK β (r + 1) (Finsupp.single (s, m) u) = low1 + s0K r low2 := by
        change dK β (r + 1) (s0K (r + 1) _) + s0K r (dK β r _) - _ = _
        rw [hs0_m]
        have hd2 : s0K r (low2) = s0K r (dK β r (Finsupp.single (s, m) u)) - s0K r (topD s m) :=
          map_sub _ _ _
        have hsub0 : ∀ {M' : Type} [AddCommGroup M'] (a b c d e : M'),
            c + d - e = 0 → a + b - e = (a - c) + (b - d) := fun a b c d e h => by
          have he : c + d = e := sub_eq_zero.mp h; subst he; abel
        rw [hd2]; exact hsub0 _ _ _ _ _ htop_cancel
      rw [herr_eq]
      exact fun sm' hsm' => hmem_add _ hlow1 hlow2 hsm'

lemma errK_support_lt {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q d : ℕ) (z : KMod K G A q)
    (hz : ∀ sm ∈ z.support, q + sm.2.1.length ≤ d) :
    ∀ sm' ∈ (errK β q z).support, q + sm'.2.1.length < d := by
  intro sm' hsm'
  have hexp : z = z.sum fun sm u => Finsupp.single sm u := (Finsupp.sum_single z).symm
  rw [hexp, map_finsuppSum, Finsupp.mem_support_iff, Finsupp.sum_apply] at hsm'
  obtain ⟨⟨s, m⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsm'
  exact lt_of_lt_of_le (errK_deg_drop β q s m (z (s, m)) sm' (Finsupp.mem_support_iff.mpr hne))
    (hz (s, m) hmem)

lemma errK_mulLeft {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) (u : UniversalEnvelopingAlgebra K G) (z : KMod K G A q) :
    errK β q (kMulLeft u z) = kMulLeft u (errK β q z) := by
  have hsub : ∀ x y : KMod K G A q, kMulLeft u (x - y) = kMulLeft u x - kMulLeft u y :=
    fun x y => by
      rw [sub_eq_add_neg, kMulLeft_add]
      have : kMulLeft u (-y) = -kMulLeft u y := by simpa using kMulLeft_smul u (-1 : K) y
      rw [this, ← sub_eq_add_neg]
  cases q with
  | zero =>
      change dK β 0 (s0K 0 (kMulLeft u z)) + etaK (epsK β (kMulLeft u z)) - kMulLeft u z = _
      have heps : epsK β (kMulLeft u z) = u * epsK β z := by
        induction z using Finsupp.induction_linear with
        | zero => simp [kMulLeft_zero]
        | add z₁ z₂ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂, mul_add]
        | single sm w =>
            rw [kMulLeft_single]
            dsimp only [epsK, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_assoc]
      have heta : etaK (u * epsK β z) = kMulLeft u (etaK (epsK β z)) :=
        (by change Finsupp.single (emptyExt A, emptyMono A) _ =
              kMulLeft u (Finsupp.single (emptyExt A, emptyMono A) _); rw [kMulLeft_single])
      change dK β 0 (s0K 0 _) + etaK (epsK β _) - _ = kMulLeft u (dK β 0 (s0K 0 z) + etaK (epsK β z) - z)
      rw [s0K_mulLeft, show dK β 0 (kMulLeft u _) = kMulLeft u _ from kBimodLift_mulLeft β _ _ _,
        heps, heta, ← kMulLeft_add]; exact (hsub _ _).symm
  | succ r =>
      change dK β (r + 1) (s0K (r + 1) _) + s0K r (dK β r _) - _ =
        kMulLeft u (dK β (r + 1) (s0K (r + 1) z) + s0K r (dK β r z) - z)
      rw [s0K_mulLeft, show dK β (r + 1) (kMulLeft u _) = kMulLeft u _ from kBimodLift_mulLeft β _ _ _,
        show dK β r (kMulLeft u z) = kMulLeft u (dK β r z) from kBimodLift_mulLeft β _ u z,
        s0K_mulLeft, ← kMulLeft_add]; exact (hsub _ _).symm

lemma dK_errK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) (z : KMod K G A (q + 1)) :
    dK β q (errK β (q + 1) z) = errK β q (dK β q z) := by
  cases q with
  | zero =>
      change dK β 0 (dK β 1 (s0K 1 z) + s0K 0 (dK β 0 z) - z) =
        dK β 0 (s0K 0 (dK β 0 z)) + etaK (epsK β (dK β 0 z)) - dK β 0 z
      rw [map_sub, map_add, dK_comp_zero, zero_add, epsK_dK_zero, map_zero, add_zero]
  | succ r =>
      change dK β (r + 1) (dK β (r + 2) (s0K (r + 2) z) + s0K (r + 1) (dK β (r + 1) z) - z) =
        dK β (r + 1) (s0K (r + 1) (dK β (r + 1) z)) + s0K r (dK β r (dK β (r + 1) z)) -
          dK β (r + 1) z
      rw [map_sub, map_add, dK_comp_zero, zero_add, dK_comp_zero, map_zero, add_zero]

noncomputable def sKFuel {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) : ℕ → (q : ℕ) → KMod K G A q →ₗ[K] KMod K G A (q + 1)
  | 0, _ => 0
  | d + 1, q => s0K q - (sKFuel β d q).comp (errK β q)

lemma sKFuel_fuel {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) :
    ∀ (d₁ d₂ q : ℕ) (z : KMod K G A q),
      (∀ sm ∈ z.support, q + sm.2.1.length ≤ d₁) →
      (∀ sm ∈ z.support, q + sm.2.1.length ≤ d₂) →
      sKFuel β d₁ q z = sKFuel β d₂ q z
  | 0, 0, _, _, _, _ => rfl
  | 0, d₂ + 1, q, z, h1, _ => by
      have hs0 : s0K q z = 0 := by
        by_contra hne
        obtain ⟨sm', hsm'⟩ := Finsupp.support_nonempty_iff.mpr hne
        have := s0K_support_deg q 0 z h1 sm' hsm'; omega
      have herr : errK β q z = 0 := by
        by_contra hne
        obtain ⟨sm', hsm'⟩ := Finsupp.support_nonempty_iff.mpr hne
        exact Nat.not_lt_zero _ (errK_support_lt β q 0 z h1 sm' hsm')
      simp [sKFuel, hs0, herr]
  | d₁ + 1, 0, q, z, h1, h2 => (sKFuel_fuel β 0 (d₁ + 1) q z h2 h1).symm
  | d₁ + 1, d₂ + 1, q, z, h1, h2 => by
      simp only [sKFuel, LinearMap.sub_apply, LinearMap.comp_apply]
      congr 1
      exact sKFuel_fuel β d₁ d₂ q (errK β q z)
        (fun sm h => Nat.le_of_lt_succ (errK_support_lt β q (d₁ + 1) z h1 sm h))
        (fun sm h => Nat.le_of_lt_succ (errK_support_lt β q (d₂ + 1) z h2 sm h))

noncomputable def sK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) : KMod K G A q →ₗ[K] KMod K G A (q + 1) where
  toFun z := sKFuel β (z.support.sup fun sm => q + sm.2.1.length) q z
  map_add' z₁ z₂ := by
    classical
    let D := max (z₁.support.sup fun sm => q + sm.2.1.length)
      (z₂.support.sup fun sm => q + sm.2.1.length)
    have h1 : ∀ sm ∈ z₁.support, q + sm.2.1.length ≤ D :=
      fun sm h => le_trans (Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h)
        (le_max_left _ _)
    have h2 : ∀ sm ∈ z₂.support, q + sm.2.1.length ≤ D :=
      fun sm h => le_trans (Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h)
        (le_max_right _ _)
    have h12 : ∀ sm ∈ (z₁ + z₂).support, q + sm.2.1.length ≤ D := fun sm h => by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at h
      by_cases hx : z₁ sm = 0
      · exact h2 sm (Finsupp.mem_support_iff.mpr fun hy => h (by rw [hx, hy, add_zero]))
      · exact h1 sm (Finsupp.mem_support_iff.mpr hx)
    rw [sKFuel_fuel β _ D q (z₁ + z₂)
        (fun sm h => Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h) h12,
      sKFuel_fuel β _ D q z₁
        (fun sm h => Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h) h1,
      sKFuel_fuel β _ D q z₂
        (fun _ h => Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h) h2,
      map_add]
  map_smul' c z := by
    simp only [RingHom.id_apply]
    let D := z.support.sup fun sm => q + sm.2.1.length
    have hcz : ∀ sm ∈ (c • z).support, q + sm.2.1.length ≤ D := fun _ h =>
      Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length)
        (Finsupp.support_smul h)
    rw [sKFuel_fuel β _ D q (c • z)
      (fun sm h => Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h) hcz,
      map_smul]

lemma sK_eq_fuel {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q d : ℕ) (z : KMod K G A q)
    (hz : ∀ sm ∈ z.support, q + sm.2.1.length ≤ d) :
    sK β q z = sKFuel β d q z :=
  sKFuel_fuel β _ d q z
    (fun _ h => Finset.le_sup (f := fun sm : ExtIdx A q × Mono A => q + sm.2.1.length) h) hz

lemma dK_sK_zero {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (z : KMod K G A 0) :
    dK β 0 (sK β 0 z) + etaK (epsK β z) = z := by
  have haux : ∀ (d : ℕ) (w : KMod K G A 0),
      (∀ sm ∈ w.support, 0 + sm.2.1.length ≤ d) →
      dK β 0 (sKFuel β d 0 w) + etaK (epsK β w) = w := by
    intro d; induction d with
    | zero =>
        intro w hw
        simp only [sKFuel, LinearMap.zero_apply, map_zero, zero_add]
        have herr : errK β 0 w = 0 := by
          by_contra hne
          obtain ⟨sm', hsm'⟩ := Finsupp.support_nonempty_iff.mpr hne
          exact Nat.not_lt_zero _ (errK_support_lt β 0 0 w hw sm' hsm')
        have hs0 : s0K 0 w = 0 := by
          by_contra hne
          obtain ⟨sm', hsm'⟩ := Finsupp.support_nonempty_iff.mpr hne
          have := s0K_support_deg 0 0 w hw sm' hsm'; omega
        change dK β 0 (s0K 0 w) + etaK (epsK β w) - w = 0 at herr
        rw [hs0, map_zero, zero_add] at herr
        exact eq_of_sub_eq_zero herr
    | succ d ih =>
        intro w hw
        have heps_err : epsK β (errK β 0 w) = 0 := by
          change epsK β (dK β 0 (s0K 0 w) + etaK (epsK β w) - w) = 0
          have heta : epsK β (etaK (epsK β w)) = epsK β w := by
            change (Finsupp.single (emptyExt A, emptyMono A) (epsK β w)).sum
                (fun p y => y * monoToU β p.2) = epsK β w
            rw [Finsupp.sum_single_index (zero_mul _)]; exact mul_one _
          rw [map_sub, map_add, epsK_dK_zero, zero_add, heta, sub_self]
        have hih := ih (errK β 0 w)
          (fun sm h => Nat.le_of_lt_succ (errK_support_lt β 0 (d + 1) w hw sm h))
        rw [heps_err, map_zero, add_zero] at hih
        simp only [sKFuel, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hih]
        change dK β 0 (s0K 0 w) - (dK β 0 (s0K 0 w) + etaK (epsK β w) - w) + etaK (epsK β w) = w
        abel
  exact haux _ z fun sm h =>
    Finset.le_sup (f := fun sm : ExtIdx A 0 × Mono A => 0 + sm.2.1.length) h

lemma dK_sK_succ {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (r : ℕ) (z : KMod K G A (r + 1)) :
    dK β (r + 1) (sK β (r + 1) z) + sK β r (dK β r z) = z := by
  have haux : ∀ (d : ℕ) (p : ℕ) (w : KMod K G A (p + 1)),
      (∀ sm ∈ w.support, (p + 1) + sm.2.1.length ≤ d) →
      (∀ sm ∈ (dK β p w).support, p + sm.2.1.length ≤ d) →
      dK β (p + 1) (sKFuel β d (p + 1) w) + sKFuel β d p (dK β p w) = w := by
    intro d; induction d with
    | zero =>
        intro p w hw _
        have hw0 : w = 0 := by
          by_contra hne
          obtain ⟨sm, hsm⟩ := Finsupp.support_nonempty_iff.mpr hne
          have := hw sm hsm; omega
        simp [hw0]
    | succ d ih =>
        intro p w hw hdw
        have hih := ih p (errK β (p + 1) w)
          (fun sm h => Nat.le_of_lt_succ (errK_support_lt β (p + 1) (d + 1) w hw sm h))
          (fun sm h => by
            rw [dK_errK] at h
            exact Nat.le_of_lt_succ (errK_support_lt β p (d + 1) (dK β p w) hdw sm h))
        rw [dK_errK] at hih
        simp only [sKFuel, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
        calc dK β (p + 1) (s0K (p + 1) w) - dK β (p + 1) (sKFuel β d (p + 1) (errK β (p + 1) w)) +
              (s0K p (dK β p w) - sKFuel β d p (errK β p (dK β p w)))
            = (dK β (p + 1) (s0K (p + 1) w) + s0K p (dK β p w)) -
                (dK β (p + 1) (sKFuel β d (p + 1) (errK β (p + 1) w)) +
                  sKFuel β d p (errK β p (dK β p w))) := by abel
          _ = (dK β (p + 1) (s0K (p + 1) w) + s0K p (dK β p w)) -
                (dK β (p + 1) (s0K (p + 1) w) + s0K p (dK β p w) - w) := by rw [hih]; rfl
          _ = w := by abel
  let D := max (z.support.sup fun sm => (r + 1) + sm.2.1.length)
    ((dK β r z).support.sup fun sm => r + sm.2.1.length)
  have hz : ∀ sm ∈ z.support, (r + 1) + sm.2.1.length ≤ D := fun sm h =>
    le_trans (Finset.le_sup (f := fun sm : ExtIdx A (r + 1) × Mono A => (r + 1) + sm.2.1.length) h)
      (le_max_left _ _)
  have hdz : ∀ sm ∈ (dK β r z).support, r + sm.2.1.length ≤ D := fun sm h =>
    le_trans (Finset.le_sup (f := fun sm : ExtIdx A r × Mono A => r + sm.2.1.length) h)
      (le_max_right _ _)
  rw [sK_eq_fuel β (r + 1) D z hz, sK_eq_fuel β r D (dK β r z) hdz]
  exact haux D r z hz hdz

noncomputable def barBdK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ)
    (ψ : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K G) (KMod K G A q))
    (x : Fin (q + 1) → UniversalEnvelopingAlgebra K G) : KMod K G A q :=
  kMulLeft (x 0) (ψ (Fin.tail x)) +
    (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • ψ (contractAdj i x)) +
    ((-1 : ℤ) ^ (q + 1)) • kMulRight β (ψ (Fin.init x)) (x (Fin.last q))

lemma barBdK_update_add {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ)
    (ψ : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K G) (KMod K G A q))
    (x : Fin (q + 1) → UniversalEnvelopingAlgebra K G) (k : Fin (q + 1))
    (u v : UniversalEnvelopingAlgebra K G) :
    barBdK β q ψ (Function.update x k (u + v)) =
      barBdK β q ψ (Function.update x k u) + barBdK β q ψ (Function.update x k v) := by
  have hh : kMulLeft (Function.update x k (u + v) 0) (ψ (Fin.tail (Function.update x k (u + v)))) =
      kMulLeft (Function.update x k u 0) (ψ (Fin.tail (Function.update x k u))) +
        kMulLeft (Function.update x k v 0) (ψ (Fin.tail (Function.update x k v))) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [upd_self, update_tail_zero, kMulLeft_add_left]
    · simp only [upd_ne _ _ (Fin.succ_ne_zero j).symm, update_tail_succ, ψ.map_update_add, kMulLeft_add]
  have ht : kMulRight β (ψ (Fin.init (Function.update x k (u + v))))
        (Function.update x k (u + v) (Fin.last q)) =
      kMulRight β (ψ (Fin.init (Function.update x k u))) (Function.update x k u (Fin.last q)) +
        kMulRight β (ψ (Fin.init (Function.update x k v))) (Function.update x k v (Fin.last q)) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [upd_self, update_init_last, kMulRight_add_right]
    · simp only [upd_ne _ _ (Fin.castSucc_ne_last j).symm, update_init_castSucc,
        ψ.map_update_add, kMulRight_add]
  have hm : ∀ i : Fin q, ψ (contractAdj i (Function.update x k (u + v))) =
      ψ (contractAdj i (Function.update x k u)) + ψ (contractAdj i (Function.update x k v)) :=
    fun i => by
      by_cases h1 : k.1 < i.1
      · simp only [contractAdj_update_lt x i k h1, ψ.map_update_add]
      · by_cases h2 : k = i.castSucc
        · subst h2; simp only [contractAdj_update_castSucc, add_mul, ψ.map_update_add]
        · by_cases h3 : k = i.succ
          · subst h3; simp only [contractAdj_update_succ, mul_add, ψ.map_update_add]
          · have h4 : i.1 + 1 < k.1 := by
              have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
              have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
              omega
            simp only [contractAdj_update_gt x i k h4, ψ.map_update_add]
  simp only [barBdK, hh, ht, hm, smul_add, Finset.sum_add_distrib]; abel

lemma barBdK_update_smul {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ)
    (ψ : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K G) (KMod K G A q))
    (x : Fin (q + 1) → UniversalEnvelopingAlgebra K G) (k : Fin (q + 1))
    (c : K) (u : UniversalEnvelopingAlgebra K G) :
    barBdK β q ψ (Function.update x k (c • u)) =
      c • barBdK β q ψ (Function.update x k u) := by
  have hh : kMulLeft (Function.update x k (c • u) 0) (ψ (Fin.tail (Function.update x k (c • u)))) =
      c • kMulLeft (Function.update x k u 0) (ψ (Fin.tail (Function.update x k u))) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [upd_self, update_tail_zero, kMulLeft_smul_left]
    · simp only [upd_ne _ _ (Fin.succ_ne_zero j).symm, update_tail_succ, ψ.map_update_smul, kMulLeft_smul]
  have ht : kMulRight β (ψ (Fin.init (Function.update x k (c • u))))
        (Function.update x k (c • u) (Fin.last q)) =
      c • kMulRight β (ψ (Fin.init (Function.update x k u))) (Function.update x k u (Fin.last q)) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [upd_self, update_init_last, kMulRight_smul_right]
    · simp only [upd_ne _ _ (Fin.castSucc_ne_last j).symm, update_init_castSucc,
        ψ.map_update_smul, kMulRight_smul]
  have hm : ∀ i : Fin q, ψ (contractAdj i (Function.update x k (c • u))) =
      c • ψ (contractAdj i (Function.update x k u)) := fun i => by
    by_cases h1 : k.1 < i.1
    · simp only [contractAdj_update_lt x i k h1, ψ.map_update_smul]
    · by_cases h2 : k = i.castSucc
      · subst h2; simp only [contractAdj_update_castSucc, smul_mul_assoc, ψ.map_update_smul]
      · by_cases h3 : k = i.succ
        · subst h3; simp only [contractAdj_update_succ, mul_smul_comm, ψ.map_update_smul]
        · have h4 : i.1 + 1 < k.1 := by
            have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
            have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
            omega
          simp only [contractAdj_update_gt x i k h4, ψ.map_update_smul]
  have hzc : ∀ (n : ℤ) (w : KMod K G A q), n • (c • w) = c • (n • w) :=
    fun n w => smul_comm n c w
  simp only [barBdK, hh, ht, hm, hzc, ← Finset.smul_sum, smul_add]

noncomputable def psiK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) :
    (q : ℕ) → MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K G) (KMod K G A q)
  | 0 =>
      { toFun := fun _ => kGen (emptyExt A)
        map_update_add' := fun _ i => Fin.elim0 i
        map_update_smul' := fun _ i => Fin.elim0 i }
  | q + 1 =>
      (sK β q).compMultilinearMap
        { toFun := barBdK β q (psiK β q)
          map_update_add' := fun {dec} x k u v => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            exact barBdK_update_add β q (psiK β q) x k u v
          map_update_smul' := fun {dec} x k c u => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            exact barBdK_update_smul β q (psiK β q) x k c u }

lemma dK_psiK {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) :
    ∀ (q : ℕ) (x : Fin (q + 1) → UniversalEnvelopingAlgebra K G),
      dK β q (psiK β (q + 1) x) = barBdK β q (psiK β q) x
  | 0, x => by
      change dK β 0 (sK β 0 (barBdK β 0 (psiK β 0) x)) = barBdK β 0 (psiK β 0) x
      have heps : epsK β (barBdK β 0 (psiK β 0) x) = 0 := by
        have hb0 : barBdK β 0 (psiK β 0) x =
            kMulLeft (x 0) (kGen (emptyExt A)) + -kMulRight β (kGen (emptyExt A)) (x 0) := by
          dsimp only [barBdK, psiK, MultilinearMap.coe_mk]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one, neg_one_smul]
          rfl
        rw [hb0, map_add, map_neg]
        rw [kGen, kMulLeft_single, kMulRight_single]
        have hm0 : monoToU β (emptyMono A) = 1 := rfl
        rw [hm0, one_mul, mul_one, map_finsuppSum]
        have h1 : epsK β (Finsupp.single (emptyExt A, emptyMono A) (x 0)) = x 0 := by
          dsimp only [epsK, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.sum_single_index (zero_mul _)]; exact mul_one (x 0)
        have h2 : ((pbwEquiv β (x 0)).sum fun m' r =>
            epsK β (Finsupp.single (emptyExt A, m') (r • (1 : UniversalEnvelopingAlgebra K G)))) =
            x 0 := by
          refine (Finsupp.sum_congr fun m' _ => ?_).trans ((pbwEquiv β).left_inv (x 0))
          dsimp only [epsK, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.sum_single_index (zero_mul _), smul_mul_assoc, one_mul]; rfl
        rw [h1, h2, add_neg_cancel]
      have h := dK_sK_zero β (barBdK β 0 (psiK β 0) x)
      rwa [heps, map_zero, add_zero] at h
  | r + 1, x => by
      change dK β (r + 1) (sK β (r + 1) (barBdK β (r + 1) (psiK β (r + 1)) x)) = _
      have hd : dK β r (barBdK β (r + 1) (psiK β (r + 1)) x) = 0 := by
        simp only [barBdK, map_add, map_sum, map_zsmul]
        rw [dK, kBimodLift_mulLeft, kBimodLift_mulRight]
        change kMulLeft (x 0) (dK β r (psiK β (r + 1) (Fin.tail x))) +
          (∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i.1 + 1)) • dK β r (psiK β (r + 1) (contractAdj i x))) +
          ((-1 : ℤ) ^ (r + 2)) • kMulRight β (dK β r (psiK β (r + 1) (Fin.init x)))
            (x (Fin.last (r + 1))) = 0
        simp only [dK_psiK β r, barBdK]
        let fL (u : UniversalEnvelopingAlgebra K G) : KMod K G A r →+ KMod K G A r :=
          ⟨⟨kMulLeft u, kMulLeft_zero u⟩, kMulLeft_add u⟩
        let fR (v : UniversalEnvelopingAlgebra K G) : KMod K G A r →+ KMod K G A r :=
          ⟨⟨fun w => kMulRight β w v, kMulRight_zero β v⟩, fun w₁ w₂ => kMulRight_add β w₁ w₂ v⟩
        change fL (x 0) _ + _ + ((-1 : ℤ) ^ (r + 2)) • fR (x (Fin.last (r + 1))) _ = 0
        simp only [map_add, map_sum, map_zsmul, smul_add, Finset.sum_add_distrib,
          smul_smul, ← neg_one_pow_add, fL, fR, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          ← kMulLeft_mul, kMulRight_mul, kMulLeft_kMulRight, Fin.tail, Fin.init]
        have hp1 : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
            kMulLeft (contractAdj i x 0) (psiK β r fun j => contractAdj i x j.succ)) =
            -kMulLeft (x 0 * x 1) (psiK β r fun j => x j.succ.succ) -
              ∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1)) •
                kMulLeft (x 0) (psiK β r (contractAdj j fun k => x k.succ)) := by
          rw [Fin.sum_univ_succ]
          have h0 : contractAdj (0 : Fin (r + 1)) x 0 = x 0 * x 1 := by simp [contractAdj]
          have hs : ∀ j : Fin r, contractAdj j.succ x 0 = x 0 := fun j => by simp [contractAdj]
          simp only [Fin.val_zero, zero_add, pow_one, h0, hs, Fin.val_succ,
            neg_one_pow_succ, neg_smul, Finset.sum_neg_distrib]
          have ht0 : (fun j : Fin r => contractAdj 0 x j.succ) = fun j => x j.succ.succ :=
            tail_contractAdj_zero x
          have hts : ∀ j : Fin r, (fun k : Fin r => contractAdj j.succ x k.succ) =
              contractAdj j (fun k => x k.succ) := fun j => tail_contractAdj_succ j x
          simp only [ht0, hts]; abel
        have hp2 : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i.1 + 1 + (r + 1))) •
            kMulRight β (psiK β r fun j => contractAdj i x j.castSucc)
              (contractAdj i x (Fin.last r))) =
            -(((-1 : ℤ) ^ (r + 2 + (r + 1))) •
              kMulRight β (psiK β r fun j => x j.castSucc.castSucc)
                (x (Fin.last r).castSucc * x (Fin.last (r + 1)))) -
            ∑ j : Fin r, ((-1 : ℤ) ^ (r + 2 + (j.1 + 1))) •
              kMulRight β (psiK β r (contractAdj j fun k => x k.castSucc))
                (x (Fin.last (r + 1))) := by
          rw [Fin.sum_univ_castSucc]
          have hl : contractAdj (Fin.last r) x (Fin.last r) =
              x (Fin.last r).castSucc * x (Fin.last (r + 1)) := by simp [contractAdj]
          have hc : ∀ j : Fin r, contractAdj j.castSucc x (Fin.last r) = x (Fin.last (r + 1)) :=
            fun j => by
              dsimp only [contractAdj]
              rw [if_neg (by simp), if_neg (by simp; omega)]; rfl
          have hil : (fun j : Fin r => contractAdj (Fin.last r) x j.castSucc) =
              fun j => x j.castSucc.castSucc := init_contractAdj_last x
          have hic : ∀ j : Fin r, (fun k : Fin r => contractAdj j.castSucc x k.castSucc) =
              contractAdj j (fun k => x k.castSucc) := fun j => init_contractAdj_castSucc j x
          simp only [Fin.val_last, hl, hil, Fin.val_castSucc, hc, hic]
          rw [neg_one_pow_eq_neg (a := r + 1 + (r + 1)) (b := r + 2 + (r + 1)) (by omega),
            neg_smul]
          have hs : (∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1 + (r + 1))) •
                kMulRight β (psiK β r (contractAdj j fun k => x k.castSucc)) (x (Fin.last (r + 1)))) =
              -(∑ j : Fin r, ((-1 : ℤ) ^ (r + 2 + (j.1 + 1))) •
                kMulRight β (psiK β r (contractAdj j fun k => x k.castSucc)) (x (Fin.last (r + 1)))) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [neg_one_pow_eq_neg (a := j.1 + 1 + (r + 1)) (b := r + 2 + (j.1 + 1)) (by omega),
              neg_smul]
          rw [hs]; abel
        have hp3 : (∑ i : Fin (r + 1), ∑ j : Fin r,
            ((-1 : ℤ) ^ (i.1 + 1 + (j.1 + 1))) • psiK β r (contractAdj j (contractAdj i x))) = 0 := by
          rw [← Finset.sum_product']
          refine Finset.sum_involution
            (fun p _ => if h : p.2.1 < p.1.1 then (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
              else (p.2.succ, ⟨p.1.1, by omega⟩))
            (fun ⟨i, j⟩ _ => by
              dsimp only; split_ifs with h
              · dsimp only [Fin.val_castSucc]
                rw [← contractAdj_comm j i h x,
                  neg_one_pow_eq_neg (a := j.1 + 1 + (i.1 - 1 + 1)) (b := i.1 + 1 + (j.1 + 1))
                    (by omega), neg_smul, add_neg_cancel]
              · dsimp only [Fin.val_succ]
                have hcc := contractAdj_comm (⟨i.1, by omega⟩ : Fin r) j.succ (by dsimp; omega) x
                rw [show (⟨i.1, by omega⟩ : Fin r).castSucc = i from Fin.ext rfl,
                  show (⟨j.succ.1 - 1, by omega⟩ : Fin r) = j from Fin.ext (by simp)] at hcc
                rw [hcc, neg_one_pow_eq_neg (a := j.1 + 1 + 1 + (i.1 + 1))
                  (b := i.1 + 1 + (j.1 + 1)) (by omega), neg_smul, add_neg_cancel])
            (fun ⟨i, j⟩ _ _ => by
              dsimp only; split_ifs <;>
                (intro he; have := congrArg (fun p => p.1.1) he; dsimp at this; omega))
            (fun _ _ => Finset.mem_univ _)
            (fun ⟨i, j⟩ _ => by
              dsimp only; by_cases h : j.1 < i.1
              · rw [dif_pos h, dif_neg (by dsimp; omega)]
                exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
              · rw [dif_neg h, dif_pos (by dsimp; omega)]
                exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp)))
        have hp1' : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
            kMulLeft (contractAdj i x 0) (psiK β r (Fin.tail (contractAdj i x)))) = _ := hp1
        have hp3' : (∑ i : Fin (r + 1), ∑ j : Fin r, ((-1 : ℤ) ^ (i.1 + 1 + (j.1 + 1))) •
            psiK β r (contractAdj j (contractAdj i x))) = 0 := hp3
        have hp2' : (∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i.1 + 1 + (r + 1))) •
            kMulRight β (psiK β r (Fin.init (contractAdj i x))) (contractAdj i x (Fin.last r))) = _ := hp2
        simp only [Finset.smul_sum, smul_smul, ← neg_one_pow_add]
        rw [hp1', hp3', hp2']
        have hx1 : x (Fin.succ 0) = x 1 := rfl
        have hxl : x (Fin.last r).succ = x (Fin.last (r + 1)) := rfl
        have hx0 : x (0 : Fin (r + 1)).castSucc = x 0 := rfl
        have htt : Fin.tail (Fin.tail x) = (fun j : Fin r => x j.succ.succ) := rfl
        have htx : Fin.tail x = (fun k : Fin (r + 1) => x k.succ) := rfl
        have hix : Fin.init x = (fun k : Fin (r + 1) => x k.castSucc) := rfl
        have hii : Fin.init (Fin.init x) = (fun j : Fin r => x j.castSucc.castSucc) := rfl
        have hit : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := rfl
        rw [htt, hit, htx, hii, hix, hx1, hxl, hx0, neg_one_pow_succ (r + 1), neg_smul]; abel
      have h := dK_sK_succ β r (barBdK β (r + 1) (psiK β (r + 1)) x)
      rwa [hd, map_zero, add_zero] at h

noncomputable def psiCochain {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (q : ℕ)
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) :
    HochschildCochain K (UniversalEnvelopingAlgebra K G) q :=
  (evalK β f).compMultilinearMap (psiK β q)

lemma hochschildDiff_psiCochain {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (q : ℕ)
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) :
    hochschildDiff q (psiCochain β q f) = psiCochain β (q + 1) (ceDiffLin selfUeaAct q f) := by
  ext x
  change hochschildDiffEval (psiCochain β q f) x = evalK β (ceDiffLin selfUeaAct q f) (psiK β (q + 1) x)
  rw [← evalK_dK, dK_psiK]
  simp only [barBdK, map_add, map_sum, map_zsmul, evalK_mulLeft, evalK_mulRight]
  rfl

def barShIter {N : Type} : (q : ℕ) → (Fin q → N) → List (ℤ × (Fin q → N))
  | 0, _ => [(1, Fin.elim0)]
  | q + 1, b =>
      (barShIter q (Fin.tail b)).flatMap fun p =>
        (List.finRange (q + 1)).map fun k =>
          (p.1 * (-1 : ℤ) ^ k.1, k.insertNth (b 0) p.2)

lemma eval_barShIter {K G : Type} [CommRing K] [LieRing G] [LieAlgebra K G] :
    ∀ (q : ℕ) (b : Fin q → G) (g : HochschildCochain K (UniversalEnvelopingAlgebra K G) q),
      ((barShIter q (fun i => UniversalEnvelopingAlgebra.ι K (b i))).map
        fun p => p.1 • g p.2).sum = altUea q g b
  | 0, _, g => by simp [barShIter, altUea_apply, shIter, hCast_apply]
  | q + 1, b, g => by
      have hsum_flat : ∀ {α : Type} (l : List α)
          (F : α → List (UniversalEnvelopingAlgebra K G)),
          ((l.flatMap F).map id).sum = (l.map fun a => (F a).sum).sum := fun l F => by
        induction l with
        | nil => rfl
        | cons a t ih => simp [List.flatMap_cons, List.sum_append, ← ih]
      simp only [barShIter, List.map_flatMap]
      have hrw : ((barShIter q (Fin.tail fun i => UniversalEnvelopingAlgebra.ι K (b i))).flatMap
          fun p => List.map (fun p' : ℤ × _ => p'.1 • g p'.2)
            (List.map (fun k : Fin (q + 1) =>
              (p.1 * (-1 : ℤ) ^ k.1, k.insertNth (UniversalEnvelopingAlgebra.ι K (b 0)) p.2))
              (List.finRange (q + 1)))).sum =
          ((barShIter q (fun j => UniversalEnvelopingAlgebra.ι K (Fin.tail b j))).map fun p =>
            p.1 • shMap (UniversalEnvelopingAlgebra.ι K (b 0)) g p.2).sum := by
        have h1 := hsum_flat (barShIter q (fun j => UniversalEnvelopingAlgebra.ι K (Fin.tail b j)))
          fun p => (List.finRange (q + 1)).map fun k : Fin (q + 1) =>
            (p.1 * (-1 : ℤ) ^ k.1) • g (k.insertNth (UniversalEnvelopingAlgebra.ι K (b 0)) p.2)
        simp only [List.map_id, List.map_map] at h1 ⊢
        refine h1.trans ?_; congr 1; apply List.map_congr_left
        intro p _
        change ((List.finRange (q + 1)).map fun k : Fin (q + 1) =>
            (p.1 * (-1 : ℤ) ^ k.1) • g (k.insertNth (UniversalEnvelopingAlgebra.ι K (b 0)) p.2)).sum =
          p.1 • ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) •
            g (k.insertNth (UniversalEnvelopingAlgebra.ι K (b 0)) p.2)
        rw [Finset.smul_sum, Fin.sum_univ_def]
        congr 1; apply List.map_congr_left; intro k _; rw [mul_smul]
      rw [hrw, eval_barShIter q (Fin.tail b)]
      conv_rhs => rw [← Fin.cons_self_tail b]
      simp only [altUea_apply]
      have hfc : (fun i : Fin (q + 1) => UniversalEnvelopingAlgebra.ι K (Fin.cons (b 0) (Fin.tail b) i)) =
          Fin.cons (UniversalEnvelopingAlgebra.ι K (b 0))
            (fun j : Fin q => UniversalEnvelopingAlgebra.ι K (Fin.tail b j)) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      change _ = shIter 0 (q + 1) (fun i => UniversalEnvelopingAlgebra.ι K (Fin.cons (b 0) (Fin.tail b) i)) _ _
      rw [hfc, shIter_cons q 0]; congr 2; rw [hCast_hCast]
      have hh : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : HochschildCochain K (UniversalEnvelopingAlgebra K G) (m₁ + 1)),
          hCast hm (shMap (UniversalEnvelopingAlgebra.ι K (b 0)) f) =
            shMap (UniversalEnvelopingAlgebra.ι K (b 0)) (hCast (congrArg (· + 1) hm) f) := by
        intro m₁ m₂ hm f; subst hm; rfl
      exact hh (Nat.zero_add q).symm g

noncomputable def psiPhiGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) (q : ℕ) (s : ExtIdx A q) : KMod K G A q :=
  ((barShIter q (fun i => UniversalEnvelopingAlgebra.ι K (β (s.1 i)))).map
    fun p => p.1 • psiK β q p.2).sum

lemma evalK_psiPhiGen {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ)
    (f : AlternatingMap K G (UniversalEnvelopingAlgebra K G) (Fin q)) (s : ExtIdx A q) :
    evalK β f (psiPhiGen β q s) = altUea q (psiCochain β q f) (fun i => β (s.1 i)) := by
  simp only [psiPhiGen, map_list_sum, List.map_map]
  have h : (List.map ((evalK β f) ∘ fun p : ℤ × _ => p.1 • psiK β q p.2)
      (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (s.1 i)))).sum =
      (List.map (fun p : ℤ × _ => p.1 • psiCochain β q f p.2)
        (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (s.1 i)))).sum := by
    congr 1; apply List.map_congr_left; intro p _; exact map_zsmul (evalK β f) p.1 _
  rw [h, eval_barShIter]

noncomputable def psiPhi {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) : KMod K G A q →ₗ[K] KMod K G A q :=
  kBimodLift β (psiPhiGen β q)

structure UeaBimod (K : Type) [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (M : Type) [AddCommGroup M] [Module K M] where
  lmul : UniversalEnvelopingAlgebra K I →ₗ[K] M →ₗ[K] M
  rmul : M →ₗ[K] UniversalEnvelopingAlgebra K I →ₗ[K] M
  lmul_one : ∀ m, lmul 1 m = m
  lmul_mul : ∀ u₁ u₂ m, lmul (u₁ * u₂) m = lmul u₁ (lmul u₂ m)
  rmul_one : ∀ m, rmul m 1 = m
  rmul_mul : ∀ m v₁ v₂, rmul (rmul m v₁) v₂ = rmul m (v₁ * v₂)
  lmul_rmul : ∀ u m v, lmul u (rmul m v) = rmul (lmul u m) v

noncomputable def selfBimod {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : UeaBimod K I (UniversalEnvelopingAlgebra K I) where
  lmul := LinearMap.mul K (UniversalEnvelopingAlgebra K I)
  rmul := LinearMap.mul K (UniversalEnvelopingAlgebra K I)
  lmul_one := one_mul
  lmul_mul _ _ _ := mul_assoc _ _ _
  rmul_one := mul_one
  rmul_mul m v₁ v₂ := mul_assoc m v₁ v₂
  lmul_rmul u m v := (mul_assoc u m v).symm

noncomputable def shiftBimod {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) :
    UeaBimod K I (UniversalEnvelopingAlgebra K I →ₗ[K] M) where
  lmul :=
    { toFun := fun u =>
        { toFun := fun T => T.comp (LinearMap.mulRight K u)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun u₁ u₂ => by ext T w; change T (w * (u₁ + u₂)) = T (w * u₁) + T (w * u₂); rw [mul_add, map_add]
      map_smul' := fun c u => by
        ext T w; change T (w * (c • u)) = c • T (w * u); rw [mul_smul_comm, map_smul] }
  rmul :=
    { toFun := fun T =>
        { toFun := fun v => (B.rmul.flip v).comp T
          map_add' := fun _ _ => by ext w; exact map_add (B.rmul (T w)) _ _
          map_smul' := fun _ _ => by ext w; exact map_smul (B.rmul (T w)) _ _ }
      map_add' := fun T₁ T₂ => by ext v w; change B.rmul (T₁ w + T₂ w) v = B.rmul (T₁ w) v + B.rmul (T₂ w) v; rw [map_add]; rfl
      map_smul' := fun c T => by ext v w; change B.rmul (c • T w) v = c • B.rmul (T w) v; rw [map_smul]; rfl }
  lmul_one T := by ext w; change T (w * 1) = T w; rw [mul_one]
  lmul_mul u₁ u₂ T := by ext w; change T (w * (u₁ * u₂)) = T (w * u₁ * u₂); rw [mul_assoc]
  rmul_one T := by ext w; exact B.rmul_one (T w)
  rmul_mul T v₁ v₂ := by ext w; exact B.rmul_mul (T w) v₁ v₂
  lmul_rmul _ _ _ := rfl

noncomputable def bimodLieAct {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) :
    I →ₗ[K] Module.End K M where
  toFun b := B.lmul (UniversalEnvelopingAlgebra.ι K b) -
    B.rmul.flip (UniversalEnvelopingAlgebra.ι K b)
  map_add' b₁ b₂ := by ext m; simp only [map_add, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.flip_apply]; abel
  map_smul' c b := by ext m; simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, RingHom.id_apply, smul_sub]

def bimodHDiffEval {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) {q : ℕ}
    (f : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (x : Fin (q + 1) → UniversalEnvelopingAlgebra K I) : M :=
  B.lmul (x 0) (f (Fin.tail x)) +
    (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • f (contractAdj i x)) +
    ((-1 : ℤ) ^ (q + 1)) • B.rmul (f (Fin.init x)) (x (Fin.last q))

def bimodHDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) (q : ℕ) :
    MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M →ₗ[K]
      MultilinearMap K (fun _ : Fin (q + 1) => UniversalEnvelopingAlgebra K I) M where
  toFun f :=
    { toFun := bimodHDiffEval B f
      map_update_add' := fun {dec} x k u v => by
        cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
        have hh : B.lmul (Function.update x k (u + v) 0) (f (Fin.tail (Function.update x k (u + v)))) =
            B.lmul (Function.update x k u 0) (f (Fin.tail (Function.update x k u))) +
              B.lmul (Function.update x k v 0) (f (Fin.tail (Function.update x k v))) := by
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [upd_self, update_tail_zero, map_add, LinearMap.add_apply]
          · simp only [upd_ne _ _ (Fin.succ_ne_zero j).symm, update_tail_succ, f.map_update_add, map_add]
        have ht : B.rmul (f (Fin.init (Function.update x k (u + v))))
              (Function.update x k (u + v) (Fin.last q)) =
            B.rmul (f (Fin.init (Function.update x k u))) (Function.update x k u (Fin.last q)) +
              B.rmul (f (Fin.init (Function.update x k v))) (Function.update x k v (Fin.last q)) := by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [upd_self, update_init_last, map_add]
          · simp only [upd_ne _ _ (Fin.castSucc_ne_last j).symm, update_init_castSucc,
              f.map_update_add, map_add, LinearMap.add_apply]
        have hm : ∀ i : Fin q, f (contractAdj i (Function.update x k (u + v))) =
            f (contractAdj i (Function.update x k u)) + f (contractAdj i (Function.update x k v)) :=
          fun i => by
            by_cases h1 : k.1 < i.1
            · simp only [contractAdj_update_lt x i k h1, f.map_update_add]
            · by_cases h2 : k = i.castSucc
              · subst h2; simp only [contractAdj_update_castSucc, add_mul, f.map_update_add]
              · by_cases h3 : k = i.succ
                · subst h3; simp only [contractAdj_update_succ, mul_add, f.map_update_add]
                · have h4 : i.1 + 1 < k.1 := by
                    have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
                    have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
                    omega
                  simp only [contractAdj_update_gt x i k h4, f.map_update_add]
        simp only [bimodHDiffEval, hh, ht, hm, smul_add, Finset.sum_add_distrib]; abel
      map_update_smul' := fun {dec} x k c u => by
        cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
        have hh : B.lmul (Function.update x k (c • u) 0) (f (Fin.tail (Function.update x k (c • u)))) =
            c • B.lmul (Function.update x k u 0) (f (Fin.tail (Function.update x k u))) := by
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [upd_self, update_tail_zero, map_smul, LinearMap.smul_apply]
          · simp only [upd_ne _ _ (Fin.succ_ne_zero j).symm, update_tail_succ, f.map_update_smul, map_smul]
        have ht : B.rmul (f (Fin.init (Function.update x k (c • u))))
              (Function.update x k (c • u) (Fin.last q)) =
            c • B.rmul (f (Fin.init (Function.update x k u))) (Function.update x k u (Fin.last q)) := by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [upd_self, update_init_last, map_smul]
          · simp only [upd_ne _ _ (Fin.castSucc_ne_last j).symm, update_init_castSucc,
              f.map_update_smul, map_smul, LinearMap.smul_apply]
        have hm : ∀ i : Fin q, f (contractAdj i (Function.update x k (c • u))) =
            c • f (contractAdj i (Function.update x k u)) := fun i => by
          by_cases h1 : k.1 < i.1
          · simp only [contractAdj_update_lt x i k h1, f.map_update_smul]
          · by_cases h2 : k = i.castSucc
            · subst h2; simp only [contractAdj_update_castSucc, smul_mul_assoc, f.map_update_smul]
            · by_cases h3 : k = i.succ
              · subst h3; simp only [contractAdj_update_succ, mul_smul_comm, f.map_update_smul]
              · have h4 : i.1 + 1 < k.1 := by
                  have : k.1 ≠ i.1 := fun e => h2 (Fin.ext e)
                  have : k.1 ≠ i.1 + 1 := fun e => h3 (Fin.ext e)
                  omega
                simp only [contractAdj_update_gt x i k h4, f.map_update_smul]
        have hzc : ∀ (n : ℤ) (w : M), n • (c • w) = c • (n • w) := fun n w => smul_comm n c w
        simp only [bimodHDiffEval, hh, ht, hm, hzc, ← Finset.smul_sum, smul_add] }
  map_add' f₁ f₂ := by
    ext x
    change B.lmul _ (f₁ _ + f₂ _) + (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • (f₁ _ + f₂ _)) +
      ((-1 : ℤ) ^ (q + 1)) • B.rmul (f₁ _ + f₂ _) _ = bimodHDiffEval B f₁ x + bimodHDiffEval B f₂ x
    simp only [bimodHDiffEval, map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]; abel
  map_smul' c f := by
    ext x
    change B.lmul _ (c • f _) + (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • (c • f _)) +
      ((-1 : ℤ) ^ (q + 1)) • B.rmul (c • f _) _ = c • bimodHDiffEval B f x
    have hzc : ∀ (n : ℤ) (w : M), n • (c • w) = c • (n • w) := fun n w => smul_comm n c w
    simp only [bimodHDiffEval, map_smul, LinearMap.smul_apply, hzc, ← Finset.smul_sum, smul_add]

lemma bimodHDiff_comp_zero {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) (q : ℕ)
    (f : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M) :
    bimodHDiff B (q + 1) (bimodHDiff B q f) = 0 := by
  classical
  ext x
  change bimodHDiffEval B (bimodHDiff B q f) x = 0
  have hrm_sum : ∀ {α : Type} (s : Finset α) (g : α → M) (v : UniversalEnvelopingAlgebra K I),
      B.rmul (∑ a ∈ s, g a) v = ∑ a ∈ s, B.rmul (g a) v := fun s g v =>
    map_sum (B.rmul.flip v) g s
  simp only [bimodHDiffEval, bimodHDiff, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk,
    map_add, LinearMap.add_apply, map_zsmul, map_sum,
    smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, ← neg_one_pow_add]
  have hp1 : (∑ j : Fin (q + 1),
      ((-1 : ℤ) ^ (j.1 + 1)) • B.lmul (contractAdj j x 0) (f (Fin.tail (contractAdj j x)))) =
      -B.lmul (x 0) (B.lmul (Fin.tail x 0) (f (Fin.tail (Fin.tail x)))) -
        ∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • B.lmul (x 0) (f (contractAdj i (Fin.tail x))) := by
    rw [Fin.sum_univ_succ]
    have h0 : contractAdj (0 : Fin (q + 1)) x 0 = x 0 * Fin.tail x 0 := by simp [contractAdj, Fin.tail]
    have hs : ∀ i : Fin q, contractAdj i.succ x 0 = x 0 := fun _ => by simp [contractAdj]
    simp only [Fin.val_zero, zero_add, pow_one, h0, B.lmul_mul,
      tail_contractAdj_zero, hs, tail_contractAdj_succ, Fin.val_succ,
      neg_one_pow_succ (_ + 1), neg_smul, one_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hp2 : (∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j.1 + 1 + (q + 1))) •
        B.rmul (f (Fin.init (contractAdj j x))) (contractAdj j x (Fin.last q))) =
      -(((-1 : ℤ) ^ (q + 2 + (q + 1))) •
          B.rmul (B.rmul (f (Fin.init (Fin.init x))) (Fin.init x (Fin.last q))) (x (Fin.last (q + 1)))) -
        ∑ i : Fin q, ((-1 : ℤ) ^ (q + 2 + (i.1 + 1))) •
          B.rmul (f (contractAdj i (Fin.init x))) (x (Fin.last (q + 1))) := by
    rw [Fin.sum_univ_castSucc]
    have hl : contractAdj (Fin.last q) x (Fin.last q) =
        Fin.init x (Fin.last q) * x (Fin.last (q + 1)) := by simp [contractAdj, Fin.init]
    have hc : ∀ i : Fin q, contractAdj i.castSucc x (Fin.last q) = x (Fin.last (q + 1)) := fun i => by
      dsimp only [contractAdj, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega)]; rfl
    simp only [hl, ← B.rmul_mul, init_contractAdj_last, hc, init_contractAdj_castSucc,
      Fin.val_castSucc, Fin.val_last]
    have hs1 : (-1 : ℤ) ^ (q + 1 + (q + 1)) = -((-1 : ℤ) ^ (q + 2 + (q + 1))) :=
      neg_one_pow_eq_neg (by omega)
    have hss : (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1 + (q + 1))) •
          B.rmul (f (contractAdj i (Fin.init x))) (x (Fin.last (q + 1)))) =
        -(∑ i : Fin q, ((-1 : ℤ) ^ (q + 2 + (i.1 + 1))) •
          B.rmul (f (contractAdj i (Fin.init x))) (x (Fin.last (q + 1)))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_one_pow_eq_neg (a := i.1 + 1 + (q + 1)) (b := q + 2 + (i.1 + 1)) (by omega), neg_smul]
    rw [hs1, neg_smul, hss]; abel
  have hp3 : (∑ j : Fin (q + 1), ∑ i : Fin q,
      ((-1 : ℤ) ^ (j.1 + 1 + (i.1 + 1))) • f (contractAdj i (contractAdj j x))) = 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_involution
      (fun p _ => if h : p.2.1 < p.1.1 then (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
        else (p.2.succ, ⟨p.1.1, by omega⟩))
      (fun ⟨j, i⟩ _ => ?_) (fun ⟨j, i⟩ _ _ => ?_) (fun _ _ => Finset.mem_univ _)
      (fun ⟨j, i⟩ _ => ?_)
    · dsimp only; split_ifs with h
      · rw [Fin.val_castSucc, ← contractAdj_comm i j h x,
          neg_one_pow_eq_neg (a := i.1 + 1 + (j.1 - 1 + 1)) (b := j.1 + 1 + (i.1 + 1)) (by omega),
          neg_smul, add_neg_cancel]
      · have hcc := contractAdj_comm (⟨j.1, by omega⟩ : Fin q) i.succ (by dsimp; omega) x
        have e1 : (⟨j.1, by omega⟩ : Fin q).castSucc = j := Fin.ext rfl
        have e2 : (⟨i.succ.1 - 1, by omega⟩ : Fin q) = i := Fin.ext (by simp)
        rw [e1, e2] at hcc
        rw [Fin.val_succ, hcc,
          neg_one_pow_eq_neg (a := i.1 + 1 + 1 + (j.1 + 1)) (b := j.1 + 1 + (i.1 + 1)) (by omega),
          neg_smul, add_neg_cancel]
    · dsimp only; split_ifs <;> (intro he; have := congrArg (fun p => p.1.1) he; dsimp at this; omega)
    · dsimp only; by_cases h : i.1 < j.1
      · rw [dif_pos h, dif_neg (by dsimp; omega)]; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
      · rw [dif_neg h, dif_pos (by dsimp; omega)]; exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, ← neg_one_pow_add]
  rw [hp1, hp2, hp3]
  have hf1 : Fin.tail x (Fin.last q) = x (Fin.last (q + 1)) := rfl
  have hf2 : Fin.init x 0 = x 0 := rfl
  have hit : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := rfl
  have hps : (-1 : ℤ) ^ (q + 1 + 1) = -((-1 : ℤ) ^ (q + 1)) := neg_one_pow_succ (q + 1)
  simp only [hf1, hf2, hit, B.lmul_rmul, hps, neg_smul]; abel

def shMapM {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ} (u : N) :
    MultilinearMap K (fun _ : Fin (q + 1) => N) M →ₗ[K]
      MultilinearMap K (fun _ : Fin q => N) M where
  toFun f :=
    { toFun := fun x => ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)
      map_update_add' := fun x i v₁ v₂ => by
        classical
        simp only [insertNth_update_succAbove, f.map_update_add, smul_add, Finset.sum_add_distrib]
      map_update_smul' := fun x i r v => by
        classical
        simp only [insertNth_update_succAbove, f.map_update_smul, smul_comm (_ : ℤ) r,
          ← Finset.smul_sum] }
  map_add' _ _ := by ext x; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r _ := by ext x; simp [smul_comm (_ : ℤ) r, ← Finset.smul_sum]

lemma shMapM_self {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ} (u : N)
    (f : MultilinearMap K (fun _ : Fin (q + 2) => N) M) :
    shMapM u (shMapM u f) = 0 := by
  classical
  ext x
  change (∑ l : Fin (q + 1), ((-1 : ℤ) ^ l.1) •
    ∑ k : Fin (q + 2), ((-1 : ℤ) ^ k.1) • f (k.insertNth u (l.insertNth u x))) = 0
  simp only [Finset.smul_sum, smul_smul, ← neg_one_pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun p _ => if h : p.2.1 ≤ p.1.1 then (⟨p.2.1, by omega⟩, p.1.succ)
      else (⟨p.2.1 - 1, by omega⟩, p.1.castSucc))
    (fun ⟨l, k⟩ _ => ?_) (fun ⟨l, k⟩ _ _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun ⟨l, k⟩ _ => ?_)
  · dsimp only; split_ifs with h
    · rw [Fin.val_succ, insertNth_comm u u l k h x,
        neg_one_pow_eq_neg (a := k.1 + (l.1 + 1)) (b := l.1 + k.1) (by omega),
        neg_smul, add_neg_cancel]
    · have hcc := insertNth_comm u u (⟨k.1 - 1, by omega⟩ : Fin (q + 1)) l.castSucc (by dsimp; omega) x
      have e1 : (⟨k.1 - 1, by omega⟩ : Fin (q + 1)).succ = k := Fin.ext (by dsimp; omega)
      have e2 : (⟨l.castSucc.1, l.2⟩ : Fin (q + 1)) = l := Fin.ext rfl
      rw [e1, e2] at hcc
      rw [Fin.val_castSucc, hcc,
        neg_one_pow_eq_neg (a := k.1 - 1 + l.1) (b := l.1 + k.1) (by omega),
        neg_smul, add_neg_cancel]
  · dsimp only; split_ifs <;> (intro he; have := congrArg (fun p => p.2.1) he; dsimp at this; omega)
  · dsimp only; by_cases h : k.1 ≤ l.1
    · rw [dif_pos h, dif_neg (by dsimp; omega)]; exact Prod.ext (Fin.ext (by dsimp)) (Fin.ext rfl)
    · rw [dif_neg h, dif_pos (by dsimp; omega)]; exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))

def shIterM {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] :
    (q : ℕ) → (Fin q → N) →
      (MultilinearMap K (fun _ : Fin q => N) M →ₗ[K] MultilinearMap K (fun _ : Fin 0 => N) M)
  | 0, _ => LinearMap.id
  | q + 1, u => (shIterM q (Fin.tail u)).comp (shMapM (u 0))

lemma shMapM_add_left {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ} (u v : N)
    (f : MultilinearMap K (fun _ : Fin (q + 1) => N) M) :
    shMapM (u + v) f = shMapM u f + shMapM v f := by
  ext x
  have h : ∀ k : Fin (q + 1), f (k.insertNth (u + v) x) =
      f (k.insertNth u x) + f (k.insertNth v x) := fun k => by
    rw [@insertNth_update_self N q _ u (u + v) k x, f.map_update_add,
      ← @insertNth_update_self N q _ u u k x, ← @insertNth_update_self N q _ u v k x]
  change (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth (u + v) x)) =
    (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)) +
      ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth v x)
  simp only [h, smul_add, Finset.sum_add_distrib]

lemma shMapM_smul_left {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ} (c : K) (u : N)
    (f : MultilinearMap K (fun _ : Fin (q + 1) => N) M) :
    shMapM (c • u) f = c • shMapM u f := by
  ext x
  have h : ∀ k : Fin (q + 1), f (k.insertNth (c • u) x) = c • f (k.insertNth u x) := fun k => by
    rw [@insertNth_update_self N q _ u (c • u) k x, f.map_update_smul,
      ← @insertNth_update_self N q _ u u k x]
  change (∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth (c • u) x)) =
    c • ∑ k : Fin (q + 1), ((-1 : ℤ) ^ k.1) • f (k.insertNth u x)
  have hzc : ∀ (n : ℤ) (w : M), n • (c • w) = c • (n • w) := fun n w => smul_comm n c w
  simp only [h, hzc, Finset.smul_sum]

lemma shIterM_adj {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] :
    ∀ (q : ℕ) (b : Fin (q + 1) → N) (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M)
      (i : Fin q), b i.castSucc = b i.succ → shIterM (q + 1) b g = 0
  | 0, _, _, i, _ => Fin.elim0 i
  | q' + 1, b, g, i, heq =>
      Fin.cases (fun he0 : b (0 : Fin (q' + 1)).castSucc = b (0 : Fin (q' + 1)).succ => by
        change shIterM q' (Fin.tail (Fin.tail b)) (shMapM (b 1) (shMapM (b 0) g)) = 0
        have he : b 0 = b 1 := he0
        rw [he, shMapM_self, map_zero])
        (fun j (hej : b j.succ.castSucc = b j.succ.succ) =>
          shIterM_adj q' (Fin.tail b) (shMapM (b 0) g) j hej) i heq

noncomputable def altUeaMAux {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {M : Type} [AddCommGroup M] [Module K M] :
    (q : ℕ) → ∀ (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M),
      { ψ : AlternatingMap K I M (Fin q) //
        ∀ b, ψ b = shIterM q (fun i => UniversalEnvelopingAlgebra.ι K (b i)) g Fin.elim0 }
  | 0, g =>
      ⟨{ toFun := fun _ => g Fin.elim0
         map_update_add' := fun _ i => Fin.elim0 i
         map_update_smul' := fun _ i => Fin.elim0 i
         map_eq_zero_of_eq' := fun _ i => Fin.elim0 i },
       fun _ => rfl⟩
  | q + 1, g =>
      have hval : ∀ b : Fin (q + 1) → I,
          (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (b 0)) g)).1 (Fin.tail b) =
            shIterM (q + 1) (fun i => UniversalEnvelopingAlgebra.ι K (b i)) g Fin.elim0 :=
        fun b => (altUeaMAux I q _).2 (Fin.tail b)
      ⟨mkAltOfAdj
        { toFun := fun b =>
            (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (b 0)) g)).1 (Fin.tail b)
          map_update_add' := fun {dec} b i v₁ v₂ => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            refine Fin.cases ?_ (fun j => ?_) i
            · simp only [upd_self, update_tail_zero, (altUeaMAux I q _).2, map_add,
                shMapM_add_left]; rfl
            · have h0 : ∀ w, Function.update b j.succ w 0 = b 0 :=
                fun w => upd_ne b w (Fin.succ_ne_zero j).symm
              change (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (Function.update b j.succ (v₁ + v₂) 0)) g)).1 _ =
                (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (Function.update b j.succ v₁ 0)) g)).1 _ +
                (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (Function.update b j.succ v₂ 0)) g)).1 _
              rw [h0, h0, h0, update_tail_succ, update_tail_succ, update_tail_succ,
                (altUeaMAux I q _).1.map_update_add]
          map_update_smul' := fun {dec} b i c v => by
            cases Subsingleton.elim dec (instDecidableEqFin (q + 1))
            refine Fin.cases ?_ (fun j => ?_) i
            · simp only [upd_self, update_tail_zero, (altUeaMAux I q _).2, map_smul,
                shMapM_smul_left]; rfl
            · have h0 : ∀ w, Function.update b j.succ w 0 = b 0 :=
                fun w => upd_ne b w (Fin.succ_ne_zero j).symm
              change (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (Function.update b j.succ (c • v) 0)) g)).1 _ =
                c • (altUeaMAux I q (shMapM (UniversalEnvelopingAlgebra.ι K (Function.update b j.succ v 0)) g)).1 _
              rw [h0, h0, update_tail_succ, update_tail_succ,
                (altUeaMAux I q _).1.map_update_smul] }
        (fun b i heq => (hval b).trans (congrArg (fun φ => φ Fin.elim0)
          (shIterM_adj q (fun t => UniversalEnvelopingAlgebra.ι K (b t)) g i (congrArg _ heq)))),
       hval⟩

noncomputable def altUeaM {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {M : Type} [AddCommGroup M] [Module K M] (q : ℕ) :
    MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M →ₗ[K]
      AlternatingMap K I M (Fin q) where
  toFun g := (altUeaMAux I q g).1
  map_add' g₁ g₂ := by ext b; simp only [AlternatingMap.add_apply, (altUeaMAux I q _).2, map_add]; rfl
  map_smul' c g := by ext b; simp only [AlternatingMap.smul_apply, (altUeaMAux I q _).2, map_smul]; rfl

lemma eval_barShIterM {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] :
    ∀ (q : ℕ) (b : Fin q → I)
      (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M),
      ((barShIter q fun i => UniversalEnvelopingAlgebra.ι K (b i)).map
        fun p => p.1 • g p.2).sum = altUeaM I q g b
  | 0, _, g => by simp [barShIter, altUeaM, altUeaMAux]
  | q + 1, b, g => by
      have hfl : ∀ {α : Type} (l : List α) (F : α → List M),
          (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := fun l F => by
        induction l with
        | nil => rfl
        | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
      change (((barShIter q _).flatMap _).map _).sum =
        altUeaM I q (shMapM (UniversalEnvelopingAlgebra.ι K (b 0)) g) (Fin.tail b)
      rw [← eval_barShIterM q (Fin.tail b), List.map_flatMap, hfl]
      congr 1; apply List.map_congr_left; intro pr _
      rw [List.map_map]; change _ = pr.1 • ∑ k : Fin (q + 1), _
      rw [Finset.smul_sum, Fin.sum_univ_def]
      congr 1; apply List.map_congr_left; intro k _; exact mul_smul pr.1 _ _

lemma altUeaM_bimodHDiff {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) :
    ∀ (q : ℕ) (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M),
      altUeaM I (q + 1) (bimodHDiff B q g) = ceDiffLin (bimodLieAct B) q (altUeaM I q g)
  | 0, g => by
      ext b
      change (∑ k : Fin 1, ((-1 : ℤ) ^ k.1) • bimodHDiffEval B g
        (k.insertNth (UniversalEnvelopingAlgebra.ι K (b 0)) Fin.elim0)) =
        bimodLieAct B (b 0) (g Fin.elim0)
      rw [Fin.sum_univ_one]
      let u0 := UniversalEnvelopingAlgebra.ι K (b 0)
      let f0 : Fin 1 → UniversalEnvelopingAlgebra K I :=
        @Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) 0 u0 Fin.elim0
      have ht : Fin.tail f0 = Fin.elim0 := funext fun i => Fin.elim0 i
      have hi : Fin.init f0 = Fin.elim0 := funext fun i => Fin.elim0 i
      change ((-1 : ℤ) ^ (0 : ℕ)) • (B.lmul (f0 0) (g (Fin.tail f0)) +
          ∑ i : Fin 0, ((-1 : ℤ) ^ (i.1 + 1)) • g (contractAdj i f0) +
          ((-1 : ℤ) ^ 1) • B.rmul (g (Fin.init f0)) (f0 0)) =
        B.lmul u0 (g Fin.elim0) - B.rmul (g Fin.elim0) u0
      have hf0 : f0 0 = u0 := @Fin.insertNth_apply_same _ (fun _ => UniversalEnvelopingAlgebra K I) 0 u0 Fin.elim0
      rw [pow_zero, one_smul, pow_one, neg_one_smul, Fin.sum_univ_zero, add_zero, hf0, ht, hi]
      exact (sub_eq_add_neg _ _).symm
  | r + 1, g => by
      classical
      let N := UniversalEnvelopingAlgebra K I
      let mLie : ∀ {p : ℕ}, I → MultilinearMap K (fun _ : Fin p => N) M →
          MultilinearMap K (fun _ : Fin p => N) M := fun {p} a h =>
        { toFun := fun x => bimodLieAct B a (h x) -
            ∑ i : Fin p, h (Function.update x i (envelopingAct I (a : L) (x i)))
          map_update_add' := fun {dec} x k v₁ v₂ => by
            cases Subsingleton.elim dec (instDecidableEqFin p)
            have hs : (∑ i : Fin p, h (Function.update (Function.update x k (v₁ + v₂)) i
                  (envelopingAct I (a : L) (Function.update x k (v₁ + v₂) i)))) =
                (∑ i : Fin p, h (Function.update (Function.update x k v₁) i
                  (envelopingAct I (a : L) (Function.update x k v₁ i)))) +
                (∑ i : Fin p, h (Function.update (Function.update x k v₂) i
                  (envelopingAct I (a : L) (Function.update x k v₂ i)))) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hik : i = k
              · subst hik; simp only [Function.update_self, Function.update_idem, map_add, h.map_update_add]
              · rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
                  Function.update_comm (Ne.symm hik), Function.update_comm (Ne.symm hik),
                  Function.update_comm (Ne.symm hik), h.map_update_add]
            rw [h.map_update_add, map_add, hs]; abel
          map_update_smul' := fun {dec} x k c v => by
            cases Subsingleton.elim dec (instDecidableEqFin p)
            rw [h.map_update_smul, map_smul, smul_sub, Finset.smul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i = k
            · subst hik; simp only [Function.update_self, Function.update_idem, map_smul, h.map_update_smul]
            · rw [Function.update_of_ne hik, Function.update_of_ne hik,
                Function.update_comm (Ne.symm hik), Function.update_comm (Ne.symm hik),
                h.map_update_smul] }
      have hcart : ∀ (b0 : I),
          shMapM (UniversalEnvelopingAlgebra.ι K b0) (bimodHDiff B (r + 1) g) +
            bimodHDiff B r (shMapM (UniversalEnvelopingAlgebra.ι K b0) g) = mLie b0 g := fun b0 => by
        let u0 : N := UniversalEnvelopingAlgebra.ι K b0
        ext x
        change (∑ k : Fin (r + 2), ((-1 : ℤ) ^ k.1) • bimodHDiffEval B g (k.insertNth u0 x)) +
          bimodHDiffEval B (shMapM u0 g) x =
          (B.lmul u0 (g x) - B.rmul (g x) u0) -
            ∑ i : Fin (r + 1), g (Function.update x i (envelopingAct I (b0 : L) (x i)))
        simp only [bimodHDiffEval, smul_add, Finset.sum_add_distrib, smul_smul, ← neg_one_pow_add]
        have hh : (∑ k : Fin (r + 2), ((-1 : ℤ) ^ k.1) •
            B.lmul ((@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) k u0 x) 0) (g (Fin.tail (@Fin.insertNth _ (fun _ => UniversalEnvelopingAlgebra K I) k u0 x)))) +
            B.lmul (x 0) (shMapM u0 g (Fin.tail x)) = B.lmul u0 (g x) := by
          rw [Fin.sum_univ_succ]
          have ht0 : Fin.tail (@Fin.insertNth _ (fun _ => N) 0 u0 x) = x := funext fun _ => by simp [Fin.tail]
          have hts : ∀ j : Fin (r + 1), Fin.tail (@Fin.insertNth _ (fun _ => N) j.succ u0 x) =
              @Fin.insertNth _ (fun _ => N) j u0 (Fin.tail x) := fun j => funext fun t => by
            by_cases h : t = j
            · subst h; simp [Fin.tail]
            · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
              change @Fin.insertNth _ (fun _ => N) j.succ u0 x (j.succAbove l).succ = _
              rw [← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
          have hs0 : ∀ j : Fin (r + 1), @Fin.insertNth _ (fun _ => N) j.succ u0 x 0 = x 0 := fun j => by
            rw [← Fin.succ_succAbove_zero j, Fin.insertNth_apply_succAbove]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.insertNth_apply_same, ht0, Fin.val_succ,
            neg_one_pow_succ, neg_smul, Finset.sum_neg_distrib, hts, hs0]
          dsimp only [shMapM, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
          simp only [map_sum, map_zsmul]; abel
        have ht : (∑ k : Fin (r + 2), ((-1 : ℤ) ^ (k.1 + (r + 2))) •
            B.rmul (g (Fin.init (@Fin.insertNth _ (fun _ => N) k u0 x)))
              (@Fin.insertNth _ (fun _ => N) k u0 x (Fin.last (r + 1)))) +
            ((-1 : ℤ) ^ (r + 1)) • B.rmul (shMapM u0 g (Fin.init x)) (x (Fin.last r)) =
            -B.rmul (g x) u0 := by
          rw [Fin.sum_univ_castSucc]
          have hil : Fin.init (@Fin.insertNth _ (fun _ => N) (Fin.last (r + 1)) u0 x) = x := funext fun j => by
            change @Fin.insertNth _ (fun _ => N) (Fin.last (r + 1)) u0 x j.castSucc = x j
            rw [← Fin.succAbove_last_apply j, Fin.insertNth_apply_succAbove]
          have hic : ∀ j : Fin (r + 1), Fin.init (@Fin.insertNth _ (fun _ => N) j.castSucc u0 x) =
              @Fin.insertNth _ (fun _ => N) j u0 (Fin.init x) := fun j => funext fun t => by
            by_cases h : t = j
            · subst h; simp [Fin.init]
            · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
              change @Fin.insertNth _ (fun _ => N) j.castSucc u0 x (j.succAbove l).castSucc = _
              rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
          have hcl : ∀ j : Fin (r + 1), @Fin.insertNth _ (fun _ => N) j.castSucc u0 x (Fin.last (r + 1)) =
              x (Fin.last r) := fun j => by
            have hle : j.castSucc ≤ (Fin.last r).castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)
            have hsa : j.castSucc.succAbove (Fin.last r) = Fin.last (r + 1) := Fin.succAbove_of_le_castSucc _ _ hle
            rw [← hsa, Fin.insertNth_apply_succAbove]
          simp only [Fin.val_last, hil, Fin.insertNth_apply_same, Fin.val_castSucc, hic, hcl,
            show (-1 : ℤ) ^ (r + 1 + (r + 2)) = -1 by
              simpa using neg_one_pow_eq_neg (a := r + 1 + (r + 2)) (b := 0) (by omega),
            neg_one_smul]
          have hrsum : B.rmul (shMapM u0 g (Fin.init x)) (x (Fin.last r)) =
              ∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.1) •
                B.rmul (g (j.insertNth u0 (Fin.init x))) (x (Fin.last r)) := by
            dsimp only [shMapM, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
            simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
          rw [hrsum, Finset.smul_sum]
          have hss : (∑ j : Fin (r + 1), ((-1 : ℤ) ^ (j.1 + (r + 2))) •
                B.rmul (g (j.insertNth u0 (Fin.init x))) (x (Fin.last r))) =
              -(∑ j : Fin (r + 1), ((-1 : ℤ) ^ (r + 1)) • ((-1 : ℤ) ^ j.1) •
                B.rmul (g (j.insertNth u0 (Fin.init x))) (x (Fin.last r))) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, ← neg_one_pow_add,
              neg_one_pow_eq_neg (a := j.1 + (r + 2)) (b := r + 1 + j.1) (by omega), neg_smul]
          rw [hss]; abel
        have hm : (∑ k : Fin (r + 2), ∑ i : Fin (r + 1),
            ((-1 : ℤ) ^ (k.1 + (i.1 + 1))) • g (contractAdj i (k.insertNth u0 x))) +
            (∑ j : Fin r, ((-1 : ℤ) ^ (j.1 + 1)) • shMapM u0 g (contractAdj j x)) =
            -(∑ i : Fin (r + 1), g (Function.update x i (envelopingAct I (b0 : L) (x i)))) := by
          have hmid0 := shMap_hochschildDiff_mid I r b0 g x
          rw [hmid0]; dsimp only [shMapM, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
          abel
        rw [← sub_eq_zero]
        have hsum0 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (sub_eq_zero.mpr hh) (sub_eq_zero.mpr ht))
          (sub_eq_zero.mpr hm)
        rw [add_zero, add_zero] at hsum0
        simp only [Finset.smul_sum, smul_smul, ← neg_one_pow_add] at hsum0 ⊢
        rw [← hsum0]; abel
      have hmLie_alt : ∀ (b0 : I) (p : ℕ) (h : MultilinearMap K (fun _ : Fin p => N) M)
          (c : Fin p → I),
          altUeaM I p (mLie b0 h) c =
            bimodLieAct B b0 (altUeaM I p h c) -
              ∑ j : Fin p, altUeaM I p h (Function.update c j ⁅b0, c j⁆) := by
        intro b0 p; induction p with
        | zero =>
            intro h c
            change bimodLieAct B b0 (h Fin.elim0) - ∑ i : Fin 0, _ = bimodLieAct B b0 (h Fin.elim0) - ∑ j : Fin 0, _
            simp
        | succ p ihp =>
            intro h c
            have hcomm : shMapM (UniversalEnvelopingAlgebra.ι K (c 0)) (mLie b0 h) =
                mLie b0 (shMapM (UniversalEnvelopingAlgebra.ι K (c 0)) h) -
                  shMapM (UniversalEnvelopingAlgebra.ι K ⁅b0, c 0⁆) h := by
              ext x
              dsimp only [shMapM, mLie, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
              have hsp : ∀ k : Fin (p + 1),
                  (∑ l : Fin (p + 1), h (Function.update
                    (k.insertNth (α := fun _ => N) (UniversalEnvelopingAlgebra.ι K (c 0)) x) l
                    (envelopingAct I (b0 : L)
                      (k.insertNth (α := fun _ => N)
                        (UniversalEnvelopingAlgebra.ι K (c 0)) x l)))) =
                  h (k.insertNth (α := fun _ => N) (UniversalEnvelopingAlgebra.ι K ⁅b0, c 0⁆) x) +
                    ∑ i : Fin p, h (k.insertNth (α := fun _ => N)
                      (UniversalEnvelopingAlgebra.ι K (c 0))
                      (Function.update x i (envelopingAct I (b0 : L) (x i)))) := fun k => by
                rw [Fin.sum_univ_succAbove _ k]
                refine congrArg₂ (· + ·) (congrArg h ?_)
                  (Finset.sum_congr rfl fun i _ => congrArg h ?_)
                · rw [Fin.insertNth_apply_same, envelopingAct_ι]
                  exact (insertNth_update_self _ _ k x).symm
                · rw [Fin.insertNth_apply_succAbove]
                  exact (insertNth_update_succAbove _ k x i _).symm
              simp only [map_sum, map_zsmul, hsp, smul_sub, smul_add, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, Finset.smul_sum]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
              exact (sub_add_eq_sub_sub _ _ _).trans (sub_right_comm _ _ _)
            have hcons : ∀ (f : MultilinearMap K (fun _ : Fin (p + 1) => N) M) (d : Fin (p + 1) → I),
                altUeaM I (p + 1) f d =
                  altUeaM I p (shMapM (UniversalEnvelopingAlgebra.ι K (d 0)) f) (Fin.tail d) :=
              fun _ _ => rfl
            rw [hcons _ c, hcomm, map_sub, AlternatingMap.sub_apply, ihp, ← hcons h c,
              Fin.sum_univ_succ]
            have h0 : altUeaM I (p + 1) h (Function.update c 0 ⁅b0, c 0⁆) =
                altUeaM I p (shMapM (UniversalEnvelopingAlgebra.ι K ⁅b0, c 0⁆) h) (Fin.tail c) := by
              rw [hcons, Function.update_self, update_tail_zero]
            have hs : ∀ j : Fin p, altUeaM I (p + 1) h (Function.update c j.succ ⁅b0, c j.succ⁆) =
                altUeaM I p (shMapM (UniversalEnvelopingAlgebra.ι K (c 0)) h)
                  (Function.update (Fin.tail c) j ⁅b0, Fin.tail c j⁆) := fun j => by
              rw [hcons, Function.update_of_ne (Fin.succ_ne_zero j).symm, update_tail_succ]; rfl
            simp only [h0, hs]; abel
      ext b
      let b0 := b 0; let bt := Fin.tail b
      change altUeaM I (r + 1) (shMapM (UniversalEnvelopingAlgebra.ι K b0) (bimodHDiff B (r + 1) g))
        bt = ceDiffLin (bimodLieAct B) (r + 1) (altUeaM I (r + 1) g) b
      rw [eq_sub_of_add_eq (hcart b0), map_sub, AlternatingMap.sub_apply,
        altUeaM_bimodHDiff B r, hmLie_alt b0 (r + 1) g bt]
      have hce := congrArg (fun ψ => ψ bt)
        (eq_sub_of_add_eq (ceInt_ceDiff_succ (bimodLieAct B) r b0 (altUeaM I (r + 1) g)))
      have hint : ceInt b0 (altUeaM I (r + 1) g) =
          altUeaM I r (shMapM (UniversalEnvelopingAlgebra.ι K b0) g) := by ext d; rfl
      have hce' := (eq_sub_of_add_eq (congrArg (fun ψ => ψ bt)
        (ceInt_ceDiff_succ (bimodLieAct B) r b0 (altUeaM I (r + 1) g)))).symm
      rw [hint] at hce'
      exact hce'.trans (congrArg (ceDiffLin (bimodLieAct B) (r + 1) (altUeaM I (r + 1) g))
        (Fin.cons_self_tail b))

noncomputable def kModBimod {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I) (q : ℕ) :
    UeaBimod K I (KMod K I A q) where
  lmul :=
    { toFun := fun u =>
        { toFun := kMulLeft u
          map_add' := kMulLeft_add u
          map_smul' := fun r z => kMulLeft_smul u r z }
      map_add' := fun u₁ u₂ => LinearMap.ext fun z => kMulLeft_add_left u₁ u₂ z
      map_smul' := fun r u => LinearMap.ext fun z => kMulLeft_smul_left r u z }
  rmul :=
    { toFun := fun z =>
        { toFun := kMulRight β z
          map_add' := kMulRight_add_right β z
          map_smul' := kMulRight_smul_right β z }
      map_add' := fun z₁ z₂ => LinearMap.ext fun v => kMulRight_add β z₁ z₂ v
      map_smul' := fun r z => LinearMap.ext fun v => kMulRight_smul β r z v }
  lmul_one := kMulLeft_one
  lmul_mul := kMulLeft_mul
  rmul_one := kMulRight_one β
  rmul_mul := kMulRight_mul β
  lmul_rmul := fun u m v => kMulLeft_kMulRight β u v m

lemma dK_psiPhi {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I)
    (q : ℕ) (s : ExtIdx A (q + 1)) :
    dK β q (psiPhiGen β (q + 1) s) = psiPhi β q (dKGen β q s) := by
  let B := kModBimod I β q
  have hmap : dK β q (psiPhiGen β (q + 1) s) =
      altUeaM I (q + 1) (bimodHDiff B q (psiK β q)) (fun i => β (s.1 i)) := by
    simp only [psiPhiGen, map_list_sum, List.map_map]
    rw [← eval_barShIterM (q + 1) (fun i => β (s.1 i)) (bimodHDiff B q (psiK β q))]
    congr 1; apply List.map_congr_left; intro p _
    simp only [Function.comp_apply, map_zsmul, dK_psiK]; rfl
  have hgen : ∀ t : ExtIdx A q,
      altUeaM I q (psiK β q) (fun i => β (t.1 i)) = psiPhiGen β q t := fun t =>
    (eval_barShIterM q (fun i => β (t.1 i)) (psiK β q)).symm
  have hwedge : ∀ v : Fin q → I,
      psiPhi β q (kWedge β q v) = altUeaM I q (psiK β q) v := fun v => by
    have heq : (psiPhi β q).compAlternatingMap (kWedge β q) = altUeaM I q (psiK β q) :=
      alt_ext_basis β fun t => by
        change kBimodLift β (psiPhiGen β q) (altFromBasis β kGen fun i => β (t.1 i)) = _
        rw [altFromBasis_basis, kBimodLift_kGen, hgen]
    exact congrArg (fun ψ => ψ v) heq
  rw [hmap, altUeaM_bimodHDiff B q (psiK β q)]
  cases q with
  | zero =>
      unfold psiPhi
      simp only [dKGen, map_sub, kBimodLift_mulLeft, kBimodLift_mulRight, kBimodLift_kGen, ← hgen]
      exact congrArg (bimodLieAct B (β (s.1 0))) (congrArg (altUeaM I 0 (psiK β 0)) (funext fun i => Fin.elim0 i))
  | succ k =>
      have hl : (ceDiffLin (bimodLieAct B) (k + 1) (altUeaM I (k + 1) (psiK β (k + 1))))
          (fun i => β (s.1 i)) =
          ceDiffEval (fun a m => bimodLieAct B a m) (k + 1)
            (altUeaM I (k + 1) (psiK β (k + 1))) (fun i => β (s.1 i)) := rfl
      rw [hl]; dsimp only [dKGen, ceDiffEval]
      rw [map_add]
      refine congrArg₂ ((· + ·) : KMod K I A (k + 1) → KMod K I A (k + 1) → KMod K I A (k + 1)) ?_ ?_
      · rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_sub, psiPhi, kBimodLift_mulLeft, kBimodLift_mulRight,
          kBimodLift_kGen, ← hgen (remExt i s)]; rfl
      · simp only [map_sum, map_zsmul, hwedge]

noncomputable def hK {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I) :
    (q : ℕ) → KMod K I A q →ₗ[K] KMod K I A (q + 1)
  | 0 => 0
  | q + 1 => kBimodLift β fun s =>
      sK β (q + 1) (psiPhiGen β (q + 1) s - kGen s - hK I β q (dKGen β q s))

lemma dK_hK {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I) :
    ∀ (q : ℕ) (z : KMod K I A q),
      psiPhi β q z - z =
        dK β q (hK I β q z) +
          (match q with | 0 => 0 | r + 1 => hK I β r (dK β r z))
  | 0, z => by
      simp only [hK, LinearMap.zero_apply, map_zero, add_zero]
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ =>
          calc psiPhi β 0 (z₁ + z₂) - (z₁ + z₂)
              = (psiPhi β 0 z₁ - z₁) + (psiPhi β 0 z₂ - z₂) := by rw [map_add]; abel
            _ = 0 := by rw [h₁, h₂, add_zero]
      | single sm u =>
          rw [← kSingle_eq_bimod β sm.1 sm.2 u, psiPhi, kBimodLift_mulLeft, kBimodLift_mulRight,
            kBimodLift_kGen]
          have hg : psiPhiGen β 0 sm.1 = kGen sm.1 := by
            simp only [psiPhiGen, barShIter, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, one_smul]
            exact congrArg kGen (extIdx_zero_unique _ _)
          rw [hg, sub_self]
  | q + 1, z => by
      have hgen : ∀ s : ExtIdx A (q + 1),
          psiPhiGen β (q + 1) s - kGen s =
            dK β (q + 1) (hK I β (q + 1) (kGen s)) + hK I β q (dKGen β q s) := fun s => by
        have hclosed : dK β q (psiPhiGen β (q + 1) s - kGen s - hK I β q (dKGen β q s)) = 0 := by
          rw [map_sub, map_sub, dK_psiPhi I β q s]
          have hd : dK β q (kGen s) = dKGen β q s := kBimodLift_kGen β _ s
          rw [hd]
          have hih := dK_hK I β q (dKGen β q s)
          cases q with
          | zero => dsimp only at hih; rw [add_zero] at hih; rw [hih, sub_self]
          | succ r =>
              dsimp only at hih
              have hdd : dK β r (dKGen β (r + 1) s) = 0 := by
                rw [← hd]; exact dK_comp_zero β r (kGen s)
              rw [hdd, map_zero, add_zero] at hih
              rw [hih, sub_self]
        have hh : hK I β (q + 1) (kGen s) =
            sK β (q + 1) (psiPhiGen β (q + 1) s - kGen s - hK I β q (dKGen β q s)) :=
          kBimodLift_kGen β _ s
        rw [hh]
        have hs := dK_sK_succ β q (psiPhiGen β (q + 1) s - kGen s - hK I β q (dKGen β q s))
        rw [hclosed, map_zero, add_zero] at hs
        rw [hs]; abel
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ =>
          calc psiPhi β (q + 1) (z₁ + z₂) - (z₁ + z₂)
              = (psiPhi β (q + 1) z₁ - z₁) + (psiPhi β (q + 1) z₂ - z₂) := by rw [map_add]; abel
            _ = _ := by rw [h₁, h₂]; simp only [map_add]; abel
      | single sm u =>
          have hhL : ∀ r u' w, hK I β r (kMulLeft u' w) = kMulLeft u' (hK I β r w) := by
            rintro (_ | r) u' w
            · simp [hK, kMulLeft_zero]
            · exact kBimodLift_mulLeft β _ u' w
          have hhR : ∀ r w v', hK I β r (kMulRight β w v') = kMulRight β (hK I β r w) v' := by
            rintro (_ | r) w v'
            · simp [hK, kMulRight_zero]
            · exact kBimodLift_mulRight β _ w v'
          have hsubLR : ∀ x y : KMod K I A (q + 1),
              kMulLeft u (kMulRight β x (monoToU β sm.2)) -
                kMulLeft u (kMulRight β y (monoToU β sm.2)) =
              kMulLeft u (kMulRight β (x - y) (monoToU β sm.2)) := fun x y => by
            rw [show x - y = x + -y from sub_eq_add_neg x y, kMulRight_add, kMulLeft_add]
            have h1 : kMulRight β (-y) (monoToU β sm.2) = -kMulRight β y (monoToU β sm.2) := by
              simpa using kMulRight_smul β (-1 : K) y _
            have h2 : ∀ t : KMod K I A (q + 1), kMulLeft u (-t) = -kMulLeft u t := fun t => by
              simpa using kMulLeft_smul u (-1 : K) t
            rw [h1, h2, ← sub_eq_add_neg]
          rw [← kSingle_eq_bimod β sm.1 sm.2 u, psiPhi, kBimodLift_mulLeft, kBimodLift_mulRight,
            kBimodLift_kGen, hsubLR, hgen sm.1, kMulRight_add, kMulLeft_add]
          congr 1
          · simp only [dK, hhL, hhR, kBimodLift_mulLeft, kBimodLift_mulRight]
          · simp only [dK, kBimodLift_mulLeft, kBimodLift_mulRight, kBimodLift_kGen, hhL, hhR]

lemma ce_surjective {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I)
    (q : ℕ) (f : AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin q))
    (hf : ceDiffLin selfUeaAct q f = 0) :
    ∃ h : HochschildCochain K (UniversalEnvelopingAlgebra K I) q,
      hochschildDiff q h = 0 ∧
        (match q with
         | 0 => altUea 0 h = f
         | r + 1 => ∃ e : AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin r),
             altUea (r + 1) h - f = ceDiffLin selfUeaAct r e) := by
  have hev0 : ∀ {r : ℕ} (w : KMod K I A r),
      evalK β (0 : AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin r)) w = 0 :=
    fun w => Finset.sum_eq_zero fun _ _ => by simp
  refine ⟨psiCochain β q f, by rw [hochschildDiff_psiCochain, hf]; ext x; exact hev0 _, ?_⟩
  cases q with
  | zero =>
      refine alt_ext_basis β fun s => ?_
      rw [← evalK_psiPhiGen, ← sub_eq_zero, ← evalK_kGen, ← map_sub]
      have hd := dK_hK I β 0 (kGen s)
      dsimp only at hd
      have : psiPhiGen β 0 s = psiPhi β 0 (kGen s) := (kBimodLift_kGen β _ s).symm
      rw [this, hd, add_zero, hK, LinearMap.zero_apply, map_zero, map_zero]
  | succ r =>
      refine ⟨altFromBasis β fun t => evalK β f (hK I β r (kGen t)), alt_ext_basis β fun s => ?_⟩
      change altUea (r + 1) (psiCochain β (r + 1) f) _ - f _ = _
      rw [← evalK_psiPhiGen, ← evalK_kGen, ← map_sub]
      have hd := dK_hK I β (r + 1) (kGen s)
      dsimp only at hd
      rw [show psiPhiGen β (r + 1) s = psiPhi β (r + 1) (kGen s) from
        (kBimodLift_kGen β _ s).symm, hd, map_add, evalK_dK, hf,
        show evalK β (0 : AlternatingMap K I _ _) _ = 0 from
          Finset.sum_eq_zero (fun _ _ => by simp), zero_add]
      let e := altFromBasis β fun t => evalK β f (hK I β r (kGen t))
      have heval_e : ∀ w : KMod K I A r, evalK β f (hK I β r w) = evalK β e w := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | single sm u =>
            have hhL : ∀ u' t, hK I β r (kMulLeft u' t) = kMulLeft u' (hK I β r t) := by
              cases r with
              | zero => intro _ _; simp [hK, kMulLeft_zero]
              | succ _ => exact kBimodLift_mulLeft β _
            have hhR : ∀ t v', hK I β r (kMulRight β t v') = kMulRight β (hK I β r t) v' := by
              cases r with
              | zero => intro _ _; simp [hK, kMulRight_zero]
              | succ _ => exact kBimodLift_mulRight β _
            rw [← kSingle_eq_bimod β sm.1 sm.2 u, hhL, hhR, evalK_mulLeft, evalK_mulRight,
              evalK_mulLeft, evalK_mulRight, evalK_kGen]
            dsimp only [e]; rw [altFromBasis_basis]
      rw [heval_e, evalK_dK, evalK_kGen]

noncomputable def bimodKPair {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
    {A : Type} [LinearOrder A] (β : Module.Basis A K I) {q : ℕ}
    (f : AlternatingMap K I M (Fin q)) : KMod K I A q →ₗ[K] M :=
  kPair β (fun u => B.lmul u) B.rmul B.lmul_one B.lmul_mul
    (fun u₁ u₂ x => by simp [map_add]) (fun c u x => by simp [map_smul]) f

noncomputable def psiCochainM {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
    {A : Type} [LinearOrder A] (β : Module.Basis A K I) (q : ℕ)
    (f : AlternatingMap K I M (Fin q)) :
    MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M :=
  (bimodKPair B β f).compMultilinearMap (psiK β q)

abbrev BarChain (N : Type) (q : ℕ) : Type :=
  List (ℤ × N × (Fin q → N) × N)

def evalBarM {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (l : BarChain (UniversalEnvelopingAlgebra K I) q) : M :=
  (l.map fun e => e.1 • B.rmul (B.lmul e.2.1 (g e.2.2.1)) e.2.2.2).sum

def sBar {N : Type} [One N] {q : ℕ} (l : BarChain N q) : BarChain N (q + 1) :=
  l.map fun e => (e.1, 1, Fin.cons e.2.1 e.2.2.1, e.2.2.2)

def negBar {N : Type} {q : ℕ} (l : BarChain N q) : BarChain N q :=
  l.map fun e => (-e.1, e.2)

def dBarOne {N : Type} [Mul N] (q : ℕ) (e : ℤ × N × (Fin (q + 1) → N) × N) : BarChain N q :=
  [(e.1, e.2.1 * e.2.2.1 0, Fin.tail e.2.2.1, e.2.2.2)] ++
    ((List.finRange q).map fun i =>
      (e.1 * (-1 : ℤ) ^ (i.1 + 1), e.2.1, contractAdj i e.2.2.1, e.2.2.2)) ++
    [(e.1 * (-1 : ℤ) ^ (q + 1), e.2.1, Fin.init e.2.2.1, e.2.2.1 (Fin.last q) * e.2.2.2)]

def dBar {N : Type} [Mul N] (q : ℕ) (l : BarChain N (q + 1)) : BarChain N q :=
  l.flatMap (dBarOne q)

def bindBar {N : Type} [Mul N] {q₁ q₂ : ℕ} (F : (Fin q₁ → N) → BarChain N q₂)
    (l : BarChain N q₁) : BarChain N q₂ :=
  l.flatMap fun e => (F e.2.2.1).map fun d =>
    (e.1 * d.1, e.2.1 * d.2.1, d.2.2.1, d.2.2.2 * e.2.2.2)

lemma evalBarM_append {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (l₁ l₂ : BarChain (UniversalEnvelopingAlgebra K I) q) :
    evalBarM B g (l₁ ++ l₂) = evalBarM B g l₁ + evalBarM B g l₂ := by
  simp [evalBarM, List.map_append, List.sum_append]

lemma evalBarM_neg {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (l : BarChain (UniversalEnvelopingAlgebra K I) q) :
    evalBarM B g (negBar l) = -evalBarM B g l := by
  induction l with
  | nil => simp [evalBarM, negBar]
  | cons e t ih =>
      simp only [negBar, evalBarM, List.map_cons, List.sum_cons, neg_smul] at ih ⊢; rw [ih]; abel

lemma evalBarM_dBar {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) (q : ℕ)
    (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (l : BarChain (UniversalEnvelopingAlgebra K I) (q + 1)) :
    evalBarM B g (dBar q l) = evalBarM B (bimodHDiff B q g) l := by
  have hrs : ∀ {α : Type} (s : Finset α) (F : α → M) (v : UniversalEnvelopingAlgebra K I),
      B.rmul (∑ a ∈ s, F a) v = ∑ a ∈ s, B.rmul (F a) v := fun s F v => map_sum (B.rmul.flip v) F s
  induction l with
  | nil => rfl
  | cons e t ih =>
      rcases e with ⟨c, u, x, v⟩
      change evalBarM B g (dBarOne q (c, u, x, v) ++ dBar q t) =
        c • B.rmul (B.lmul u (bimodHDiffEval B g x)) v + evalBarM B (bimodHDiff B q g) t
      rw [evalBarM_append, ih]; congr 1
      simp only [dBarOne, evalBarM, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map, bimodHDiffEval, map_add,
        LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, B.lmul_mul, B.lmul_rmul,
        B.rmul_mul, smul_add, mul_smul]
      refine congrArg₂ ((· + ·) : M → M → M) (congrArg (c • B.rmul (B.lmul u (B.lmul (x 0) (g (Fin.tail x)))) v + ·) ?_) rfl
      rw [map_sum, hrs, Finset.smul_sum, Fin.sum_univ_def]
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, map_zsmul, LinearMap.smul_apply, mul_smul]

lemma evalBarM_dBar_sBar_succ {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) (r : ℕ)
    (g : MultilinearMap K (fun _ : Fin (r + 1) => UniversalEnvelopingAlgebra K I) M)
    (l : BarChain (UniversalEnvelopingAlgebra K I) (r + 1)) :
    evalBarM B g (dBar (r + 1) (sBar l)) + evalBarM B g (sBar (dBar r l)) = evalBarM B g l := by
  induction l with
  | nil => simp [evalBarM, sBar, dBar]
  | cons e t ih =>
      rcases e with ⟨c, u, x, v⟩
      have hd1 : dBar (r + 1) (sBar ((c, u, x, v) :: t)) =
          dBarOne (r + 1) (c, 1, Fin.cons u x, v) ++ dBar (r + 1) (sBar t) := rfl
      have hd2 : sBar (dBar r ((c, u, x, v) :: t)) =
          sBar (dBarOne r (c, u, x, v)) ++ sBar (dBar r t) := List.map_append ..
      rw [hd1, hd2, show evalBarM B g ((c, u, x, v) :: t) =
          c • B.rmul (B.lmul u (g x)) v + evalBarM B g t from rfl]
      rw [evalBarM_append, evalBarM_append]
      suffices hone : evalBarM B g (dBarOne (r + 1) (c, 1, Fin.cons u x, v)) +
          evalBarM B g (sBar (dBarOne r (c, u, x, v))) = c • B.rmul (B.lmul u (g x)) v by
        calc _ = (evalBarM B g (dBarOne (r + 1) (c, 1, Fin.cons u x, v)) +
              evalBarM B g (sBar (dBarOne r (c, u, x, v)))) +
              (evalBarM B g (dBar (r + 1) (sBar t)) + evalBarM B g (sBar (dBar r t))) := by abel
          _ = _ := by rw [hone, ih]
      simp only [dBarOne, sBar, List.map_append, evalBarM, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map, one_mul, Fin.cons_zero,
        B.lmul_one]
      have ht0 : Fin.tail (Fin.cons u x : Fin (r + 2) → _) = x := funext fun _ => rfl
      have hca0 : contractAdj (0 : Fin (r + 1)) (Fin.cons u x) = Fin.cons (u * x 0) (Fin.tail x) :=
        funext fun s => Fin.cases rfl (fun _ => rfl) s
      have hcas : ∀ i : Fin r, contractAdj i.succ (Fin.cons u x) = Fin.cons u (contractAdj i x) :=
        fun i => funext fun s => Fin.cases rfl (fun j => by
          simp only [contractAdj, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq, Fin.cons_succ]
          split_ifs <;> rfl) s
      have hi0 : Fin.init (Fin.cons u x : Fin (r + 2) → _) = (Fin.cons u (Fin.init x) : Fin (r + 1) → _) :=
        funext fun s => Fin.cases rfl (fun _ => rfl) s
      have hl0 : (Fin.cons u x : Fin (r + 2) → _) (Fin.last (r + 1)) = x (Fin.last r) := rfl
      have hmid : (List.map ((fun e : ℤ × _ × _ × _ =>
            e.1 • B.rmul (B.lmul e.2.1 (g e.2.2.1)) e.2.2.2) ∘ fun i : Fin (r + 1) =>
            (c * (-1 : ℤ) ^ (i.1 + 1), (1 : UniversalEnvelopingAlgebra K I),
              contractAdj i (Fin.cons u x), v)) (List.finRange (r + 1))).sum =
          -(c • B.rmul (g (Fin.cons (u * x 0) (Fin.tail x))) v) -
            (List.map ((fun e : ℤ × _ × _ × _ =>
                e.1 • B.rmul (B.lmul e.2.1 (g e.2.2.1)) e.2.2.2) ∘
              (fun e : ℤ × _ × _ × _ =>
                (e.1, (1 : UniversalEnvelopingAlgebra K I), Fin.cons e.2.1 e.2.2.1, e.2.2.2)) ∘
              fun i : Fin r => (c * (-1 : ℤ) ^ (i.1 + 1), u, contractAdj i x, v))
              (List.finRange r)).sum := by
        rw [← Fin.sum_univ_def, Fin.sum_univ_succ, ← Fin.sum_univ_def]
        simp only [Function.comp_apply, Fin.val_zero, zero_add, pow_one, mul_neg, mul_one,
          neg_smul, B.lmul_one, hca0, Fin.val_succ, neg_one_pow_succ (_ + 1),
          Finset.sum_neg_distrib, hcas, sub_eq_add_neg]
      rw [ht0, hi0, hl0, hmid, neg_one_pow_succ (r + 1), mul_neg, neg_smul]; abel

noncomputable def phiBar {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G] [LinearOrder A]
    (β : Module.Basis A K G) (q : ℕ) (z : KMod K G A q) :
    BarChain (UniversalEnvelopingAlgebra K G) q :=
  z.support.toList.flatMap fun sm =>
    (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i))).map fun p =>
      (p.1, z sm, p.2, monoToU β sm.2)

lemma evalBarM_phiBar {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
    {A : Type} [LinearOrder A] (β : Module.Basis A K I) (q : ℕ)
    (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
    (z : KMod K I A q) :
    evalBarM B g (phiBar β q z) = bimodKPair B β (altUeaM I q g) z := by
  have hfl : ∀ {α : Type} (l : List α) (F : α → List M),
      (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := fun l F => by
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  simp only [evalBarM, phiBar, List.map_flatMap, hfl, List.map_map]
  have hterm : ∀ sm : ExtIdx A q × Mono A,
      (List.map ((fun e : ℤ × _ × _ × _ => e.1 • B.rmul (B.lmul e.2.1 (g e.2.2.1)) e.2.2.2) ∘
        fun p : ℤ × _ => (p.1, z sm, p.2, monoToU β sm.2))
        (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i)))).sum =
      B.lmul (z sm) (B.rmul (altUeaM I q g (fun i => β (sm.1.1 i))) (monoToU β sm.2)) := fun sm => by
    rw [← eval_barShIterM q (fun i => β (sm.1.1 i)) g]
    induction (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i))) with
    | nil => simp
    | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_add, LinearMap.add_apply,
          map_zsmul, LinearMap.smul_apply, B.lmul_rmul, ih]
  have hmap : (z.support.toList.map fun sm =>
      (List.map ((fun e : ℤ × _ × _ × _ => e.1 • B.rmul (B.lmul e.2.1 (g e.2.2.1)) e.2.2.2) ∘
        fun p : ℤ × _ => (p.1, z sm, p.2, monoToU β sm.2))
        (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i)))).sum).sum =
      (z.support.toList.map fun sm =>
        B.lmul (z sm) (B.rmul (altUeaM I q g (fun i => β (sm.1.1 i))) (monoToU β sm.2))).sum := by
    congr 1; exact List.map_congr_left fun sm _ => hterm sm
  rw [hmap, Finset.sum_map_toList]; rfl

noncomputable def hBarChain {K G A : Type} [CommRing K] [LieRing G] [LieAlgebra K G]
    [LinearOrder A] (β : Module.Basis A K G) :
    (q : ℕ) → (Fin q → UniversalEnvelopingAlgebra K G) →
      BarChain (UniversalEnvelopingAlgebra K G) (q + 1)
  | 0, _ => []
  | q + 1, x =>
      sBar (phiBar β (q + 1) (psiK β (q + 1) x) ++ [(-1, 1, x, 1)] ++
        negBar (bindBar (hBarChain β q) (dBarOne q (1, 1, x, 1))))

lemma evalBarM_bindBar {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M) {q₁ q₂ : ℕ}
    (F : (Fin q₁ → UniversalEnvelopingAlgebra K I) → BarChain (UniversalEnvelopingAlgebra K I) q₂)
    (g : MultilinearMap K (fun _ : Fin q₂ => UniversalEnvelopingAlgebra K I) M)
    (l : BarChain (UniversalEnvelopingAlgebra K I) q₁)
    (hF : MultilinearMap K (fun _ : Fin q₁ => UniversalEnvelopingAlgebra K I) M)
    (hFeq : ∀ y, hF y = evalBarM B g (F y)) :
    evalBarM B g (bindBar F l) = evalBarM B hF l := by
  induction l with
  | nil => rfl
  | cons e t ih =>
      rcases e with ⟨c, u, y, v⟩
      change evalBarM B g (_ ++ bindBar F t) =
        c • B.rmul (B.lmul u (hF y)) v + evalBarM B hF t
      rw [evalBarM_append, ih, hFeq y]; congr 1
      dsimp only [evalBarM]
      induction (F y) with
      | nil => simp
      | cons d s ihs =>
          simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, smul_add]
          rw [← ihs]
          congr 1
          simp only [map_zsmul, LinearMap.smul_apply, mul_smul, B.lmul_mul, B.rmul_mul, B.lmul_rmul]

def consFixedMap {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M) (u : N) :
    MultilinearMap K (fun _ : Fin q => N) M where
  toFun z := g (Fin.cons u z)
  map_update_add' z i a₁ a₂ := by
    classical
    have hc : ∀ w, (Fin.cons u (Function.update z i w) : Fin (q + 1) → N) =
        Function.update (Fin.cons u z : Fin (q + 1) → N) i.succ w :=
      fun w => cons_update_succ u w z i
    rw [hc, hc, hc, g.map_update_add]
  map_update_smul' z i c a := by
    classical
    have hc : ∀ w, (Fin.cons u (Function.update z i w) : Fin (q + 1) → N) =
        Function.update (Fin.cons u z : Fin (q + 1) → N) i.succ w :=
      fun w => cons_update_succ u w z i
    rw [hc, hc, g.map_update_smul]

lemma cons_zero_apply {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M) (z : Fin q → N) :
    g (Fin.cons 0 z) = 0 := by
  classical
  have : (Fin.cons (0 : N) z : Fin (q + 1) → N) =
      Function.update (Fin.cons (0 : N) z : Fin (q + 1) → N) 0 0 :=
    cons_update_zero 0 0 z
  rw [this, g.map_update_zero]

lemma cons_add_apply {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M) (u₁ u₂ : N) (z : Fin q → N) :
    g (Fin.cons (u₁ + u₂) z) = g (Fin.cons u₁ z) + g (Fin.cons u₂ z) := by
  classical
  have hc : ∀ w, (Fin.cons w z : Fin (q + 1) → N) =
      Function.update (Fin.cons (0 : N) z : Fin (q + 1) → N) 0 w :=
    fun w => cons_update_zero 0 w z
  rw [hc (u₁ + u₂), g.map_update_add, ← hc, ← hc]

lemma cons_smul_apply {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M) (c : K) (u : N) (z : Fin q → N) :
    g (Fin.cons (c • u) z) = c • g (Fin.cons u z) := by
  classical
  have hc : ∀ w, (Fin.cons w z : Fin (q + 1) → N) =
      Function.update (Fin.cons (0 : N) z : Fin (q + 1) → N) 0 w :=
    fun w => cons_update_zero 0 w z
  rw [hc (c • u), g.map_update_smul, ← hc]

def consShiftMap {K N M : Type} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {q : ℕ}
    (g : MultilinearMap K (fun _ : Fin (q + 1) => N) M) :
    MultilinearMap K (fun _ : Fin q => N) (N →ₗ[K] M) where
  toFun y :=
    { toFun := fun u => g (Fin.cons u y)
      map_add' := fun u₁ u₂ => cons_add_apply g u₁ u₂ y
      map_smul' := fun c u => cons_smul_apply g c u y }
  map_update_add' y i v₁ v₂ := by ext u; exact (consFixedMap g u).map_update_add y i v₁ v₂
  map_update_smul' y i c v := by ext u; exact (consFixedMap g u).map_update_smul y i c v

lemma evalBarM_sBar_linear {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
    {A : Type} [LinearOrder A] (β : Module.Basis A K I) (q : ℕ)
    (g : MultilinearMap K (fun _ : Fin (q + 1) => UniversalEnvelopingAlgebra K I) M) :
    ∃ Lf : KMod K I A q →ₗ[K] M, ∀ z, Lf z = evalBarM B g (sBar (phiBar β q z)) := by
  let term : ExtIdx A q × Mono A → UniversalEnvelopingAlgebra K I → M := fun sm u =>
    ((barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i))).map
      fun p => p.1 • B.rmul (g (Fin.cons u p.2)) (monoToU β sm.2)).sum
  have ht0 : ∀ sm, term sm 0 = 0 := fun sm => by simp [term, cons_zero_apply]
  have hta : ∀ sm u₁ u₂, term sm (u₁ + u₂) = term sm u₁ + term sm u₂ := fun sm u₁ u₂ => by
    dsimp only [term]
    induction (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i))) with
    | nil => simp
    | cons p t ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, cons_add_apply, map_add, LinearMap.add_apply,
          smul_add]; abel
  have hts : ∀ sm (c : K) u, term sm (c • u) = c • term sm u := fun sm c u => by
    dsimp only [term]
    induction (barShIter q fun i => UniversalEnvelopingAlgebra.ι K (β (sm.1.1 i))) with
    | nil => simp
    | cons p t ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, cons_smul_apply, map_smul, LinearMap.smul_apply,
          smul_comm (_ : ℤ) c, smul_add]
  refine ⟨{ toFun := fun z => z.sum term
            map_add' := fun _ _ => Finsupp.sum_add_index' ht0 hta
            map_smul' := fun c z => by
              rw [Finsupp.sum_smul_index' ht0, Finsupp.smul_sum]
              exact Finsupp.sum_congr fun sm _ => hts sm c _ }, fun z => ?_⟩
  have hfl : ∀ {α : Type} (l : List α) (F : α → List M),
      (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := fun l F => by
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  change z.sum term = _
  simp only [evalBarM, sBar, phiBar, List.map_flatMap, hfl, List.map_map, Finsupp.sum]
  rw [← Finset.sum_map_toList z.support]
  congr 1; apply List.map_congr_left; intro sm _
  dsimp only [term]; congr 1; apply List.map_congr_left; intro p _
  dsimp only [Function.comp_apply]; rw [B.lmul_one]

lemma evalBarM_hBar_multilinear {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {A : Type} [LinearOrder A] (β : Module.Basis A K I) :
    ∀ (q : ℕ) {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
      (g : MultilinearMap K (fun _ : Fin (q + 1) => UniversalEnvelopingAlgebra K I) M),
      ∃ H : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M,
        ∀ x, H x = evalBarM B g (hBarChain β q x)
  | 0, _, _, _, _, _ => ⟨0, fun _ => rfl⟩
  | q + 1, M, _, _, B, g => by
      let N := UniversalEnvelopingAlgebra K I
      obtain ⟨Lf, hLf⟩ := evalBarM_sBar_linear B β (q + 1) g
      let H1 := Lf.compMultilinearMap (psiK β (q + 1))
      let H2 := consFixedMap g 1
      have hsBar_bind : ∀ (u v : N) (y : Fin q → N),
          evalBarM B g (sBar (bindBar (hBarChain β q) [(1, u, y, v)])) =
            B.rmul (evalBarM B (consFixedMap g u) (hBarChain β q y)) v := fun u v y => by
        have hw1 : ∀ e ∈ hBarChain β q y, e.2.1 = 1 := by
          cases q with
          | zero => intro _ h; cases h
          | succ m =>
              intro e he; simp only [hBarChain, sBar, List.mem_map] at he
              rcases he with ⟨_, _, rfl⟩; rfl
        have hrs : ∀ l : List M, B.rmul l.sum v = (l.map fun m => B.rmul m v).sum := fun l =>
          map_list_sum (B.rmul.flip v) l
        simp only [bindBar, List.flatMap_cons, List.flatMap_nil, List.append_nil, sBar,
          evalBarM, hrs, List.map_map]
        congr 1; apply List.map_congr_left; intro e he
        dsimp only [Function.comp_apply, consFixedMap, MultilinearMap.coe_mk]
        simp only [hw1 e he, one_mul, B.lmul_one, map_zsmul, LinearMap.smul_apply, B.rmul_mul]
        exact congrArg (fun c => e.1 • B.rmul (g c) (e.2.2.2 * v))
          (funext fun k => Fin.cases (mul_one u) (fun _ => rfl) k)
      have hsc_bind : ∀ (c : ℤ) (u v : N) (y : Fin q → N),
          evalBarM B g (sBar (bindBar (hBarChain β q) [(c, u, y, v)])) =
            c • evalBarM B g (sBar (bindBar (hBarChain β q) [(1, u, y, v)])) := fun c u v y => by
        simp only [bindBar, List.flatMap_cons, List.flatMap_nil, List.append_nil, sBar,
          evalBarM, List.map_map]
        induction (hBarChain β q y) with
        | nil => simp
        | cons e t ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, smul_add, ih, one_mul]
            rw [mul_smul]
      obtain ⟨Hq1, hHq1⟩ := evalBarM_hBar_multilinear β q B H2
      have hpart : ∀ x : Fin (q + 1) → N,
          evalBarM B g (sBar (bindBar (hBarChain β q) (dBarOne q (1, 1, x, 1)))) =
            evalBarM B (consFixedMap g (x 0)) (hBarChain β q (Fin.tail x)) +
              (bimodHDiff B q Hq1 x - B.lmul (x 0) (Hq1 (Fin.tail x))) := fun x => by
        simp only [dBarOne, bindBar, List.flatMap_append, sBar, List.map_append, evalBarM_append,
          one_mul, mul_one]
        have h1 : evalBarM B g (sBar (bindBar (hBarChain β q) [(1, x 0, Fin.tail x, 1)])) =
            evalBarM B (consFixedMap g (x 0)) (hBarChain β q (Fin.tail x)) := by
          rw [hsBar_bind, B.rmul_one]
        have h2 : evalBarM B g (sBar (bindBar (hBarChain β q)
            ((List.finRange q).map fun i => ((-1 : ℤ) ^ (i.1 + 1), (1 : N), contractAdj i x, (1 : N))))) =
            ∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • Hq1 (contractAdj i x) := by
          rw [Fin.sum_univ_def]
          induction (List.finRange q) with
          | nil => rfl
          | cons i t ih =>
              have hsp : ∀ a l, evalBarM B g (sBar (bindBar (hBarChain β q) (a :: l))) =
                  evalBarM B g (sBar (bindBar (hBarChain β q) [a])) +
                  evalBarM B g (sBar (bindBar (hBarChain β q) l)) := fun a l => by
                change evalBarM B g (sBar (bindBar (hBarChain β q) ([a] ++ l))) = _
                simp only [bindBar, List.flatMap_append, sBar, List.map_append, evalBarM_append]
              rw [List.map_cons, hsp, List.map_cons, List.sum_cons, ih]; congr 1
              rw [hsc_bind, hsBar_bind, B.rmul_one, ← hHq1]
        have h3 : evalBarM B g (sBar (bindBar (hBarChain β q)
            [((-1 : ℤ) ^ (q + 1), 1, Fin.init x, x (Fin.last q))])) =
            ((-1 : ℤ) ^ (q + 1)) • B.rmul (Hq1 (Fin.init x)) (x (Fin.last q)) := by
          rw [hsc_bind, hsBar_bind, ← hHq1]
        change evalBarM B g (sBar (bindBar (hBarChain β q) [(1, x 0, Fin.tail x, 1)])) +
          evalBarM B g (sBar (bindBar (hBarChain β q) ((List.finRange q).map _))) +
          evalBarM B g (sBar (bindBar (hBarChain β q) [((-1 : ℤ) ^ (q + 1), 1, Fin.init x, x (Fin.last q))])) = _
        rw [h1, h2, h3]; change _ = _ + (bimodHDiffEval B Hq1 x - _)
        simp only [bimodHDiffEval]; abel
      let Hhead : MultilinearMap K (fun _ : Fin (q + 1) => N) M :=
        { toFun := fun x => evalBarM B (consFixedMap g (x 0)) (hBarChain β q (Fin.tail x))
          map_update_add' := fun x k u v => by
            classical
            refine Fin.cases ?_ (fun j => ?_) k
            · simp only [Function.update_self, update_tail_zero, evalBarM]
              induction (hBarChain β q (Fin.tail x)) with
              | nil => simp
              | cons e t ih =>
                  simp only [List.map_cons, List.sum_cons]; rw [ih]
                  dsimp only [consFixedMap, MultilinearMap.coe_mk]
                  simp only [cons_add_apply, map_add, LinearMap.add_apply, smul_add]; abel
            · obtain ⟨Hj, hHj⟩ := evalBarM_hBar_multilinear β q B (consFixedMap g (x 0))
              simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, ← hHj, update_tail_succ,
                Hj.map_update_add]
          map_update_smul' := fun x k c u => by
            classical
            refine Fin.cases ?_ (fun j => ?_) k
            · simp only [Function.update_self, update_tail_zero, evalBarM]
              induction (hBarChain β q (Fin.tail x)) with
              | nil => simp
              | cons e t ih =>
                  simp only [List.map_cons, List.sum_cons, smul_add]; rw [ih]
                  dsimp only [consFixedMap, MultilinearMap.coe_mk]
                  simp only [cons_smul_apply, map_smul, LinearMap.smul_apply, smul_comm (_ : ℤ) c]
            · obtain ⟨Hj, hHj⟩ := evalBarM_hBar_multilinear β q B (consFixedMap g (x 0))
              simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, ← hHj, update_tail_succ,
                Hj.map_update_smul] }
      let Hlm : MultilinearMap K (fun _ : Fin (q + 1) => N) M :=
        { toFun := fun x => B.lmul (x 0) (Hq1 (Fin.tail x))
          map_update_add' := fun x k u v => by
            classical
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [update_tail_zero, map_add]
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm, update_tail_succ,
                Hq1.map_update_add, map_add]
          map_update_smul' := fun x k c u => by
            classical
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [update_tail_zero, map_smul]
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm, update_tail_succ,
                Hq1.map_update_smul, map_smul] }
      refine ⟨H1 - H2 - (Hhead + (bimodHDiff B q Hq1 - Hlm)), fun x => ?_⟩
      change Lf (psiK β (q + 1) x) - g (Fin.cons 1 x) -
        (evalBarM B (consFixedMap g (x 0)) (hBarChain β q (Fin.tail x)) +
          (bimodHDiff B q Hq1 x - B.lmul (x 0) (Hq1 (Fin.tail x)))) = _
      rw [← hpart, hLf]
      have hsneg : ∀ l, evalBarM B g (sBar (negBar l)) = -evalBarM B g (sBar l) := fun l => by
        rw [show sBar (negBar l) = negBar (sBar l) by simp [sBar, negBar]]
        exact evalBarM_neg B g (sBar l)
      have hsb : hBarChain β (q + 1) x =
          sBar (phiBar β (q + 1) (psiK β (q + 1) x)) ++ [(-1, 1, Fin.cons 1 x, 1)] ++
            sBar (negBar (bindBar (hBarChain β q) (dBarOne q (1, 1, x, 1)))) := by
        simp only [hBarChain, sBar, List.map_append]; rfl
      rw [hsb, evalBarM_append, evalBarM_append, hsneg]
      simp only [evalBarM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, neg_one_smul, B.lmul_one, B.rmul_one]; abel

lemma psiCochainM_altUeaM_homotopy {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I) :
    ∀ (q : ℕ) {M : Type} [AddCommGroup M] [Module K M] (B : UeaBimod K I M)
      (g : MultilinearMap K (fun _ : Fin q => UniversalEnvelopingAlgebra K I) M)
      (x : Fin q → UniversalEnvelopingAlgebra K I),
      psiCochainM B β q (altUeaM I q g) x - g x =
        evalBarM B (bimodHDiff B q g) (hBarChain β q x) +
          (match q with
           | 0 => 0
           | r + 1 => evalBarM B g (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1))))
  | 0, _, _, _, B, g, x => by
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hx
      have hkp : bimodKPair B β (altUeaM I 0 g) (kGen (emptyExt A)) = g Fin.elim0 := by
        dsimp only [bimodKPair, kPair, kGen, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp)]
        change B.lmul 1 (B.rmul (g Fin.elim0) 1) = g Fin.elim0
        rw [B.rmul_one, B.lmul_one]
      change bimodKPair B β (altUeaM I 0 g) (kGen (emptyExt A)) - g Fin.elim0 =
        evalBarM B _ [] + 0
      rw [hkp]; simp [evalBarM]
  | r + 1, M, _, _, B, g, x => by
      let N := UniversalEnvelopingAlgebra K I
      rw [← evalBarM_dBar B (r + 1) g (hBarChain β (r + 1) x)]
      let W : BarChain N (r + 1) := phiBar β (r + 1) (psiK β (r + 1) x) ++ [(-1, 1, x, 1)] ++
        negBar (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1)))
      change _ = evalBarM B g (dBar (r + 1) (sBar W)) + _
      have hs := eq_sub_of_add_eq (evalBarM_dBar_sBar_succ B r g W)
      have hdW : ∀ {M' : Type} [AddCommGroup M'] [Module K M'] (B' : UeaBimod K I M')
          (f : MultilinearMap K (fun _ : Fin r => N) M'),
          evalBarM B' f (dBar r W) = 0 := fun {M'} _ _ B' f => by
        have hdapp : evalBarM B' f (dBar r W) =
            evalBarM B' f (dBar r (phiBar β (r + 1) (psiK β (r + 1) x))) +
            evalBarM B' f (dBar r [(-1, 1, x, 1)]) +
            evalBarM B' f (dBar r (negBar (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1))))) := by
          simp only [W, dBar, List.flatMap_append, evalBarM_append]
        rw [hdapp]
        have h1 : evalBarM B' f (dBar r (phiBar β (r + 1) (psiK β (r + 1) x))) =
            evalBarM B' (psiCochainM B' β r (altUeaM I r f)) (dBarOne r (1, 1, x, 1)) := by
          rw [evalBarM_dBar, evalBarM_phiBar, altUeaM_bimodHDiff B' r f, bimodKPair,
            ← kPair_dK β (fun u => B'.lmul u) B'.rmul B'.lmul_one B'.lmul_mul
              (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
              B'.rmul_one B'.rmul_mul B'.lmul_rmul (bimodLieAct B') (fun _ _ => rfl),
            ← bimodKPair, dK_psiK]
          have hkl : ∀ u w, bimodKPair B' β (altUeaM I r f) (kMulLeft u w) =
              B'.lmul u (bimodKPair B' β (altUeaM I r f) w) := fun u w => by
            induction w using Finsupp.induction_linear with
            | zero => simp [kMulLeft_zero]
            | add _ _ h₁ h₂ => simp only [kMulLeft_add, map_add, h₁, h₂]
            | single sm y =>
                rw [kMulLeft_single]
                dsimp only [bimodKPair, kPair, LinearMap.coe_mk, AddHom.coe_mk]
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  B'.lmul_mul]
          have hkr : ∀ w v, bimodKPair B' β (altUeaM I r f) (kMulRight β w v) =
              B'.rmul (bimodKPair B' β (altUeaM I r f) w) v := fun w v => by
            induction w using Finsupp.induction_linear with
            | zero => simp [kMulRight_zero]
            | add _ _ h₁ h₂ => simp only [kMulRight_add, map_add, LinearMap.add_apply, h₁, h₂]
            | single sm y =>
                rw [kMulRight_single, map_finsuppSum]
                dsimp only [bimodKPair, kPair, LinearMap.coe_mk, AddHom.coe_mk]
                rw [Finsupp.sum_single_index (by simp), B'.lmul_rmul, B'.rmul_mul]
                have hms := map_finsuppSum
                  (B'.rmul (B'.lmul y (altUeaM I r f fun k => β (sm.1.1 k))))
                  (pbwEquiv β (monoToU β sm.2 * v)) (fun m' c => c • monoToU β m')
                rw [show ((pbwEquiv β (monoToU β sm.2 * v)).sum fun m' c => c • monoToU β m') =
                  monoToU β sm.2 * v from (pbwEquiv β).left_inv _] at hms
                refine (Finsupp.sum_congr fun m' _ => ?_).trans hms.symm
                rw [Finsupp.sum_single_index (by simp), map_smul, LinearMap.smul_apply,
                  map_smul, B'.lmul_rmul]
          have hev : evalBarM B' (psiCochainM B' β r (altUeaM I r f)) (dBarOne r (1, 1, x, 1)) =
              bimodHDiffEval B' (psiCochainM B' β r (altUeaM I r f)) x := by
            have := evalBarM_dBar B' r (psiCochainM B' β r (altUeaM I r f)) [(1, 1, x, 1)]
            simp only [dBar, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalBarM,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, B'.lmul_one,
              B'.rmul_one, one_smul] at this
            exact this
          rw [hev]; simp only [barBdK, map_add, map_sum, map_zsmul, hkl, hkr]; rfl
        have h2 : evalBarM B' f (dBar r [(-1, 1, x, 1)]) =
            -evalBarM B' f (dBarOne r (1, 1, x, 1)) := by
          have ha := evalBarM_dBar B' r f [(1, 1, x, 1)]
          have hb := evalBarM_dBar B' r f [(-1, 1, x, 1)]
          simp only [dBar, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha hb ⊢
          rw [hb, ha]
          simp only [evalBarM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, neg_one_smul]
        have h3 : evalBarM B' f (dBar r (negBar (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1))))) =
            -evalBarM B' (bimodHDiff B' r f) (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1))) := by
          rw [evalBarM_dBar, evalBarM_neg]
        obtain ⟨Hr, hHr⟩ := evalBarM_hBar_multilinear β r B' (bimodHDiff B' r f)
        rw [h1, h2, h3, evalBarM_bindBar B' (hBarChain β r) (bimodHDiff B' r f) _ Hr hHr]
        have hsubE : ∀ (p₁ p₂ : MultilinearMap K (fun _ : Fin r => N) M') (l : BarChain N r),
            evalBarM B' p₁ l + -evalBarM B' p₂ l = evalBarM B' (p₁ - p₂) l := fun p₁ p₂ l => by
          induction l with
          | nil => simp [evalBarM]
          | cons e t ih =>
              simp only [evalBarM, List.map_cons, List.sum_cons] at ih ⊢
              change _ + -_ = e.1 • B'.rmul (B'.lmul e.2.1 (p₁ e.2.2.1 - p₂ e.2.2.1)) e.2.2.2 + _
              rw [map_sub, map_sub, LinearMap.sub_apply, smul_sub, ← ih]; abel
        rw [hsubE, hsubE]
        cases r with
        | zero =>
            have heq : psiCochainM B' β 0 (altUeaM I 0 f) - f - Hr = 0 := by
              ext y; have hih := psiCochainM_altUeaM_homotopy I β 0 B' f y
              dsimp only at hih; rw [← hHr y, add_zero] at hih
              exact sub_eq_zero.mpr hih
            rw [heq]; simp [evalBarM]
        | succ m =>
            obtain ⟨Hm, hHm⟩ := evalBarM_hBar_multilinear β m B' f
            have heq : psiCochainM B' β (m + 1) (altUeaM I (m + 1) f) - f - Hr =
                bimodHDiff B' m Hm := by
              ext y; have hih := psiCochainM_altUeaM_homotopy I β (m + 1) B' f y
              dsimp only at hih
              have hbd : evalBarM B' f (bindBar (hBarChain β m) (dBarOne m (1, 1, y, 1))) =
                  bimodHDiff B' m Hm y := by
                rw [evalBarM_bindBar B' (hBarChain β m) f _ Hm hHm]
                have := evalBarM_dBar B' m Hm [(1, 1, y, 1)]
                simpa [dBar, evalBarM, B'.lmul_one, B'.rmul_one] using this
              rw [← hHr y, hbd] at hih
              change psiCochainM B' β (m + 1) (altUeaM I (m + 1) f) y - f y - Hr y = _
              exact eq_of_sub_eq_zero (by rw [hih]; abel)
            rw [heq,
              show dBarOne (m + 1) (1, 1, x, 1) = dBar (m + 1) [(1, 1, x, 1)] by simp [dBar],
              evalBarM_dBar, bimodHDiff_comp_zero]; simp [evalBarM]
      have hsW : evalBarM B g (sBar (dBar r W)) = 0 := by
        have h0 := congrArg (fun T => T 1) (hdW (shiftBimod B) (consShiftMap g))
        have happ : ∀ l : List (N →ₗ[K] M), l.sum 1 = (l.map fun T => T 1).sum := fun l => by
          induction l with
          | nil => rfl
          | cons a t ih => simp [ih]
        simp only [LinearMap.zero_apply, evalBarM] at h0 ⊢
        rw [← h0, happ, sBar, List.map_map, List.map_map]
        congr 1; apply List.map_congr_left; intro e _
        change e.1 • B.rmul (B.lmul 1 (g (Fin.cons e.2.1 e.2.2.1))) e.2.2.2 =
          e.1 • B.rmul (g (Fin.cons (1 * e.2.1) e.2.2.1)) e.2.2.2
        rw [B.lmul_one, one_mul]
      rw [hs, hsW, sub_zero]
      have hmid : evalBarM B g [(-1, 1, x, 1)] = -g x := by
        simp [evalBarM, B.lmul_one, B.rmul_one]
      dsimp only [W]
      rw [evalBarM_append, evalBarM_append, evalBarM_neg, evalBarM_phiBar, hmid]
      change _ = (psiCochainM B β (r + 1) (altUeaM I (r + 1) g) x + -g x + -_) + _; abel

lemma psiCochain_altUea_homotopy {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I)
    (q : ℕ) (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) q)
    (x : Fin q → UniversalEnvelopingAlgebra K I) :
    psiCochain β q (altUea q g) x - g x =
      evalBarM (selfBimod I) (hochschildDiff q g) (hBarChain β q x) +
        (match q with
         | 0 => 0
         | r + 1 => evalBarM (selfBimod I) g (bindBar (hBarChain β r) (dBarOne r (1, 1, x, 1)))) := by
  have halt : altUeaM I q g = altUea q g := by
    ext b
    have hsh : ∀ (p : ℕ) (u : Fin p → UniversalEnvelopingAlgebra K I)
        (f : HochschildCochain K (UniversalEnvelopingAlgebra K I) p),
        shIterM p u f Fin.elim0 = shIter 0 p u (hCast (Nat.zero_add p).symm f) Fin.elim0 := by
      intro p; induction p with
      | zero => intros; rfl
      | succ p ih =>
          intro u f
          have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
          conv_rhs => rw [hu, shIter_cons]
          have hsm : shMap (u 0) (hCast (by omega : 0 + (p + 1) = 0 + p + 1)
                (hCast (Nat.zero_add (p + 1)).symm f)) =
              hCast (Nat.zero_add p).symm (shMapM (u 0) f) := by
            have hgen : ∀ (p' : ℕ) (hp : p' = p),
                shMap (u 0) (hCast (congrArg (· + 1) hp.symm) f) =
                  hCast hp.symm (shMapM (u 0) f) := by rintro _ rfl; rfl
            rw [hCast_hCast]; exact hgen (0 + p) (Nat.zero_add p)
          rw [hsm]; exact ih (Fin.tail u) (shMapM (u 0) f)
    exact ((altUeaMAux I q g).2 b).trans ((hsh q _ g).trans (altUea_apply q g b).symm)
  have hpsi : psiCochainM (selfBimod I) β q (altUeaM I q g) x = psiCochain β q (altUea q g) x := by
    rw [halt]; rfl
  have hdiff : bimodHDiff (selfBimod I) q g = hochschildDiff q g := by ext y; rfl
  rw [← hpsi, ← hdiff]
  cases q <;> exact psiCochainM_altUeaM_homotopy I β _ (selfBimod I) g x

lemma ce_kill_cocycle {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {A : Type} [LinearOrder A] (β : Module.Basis A K I)
    (r : ℕ) (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + 1))
    (hdg : hochschildDiff (r + 1) g = 0) (halt : altUea (r + 1) g = 0) :
    ∃ f' : HochschildCochain K (UniversalEnvelopingAlgebra K I) r,
      hochschildDiff r f' = g ∧ altUea r f' = 0 := by
  obtain ⟨Hr, hHr⟩ := evalBarM_hBar_multilinear β r (selfBimod I) g
  let f : HochschildCochain K (UniversalEnvelopingAlgebra K I) r := -Hr
  have hdf : hochschildDiff r f = g := by
    ext x
    have hh := psiCochain_altUea_homotopy I β (r + 1) g x
    dsimp only at hh
    rw [hdg, halt, show psiCochain β (r + 1) 0 x = 0 by
        change evalK β 0 _ = 0; exact Finset.sum_eq_zero fun _ _ => by simp,
      show evalBarM (selfBimod I) (0 : HochschildCochain K _ _) _ = 0 by simp [evalBarM],
      zero_sub, zero_add, evalBarM_bindBar (selfBimod I) (hBarChain β r) g _ Hr hHr,
      show dBarOne r (1, 1, x, 1) = dBar r [(1, 1, x, 1)] by simp [dBar],
      evalBarM_dBar] at hh
    have hev : evalBarM (selfBimod I) (bimodHDiff (selfBimod I) r Hr) [(1, 1, x, 1)] =
        hochschildDiff r Hr x := by
      simp only [evalBarM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (selfBimod I).lmul_one, (selfBimod I).rmul_one, one_smul]; rfl
    rw [hev] at hh
    have hneg : hochschildDiff r f x = -(hochschildDiff r Hr x) := by
      dsimp only [f]; rw [map_neg]; rfl
    rw [hneg, ← hh, neg_neg]
  have hce_f : ceDiffLin selfUeaAct r (altUea r f) = 0 := by
    rw [← altUea_hochschildDiff I r f, hdf, halt]
  obtain ⟨h, hdh, hcoh⟩ := ce_surjective I β r (altUea r f) hce_f
  cases r with
  | zero =>
      dsimp only at hcoh
      refine ⟨f - h, by rw [map_sub, hdf, hdh, sub_zero], by rw [map_sub, hcoh, sub_self]⟩
  | succ m =>
      dsimp only at hcoh
      rcases hcoh with ⟨e, he⟩
      refine ⟨f - h + hochschildDiff m (sectAlt β m e), ?_, ?_⟩
      · rw [map_add, map_sub, hdf, hdh, sub_zero, hochschildDiff_comp_zero, add_zero]
      · rw [map_add, map_sub, altUea_hochschildDiff I m, altUea_sectAlt β m e, ← he]
        ext b; change altUea (m + 1) f b - altUea (m + 1) h b +
          (altUea (m + 1) h b - altUea (m + 1) f b) = 0
        abel

end CartanEilenberg

section HochschildSerre

def snocAlt {K Q M : Type} [CommRing K] [AddCommGroup Q] [Module K Q]
    [AddCommGroup M] [Module K M] {s : ℕ} (y : Q)
    (Φ : AlternatingMap K Q M (Fin (s + 1))) : AlternatingMap K Q M (Fin s) where
  toFun z := Φ (Fin.snoc z y)
  map_update_add' z i u v := by
    classical
    have hs : ∀ w, (Fin.snoc (Function.update z i w) y : Fin (s + 1) → Q) =
        Function.update (Fin.snoc z y : Fin (s + 1) → Q) i.castSucc w := fun w => funext fun k =>
      Fin.lastCases (by rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last])
        (fun j => by
          by_cases h : j = i
          · subst h; simp
          · simp [h, Fin.castSucc_inj.not.mpr h]) k
    rw [hs, hs, hs, Φ.map_update_add]
  map_update_smul' z i c u := by
    classical
    have hs : ∀ w, (Fin.snoc (Function.update z i w) y : Fin (s + 1) → Q) =
        Function.update (Fin.snoc z y : Fin (s + 1) → Q) i.castSucc w := fun w => funext fun k =>
      Fin.lastCases (by rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last])
        (fun j => by
          by_cases h : j = i
          · subst h; simp
          · simp [h, Fin.castSucc_inj.not.mpr h]) k
    rw [hs, hs, Φ.map_update_smul]
  map_eq_zero_of_eq' z i j hij hne :=
    Φ.map_eq_zero_of_eq (Fin.snoc z y) (by simpa using hij) (Fin.castSucc_inj.not.mpr hne)

lemma snocAlt_self {K Q M : Type} [CommRing K] [AddCommGroup Q] [Module K Q]
    [AddCommGroup M] [Module K M] {s : ℕ} (y : Q)
    (Φ : AlternatingMap K Q M (Fin (s + 2))) : snocAlt y (snocAlt y Φ) = 0 := by
  ext z
  exact Φ.map_eq_zero_of_eq (Fin.snoc (Fin.snoc z y : Fin (s + 1) → Q) y : Fin (s + 2) → Q)
    (i := (Fin.last s).castSucc) (j := Fin.last (s + 1))
    (by simp [Fin.snoc_castSucc, Fin.snoc_last]) (Fin.castSucc_ne_last _)

lemma snocAlt_add {K Q M : Type} [CommRing K] [AddCommGroup Q] [Module K Q]
    [AddCommGroup M] [Module K M] {s : ℕ} (y₁ y₂ : Q)
    (Φ : AlternatingMap K Q M (Fin (s + 1))) :
    snocAlt (y₁ + y₂) Φ = snocAlt y₁ Φ + snocAlt y₂ Φ := by
  classical
  ext z
  have hu : ∀ w, (Fin.snoc z w : Fin (s + 1) → Q) =
      Function.update (Fin.snoc z 0 : Fin (s + 1) → Q) (Fin.last s) w :=
    fun w => funext fun k => Fin.lastCases (by simp)
      (fun i => by rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]) k
  change Φ (Fin.snoc z (y₁ + y₂)) = Φ (Fin.snoc z y₁) + Φ (Fin.snoc z y₂)
  rw [hu (y₁ + y₂), Φ.map_update_add, ← hu, ← hu]

lemma snocAlt_smul {K Q M : Type} [CommRing K] [AddCommGroup Q] [Module K Q]
    [AddCommGroup M] [Module K M] {s : ℕ} (c : K) (y : Q)
    (Φ : AlternatingMap K Q M (Fin (s + 1))) :
    snocAlt (c • y) Φ = c • snocAlt y Φ := by
  classical
  ext z
  have hu : ∀ w, (Fin.snoc z w : Fin (s + 1) → Q) =
      Function.update (Fin.snoc z 0 : Fin (s + 1) → Q) (Fin.last s) w :=
    fun w => funext fun k => Fin.lastCases (by simp)
      (fun i => by rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]) k
  change Φ (Fin.snoc z (c • y)) = c • Φ (Fin.snoc z y)
  rw [hu (c • y), Φ.map_update_smul, ← hu]

abbrev WedgeShMap {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Type) [AddCommGroup Q] [Module K Q] (s j r : ℕ) : Type :=
  AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + j)) (Fin s) →ₗ[K]
    AlternatingMap K L (HochschildCochain K (UniversalEnvelopingAlgebra K I) r) (Fin (s + j))

noncomputable def wedgeShStep {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (s j r : ℕ)
    (L1 : WedgeShMap I Q (s + 1) j (r + 1)) (L2 : WedgeShMap I Q s (j + 1) r)
    (hcancel : ∀ (Φ : AlternatingMap K Q
          (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + (j + 1))) (Fin (s + 1)))
        (a : Fin ((s + 1) + (j + 1)) → L) (z : L),
        (∀ t : Fin ((s + 1) + j), t.1 = s + j → Fin.init a t = z) →
        a (Fin.last ((s + 1) + j)) = z →
        shMap (UniversalEnvelopingAlgebra.ι K (pI z))
          (L1 ((hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap Φ) (Fin.init a)) +
        ((-1 : ℤ) ^ (j + 1)) •
          L2 (snocAlt (pQ z) Φ) (Fin.init a ∘ Fin.cast (by omega : s + (j + 1) = (s + 1) + j)) = 0) :
    WedgeShMap I Q (s + 1) (j + 1) r :=
  let fI : L →ₗ[K] UniversalEnvelopingAlgebra K I :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K (pI x)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let hc2 : s + (j + 1) = (s + 1) + j := by omega
  let mkM : AlternatingMap K Q
      (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + (j + 1))) (Fin (s + 1)) →
      MultilinearMap K (fun _ : Fin ((s + 1) + (j + 1)) => L)
        (HochschildCochain K (UniversalEnvelopingAlgebra K I) r) := fun Φ =>
    let Φ₁ := (hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap Φ
    { toFun := fun a =>
        shMap (fI (a (Fin.last ((s + 1) + j)))) (L1 Φ₁ (Fin.init a)) +
          ((-1 : ℤ) ^ (j + 1)) •
            L2 (snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ) (Fin.init a ∘ Fin.cast hc2)
      map_update_add' := fun {dec} a k u v => by
        cases Subsingleton.elim dec (instDecidableEqFin ((s + 1) + (j + 1)))
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [show Fin.last ((s + 1).add j) = Fin.last ((s + 1) + j) from rfl]
          have hi : ∀ w, Fin.init (Function.update a (Fin.last ((s + 1) + j)) w) = Fin.init a :=
            fun w => funext fun t => upd_ne a w (Fin.castSucc_ne_last t)
          have hus : ∀ w, Function.update a (Fin.last ((s + 1) + j)) w (Fin.last ((s + 1) + j)) = w :=
            fun w => Function.update_self (Fin.last ((s + 1) + j)) w a
          simp only [hus, hi, map_add, shMap_add_left, snocAlt_add,
            AlternatingMap.add_apply, smul_add]; abel
        · have hi : ∀ w, Fin.init (Function.update a i.castSucc w) =
              Function.update (Fin.init a) i w := fun w => funext fun t => by
            by_cases h : t = i
            · subst h; simp [Fin.init]
            · change Function.update a i.castSucc w t.castSucc = _
              rw [Function.update_of_ne (Fin.castSucc_inj.not.mpr h), Function.update_of_ne h]; rfl
          let i' : Fin (s + (j + 1)) := Fin.cast hc2.symm i
          have hi2 : ∀ w, Function.update (Fin.init a) i w ∘ Fin.cast hc2 =
              Function.update (Fin.init a ∘ Fin.cast hc2) i' w := fun w => funext fun t => by
            by_cases h : t = i'
            · subst h; simp [i']
            · have hne : Fin.cast hc2 t ≠ i :=
                fun e => h (Fin.ext (show t.1 = i.1 from congrArg Fin.val e))
              simp [h, hne]
          have hl : ∀ w, Function.update a i.castSucc w (Fin.last ((s + 1) + j)) =
              a (Fin.last ((s + 1) + j)) :=
            fun w => upd_ne a w (Fin.castSucc_ne_last i).symm
          simp only [hl, hi, hi2, AlternatingMap.map_update_add, map_add, smul_add]; abel
      map_update_smul' := fun {dec} a k c u => by
        cases Subsingleton.elim dec (instDecidableEqFin ((s + 1) + (j + 1)))
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [show Fin.last ((s + 1).add j) = Fin.last ((s + 1) + j) from rfl]
          have hi : ∀ w, Fin.init (Function.update a (Fin.last ((s + 1) + j)) w) = Fin.init a :=
            fun w => funext fun t => upd_ne a w (Fin.castSucc_ne_last t)
          have hus : ∀ w, Function.update a (Fin.last ((s + 1) + j)) w (Fin.last ((s + 1) + j)) = w :=
            fun w => Function.update_self (Fin.last ((s + 1) + j)) w a
          simp only [hus, hi, map_smul, shMap_smul_left, snocAlt_smul,
            AlternatingMap.smul_apply, smul_comm (_ : ℤ) c, smul_add]
        · have hi : ∀ w, Fin.init (Function.update a i.castSucc w) =
              Function.update (Fin.init a) i w := fun w => funext fun t => by
            by_cases h : t = i
            · subst h; simp [Fin.init]
            · change Function.update a i.castSucc w t.castSucc = _
              rw [Function.update_of_ne (Fin.castSucc_inj.not.mpr h), Function.update_of_ne h]; rfl
          let i' : Fin (s + (j + 1)) := Fin.cast hc2.symm i
          have hi2 : ∀ w, Function.update (Fin.init a) i w ∘ Fin.cast hc2 =
              Function.update (Fin.init a ∘ Fin.cast hc2) i' w := fun w => funext fun t => by
            by_cases h : t = i'
            · subst h; simp [i']
            · have hne : Fin.cast hc2 t ≠ i :=
                fun e => h (Fin.ext (show t.1 = i.1 from congrArg Fin.val e))
              simp [h, hne]
          have hl : ∀ w, Function.update a i.castSucc w (Fin.last ((s + 1) + j)) =
              a (Fin.last ((s + 1) + j)) :=
            fun w => upd_ne a w (Fin.castSucc_ne_last i).symm
          simp only [hl, hi, hi2, AlternatingMap.map_update_smul, map_smul,
            smul_comm (_ : ℤ) c, smul_add] }
  { toFun := fun Φ => mkAltOfAdj (mkM Φ) fun a i0 heq => by
      have hi0lt : i0.1 < (s + 1) + j := i0.2
      dsimp only [mkM, MultilinearMap.coe_mk]
      by_cases hlast : i0.1 + 1 < (s + 1) + j
      · have h1 : L1 ((hCast (by omega)).compAlternatingMap Φ) (Fin.init a) = 0 :=
          (L1 _).map_eq_zero_of_eq _ (i := ⟨i0.1, hi0lt⟩) (j := ⟨i0.1 + 1, hlast⟩) heq
            (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _)))
        have h2 : L2 (snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ) (Fin.init a ∘ Fin.cast hc2) = 0 :=
          (L2 _).map_eq_zero_of_eq _ (i := ⟨i0.1, by omega⟩) (j := ⟨i0.1 + 1, by omega⟩) heq
            (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _)))
        rw [h1, h2, map_zero, smul_zero, add_zero]
      · exact hcancel Φ a (a (Fin.last ((s + 1) + j))) (fun t ht => by
          have e1 : i0.castSucc = t.castSucc := Fin.ext (show i0.1 = t.1 by omega)
          have e2 : i0.succ = Fin.last ((s + 1) + j) := Fin.ext (show i0.1 + 1 = (s + 1) + j by omega)
          exact (congrArg a e1.symm).trans (heq.trans (congrArg a e2))) rfl
    map_add' := fun Φ Ψ => by
      apply AlternatingMap.ext; intro a
      change shMap _ (L1 _ _) + _ = (shMap _ (L1 _ _) + _) + (shMap _ (L1 _ _) + _)
      have h1 : (hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap (Φ + Ψ) =
          (hCast (by omega)).compAlternatingMap Φ + (hCast (by omega)).compAlternatingMap Ψ :=
        AlternatingMap.ext fun z => by simp
      have h2 : snocAlt (pQ (a (Fin.last ((s + 1) + j)))) (Φ + Ψ) =
          snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ +
            snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Ψ := rfl
      rw [h1, h2, map_add, map_add, AlternatingMap.add_apply, AlternatingMap.add_apply,
        map_add, smul_add]; abel
    map_smul' := fun c Φ => by
      apply AlternatingMap.ext; intro a
      change shMap _ (L1 _ _) + _ = c • (shMap _ (L1 _ _) + _)
      have h1 : (hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap (c • Φ) =
          c • (hCast (by omega)).compAlternatingMap Φ := AlternatingMap.ext fun z => by simp
      have h2 : snocAlt (pQ (a (Fin.last ((s + 1) + j)))) (c • Φ) =
          c • snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ := rfl
      rw [h1, h2, map_smul, map_smul, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
        map_smul, smul_comm (_ : ℤ) c, smul_add] }

noncomputable def wedgeShAux {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) :
    ∀ d : ℕ,
      { F : ∀ (s j : ℕ), s + j ≤ d → ∀ r, WedgeShMap I Q s j r //
        (∀ s (hs : s + 0 ≤ d) r Φ a,
          F s 0 hs r Φ a = hCast (Nat.add_zero r)
            (Φ (fun k => pQ (a (Fin.cast (Nat.add_zero s).symm k))))) ∧
        (∀ j (hj : 0 + (j + 1) ≤ d) r Φ a,
          F 0 (j + 1) hj r Φ a = shIter r (j + 1)
            (fun k => UniversalEnvelopingAlgebra.ι K (pI (a (Fin.cast (Nat.zero_add _).symm k))))
            (Φ Fin.elim0)) ∧
        (∀ s j (h : (s + 1) + (j + 1) ≤ d) r Φ a,
          F (s + 1) (j + 1) h r Φ a =
            shMap (UniversalEnvelopingAlgebra.ι K (pI (a (Fin.last ((s + 1) + j)))))
              (F (s + 1) j (by omega) (r + 1)
                ((hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap Φ) (Fin.init a)) +
            ((-1 : ℤ) ^ (j + 1)) • F s (j + 1) (by omega) r
              (snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ)
              (Fin.init a ∘ Fin.cast (by omega : s + (j + 1) = (s + 1) + j))) }
  | 0 =>
      ⟨fun s j h r =>
        match j with
        | 0 =>
            { toFun := fun Φ =>
                ((hCast (Nat.add_zero r)).compAlternatingMap (Φ.compLinearMap pQ)).domDomCongr
                  (finCongr (Nat.add_zero s).symm)
              map_add' := fun _ _ => by ext a x; rfl
              map_smul' := fun _ _ => by ext a x; rfl }
        | j' + 1 => absurd h (by omega),
       fun _ _ _ _ _ => rfl,
       fun _ h => absurd h (by omega),
       fun _ _ h => absurd h (by omega)⟩
  | d + 1 =>
      let prev := wedgeShAux I pI pQ d
      let mkBase0 : ∀ s r, WedgeShMap I Q s 0 r := fun s r =>
        { toFun := fun Φ =>
            ((hCast (Nat.add_zero r)).compAlternatingMap (Φ.compLinearMap pQ)).domDomCongr
              (finCongr (Nat.add_zero s).symm)
          map_add' := fun _ _ => by ext a x; rfl
          map_smul' := fun _ _ => by ext a x; rfl }
      let fI : L →ₗ[K] UniversalEnvelopingAlgebra K I :=
        { toFun := fun x => UniversalEnvelopingAlgebra.ι K (pI x)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      let mkBase1 : ∀ j r, WedgeShMap I Q 0 (j + 1) r := fun j r =>
        { toFun := fun Φ =>
            ((shIter_alt (j + 1) r (Φ Fin.elim0)).compLinearMap fI).domDomCongr
              (finCongr (Nat.zero_add (j + 1)).symm)
          map_add' := fun Φ₁ Φ₂ => AlternatingMap.ext fun a => by
            simp only [AlternatingMap.domDomCongr_apply, AlternatingMap.compLinearMap_apply,
              shIter_alt_apply, AlternatingMap.add_apply, map_add]
          map_smul' := fun c Φ => AlternatingMap.ext fun a => by
            simp only [AlternatingMap.domDomCongr_apply, AlternatingMap.compLinearMap_apply,
              shIter_alt_apply, AlternatingMap.smul_apply, map_smul, RingHom.id_apply] }
      let mkStep : ∀ s j, (s + 1) + (j + 1) ≤ d + 1 → ∀ r, WedgeShMap I Q (s + 1) (j + 1) r :=
        fun s j h r =>
          wedgeShStep I pI pQ s j r
            (prev.1 (s + 1) j (by omega) (r + 1)) (prev.1 s (j + 1) (by omega) r)
            (fun Φ a z hz _ => by
              let Φ₁ := (hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap Φ
              have hW1 : shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                  (prev.1 (s + 1) j (by omega) (r + 1) Φ₁ (Fin.init a)) =
                  ((-1 : ℤ) ^ j) • shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                    (prev.1 s j (by omega) (r + 1) (snocAlt (pQ z) Φ₁)
                      (fun t => a ⟨t.1, by omega⟩)) := by
                cases j with
                | zero =>
                    rw [prev.2.1 (s + 1), prev.2.1 s, pow_zero, one_smul]
                    refine congrArg (fun u => shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                      (hCast (Nat.add_zero (r + 1)) (Φ₁ u))) (funext fun k => ?_)
                    exact Fin.lastCases
                      (by rw [Fin.snoc_last]; exact congrArg pQ (hz ⟨s, Nat.lt_succ_self s⟩ rfl))
                      (fun t => by rw [Fin.snoc_castSucc]; rfl) k
                | succ j' =>
                    rw [prev.2.2.2 s j', hz (Fin.last ((s + 1) + j')) (by dsimp; omega),
                      map_add, shMap_self, zero_add, map_zsmul]
                    exact congrArg (fun u => ((-1 : ℤ) ^ (j' + 1)) •
                      shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                        (prev.1 s (j' + 1) (by omega) (r + 1) (snocAlt (pQ z) Φ₁) u))
                      (funext fun _ => rfl)
              have hW2 : prev.1 s (j + 1) (by omega) r (snocAlt (pQ z) Φ)
                  (Fin.init a ∘ Fin.cast (by omega : s + (j + 1) = (s + 1) + j)) =
                  shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                    (prev.1 s j (by omega) (r + 1) (snocAlt (pQ z) Φ₁)
                      (fun t => a ⟨t.1, by omega⟩)) := by
                cases s with
                | zero =>
                    rw [prev.2.2.1 j]; dsimp only [shIter, LinearMap.comp_apply]
                    have hzl : (Fin.init a ∘ Fin.cast (by omega : 0 + (j + 1) = 1 + j))
                        (Fin.cast (Nat.zero_add (j + 1)).symm (Fin.last j)) = z :=
                      hz ⟨j, by omega⟩ (Nat.zero_add j).symm
                    rw [hzl]; congr 1
                    cases j with
                    | zero => rw [prev.2.1 0]; rfl
                    | succ j' => rw [prev.2.2.1 j']; rfl
                | succ s' =>
                    have hzl : (Fin.init a ∘ Fin.cast (by omega : (s' + 1) + (j + 1) = (s' + 1 + 1) + j))
                        (Fin.last ((s' + 1) + j)) = z :=
                      hz ⟨(s' + 1) + j, by omega⟩ rfl
                    rw [prev.2.2.2 s' j, hzl,
                      snocAlt_self, map_zero, AlternatingMap.zero_apply, smul_zero, add_zero]
                    exact congrArg (fun u => shMap (UniversalEnvelopingAlgebra.ι K (pI z))
                      (prev.1 (s' + 1) j (by omega) (r + 1)
                        ((hCast (by omega)).compAlternatingMap (snocAlt (pQ z) Φ)) u))
                      (funext fun _ => rfl)
              rw [hW1, hW2, neg_one_pow_succ j, neg_smul, add_neg_cancel])
      let build : ∀ (s j : ℕ), s + j ≤ d + 1 → ∀ r, WedgeShMap I Q s j r := fun s j h r =>
        match s, j, h with
        | s, 0, _ => mkBase0 s r
        | 0, j + 1, _ => mkBase1 j r
        | s + 1, j + 1, h => mkStep s j h r
      let chooseF : ∀ (s j : ℕ) (h : s + j ≤ d + 1) (r : ℕ), WedgeShMap I Q s j r :=
        fun s j h r => if hle : s + j ≤ d then prev.1 s j hle r else build s j h r
      have hch_pos : ∀ s j (h : s + j ≤ d + 1) (hle : s + j ≤ d) r,
          chooseF s j h r = prev.1 s j hle r := fun s j h hle r => dif_pos hle
      have hch_neg : ∀ s j (h : s + j ≤ d + 1) (hn : ¬ s + j ≤ d) r,
          chooseF s j h r = build s j h r := fun s j h hn r => dif_neg hn
      ⟨chooseF,
       fun s hs r Φ a => by
         by_cases hle : s + 0 ≤ d
         · rw [hch_pos s 0 hs hle r]; exact prev.2.1 s hle r Φ a
         · rw [hch_neg s 0 hs hle r]; rfl,
       fun j hj r Φ a => by
         by_cases hle : 0 + (j + 1) ≤ d
         · rw [hch_pos 0 (j + 1) hj hle r]; exact prev.2.2.1 j hle r Φ a
         · rw [hch_neg 0 (j + 1) hj hle r]; exact shIter_alt_apply (j + 1) r (Φ Fin.elim0) _,
       fun s j h r Φ a => by
         have h1 : (s + 1) + j ≤ d := by omega
         have h2 : s + (j + 1) ≤ d := by omega
         rw [hch_pos (s + 1) j _ h1 (r + 1), hch_pos s (j + 1) _ h2 r]
         by_cases hle : (s + 1) + (j + 1) ≤ d
         · rw [hch_pos (s + 1) (j + 1) h hle r]; exact prev.2.2.2 s j hle r Φ a
         · rw [hch_neg (s + 1) (j + 1) h hle r]; rfl⟩

noncomputable def wedgeSh {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (s j r : ℕ) :
    WedgeShMap I Q s j r :=
  (wedgeShAux I pI pQ (s + j)).1 s j (le_refl _) r

lemma wedgeShAux_irrel {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (d₁ d₂ s j : ℕ) (h₁ : s + j ≤ d₁) (h₂ : s + j ≤ d₂) (r : ℕ)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + j)) (Fin s))
    (a : Fin (s + j) → L) :
    (wedgeShAux I pI pQ d₁).1 s j h₁ r Φ a = (wedgeShAux I pI pQ d₂).1 s j h₂ r Φ a := by
  have hrec : ∀ (m : ℕ) (s₀ j₀ : ℕ), s₀ + j₀ ≤ m →
      ∀ (h₁' : s₀ + j₀ ≤ d₁) (h₂' : s₀ + j₀ ≤ d₂) (r₀ : ℕ)
        (Ψ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r₀ + j₀))
          (Fin s₀))
        (b : Fin (s₀ + j₀) → L),
        (wedgeShAux I pI pQ d₁).1 s₀ j₀ h₁' r₀ Ψ b =
          (wedgeShAux I pI pQ d₂).1 s₀ j₀ h₂' r₀ Ψ b := by
    intro m; induction m with
    | zero =>
        intro s₀ j₀ hm h₁' h₂' r₀ Ψ b
        cases j₀ with
        | zero => rw [(wedgeShAux I pI pQ d₁).2.1, (wedgeShAux I pI pQ d₂).2.1]
        | succ _ => omega
    | succ m ih =>
        intro s₀ j₀ hm h₁' h₂' r₀ Ψ b
        cases j₀ with
        | zero => rw [(wedgeShAux I pI pQ d₁).2.1, (wedgeShAux I pI pQ d₂).2.1]
        | succ j' =>
            cases s₀ with
            | zero => rw [(wedgeShAux I pI pQ d₁).2.2.1, (wedgeShAux I pI pQ d₂).2.2.1]
            | succ s' =>
                rw [(wedgeShAux I pI pQ d₁).2.2.2, (wedgeShAux I pI pQ d₂).2.2.2,
                  ih (s' + 1) j' (by omega), ih s' (j' + 1) (by omega)]
  exact hrec (s + j) s j (le_refl _) h₁ h₂ r Φ a

lemma wedgeSh_zero_succ {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (j r : ℕ)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + (j + 1)))
      (Fin 0))
    (a : Fin (0 + (j + 1)) → L) :
    wedgeSh I pI pQ 0 (j + 1) r Φ a =
      shIter r (j + 1)
        (fun k => UniversalEnvelopingAlgebra.ι K (pI (a (Fin.cast (Nat.zero_add _).symm k))))
        (Φ Fin.elim0) :=
  (wedgeShAux I pI pQ (0 + (j + 1))).2.2.1 j (le_refl _) r Φ a

lemma wedgeSh_succ_succ {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (s j r : ℕ)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + (j + 1)))
      (Fin (s + 1)))
    (a : Fin ((s + 1) + (j + 1)) → L) :
    wedgeSh I pI pQ (s + 1) (j + 1) r Φ a =
      shMap (UniversalEnvelopingAlgebra.ι K (pI (a (Fin.last ((s + 1) + j)))))
        (wedgeSh I pI pQ (s + 1) j (r + 1)
          ((hCast (by omega : r + (j + 1) = r + 1 + j)).compAlternatingMap Φ) (Fin.init a)) +
      ((-1 : ℤ) ^ (j + 1)) • wedgeSh I pI pQ s (j + 1) r
        (snocAlt (pQ (a (Fin.last ((s + 1) + j)))) Φ)
        (Fin.init a ∘ Fin.cast (by omega : s + (j + 1) = (s + 1) + j)) := by
  unfold wedgeSh
  rw [(wedgeShAux I pI pQ ((s + 1) + (j + 1))).2.2.2,
    wedgeShAux_irrel I pI pQ ((s + 1) + (j + 1)) ((s + 1) + j) (s + 1) j (by omega) (le_refl _),
    wedgeShAux_irrel I pI pQ ((s + 1) + (j + 1)) (s + (j + 1)) s (j + 1) (by omega) (le_refl _)]

lemma wedgeSh_snoc_ideal {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (hpI : ∀ b : I, pI (b : L) = b) (hpQ : ∀ b : I, pQ (b : L) = 0)
    (s j r : ℕ)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (r + (j + 1)))
      (Fin s))
    (a : Fin (s + j) → L) (b : I) :
    wedgeSh I pI pQ s (j + 1) r Φ
      (Fin.snoc a (b : L) ∘ Fin.cast (by omega : s + (j + 1) = s + j + 1)) =
      shMap (UniversalEnvelopingAlgebra.ι K b)
        (wedgeSh I pI pQ s j (r + 1) ((hCast (by omega)).compAlternatingMap Φ) a) := by
  unfold wedgeSh
  cases s with
  | zero =>
      rw [(wedgeShAux I pI pQ (0 + (j + 1))).2.2.1]; dsimp only [shIter, LinearMap.comp_apply]
      have hl : (Fin.snoc a (b : L) ∘ Fin.cast (by omega : 0 + (j + 1) = 0 + j + 1))
          (Fin.cast (Nat.zero_add (j + 1)).symm (Fin.last j)) = (b : L) := by
        have hidx : Fin.cast (by omega : 0 + (j + 1) = 0 + j + 1)
            (Fin.cast (Nat.zero_add (j + 1)).symm (Fin.last j)) = Fin.last (0 + j) :=
          Fin.ext (by dsimp; omega)
        exact (congrArg (Fin.snoc (α := fun _ => L) a (b : L)) hidx).trans
          (Fin.snoc_last (α := fun _ => L) (b : L) a)
      rw [hl, hpI b]; congr 1
      cases j with
      | zero =>
          rw [(wedgeShAux I pI pQ (0 + 0)).2.1]
          simp only [shIter, LinearMap.id_apply, LinearMap.compAlternatingMap_apply, hCast_rfl]
          exact congrArg Φ (funext fun k => Fin.elim0 k)
      | succ j' =>
          rw [(wedgeShAux I pI pQ (0 + (j' + 1))).2.2.1, LinearMap.compAlternatingMap_apply]
          refine congrArg (fun f => shIter (r + 1) (j' + 1) f (hCast _ (Φ Fin.elim0)))
            (funext fun k => ?_)
          change UniversalEnvelopingAlgebra.ι K (pI (Fin.snoc (α := fun _ => L) a (b : L) _)) = _
          have hk : Fin.cast (by omega : 0 + (j' + 1 + 1) = 0 + (j' + 1) + 1)
              (Fin.cast (Nat.zero_add (j' + 1 + 1)).symm k.castSucc) =
              (Fin.cast (Nat.zero_add (j' + 1)).symm k).castSucc :=
            Fin.ext rfl
          exact congrArg (fun w => UniversalEnvelopingAlgebra.ι K (pI w))
            ((congrArg (Fin.snoc (α := fun _ => L) a (b : L)) hk).trans
              (Fin.snoc_castSucc (α := fun _ => L) (b : L) a
                (Fin.cast (Nat.zero_add (j' + 1)).symm k)))
  | succ s' =>
      rw [(wedgeShAux I pI pQ ((s' + 1) + (j + 1))).2.2.2,
        wedgeShAux_irrel I pI pQ ((s' + 1) + (j + 1)) ((s' + 1) + j) (s' + 1) j (by omega)
          (le_refl _)]
      have hl : (Fin.snoc a (b : L) ∘ Fin.cast (by omega : (s' + 1) + (j + 1) = (s' + 1) + j + 1))
          (Fin.last ((s' + 1) + j)) = (b : L) :=
        Fin.snoc_last (α := fun _ => L) (b : L) a
      have hsn0 : snocAlt (0 : Q) Φ = 0 := by
        classical
        apply AlternatingMap.ext; intro z
        have h0 : (Fin.snoc z (0 : Q) : Fin (s' + 1) → Q) =
            Function.update (Fin.snoc z (0 : Q) : Fin (s' + 1) → Q) (Fin.last s') 0 :=
          funext fun k => Fin.lastCases (by simp)
            (fun i => by rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]) k
        change Φ (Fin.snoc z 0) = 0; rw [h0, Φ.map_update_zero]
      have hinit : Fin.init (Fin.snoc a (b : L) ∘
          Fin.cast (by omega : (s' + 1) + (j + 1) = (s' + 1) + j + 1)) = a :=
        funext fun k => Fin.snoc_castSucc (α := fun _ => L) (b : L) a k
      rw [hl, hpI b, hpQ b, hsn0, map_zero, AlternatingMap.zero_apply, smul_zero, add_zero, hinit]

noncomputable def extendGr {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (n s : ℕ) (hsn : s ≤ n)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s))
      (Fin s)) :
    TotalCochain K L I n :=
  fun ⟨p, hp⟩ =>
    if hsp : s ≤ p then
      let heq : s + (p - s) = p := by omega
      let Φ' := (hCast (by omega : n - s = n - p + (p - s))).compAlternatingMap Φ
      (wedgeSh I pI pQ s (p - s) (n - p) Φ').domDomCongr (finCongr heq)
    else 0

lemma isCompatible_extendGr {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (hpI : ∀ b : I, pI (b : L) = b) (hpQ : ∀ b : I, pQ (b : L) = 0)
    (n s : ℕ) (hsn : s ≤ n)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s))
      (Fin s)) :
    IsCompatible I n (extendGr I pI pQ n s hsn Φ) := by
  rw [isCompatible_iff_shMap]
  intro p hp a b
  by_cases hsp : s ≤ p
  · have hsp1 : s ≤ p + 1 := Nat.le_succ_of_le hsp
    let j := p - s
    have hgen : ∀ (j₁ : ℕ) (hj1 : j₁ = j + 1) (he1 : s + j₁ = p + 1) (h1 : n - s = n - (p + 1) + j₁),
        wedgeSh I pI pQ s j₁ (n - (p + 1)) ((hCast h1).compAlternatingMap Φ)
          (Fin.snoc a (b : L) ∘ Fin.cast he1) =
        shMap (UniversalEnvelopingAlgebra.ι K b)
          (hCast (by omega : n - p = n - (p + 1) + 1)
            (wedgeSh I pI pQ s j (n - p)
              ((hCast (by omega : n - s = n - p + j)).compAlternatingMap Φ)
              (a ∘ Fin.cast (by omega : s + j = p)))) := by
      rintro _ rfl he1 h1
      have hsn_c : (Fin.snoc a (b : L) : Fin (p + 1) → L) ∘ Fin.cast he1 =
          (Fin.snoc (a ∘ Fin.cast (by omega : s + j = p)) (b : L) : Fin (s + j + 1) → L) ∘
            Fin.cast (by omega : s + (j + 1) = s + j + 1) := by
        funext t
        by_cases ht : t.1 < s + j
        · have e1 : Fin.cast he1 t = (⟨t.1, by omega⟩ : Fin p).castSucc := Fin.ext rfl
          have e2 : Fin.cast (by omega : s + (j + 1) = s + j + 1) t =
              (⟨t.1, ht⟩ : Fin (s + j)).castSucc := Fin.ext rfl
          simp only [Function.comp_apply, e1, e2, Fin.snoc_castSucc]; rfl
        · have e1 : Fin.cast he1 t = Fin.last p := Fin.ext (show t.1 = p by omega)
          have e2 : Fin.cast (by omega : s + (j + 1) = s + j + 1) t = Fin.last (s + j) :=
            Fin.ext (show t.1 = s + j by omega)
          simp only [Function.comp_apply, e1, e2, Fin.snoc_last]
      rw [hsn_c, wedgeSh_snoc_ideal I pI pQ hpI hpQ s j (n - (p + 1))]
      congr 1
      have hcw : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂)
          (Ψ : AlternatingMap K Q (HochschildCochain K _ (r₁ + j)) (Fin s)) (x : Fin (s + j) → L),
          hCast hr (wedgeSh I pI pQ s j r₁ Ψ x) =
            wedgeSh I pI pQ s j r₂ ((hCast (by omega)).compAlternatingMap Ψ) x := by
        rintro r₁ _ rfl Ψ x; rw [hCast_rfl]
        exact congrArg (fun Θ => wedgeSh I pI pQ s j r₁ Θ x)
          (AlternatingMap.ext fun z => by simp [hCast_rfl])
      rw [hcw]
      exact congrArg (fun Θ => wedgeSh I pI pQ s j (n - (p + 1) + 1) Θ _)
        (AlternatingMap.ext fun z => by simp [hCast_hCast])
    simp only [extendGr, dif_pos hsp1, dif_pos hsp, AlternatingMap.domDomCongr_apply]
    exact hgen (p + 1 - s) (by omega) (by omega) (by omega)
  · by_cases hsp1 : s = p + 1
    · subst hsp1
      have hlhs : extendGr I pI pQ n (p + 1) hsn Φ ⟨p + 1, Nat.lt_succ_of_le hp⟩
          (Fin.snoc a (b : L)) =
          hCast (Nat.add_zero _) (Φ (fun i => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i))) := by
        have hgen0 : ∀ (k : ℕ) (hk : k = 0) (he : p + 1 + k = p + 1)
            (h1 : n - (p + 1) = n - (p + 1) + k),
            wedgeSh I pI pQ (p + 1) k (n - (p + 1)) ((hCast h1).compAlternatingMap Φ)
              ((Fin.snoc a (b : L) : Fin (p + 1) → L) ∘ Fin.cast he) =
            hCast (Nat.add_zero _) (Φ (fun i => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i))) := by
          rintro _ rfl _ _; rw [wedgeSh, (wedgeShAux I pI pQ _).2.1]; simp [hCast_rfl]
        simp only [extendGr, dif_pos (le_refl (p + 1)), AlternatingMap.domDomCongr_apply]
        exact hgen0 (p + 1 - (p + 1)) (by omega) (by omega) (by omega)
      have hrhs : extendGr I pI pQ n (p + 1) hsn Φ ⟨p, Nat.lt_succ_of_lt hp⟩ a = 0 := by
        simp [extendGr, show ¬ p + 1 ≤ p by omega]
      rw [hlhs, hrhs, map_zero, map_zero]
      have h0 : Φ (fun i => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i)) = 0 := by
        classical
        have hu : (fun i : Fin (p + 1) => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i)) =
            Function.update (fun i : Fin (p + 1) => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i))
              (Fin.last p) 0 :=
          let fn : Fin (p + 1) → Q := fun i => pQ ((Fin.snoc a (b : L) : Fin (p + 1) → L) i)
          funext fun i => Fin.lastCases (by simp [hpQ b])
            (fun k => (Function.update_of_ne (Fin.castSucc_ne_last k) (0 : Q) fn).symm) i
        rw [hu, Φ.map_update_zero]
      rw [h0, map_zero]
    · simp [extendGr, hsp, show ¬ s ≤ p + 1 by omega]

lemma extendGr_lt {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (n s : ℕ) (hsn : s ≤ n)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s)) (Fin s))
    (p : Fin (n + 1)) (hlt : p.1 < s) :
    extendGr I pI pQ n s hsn Φ p = 0 := by
  rcases p with ⟨p, hp⟩; simp [extendGr, not_le.mpr hlt]

lemma extendGr_diag {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {Q : Type} [AddCommGroup Q] [Module K Q]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (n s : ℕ) (hsn : s ≤ n)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s)) (Fin s))
    (a : Fin s → L) :
    extendGr I pI pQ n s hsn Φ ⟨s, Nat.lt_succ_of_le hsn⟩ a = Φ (fun i => pQ (a i)) := by
  have hgen0 : ∀ (k : ℕ) (hk : k = 0) (he : s + k = s) (h1 : n - s = n - s + k),
      wedgeSh I pI pQ s k (n - s) ((hCast h1).compAlternatingMap Φ) (a ∘ Fin.cast he) =
        Φ (fun i => pQ (a i)) := by
    rintro _ rfl _ _; rw [wedgeSh, (wedgeShAux I pI pQ _).2.1]; simp [hCast_rfl]
  simp only [extendGr, dif_pos (le_refl s), AlternatingMap.domDomCongr_apply]
  exact hgen0 (s - s) (by omega) (by omega) (by omega)

def joinQI {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} {s q n : ℕ} (h : s + q = n) (a : Fin s → L) (b : Fin q → I)
    (i : Fin n) : L :=
  if hi : i.1 < s then a ⟨i.1, hi⟩ else (b ⟨i.1 - s, by omega⟩ : L)

lemma topComponent_of_compatible {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) (hc : IsCompatible I n c)
    (s : ℕ) (hsn : s ≤ n) (a : Fin s → L) (b : Fin (n - s) → I) :
    topComponentEval I n c (joinQI (by omega : s + (n - s) = n) a b) =
      altUea (n - s) (c ⟨s, Nat.lt_succ_of_le hsn⟩ a) b := by
  rw [isCompatible_iff_shMap] at hc
  have hstep : ∀ (j : ℕ) (hj : s + j ≤ n) (d : Fin j → I),
      c ⟨s + j, Nat.lt_succ_of_le hj⟩ (joinQI rfl a d) =
        shIter (n - (s + j)) j (fun k => UniversalEnvelopingAlgebra.ι K (d k))
          (hCast (by omega : n - s = n - (s + j) + j) (c ⟨s, Nat.lt_succ_of_le hsn⟩ a)) := by
    intro j; induction j with
    | zero =>
        intro hj d
        have hja : joinQI (I := I) (show s + 0 = s + 0 from rfl) a d = a :=
          funext fun i => dif_pos i.2
        rw [hja]; rfl
    | succ j ih =>
        intro hj d
        have hsnoc : joinQI (I := I) (show s + (j + 1) = s + j + 1 by omega) a d =
            Fin.snoc (joinQI rfl a (Fin.init d)) (d (Fin.last j) : L) := funext fun i => by
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp only [Fin.snoc_last, joinQI, Fin.val_last]
            rw [dif_neg (show ¬ s + j < s by omega)]
            exact congrArg (fun t => (d t : L)) (Fin.ext (by dsimp; omega))
          · simp only [Fin.snoc_castSucc, joinQI, Fin.val_castSucc]
            split_ifs with h <;> rfl
        have hcomp := hc (s + j) hj (joinQI rfl a (Fin.init d)) (d (Fin.last j))
        rw [← hsnoc, ih (by omega) (Fin.init d)] at hcomp
        have hcast_sh : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂) (h1 : n - s = r₁ + j) (h2 : n - s = r₂ + j),
            hCast hr (shIter r₁ j (fun k => UniversalEnvelopingAlgebra.ι K (Fin.init d k))
              (hCast h1 (c ⟨s, Nat.lt_succ_of_le hsn⟩ a))) =
            shIter r₂ j (fun k => UniversalEnvelopingAlgebra.ι K (Fin.init d k))
              (hCast h2 (c ⟨s, Nat.lt_succ_of_le hsn⟩ a)) := by
          rintro r₁ _ rfl _ _; rfl
        dsimp only [shIter, LinearMap.comp_apply]; rw [hCast_hCast]
        exact hcomp.trans (congrArg (shMap (UniversalEnvelopingAlgebra.ι K (d (Fin.last j))))
          ((hcast_sh (n - (s + j)) (n - (s + (j + 1)) + 1) (by omega) (by omega)
            (by omega)).trans (congrArg (fun f => shIter (n - (s + (j + 1)) + 1) j f _)
              (funext fun _ => rfl))))
  have htop := hstep (n - s) (by omega) b
  have hsn_eq : s + (n - s) = n := by omega
  unfold topComponentEval
  have hlhs : ∀ (n' : ℕ) (hn : s + (n - s) = n') (c' : TotalCochain K L I n'),
      c' ⟨n', Nat.lt_succ_self n'⟩ (joinQI hn a b) (Fin.elim0 ∘ Fin.cast (Nat.sub_self n')) =
        hCast (by omega : n' - (s + (n - s)) = 0)
          (c' ⟨s + (n - s), by omega⟩ (joinQI rfl a b)) Fin.elim0 := by
    rintro _ rfl c'
    rw [hCast_apply]
  rw [hlhs n hsn_eq c, htop, altUea_apply]
  have hrhs : ∀ (r : ℕ) (hr : r = 0) (h1 : n - s = r + (n - s)),
      hCast hr (shIter r (n - s) (fun k => UniversalEnvelopingAlgebra.ι K (b k))
        (hCast h1 (c ⟨s, Nat.lt_succ_of_le hsn⟩ a))) Fin.elim0 =
      shIter 0 (n - s) (fun i => UniversalEnvelopingAlgebra.ι K (b i))
        (hCast (Nat.zero_add (n - s)).symm (c ⟨s, Nat.lt_succ_of_le hsn⟩ a)) Fin.elim0 := by
    rintro _ rfl _; rfl
  exact hrhs (n - (s + (n - s))) (by omega) (by omega)

def InFilCE {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Submodule K L) {M : Type} [AddCommGroup M] [Module K M]
    (s n : ℕ) (φ : AlternatingMap K L M (Fin n)) : Prop :=
  ∀ (k : ℕ) (hk : k < s) (hkn : k ≤ n) (y : Fin k → Q) (b : Fin (n - k) → I),
    φ (joinQI (by omega : k + (n - k) = n) (fun i => (y i : L)) b) = 0

lemma eq_zero_of_inFilCE {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Submodule K L) {M : Type} [AddCommGroup M] [Module K M]
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q) (hsum : ∀ a : L, (pI a : L) + (pQ a : L) = a)
    (n : ℕ) (φ : AlternatingMap K L M (Fin n)) (hφ : InFilCE I Q (n + 1) n φ) :
    φ = 0 := by
  classical
  have hpure : ∀ (tag : Fin n → Bool) (a : Fin n → L),
      (∀ i, if tag i then a i ∈ Q else a i ∈ I) → φ a = 0 := fun tag a ha => by
    let SQ : Finset (Fin n) := Finset.univ.filter fun i => tag i = true
    let SI : Finset (Fin n) := Finset.univ.filter fun i => tag i = false
    let k := SQ.card
    have hkn : k ≤ n := le_trans (Finset.card_le_univ SQ) (by simp)
    have hcardI : SI.card = n - k := by
      have hu : SQ ∪ SI = Finset.univ := by ext i; simp [SQ, SI]
      have hd : Disjoint SQ SI := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp [SQ, SI] at h1 h2; rw [h1] at h2; cases h2
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hc; dsimp [k]; omega
    let eQ : Fin k ≃o SQ := SQ.orderIsoOfFin rfl
    let eI : Fin (n - k) ≃o SI := SI.orderIsoOfFin hcardI
    let σf : Fin n → Fin n := fun i =>
      if hi : i.1 < k then (eQ ⟨i.1, hi⟩).1 else (eI ⟨i.1 - k, by omega⟩).1
    have hσ_inj : Function.Injective σf := fun i₁ i₂ he => by
      dsimp only [σf] at he
      by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k <;>
        simp only [h1, h2, ↓reduceDIte] at he
      · exact Fin.ext (Fin.mk.inj (eQ.injective (Subtype.ext he)))
      · have t1 := (Finset.mem_filter.mp (eQ ⟨i₁.1, h1⟩).2).2
        have t2 := (Finset.mem_filter.mp (eI ⟨i₂.1 - k, by omega⟩).2).2
        rw [he, t2] at t1; cases t1
      · have t1 := (Finset.mem_filter.mp (eI ⟨i₁.1 - k, by omega⟩).2).2
        have t2 := (Finset.mem_filter.mp (eQ ⟨i₂.1, h2⟩).2).2
        rw [he, t2] at t1; cases t1
      · have := congrArg Fin.val (eI.injective (Subtype.ext he)); dsimp at this; exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
    let y : Fin k → Q := fun r => ⟨a (eQ r).1, by
      have ht := (Finset.mem_filter.mp (eQ r).2).2; have := ha (eQ r).1; rwa [if_pos ht] at this⟩
    let b : Fin (n - k) → I := fun r => ⟨a (eI r).1, by
      have ht := (Finset.mem_filter.mp (eI r).2).2; have := ha (eI r).1; rwa [if_neg (by simp [ht])] at this⟩
    have hcomp : a ∘ σ = joinQI (by omega : k + (n - k) = n) (fun r => (y r : L)) b :=
      funext fun i => by
        simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, σf, joinQI]
        split_ifs <;> rfl
    have h0 : φ (a ∘ σ) = 0 := by rw [hcomp]; exact hφ k (Nat.lt_succ_of_le hkn) hkn y b
    rw [φ.map_perm] at h0
    have := congrArg ((Equiv.Perm.sign σ) • ·) h0
    simpa [smul_smul] using this
  have hrec : ∀ (m : ℕ) (hm : m ≤ n) (w : Fin n → L),
      (∀ i : Fin n, m ≤ i.1 → w i ∈ Q ∨ w i ∈ I) → φ w = 0 := by
    intro m; induction m with
    | zero =>
        intro _ w hw
        classical
        let tag : Fin n → Bool := fun i => if w i ∈ Q then true else false
        exact hpure tag w fun i => by
          by_cases h : w i ∈ Q
          · simp [tag, h]
          · simp [tag, h, (hw i (Nat.zero_le _)).resolve_left h]
    | succ m ihm =>
        intro hm w hw
        let idx : Fin n := ⟨m, hm⟩
        have hu : w = Function.update w idx ((pI (w idx) : L) + (pQ (w idx) : L)) := by
          rw [hsum, Function.update_eq_self]
        rw [hu, φ.map_update_add,
          ihm (le_of_lt hm) _ (fun i hi => by
            by_cases h : i = idx
            · subst h; rw [Function.update_self]; exact Or.inr (pI (w idx)).2
            · rw [Function.update_of_ne h]; exact hw i (by have : i.1 ≠ m := fun e => h (Fin.ext e); omega)),
          ihm (le_of_lt hm) _ (fun i hi => by
            by_cases h : i = idx
            · subst h; rw [Function.update_self]; exact Or.inl (pQ (w idx)).2
            · rw [Function.update_of_ne h]; exact hw i (by have : i.1 ≠ m := fun e => h (Fin.ext e); omega)),
          add_zero]
  exact AlternatingMap.ext fun a => hrec n (le_refl n) a fun i hi => absurd hi (not_le.mpr i.2)

def topAlt {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) :
    AlternatingMap K L (UniversalEnvelopingAlgebra K I) (Fin n) :=
  (evalZeroH.comp (hCast (Nat.sub_self n))).compAlternatingMap (c ⟨n, Nat.lt_succ_self n⟩)

lemma topAlt_apply {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) (a : Fin n → L) :
    topAlt I n c a = topComponentEval I n c a := by
  unfold topAlt topComponentEval
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, evalZeroH,
    LinearMap.coe_mk, AddHom.coe_mk, hCast_apply]

lemma totalDiff_zero {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (p : Fin (n + 2)) :
    totalDiff I n (fun _ => 0) p = 0 := by
  let z : TotalCochain K L I n := fun _ => 0
  rcases p with ⟨p, hp⟩
  apply AlternatingMap.ext; intro a
  rw [AlternatingMap.zero_apply]
  rcases p with _ | p
  · exact (totalDiff_apply_zero I n z a).trans (hochschildDiff (n - 0)).map_zero
  · by_cases hpn : p < n
    · refine (totalDiff_apply_mid I n p hpn z a).trans ?_
      have h1 : ceDiffLin (hochschildAct I (n - p)) p (z ⟨p, Nat.lt_succ_of_lt hpn⟩) = 0 :=
        map_zero _
      have h2 : hochschildDiff (n - (p + 1)) (z ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a) = 0 :=
        map_zero _
      rw [h1, h2, AlternatingMap.zero_apply, map_zero, smul_zero, add_zero, map_zero]
    · have hpe : p = n := by omega
      subst hpe
      refine (totalDiff_apply_top I p z a).trans ?_
      have h1 : ceDiffLin (hochschildAct I (p - p)) p (z ⟨p, Nat.lt_succ_self p⟩) = 0 :=
        map_zero _
      rw [h1, AlternatingMap.zero_apply, map_zero]

lemma totalDiff_sub {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c₁ c₂ : TotalCochain K L I n) (p : Fin (n + 2)) :
    totalDiff I n (fun k => c₁ k - c₂ k) p = totalDiff I n c₁ p - totalDiff I n c₂ p := by
  let d : TotalCochain K L I n := fun k => c₁ k - c₂ k
  rcases p with ⟨p, hp⟩
  apply AlternatingMap.ext; intro a
  rw [AlternatingMap.sub_apply]
  rcases p with _ | p
  · rw [totalDiff_apply_zero I n d a, totalDiff_apply_zero I n c₁ a, totalDiff_apply_zero I n c₂ a]
    exact (hochschildDiff (n - 0)).map_sub (c₁ ⟨0, _⟩ a) (c₂ ⟨0, _⟩ a)
  · by_cases hpn : p < n
    · rw [totalDiff_apply_mid I n p hpn d a, totalDiff_apply_mid I n p hpn c₁ a,
        totalDiff_apply_mid I n p hpn c₂ a]
      have h1 : ceDiffLin (hochschildAct I (n - p)) p (d ⟨p, Nat.lt_succ_of_lt hpn⟩) =
          ceDiffLin (hochschildAct I (n - p)) p (c₁ ⟨p, Nat.lt_succ_of_lt hpn⟩) -
            ceDiffLin (hochschildAct I (n - p)) p (c₂ ⟨p, Nat.lt_succ_of_lt hpn⟩) := by
        dsimp only [d]
        exact map_sub (ceDiffLin (hochschildAct I (n - p)) p) _ _
      have h2 : hochschildDiff (n - (p + 1)) (d ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a) =
          hochschildDiff (n - (p + 1)) (c₁ ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a) -
            hochschildDiff (n - (p + 1)) (c₂ ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a) :=
        (hochschildDiff (n - (p + 1))).map_sub
          (c₁ ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a) (c₂ ⟨p + 1, Nat.lt_succ_of_le hpn⟩ a)
      rw [h1, h2, AlternatingMap.sub_apply, map_sub, smul_sub, ← map_sub]
      exact congrArg (hCast _) (by abel)
    · have hpe : p = n := by omega
      subst hpe
      rw [totalDiff_apply_top I p d a, totalDiff_apply_top I p c₁ a, totalDiff_apply_top I p c₂ a]
      have h1 : ceDiffLin (hochschildAct I (p - p)) p (d ⟨p, Nat.lt_succ_self p⟩) =
          ceDiffLin (hochschildAct I (p - p)) p (c₁ ⟨p, Nat.lt_succ_self p⟩) -
            ceDiffLin (hochschildAct I (p - p)) p (c₂ ⟨p, Nat.lt_succ_self p⟩) := by
        dsimp only [d]
        exact map_sub (ceDiffLin (hochschildAct I (p - p)) p) _ _
      rw [h1, AlternatingMap.sub_apply, map_sub]

lemma topAlt_extendGr_inFil {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Submodule K L)
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (hpI : ∀ b : I, pI (b : L) = b) (hpQ : ∀ b : I, pQ (b : L) = 0)
    (n s : ℕ) (hsn : s ≤ n)
    (Φ : AlternatingMap K Q (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s)) (Fin s)) :
    InFilCE I Q s n (topAlt I n (extendGr I pI pQ n s hsn Φ)) := by
  intro k hk hkn y b
  rw [topAlt_apply]
  rw [topComponent_of_compatible I n _ (isCompatible_extendGr I pI pQ hpI hpQ n s hsn Φ)
      k hkn (fun i => (y i : L)) b,
    extendGr_lt I pI pQ n s hsn Φ ⟨k, Nat.lt_succ_of_le hkn⟩ hk,
    AlternatingMap.zero_apply, map_zero, AlternatingMap.zero_apply]

lemma liftCochain {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Submodule K L)
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (hsum : ∀ a : L, (pI a : L) + (pQ a : L) = a)
    (hpI : ∀ b : I, pI (b : L) = b) (hpQ : ∀ b : I, pQ (b : L) = 0)
    (hpQ_self : ∀ y : Q, pQ (y : L) = y)
    {A B : Type} [LinearOrder A] [LinearOrder B]
    (β : Module.Basis A K I) (γ : Module.Basis B K Q)
    (n : ℕ) (φ : AlternatingMap K L (UniversalEnvelopingAlgebra K I) (Fin n)) :
    ∃ c₀ : TotalCochain K L I n, IsCompatible I n c₀ ∧ topAlt I n c₀ = φ := by
  have hadd_compat : ∀ c₁ c₂ : TotalCochain K L I n,
      IsCompatible I n c₁ → IsCompatible I n c₂ → IsCompatible I n (fun p => c₁ p + c₂ p) :=
    fun c₁ c₂ h₁ h₂ p hp a b x => by
      have e1 := h₁ p hp a b x; have e2 := h₂ p hp a b x
      refine (show (c₁ ⟨p + 1, _⟩ _ + c₂ ⟨p + 1, _⟩ _) x =
        c₁ ⟨p + 1, _⟩ _ x + c₂ ⟨p + 1, _⟩ _ x from rfl).trans ?_
      rw [e1, e2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_add ((-1 : ℤ) ^ k.1) _ _).symm
  have hrec : ∀ (d s : ℕ), n + 1 - s ≤ d → s ≤ n + 1 →
      ∀ ψ : AlternatingMap K L (UniversalEnvelopingAlgebra K I) (Fin n), InFilCE I Q s n ψ →
        ∃ c : TotalCochain K L I n, IsCompatible I n c ∧ topAlt I n c = ψ := by
    intro d; induction d with
    | zero =>
        intro s hd hs ψ hψ
        have hse : s = n + 1 := by omega
        subst hse
        refine ⟨fun _ => 0, fun _ _ _ _ _ => by
            have hz : ∀ (q : ℕ) (y : Fin q → UniversalEnvelopingAlgebra K I),
                (0 : HochschildCochain K (UniversalEnvelopingAlgebra K I) q) y = 0 := fun _ _ => rfl
            simp only [AlternatingMap.zero_apply, hz, smul_zero, Finset.sum_const_zero], ?_⟩
        rw [eq_zero_of_inFilCE I Q pI pQ hsum n ψ hψ]; apply AlternatingMap.ext; intro a; simp [topAlt, evalZeroH]
    | succ d ih =>
        intro s hd hs ψ hψ
        by_cases hsn : s ≤ n
        ·
          let resI : (Fin s → Q) → AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin (n - s)) :=
            fun y =>
              { toFun := fun b => ψ (joinQI (by omega) (fun i => (y i : L)) b)
                map_update_add' := fun b k u v => by
                  classical
                  have hj : ∀ w, joinQI (by omega : s + (n - s) = n) (fun i => (y i : L))
                      (Function.update b k w) =
                      Function.update (joinQI (by omega) (fun i => (y i : L)) b)
                        ⟨s + k.1, by omega⟩ (w : L) := fun w => funext fun i => by
                    by_cases hi : i = ⟨s + k.1, by omega⟩
                    · subst hi; simp [joinQI]
                    · rw [Function.update_of_ne hi]; dsimp only [joinQI]
                      split_ifs with h
                      · rfl
                      · rw [Function.update_of_ne (fun e => hi (Fin.ext (by
                          have := congrArg Fin.val e; dsimp at this ⊢; omega)))]
                  rw [hj, hj, hj, Submodule.coe_add, ψ.map_update_add]
                map_update_smul' := fun b k c u => by
                  classical
                  have hj : ∀ w, joinQI (by omega : s + (n - s) = n) (fun i => (y i : L))
                      (Function.update b k w) =
                      Function.update (joinQI (by omega) (fun i => (y i : L)) b)
                        ⟨s + k.1, by omega⟩ (w : L) := fun w => funext fun i => by
                    by_cases hi : i = ⟨s + k.1, by omega⟩
                    · subst hi; simp [joinQI]
                    · rw [Function.update_of_ne hi]; dsimp only [joinQI]
                      split_ifs with h
                      · rfl
                      · rw [Function.update_of_ne (fun e => hi (Fin.ext (by
                          have := congrArg Fin.val e; dsimp at this ⊢; omega)))]
                  rw [hj, hj, Submodule.coe_smul, ψ.map_update_smul]
                map_eq_zero_of_eq' := fun b i₁ i₂ he hne =>
                  ψ.map_eq_zero_of_eq _
                    (show joinQI (by omega) (fun i => (y i : L)) b ⟨s + i₁.1, by omega⟩ =
                        joinQI (by omega) (fun i => (y i : L)) b ⟨s + i₂.1, by omega⟩ by
                      simp [joinQI, he])
                    (Fin.ne_of_val_ne (by dsimp; omega)) }
          let Φ : AlternatingMap K Q
              (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s)) (Fin s) :=
            altFromBasis γ fun t => sectAlt β (n - s) (resI (fun i => γ (t.1 i)))
          let cs := extendGr I pI pQ n s hsn Φ
          have hcs_comp := isCompatible_extendGr I pI pQ hpI hpQ n s hsn Φ
          have hrem : InFilCE I Q (s + 1) n (ψ - topAlt I n cs) := by
            intro k hk hkn y b
            rw [AlternatingMap.sub_apply]
            by_cases hks : k < s
            · rw [hψ k hks hkn y b, topAlt_extendGr_inFil I Q pI pQ hpI hpQ n s hsn Φ k hks hkn y b,
                sub_zero]
            · have hke : k = s := by omega
              subst hke
              let α₁ : AlternatingMap K Q (UniversalEnvelopingAlgebra K I) (Fin k) :=
                { toFun := fun y' => ψ (joinQI (by omega) (fun i => (y' i : L)) b)
                  map_update_add' := fun y' r u v => by
                    classical
                    have hj : ∀ w, joinQI (by omega : k + (n - k) = n)
                        (fun i => (Function.update y' r w i : L)) b =
                        Function.update (joinQI (by omega) (fun i => (y' i : L)) b)
                          ⟨r.1, by omega⟩ (w : L) := fun w => funext fun i => by
                      by_cases hi : i = ⟨r.1, by omega⟩
                      · subst hi; simp [joinQI, r.2]
                      · rw [Function.update_of_ne hi]; dsimp only [joinQI]; split_ifs with h
                        · have hne : (⟨i.1, h⟩ : Fin k) ≠ r :=
                            fun e => hi (Fin.ext (show i.1 = r.1 from congrArg Fin.val e))
                          rw [Function.update_of_ne hne]
                        · rfl
                    rw [hj, hj, hj, Submodule.coe_add, ψ.map_update_add]
                  map_update_smul' := fun y' r c u => by
                    classical
                    have hj : ∀ w, joinQI (by omega : k + (n - k) = n)
                        (fun i => (Function.update y' r w i : L)) b =
                        Function.update (joinQI (by omega) (fun i => (y' i : L)) b)
                          ⟨r.1, by omega⟩ (w : L) := fun w => funext fun i => by
                      by_cases hi : i = ⟨r.1, by omega⟩
                      · subst hi; simp [joinQI, r.2]
                      · rw [Function.update_of_ne hi]; dsimp only [joinQI]; split_ifs with h
                        · have hne : (⟨i.1, h⟩ : Fin k) ≠ r :=
                            fun e => hi (Fin.ext (show i.1 = r.1 from congrArg Fin.val e))
                          rw [Function.update_of_ne hne]
                        · rfl
                    rw [hj, hj, Submodule.coe_smul, ψ.map_update_smul]
                  map_eq_zero_of_eq' := fun y' i₁ i₂ he hne =>
                    ψ.map_eq_zero_of_eq _
                      (show joinQI (by omega) (fun i => (y' i : L)) b ⟨i₁.1, by omega⟩ =
                          joinQI (by omega) (fun i => (y' i : L)) b ⟨i₂.1, by omega⟩ by
                        simp [joinQI, i₁.2, i₂.2, he])
                      (fun e => hne (Fin.ext (Fin.mk.inj e))) }
              let evalB : AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin (n - k)) →ₗ[K]
                  UniversalEnvelopingAlgebra K I :=
                { toFun := fun g => g b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              let α₂ : AlternatingMap K Q (UniversalEnvelopingAlgebra K I) (Fin k) :=
                (evalB.comp (altUea (n - k))).compAlternatingMap Φ
              have hα_eq : α₁ = α₂ := alt_ext_basis γ fun t => by
                change resI (fun i => γ (t.1 i)) b = altUea (n - k) (Φ (fun i => γ (t.1 i))) b
                dsimp only [Φ]; rw [altFromBasis_basis, altUea_sectAlt]
              have htop_cs : topAlt I n cs (joinQI (by omega) (fun i => (y i : L)) b) = α₂ y := by
                rw [topAlt_apply]
                rw [topComponent_of_compatible I n cs hcs_comp k hkn (fun i => (y i : L)) b]
                dsimp only [cs]; rw [extendGr_diag]
                have hpqy : (fun i : Fin k => pQ (y i : L)) = y := funext fun i => hpQ_self (y i)
                rw [hpqy]; rfl
              rw [htop_cs]; exact sub_eq_zero.mpr (congrArg (fun α => α y) hα_eq)
          obtain ⟨c₁, hc₁, htop₁⟩ := ih (s + 1) (by omega) (Nat.succ_le_succ hsn) _ hrem
          refine ⟨fun p => cs p + c₁ p, hadd_compat cs c₁ hcs_comp hc₁, ?_⟩
          apply AlternatingMap.ext; intro a
          have hta : topAlt I n (fun p => cs p + c₁ p) a = topAlt I n cs a + topAlt I n c₁ a := by
            simp [topAlt]
          rw [hta]
          rw [htop₁]; change topAlt I n cs a + (ψ a - topAlt I n cs a) = ψ a; abel
        · have hse : s = n + 1 := by omega
          subst hse
          refine ⟨fun _ => 0, fun _ _ _ _ _ => by
            have hz : ∀ (q : ℕ) (y : Fin q → UniversalEnvelopingAlgebra K I),
                (0 : HochschildCochain K (UniversalEnvelopingAlgebra K I) q) y = 0 := fun _ _ => rfl
            simp only [AlternatingMap.zero_apply, hz, smul_zero, Finset.sum_const_zero], ?_⟩
          rw [eq_zero_of_inFilCE I Q pI pQ hsum n ψ hψ]; apply AlternatingMap.ext; intro a; simp [topAlt, evalZeroH]
  exact hrec (n + 1) 0 (le_refl _) (Nat.zero_le _) φ (fun _ hk => absurd hk (Nat.not_lt_zero _))

lemma killKerCocycle {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (Q : Submodule K L)
    (pI : L →ₗ[K] I) (pQ : L →ₗ[K] Q)
    (hsum : ∀ a : L, (pI a : L) + (pQ a : L) = a)
    (hpI : ∀ b : I, pI (b : L) = b) (hpQ : ∀ b : I, pQ (b : L) = 0)
    (hpQ_self : ∀ y : Q, pQ (y : L) = y)
    {A B : Type} [LinearOrder A] [LinearOrder B]
    (β : Module.Basis A K I) (γ : Module.Basis B K Q)
    (n : ℕ) (w : TotalCochain K L I (n + 1))
    (hw_comp : IsCompatible I (n + 1) w)
    (hw_coc : ∀ p : Fin (n + 3), totalDiff I (n + 1) w p = 0)
    (hw_top : topAlt I (n + 1) w = 0) :
    ∃ u : TotalCochain K L I n,
      IsCompatible I n u ∧ topAlt I n u = 0 ∧
        ∀ p : Fin (n + 2), totalDiff I n u p = w p := by
  have htd_add : ∀ (u₁ u₂ : TotalCochain K L I n) (p : Fin (n + 2)),
      totalDiff I n (fun k => u₁ k + u₂ k) p = totalDiff I n u₁ p + totalDiff I n u₂ p := by
    intro u₁ u₂ ⟨p, hp⟩; apply AlternatingMap.ext; intro a
    rcases p with _ | p
    · rw [AlternatingMap.add_apply,
        totalDiff_apply_zero I n (fun k => u₁ k + u₂ k) a,
        totalDiff_apply_zero I n u₁ a, totalDiff_apply_zero I n u₂ a,
        AlternatingMap.add_apply, map_add]
    · by_cases hpn : p < n
      · rw [AlternatingMap.add_apply,
          totalDiff_apply_mid I n p hpn (fun k => u₁ k + u₂ k) a,
          totalDiff_apply_mid I n p hpn u₁ a, totalDiff_apply_mid I n p hpn u₂ a]
        simp only [map_add, AlternatingMap.add_apply, smul_add]; abel
      · have hpe : p = n := by omega
        subst hpe
        rw [AlternatingMap.add_apply,
          totalDiff_apply_top I p (fun k => u₁ k + u₂ k) a,
          totalDiff_apply_top I p u₁ a, totalDiff_apply_top I p u₂ a,
          map_add, AlternatingMap.add_apply, map_add]
  have htd_sub : ∀ (v₁ v₂ : TotalCochain K L I (n + 1)) (p : Fin (n + 3)),
      totalDiff I (n + 1) (fun k => v₁ k - v₂ k) p =
        totalDiff I (n + 1) v₁ p - totalDiff I (n + 1) v₂ p := by
    intro v₁ v₂ ⟨p, hp⟩; apply AlternatingMap.ext; intro a
    rcases p with _ | p
    · exact congrArg (fun ψ => ψ a) (totalDiff_sub I (n + 1) v₁ v₂ ⟨0, hp⟩)
    · exact congrArg (fun ψ => ψ a) (totalDiff_sub I (n + 1) v₁ v₂ ⟨p + 1, hp⟩)
  have hadd_compat : ∀ {m : ℕ} (c₁ c₂ : TotalCochain K L I m),
      IsCompatible I m c₁ → IsCompatible I m c₂ → IsCompatible I m (fun p => c₁ p + c₂ p) :=
    fun c₁ c₂ h₁ h₂ p hp a b x => by
      have e1 := h₁ p hp a b x; have e2 := h₂ p hp a b x
      refine (show (c₁ ⟨p + 1, _⟩ _ + c₂ ⟨p + 1, _⟩ _) x =
        c₁ ⟨p + 1, _⟩ _ x + c₂ ⟨p + 1, _⟩ _ x from rfl).trans ?_
      rw [e1, e2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_add ((-1 : ℤ) ^ k.1) _ _).symm
  have hsub_compat : ∀ {m : ℕ} (c₁ c₂ : TotalCochain K L I m),
      IsCompatible I m c₁ → IsCompatible I m c₂ → IsCompatible I m (fun p => c₁ p - c₂ p) :=
    fun c₁ c₂ h₁ h₂ p hp a b x => by
      have e1 := h₁ p hp a b x; have e2 := h₂ p hp a b x
      refine (show (c₁ ⟨p + 1, _⟩ _ - c₂ ⟨p + 1, _⟩ _) x =
        c₁ ⟨p + 1, _⟩ _ x - c₂ ⟨p + 1, _⟩ _ x from rfl).trans ?_
      rw [e1, e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_sub ((-1 : ℤ) ^ k.1) _ _).symm
  have hrec : ∀ (s : ℕ) (hs : s ≤ n + 1) (v : TotalCochain K L I (n + 1)),
      IsCompatible I (n + 1) v →
      (∀ p : Fin (n + 3), totalDiff I (n + 1) v p = 0) →
      topAlt I (n + 1) v = 0 →
      (∀ p : Fin (n + 2), p.1 < s → v p = 0) →
      ∃ u : TotalCochain K L I n,
        IsCompatible I n u ∧ topAlt I n u = 0 ∧
          ∀ p : Fin (n + 2), totalDiff I n u p = v p := by
    intro s; generalize hd : n + 1 - s = d
    induction d generalizing s with
    | zero =>
        intro hs v _ _ hvt hfil
        have hse : s = n + 1 := by omega
        subst hse
        refine ⟨fun _ => 0, fun _ _ _ _ _ => by
            have hz : ∀ (q : ℕ) (y : Fin q → UniversalEnvelopingAlgebra K I),
                (0 : HochschildCochain K (UniversalEnvelopingAlgebra K I) q) y = 0 := fun _ _ => rfl
            simp only [AlternatingMap.zero_apply, hz, smul_zero, Finset.sum_const_zero],
            by apply AlternatingMap.ext; intro a; simp [topAlt, evalZeroH], fun ⟨p, hp⟩ => ?_⟩
        rw [totalDiff_zero]
        by_cases hlt : p < n + 1
        · exact (hfil ⟨p, hp⟩ hlt).symm
        · have hpe : p = n + 1 := by omega
          subst hpe
          symm; apply AlternatingMap.ext; intro a; ext x
          have hx : x = Fin.elim0 ∘ Fin.cast (Nat.sub_self (n + 1)) :=
            funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self (n + 1)) i)
          rw [hx]
          exact (topAlt_apply I (n + 1) v a).symm.trans
            (congrArg (fun ψ : AlternatingMap K L _ (Fin (n + 1)) => ψ a) hvt)
    | succ d ih =>
        intro hs v hvc hvd hvt hfil
        have hsn : s ≤ n := by omega
        let r := n - s
        have hsub_v : n + 1 - s = r + 1 := by omega
        have hkill_t : ∀ t : ExtIdx B s,
            ∃ ft : HochschildCochain K (UniversalEnvelopingAlgebra K I) r,
              ((-1 : ℤ) ^ s) • hochschildDiff r ft =
                hCast hsub_v (v ⟨s, by omega⟩ (fun i => (γ (t.1 i) : L))) ∧
              altUea r ft = 0 := fun t => by
          let a_t : Fin s → L := fun i => (γ (t.1 i) : L)
          let gt := hCast hsub_v (v ⟨s, by omega⟩ a_t)
          have hdgt : hochschildDiff (r + 1) gt = 0 := by
            rcases s with _ | s'
            · have h0 := congrArg (fun ψ => ψ a_t) (hvd ⟨0, by omega⟩)
              rw [totalDiff_apply_zero] at h0
              have h1 := congrArg (hCast (congrArg (· + 1) hsub_v)) h0
              rw [AlternatingMap.zero_apply, map_zero] at h1
              exact (hochschildDiff_hCast hsub_v _).trans h1
            · have hm := congrArg (fun ψ => ψ a_t) (hvd ⟨s' + 1, by omega⟩)
              rw [totalDiff_apply_mid I (n + 1) s' (by omega) v a_t,
                hfil ⟨s', by omega⟩ (Nat.lt_succ_self s'), map_zero, AlternatingMap.zero_apply,
                zero_add] at hm
              rw [AlternatingMap.zero_apply] at hm
              rw [map_zsmul, hCast_hCast] at hm
              have h1' := congrArg (((-1 : ℤ) ^ (s' + 1)) • ·) hm
              rw [smul_smul, ← neg_one_pow_add,
                neg_one_pow_eq (a := s' + 1 + (s' + 1)) (b := 0) (by omega), pow_zero, one_smul,
                smul_zero] at h1'
              have h2 := congrArg (hCast (by omega : (n + 1) + 1 - (s' + 1) = r + 1 + 1)) h1'
              rw [hCast_hCast, map_zero, ← hochschildDiff_hCast hsub_v] at h2
              exact h2
          have halt_gt : altUea (r + 1) gt = 0 := by
            ext b
            have htop := topComponent_of_compatible I (n + 1) v hvc s (by omega) a_t
              (b ∘ Fin.cast hsub_v)
            have h0 : topComponentEval I (n + 1) v
                (joinQI (by omega : s + (n + 1 - s) = n + 1) a_t (b ∘ Fin.cast hsub_v)) = 0 :=
              (topAlt_apply I (n + 1) v _).symm.trans
                (congrArg (fun ψ : AlternatingMap K L _ (Fin (n + 1)) => ψ _) hvt)
            rw [h0] at htop
            have hcast_a : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
                (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) q₁) (c : Fin q₂ → I),
                altUea q₂ (hCast hq g) c = altUea q₁ g (c ∘ Fin.cast hq) := by
              intro q₁ q₂ hq g c; subst hq; rfl
            change altUea (r + 1) (hCast hsub_v _) b = 0
            rw [hcast_a]; exact htop.symm
          obtain ⟨ft, hdft, halt_ft⟩ := ce_kill_cocycle I β r gt hdgt halt_gt
          refine ⟨((-1 : ℤ) ^ s) • ft, ?_, ?_⟩
          · rw [map_zsmul, smul_smul, ← neg_one_pow_add,
              neg_one_pow_eq (a := s + s) (b := 0) (by omega), pow_zero, one_smul, hdft]
          · rw [map_zsmul, halt_ft, smul_zero]
        choose F hF_diff hF_alt using hkill_t
        let Φ : AlternatingMap K Q
            (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - s)) (Fin s) :=
          altFromBasis γ F
        let us := extendGr I pI pQ n s hsn Φ
        have hus_comp := isCompatible_extendGr I pI pQ hpI hpQ n s hsn Φ
        have hus_top : topAlt I n us = 0 := by
          refine eq_zero_of_inFilCE I Q pI pQ hsum n _ fun k _ hkn y b => ?_
          by_cases hks : k < s
          · exact topAlt_extendGr_inFil I Q pI pQ hpI hpQ n s hsn Φ k hks hkn y b
          · by_cases hke : k = s
            · subst hke
              rw [topAlt_apply]
              rw [topComponent_of_compatible I n us hus_comp k hkn (fun i => (y i : L)) b]
              dsimp only [us]; rw [extendGr_diag]
              have hpqy : (fun i : Fin k => pQ (y i : L)) = y := funext fun i => hpQ_self (y i)
              rw [hpqy]
              let evalB : AlternatingMap K I (UniversalEnvelopingAlgebra K I) (Fin r) →ₗ[K]
                  UniversalEnvelopingAlgebra K I :=
                ⟨⟨fun g => g b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
              have hzero : (evalB.comp (altUea r)).compAlternatingMap Φ = 0 :=
                alt_ext_basis γ fun t => by
                  change altUea r (altFromBasis γ F (fun i => γ (t.1 i))) b = 0
                  rw [altFromBasis_basis, hF_alt t]; rfl
              exact congrArg (fun ψ => ψ y) hzero
            ·
              rw [topAlt_apply]
              rw [topComponent_of_compatible I n us hus_comp k hkn (fun i => (y i : L)) b]
              have hus_k : us ⟨k, Nat.lt_succ_of_le hkn⟩ (fun i => (y i : L)) = 0 := by
                have hpI_Q : ∀ y₀ : Q, pI (y₀ : L) = 0 := fun y₀ => by
                  have h := congrArg pI (hsum (y₀ : L))
                  rw [map_add, hpI, hpQ_self y₀] at h
                  have : (pI (y₀ : L) : L) + (y₀ : L) = (y₀ : L) := by
                    simpa [hpQ_self y₀] using hsum (y₀ : L)
                  exact Subtype.ext (add_right_cancel (this.trans (zero_add _).symm))
                have hw0 : ∀ (s₀ j₀ r₀ : ℕ)
                    (Ψ : AlternatingMap K Q _ (Fin s₀)) (z : Fin (s₀ + (j₀ + 1)) → Q),
                    wedgeSh I pI pQ s₀ (j₀ + 1) r₀ Ψ (fun i => (z i : L)) = 0 := by
                  have hsh0 : ∀ {m : ℕ}
                      (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) (m + 1)),
                      shMap 0 g = 0 := fun g => by simpa using shMap_smul_left (0 : K) 0 g
                  intro s₀ j₀; induction s₀ generalizing j₀ with
                  | zero =>
                      intro r₀ Ψ z
                      rw [wedgeSh_zero_succ]; dsimp only [shIter, LinearMap.comp_apply]
                      rw [hpI_Q, map_zero, hsh0]
                  | succ s₁ ihs =>
                      intro r₀ Ψ z
                      rw [wedgeSh_succ_succ, hpI_Q, map_zero, hsh0, zero_add]
                      have hz0 : wedgeSh I pI pQ s₁ (j₀ + 1) r₀
                          (snocAlt (pQ (z (Fin.last ((s₁ + 1) + j₀)) : L)) Ψ)
                          (Fin.init (fun i => (z i : L)) ∘
                            Fin.cast (by omega : s₁ + (j₀ + 1) = (s₁ + 1) + j₀)) =
                        wedgeSh I pI pQ s₁ (j₀ + 1) r₀
                          (snocAlt (pQ (z (Fin.last ((s₁ + 1) + j₀)) : L)) Ψ)
                          (fun i => ((z ⟨i.1, by omega⟩ : Q) : L)) :=
                        congrArg (wedgeSh I pI pQ s₁ (j₀ + 1) r₀
                          (snocAlt (pQ (z (Fin.last ((s₁ + 1) + j₀)) : L)) Ψ))
                          (funext fun _ => rfl)
                      exact (congrArg (((-1 : ℤ) ^ (j₀ + 1)) • ·)
                        (hz0.trans (ihs j₀ r₀ _ _))).trans (smul_zero _)
                have hw_gen : ∀ (k' : ℕ) (hk' : s < k') (hkn : k' ≤ n) (y' : Fin k' → Q),
                    extendGr I pI pQ n s hsn Φ ⟨k', Nat.lt_succ_of_le hkn⟩ (fun i => (y' i : L)) = 0 := by
                  intro k' hk' hkn y'
                  obtain ⟨j, rfl⟩ : ∃ j, k' = s + (j + 1) := ⟨k' - s - 1, by omega⟩
                  dsimp only [extendGr]; rw [dif_pos (by omega : s ≤ s + (j + 1))]
                  have hsub : s + (j + 1) - s = j + 1 := by omega
                  have haux : ∀ (m : ℕ) (hm : m = j + 1) (hmr : n - s = n - (s + (j + 1)) + m)
                      (hsm : s + m = s + (j + 1)),
                      wedgeSh I pI pQ s m (n - (s + (j + 1)))
                        ((hCast hmr).compAlternatingMap Φ)
                        ((fun i => (y' i : L)) ∘ Fin.cast hsm) = 0 := by
                    rintro _ rfl hmr hsm; exact hw0 s j _ _ (fun i => y' (Fin.cast hsm i))
                  exact haux (s + (j + 1) - s) hsub (by omega) (by omega)
                exact hw_gen k (by omega : s < k) hkn y
              rw [hus_k, map_zero]; rfl
        have htd_lt : ∀ p : Fin (n + 2), p.1 < s → totalDiff I n us p = 0 := by
          intro ⟨p, hp⟩ hlt; apply AlternatingMap.ext; intro a
          rcases p with _ | p
          · rw [totalDiff_apply_zero I n us a]
            have h0 : us ⟨0, Nat.zero_lt_succ n⟩ = 0 := extendGr_lt I pI pQ n s hsn Φ _ hlt
            rw [h0, AlternatingMap.zero_apply, map_zero, AlternatingMap.zero_apply]
          · dsimp only at hlt
            have hpn : p < n := by omega
            rw [totalDiff_apply_mid I n p hpn us a]
            have hlt' : p + 1 < s := hlt
            have h0 : us ⟨p, Nat.lt_succ_of_lt hpn⟩ = 0 :=
              extendGr_lt I pI pQ n s hsn Φ ⟨p, Nat.lt_succ_of_lt hpn⟩ (Nat.lt_of_succ_lt hlt')
            have h1 : us ⟨p + 1, Nat.lt_succ_of_le hpn⟩ = 0 :=
              extendGr_lt I pI pQ n s hsn Φ ⟨p + 1, Nat.lt_succ_of_le hpn⟩ hlt'
            rw [h0, h1]; simp
        have htd_eq : totalDiff I n us ⟨s, by omega⟩ = v ⟨s, by omega⟩ := by
          have htd_s : ∀ a : Fin s → L, totalDiff I n us ⟨s, by omega⟩ a =
              ((-1 : ℤ) ^ s) • hCast hsub_v.symm (hochschildDiff r (Φ (fun i => pQ (a i)))) := by
            intro a
            rcases s with _ | s'
            · rw [totalDiff_apply_zero, pow_zero, one_smul]
              dsimp only [us]; rw [extendGr_diag]; rfl
            · rw [totalDiff_apply_mid I n s' (by omega) us a]
              have h0 : us ⟨s', by omega⟩ = 0 :=
                extendGr_lt I pI pQ n (s' + 1) hsn Φ ⟨s', by omega⟩ (Nat.lt_succ_self s')
              rw [h0, map_zero, AlternatingMap.zero_apply, zero_add]
              dsimp only [us]; rw [extendGr_diag, map_zsmul, hCast_hCast]
          have hv_I : ∀ (a : Fin s → L) (i : Fin s), a i ∈ I → v ⟨s, by omega⟩ a = 0 := by
            intro a i hai
            rcases s with _ | s'
            · exact Fin.elim0 i
            · rw [isCompatible_iff_shMap] at hvc
              have h1 := alt_cons_removeNth (v ⟨s' + 1, by omega⟩) i (a i) a
              rw [Function.update_eq_self] at h1
              have h2 := alt_snoc_eq_cons (v ⟨s' + 1, by omega⟩) (i.removeNth a) (a i)
              rw [show a i = ((⟨a i, hai⟩ : I) : L) from rfl,
                hvc s' (by omega) (i.removeNth a) ⟨a i, hai⟩,
                hfil ⟨s', by omega⟩ (Nat.lt_succ_self s'), AlternatingMap.zero_apply,
                map_zero, map_zero] at h2
              rw [h1, smul_smul, ← neg_one_pow_add] at h2
              have := congrArg (((-1 : ℤ) ^ (s' + i.1)) • ·) h2
              simpa [smul_smul, ← neg_one_pow_add,
                neg_one_pow_eq (a := s' + i.1 + (s' + i.1)) (b := 0) (by omega)] using this.symm
          have hv_pQ : ∀ a : Fin s → L, v ⟨s, by omega⟩ a =
              v ⟨s, by omega⟩ (fun i => (pQ (a i) : L)) := by
            classical
            intro a
            have hslot : ∀ (m : ℕ) (hm : m ≤ s) (x : Fin s → L),
                (∀ i : Fin s, m ≤ i.1 → x i = (pQ (a i) : L)) →
                (∀ i : Fin s, i.1 < m → x i = a i) →
                v ⟨s, by omega⟩ x = v ⟨s, by omega⟩ (fun i => (pQ (a i) : L)) := by
              intro m; induction m with
              | zero =>
                  intro _ x hx _
                  congr 1; exact funext fun i => hx i (Nat.zero_le _)
              | succ m ihm =>
                  intro hm x hx1 hx2
                  let idx : Fin s := ⟨m, hm⟩
                  have hxm : x idx = (pI (a idx) : L) + (pQ (a idx) : L) := by
                    rw [hx2 idx (Nat.lt_succ_self m), hsum]
                  have hu : x = Function.update x idx ((pI (a idx) : L) + (pQ (a idx) : L)) := by
                    rw [← hxm, Function.update_eq_self]
                  rw [hu, (v ⟨s, by omega⟩).map_update_add,
                    hv_I _ idx (by rw [Function.update_self]; exact (pI (a idx)).2), zero_add]
                  exact ihm (le_of_lt hm) _
                    (fun i hi => by
                      by_cases h : i = idx
                      · subst h; exact Function.update_self _ _ _
                      · rw [Function.update_of_ne h]
                        exact hx1 i (by have : i.1 ≠ m := fun e => h (Fin.ext e); omega))
                    (fun i hi => by
                      rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega))]
                      exact hx2 i (Nat.lt_succ_of_lt hi))
            exact hslot s (le_refl s) a (fun i hi => absurd hi (not_le.mpr i.2)) (fun _ _ => rfl)
          let inQ : Q →ₗ[K] L := Q.subtype
          let β₁ : AlternatingMap K Q _ (Fin s) :=
            ((((-1 : ℤ) ^ s) • (hCast hsub_v.symm).comp (hochschildDiff r)).compAlternatingMap Φ)
          let β₂ : AlternatingMap K Q _ (Fin s) :=
            { toFun := fun y => v ⟨s, by omega⟩ (fun i => inQ (y i))
              map_update_add' := fun y k u₁ u₂ => by
                classical
                have hu : ∀ z, (fun i => inQ (Function.update y k z i)) =
                    Function.update (fun i => inQ (y i)) k (inQ z) :=
                  fun z => funext fun i => by by_cases h : i = k <;> simp [h]
                rw [hu, hu, hu, map_add, (v ⟨s, by omega⟩).map_update_add]
              map_update_smul' := fun y k c u => by
                classical
                have hu : ∀ z, (fun i => inQ (Function.update y k z i)) =
                    Function.update (fun i => inQ (y i)) k (inQ z) :=
                  fun z => funext fun i => by by_cases h : i = k <;> simp [h]
                rw [hu, hu, map_smul, (v ⟨s, by omega⟩).map_update_smul]
              map_eq_zero_of_eq' := fun y i₁ i₂ he hne =>
                (v ⟨s, by omega⟩).map_eq_zero_of_eq _ (congrArg inQ he) hne }
          have hβ : β₁ = β₂ := alt_ext_basis γ fun t => by
            change ((-1 : ℤ) ^ s) • hCast hsub_v.symm
                (hochschildDiff r (altFromBasis γ F (fun i => γ (t.1 i)))) =
              v ⟨s, by omega⟩ (fun i => (γ (t.1 i) : L))
            rw [altFromBasis_basis]
            have := congrArg (hCast hsub_v.symm) (hF_diff t)
            simpa [map_zsmul, hCast_hCast, hCast_rfl] using this
          apply AlternatingMap.ext; intro a
          rw [htd_s a, hv_pQ a]
          exact congrArg (fun ψ => ψ (fun i => pQ (a i))) hβ
        let v' : TotalCochain K L I (n + 1) := fun p => v p - totalDiff I n us p
        have hv'_top : topAlt I (n + 1) v' = 0 := by
          apply AlternatingMap.ext; intro a
          rw [AlternatingMap.zero_apply]
          have hsub_t : topAlt I (n + 1) v' a =
              topAlt I (n + 1) v a - topAlt I (n + 1) (totalDiff I n us) a := by
            simp [topAlt, v', map_sub]
          rw [hsub_t]
          rw [hvt, AlternatingMap.zero_apply, zero_sub, neg_eq_zero]
          change hCast (Nat.sub_self (n + 1)) (totalDiff I n us ⟨n + 1, _⟩ a) Fin.elim0 = 0
          rw [totalDiff_apply_top, hCast_hCast]
          have hus_n : us ⟨n, Nat.lt_succ_self n⟩ = 0 := by
            ext b x
            have hx : x = Fin.elim0 ∘ Fin.cast (Nat.sub_self n) :=
              funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self n) i)
            rw [hx]; exact (topAlt_apply I n us b).symm.trans (congrArg (fun ψ => ψ b) hus_top)
          rw [hus_n, map_zero, AlternatingMap.zero_apply, map_zero]; rfl
        obtain ⟨u₁, hu₁_comp, hu₁_top, hu₁_td⟩ := ih (s + 1) (by omega) (by omega) v'
          (hsub_compat v _ hvc (isCompatible_totalDiff I n us hus_comp))
          (fun p => by
            rw [htd_sub, hvd p, totalDiff_comp_zero]
            exact AlternatingMap.ext fun a => sub_zero _)
          hv'_top
          (fun p hp => by
            apply AlternatingMap.ext; intro a; rw [AlternatingMap.sub_apply]
            by_cases hlt : p.1 < s
            · rw [hfil p hlt, htd_lt p hlt]; exact sub_zero _
            · rcases p with ⟨pv, hpv⟩
              have hpve : pv = s := by dsimp at hp hlt; omega
              subst hpve; rw [htd_eq]; exact sub_self _)
        refine ⟨fun p => us p + u₁ p, hadd_compat us u₁ hus_comp hu₁_comp, ?_, fun p => ?_⟩
        · apply AlternatingMap.ext; intro a
          have hadd_t : topAlt I n (fun p => us p + u₁ p) a = topAlt I n us a + topAlt I n u₁ a := by
            simp [topAlt]
          rw [hadd_t, hus_top, hu₁_top]; simp
        · rw [htd_add, hu₁_td]; change totalDiff I n us p + (v p - totalDiff I n us p) = v p; abel
  exact hrec 0 (Nat.zero_le _) w hw_comp hw_coc hw_top (fun _ h => absurd h (Nat.not_lt_zero _))

end HochschildSerre

end OMA.P_mo_159043

theorem OMA.solution : type_of% @OMA.S_mo_159043.main := by
  intro K _ L _ _ I n φ hφ
  open OMA.S_mo_159043 OMA.P_mo_159043 in
  obtain ⟨Q, hIQ⟩ := Submodule.exists_isCompl I.toSubmodule
  let pI : L →ₗ[K] I := I.toSubmodule.projectionOnto Q hIQ
  let pQ : L →ₗ[K] Q := Q.projectionOnto I.toSubmodule hIQ.symm
  have hpI : ∀ b : I, pI (b : L) = b := fun b =>
    Submodule.projectionOnto_apply_left hIQ b
  have hpQ : ∀ b : I, pQ (b : L) = 0 := fun b =>
    Submodule.projectionOnto_apply_right hIQ.symm b
  have hpQ_self : ∀ y : Q, pQ (y : L) = y := fun y =>
    Submodule.projectionOnto_apply_left hIQ.symm y
  have hpI_Q : ∀ y : Q, pI (y : L) = 0 := fun y =>
    Submodule.projectionOnto_apply_right hIQ y
  have hsum : ∀ a : L, (pI a : L) + (pQ a : L) = a := fun a => by
    have hmem : a ∈ I.toSubmodule ⊔ Q := hIQ.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, rfl⟩
    simp only [map_add, hpI ⟨x, hx⟩, hpI_Q ⟨y, hy⟩,
      hpQ ⟨x, hx⟩, hpQ_self ⟨y, hy⟩, add_zero, zero_add]
  let β := Module.Basis.ofVectorSpace K I
  let γ := Module.Basis.ofVectorSpace K Q
  let linA : LinearOrder (Module.Basis.ofVectorSpaceIndex K I) :=
    @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  let linB : LinearOrder (Module.Basis.ofVectorSpaceIndex K Q) :=
    @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  obtain ⟨c₀, hc₀_comp, hc₀_top⟩ :=
    @liftCochain K _ L _ _ I Q pI pQ hsum hpI hpQ hpQ_self _ _ linA linB β γ n φ
  let w : TotalCochain K L I (n + 1) := totalDiff I n c₀
  have hw_comp : IsCompatible I (n + 1) w := isCompatible_totalDiff I n c₀ hc₀_comp
  have hw_coc : ∀ p : Fin (n + 3), totalDiff I (n + 1) w p = 0 := totalDiff_comp_zero I n c₀
  have hw_top : topAlt I (n + 1) w = 0 := by
    apply AlternatingMap.ext; intro a
    rw [AlternatingMap.zero_apply]
    change hCast (Nat.sub_self (n + 1)) (totalDiff I n c₀ ⟨n + 1, _⟩ a) Fin.elim0 = 0
    rw [totalDiff_apply_top, hCast_hCast, hCast_apply]
    have hnn : n - n = 0 := Nat.sub_self n
    have hpt : ceDiffLin (hochschildAct I (n - n)) n (c₀ ⟨n, Nat.lt_succ_self n⟩) a
        (Fin.elim0 ∘ Fin.cast hnn) =
        ceDiffEval (fun x u => envelopingAct I x u) n φ a := by
      have hc0_eq : ∀ b : Fin n → L,
          c₀ ⟨n, Nat.lt_succ_self n⟩ b (Fin.elim0 ∘ Fin.cast hnn) = φ b := fun b =>
        (topAlt_apply I n c₀ b).symm.trans (congrArg (fun ψ => ψ b) hc₀_top)
      have hact0 : ∀ (y : L) (g : HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - n)),
          hochschildAct I (n - n) y g (Fin.elim0 ∘ Fin.cast hnn) =
            envelopingAct I y (g (Fin.elim0 ∘ Fin.cast hnn)) := fun y g => by
        change envelopingAct I y _ - ∑ i : Fin (n - n), _ = _
        rw [Finset.sum_eq_zero (fun i _ => Fin.elim0 (Fin.cast hnn i)), sub_zero]
      let x0 : Fin (n - n) → UniversalEnvelopingAlgebra K I := Fin.elim0 ∘ Fin.cast hnn
      let ev0 : HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - n) →+
          UniversalEnvelopingAlgebra K I :=
        { toFun := fun g => g x0
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hcel : ev0 (ceDiffLin (hochschildAct I (n - n)) n (c₀ ⟨n, Nat.lt_succ_self n⟩) a) =
          ev0 (ceDiffEval (fun y g => hochschildAct I (n - n) y g) n
            (c₀ ⟨n, Nat.lt_succ_self n⟩) a) := by
        cases n with
        | zero => rfl
        | succ _ => rfl
      change ev0 (ceDiffLin (hochschildAct I (n - n)) n (c₀ ⟨n, Nat.lt_succ_self n⟩) a) =
        ceDiffEval (fun y u => envelopingAct I y u) n φ a
      rw [hcel]
      cases n with
      | zero =>
          change hochschildAct I (0 - 0) (a 0) (c₀ ⟨0, Nat.lt_succ_self 0⟩ Fin.elim0) x0 =
            envelopingAct I (a 0) (φ Fin.elim0)
          exact (hact0 (a 0) _).trans (congrArg (envelopingAct I (a 0)) (hc0_eq Fin.elim0))
      | succ k =>
          change ev0 ((∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
              hochschildAct I (k + 1 - (k + 1)) (a i)
                (c₀ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ (i.removeNth a))) +
            ∑ i : Fin (k + 2), ∑ j : { j : Fin (k + 2) // i < j },
              ((-1 : ℤ) ^ (i.1 + j.1.1)) •
                c₀ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ (insertBracket i j.1 j.2 a)) = _
          rw [map_add, map_sum, map_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            change ((-1 : ℤ) ^ i.1) • (hochschildAct I (k + 1 - (k + 1)) (a i)
                (c₀ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ (i.removeNth a)) x0) = _
            rw [hact0, hc0_eq]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            change ((-1 : ℤ) ^ (i.1 + j.1.1)) •
                (c₀ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ (insertBracket i j.1 j.2 a) x0) = _
            rw [hc0_eq]
    rw [hpt]; exact hφ a
  obtain ⟨u, hu_comp, hu_top, hu_td⟩ :=
    @killKerCocycle K _ L _ _ I Q pI pQ hsum hpI hpQ hpQ_self _ _ linA linB β γ n w
      hw_comp hw_coc hw_top
  let c : TotalCochain K L I n := fun p => c₀ p - u p
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [isTotalCocycle_iff]
    intro ⟨p, hp⟩
    have hsub : totalDiff I n c ⟨p, hp⟩ = totalDiff I n c₀ ⟨p, hp⟩ - totalDiff I n u ⟨p, hp⟩ :=
      totalDiff_sub I n c₀ u ⟨p, hp⟩
    rw [hsub, hu_td ⟨p, hp⟩]; exact AlternatingMap.ext fun _ => sub_self _
  · intro p hp a b x
    refine (show (c₀ ⟨p + 1, _⟩ _ - u ⟨p + 1, _⟩ _) x =
      c₀ ⟨p + 1, _⟩ _ x - u ⟨p + 1, _⟩ _ x from rfl).trans ?_
    rw [hc₀_comp p hp a b x, hu_comp p hp a b x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (smul_sub ((-1 : ℤ) ^ k.1) _ _).symm
  · intro a
    have hta : topComponentEval I n c a = topAlt I n c₀ a - topAlt I n u a := by
      rw [← topAlt_apply]; simp [topAlt, c]
    rw [hta, hc₀_top, hu_top, AlternatingMap.zero_apply, sub_zero]
