import OMAStatements.S_arxiv_2611_17855
import Mathlib

/-!
# From balanced weighing matrices to index-one permutation arrays

Source: Adriaensen, Bamberg and Williford, arXiv:2611.17855, Theorem 2.2,
Proposition 2.13 and Conjecture 2.15. We go directly from the registered
matrix to one permutation per row missing the chosen pivot column.
Two rows agree once, also after inverting either permutation. This
rules out order five unconditionally by the coloring certificate below.
Only the normalized counterexample cases of Conjecture 2.15 remain:
H1 if one letter is never fixed and H2 otherwise.
-/

-- Credit: @erubboli
namespace OMA.R_arxiv_2611_17855_R2
open Matrix Finset OMA.S_arxiv_2611_17855
open scoped Classical

/-- A normalized, punctured first counterexample: each remaining
permutation fixes one letter, and one letter is never fixed. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    A.card = (n^2+8)/4 → IsIndexOneArray A →
    (∀ σ ∈ A, ∃! i, σ i = i) → (∃ i, n < 4 * (A.filter fun σ => σ i = i).card) →
    (∃ j, ∀ σ ∈ A, σ j ≠ j) → False

/-- The complementary case: all letters are fixed somewhere. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    A.card = (n^2+8)/4 → IsIndexOneArray A →
    (∀ σ ∈ A, ∃! i, σ i = i) → (∃ i, n < 4 * (A.filter fun σ => σ i = i).card) →
    (∀ j, ∃ σ ∈ A, σ j = j) → False

lemma epa_of_normalized (missing : H1) (full : H2) (n : ℕ) (hn : 3 ≤ n)
    (A : Finset (Equiv.Perm (Fin n))) (h : IsIndexOneArray A) : 4*A.card ≤ n^2 + 8 := by
  by_contra! big
  obtain ⟨σ,hσ⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq
    (show (n^2+8)/4 ≤ (A.erase σ).card by rw [card_erase_of_mem hσ]; omega)
  let g := fun τ : Equiv.Perm (Fin n) => τ.trans σ.symm
  have inj : Function.Injective g := by
    intro x y eq
    ext i : 1
    have same := congrArg (fun p : Equiv.Perm (Fin n) => p i) eq
    exact σ.symm.injective same
  let T := B.image g
  have st : T.card = (n^2+8)/4 := (card_image_of_injective _ inj).trans size
  have fixed : ∀ τ ∈ T, ∃! i, τ i = i := by
    intro τ ht
    obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,mem⟩ := mem_erase.mp (sub hρ)
    have one := card_eq_one_iff_existsUnique.mp (h ρ mem σ hσ ne)
    simpa [g,Equiv.symm_apply_eq] using one
  have idx : IsIndexOneArray T := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    simpa [g] using h a (mem_of_mem_erase (sub ha)) b (mem_of_mem_erase (sub hb))
      (fun e => ne (congrArg g e))
  have high : ∃ i, n < 4 * (T.filter fun p => p i = i).card := by
    have count : ∑ i, (T.filter fun p => p i = i).card = T.card := by
      simp_rw [Finset.card_filter]
      rw [sum_comm]
      have term (p) (hp : p ∈ T) : (∑ i, if p i = i then 1 else 0 : ℕ) = 1 := by
        rw [← Finset.card_filter, card_eq_one_iff_existsUnique]
        simpa using fixed p hp
      rw [sum_congr rfl term, sum_const, smul_eq_mul, mul_one]
    by_contra! low
    have hb := sum_le_sum (s := univ) fun i _ => low i
    rw [← mul_sum, count,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sq] at hb
    omega
  by_cases missingLetter : ∃ j, ∀ σ ∈ T, σ j ≠ j
  · exact missing n hn T st idx fixed high missingLetter
  · push Not at missingLetter
    exact full n hn T st idx fixed high missingLetter

lemma sign_of_ne {z : ℤ} (h : z = -1 ∨ z = 0 ∨ z = 1) (ne : z ≠ 0) : z = -1 ∨ z = 1 := by
  omega

lemma sign_mul {a b : ℤ} (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    a*b = -1 ∨ a*b = 1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

lemma agreement_unique {I : Type} [Fintype I] (a b : I → ℤ)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (dot : ∑ i, a i*b i = 0) (overlap : ∑ i, a i^2*b i^2 = 2)
    (e : ℤ) (he : e = -1 ∨ e = 1) : ∃! i, a i*b i = e := by
  let S := univ.filter fun i => a i*b i = e
  have key (i) : a i^2*b i^2 + e*(a i*b i) = 2*(if a i*b i = e then 1 else 0) := by
    rcases ha i with h|h|h <;> rcases hb i with k|k|k <;> rcases he with rfl|rfl <;> norm_num [h,k]
  have eq := sum_congr (s₁ := univ) rfl fun i _ => key i
  rw [sum_add_distrib,← mul_sum,← mul_sum,overlap,dot,sum_boole] at eq
  have size : S.card = 1 := by unfold S; omega
  obtain ⟨i,hi⟩ := card_eq_one.mp size
  have mem (j) : j ∈ S ↔ a j*b j = e := by simp [S]
  exact ⟨i,(mem i).mp (by simp [hi]), fun j hj => mem_singleton.mp (hi ▸ (mem j).mpr hj)⟩

lemma support_size {I : Type} [Fintype I] (a : I → ℤ)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) (m : ℕ)
    (h : ∑ i, a i * a i = (m:ℤ)) : Fintype.card {i // a i ≠ 0} = m := by
  have key (i) : a i*a i = if a i ≠ 0 then 1 else 0 := by
    rcases ha i with h|h|h <;> norm_num [h]
  simp_rw [key] at h
  rw [sum_boole] at h
  rw [Fintype.card_subtype]
  exact_mod_cast h

lemma col_norm {I : Type} [Fintype I] [DecidableEq I] (W : Matrix I I ℤ) (m : ℕ) (hm : 0 < m)
    (gram : ∀ i j, ∑ k, W i k * W j k = if i = j then (m:ℤ) else 0) (c : I) :
    ∑ k, W k c * W k c = (m:ℤ) := by
  let A : Matrix I I ℚ := fun i j => (W i j : ℚ)
  have h : A * Aᵀ = (m:ℚ) • (1 : Matrix I I ℚ) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    change (∑ k, (W i k:ℚ) * (W j k:ℚ)) = _
    by_cases e : i = j <;> simpa [e] using congrArg (Int.cast : ℤ → ℚ) (gram i j)
  have inv : A * ((m:ℚ)⁻¹ • Aᵀ) = 1 := by
    rw [Matrix.mul_smul,h,inv_smul_smul₀ (by positivity)]
  have left := mul_eq_one_comm.mp inv
  rw [Matrix.smul_mul] at left
  have dual : Aᵀ * A = (m:ℚ) • (1 : Matrix I I ℚ) := by
    rw [← left,smul_inv_smul₀ (by positivity)]
  have eq := congrArg (fun B : Matrix I I ℚ => B c c) dual
  change (Aᵀ * A) c c = _ at eq
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_pos rfl, smul_eq_mul, mul_one] at eq
  change (∑ k, (W k c:ℚ) * (W k c:ℚ)) = (m:ℚ) at eq
  exact_mod_cast eq

section Pivot
variable {I : Type} [Fintype I]

/-- At a fixed column c, the signed incidences with an exterior row t
pair each pivot row with one support column, for either prescribed sign. -/
lemma incidence (W : Matrix I I ℤ) (c t : I) (ht : W t c = 0)
    (entries : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1)
    (unique : ∀ i j, i ≠ j → ∀ e : ℤ, e = -1 ∨ e = 1 → ∃! k, W i k * W j k = e)
    (size : Fintype.card {i // W i c ≠ 0} = Fintype.card {k // W t k ≠ 0})
    (e : ℤ) (he : e = -1 ∨ e = 1) :
    ∃ a : {i // W i c ≠ 0} ≃ {k // W t k ≠ 0},
      ∀ i, W i.val c * W i.val (a i).val * W t (a i).val = e := by
  have point (i : {i // W i c ≠ 0}) : ∃ k : {k // W t k ≠ 0},
      W i.val c * W i.val k.val * W t k.val = e := by
    have it : i.val ≠ t := fun h => i.prop (by rw [h,ht])
    have s := sign_of_ne (entries _ _) i.prop
    obtain ⟨k,hk,-⟩ := unique _ _ it _ (sign_mul s he)
    have nz : W t k ≠ 0 := by
      intro z
      rw [z,mul_zero] at hk
      rcases s with h|h <;> rw [h] at hk <;> omega
    refine ⟨⟨k,nz⟩,?_⟩
    change W i.val c * W i.val k * W t k = e
    rw [mul_assoc,hk,← mul_assoc]
    rcases s with h|h <;> simp [h]
  choose f hf using point
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have neq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    let k := (f j).val
    have hi := hf i
    rw [eq] at hi
    have hj := hf j
    have si := sign_of_ne (entries _ _) i.prop
    have sj := sign_of_ne (entries _ _) j.prop
    have st := sign_of_ne (entries _ _) (f j).prop
    have agree : W i.val k * W j.val k = W i.val c * W j.val c := by
      have ei : W i.val k = W i.val c * W t k * e := by
        change W i.val c * W i.val k * W t k = e at hi
        change W t k = -1 ∨ W t k = 1 at st
        rcases si with h|h <;> rcases st with g|g <;> simp [h,g] at hi ⊢ <;> omega
      have ej : W j.val k = W j.val c * W t k * e := by
        change W j.val c * W j.val k * W t k = e at hj
        change W t k = -1 ∨ W t k = 1 at st
        rcases sj with h|h <;> rcases st with g|g <;> simp [h,g] at hj ⊢ <;> omega
      change W t k = -1 ∨ W t k = 1 at st
      rw [ei,ej]
      rcases st with h|h <;> rcases he with g|g <;> simp [h,g]
    have kc : k = c := (unique _ _ neq _ (sign_mul si sj)).unique agree rfl
    apply (f j).prop
    change W t k = 0
    rw [kc,ht]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),hf⟩

lemma calibrated {a b v e : ℤ} (ha : a = -1 ∨ a = 1) (hv : v = -1 ∨ v = 1)
    (h : a*b*v = e) : b = a*v*e := by
  rcases ha with rfl|rfl <;> rcases hv with rfl|rfl <;> simp at h ⊢ <;> omega

lemma matching_arrays (W : Matrix I I ℤ) (c : I)
    (entries : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1)
    (unique : ∀ i j, i ≠ j → ∀ e : ℤ, e = -1 ∨ e = 1 → ∃! k, W i k * W j k = e)
    (size : ∀ t, Fintype.card {i // W i c ≠ 0} = Fintype.card {k // W t k ≠ 0}) :
    ∃ F : {t // ¬W t c ≠ 0} → Equiv.Perm {i // W i c ≠ 0},
      (∀ t i, F t (F t i) ≠ i) ∧ (∀ t u, t ≠ u → ∃! i, F u (F t i) = i) ∧
      ∀ t u, t ≠ u → ∃! i, F t i = F u i := by
  let R := {i // W i c ≠ 0}
  let T := {t // ¬W t c ≠ 0}
  let S := fun t : T => {k // W t.val k ≠ 0}
  have ext (t : T) : W t.val c = 0 := not_not.mp t.prop
  have make (e : ℤ) (he : e = -1 ∨ e = 1) (t : T) :
      ∃ a : R ≃ S t, ∀ i, W i.val c * W i.val (a i).val * W t.val (a i).val = e :=
    incidence W c t.val (ext t) entries unique (size t.val) e he
  choose P hp using make 1 (by simp)
  choose Q hq using make (-1) (by simp)
  let F := fun t : T => (P t).trans (Q t).symm
  have pe (t : T) (i : R) : W i.val (P t i).val = W i.val c * W t.val (P t i).val := by
    simpa using calibrated (sign_of_ne (entries _ _) i.prop)
      (sign_of_ne (entries _ _) (P t i).prop) (hp t i)
  have qe (t : T) (i : R) : W i.val (Q t i).val = -(W i.val c * W t.val (Q t i).val) := by
    simpa using calibrated (sign_of_ne (entries _ _) i.prop)
      (sign_of_ne (entries _ _) (Q t i).prop) (hq t i)
  have mate (t : T) (i : R) : Q t (F t i) = P t i := (Q t).apply_symm_apply _
  have distinct (t : T) (i : R) : i ≠ F t i := by
    intro h
    have x := hq t i
    have y := mate t i
    rw [← h] at y
    rw [y,hp] at x
    contradiction
  have opposite (t : T) (i : R) : W i.val (P t i).val * W (F t i).val (P t i).val =
      -(W i.val c * W (F t i).val c) := by
    have b := qe t (F t i)
    rw [mate] at b
    rw [pe,b]
    rcases sign_of_ne (entries _ _) (P t i).prop with h|h <;> rw [h] <;> ring
  have noSwap (t : T) (i : R) : F t (F t i) ≠ i := by
    intro h
    have diff := distinct t i
    have edge := opposite t (F t i)
    rw [h, mul_comm (W (F t i).val _), mul_comm (W (F t i).val c)] at edge
    have s := sign_mul (sign_of_ne (entries _ _) i.prop) (sign_of_ne (entries _ _) (F t i).prop)
    have neg : -(W i.val c * W (F t i).val c) = -1 ∨ -(W i.val c * W (F t i).val c) = 1 := by omega
    have e := (unique _ _ (Subtype.val_injective.ne diff) _ neg).unique (opposite t i) edge
    exact diff ((P t).injective (Subtype.ext e))
  have inverse (t u : T) (ne : t ≠ u) : ∃! i, F u (F t i) = i := by
    have neq : t.val ≠ u.val := Subtype.val_injective.ne ne
    obtain ⟨k, diff, only⟩ := unique _ _ neq (-1) (by simp)
    have nz : W t.val k ≠ 0 := by intro h; rw [h,zero_mul] at diff; contradiction
    let i : R := (P t).symm ⟨k,nz⟩
    let j : R := F t i
    have pk : (P t i).val = k := congrArg Subtype.val ((P t).apply_symm_apply _)
    have qk : (Q t j).val = k := (congrArg Subtype.val (mate t i)).trans pk
    have changeSign (a : R) (l : S u) (e : ℤ) (he : e = -1 ∨ e = 1)
        (old : W a.val c * W a.val k * W t.val k = -e)
        (new : W a.val c * W a.val l.val * W u.val l.val = e) : l.val = k := by
      have au : a.val ≠ u.val := fun h => a.prop (by rw [h,ext])
      have x := sign_of_ne (entries _ _) a.prop
      have neg : W t.val k = -W u.val k := by
        rcases sign_of_ne (entries _ _) nz with h|h <;> rw [h] at diff ⊢ <;> omega
      rw [neg, mul_neg, neg_inj] at old
      apply (unique _ _ au _ (sign_mul x he)).unique
      · rw [← new]; rcases x with h|h <;> rw [h] <;> ring
      · rw [← old]; rcases x with h|h <;> rw [h] <;> ring
    have pk' : (P u j).val = k := changeSign j _ 1 (by simp) (by simpa [qk] using hq t j) (hp u j)
    have qk' : (Q u i).val = k := changeSign i _ (-1) (by simp) (by simpa [pk] using hp t i) (hq u i)
    refine ⟨i,(Q u).injective (by rw [mate]; exact Subtype.ext (pk'.trans qk'.symm)),?_⟩
    intro b hb
    have db := distinct t b
    have sg := sign_mul (sign_of_ne (entries _ _) b.prop) (sign_of_ne (entries _ _) (F t b).prop)
    have sg' : -(W b.val c * W (F t b).val c) = -1 ∨ -(W b.val c * W (F t b).val c) = 1 := by omega
    have pu := opposite u (F t b)
    rw [hb, mul_comm (W (F t b).val _), mul_comm (W (F t b).val c)] at pu
    have eq : (P t b).val = (P u (F t b)).val :=
      (unique _ _ (Subtype.val_injective.ne db) _ sg').unique (opposite t b) pu
    have h₁ := pe t b
    have h₂ := qe u b
    have qm := mate u (F t b)
    rw [hb] at qm
    rw [qm,← eq,← mul_neg] at h₂
    have neg : W t.val (P t b).val = -W u.val (P t b).val :=
      mul_left_cancel₀ b.prop (h₁.symm.trans h₂)
    have hk : (P t b).val = k := only _ (by
      change W t.val (P t b).val * W u.val (P t b).val = -1
      rw [neg]
      have nz' : W u.val (P t b).val ≠ 0 := by rw [eq]; exact (P u (F t b)).prop
      rcases sign_of_ne (entries _ _) nz' with h|h <;> rw [h] <;> decide)
    exact (P t).injective (Subtype.ext (hk.trans pk.symm))
  refine ⟨F,noSwap,inverse,?_⟩
  intro t u ne
  have neq : t.val ≠ u.val := Subtype.val_injective.ne ne
  obtain ⟨k, agree, only⟩ := unique _ _ neq 1 (by simp)
  have nz : W t.val k ≠ 0 := by intro h; rw [h,zero_mul] at agree; contradiction
  let i : R := (P t).symm ⟨k,nz⟩
  let j : R := F t i
  have pk : (P t i).val = k := congrArg Subtype.val ((P t).apply_symm_apply _)
  have qk : (Q t j).val = k := (congrArg Subtype.val (mate t i)).trans pk
  have changeSign (a : R) (l : S u) (e : ℤ) (he : e = -1 ∨ e = 1)
      (old : W a.val c * W a.val k * W t.val k = e)
      (new : W a.val c * W a.val l.val * W u.val l.val = e) : l.val = k := by
    have au : a.val ≠ u.val := fun h => a.prop (by rw [h,ext])
    have x := sign_of_ne (entries _ _) a.prop
    have same : W t.val k = W u.val k := by
      rcases sign_of_ne (entries _ _) nz with h|h <;> rw [h] at agree ⊢ <;> omega
    rw [same] at old
    apply (unique _ _ au _ (sign_mul x he)).unique
    · rw [← new]; rcases x with h|h <;> rw [h] <;> ring
    · rw [← old]; rcases x with h|h <;> rw [h] <;> ring
  have pk' : (P u i).val = k := changeSign i _ 1 (by simp) (by simpa [pk] using hp t i) (hp u i)
  have qk' : (Q u j).val = k := changeSign j _ (-1) (by simp) (by simpa [qk] using hq t j) (hq u j)
  refine ⟨i,(Q u).injective (by rw [mate u i]; exact Subtype.ext (qk'.trans pk'.symm)),?_⟩
  intro b hb
  have db := distinct t b
  have sg := sign_mul (sign_of_ne (entries _ _) b.prop) (sign_of_ne (entries _ _) (F t b).prop)
  have sg' : -(W b.val c * W (F t b).val c) = -1 ∨ -(W b.val c * W (F t b).val c) = 1 := by omega
  have pu := opposite u b
  rw [← hb] at pu
  have eq : (P t b).val = (P u b).val :=
    (unique _ _ (Subtype.val_injective.ne db) _ sg').unique (opposite t b) pu
  have h₁ := pe t b
  have h₂ := pe u b
  rw [← eq] at h₂
  have same : W t.val (P t b).val = W u.val (P t b).val :=
    mul_left_cancel₀ b.prop (h₁.symm.trans h₂)
  have hk : (P t b).val = k := only _ (by
    change W t.val (P t b).val * W u.val (P t b).val = 1
    rw [← same]
    rcases sign_of_ne (entries _ _) (P t b).prop with h|h <;> rw [h] <;> decide)
  exact (P t).injective (Subtype.ext (hk.trans pk.symm))
end Pivot


/- A nine-color certificate for the six-letter permutations with no
fixed points or two-cycles. The kernel checks coverage by enumeration
and rules out a compatible pair inside each color. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma coloring : ∃ C : List (List (List ℕ)), C.length = 9 ∧
    (∀ p ∈ ([0,1,2,3,4,5] : List ℕ).permutations',
      (∀ i ∈ List.range 6, p.getD (p.getD i 0) 0 ≠ i) → ∃ A ∈ C, p ∈ A) ∧
    ∀ A ∈ C, ∀ p ∈ A, ∀ q ∈ A,
      ((List.range 6).filter (fun i => p.getD i 0 == q.getD i 0)).length = 1 →
      ((List.range 6).filter (fun i => q.getD (p.getD i 0) 0 == i)).length ≠ 1 := by
  let C : List (List (List ℕ)) := [
    [
      [4,3,1,2,5,0],[5,2,3,1,0,4],[2,3,1,4,5,0],[5,2,0,1,3,4],
      [3,4,1,5,2,0],[5,2,4,0,1,3],[1,5,3,4,0,2],[4,0,5,2,3,1],
      [2,4,3,1,5,0],[5,3,0,2,1,4],[2,3,4,0,5,1],[3,5,0,1,2,4],
      [2,4,1,0,5,3],[3,2,0,5,1,4],[2,4,3,5,0,1],[4,5,0,2,1,3],
      [3,2,4,1,5,0],[5,3,1,0,2,4] ],
    [
      [1,3,5,0,2,4],[3,0,4,1,5,2],[2,5,1,4,0,3],[4,2,0,5,3,1],
      [2,3,5,0,1,4],[3,4,0,1,5,2],[2,3,5,4,0,1],[4,5,0,1,3,2],
      [2,4,5,0,3,1],[3,5,0,4,1,2],[3,5,1,4,0,2],[4,2,5,0,3,1],
      [2,5,1,0,3,4],[3,2,0,4,5,1],[1,5,0,4,2,3],[2,0,4,5,3,1],
      [1,4,5,0,2,3],[3,0,4,5,1,2],[1,4,3,5,2,0],[5,0,4,2,1,3] ],
    [
      [1,2,0,4,5,3],[2,0,1,5,3,4],[2,4,5,1,3,0],[5,3,0,4,1,2],
      [4,5,3,1,2,0],[5,3,4,2,0,1],[1,3,4,0,5,2],[3,0,5,1,2,4],
      [3,2,5,4,1,0],[5,4,1,0,3,2],[3,4,5,1,2,0],[5,3,4,0,1,2],
      [2,5,3,1,0,4],[4,3,0,2,5,1],[2,4,1,5,3,0],[5,2,0,4,1,3],
      [1,5,4,2,0,3],[4,0,3,5,2,1] ],
    [
      [2,4,3,0,5,1],[3,5,0,2,1,4],[3,5,1,2,0,4],[4,2,3,0,5,1],
      [1,3,4,5,0,2],[4,0,5,1,2,3],[4,2,3,1,5,0],[5,3,1,2,0,4],
      [1,3,0,5,2,4],[2,0,4,1,5,3],[1,2,4,0,5,3],[3,0,1,5,2,4],
      [1,2,4,5,3,0],[5,0,1,4,2,3],[4,5,1,2,3,0],[5,2,3,4,0,1],
      [4,2,5,1,3,0],[5,3,1,4,0,2] ],
    [
      [3,2,5,4,0,1],[4,5,1,0,3,2],[1,4,0,2,5,3],[2,0,3,5,1,4],
      [1,4,5,2,0,3],[4,0,3,5,1,2],[2,5,3,0,1,4],[3,4,0,2,5,1],
      [1,2,5,4,0,3],[4,0,1,5,3,2],[2,5,4,1,3,0],[5,3,0,4,2,1],
      [2,3,4,5,1,0],[5,4,0,1,2,3],[1,2,3,5,0,4],[4,0,1,2,5,3],
      [1,3,5,4,2,0],[5,0,4,1,3,2] ],
    [
      [1,4,3,5,0,2],[4,0,5,2,1,3],[2,3,4,5,0,1],[4,5,0,1,2,3],
      [3,4,1,5,0,2],[4,2,5,0,1,3],[3,5,1,4,2,0],[5,2,4,0,3,1],
      [2,3,5,4,1,0],[5,4,0,1,3,2],[1,4,3,0,5,2],[3,0,5,2,1,4],
      [1,2,3,4,5,0],[5,0,1,2,3,4],[2,3,1,5,0,4],[4,2,0,1,5,3] ],
    [
      [2,5,4,1,0,3],[4,3,0,5,2,1],[2,5,3,4,1,0],[5,4,0,2,3,1],
      [1,4,5,2,3,0],[5,0,3,4,1,2],[1,5,4,2,3,0],[5,0,3,4,2,1],
      [4,3,5,2,1,0],[5,4,3,1,0,2],[2,5,4,0,1,3],[3,4,0,5,2,1],
      [1,4,0,5,3,2],[2,0,5,4,1,3],[1,2,5,0,3,4],[3,0,1,4,5,2],
      [3,4,1,2,5,0],[5,2,3,0,1,4] ],
    [
      [1,5,3,4,2,0],[5,0,4,2,3,1],[1,5,4,0,3,2],[3,0,5,4,2,1],
      [1,3,4,2,5,0],[5,0,3,1,2,4],[3,2,5,1,0,4],[4,3,1,0,5,2],
      [4,3,1,5,2,0],[5,2,4,1,0,3],[3,2,4,5,0,1],[4,5,1,0,2,3],
      [1,3,0,4,5,2],[2,0,5,1,3,4],[3,4,5,2,0,1],[4,5,3,0,1,2] ],
    [
      [3,2,4,5,1,0],[5,4,1,0,2,3],[1,2,0,5,3,4],[2,0,1,4,5,3],
      [4,2,3,5,1,0],[5,4,1,2,0,3],[1,5,3,0,2,4],[3,0,4,2,5,1],
      [2,4,5,1,0,3],[4,3,0,5,1,2],[1,3,5,2,0,4],[4,0,3,1,5,2],
      [1,5,0,2,3,4],[2,0,3,4,5,1],[3,5,4,2,1,0],[5,4,3,0,2,1],
      [3,5,4,1,0,2],[4,3,5,0,2,1] ]]
  let valid (p : List ℕ) := (List.range 6).all (fun i => p.getD (p.getD i 0) 0 != i)
  let conflict (p q : List ℕ) :=
    (((List.range 6).filter (fun i => p.getD i 0 == q.getD i 0)).length == 1) &&
    (((List.range 6).filter (fun i => q.getD (p.getD i 0) 0 == i)).length == 1)
  have cover : ([0,1,2,3,4,5] : List ℕ).permutations'.all
      (fun p => !valid p || C.any (fun A => A.contains p)) = true := by
    unfold C valid
    decide +kernel
  have proper : C.all (fun A => A.all fun p => A.all fun q => !conflict p q) = true := by
    unfold C conflict
    decide +kernel
  refine ⟨C,rfl,?_,?_⟩
  · intro p hp ok
    have h := List.all_eq_true.mp cover p hp
    have hv : valid p = true := List.all_eq_true.mpr fun i hi => by simpa using ok i hi
    simpa [hv] using h
  · intro A hA p hp q hq e
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp proper A hA) p hp) q hq
    unfold conflict at h
    rw [e] at h
    simpa using h


lemma plane_family (s : ℕ) (plane : HasAntipodalPlane s) :
    ∃ f : Fin (antipodalPairCount s - (s+1)) → Equiv.Perm (Fin (s+1)),
      (∀ t i, f t (f t i) ≠ i) ∧ (∀ t u, t ≠ u → ∃! i, f u (f t i) = i) ∧
      ∀ t u, t ≠ u → ∃! i, f t i = f u i := by
  let I := Fin (antipodalPairCount s)
  obtain ⟨W,entries,gram,overlap⟩ := plane
  have hgram (i j : I) : ∑ k, W i k * W j k = if i = j then ((s+1:ℕ):ℤ) else 0 := by
    simpa using gram i j
  have uniq (i j : I) (ne : i ≠ j) (e : ℤ) (he : e = -1 ∨ e = 1) :
      ∃! k, W i k * W j k = e :=
    agreement_unique _ _ (entries i) (entries j) (by simpa [ne] using gram i j)
      (by simpa [ne] using overlap i j) e he
  let c : I := ⟨0, by unfold antipodalPairCount; omega⟩
  let R := {i : I // W i c ≠ 0}
  let T := {i : I // ¬W i c ≠ 0}
  have cardR : Fintype.card R = s+1 := support_size _ (fun i => entries i c) _
    (col_norm W (s+1) (by omega) hgram c)
  have cardT : Fintype.card T = antipodalPairCount s - (s+1) := by
    unfold T
    rw [Fintype.card_subtype_compl]
    change Fintype.card (Fin _) - Fintype.card R = _
    rw [Fintype.card_fin,cardR]
  have rows (t : I) : Fintype.card R = Fintype.card {k // W t k ≠ 0} := by
    rw [cardR]
    exact (support_size _ (entries t) _ (by simpa using hgram t t : ∑ k, W t k*W t k = ((s+1:ℕ):ℤ))).symm
  obtain ⟨F,noSwap,inverse,once⟩ := matching_arrays W c entries uniq rows
  let e := Fintype.equivFinOfCardEq cardR
  let f := fun t : T => e.permCongr (F t)
  let h := Fintype.equivFinOfCardEq cardT
  refine ⟨fun t => f (h.symm t), ?_, ?_, ?_⟩
  · intro t a
    simp only [f,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    intro bad
    exact noSwap (h.symm t) (e.symm a) (e.eq_symm_apply.mpr bad)
  · intro t u ne
    obtain ⟨i,hi,only⟩ := inverse _ _ (h.symm.injective.ne ne)
    refine ⟨e i,?_,?_⟩
    · simp only [f,Equiv.permCongr_apply,Equiv.symm_apply_apply,hi]
    · intro a ha
      simp only [f,Equiv.permCongr_apply,Equiv.symm_apply_apply] at ha
      exact e.symm_apply_eq.mp (only _ (e.eq_symm_apply.mpr ha))
  · intro t u ne
    obtain ⟨i,hi,only⟩ := once _ _ (h.symm.injective.ne ne)
    refine ⟨e i,?_,?_⟩
    · simp only [f,Equiv.permCongr_apply,Equiv.symm_apply_apply,hi]
    · intro a ha
      simp only [f,Equiv.permCongr_apply,e.injective.eq_iff] at ha
      exact e.symm_apply_eq.mp (only _ ha)

lemma array_bound (epa : ∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    IsIndexOneArray A → 4 * A.card ≤ n^2 + 8) (s : ℕ) (hs : 2 ≤ s) (plane : HasAntipodalPlane s) :
    4 * (antipodalPairCount s - (s+1)) ≤ (s+1)^2 + 8 := by
  obtain ⟨f,-,-,once⟩ := plane_family s plane
  have one (t u : Fin (antipodalPairCount s - (s+1))) (ne : t ≠ u) :
      (univ.filter fun i => f t i = f u i).card = 1 := by
    rw [Finset.card_eq_one_iff_existsUnique]
    simpa using once t u ne
  have inj : Function.Injective f := by
    intro t u h
    by_contra ne
    have cnt := one t u ne
    simp [h] at cnt
    omega
  have idx : IsIndexOneArray (univ.image f) := by
    intro σ hσ τ hτ neq
    obtain ⟨t,-,rfl⟩ := mem_image.mp hσ
    obtain ⟨u,-,rfl⟩ := mem_image.mp hτ
    exact one t u (fun h => neq (congrArg f h))
  have h := epa (s+1) (by omega) _ idx
  rwa [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at h

lemma count_six (p : ℕ → Bool) (one : ∃! i : Fin 6, p i.val = true) :
    ((List.range 6).filter p).length = 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),card_eq_one_iff_existsUnique]
  obtain ⟨i,hi,only⟩ := one
  refine ⟨i.val,by simp [hi],?_⟩
  intro j hj
  obtain ⟨lt,hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
  exact congrArg Fin.val (only ⟨j,List.mem_range.mp lt⟩ hp)

/-- The six-letter certificate precludes the ten rows missing a pivot in
an order-five plane. Both orientation tests are needed for this argument. -/
lemma no_five : ¬ HasAntipodalPlane 5 := by
  intro plane
  obtain ⟨f,short,inv,once⟩ := plane_family 5 plane
  change Fin 10 → Equiv.Perm (Fin 6) at f
  let code (i : Fin 10) := List.ofFn (fun j : Fin 6 => (f i j).val)
  have read (i : Fin 10) (j : Fin 6) : (code i).getD j.val 0 = (f i j).val := by
    rw [List.getD_eq_getElem _ _ (by simp [code])]
    exact List.getElem_ofFn _
  obtain ⟨C,len,cover,proper⟩ := coloring
  have color (i : Fin 10) : ∃ j : Fin C.length, code i ∈ C.get j := by
    have perm : code i ∈ ([0,1,2,3,4,5] : List ℕ).permutations' := by
      change code i ∈ (List.range 6).permutations'
      rw [List.mem_permutations']
      apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
      · intro a
        rw [List.mem_range, List.mem_ofFn]
        constructor
        · rintro ⟨j,rfl⟩; exact (f i j).isLt
        · intro lt
          exact ⟨(f i).symm ⟨a,lt⟩,by simp⟩
      · exact List.nodup_ofFn.mpr (Fin.val_injective.comp (f i).injective)
    have ok (a : ℕ) (ha : a ∈ List.range 6) : (code i).getD ((code i).getD a 0) 0 ≠ a := by
      let j : Fin 6 := ⟨a,List.mem_range.mp ha⟩
      rw [read i j, read]
      exact fun e => short i j (Fin.ext e)
    obtain ⟨A,hA,hi⟩ := cover _ perm ok
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hA
    exact ⟨j,hi⟩
  choose k hk using color
  have inj : Function.Injective k := by
    intro i j eq
    by_contra ne
    have dif (a : Fin 6) : ((code i).getD a.val 0 == (code j).getD a.val 0) = true ↔
        f i a = f j a := by rw [read,read,beq_iff_eq]; exact Fin.ext_iff.symm
    have opp (a : Fin 6) : ((code j).getD ((code i).getD a.val 0) 0 == a.val) = true ↔
        f j (f i a) = a := by rw [read,read,beq_iff_eq]; exact Fin.ext_iff.symm
    apply proper _ (List.get_mem C (k j)) _ (eq ▸ hk i) _ (hk j)
    · apply count_six
      simpa only [dif] using once i j ne
    · apply count_six
      simpa only [opp] using inv i j ne
  have size := Fintype.card_le_of_injective k inj
  rw [Fintype.card_fin,Fintype.card_fin,len] at size
  omega

-- Arithmetic for the pair count and idea for the determinant obstruction:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5228c489d1f654b9c7e4b35c732f086b501cd778/proofs/arxiv-2611.17855.R1.H1.R1.H1.lean#L17-L122 (via LTS Wiki)
-- Credit: @i-kacba
private lemma twice_count (s : ℕ) : 2 * antipodalPairCount s = s ^ 2 + s + 2 := by
  have hm : (s ^ 2 + s + 2) % 2 = 0 := by
    have hs : s ≡ s % 2 [MOD 2] := by simp [Nat.ModEq]
    have hmod := ((hs.pow 2).add hs).add (Nat.ModEq.refl 2)
    change (s ^ 2 + s + 2) % 2 = ((s % 2) ^ 2 + s % 2 + 2) % 2 at hmod
    rw [hmod]
    have hlt := Nat.mod_lt s (by decide : 0 < 2)
    interval_cases (s % 2) <;> decide
  unfold antipodalPairCount
  have h := Nat.mod_add_div (s ^ 2 + s + 2) 2
  omega

/-- In order four the signed Gram determinant would make 5^11 a
square, already impossible modulo three. -/
lemma no_four : ¬ HasAntipodalPlane 4 := by
  rintro ⟨W,-,gram,-⟩
  have h : W * Wᵀ = (5 : ℤ) • (1 : Matrix (Fin (antipodalPairCount 4)) (Fin (antipodalPairCount 4)) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases e : i = j <;> simpa [e] using gram i j
  have d : W.det ^ 2 = (5 : ℤ)^11 := by
    have eq := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin, mul_one] at eq
    exact (sq W.det).trans eq
  have bad : ∀ a : ZMod 3, a^2 ≠ 5^11 := by decide +kernel
  apply bad (W.det : ZMod 3)
  rw [← Int.cast_pow, d, Int.cast_pow]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5228c489d1f654b9c7e4b35c732f086b501cd778/reductions/arxiv-2611.17855.R1.lean#L23-L45 (via LTS Wiki)
lemma plane2 : HasAntipodalPlane 2 := by
  show ∃ W : Matrix (Fin 4) (Fin 4) ℤ, (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    (∀ i j, (∑ k, W i k * W j k) = if i = j then ((2 : ℕ) : ℤ) + 1 else 0) ∧
    (∀ i j, (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = if i = j then ((2 : ℕ) : ℤ) + 1 else 2)
  refine ⟨!![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]

lemma plane3 : HasAntipodalPlane 3 := by
  show ∃ W : Matrix (Fin 7) (Fin 7) ℤ, (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    (∀ i j, (∑ k, W i k * W j k) = if i = j then ((3 : ℕ) : ℤ) + 1 else 0) ∧
    (∀ i j, (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = if i = j then ((3 : ℕ) : ℤ) + 1 else 2)
  refine ⟨!![0, 0, 0, 1, 1, 1, 1; 0, 1, 1, 0, 0, 1, -1; 0, 1, -1, 1, -1, 0, 0;
    1, 0, 1, 0, -1, 0, 1; 1, 0, -1, -1, 0, 1, 0; 1, 1, 0, 0, 1, -1, 0;
    1, -1, 0, 1, 0, 0, -1], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_17855.main := by
  intro missing full
  have epa := epa_of_normalized missing full
  refine ⟨fun s hs => ⟨?_, ?_⟩, epa⟩
  · intro plane
    by_contra! bad
    have h4 : 4 ≤ s := by omega
    have bound := array_bound epa s hs plane
    have twice := twice_count s
    have ge : s+1 ≤ antipodalPairCount s := by nlinarith
    have limit : s ≤ 5 := by
      rw [Nat.mul_sub] at bound
      have hsum := Nat.le_add_of_sub_le bound
      nlinarith
    rcases (show s = 4 ∨ s = 5 by omega) with rfl|rfl
    · exact no_four plane
    · exact no_five plane
  · rintro (rfl|rfl)
    · exact plane2
    · exact plane3

end OMA.R_arxiv_2611_17855_R2
