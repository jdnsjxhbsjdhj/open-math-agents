import OMAStatements.S_mo_229639
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Connected.PathConnected

open scoped BigOperators Classical
open OMA.S_mo_229639

namespace OMA.Mo229639Proof

/-! ## Section 1: General piecewise spherical complex geometry -/

noncomputable def gramForm {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, x u * y v * Real.cos (K.len u v)

lemma cellDist_eq_arccos {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) :
    cellDist K x y = Real.arccos (gramForm K x y) := rfl

lemma mem_cell_iff {V : Type*} [Fintype V] (K : SphComplex V) (σ : Finset V) (x : V → ℝ) :
    x ∈ Cell K σ ↔
      (∀ v : V, 0 ≤ x v) ∧ (∀ v : V, v ∉ σ → x v = 0) ∧ gramForm K x x = 1 := Iff.rfl

lemma cell_norm {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V} {x : V → ℝ}
    (hx : x ∈ Cell K σ) : gramForm K x x = 1 := hx.2.2

lemma periodic_int {α : Type*} {f : ℝ → α} {L : ℝ} (h : ∀ r : ℝ, f (r + L) = f r)
    (n : ℤ) (r : ℝ) : f (r + n * L) = f r := by
  induction n generalizing r with
  | zero => simp
  | succ m ih =>
    have heq : r + (((m : ℤ) + 1 : ℤ) : ℝ) * L = (r + ((m : ℤ) : ℝ) * L) + L := by push_cast; ring
    rw [heq, h, ih]
  | pred m ih =>
    have hm := ih (r - L)
    have heq : (r - L) + ((-(m : ℤ) : ℤ) : ℝ) * L = r + ((-(m : ℤ) - 1 : ℤ) : ℝ) * L := by
      push_cast; ring
    rw [heq] at hm
    rw [hm, ← h (r - L), sub_add_cancel]

lemma sum_coe_singleton {α : Type*} [DecidableEq α] (a : α) (f : ({a} : Finset α) → ℝ) :
    ∑ x : ({a} : Finset α), f x = f ⟨a, Finset.mem_singleton_self a⟩ := by
  rw [Finset.univ_eq_attach, Finset.sum_eq_single ⟨a, Finset.mem_singleton_self a⟩]
  · intro b _ hb; exfalso; apply hb; ext; exact Finset.mem_singleton.mp b.2
  · intro h; exact absurd (Finset.mem_attach _ _) h

lemma sum_coe_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : ({a, b} : Finset α) → ℝ) :
    ∑ x : ({a, b} : Finset α), f x = f ⟨a, by simp⟩ + f ⟨b, by simp⟩ := by
  have hne : (⟨a, by simp⟩ : ({a, b} : Finset α)) ≠ ⟨b, by simp⟩ := fun h =>
    hab (congr_arg Subtype.val h)
  have huniv : (Finset.univ : Finset ({a, b} : Finset α)) = {⟨a, by simp⟩, ⟨b, by simp⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff]
    simpa using hx
  rw [huniv, Finset.sum_pair hne]

lemma sum_coe_triple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : ({a, b, c} : Finset α) → ℝ) :
    ∑ x : ({a, b, c} : Finset α), f x = f ⟨a, by simp⟩ + f ⟨b, by simp⟩ + f ⟨c, by simp⟩ := by
  have h01 : (⟨a, by simp⟩ : ({a, b, c} : Finset α)) ≠ ⟨b, by simp⟩ := fun h =>
    hab (congr_arg Subtype.val h)
  have h02 : (⟨a, by simp⟩ : ({a, b, c} : Finset α)) ≠ ⟨c, by simp⟩ := fun h =>
    hac (congr_arg Subtype.val h)
  have h12 : (⟨b, by simp⟩ : ({a, b, c} : Finset α)) ≠ ⟨c, by simp⟩ := fun h =>
    hbc (congr_arg Subtype.val h)
  have huniv : (Finset.univ : Finset ({a, b, c} : Finset α)) =
      {⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa using hx
  rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]

lemma fin_sum_sub {α : Type*} (ψ : α → ℝ) :
    ∀ (n : ℕ) (q : Fin (n + 1) → α),
      ψ (q (Fin.last n)) - ψ (q 0) = ∑ j : Fin n, (ψ (q j.succ) - ψ (q j.castSucc))
  | 0, _ => by simp
  | n + 1, q => by
    rw [Fin.sum_univ_castSucc,
      show (∑ j : Fin n, (ψ (q j.castSucc.succ) - ψ (q j.castSucc.castSucc))) =
        ψ (q (Fin.last n).castSucc) - ψ (q 0) from by
        simpa [Fin.castSucc_zero] using (fin_sum_sub ψ n (fun i => q i.castSucc)).symm]
    simp

lemma gramForm_symm {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v : V, K.len u v = K.len v u) (x y : V → ℝ) :
    gramForm K x y = gramForm K y x := by
  unfold gramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hsym v u]
  ring

lemma cellDist_symm {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v : V, K.len u v = K.len v u) (x y : V → ℝ) :
    cellDist K x y = cellDist K y x := by
  simp only [cellDist_eq_arccos, gramForm_symm hsym]

lemma gramForm_add_left {V : Type*} [Fintype V] (K : SphComplex V) (x₁ x₂ y : V → ℝ) :
    gramForm K (x₁ + x₂) y = gramForm K x₁ y + gramForm K x₂ y := by
  simp only [gramForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma gramForm_add_right {V : Type*} [Fintype V] (K : SphComplex V) (x y₁ y₂ : V → ℝ) :
    gramForm K x (y₁ + y₂) = gramForm K x y₁ + gramForm K x y₂ := by
  unfold gramForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.add_apply]
  ring

lemma gramForm_smul_left {V : Type*} [Fintype V] (K : SphComplex V) (c : ℝ) (x y : V → ℝ) :
    gramForm K (c • x) y = c * gramForm K x y := by
  unfold gramForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma gramForm_smul_right {V : Type*} [Fintype V] (K : SphComplex V) (c : ℝ) (x y : V → ℝ) :
    gramForm K x (c • y) = c * gramForm K x y := by
  unfold gramForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma gramForm_sub_left {V : Type*} [Fintype V] (K : SphComplex V) (x₁ x₂ y : V → ℝ) :
    gramForm K (x₁ - x₂) y = gramForm K x₁ y - gramForm K x₂ y := by
  rw [sub_eq_add_neg, show -x₂ = (-1 : ℝ) • x₂ from by ext; simp,
    gramForm_add_left, gramForm_smul_left]
  ring

lemma gramForm_sub_right {V : Type*} [Fintype V] (K : SphComplex V) (x y₁ y₂ : V → ℝ) :
    gramForm K x (y₁ - y₂) = gramForm K x y₁ - gramForm K x y₂ := by
  rw [sub_eq_add_neg, show -y₂ = (-1 : ℝ) • y₂ from by ext; simp,
    gramForm_add_right, gramForm_smul_right]
  ring

lemma gramForm_eq_dotProduct {V : Type*} [Fintype V] (K : SphComplex V) (σ : Finset V)
    {x y : V → ℝ} (hx : ∀ v, v ∉ σ → x v = 0) (hy : ∀ v, v ∉ σ → y v = 0) :
    gramForm K x y =
      dotProduct (fun u : σ => x u.1) ((gramMatrix K σ).mulVec (fun v : σ => y v.1)) := by
  unfold gramForm dotProduct Matrix.mulVec gramMatrix
  have h1 : ∀ u : V, (∑ v : V, x u * y v * Real.cos (K.len u v)) =
      ∑ v ∈ σ, x u * y v * Real.cos (K.len u v) := fun u => by
    refine (Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => ?_).symm
    simp [hy v hv]
  simp_rw [h1]
  have h2 : (∑ u : V, ∑ v ∈ σ, x u * y v * Real.cos (K.len u v)) =
      ∑ u ∈ σ, ∑ v ∈ σ, x u * y v * Real.cos (K.len u v) := by
    refine (Finset.sum_subset (Finset.subset_univ σ) fun u _ hu => ?_).symm
    simp [hx u hu]
  rw [h2, ← Finset.sum_coe_sort σ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort σ]
  unfold dotProduct; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

lemma gramForm_self_nonneg {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hpd : (gramMatrix K σ).PosDef) {x : V → ℝ} (hx : ∀ v, v ∉ σ → x v = 0) :
    0 ≤ gramForm K x x := by
  rw [gramForm_eq_dotProduct K σ hx hx]
  exact hpd.posSemidef.dotProduct_mulVec_nonneg (fun u : σ => x u.1)

lemma gramForm_self_pos {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hpd : (gramMatrix K σ).PosDef) {x : V → ℝ} (hx : ∀ v, v ∉ σ → x v = 0) (hne : x ≠ 0) :
    0 < gramForm K x x := by
  rw [gramForm_eq_dotProduct K σ hx hx]
  have hne' : (fun u : σ => x u.1) ≠ 0 := by
    intro h0
    apply hne
    ext v
    by_cases hv : v ∈ σ
    · exact congr_fun h0 ⟨v, hv⟩
    · exact hx v hv
  exact hpd.dotProduct_mulVec_pos hne'

lemma gramForm_self_eq_zero {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hpd : (gramMatrix K σ).PosDef) {x : V → ℝ} (hx : ∀ v, v ∉ σ → x v = 0) :
    gramForm K x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_gt (gramForm_self_pos hpd hx hne)) h
  · rintro rfl
    simp [gramForm]

lemma gramForm_sq_le {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : ∀ v, v ∉ σ → x v = 0) (hy : ∀ v, v ∉ σ → y v = 0) :
    gramForm K x y ^ 2 ≤ gramForm K x x * gramForm K y y := by
  by_cases hy0 : y = 0
  · subst hy0; simp [gramForm]
  · have hyy : 0 < gramForm K y y := gramForm_self_pos hpd hy hy0
    set t : ℝ := gramForm K x y / gramForm K y y
    have hsupp : ∀ v, v ∉ σ → (x - t • y) v = 0 := fun v hv => by simp [hx v hv, hy v hv]
    have hnn := gramForm_self_nonneg hpd hsupp
    rw [gramForm_sub_left, gramForm_sub_right, gramForm_sub_right,
      gramForm_smul_left, gramForm_smul_right, gramForm_smul_left, gramForm_smul_right,
      gramForm_symm hsym y x] at hnn
    have hmul : 0 ≤ (gramForm K x x - 2 * t * gramForm K x y + t ^ 2 * gramForm K y y) *
        gramForm K y y := mul_nonneg (by linarith) hyy.le
    have hident : (gramForm K x x - 2 * t * gramForm K x y + t ^ 2 * gramForm K y y) *
        gramForm K y y = gramForm K x x * gramForm K y y - gramForm K x y ^ 2 := by
      simp only [t]
      field_simp [hyy.ne']
      ring
    linarith

lemma abs_gramForm_le_one {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    |gramForm K x y| ≤ 1 := by
  have h := gramForm_sq_le hsym hpd hx.2.1 hy.2.1
  rw [cell_norm hx, cell_norm hy, mul_one] at h
  exact (abs_le_of_sq_le_sq' (by simpa using h) zero_le_one).2

lemma cellDist_nonneg {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) :
    0 ≤ cellDist K x y := Real.arccos_nonneg _

lemma cellDist_le_pi {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) :
    cellDist K x y ≤ Real.pi := Real.arccos_le_pi _

lemma cos_cellDist {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    Real.cos (cellDist K x y) = gramForm K x y := by
  have h := abs_le.mp (abs_gramForm_le_one hsym hpd hx hy)
  exact Real.cos_arccos h.1 h.2

lemma cellDist_self {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V} {x : V → ℝ}
    (hx : x ∈ Cell K σ) : cellDist K x x = 0 := by
  rw [cellDist_eq_arccos, cell_norm hx, Real.arccos_one]

lemma cellDist_eq_zero_iff {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    cellDist K x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hc : gramForm K x y = 1 := by
      rw [← cos_cellDist hsym hpd hx hy, h, Real.cos_zero]
    have hsupp : ∀ v, v ∉ σ → (x - y) v = 0 := fun v hv => by simp [hx.2.1 v hv, hy.2.1 v hv]
    have h0 : gramForm K (x - y) (x - y) = 0 := by
      rw [gramForm_sub_left, gramForm_sub_right, gramForm_sub_right,
        gramForm_symm hsym y x, cell_norm hx, cell_norm hy, hc]
      ring
    exact sub_eq_zero.mp ((gramForm_self_eq_zero hpd hsupp).mp h0)
  · rintro rfl
    exact cellDist_self hx

lemma cellDist_triangle {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y z : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) (hz : z ∈ Cell K σ) :
    cellDist K x z ≤ cellDist K x y + cellDist K y z := by
  set a := cellDist K x y
  set b := cellDist K y z
  by_cases hab : Real.pi ≤ a + b
  · exact (cellDist_le_pi K x z).trans hab
  · push Not at hab
    have ha0 : 0 ≤ a := cellDist_nonneg K x y
    have hb0 : 0 ≤ b := cellDist_nonneg K y z
    have hca : Real.cos a = gramForm K x y := cos_cellDist hsym hpd hx hy
    have hcb : Real.cos b = gramForm K y z := cos_cellDist hsym hpd hy hz
    have hcz : Real.cos (cellDist K x z) = gramForm K x z := cos_cellDist hsym hpd hx hz
    have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
    have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
    set x' := x - Real.cos a • y
    set z' := z - Real.cos b • y
    have hsx : ∀ v, v ∉ σ → x' v = 0 := fun v hv => by simp [x', hx.2.1 v hv, hy.2.1 v hv]
    have hsz : ∀ v, v ∉ σ → z' v = 0 := fun v hv => by simp [z', hz.2.1 v hv, hy.2.1 v hv]
    have hxx : gramForm K x' x' = Real.sin a ^ 2 := by
      simp only [x', gramForm_sub_left, gramForm_sub_right, gramForm_smul_left,
        gramForm_smul_right, gramForm_symm hsym y x, cell_norm hx, cell_norm hy, ← hca]
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hzz : gramForm K z' z' = Real.sin b ^ 2 := by
      simp only [z', gramForm_sub_left, gramForm_sub_right, gramForm_smul_left,
        gramForm_smul_right, gramForm_symm hsym z y, cell_norm hz, cell_norm hy, ← hcb]
      nlinarith [Real.sin_sq_add_cos_sq b]
    have hxz : gramForm K x' z' = gramForm K x z - Real.cos a * Real.cos b := by
      simp only [x', z', gramForm_sub_left, gramForm_sub_right, gramForm_smul_left,
        gramForm_smul_right, cell_norm hy]
      rw [← hca, ← hcb]; ring
    have hcs := gramForm_sq_le hsym hpd hsx hsz
    rw [hxx, hzz, hxz] at hcs
    have hle : Real.cos a * Real.cos b - gramForm K x z ≤ Real.sin a * Real.sin b := by
      nlinarith [mul_nonneg hsa hsb]
    have hcos : Real.cos (a + b) ≤ Real.cos (cellDist K x z) := by
      rw [Real.cos_add, hcz]; linarith
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hcos
      (Real.strictAntiOn_cos ⟨by linarith, hab.le⟩ ⟨cellDist_nonneg K x z,
          cellDist_le_pi K x z⟩ hlt)

lemma cell_subset_of_subset {V : Type*} [Fintype V] (K : SphComplex V) {σ τ : Finset V}
    (h : σ ⊆ τ) : Cell K σ ⊆ Cell K τ :=
  fun _ hx => ⟨hx.1, fun v hv => hx.2.1 v (fun hs => hv (h hs)), hx.2.2⟩

lemma isClosed_cell {V : Type*} [Fintype V] (K : SphComplex V) (σ : Finset V) :
    IsClosed (Cell K σ) := by
  have h1 : IsClosed {x : V → ℝ | ∀ v : V, 0 ≤ x v} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {x : V → ℝ | ∀ v : V, v ∉ σ → x v = 0} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const
  have hcont : Continuous (fun x : V → ℝ => gramForm K x x) :=
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      ((continuous_apply u).mul (continuous_apply v)).mul continuous_const
  exact h1.inter (h2.inter (isClosed_eq hcont continuous_const))

lemma continuous_gramForm {V : Type*} [Fintype V] (K : SphComplex V) :
    Continuous (fun p : (V → ℝ) × (V → ℝ) => gramForm K p.1 p.2) :=
  continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    (((continuous_apply u).comp continuous_fst).mul
      ((continuous_apply v).comp continuous_snd)).mul continuous_const

lemma continuous_cellDist_left {V : Type*} [Fintype V] (K : SphComplex V) (y : V → ℝ) :
    Continuous (fun x : V → ℝ => cellDist K x y) :=
  Real.continuous_arccos.comp (continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun _ _ =>
      ((continuous_apply u).mul continuous_const).mul continuous_const)

lemma continuous_cellDist_right {V : Type*} [Fintype V] (K : SphComplex V) (x : V → ℝ) :
    Continuous (fun y : V → ℝ => cellDist K x y) :=
  Real.continuous_arccos.comp (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun v _ =>
      (continuous_const.mul (continuous_apply v)).mul continuous_const)

/-! ### Vertices, chains, and `sphDist` -/

noncomputable def vtxPt {V : Type*} (v : V) : V → ℝ :=
  fun u => if u = v then 1 else 0

lemma vtxPt_apply_self {V : Type*} (v : V) : vtxPt v v = 1 := if_pos rfl

lemma vtxPt_apply_ne {V : Type*} {u v : V} (h : u ≠ v) : vtxPt v u = 0 := if_neg h

lemma vtxPt_inj {V : Type*} {u v : V} (h : vtxPt u = vtxPt v) : u = v := by
  by_contra hne
  have := congr_fun h u
  simp [vtxPt, hne] at this

lemma gramForm_vtxPt_right {V : Type*} [Fintype V] (K : SphComplex V) (x : V → ℝ) (v : V) :
    gramForm K x (vtxPt v) = ∑ u : V, x u * Real.cos (K.len u v) := by
  unfold gramForm vtxPt
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro hv; exact absurd (Finset.mem_univ v) hv

lemma gramForm_vtxPt_left {V : Type*} [Fintype V] (K : SphComplex V) (u : V) (y : V → ℝ) :
    gramForm K (vtxPt u) y = ∑ v : V, y v * Real.cos (K.len u v) := by
  unfold gramForm vtxPt
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hw; simp [hw]
  · intro hu; exact absurd (Finset.mem_univ u) hu

lemma gramForm_vtxPt {V : Type*} [Fintype V] (K : SphComplex V) (u v : V) :
    gramForm K (vtxPt u) (vtxPt v) = Real.cos (K.len u v) := by
  rw [gramForm_vtxPt_right, Finset.sum_eq_single u]
  · simp [vtxPt]
  · intro w _ hw; simp [vtxPt, hw]
  · intro hu; exact absurd (Finset.mem_univ u) hu

lemma vtxPt_mem_cell {V : Type*} [Fintype V] {K : SphComplex V}
    (hdiag : ∀ v, K.len v v = 0) {σ : Finset V} {v : V} (hv : v ∈ σ) :
    vtxPt v ∈ Cell K σ := by
  refine ⟨fun u => by unfold vtxPt; split_ifs <;> norm_num,
    fun u hu => vtxPt_apply_ne (fun h => hu (h ▸ hv)), ?_⟩
  change gramForm K (vtxPt v) (vtxPt v) = 1
  rw [gramForm_vtxPt, hdiag, Real.cos_zero]

lemma vtxPt_mem_carrier {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V} (hK :
    IsValidSphComplex K)
    (v : V) : vtxPt v ∈ Carrier K :=
  ⟨{v}, hK.2.1 v, vtxPt_mem_cell hK.2.2.2.2.2.1 (Finset.mem_singleton_self v)⟩

lemma eq_vtxPt_of_mem_singleton {V : Type*} [Fintype V] {K : SphComplex V}
    (hdiag : ∀ v, K.len v v = 0) {v : V} {x : V → ℝ} (hx : x ∈ Cell K {v}) :
    x = vtxPt v := by
  have h1 : gramForm K x x = x v ^ 2 := by
    unfold gramForm
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single v]
      · rw [hdiag v, Real.cos_zero]; ring
      · intro w _ hw; simp [hx.2.1 w (Finset.notMem_singleton.mpr hw)]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro u _ hu; simp [hx.2.1 u (Finset.notMem_singleton.mpr hu)]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hxv : x v = 1 := by nlinarith [cell_norm hx, hx.1 v]
  ext u
  by_cases hu : u = v
  · subst hu; simp [vtxPt, hxv]
  · simp [vtxPt, hu, hx.2.1 u (Finset.notMem_singleton.mpr hu)]

lemma cell_sum_pos {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V} {x : V → ℝ}
    (hx : x ∈ Cell K σ) : 0 < ∑ v : V, x v := by
  by_contra h
  push Not at h
  have h0 : ∀ v : V, x v = 0 := fun v =>
    le_antisymm ((Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)).trans h) (hx.1 v)
  have : gramForm K x x = 0 := by simp [gramForm, h0]
  linarith [cell_norm hx]

lemma cellDist_vtxPt {V : Type*} [Fintype V] {K : SphComplex V} {u v : V}
    (hlen : 0 ≤ K.len u v ∧ K.len u v ≤ Real.pi) :
    cellDist K (vtxPt u) (vtxPt v) = K.len u v := by
  rw [cellDist_eq_arccos, gramForm_vtxPt, Real.arccos_cos hlen.1 hlen.2]

lemma chainLengths_refl {V : Type*} [Fintype V] (K : SphComplex V) (x : V → ℝ) :
    (0 : ℝ) ∈ ChainLengths K x x :=
  ⟨0, fun _ => x, rfl, rfl, fun j => Fin.elim0 j, by simp⟩

lemma chainLengths_nonneg {V : Type*} [Fintype V] {K : SphComplex V} {x y : V → ℝ} {s : ℝ}
    (hs : s ∈ ChainLengths K x y) : 0 ≤ s := by
  rcases hs with ⟨m, p, _, _, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => cellDist_nonneg K _ _

lemma bddBelow_chainLengths {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) :
    BddBelow (ChainLengths K x y) :=
  ⟨0, fun _ hs => chainLengths_nonneg hs⟩

lemma le_sphDist_of_forall {V : Type*} [Fintype V] {K : SphComplex V} {x y : V → ℝ} {c : ℝ}
    (hne : (ChainLengths K x y).Nonempty) (h : ∀ s ∈ ChainLengths K x y, c ≤ s) :
    c ≤ sphDist K x y :=
  le_csInf hne h

lemma chainLengths_single {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hσ : σ ∈ K.faces) {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    cellDist K x y ∈ ChainLengths K x y := by
  refine ⟨1, fun i => if i = 0 then x else y, if_pos rfl, if_neg (by simp), ?_, ?_⟩
  · intro j
    fin_cases j
    exact ⟨σ, hσ, by simpa using hx, by simpa using hy⟩
  · simp

lemma sphDist_le_cellDist {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hσ : σ ∈ K.faces) {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    sphDist K x y ≤ cellDist K x y :=
  csInf_le (bddBelow_chainLengths K x y) (chainLengths_single hσ hx hy)

lemma chainLengths_add {V : Type*} [Fintype V] {K : SphComplex V} {x y z : V → ℝ} {s₁ s₂ : ℝ}
    (h₁ : s₁ ∈ ChainLengths K x y) (h₂ : s₂ ∈ ChainLengths K y z) :
    s₁ + s₂ ∈ ChainLengths K x z := by
  rcases h₁ with ⟨m₁, p₁, hp₁0, hp₁l, hc₁, rfl⟩
  rcases h₂ with ⟨m₂, p₂, hp₂0, hp₂l, hc₂, rfl⟩
  let q : Fin (m₁ + m₂ + 1) → V → ℝ := fun i =>
    if h : i.1 ≤ m₁ then p₁ ⟨i.1, Nat.lt_succ_of_le h⟩
    else p₂ ⟨i.1 - m₁, by omega⟩
  have hq₁ : ∀ i : Fin (m₁ + 1), q ⟨i.1, by omega⟩ = p₁ i := fun i => by
    simp only [q, Nat.le_of_lt_succ i.2, ↓reduceDIte]
  have hq₂ : ∀ i : Fin (m₂ + 1), q ⟨m₁ + i.1, by omega⟩ = p₂ i := fun i => by
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp only [q, Fin.val_zero, add_zero, le_refl, ↓reduceDIte]
      change p₁ (Fin.last m₁) = p₂ 0; rw [hp₁l, hp₂0]
    · have hlt : ¬ (m₁ + i.1 ≤ m₁) := by omega
      simp only [q, hlt, ↓reduceDIte, add_tsub_cancel_left]
  refine ⟨m₁ + m₂, q, ?_, ?_, ?_, ?_⟩
  · simpa using (hq₁ 0).trans hp₁0
  · exact (hq₂ (Fin.last m₂)).trans hp₂l
  · intro j
    by_cases hj : j.1 < m₁
    · let j₁ : Fin m₁ := ⟨j.1, hj⟩
      have ha : q j.castSucc = p₁ j₁.castSucc := hq₁ j₁.castSucc
      have hb : q j.succ = p₁ j₁.succ := hq₁ j₁.succ
      rw [ha, hb]; exact hc₁ j₁
    · let j₂ : Fin m₂ := ⟨j.1 - m₁, by omega⟩
      have ha : q j.castSucc = p₂ j₂.castSucc := by
        convert hq₂ j₂.castSucc using 2; ext; dsimp [j₂]; omega
      have hb : q j.succ = p₂ j₂.succ := by
        convert hq₂ j₂.succ using 2; ext; dsimp [j₂]; omega
      rw [ha, hb]; exact hc₂ j₂
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have ha : q (Fin.castAdd m₂ j).castSucc = p₁ j.castSucc := hq₁ j.castSucc
      have hb : q (Fin.castAdd m₂ j).succ = p₁ j.succ := hq₁ j.succ
      rw [ha, hb]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have ha : q (Fin.natAdd m₁ j).castSucc = p₂ j.castSucc := hq₂ j.castSucc
      have hb : q (Fin.natAdd m₁ j).succ = p₂ j.succ := by
        convert hq₂ j.succ using 2; ext; simp [Nat.add_assoc]
      rw [ha, hb]

lemma sphDist_triangle {V : Type*} [Fintype V] {K : SphComplex V} {x y z : V → ℝ}
    (h₁ : (ChainLengths K x y).Nonempty) (h₂ : (ChainLengths K y z).Nonempty) :
    sphDist K x z ≤ sphDist K x y + sphDist K y z := by
  by_contra hlt
  push Not at hlt
  set ε := (sphDist K x z - (sphDist K x y + sphDist K y z)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨s₁, hs₁, hs₁lt⟩ := exists_lt_of_csInf_lt h₁ (lt_add_of_pos_right (sphDist K x y) hε)
  obtain ⟨s₂, hs₂, hs₂lt⟩ := exists_lt_of_csInf_lt h₂ (lt_add_of_pos_right (sphDist K y z) hε)
  have hle : sphDist K x z ≤ s₁ + s₂ :=
    csInf_le (bddBelow_chainLengths K x z) (chainLengths_add hs₁ hs₂)
  dsimp [ε] at hs₁lt hs₂lt; linarith

lemma chainLengths_symm_mem {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {x y : V → ℝ} {s : ℝ}
    (hs : s ∈ ChainLengths K x y) : s ∈ ChainLengths K y x := by
  rcases hs with ⟨m, p, hp0, hpl, hc, rfl⟩
  refine ⟨m, fun i => p i.rev, by simpa using hpl, by simpa using hp0, ?_, ?_⟩
  · intro j
    obtain ⟨σ, hσ, ha, hb⟩ := hc j.rev
    refine ⟨σ, hσ, ?_, ?_⟩
    · convert hb using 2; rw [Fin.rev_castSucc]
    · convert ha using 2; rw [Fin.rev_succ]
  · rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin m => cellDist K (p j.castSucc) (p j.succ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [Fin.revPerm]
    rw [Fin.rev_castSucc, Fin.rev_succ, cellDist_symm hsym]

lemma sphDist_symm {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) (x y : V → ℝ) :
    sphDist K x y = sphDist K y x := by
  have heq : ChainLengths K x y = ChainLengths K y x :=
    Set.ext fun s => ⟨chainLengths_symm_mem hsym, chainLengths_symm_mem hsym⟩
  simp only [sphDist, heq]

lemma geodesic_dist_le {V : Type*} [Fintype V] {K : SphComplex V} {L : ℝ} {γ : ℝ → V → ℝ}
    (hγ : IsClosedGeodesic K L γ) {a b : ℝ} (hab : a ≤ b) :
    (ChainLengths K (γ a) (γ b)).Nonempty ∧ sphDist K (γ a) (γ b) ≤ b - a := by
  let S : Set ℝ := {u ∈ Set.Icc a b |
    (ChainLengths K (γ a) (γ u)).Nonempty ∧ sphDist K (γ a) (γ u) ≤ u - a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, ⟨0, chainLengths_refl K _⟩,
    by rw [sub_self]; exact csInf_le (bddBelow_chainLengths K _ _) (chainLengths_refl K _)⟩
  have hbdd : BddAbove S := ⟨b, fun u hu => hu.1.2⟩
  set c := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun u hu => hu.1.2
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 c
  obtain ⟨u, huS, huc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (sub_lt_self c (half_pos hδ))
  have hule : u ≤ c := le_csSup hbdd huS
  have hcS : c ∈ S := by
    have ⟨hne, hd⟩ := hloc u c (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by simp [hδ])
    refine ⟨⟨hac, hcb⟩, ?_, ?_⟩
    · obtain ⟨s₁, hs₁⟩ := huS.2.1
      obtain ⟨s₂, hs₂⟩ := hne
      exact ⟨s₁ + s₂, chainLengths_add hs₁ hs₂⟩
    · calc sphDist K (γ a) (γ c)
          ≤ sphDist K (γ a) (γ u) + sphDist K (γ u) (γ c) := sphDist_triangle huS.2.1 hne
        _ ≤ (u - a) + |u - c| := add_le_add huS.2.2 hd.le
        _ = c - a := by rw [abs_of_nonpos (by linarith)]; ring
  have hceq : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hcb hne
    set c' := min b (c + δ / 2)
    have hcc' : c < c' := lt_min hlt (by linarith)
    have ⟨hne', hd'⟩ := hloc c c' (by simp [hδ])
      (by rw [abs_of_nonneg (by linarith)]; have : c' ≤ c + δ / 2 := min_le_right _ _; linarith)
    have hc'S : c' ∈ S := by
      refine ⟨⟨by linarith, min_le_left _ _⟩, ?_, ?_⟩
      · obtain ⟨s₁, hs₁⟩ := hcS.2.1
        obtain ⟨s₂, hs₂⟩ := hne'
        exact ⟨s₁ + s₂, chainLengths_add hs₁ hs₂⟩
      · calc sphDist K (γ a) (γ c')
            ≤ sphDist K (γ a) (γ c) + sphDist K (γ c) (γ c') := sphDist_triangle hcS.2.1 hne'
          _ ≤ (c - a) + |c - c'| := add_le_add hcS.2.2 hd'.le
          _ = c' - a := by rw [abs_of_nonpos (by linarith)]; ring
    exact not_lt_of_ge (le_csSup hbdd hc'S) hcc'
  simpa [hceq] using hcS.2

/-! ### Unit-speed spherical arcs and connectedness -/

noncomputable def sphArc {V : Type*} (x y : V → ℝ) (d s : ℝ) : V → ℝ :=
  (Real.sin (d - s) / Real.sin d) • x + (Real.sin s / Real.sin d) • y

lemma sphArc_zero {V : Type*} (x y : V → ℝ) {d : ℝ} (hd : Real.sin d ≠ 0) :
    sphArc x y d 0 = x := by
  simp [sphArc, div_self hd]

lemma sphArc_end {V : Type*} (x y : V → ℝ) {d : ℝ} (hd : Real.sin d ≠ 0) :
    sphArc x y d d = y := by
  simp [sphArc, div_self hd]

lemma continuous_sphArc {V : Type*} (x y : V → ℝ) (d : ℝ) :
    Continuous (sphArc x y d) := by
  unfold sphArc
  exact (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).div_const _).smul
    continuous_const).add
    (((Real.continuous_sin.div_const _).smul continuous_const))

lemma gramForm_sphArc {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {x y : V → ℝ}
    (hx : gramForm K x x = 1) (hy : gramForm K y y = 1) {d : ℝ}
    (hd : Real.sin d ≠ 0) (hxy : gramForm K x y = Real.cos d) (s₁ s₂ : ℝ) :
    gramForm K (sphArc x y d s₁) (sphArc x y d s₂) = Real.cos (s₁ - s₂) := by
  unfold sphArc
  simp only [gramForm_add_left, gramForm_add_right, gramForm_smul_left, gramForm_smul_right,
    gramForm_symm hsym y x, hx, hy, hxy]
  have hsd : Real.sin d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  field_simp [hd]
  have hsd1 := Real.sin_sub d s₁
  have hsd2 := Real.sin_sub d s₂
  have hcs := Real.cos_sub s₁ s₂
  rw [hsd1, hsd2, hcs]
  linear_combination -Real.sin s₁ * Real.sin s₂ * Real.sin_sq_add_cos_sq d

lemma sphArc_mem_cell {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) {d : ℝ}
    (hd : d = cellDist K x y) (hd0 : 0 < d) (hdp : d < Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ d) :
    sphArc x y d s ∈ Cell K σ := by
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdp
  have hc1 : 0 ≤ Real.sin (d - s) / Real.sin d :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin.le
  have hc2 : 0 ≤ Real.sin s / Real.sin d :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith)) hsin.le
  refine ⟨fun v => add_nonneg (mul_nonneg hc1 (hx.1 v)) (mul_nonneg hc2 (hy.1 v)),
    fun v hv => by simp [sphArc, hx.2.1 v hv, hy.2.1 v hv], ?_⟩
  change gramForm K _ _ = 1
  rw [gramForm_sphArc hsym (cell_norm hx) (cell_norm hy) hsin.ne'
    (by rw [hd, cos_cellDist hsym hpd hx hy]), sub_self, Real.cos_zero]

lemma cellDist_sphArc {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) {d : ℝ}
    (hd : d = cellDist K x y) (hd0 : 0 < d) (hdp : d < Real.pi)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hd₁ : s₁ ≤ d) (hs₂ : 0 ≤ s₂) (hd₂ : s₂ ≤ d) :
    cellDist K (sphArc x y d s₁) (sphArc x y d s₂) = |s₁ - s₂| := by
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdp
  rw [cellDist_eq_arccos,
    gramForm_sphArc hsym hx.2.2 hy.2.2 hsin.ne' (by rw [hd, cos_cellDist hsym hpd hx hy]),
    ← Real.cos_abs (s₁ - s₂),
    Real.arccos_cos (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)]

lemma cellDist_sphArc_left {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) {d : ℝ}
    (hd : d = cellDist K x y) (hd0 : 0 < d) (hdp : d < Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ d) :
    cellDist K x (sphArc x y d s) = s := by
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdp
  have h0 := cellDist_sphArc hsym hpd hx hy hd hd0 hdp le_rfl hd0.le hs0 hsd
  rw [sphArc_zero x y hsin.ne'] at h0; rw [h0,
    abs_of_nonpos (by linarith), zero_sub, neg_neg]

lemma cellDist_sphArc_right {V : Type*} [Fintype V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) {σ : Finset V} (hpd : (gramMatrix K σ).PosDef)
    {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) {d : ℝ}
    (hd : d = cellDist K x y) (hd0 : 0 < d) (hdp : d < Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ d) :
    cellDist K (sphArc x y d s) y = d - s := by
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdp
  have h0 := cellDist_sphArc hsym hpd hx hy hd hd0 hdp hs0 hsd hd0.le le_rfl
  rw [sphArc_end x y hsin.ne'] at h0; rw [h0,
    abs_of_nonpos (by linarith), neg_sub]

lemma joinedIn_cell {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V} (hK :
    IsValidSphComplex K)
    {σ : Finset V} (hσ : σ ∈ K.faces) {x y : V → ℝ} (hx : x ∈ Cell K σ) (hy : y ∈ Cell K σ) :
    JoinedIn (Carrier K) x y := by
  let f : ℝ → V → ℝ := fun t => ((1 - t) • x + t • y)
  have hsupp : ∀ t v, v ∉ σ → f t v = 0 := fun t v hv => by
    simp [f, hx.2.1 v hv, hy.2.1 v hv]
  have hpos : ∀ t : unitInterval, 0 < gramForm K (f t.1) (f t.1) := fun t => by
    apply gramForm_self_pos (hK.2.2.2.2.2.2.2 σ hσ) (hsupp t.1)
    intro h0
    have hsum : ∑ v : V, f t.1 v = 0 := by simp [h0]
    have hsum' : ∑ v : V, f t.1 v = (1 - t.1) * (∑ v, x v) + t.1 * (∑ v, y v) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hxp := cell_sum_pos hx
    have hyp := cell_sum_pos hy
    have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have h1 : 0 ≤ (1 - t.1) * ∑ v, x v := mul_nonneg (by linarith) hxp.le
    have h2 : 0 ≤ t.1 * ∑ v, y v := mul_nonneg ht0 hyp.le
    by_cases ht : t.1 = 0
    · rw [hsum, ht] at hsum'; linarith
    · have : 0 < t.1 * ∑ v, y v := mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hyp
      linarith
  let g : C(unitInterval, V → ℝ) :=
    ⟨fun t => (1 / Real.sqrt (gramForm K (f t.1) (f t.1))) • f t.1, by
      have hcf : Continuous (fun t : unitInterval => f t.1) :=
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const))
      have hcg : Continuous (fun t : unitInterval => gramForm K (f t.1) (f t.1)) :=
        (continuous_gramForm K).comp (hcf.prodMk hcf)
      exact (continuous_const.div (Real.continuous_sqrt.comp hcg)
        (fun t => (Real.sqrt_pos.mpr (hpos t)).ne')).smul hcf⟩
  refine ⟨{ toContinuousMap := g
            source' := by simp [g, f, cell_norm hx]
            target' := by simp [g, f, cell_norm hy] }, fun t => ⟨σ, hσ, ?_, ?_, ?_⟩⟩
  · intro v
    have h1 : 0 ≤ 1 / Real.sqrt (gramForm K (f t.1) (f t.1)) := by positivity
    have h2 : 0 ≤ f t.1 v :=
      add_nonneg (mul_nonneg (by linarith [t.2.2]) (hx.1 v)) (mul_nonneg t.2.1 (hy.1 v))
    exact mul_nonneg h1 h2
  · intro v hv; simp [g, hsupp t.1 v hv]
  · change gramForm K (g t) (g t) = 1
    dsimp [g]; rw [gramForm_smul_left, gramForm_smul_right]
    have hp := hpos t
    have hsp : Real.sqrt (gramForm K (f t.1) (f t.1)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hsp]
    rw [Real.sq_sqrt hp.le]

lemma isConnected_carrier_of_edges {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hK : IsValidSphComplex K) (v₀ : V)
    (hconn : ∀ v : V, Relation.ReflTransGen (fun a b => ({a, b} : Finset V) ∈ K.faces) v₀ v) :
    IsConnected (Carrier K) := by
  have hdiag := hK.2.2.2.2.2.1
  have hjoin_vtx : ∀ v : V, JoinedIn (Carrier K) (vtxPt v₀) (vtxPt v) := fun v => by
    induction hconn v with
    | refl => exact JoinedIn.refl (vtxPt_mem_carrier hK v₀)
    | @tail a b _ hab ih =>
      exact ih.trans (joinedIn_cell hK hab
        (vtxPt_mem_cell hdiag (Finset.mem_insert_self a {b}))
        (vtxPt_mem_cell hdiag (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
  have hpc : IsPathConnected (Carrier K) := by
    refine ⟨vtxPt v₀, vtxPt_mem_carrier hK v₀, ?_⟩
    rintro x ⟨σ, hσ, hx⟩
    obtain ⟨v, hv⟩ := hK.2.2.1 σ hσ
    exact (hjoin_vtx v).trans (joinedIn_cell hK hσ (vtxPt_mem_cell hdiag hv) hx)
  exact hpc.isConnected

/-! ### Link validity and elementary systole lemmas (empty, discrete, 1D forest) -/

lemma linkInner_schur_pos_aux {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u)
    (hpd : ∀ σ ∈ K.faces, (gramMatrix K σ).PosDef)
    {σ : Finset V} (Ginv : Matrix σ σ ℝ)
    (hGG0 : ∀ x : σ → ℝ, (gramMatrix K σ).mulVec (Ginv.mulVec x) = x)
    (hGinv_s0 : ∀ a b : σ, Ginv b a = Ginv a b)
    (τ : Finset (LinkVert K σ)) (hτf : σ ∪ τ.image Subtype.val ∈ K.faces)
    (c : τ → ℝ) (hc : c ≠ 0) :
    0 < ∑ u : τ, ∑ w : τ, c u * c w *
      (Real.cos (K.len u.1.1 w.1.1) -
        dotProduct (fun a : σ => Real.cos (K.len u.1.1 a.1))
          (Ginv.mulVec (fun b : σ => Real.cos (K.len w.1.1 b.1)))) := by
  set ρ : Finset V := σ ∪ τ.image Subtype.val
  let r : V → (σ → ℝ) := fun v a => Real.cos (K.len v a.1)
  let q : V → (σ → ℝ) := fun v => Ginv.mulVec (r v)
  let z : V → ℝ := fun v =>
    if hv : v ∈ σ then - ∑ u : τ, c u * q u.1.1 ⟨v, hv⟩
    else if hvt : ∃ u : τ, u.1.1 = v then c hvt.choose
    else 0
  have hz_supp : ∀ v, v ∉ ρ → z v = 0 := fun v hv => by
    have hns : v ∉ σ := fun h => hv (Finset.mem_union_left _ h)
    have hnt : ¬ ∃ u : τ, u.1.1 = v := fun ⟨u, hu⟩ =>
      hv (Finset.mem_union_right _ (hu ▸ Finset.mem_image_of_mem Subtype.val u.2))
    simp only [z, dif_neg hns, dif_neg hnt]
  have hz_tau : ∀ u : τ, z u.1.1 = c u := fun u => by
    have hns : u.1.1 ∉ σ := u.1.2.1
    have hex : ∃ w : τ, w.1.1 = u.1.1 := ⟨u, rfl⟩
    simp only [z, dif_neg hns, dif_pos hex]
    exact congr_arg c (Subtype.ext (Subtype.ext hex.choose_spec))
  have hzne : z ≠ 0 := by
    intro h0; apply hc; ext u
    have := congr_fun h0 u.1.1; rwa [hz_tau u] at this
  have hpos : 0 < gramForm K z z := gramForm_self_pos (hpd ρ hτf) hz_supp hzne
  have hdisj : Disjoint σ (τ.image Subtype.val) :=
    Finset.disjoint_left.mpr fun v hvs hvt => by
      rcases Finset.mem_image.mp hvt with ⟨u, _, rfl⟩; exact u.2.1 hvs
  have hsplit : ∀ f : V → ℝ, (∀ v, v ∉ ρ → f v = 0) →
      (∑ v : V, f v) = (∑ a : σ, f a.1) + (∑ u : τ, f u.1.1) := fun f hf => by
    have hsi : (∑ x ∈ τ.image Subtype.val, f x) = ∑ u : τ, f u.1.1 :=
      (Finset.sum_image (f := f) (g := (Subtype.val : LinkVert K σ → V))
        (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.sum_coe_sort τ (fun u => f u.1)).symm
    rw [← Finset.sum_subset (Finset.subset_univ ρ) (fun v _ hv => hf v hv),
      Finset.sum_union hdisj, ← Finset.sum_coe_sort σ, hsi]
  have hmul_q : ∀ v : V, ∀ a : σ,
      (∑ b : σ, q v b * Real.cos (K.len a.1 b.1)) = r v a := fun v a => by
    have : ((gramMatrix K σ).mulVec (q v)) a = r v a := by
      exact congr_fun (hGG0 (r v)) a
    rw [← this]; unfold Matrix.mulVec dotProduct gramMatrix
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hza : ∀ a : σ, z a.1 = - ∑ u : τ, c u * q u.1.1 a := fun a => dif_pos a.2
  have hq_sym : ∀ u w : V, dotProduct (q u) (r w) = dotProduct (r u) (q w) := fun u w => by
    simp only [dotProduct, q, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hGinv_s0 b a]; ring
  have hAA : (∑ a : σ, ∑ b : σ, z a.1 * z b.1 * Real.cos (K.len a.1 b.1)) =
      ∑ u : τ, ∑ w : τ, c u * c w * dotProduct (r u.1.1) (q w.1.1) := by
    have h1 : ∀ a : σ, (∑ b : σ, z a.1 * z b.1 * Real.cos (K.len a.1 b.1)) =
        z a.1 * (- ∑ w : τ, c w * r w.1.1 a) := fun a => by
      simp_rw [hza]
      calc (∑ b : σ, (- ∑ u : τ, c u * q u.1.1 a) *
              (- ∑ w : τ, c w * q w.1.1 b) * Real.cos (K.len a.1 b.1))
          = (- ∑ u : τ, c u * q u.1.1 a) *
              (- ∑ w : τ, c w * ∑ b : σ, q w.1.1 b * Real.cos (K.len a.1 b.1)) := by
            simp_rw [mul_assoc]; rw [← Finset.mul_sum]; congr 1
            simp only [neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by simp_rw [hmul_q]
    simp_rw [h1, hza, neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hq_sym u.1.1 w.1.1]; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hTA : (∑ u : τ, ∑ b : σ, z u.1.1 * z b.1 * Real.cos (K.len u.1.1 b.1)) =
      - ∑ u : τ, ∑ w : τ, c u * c w * dotProduct (r u.1.1) (q w.1.1) := by
    simp_rw [hza, hz_tau]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    have hb : ∀ b : σ, c u * (- ∑ w : τ, c w * q w.1.1 b) * Real.cos (K.len u.1.1 b.1) =
        ∑ w : τ, -(c u * c w * (r u.1.1 b * q w.1.1 b)) := fun b => by
      simp only [r, mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hb]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_neg_distrib]; congr 1
    simp only [dotProduct, ← Finset.mul_sum, mul_assoc]
  have hAT : (∑ a : σ, ∑ w : τ, z a.1 * z w.1.1 * Real.cos (K.len a.1 w.1.1)) =
      - ∑ u : τ, ∑ w : τ, c u * c w * dotProduct (r u.1.1) (q w.1.1) := by
    rw [Finset.sum_comm, ← hTA]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => by
      rw [hsym a.1 u.1.1]; ring
  have hinner_eval : gramForm K z z =
      ∑ u : τ, ∑ w : τ, c u * c w *
        (Real.cos (K.len u.1.1 w.1.1) - dotProduct (r u.1.1) (q w.1.1)) := by
    unfold gramForm
    rw [hsplit _ (fun u hu => by simp [hz_supp u hu])]
    have hsp : ∀ x : V, (∑ v : V, z x * z v * Real.cos (K.len x v)) =
        (∑ a : σ, z x * z a.1 * Real.cos (K.len x a.1)) +
        (∑ u : τ, z x * z u.1.1 * Real.cos (K.len x u.1.1)) := fun x =>
      hsplit _ fun v hv => by simp [hz_supp v hv]
    simp_rw [hsp, Finset.sum_add_distrib, hAA, hAT, hTA, hz_tau]
    have hsub : ∀ A B : ℝ, (A + -A) + (-A + B) = B - A := fun _ _ => by ring
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => (mul_sub _ _ _).symm
  rw [hinner_eval] at hpos; exact hpos

lemma posDef_inv_props {ι : Type*} [Fintype ι] (d : DecidableEq ι) {G : Matrix ι ι ℝ}
    (hG : G.PosDef) :
    let Ginv : Matrix ι ι ℝ := @Inv.inv (Matrix ι ι ℝ) (@Matrix.inv ι ℝ _ d _) G
    (∀ x : ι → ℝ, G.mulVec (Ginv.mulVec x) = x) ∧ ∀ a b : ι, Ginv b a = Ginv a b := by
  let _ : DecidableEq ι := d
  have h1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  refine ⟨fun x => by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec], fun a b => ?_⟩
  have hsym : G.IsSymm := Matrix.IsHermitian.eq hG.1
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym.inv.eq a) b

lemma linkInner_inv {V : Type*} {K : SphComplex V} {σ : Finset V}
    (hpd : (gramMatrix K σ).PosDef) :
    ∃ Ginv : Matrix σ σ ℝ,
      (∀ x : σ → ℝ, (gramMatrix K σ).mulVec (Ginv.mulVec x) = x) ∧
      (∀ a b : σ, Ginv b a = Ginv a b) ∧
      (∀ u w : V, linkInner K σ u w =
        Real.cos (K.len u w) -
          dotProduct (fun a : σ => Real.cos (K.len u a.1))
            (Ginv.mulVec (fun b : σ => Real.cos (K.len w b.1)))) := by
  obtain ⟨hGG, hGs⟩ := posDef_inv_props (Classical.typeDecidableEq σ) hpd
  refine ⟨_, hGG, hGs, fun u w => ?_⟩
  unfold linkInner
  exact congr_arg (fun d => Real.cos (K.len u w) -
    dotProduct (fun a : σ => Real.cos (K.len u a.1))
      ((@Inv.inv (Matrix σ σ ℝ) (@Matrix.inv σ ℝ _ d _) (gramMatrix K σ)).mulVec
        (fun b : σ => Real.cos (K.len w b.1)))) (Subsingleton.elim _ _)

lemma linkInner_schur_pos {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u)
    (hpd : ∀ σ ∈ K.faces, (gramMatrix K σ).PosDef)
    {σ : Finset V} (hσ : σ ∈ K.faces)
    (τ : Finset (LinkVert K σ)) (hτf : σ ∪ τ.image Subtype.val ∈ K.faces)
    (c : τ → ℝ) (hc : c ≠ 0) :
    0 < ∑ u : τ, ∑ w : τ, c u * c w * linkInner K σ u.1.1 w.1.1 := by
  obtain ⟨Ginv, hGG, hGs, hli⟩ := linkInner_inv (hpd σ hσ)
  simp_rw [hli]
  exact @linkInner_schur_pos_aux V _ _ K hsym hpd σ Ginv hGG hGs τ hτf c hc

lemma quadForm_symm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hMs : ∀ a b : ι, M b a = M a b) (x y : ι → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hMs b a]; ring

lemma linkComplex_props {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hK : IsValidSphComplex K) {σ : Finset V} (hσ : σ ∈ K.faces) :
    let L := linkComplex K σ
    (∀ τ ∈ L.faces, τ.Nonempty) ∧
    (∀ τ ∈ L.faces, ∀ ρ ⊆ τ, ρ.Nonempty → ρ ∈ L.faces) ∧
    (∀ u : LinkVert K σ, ({u} : Finset (LinkVert K σ)) ∈ L.faces) ∧
    (∀ u v, L.len u v = L.len v u) ∧
    (∀ v, L.len v v = 0) ∧
    (∀ u : LinkVert K σ, 0 < linkInner K σ u.1 u.1) ∧
    (∀ u v, u ≠ v → ({u, v} : Finset (LinkVert K σ)) ∈ L.faces →
      0 < L.len u v ∧ L.len u v < Real.pi) ∧
    (∀ τ ∈ L.faces, (gramMatrix L τ).PosDef) := by
  dsimp only
  have hsym := hK.2.2.2.2.1
  have hdown := hK.2.2.2.1
  have hpd := hK.2.2.2.2.2.2.2
  have hschur := linkInner_schur_pos hsym hpd hσ
  obtain ⟨Ginv, -, hGs, hli⟩ := linkInner_inv (hpd σ hσ)
  have hli_sym : ∀ u w : V, linkInner K σ u w = linkInner K σ w u := fun u w => by
    rw [hli u w, hli w u]
    exact congr_arg₂ Sub.sub (congr_arg Real.cos (hsym u w)) (quadForm_symm Ginv hGs _ _)
  have hli_pos : ∀ u : LinkVert K σ, 0 < linkInner K σ u.1 u.1 := by
    intro u
    have hf : σ ∪ ({u} : Finset (LinkVert K σ)).image Subtype.val ∈ K.faces := by
      have : σ ∪ ({u} : Finset (LinkVert K σ)).image Subtype.val = insert u.1 σ := by
        refine Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
        · rcases Finset.mem_union.mp hv with h | h
          · exact Finset.mem_insert_of_mem h
          · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
            rw [Finset.mem_singleton.mp hw]; exact Finset.mem_insert_self u.1 σ
        · rcases Finset.mem_insert.mp hv with rfl | h
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem Subtype.val (Finset.mem_singleton_self u))
          · exact Finset.mem_union_left _ h
      rw [this]; exact u.2.2
    have h := hschur {u} hf (fun _ => 1) (fun h0 => one_ne_zero (congr_fun h0 ⟨u, by simp⟩))
    simpa using h
  have hratio_lt : ∀ u v : LinkVert K σ, u ≠ v →
      σ ∪ ({u, v} : Finset (LinkVert K σ)).image Subtype.val ∈ K.faces →
      |linkInner K σ u.1 v.1 /
        (Real.sqrt (linkInner K σ u.1 u.1) * Real.sqrt (linkInner K σ v.1 v.1))| < 1 := by
    intro u v huv hfv
    set su := Real.sqrt (linkInner K σ u.1 u.1)
    set sv := Real.sqrt (linkInner K σ v.1 v.1)
    have hsu : 0 < su := Real.sqrt_pos.mpr (hli_pos u)
    have hsv : 0 < sv := Real.sqrt_pos.mpr (hli_pos v)
    rw [abs_lt]
    have hpair : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        0 < 1 + sgn * (linkInner K σ u.1 v.1 / (su * sv)) := by
      intro sgn hsgn
      let c : ({u, v} : Finset (LinkVert K σ)) → ℝ := fun x =>
        if x.1 = u then 1 / su else sgn / sv
      have hcne : c ≠ 0 := fun h0 => by
        have := congr_fun h0 ⟨u, by simp⟩
        simp [c, hsu.ne'] at this
      have hp := hschur {u, v} hfv c hcne
      have hsum2 : ∀ f : ({u, v} : Finset (LinkVert K σ)) → ℝ,
          ∑ x, f x = f ⟨u, by simp⟩ + f ⟨v, by simp⟩ := fun f => by
        exact sum_coe_pair huv f
      rw [hsum2] at hp
      simp only [hsum2, c, ↓reduceIte, huv.symm, hli_sym v.1 u.1] at hp
      have hsu2 : su ^ 2 = linkInner K σ u.1 u.1 := Real.sq_sqrt (hli_pos u).le
      have hsv2 : sv ^ 2 = linkInner K σ v.1 v.1 := Real.sq_sqrt (hli_pos v).le
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hid : (1 / su) * (1 / su) * linkInner K σ u.1 u.1 +
          (1 / su) * (sgn / sv) * linkInner K σ u.1 v.1 +
          ((sgn / sv) * (1 / su) * linkInner K σ u.1 v.1 +
            (sgn / sv) * (sgn / sv) * linkInner K σ v.1 v.1) =
          2 * (1 + sgn * (linkInner K σ u.1 v.1 / (su * sv))) := by
        rw [← hsu2, ← hsv2]
        field_simp [hsu.ne', hsv.ne']
        linear_combination su * sv * hsgn2
      linarith
    exact ⟨by linarith [hpair 1 (Or.inl rfl)], by linarith [hpair (-1) (Or.inr rfl)]⟩
  refine ⟨fun _ h => h.1, ?_, ?_, ?_, ?_, hli_pos, ?_, ?_⟩
  · intro τ hτ ρ hρτ hρne
    obtain ⟨x, hx⟩ := hρne
    refine ⟨⟨x, hx⟩, hdown _ hτ.2 _ ?_ ⟨x.1,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩⟩
    exact Finset.union_subset_union_right (Finset.image_subset_image hρτ)
  · intro u
    refine ⟨Finset.singleton_nonempty u, ?_⟩
    have : σ ∪ ({u} : Finset (LinkVert K σ)).image Subtype.val = insert u.1 σ := by
      refine Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_insert_of_mem h
        · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
          rw [Finset.mem_singleton.mp hw]; exact Finset.mem_insert_self u.1 σ
      · rcases Finset.mem_insert.mp hv with rfl | h
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem Subtype.val (Finset.mem_singleton_self u))
        · exact Finset.mem_union_left _ h
    rw [this]; exact u.2.2
  · intro u v
    dsimp [linkComplex]
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h, hli_sym u.1 v.1, mul_comm (Real.sqrt (linkInner K σ u.1 u.1))]
  · intro u; simp [linkComplex]
  · intro u v huv hf
    have hr := abs_lt.mp (hratio_lt u v huv hf.2)
    dsimp [linkComplex]
    rw [if_neg huv]
    exact ⟨Real.arccos_pos.mpr hr.2, Real.arccos_lt_pi.mpr hr.1⟩
  · intro τ hτ
    have hcos_entry : ∀ u w : τ,
        gramMatrix (linkComplex K σ) τ u w =
          linkInner K σ u.1.1 w.1.1 /
            (Real.sqrt (linkInner K σ u.1.1 u.1.1) * Real.sqrt (linkInner K σ w.1.1 w.1.1)) := by
      intro u w
      unfold gramMatrix
      dsimp [linkComplex]
      by_cases h : u.1 = w.1
      · rw [if_pos h, h, Real.cos_zero]
        have hp := hli_pos w.1
        rw [← Real.sqrt_mul hp.le, Real.sqrt_mul_self hp.le, div_self hp.ne']
      · rw [if_neg h]
        have hpair_f : σ ∪ ({u.1, w.1} : Finset (LinkVert K σ)).image Subtype.val ∈ K.faces := by
          refine hdown _ hτ.2 _ (Finset.union_subset_union_right (Finset.image_subset_image ?_)) ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact u.2
            · rw [Finset.mem_singleton.mp hx']; exact w.2
          · exact ⟨u.1.1, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))⟩
        have hr := abs_lt.mp (hratio_lt u.1 w.1 h hpair_f)
        exact Real.cos_arccos hr.1.le hr.2.le
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext u w
      simp [hcos_entry, hli_sym u.1.1 w.1.1, mul_comm (Real.sqrt (linkInner K σ u.1.1 u.1.1))]
    · intro x hx
      let c : τ → ℝ := fun u => x u / Real.sqrt (linkInner K σ u.1.1 u.1.1)
      have hcne : c ≠ 0 := by
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
        intro h0
        have := congr_fun h0 u
        exact div_ne_zero hu (Real.sqrt_pos.mpr (hli_pos u.1)).ne' (by simpa [c] using this)
      have hp := hschur τ hτ.2 c hcne
      have heq_qf : dotProduct (star x) ((gramMatrix (linkComplex K σ) τ).mulVec x) =
          ∑ u : τ, ∑ w : τ, c u * c w * linkInner K σ u.1.1 w.1.1 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun w _ => by rw [hcos_entry]; dsimp [c]; ring
      rwa [heq_qf]

lemma hasSystoleGtTwoPi_of_isEmpty {V : Type*} [Fintype V] (K : SphComplex V) [IsEmpty V] :
    HasSystoleGtTwoPi K := by
  intro L γ _ hγ
  rcases hγ.2.1 0 with ⟨σ, _, hx⟩
  have : gramForm K (γ 0) (γ 0) = 1 := cell_norm hx
  simp [gramForm] at this

lemma no_geodesic_of_all_vtx {V : Type*} [Fintype V] {K : SphComplex V} {L : ℝ} {γ : ℝ → V → ℝ}
    (hγ : IsClosedGeodesic K L γ) (hall : ∀ t : ℝ, ∃ v : V, γ t = vtxPt v) : False := by
  obtain ⟨v₀, hv₀⟩ := hall 0
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 0
  have hcont : Continuous (fun t : ℝ => γ t v₀) := (continuous_apply v₀).comp hγ.1
  have hopen : IsOpen {t : ℝ | (1 / 2 : ℝ) < γ t v₀} :=
    isOpen_lt continuous_const hcont
  have h0mem : (0 : ℝ) ∈ {t : ℝ | (1 / 2 : ℝ) < γ t v₀} := by
    show (1 / 2 : ℝ) < γ 0 v₀; rw [hv₀, vtxPt_apply_self]; norm_num
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  set s := min δ ε / 2
  have hs : 0 < s := half_pos (lt_min hδ hε)
  have hmem : s ∈ {t : ℝ | (1 / 2 : ℝ) < γ t v₀} := hsub (show dist s 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _))
  obtain ⟨v₁, hv₁⟩ := hall s
  have heq : v₁ = v₀ := by
    by_contra hne
    have : (1 / 2 : ℝ) < γ s v₀ := hmem
    rw [hv₁, vtxPt_apply_ne (Ne.symm hne)] at this
    norm_num at this
  have hγs : γ s = γ 0 := by rw [hv₁, heq, hv₀]
  have hd := (hloc 0 s (by simp [hδ]) (by
    rw [sub_zero, abs_of_pos hs]
    exact (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _))).2
  rw [hγs] at hd
  have h0d : sphDist K (γ 0) (γ 0) = 0 :=
    le_antisymm (csInf_le (bddBelow_chainLengths K _ _) (chainLengths_refl K _))
      (le_csInf ⟨0, chainLengths_refl K _⟩ fun _ => chainLengths_nonneg)
  rw [h0d, zero_sub, abs_neg, abs_of_pos hs] at hd
  linarith

lemma hasSystoleGtTwoPi_of_discrete {V : Type*} [Fintype V] {K : SphComplex V}
    (hdiag : ∀ v, K.len v v = 0) (hcard : ∀ σ ∈ K.faces, σ.card ≤ 1) :
    HasSystoleGtTwoPi K := by
  intro L γ _ hγ
  refine False.elim (no_geodesic_of_all_vtx hγ fun t => ?_)
  rcases hγ.2.1 t with ⟨σ, hσ, hx⟩
  have hne : σ.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    subst he
    have : ∀ v, γ t v = 0 := fun v => hx.2.1 v (by simp)
    have h1 : gramForm K (γ t) (γ t) = 1 := cell_norm hx
    simp [gramForm, this] at h1
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (hcard σ hσ) (Finset.one_le_card.mpr hne))
  exact ⟨v, eq_vtxPt_of_mem_singleton hdiag hx⟩

lemma posDef_pair {V : Type*} [DecidableEq V] {K : SphComplex V} (hsym : ∀ u v,
    K.len u v = K.len v u)
    (hdiag : ∀ v, K.len v v = 0) {u v : V} (huv : u ≠ v)
    (hl : 0 < K.len u v ∧ K.len u v < Real.pi) :
    (gramMatrix K {u, v}).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun a b => by simp [gramMatrix, hsym a.1 b.1]) ?_
  intro x hx
  have hsum : ∀ f : ({u, v} : Finset V) → ℝ,
      ∑ a, f a = f ⟨u, by simp⟩ + f ⟨v, by simp⟩ := fun f => by
    exact sum_coe_pair huv f
  simp only [star_trivial, dotProduct, Matrix.mulVec, hsum, gramMatrix, hdiag, Real.cos_zero,
    hsym v u]
  set a := x ⟨u, by simp⟩
  set b := x ⟨v, by simp⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx; ext ⟨w, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> [exact h.1; exact h.2]
  have hsin : 0 < Real.sin (K.len u v) := Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2
  have hid : a * (a * 1 + b * Real.cos (K.len u v)) +
      b * (a * Real.cos (K.len u v) + b * 1) =
      (a + b * Real.cos (K.len u v)) ^ 2 + (b * Real.sin (K.len u v)) ^ 2 := by
    linear_combination - b ^ 2 * Real.sin_sq_add_cos_sq (K.len u v)
  have hid' : a * (1 * a + Real.cos (K.len u v) * b) + b * (Real.cos (K.len u v) * a + 1 * b) =
      (a + b * Real.cos (K.len u v)) ^ 2 + (b * Real.sin (K.len u v)) ^ 2 := by linarith
  change 0 < a * (1 * a + Real.cos (K.len u v) * b) + b * (Real.cos (K.len u v) * a + 1 * b)
  rw [hid']
  rcases hab with ha | hb
  · by_cases hb0 : b = 0
    · rw [hb0]; simp [sq_pos_of_ne_zero ha]
    · have : 0 < (b * Real.sin (K.len u v)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb0 hsin.ne')
      nlinarith [sq_nonneg (a + b * Real.cos (K.len u v))]
  · have : 0 < (b * Real.sin (K.len u v)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb hsin.ne')
    nlinarith [sq_nonneg (a + b * Real.cos (K.len u v))]

lemma eq_sphArc_of_mem_pair {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) (hdiag : ∀ v, K.len v v = 0)
    {u v : V} (huv : u ≠ v) (hl : 0 < K.len u v ∧ K.len u v < Real.pi)
    {x : V → ℝ} (hx : x ∈ Cell K {u, v}) :
    x = sphArc (vtxPt u) (vtxPt v) (K.len u v) (cellDist K (vtxPt u) x) ∧
      cellDist K (vtxPt u) x ≤ K.len u v := by
  set d := K.len u v
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2
  have hpd := posDef_pair hsym hdiag huv hl
  have hsum_uv : ∀ f : V → ℝ, (∀ z, z ∉ ({u, v} : Finset V) → f z = 0) →
      ∑ z : V, f z = f u + f v := fun f hf => by
    rw [← Finset.sum_subset (Finset.subset_univ {u, v}) (fun z _ hz => hf z hz),
      Finset.sum_pair huv]
  have hnorm : x u ^ 2 + 2 * x u * x v * Real.cos d + x v ^ 2 = 1 := by
    have h : (∑ a : V, ∑ b : V, x a * x b * Real.cos (K.len a b)) = 1 := hx.2.2
    rw [hsum_uv _ (fun z hz => by simp [hx.2.1 z hz])] at h
    rw [hsum_uv _ (fun z hz => by simp [hx.2.1 z hz]),
      hsum_uv _ (fun z hz => by simp [hx.2.1 z hz])] at h
    simp only [hdiag, Real.cos_zero, hsym v u] at h
    linarith
  have hgram : gramForm K (vtxPt u) x = x u + x v * Real.cos d := by
    rw [gramForm_vtxPt_left, hsum_uv _ (fun z hz => by simp [hx.2.1 z hz]),
      hdiag, Real.cos_zero]
    ring
  set s := cellDist K (vtxPt u) x
  have hcs : Real.cos s = x u + x v * Real.cos d := by
    rw [← hgram]
    exact cos_cellDist hsym hpd (vtxPt_mem_cell hdiag (by simp)) hx
  have hs0 : 0 ≤ s := cellDist_nonneg _ _ _
  have hsp : s ≤ Real.pi := cellDist_le_pi _ _ _
  have hss_sq : Real.sin s ^ 2 = (x v * Real.sin d) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq s
    have h2 := Real.sin_sq_add_cos_sq d
    rw [hcs] at h1
    linear_combination h1 - hnorm - x v ^ 2 * h2
  have hss : Real.sin s = x v * Real.sin d := by
    have h1 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hsp
    have h2 : 0 ≤ x v * Real.sin d := mul_nonneg (hx.1 v) hsin.le
    nlinarith
  have hxv : x v = Real.sin s / Real.sin d := by field_simp [hsin.ne']; linarith
  have hxu : x u = Real.sin (d - s) / Real.sin d := by
    rw [Real.sin_sub]
    field_simp [hsin.ne']
    rw [hss, hcs]
    ring
  have hsd : s ≤ d := by
    by_contra hlt
    push Not at hlt
    have hneg : Real.sin (d - s) < 0 := by
      rw [show d - s = -(s - d) from by ring, Real.sin_neg]
      exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have : x u < 0 := by rw [hxu]; exact div_neg_of_neg_of_pos hneg hsin
    linarith [hx.1 u]
  refine ⟨?_, hsd⟩
  ext z
  by_cases hzu : z = u
  · subst hzu; simp [sphArc, vtxPt, huv, hxu]
  · by_cases hzv : z = v
    · subst hzv; simp [sphArc, vtxPt, huv.symm, hxv]
    · have hz : z ∉ ({u, v} : Finset V) := by simp [hzu, hzv]
      simp [sphArc, vtxPt, hzu, hzv, hx.2.1 z hz]

lemma leaf_coord_zero {V : Type*} [Fintype V] [DecidableEq V] {K : SphComplex V}
    (hsym : ∀ u v, K.len u v = K.len v u) (hdiag : ∀ v, K.len v v = 0)
    (hlen : ∀ u v, u ≠ v → ({u, v} : Finset V) ∈ K.faces → 0 < K.len u v ∧ K.len u v < Real.pi)
    (hdown : ∀ σ ∈ K.faces, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ K.faces)
    {L : ℝ} (hL : 0 < L) {γ : ℝ → V → ℝ} (hγ : IsClosedGeodesic K L γ)
    {w u : V} (huw : u ≠ w) (hwu_face : ({w, u} : Finset V) ∈ K.faces)
    (hleaf : ∀ z : V, z ≠ w → ({w, z} : Finset V) ∈ K.faces → z = u) :
    ∀ t : ℝ, γ t w = 0 := by
  have hl := hlen w u huw.symm hwu_face
  set d := K.len w u
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2
  have hpd := posDef_pair hsym hdiag huw.symm hl
  have hcell_wu : ∀ {σ : Finset V}, σ ∈ K.faces → ∀ {x : V → ℝ}, x ∈ Cell K σ → 0 < x w →
      x ∈ Cell K {w, u} := by
    intro σ hσ x hx hxw
    refine ⟨hx.1, fun z hz => ?_, hx.2.2⟩
    have hzw : z ≠ w := fun h => hz (by simp [h])
    have hzu : z ≠ u := fun h => hz (by simp [h])
    by_contra hnz
    have hwσ : w ∈ σ := by by_contra h; linarith [hx.2.1 w h]
    have hzσ : z ∈ σ := by by_contra h; exact hnz (hx.2.1 z h)
    exact hzu (hleaf z hzw (hdown σ hσ {w, z}
      (fun a ha => by simp at ha; rcases ha with rfl | rfl <;> assumption) (by simp)))
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀⟩ := hne
  have htw_pos : 0 < γ t₀ w := by
    rcases hγ.2.1 t₀ with ⟨_, _, hx⟩
    exact lt_of_le_of_ne (hx.1 w) (Ne.symm ht₀)
  let F : ℝ → ℝ := fun t => γ t w / ∑ v : V, γ t v
  have hsum_pos : ∀ t : ℝ, 0 < ∑ v : V, γ t v := fun t => by
    rcases hγ.2.1 t with ⟨_, _, hx⟩; exact cell_sum_pos hx
  have hF_cont : Continuous F :=
    ((continuous_apply w).comp hγ.1).div
      (continuous_finsetSum _ fun v _ => (continuous_apply v).comp hγ.1)
      (fun t => (hsum_pos t).ne')
  have hF_per : ∀ n : ℤ, ∀ r : ℝ, F (r + n * L) = F r :=
    periodic_int fun r => by simp [F, hγ.2.2.1 r]
  obtain ⟨tm, _, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hL.le) hF_cont.continuousOn
  have hmax : ∀ t : ℝ, F t ≤ F tm := fun t => by
    set k : ℤ := ⌊t / L⌋
    have hk1 : (k : ℝ) * L ≤ t := by have := Int.floor_le (t / L); rwa [le_div_iff₀ hL] at this
    have hk2 : t < ((k : ℝ) + 1) * L := by
      have := Int.lt_floor_add_one (t / L); rwa [div_lt_iff₀ hL] at this
    rw [show t = (t - k * L) + k * L from by ring, hF_per k]
    exact hmax_Icc ⟨by linarith, by linarith⟩
  have hFtm_pos : 0 < F tm := (div_pos htw_pos (hsum_pos t₀)).trans_le (hmax t₀)
  have htm_w : 0 < γ tm w := by
    have := mul_pos hFtm_pos (hsum_pos tm)
    rwa [div_mul_cancel₀ _ (hsum_pos tm).ne'] at this
  have hγ_wu : ∀ t : ℝ, 0 < γ t w → γ t ∈ Cell K {w, u} := fun t hw => by
    rcases hγ.2.1 t with ⟨σ, hσ, hx⟩; exact hcell_wu hσ hx hw
  set sm := cellDist K (vtxPt w) (γ tm)
  have ⟨harc_m, hsm_le⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl (hγ_wu tm htm_w)
  have hsm_lt : sm < d := lt_of_le_of_ne hsm_le fun heq => by
    have : γ tm w = 0 := by
      rw [harc_m, show cellDist K (vtxPt w) (γ tm) = d from heq, sphArc_end _ _ hsin.ne',
        vtxPt_apply_ne huw.symm]
    linarith
  have hFt : ∀ r : ℝ, 0 < γ r w →
      F r = Real.sin (d - cellDist K (vtxPt w) (γ r)) /
        (Real.sin (d - cellDist K (vtxPt w) (γ r)) + Real.sin (cellDist K (vtxPt w) (γ r))) := by
    intro r hrw
    have ⟨ha, _⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl (hγ_wu r hrw)
    set sr := cellDist K (vtxPt w) (γ r)
    have hsum_r : ∑ v : V, γ r v = γ r w + γ r u := by
      rw [← Finset.sum_subset (Finset.subset_univ {w, u})
        (fun z _ hz => (hγ_wu r hrw).2.1 z hz), Finset.sum_pair huw.symm]
    have hrw_eq : γ r w = Real.sin (d - sr) / Real.sin d := by
      conv_lhs => rw [ha]; simp [sphArc, vtxPt, huw.symm, sr, d]
    have hru_eq : γ r u = Real.sin sr / Real.sin d := by
      conv_lhs => rw [ha]; simp [sphArc, vtxPt, huw, sr, d]
    show γ r w / ∑ v : V, γ r v = _
    rw [hsum_r, hrw_eq, hru_eq]; field_simp [hsin.ne']
  -- Exact chain lower bound via 1-Lipschitz leaf distance ψ
  let ψ : (V → ℝ) → ℝ := fun x => if 0 < x w then cellDist K (vtxPt w) x else d
  have hψ_step : ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ y ∈ Cell K σ,
      ψ y - ψ x ≤ cellDist K x y := by
    intro σ hσ x hx y hy
    have hww : vtxPt w ∈ Cell K {w, u} := vtxPt_mem_cell hdiag (by simp)
    by_cases hxw : 0 < x w
    · have hx' := hcell_wu hσ hx hxw
      by_cases hyw : 0 < y w
      · have hy' := hcell_wu hσ hy hyw
        simp only [ψ, hxw, hyw, ↓reduceIte]
        linarith [cellDist_triangle hsym hpd hww hx' hy']
      · have hyu : y = vtxPt u := by
          have hwσ : w ∈ σ := by by_contra h; linarith [hx.2.1 w h]
          refine eq_vtxPt_of_mem_singleton hdiag ⟨hy.1, fun z hz => ?_, hy.2.2⟩
          have hzu : z ≠ u := Finset.notMem_singleton.mp hz
          by_cases hzw : z = w
          · subst hzw; linarith [hy.1 z]
          · by_contra hnz
            have hzσ : z ∈ σ := by by_contra h; exact hnz (hy.2.1 z h)
            exact hzu (hleaf z hzw (hdown σ hσ {w, z}
              (fun a ha => by simp at ha; rcases ha with rfl | rfl <;> assumption) (by simp)))
        have hy' : y ∈ Cell K {w, u} := by rw [hyu]; exact vtxPt_mem_cell hdiag (by simp)
        have hdwu : d = cellDist K (vtxPt w) y := by
          rw [hyu, cellDist_vtxPt ⟨hl.1.le, hl.2.le⟩]
        simp only [ψ, hxw, hyw, ↓reduceIte]
        linarith [cellDist_triangle hsym hpd hww hx' hy']
    · by_cases hyw : 0 < y w
      · have hy' := hcell_wu hσ hy hyw
        have ⟨_, hle⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl hy'
        simp only [ψ, hxw, hyw, ↓reduceIte]
        linarith [cellDist_nonneg K x y]
      · simp only [ψ, hxw, hyw, ↓reduceIte, sub_self]
        exact cellDist_nonneg K x y
  have hψ_dist : ∀ x y : V → ℝ, (ChainLengths K x y).Nonempty →
      ψ y - ψ x ≤ sphDist K x y := by
    intro x y hne'
    refine le_csInf hne' ?_
    rintro _ ⟨m, p, rfl, rfl, hc, rfl⟩
    have htel := fin_sum_sub ψ m p
    rw [htel]
    exact Finset.sum_le_sum fun j _ => by
      obtain ⟨σ, hσ, ha, hb⟩ := hc j; exact hψ_step σ hσ _ ha _ hb
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 tm
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const ((continuous_apply w).comp hγ.1)) tm htm_w
  set ε := min δ ε₀ / 2
  have hε : 0 < ε := half_pos (lt_min hδ hε₀)
  have hside : ∀ t : ℝ, |t - tm| = ε →
      0 < γ t w ∧ cellDist K (vtxPt w) (γ t) = sm + ε := by
    intro t ht
    have hw : 0 < γ t w := hsub (show dist t tm < ε₀ by
      rw [Real.dist_eq, ht]
      exact (half_lt_self (lt_min hδ hε₀)).trans_le (min_le_right _ _))
    set s := cellDist K (vtxPt w) (γ t)
    have ⟨harc_t, hst_le⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl (hγ_wu t hw)
    have hs_ge : sm ≤ s := by
      have hle := hmax t
      rw [hFt t hw, hFt tm htm_w] at hle
      by_contra hslt; push Not at hslt
      have hd1 : 0 < Real.sin (d - s) + Real.sin s := by
        linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < d - s by linarith)
          (by linarith [cellDist_nonneg K (vtxPt w) (γ t)]),
          Real.sin_nonneg_of_nonneg_of_le_pi (cellDist_nonneg K (vtxPt w) (γ t)) (by linarith)]
      have hd2 : 0 < Real.sin (d - sm) + Real.sin sm := by
        linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < d - sm by linarith)
          (by linarith [cellDist_nonneg K (vtxPt w) (γ tm)]),
          Real.sin_nonneg_of_nonneg_of_le_pi (cellDist_nonneg K (vtxPt w) (γ tm)) (by linarith)]
      rw [div_le_div_iff₀ hd1 hd2] at hle
      have hdiff : Real.sin (d - s) * (Real.sin (d - sm) + Real.sin sm) -
          Real.sin (d - sm) * (Real.sin (d - s) + Real.sin s) =
          Real.sin d * Real.sin (sm - s) := by
        rw [Real.sin_sub d s, Real.sin_sub d sm, Real.sin_sub sm s]; ring
      have hpos : 0 < Real.sin d * Real.sin (sm - s) :=
        mul_pos hsin (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [cellDist_nonneg K (vtxPt w) (γ t), hl.2]))
      linarith
    have ⟨hne', hdeq⟩ := hloc tm t (by simp [hδ]) (by
      rw [ht]; exact (half_lt_self (lt_min hδ hε₀)).trans_le (min_le_left _ _))
    have hdeq' : sphDist K (γ tm) (γ t) = ε := by rwa [abs_sub_comm, ht] at hdeq
    have hlo : s - sm ≤ ε := by
      have := hψ_dist (γ tm) (γ t) hne'
      simp only [ψ, htm_w, hw, ↓reduceIte, hdeq'] at this
      exact this
    have hhi : ε ≤ s - sm := by
      have hcd : cellDist K (γ tm) (γ t) = |sm - s| := by
        conv_lhs => rw [harc_m, harc_t]
        exact cellDist_sphArc hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) (cellDist_vtxPt ⟨hl.1.le, hl.2.le⟩).symm hl.1 hl.2
          (cellDist_nonneg _ _ _) hsm_le (cellDist_nonneg _ _ _) hst_le
      have hle := sphDist_le_cellDist hwu_face (hγ_wu tm htm_w) (hγ_wu t hw)
      rw [hdeq', hcd, abs_of_nonpos (by linarith)] at hle
      linarith
    exact ⟨hw, by linarith⟩
  have ⟨hw1, hs1⟩ := hside (tm - ε) (by simp [abs_of_pos hε])
  have ⟨hw2, hs2⟩ := hside (tm + ε) (by simp [abs_of_pos hε])
  have heq12 : γ (tm - ε) = γ (tm + ε) := by
    have ⟨ha1, _⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl (hγ_wu (tm - ε) hw1)
    have ⟨ha2, _⟩ := eq_sphArc_of_mem_pair hsym hdiag huw.symm hl (hγ_wu (tm + ε) hw2)
    rw [ha1, ha2, hs1, hs2]
  have hd12 := (hloc (tm - ε) (tm + ε)
    (by simp [abs_of_pos hε]; exact (half_lt_self (lt_min hδ hε₀)).trans_le (min_le_left _ _))
    (by simp [abs_of_pos hε]; exact (half_lt_self (lt_min hδ hε₀)).trans_le (min_le_left _ _))).2
  have hle12 := sphDist_le_cellDist hwu_face (hγ_wu (tm - ε) hw1) (hγ_wu (tm + ε) hw2)
  rw [hd12, heq12, cellDist_self (hγ_wu (tm + ε) hw2),
    show (tm - ε) - (tm + ε) = -(2 * ε) from by ring, abs_neg, abs_of_pos (by linarith)] at hle12
  linarith

/-! ## Section 2: The 5-cycle `Y` of edge length `2π / 3` -/

abbrev VY := Fin 5

noncomputable def lenY : ℝ := 2 * Real.pi / 3

noncomputable def complexY : SphComplex VY where
  faces := {σ | (∃ a : VY, σ = {a}) ∨ (∃ a : VY, σ = {a, a + 1})}
  len a b := if a = b then 0 else lenY

lemma lenY_bounds : 0 < lenY ∧ lenY < Real.pi := by
  unfold lenY; constructor <;> linarith [Real.pi_pos]

lemma cos_lenY : Real.cos lenY = -1 / 2 := by
  unfold lenY
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 from by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

lemma sin_lenY : Real.sin lenY = Real.sqrt 3 / 2 := by
  unfold lenY
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 from by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

lemma fin5_add_one_ne (a : VY) : a + 1 ≠ a := by fin_cases a <;> intro h <;> cases h

lemma fin5_sub_one_ne (a : VY) : a - 1 ≠ a := by fin_cases a <;> intro h <;> cases h

lemma pair_mem_Y_iff {u v : VY} (huv : u ≠ v) :
    ({u, v} : Finset VY) ∈ complexY.faces ↔ v = u + 1 ∨ u = v + 1 := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · have : ({u, v} : Finset VY).card = 1 := by rw [ha]; simp
      rw [Finset.card_pair huv] at this; omega
    · have hu : u ∈ ({a, a + 1} : Finset VY) := ha ▸ by simp
      have hv : v ∈ ({a, a + 1} : Finset VY) := ha ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl huv
  · rintro (rfl | rfl)
    · exact Or.inr ⟨u, rfl⟩
    · exact Or.inr ⟨v, by rw [Finset.pair_comm]⟩

lemma valid_Y : IsValidSphComplex complexY := by
  have hsym : ∀ u v : VY, complexY.len u v = complexY.len v u := fun u v => by
    dsimp [complexY]; by_cases h : u = v <;> simp [h, eq_comm]
  have hdiag : ∀ v : VY, complexY.len v v = 0 := fun v => by simp [complexY]
  refine ⟨⟨{0}, Or.inl ⟨0, rfl⟩⟩, fun v => Or.inl ⟨v, rfl⟩, ?_, ?_, hsym, hdiag, ?_, ?_⟩
  · rintro σ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> simp
  · rintro σ (⟨a, rfl⟩ | ⟨a, rfl⟩) τ hτ hne
    · rw [Finset.subset_singleton_iff.mp hτ |> (·.resolve_left hne.ne_empty)]
      exact Or.inl ⟨a, rfl⟩
    · by_cases h1 : τ.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1; exact Or.inl ⟨b, rfl⟩
      · have hle := Finset.card_le_card hτ
        have hcp : ({a, a + 1} : Finset VY).card = 2 := Finset.card_pair (fin5_add_one_ne a).symm
        have hpos := Finset.one_le_card.mpr hne
        have heq : τ = {a, a + 1} := Finset.eq_of_subset_of_card_le hτ (by omega)
        exact Or.inr ⟨a, heq⟩
  · intro u v huv _; dsimp [complexY]; rw [if_neg huv]; exact lenY_bounds
  · rintro σ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.ext fun u v => by simp [gramMatrix, hsym u.1 v.1]) fun x hx => ?_
      have hne : x ⟨a, Finset.mem_singleton_self a⟩ ≠ 0 := fun h0 => hx (funext fun ⟨u, hu⟩ => by
        cases Finset.mem_singleton.mp hu; exact h0)
      simp only [star_trivial, dotProduct, Matrix.mulVec, sum_coe_singleton, gramMatrix, hdiag,
        Real.cos_zero, one_mul]
      exact mul_self_pos.mpr hne
    · exact posDef_pair (K := complexY) hsym hdiag (fin5_add_one_ne a).symm
        (by dsimp [complexY]; rw [if_neg (fin5_add_one_ne a).symm]; exact lenY_bounds)

lemma connected_Y : IsConnected (Carrier complexY) := by
  refine isConnected_carrier_of_edges valid_Y 0 fun v => ?_
  have hedge : ∀ a : VY, ({a, a + 1} : Finset VY) ∈ complexY.faces := fun a => Or.inr ⟨a, rfl⟩
  let R : VY → VY → Prop := fun a b => ({a, b} : Finset VY) ∈ complexY.faces
  have h1 : Relation.ReflTransGen R 0 1 := Relation.ReflTransGen.single (hedge 0)
  have h2 : Relation.ReflTransGen R 0 2 := h1.tail (hedge 1)
  have h3 : Relation.ReflTransGen R 0 3 := h2.tail (hedge 2)
  have h4 : Relation.ReflTransGen R 0 4 := h3.tail (hedge 3)
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

lemma card_le_two_Y {σ : Finset VY} (hσ : σ ∈ complexY.faces) : σ.card ≤ 2 := by
  rcases hσ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp
  · exact Finset.card_insert_le _ _

lemma sphDist_arc_Y (a ε : VY) (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ lenY) :
    sphDist complexY (vtxPt a) (sphArc (vtxPt a) (vtxPt (a + ε)) lenY s) = s := by
  have hsym := valid_Y.2.2.2.2.1
  have hdiag := valid_Y.2.2.2.2.2.1
  have hface : ({a, a + ε} : Finset VY) ∈ complexY.faces := by
    rcases hε with rfl | rfl
    · exact Or.inr ⟨a, rfl⟩
    · exact Or.inr ⟨a + -1, by rw [Finset.pair_comm]; simp⟩
  have hne : a ≠ a + ε := by
    rcases hε with rfl | rfl
    · exact (fin5_add_one_ne a).symm
    · intro h; exact fin5_sub_one_ne a (by simpa [sub_eq_add_neg] using h.symm)
  have hpd := valid_Y.2.2.2.2.2.2.2 _ hface
  have hlen : complexY.len a (a + ε) = lenY := by dsimp [complexY]; rw [if_neg hne]
  have hd : lenY = cellDist complexY (vtxPt a) (vtxPt (a + ε)) := by
    rw [cellDist_vtxPt (by rw [hlen]; exact ⟨lenY_bounds.1.le, lenY_bounds.2.le⟩), hlen]
  have ha : vtxPt a ∈ Cell complexY {a, a + ε} := vtxPt_mem_cell hdiag (by simp)
  have hb : vtxPt (a + ε) ∈ Cell complexY {a, a + ε} := vtxPt_mem_cell hdiag (by simp)
  have hz := sphArc_mem_cell hsym hpd ha hb hd lenY_bounds.1 lenY_bounds.2 hs0 hsb
  have hcd := cellDist_sphArc_left hsym hpd ha hb hd lenY_bounds.1 lenY_bounds.2 hs0 hsb
  refine le_antisymm ((sphDist_le_cellDist hface ha hz).trans_eq hcd) ?_
  -- 1-Lipschitz potential: distance from vtxPt a capped at lenY
  let ψ : (VY → ℝ) → ℝ := fun x => if 0 < x a then cellDist complexY (vtxPt a) x else lenY
  have hψ_step : ∀ σ ∈ complexY.faces, ∀ x ∈ Cell complexY σ, ∀ y ∈ Cell complexY σ,
      ψ y - ψ x ≤ cellDist complexY x y := by
    intro σ hσ x hx y hy
    rcases hσ with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [eq_vtxPt_of_mem_singleton hdiag hx, eq_vtxPt_of_mem_singleton hdiag hy, sub_self]
      exact cellDist_nonneg _ _ _
    · have hcne := (fin5_add_one_ne c).symm
      have hcpd := valid_Y.2.2.2.2.2.2.2 {c, c + 1} (Or.inr ⟨c, rfl⟩)
      by_cases haσ : a ∈ ({c, c + 1} : Finset VY)
      · have hav : vtxPt a ∈ Cell complexY {c, c + 1} := vtxPt_mem_cell hdiag haσ
        have hle_b : ∀ w ∈ Cell complexY {c, c + 1}, cellDist complexY (vtxPt a) w ≤ lenY := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at haσ
          rcases haσ with rfl | rfl
          · have hcl : complexY.len a (a + 1) = lenY := by dsimp [complexY]; rw [if_neg hcne]
            exact hcl ▸ (eq_sphArc_of_mem_pair (K := complexY) hsym hdiag hcne
              (by rw [hcl]; exact lenY_bounds) hw).2
          · have hw' : w ∈ Cell complexY {c + 1, c} := by rwa [Finset.pair_comm]
            have hcl : complexY.len (c + 1) c = lenY := by dsimp [complexY]; rw [if_neg hcne.symm]
            exact hcl ▸ (eq_sphArc_of_mem_pair (K := complexY) hsym hdiag hcne.symm
              (by rw [hcl]; exact lenY_bounds) hw').2
        have heq_b : ∀ w ∈ Cell complexY {c, c + 1}, ¬ (0 < w a) →
            cellDist complexY (vtxPt a) w = lenY := by
          intro w hw hnw
          have hwa : w a = 0 := le_antisymm (not_lt.mp hnw) (hw.1 a)
          obtain ⟨b, hbne, hpair⟩ : ∃ b : VY, a ≠ b ∧ ({c, c + 1} : Finset VY) = {a, b} := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at haσ
            rcases haσ with rfl | rfl
            · exact ⟨a + 1, hcne, rfl⟩
            · exact ⟨c, hcne.symm, Finset.pair_comm _ _⟩
          have hwb : w = vtxPt b := eq_vtxPt_of_mem_singleton hdiag ⟨hw.1, fun z hz => by
            have hzb : z ≠ b := Finset.notMem_singleton.mp hz
            by_cases hza : z = a
            · exact hza ▸ hwa
            · exact hw.2.1 z (by rw [hpair]; simp [hza, hzb]), hw.2.2⟩
          have hcl : complexY.len a b = lenY := by dsimp [complexY]; rw [if_neg hbne]
          rw [hwb, cellDist_vtxPt (by rw [hcl]; exact ⟨lenY_bounds.1.le, lenY_bounds.2.le⟩), hcl]
        by_cases hxa : 0 < x a <;> by_cases hya : 0 < y a <;>
          simp only [ψ, hxa, hya, ↓reduceIte]
        · linarith [cellDist_triangle hsym hcpd hav hx hy]
        · rw [← heq_b y hy hya]; linarith [cellDist_triangle hsym hcpd hav hx hy]
        · linarith [hle_b y hy, cellDist_nonneg complexY x y]
        · linarith [cellDist_nonneg complexY x y]
      · have hxa : ¬ (0 < x a) := by rw [hx.2.1 a haσ]; norm_num
        have hya : ¬ (0 < y a) := by rw [hy.2.1 a haσ]; norm_num
        simp only [ψ, hxa, hya, ↓reduceIte, sub_self]
        exact cellDist_nonneg _ _ _
  refine le_csInf ⟨_, chainLengths_single hface ha hz⟩ ?_
  rintro _ ⟨m, p, hp0, hpl, hc, rfl⟩
  have htel := fin_sum_sub ψ m p
  have hψ0 : ψ (p 0) = 0 := by
    rw [hp0]; simp [ψ, vtxPt_apply_self, cellDist_self ha]
  have hψl : ψ (p (Fin.last m)) = s := by
    rw [hpl]; dsimp [ψ]
    split_ifs with hza
    · exact hcd
    · by_cases hsb' : s = lenY
      · exact hsb'.symm
      · exfalso; apply hza
        have hsin : 0 < Real.sin lenY := Real.sin_pos_of_pos_of_lt_pi lenY_bounds.1 lenY_bounds.2
        have hsp : 0 < Real.sin (lenY - s) := Real.sin_pos_of_pos_of_lt_pi
          (sub_pos.mpr (lt_of_le_of_ne hsb hsb'))
          (by linarith [lenY_bounds.2])
        simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_self,
          vtxPt_apply_ne hne, mul_one, mul_zero, add_zero]
        exact div_pos hsp hsin
  linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    let ⟨σ, hσ, h1, h2⟩ := hc j; hψ_step σ hσ _ h1 _ h2]

lemma mem_carrier_Y_near_vtx {a : VY} {x : VY → ℝ} (hx : x ∈ Carrier complexY) (hxa : 0 < x a) :
    x = vtxPt a ∨ ∃ ε : VY, (ε = 1 ∨ ε = -1) ∧ ∃ s : ℝ, 0 < s ∧ s < lenY ∧
      x = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s := by
  have hsym := valid_Y.2.2.2.2.1
  have hdiag := valid_Y.2.2.2.2.2.1
  have hsin : 0 < Real.sin lenY := Real.sin_pos_of_pos_of_lt_pi lenY_bounds.1 lenY_bounds.2
  rcases hx with ⟨σ, ⟨c, rfl⟩ | ⟨c, rfl⟩, hx⟩
  · have hca : a = c := by
      by_contra h; linarith [hx.2.1 a (Finset.notMem_singleton.mpr h)]
    subst hca; exact Or.inl (eq_vtxPt_of_mem_singleton hdiag hx)
  · have haσ : a ∈ ({c, c + 1} : Finset VY) := by by_contra h; linarith [hx.2.1 a h]
    obtain ⟨ε, hε, hpair⟩ : ∃ ε : VY, (ε = 1 ∨ ε = -1) ∧
        ({c, c + 1} : Finset VY) = {a, a + ε} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at haσ
      rcases haσ with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨-1, Or.inr rfl, by rw [Finset.pair_comm]; simp⟩
    rw [hpair] at hx
    have hne : a ≠ a + ε := by
      rcases hε with rfl | rfl
      · exact (fin5_add_one_ne a).symm
      · intro h; exact fin5_sub_one_ne a (by simpa [sub_eq_add_neg] using h.symm)
    have hcl : complexY.len a (a + ε) = lenY := by dsimp [complexY]; rw [if_neg hne]
    have ⟨harc, hsle⟩ := eq_sphArc_of_mem_pair (K :=
        complexY) hsym hdiag hne (by rw [hcl]; exact lenY_bounds) hx
    rw [hcl] at harc hsle
    set s := cellDist complexY (vtxPt a) x
    by_cases hs0 : s = 0
    · left; rw [harc, hs0, sphArc_zero _ _ hsin.ne']
    · have hsp : 0 < s := lt_of_le_of_ne (cellDist_nonneg _ _ _) (Ne.symm hs0)
      have hslt : s < lenY := lt_of_le_of_ne hsle fun heq => by
        have : x a = 0 := by
          rw [harc, heq, sphArc_end _ _ hsin.ne', vtxPt_apply_ne hne]
        linarith
      exact Or.inr ⟨ε, hε, s, hsp, hslt, harc⟩

lemma arc_step_Y {L : ℝ} {γ : ℝ → VY → ℝ} (hγ : IsClosedGeodesic complexY L γ)
    (a ε : VY) (hε : ε = 1 ∨ ε = -1) (t₀ r₀ : ℝ) (hr₀ : 0 < r₀) (hrb : r₀ ≤ lenY)
    (hinit : ∀ s ∈ Set.Icc 0 r₀, γ (t₀ + s) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s) :
    ∀ s ∈ Set.Icc 0 lenY, γ (t₀ + s) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s := by
  have hsym := valid_Y.2.2.2.2.1
  have hdiag := valid_Y.2.2.2.2.2.1
  have hsin : 0 < Real.sin lenY := Real.sin_pos_of_pos_of_lt_pi lenY_bounds.1 lenY_bounds.2
  have hne : a ≠ a + ε := by
    rcases hε with rfl | rfl
    · exact (fin5_add_one_ne a).symm
    · intro h; exact fin5_sub_one_ne a (by simpa [sub_eq_add_neg] using h.symm)
  have hface : ({a, a + ε} : Finset VY) ∈ complexY.faces := by
    rcases hε with rfl | rfl
    · exact Or.inr ⟨a, rfl⟩
    · exact Or.inr ⟨a + -1, by rw [Finset.pair_comm]; simp⟩
  have hpd := valid_Y.2.2.2.2.2.2.2 _ hface
  have hcl : complexY.len a (a + ε) = lenY := by dsimp [complexY]; rw [if_neg hne]
  have hd : lenY = cellDist complexY (vtxPt a) (vtxPt (a + ε)) := by
    rw [cellDist_vtxPt (by rw [hcl]; exact ⟨lenY_bounds.1.le, lenY_bounds.2.le⟩), hcl]
  let S : Set ℝ := {r ∈ Set.Icc 0 lenY |
    ∀ s ∈ Set.Icc 0 r, γ (t₀ + s) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s}
  have hr₀S : r₀ ∈ S := ⟨⟨hr₀.le, hrb⟩, hinit⟩
  have hbdd : BddAbove S := ⟨lenY, fun _ hr => hr.1.2⟩
  set rm := sSup S
  have hrm0 : r₀ ≤ rm := le_csSup hbdd hr₀S
  have hrmb : rm ≤ lenY := csSup_le ⟨r₀, hr₀S⟩ fun _ hr => hr.1.2
  have hrmS : rm ∈ S := by
    refine ⟨⟨by linarith, hrmb⟩, fun s hs => ?_⟩
    by_cases hsr : s < rm
    · obtain ⟨r, hrS, hsr'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ hsr
      exact hrS.2 s ⟨hs.1, hsr'.le⟩
    · have hseq : s = rm := le_antisymm hs.2 (not_lt.mp hsr)
      subst hseq
      have hlim : Filter.Tendsto (fun n : ℕ => rm - rm / (n + 2 : ℝ))
          Filter.atTop (nhds rm) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
      have heq_n : ∀ n : ℕ, γ (t₀ + (rm - rm / (n + 2 : ℝ))) =
          sphArc (vtxPt a) (vtxPt (a + ε)) lenY (rm - rm / (n + 2 : ℝ)) := fun n => by
        have hpos : 0 < rm / (n + 2 : ℝ) := div_pos (by linarith) (by positivity)
        have hlt : rm - rm / (n + 2 : ℝ) < rm := by linarith
        have hge : 0 ≤ rm - rm / (n + 2 : ℝ) := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          rw [sub_nonneg]; exact div_le_self (by linarith) (by linarith)
        obtain ⟨r, hrS, hr'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ hlt
        exact hrS.2 _ ⟨hge, hr'.le⟩
      have ht1 : Filter.Tendsto (fun n : ℕ => γ (t₀ + (rm - rm / (n + 2 : ℝ))))
          Filter.atTop (nhds (γ (t₀ + rm))) :=
        (hγ.1.comp (continuous_const.add continuous_id)).continuousAt.tendsto.comp hlim
      have ht2 : Filter.Tendsto
          (fun n : ℕ => sphArc (vtxPt a) (vtxPt (a + ε)) lenY (rm - rm / (n + 2 : ℝ)))
          Filter.atTop (nhds (sphArc (vtxPt a) (vtxPt (a + ε)) lenY rm)) :=
        (continuous_sphArc _ _ _).continuousAt.tendsto.comp hlim
      exact tendsto_nhds_unique ht1 (by simpa only [heq_n] using ht2)
  suffices hrm_eq : rm = lenY by exact (hrm_eq ▸ hrmS).2
  by_contra hlt_ne
  have hlt : rm < lenY := lt_of_le_of_ne hrmb hlt_ne
  have hrm_pos : 0 < rm := lt_of_lt_of_le hr₀ hrm0
  have hpos_a : 0 < γ (t₀ + rm) a := by
    rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩]
    simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_self,
      vtxPt_apply_ne hne, mul_one, mul_zero, add_zero]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [lenY_bounds.2])) hsin
  have hpos_b : 0 < γ (t₀ + rm) (a + ε) := by
    rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩]
    simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_self,
      vtxPt_apply_ne hne.symm, mul_one, mul_zero, zero_add]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hrm_pos (by linarith [lenY_bounds.2])) hsin
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 (t₀ + rm)
  have hopen : IsOpen {t : ℝ | 0 < γ t a ∧ 0 < γ t (a + ε)} :=
    (isOpen_lt continuous_const ((continuous_apply a).comp hγ.1)).inter
      (isOpen_lt continuous_const ((continuous_apply (a + ε)).comp hγ.1))
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp hopen (t₀ + rm) ⟨hpos_a, hpos_b⟩
  set h := min (min δ η) (min rm (lenY - rm)) / 2
  have hh : 0 < h := half_pos (lt_min (lt_min hδ hη) (lt_min hrm_pos (sub_pos.mpr hlt)))
  have hhδ : h < δ :=
      (half_lt_self (lt_min (lt_min hδ hη) (lt_min hrm_pos (sub_pos.mpr hlt)))).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hhη : h < η :=
      (half_lt_self (lt_min (lt_min hδ hη) (lt_min hrm_pos (sub_pos.mpr hlt)))).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hhrm : h < rm :=
      (half_lt_self (lt_min (lt_min hδ hη) (lt_min hrm_pos (sub_pos.mpr hlt)))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hhlen : h < lenY - rm :=
    (half_lt_self (lt_min (lt_min hδ hη) (lt_min hrm_pos (sub_pos.mpr hlt)))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hstep : ∀ u ∈ Set.Ioc 0 h,
      γ (t₀ + (rm + u)) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY (rm + u) := by
    intro u ⟨hu0, huh⟩
    have ⟨hwa, hwb⟩ := hsub (show dist (t₀ + (rm + u)) (t₀ + rm) < η by
      rw [Real.dist_eq, show t₀ + (rm + u) - (t₀ + rm) = u from by ring, abs_of_pos hu0]
      linarith)
    have hcell : γ (t₀ + (rm + u)) ∈ Cell complexY {a, a + ε} := by
      rcases mem_carrier_Y_near_vtx (hγ.2.1 (t₀ + (rm + u))) hwa with heq | ⟨ε', hε', s', hs'0,
          hs'b, heq⟩
      · exfalso; rw [heq, vtxPt_apply_ne hne.symm] at hwb; linarith
      · have hεeq : ε' = ε := by
          by_contra hne'
          have hne2 : a + ε ≠ a + ε' := fun h => hne' (add_left_cancel h.symm)
          rw [heq] at hwb
          simp [sphArc, vtxPt, hne.symm, hne2] at hwb
        subst hεeq; rw [heq]
        exact sphArc_mem_cell hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2 hs'0.le hs'b.le
    have ⟨harc, hsle⟩ := eq_sphArc_of_mem_pair (K :=
        complexY) hsym hdiag hne (by rw [hcl]; exact lenY_bounds) hcell
    rw [hcl] at harc hsle
    set s' := cellDist complexY (vtxPt a) (γ (t₀ + (rm + u)))
    have hs'0 : 0 ≤ s' := cellDist_nonneg _ _ _
    -- Compare distances to γ (t₀ + rm) and γ (t₀ + (rm - u))
    have hd1 : u ≤ |rm - s'| := by
      have h1 := (hloc (t₀ + rm) (t₀ + (rm + u)) (by simp [hδ])
        (by rw [show t₀ + (rm + u) - (t₀ + rm) = u from by ring, abs_of_pos hu0]; linarith)).2
      have hrm_c : γ (t₀ + rm) ∈ Cell complexY {a, a + ε} := by
        rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩]
        exact sphArc_mem_cell hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2 hrm_pos.le hlt.le
      have h2 := sphDist_le_cellDist hface hrm_c hcell
      have h3 : cellDist complexY (γ (t₀ + rm)) (γ (t₀ + (rm + u))) = |rm - s'| := by
        conv_lhs => rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩, harc]
        exact cellDist_sphArc hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2
          hrm_pos.le hlt.le hs'0 hsle
      rw [h1, h3, show (t₀ + rm) - (t₀ + (rm + u)) = -u from by ring, abs_neg,
        abs_of_pos hu0] at h2
      exact h2
    have hd2 : 2 * u ≤ |(rm - u) - s'| := by
      have h1 := (hloc (t₀ + (rm - u)) (t₀ + (rm + u))
        (by rw [show t₀ + (rm - u) - (t₀ + rm) = -u from by ring, abs_neg,
            abs_of_pos hu0]; linarith)
        (by rw [show t₀ + (rm + u) - (t₀ + rm) = u from by ring, abs_of_pos hu0]; linarith)).2
      have hrmu_c : γ (t₀ + (rm - u)) ∈ Cell complexY {a, a + ε} := by
        rw [hrmS.2 (rm - u) ⟨by linarith, by linarith⟩]
        exact sphArc_mem_cell hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2 (by linarith) (by
              linarith)
      have h2 := sphDist_le_cellDist hface hrmu_c hcell
      have h3 : cellDist complexY (γ (t₀ + (rm - u))) (γ (t₀ + (rm + u))) = |(rm - u) - s'| := by
        conv_lhs => rw [hrmS.2 (rm - u) ⟨by linarith, by linarith⟩, harc]
        exact cellDist_sphArc hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2
          (by linarith) (by linarith) hs'0 hsle
      rw [h1, h3, show (t₀ + (rm - u)) - (t₀ + (rm + u)) = -(2 * u) from by ring,
        abs_neg, abs_of_pos (by linarith)] at h2
      exact h2
    have hd3 : |s' - rm| ≤ u := by
      have hs'eq : sphDist complexY (vtxPt a) (γ (t₀ + (rm + u))) = s' := by
        conv_lhs => rw [harc]
        exact sphDist_arc_Y a ε hε hs'0 hsle
      have hrmeq : sphDist complexY (vtxPt a) (γ (t₀ + rm)) = rm := by
        rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩]
        exact sphDist_arc_Y a ε hε hrm_pos.le hlt.le
      have ⟨hne12, h12⟩ := hloc (t₀ + rm) (t₀ + (rm + u)) (by simp [hδ])
        (by rw [show t₀ + (rm + u) - (t₀ + rm) = u from by ring, abs_of_pos hu0]; linarith)
      rw [show (t₀ + rm) - (t₀ + (rm + u)) = -u from by ring, abs_neg, abs_of_pos hu0] at h12
      have hrm_cell : γ (t₀ + rm) ∈ Cell complexY {a, a + ε} := by
        rw [hrmS.2 rm ⟨hrm_pos.le, le_rfl⟩]
        exact sphArc_mem_cell hsym hpd (vtxPt_mem_cell hdiag (by simp))
          (vtxPt_mem_cell hdiag (by simp)) hd lenY_bounds.1 lenY_bounds.2 hrm_pos.le hlt.le
      have hne_a1 : (ChainLengths complexY (vtxPt a) (γ (t₀ + rm))).Nonempty :=
        ⟨_, chainLengths_single hface (vtxPt_mem_cell hdiag (by simp)) hrm_cell⟩
      have hne_a2 : (ChainLengths complexY (vtxPt a) (γ (t₀ + (rm + u)))).Nonempty :=
        ⟨_, chainLengths_single hface (vtxPt_mem_cell hdiag (by simp)) hcell⟩
      have ht1 := sphDist_triangle hne_a1 hne12
      have ht2 := sphDist_triangle hne_a2 ⟨_, chainLengths_symm_mem hsym hne12.choose_spec⟩
      rw [sphDist_symm hsym (γ (t₀ + (rm + u))) (γ (t₀ + rm))] at ht2
      rw [abs_le]; constructor <;> linarith
    have hs'_val : s' = rm + u := by
      rcases abs_cases (s' - rm) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : rm - s' ≤ 0 := by linarith
        rw [abs_of_nonpos this] at hd1
        linarith
      · have hsr : s' = rm - u := by
          have : 0 ≤ rm - s' := by linarith
          rw [abs_of_nonneg this] at hd1
          linarith
        rw [hsr, sub_self, abs_zero] at hd2
        linarith
    rw [harc, hs'_val]
  have hmem : rm + h ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, fun s hs => ?_⟩
    by_cases hsr : s ≤ rm
    · exact hrmS.2 s ⟨hs.1, hsr⟩
    · push Not at hsr
      simpa [add_sub_cancel] using hstep (s - rm) ⟨by linarith, by linarith [hs.2]⟩
  linarith [le_csSup hbdd hmem]

lemma start_from_vtx_Y {L : ℝ} {γ : ℝ → VY → ℝ} (hγ : IsClosedGeodesic complexY L γ)
    (a : VY) (t₀ : ℝ) (ht₀ : γ t₀ = vtxPt a) :
    ∃ ε : VY, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Set.Icc 0 lenY, γ (t₀ + s) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s := by
  have hsin : 0 < Real.sin lenY := Real.sin_pos_of_pos_of_lt_pi lenY_bounds.1 lenY_bounds.2
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 t₀
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const ((continuous_apply a).comp hγ.1)) t₀
    (by show 0 < γ t₀ a; rw [ht₀, vtxPt_apply_self]; norm_num)
  set r₀ := min (min δ η) lenY / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min (lt_min hδ hη) lenY_bounds.1)
  have hrδ : r₀ < δ := (half_lt_self (lt_min (lt_min hδ hη) lenY_bounds.1)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hrη : r₀ < η := (half_lt_self (lt_min (lt_min hδ hη) lenY_bounds.1)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hrb : r₀ < lenY := (half_lt_self (lt_min (lt_min hδ hη) lenY_bounds.1)).trans_le
    (min_le_right _ _)
  have hpt : ∀ s ∈ Set.Ioc 0 r₀, ∃ ε : VY, (ε = 1 ∨ ε = -1) ∧
      γ (t₀ + s) = sphArc (vtxPt a) (vtxPt (a + ε)) lenY s := by
    intro s ⟨hs0, hsr⟩
    have hwa : 0 < γ (t₀ + s) a := hsub (show dist (t₀ + s) t₀ < η by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs0]; linarith)
    have hd := (hloc t₀ (t₀ + s) (by simp [hδ])
      (by rw [add_sub_cancel_left, abs_of_pos hs0]; linarith)).2
    rw [ht₀, show t₀ - (t₀ + s) = -s from by ring, abs_neg, abs_of_pos hs0] at hd
    rcases mem_carrier_Y_near_vtx (hγ.2.1 (t₀ + s)) hwa with heq | ⟨ε, hε, s', hs'0, hs'b, heq⟩
    · exfalso
      rw [heq] at hd
      have : sphDist complexY (vtxPt a) (vtxPt a) = 0 :=
        le_antisymm (csInf_le (bddBelow_chainLengths _ _ _) (chainLengths_refl _ _))
          (le_csInf ⟨0, chainLengths_refl _ _⟩ fun _ => chainLengths_nonneg)
      linarith
    · rw [heq, sphDist_arc_Y a ε hε hs'0.le hs'b.le] at hd
      exact ⟨ε, hε, hd ▸ heq⟩
  obtain ⟨ε₀, hε₀, hpt₀⟩ := hpt r₀ ⟨hr₀, le_rfl⟩
  refine ⟨ε₀, hε₀, arc_step_Y hγ a ε₀ hε₀ t₀ r₀ hr₀ hrb.le fun s ⟨hs0, hsr⟩ => ?_⟩
  by_cases hs : s = 0
  · subst hs; simp [ht₀, sphArc_zero _ _ hsin.ne']
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    obtain ⟨ε, hε, heq⟩ := hpt s ⟨hsp, hsr⟩
    by_cases hεeq : ε = ε₀
    · exact hεeq ▸ heq
    · -- Connectedness of (0, r₀]: γ (t₀ + u) (a + ε₀) > 0 vs = 0
      exfalso
      have hconn : IsPreconnected (Set.Ioc (0 : ℝ) r₀) := isPreconnected_Ioc
      let U₁ : Set ℝ := {u | 0 < γ (t₀ + u) (a + ε₀)}
      let U₂ : Set ℝ := {u | 0 < γ (t₀ + u) (a + (-ε₀))}
      have hεneg : ε = -ε₀ := by
        rcases hε₀ with rfl | rfl <;> rcases hε with rfl | rfl
        · exact absurd rfl hεeq
        · rfl
        · simp
        · exact absurd rfl hεeq
      have hopen1 : IsOpen U₁ :=
        isOpen_lt continuous_const ((continuous_apply _).comp (hγ.1.comp (continuous_const.add
            continuous_id)))
      have hopen2 : IsOpen U₂ :=
        isOpen_lt continuous_const ((continuous_apply _).comp (hγ.1.comp (continuous_const.add
            continuous_id)))
      have hne_pm : a + ε₀ ≠ a + (-ε₀) := by
        rcases hε₀ with rfl | rfl <;> fin_cases a <;> intro h <;> cases h
      have hne_a1 : a ≠ a + ε₀ := by
        rcases hε₀ with rfl | rfl <;> fin_cases a <;> intro h <;> cases h
      have hne_a2 : a ≠ a + (-ε₀) := by
        rcases hε₀ with rfl | rfl <;> fin_cases a <;> intro h <;> cases h
      have hcov : Set.Ioc 0 r₀ ⊆ U₁ ∪ U₂ := fun u hu => by
        obtain ⟨εu, hεu, hu_eq⟩ := hpt u hu
        have hspu : 0 < Real.sin u / Real.sin lenY :=
          div_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, hrb, lenY_bounds.2])) hsin
        by_cases he : εu = ε₀
        · left; show 0 < γ (t₀ + u) (a + ε₀)
          rw [hu_eq, he]; simp [sphArc, vtxPt, hne_a1.symm, hspu]
        · have he' : εu = -ε₀ := by
            rcases hε₀ with rfl | rfl <;> rcases hεu with rfl | rfl <;> simp_all
          right; show 0 < γ (t₀ + u) (a + (-ε₀))
          rw [hu_eq, he']; simp [sphArc, vtxPt, hne_a2.symm, hspu]
      have hn1 : (Set.Ioc 0 r₀ ∩ U₁).Nonempty := ⟨r₀, ⟨hr₀, le_rfl⟩, by
        show 0 < γ (t₀ + r₀) (a + ε₀); rw [hpt₀]
        simp [sphArc, vtxPt, hne_a1.symm,
          div_pos (Real.sin_pos_of_pos_of_lt_pi hr₀ (by linarith [lenY_bounds.2])) hsin]⟩
      have hn2 : (Set.Ioc 0 r₀ ∩ U₂).Nonempty := ⟨s, ⟨hsp, hsr⟩, by
        show 0 < γ (t₀ + s) (a + (-ε₀)); rw [heq, hεneg]
        simp [sphArc, vtxPt, hne_a2.symm,
          div_pos (Real.sin_pos_of_pos_of_lt_pi hsp (by linarith [lenY_bounds.2])) hsin]⟩
      obtain ⟨u, hu, hu1, hu2⟩ := hconn U₁ U₂ hopen1 hopen2 hcov hn1 hn2
      obtain ⟨εu, hεu, hu_eq⟩ := hpt u hu
      by_cases he : εu = ε₀
      · have : γ (t₀ + u) (a + (-ε₀)) = 0 := by
          rw [hu_eq, he]; simp [sphArc, vtxPt, hne_a2.symm, hne_pm.symm]
        linarith [show 0 < γ (t₀ + u) (a + (-ε₀)) from hu2]
      · have he' : εu = -ε₀ := by
          rcases hε₀ with rfl | rfl <;> rcases hεu with rfl | rfl <;> simp_all
        have : γ (t₀ + u) (a + ε₀) = 0 := by
          rw [hu_eq, he']; simp [sphArc, vtxPt, hne_a1.symm, hne_pm]
        linarith [show 0 < γ (t₀ + u) (a + ε₀) from hu1]

lemma hasSystoleGtTwoPi_Y : HasSystoleGtTwoPi complexY := by
  intro L γ hL hγ
  have hsin : 0 < Real.sin lenY := Real.sin_pos_of_pos_of_lt_pi lenY_bounds.1 lenY_bounds.2
  -- First find a time t₀ where γ hits a vertex
  obtain ⟨t₀, a₀, ht₀⟩ : ∃ (t₀ : ℝ) (a₀ : VY), γ t₀ = vtxPt a₀ := by
    obtain ⟨a, ha⟩ : ∃ a : VY, 0 < γ 0 a := by
      rcases hγ.2.1 0 with ⟨_, _, hx⟩
      by_contra h; push Not at h
      have : ∑ v : VY, γ 0 v ≤ 0 := Finset.sum_nonpos fun v _ => h v
      linarith [cell_sum_pos hx]
    rcases mem_carrier_Y_near_vtx (hγ.2.1 0) ha with heq | ⟨ε, hε, s₀, hs₀, hsb, heq⟩
    · exact ⟨0, a, heq⟩
    · -- Either γ moves forward or backward along the edge {a, a + ε} to hit a vertex
      have hne : a ≠ a + ε := by
        rcases hε with rfl | rfl <;> fin_cases a <;> intro h <;> cases h
      let γ' : ℝ → VY → ℝ := fun t => γ (t + (-s₀))
      -- Simple compactness: if γ never hits any vertex, γ stays in one open edge, impossible
      by_contra hno; push Not at hno
      let E : VY → Set (VY → ℝ) := fun c =>
        {x | 0 < x c ∧ 0 < x (c + 1) ∧ ∀ z : VY, z ≠ c → z ≠ c + 1 → x z = 0}
      have hopenE : ∀ c : VY, IsOpen {t : ℝ | γ t ∈ E c} := fun c => by
        have hsub : {t : ℝ | γ t ∈ E c} = {t : ℝ | 0 < γ t c ∧ 0 < γ t (c + 1)} := by
          ext t; refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun z hz1 hz2 => ?_⟩⟩
          rcases hγ.2.1 t with ⟨σ, ⟨b, rfl⟩ | ⟨b, rfl⟩, hx⟩
          · have : c = b := by by_contra h; linarith [hx.2.1 c (by simp [h])]
            subst this; linarith [hx.2.1 (c + 1) (by simp [fin5_add_one_ne c])]
          · have hc : c ∈ ({b, b + 1} : Finset VY) := by by_contra h; linarith [hx.2.1 c h]
            have hc1 : c + 1 ∈ ({b, b + 1} : Finset VY) :=
                by by_contra h; linarith [hx.2.1 (c + 1) h]
            have hcb : b = c := by
              fin_cases b <;> fin_cases c <;> simp_all
            subst hcb; exact hx.2.1 z (by simp [hz1, hz2])
        rw [hsub]
        exact (isOpen_lt continuous_const ((continuous_apply c).comp hγ.1)).inter
          (isOpen_lt continuous_const ((continuous_apply (c + 1)).comp hγ.1))
      have hpart : ∀ t : ℝ, ∃ c : VY, γ t ∈ E c := fun t => by
        rcases hγ.2.1 t with ⟨σ, ⟨b, rfl⟩ | ⟨b, rfl⟩, hx⟩
        · exact absurd (eq_vtxPt_of_mem_singleton valid_Y.2.2.2.2.2.1 hx) (hno t b)
        · refine ⟨b, ?_, ?_, fun z hz1 hz2 => hx.2.1 z (by simp [hz1, hz2])⟩
          · refine lt_of_le_of_ne (hx.1 b) fun h0 => hno t (b + 1) ?_
            exact eq_vtxPt_of_mem_singleton valid_Y.2.2.2.2.2.1 ⟨hx.1, fun z hz => by
              have hzb : z ≠ b + 1 := Finset.notMem_singleton.mp hz
              by_cases hzb0 : z = b
              · exact hzb0 ▸ h0.symm
              · exact hx.2.1 z (by simp [hzb0, hzb]), hx.2.2⟩
          · refine lt_of_le_of_ne (hx.1 (b + 1)) fun h0 => hno t b ?_
            exact eq_vtxPt_of_mem_singleton valid_Y.2.2.2.2.2.1 ⟨hx.1, fun z hz => by
              have hzb : z ≠ b := Finset.notMem_singleton.mp hz
              by_cases hzb1 : z = b + 1
              · exact hzb1 ▸ h0.symm
              · exact hx.2.1 z (by simp [hzb, hzb1]), hx.2.2⟩
      obtain ⟨c₀, hc₀⟩ := hpart 0
      have hallE : ∀ t : ℝ, γ t ∈ E c₀ := fun t => by
        have hcl : IsOpen {r : ℝ | γ r ∉ E c₀} := by
          have : {r : ℝ | γ r ∉ E c₀} = ⋃ c ∈ (Finset.univ.erase c₀ : Finset VY),
              {r : ℝ | γ r ∈ E c} := by
            ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
              and_true]
            refine ⟨fun hn => ?_, fun ⟨c, hne', hrc⟩ hrc0 => ?_⟩
            · obtain ⟨c, hrc⟩ := hpart r
              exact ⟨c, fun h => hn (h ▸ hrc), hrc⟩
            · have : c = c₀ := by
                have h1 := hrc0.1; have h2 := hrc0.2.1
                have h3 := hrc.2.2 c₀; have h4 := hrc.2.2 (c₀ + 1)
                fin_cases c <;> fin_cases c₀ <;> simp_all
              exact hne' this
          rw [this]; exact isOpen_biUnion fun c _ => hopenE c
        by_contra hnt
        obtain ⟨r, _, hr1, hr2⟩ := isPreconnected_univ _ _ (hopenE c₀) hcl
          (fun r _ => Classical.em (γ r ∈ E c₀)) ⟨0, trivial, hc₀⟩ ⟨t, trivial, hnt⟩
        exact hr2 hr1
      -- Maximize distance from vtxPt c₀ on [0, L] to get contradiction
      let g : ℝ → ℝ := fun t => cellDist complexY (vtxPt c₀) (γ t)
      have hg_cont : Continuous g :=
        (continuous_cellDist_right complexY (vtxPt c₀)).comp hγ.1
      obtain ⟨tm, _, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hL.le) hg_cont.continuousOn
      have hg_per : ∀ n : ℤ, ∀ r : ℝ, g (r + n * L) = g r :=
        periodic_int fun r => by simp [g, hγ.2.2.1 r]
      have hmax : ∀ t : ℝ, g t ≤ g tm := fun t => by
        set k : ℤ := ⌊t / L⌋
        have hk1 : (k : ℝ) * L ≤ t := by have := Int.floor_le (t / L); rwa [le_div_iff₀ hL] at this
        have hk2 : t < ((k : ℝ) + 1) * L := by
          have := Int.lt_floor_add_one (t / L); rwa [div_lt_iff₀ hL] at this
        rw [show t = (t - k * L) + k * L from by ring, hg_per k]
        exact hmax_Icc ⟨by linarith, by linarith⟩
      have hcell_all : ∀ t : ℝ, γ t ∈ Cell complexY {c₀, c₀ + 1} := fun t => by
        rcases hγ.2.1 t with ⟨_, _, hx⟩
        exact ⟨hx.1, fun z hz => (hallE t).2.2 z (fun h => hz (by simp [h]))
          (fun h => hz (by simp [h])), hx.2.2⟩
      have hcne := (fin5_add_one_ne c₀).symm
      have hcl : complexY.len c₀ (c₀ + 1) = lenY := by dsimp [complexY]; rw [if_neg hcne]
      have harc_all : ∀ t : ℝ, γ t = sphArc (vtxPt c₀) (vtxPt (c₀ + 1)) lenY (g t) ∧ g t ≤ lenY :=
        fun t => by
          have h := eq_sphArc_of_mem_pair (K := complexY) valid_Y.2.2.2.2.1 valid_Y.2.2.2.2.2.1 hcne
            (by rw [hcl]; exact lenY_bounds) (hcell_all t)
          rwa [hcl] at h
      obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 tm
      set u := δ / 2
      have hu : 0 < u := half_pos hδ
      have hside : ∀ t : ℝ, |t - tm| = u → g t = g tm - u := fun t ht => by
        have hle := hmax t
        have hd := (hloc tm t (by simp [hδ]) (by rw [ht]; exact half_lt_self hδ)).2
        rw [abs_sub_comm, ht] at hd
        have h1 : g tm = sphDist complexY (vtxPt c₀) (γ tm) := by
          conv_rhs => rw [(harc_all tm).1]
          exact (sphDist_arc_Y c₀ 1 (Or.inl rfl) (cellDist_nonneg _ _ _) (harc_all tm).2).symm
        have h2 : g t = sphDist complexY (vtxPt c₀) (γ t) := by
          conv_rhs => rw [(harc_all t).1]
          exact (sphDist_arc_Y c₀ 1 (Or.inl rfl) (cellDist_nonneg _ _ _) (harc_all t).2).symm
        have hhi : g tm - g t ≤ u := by
          have ht' := sphDist_triangle
            ⟨_, chainLengths_single (Or.inr ⟨c₀, rfl⟩)
              (vtxPt_mem_cell valid_Y.2.2.2.2.2.1 (Finset.mem_insert_self c₀ _)) (hcell_all t)⟩
            ⟨_, chainLengths_symm_mem valid_Y.2.2.2.2.1
              (hloc tm t (by simp [hδ]) (by rw [ht]; exact half_lt_self hδ)).1.choose_spec⟩
          rw [sphDist_symm valid_Y.2.2.2.2.1 (γ t) (γ tm)] at ht'
          linarith
        have hlo : u ≤ g tm - g t := by
          have hle' := sphDist_le_cellDist (Or.inr ⟨c₀, rfl⟩) (hcell_all tm) (hcell_all t)
          have hcd : cellDist complexY (γ tm) (γ t) = |g tm - g t| := by
            conv_lhs => rw [(harc_all tm).1, (harc_all t).1]
            exact cellDist_sphArc valid_Y.2.2.2.2.1
              (valid_Y.2.2.2.2.2.2.2 _ (Or.inr ⟨c₀, rfl⟩))
              (vtxPt_mem_cell valid_Y.2.2.2.2.2.1 (by simp))
              (vtxPt_mem_cell valid_Y.2.2.2.2.2.1 (by simp))
              (by rw [cellDist_vtxPt (by rw [hcl]; exact ⟨lenY_bounds.1.le, lenY_bounds.2.le⟩),
                  hcl])
              lenY_bounds.1 lenY_bounds.2 (cellDist_nonneg _ _ _) (harc_all tm).2
              (cellDist_nonneg _ _ _) (harc_all t).2
          rw [hd, hcd, abs_of_nonneg (by linarith)] at hle'
          exact hle'
        linarith
      have heq12 : γ (tm - u) = γ (tm + u) := by
        rw [(harc_all (tm - u)).1, (harc_all (tm + u)).1,
          hside (tm - u) (by simp [abs_of_pos hu]), hside (tm + u) (by simp [abs_of_pos hu])]
      have hd12 := (hloc (tm - u) (tm + u)
        (by simp [abs_of_pos hu, show u < δ from half_lt_self hδ])
        (by simp [abs_of_pos hu, show u < δ from half_lt_self hδ])).2
      have hle12 := sphDist_le_cellDist (Or.inr ⟨c₀, rfl⟩) (hcell_all (tm - u)) (hcell_all (tm + u))
      rw [hd12, heq12, cellDist_self (hcell_all (tm + u)),
        show (tm - u) - (tm + u) = -(2 * u) from by ring, abs_neg,
        abs_of_pos (by linarith)] at hle12
      linarith
  -- Follow γ forward from t₀ across 5 consecutive edges of length lenY = 2π/3
  obtain ⟨ε, hε, hstep0⟩ := start_from_vtx_Y hγ a₀ t₀ ht₀
  have hchain : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 lenY,
      γ (t₀ + (k : ℝ) * lenY + s) =
        sphArc (vtxPt (a₀ + k • ε)) (vtxPt (a₀ + (k + 1) • ε)) lenY s := by
    intro k
    induction k with
    | zero => simpa using hstep0
    | succ k ih =>
      have hvtx : γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY) = vtxPt (a₀ + (k + 1) • ε) := by
        have := ih lenY ⟨lenY_bounds.1.le, le_rfl⟩
        rw [sphArc_end _ _ hsin.ne'] at this
        convert this using 2; push_cast; ring
      obtain ⟨ε', hε', hnext⟩ := start_from_vtx_Y hγ (a₀ + (k + 1) • ε)
        (t₀ + ((k + 1 : ℕ) : ℝ) * lenY) hvtx
      have hεeq : ε' = ε := by
        by_contra hne'
        have hεneg : ε' = -ε := by
          rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp_all
        obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 (t₀ + ((k + 1 : ℕ) : ℝ) * lenY)
        set u := min δ lenY / 2
        have hu : 0 < u := half_pos (lt_min hδ lenY_bounds.1)
        have huδ : u < δ := (half_lt_self (lt_min hδ lenY_bounds.1)).trans_le (min_le_left _ _)
        have hub : u < lenY := (half_lt_self (lt_min hδ lenY_bounds.1)).trans_le (min_le_right _ _)
        have hleft : γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY - u) =
            sphArc (vtxPt (a₀ + k • ε)) (vtxPt (a₀ + (k + 1) • ε)) lenY (lenY - u) := by
          convert ih (lenY - u) ⟨by linarith, by linarith⟩ using 2; push_cast; ring
        have hright : γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u) =
            sphArc (vtxPt (a₀ + (k + 1) • ε)) (vtxPt (a₀ + k • ε)) lenY u := by
          have := hnext u ⟨hu.le, hub.le⟩
          rw [hεneg, show a₀ + (k + 1) • ε + -ε = a₀ + k • ε from by
            rw [succ_nsmul, ← add_assoc, add_neg_cancel_right]] at this
          exact this
        have hsame : γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY - u) =
            γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u) := by
          rw [hleft, hright]; ext z
          simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel]
          ring
        have hd := (hloc (t₀ + ((k + 1 : ℕ) : ℝ) * lenY - u) (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u)
          (by simp [abs_of_pos hu, huδ]) (by simp [abs_of_pos hu, huδ])).2
        rw [hsame] at hd
        have h0d : sphDist complexY (γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u))
            (γ (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u)) = 0 :=
          le_antisymm (csInf_le (bddBelow_chainLengths _ _ _) (chainLengths_refl _ _))
            (le_csInf ⟨0, chainLengths_refl _ _⟩ fun _ => chainLengths_nonneg)
        rw [h0d, show (t₀ + ((k + 1 : ℕ) : ℝ) * lenY - u) -
            (t₀ + ((k + 1 : ℕ) : ℝ) * lenY + u) = -(2 * u) from by ring,
          abs_neg, abs_of_pos (by linarith)] at hd
        linarith
      subst hεeq
      intro s hs
      simpa [succ_nsmul, add_assoc] using hnext s hs
  -- Therefore L ≥ 5 * lenY = 10π/3 > 2π
  have hLge : 5 * lenY ≤ L := by
    by_contra hlt; push Not at hlt
    set k : ℕ := ⌊L / lenY⌋₊
    have hk_lt : k < 5 := by
      rw [Nat.floor_lt (div_nonneg hL.le lenY_bounds.1.le)]
      rw [div_lt_iff₀ lenY_bounds.1]; simpa using hlt
    set s := L - (k : ℝ) * lenY
    have hs0 : 0 ≤ s := by
      dsimp [s]; rw [sub_nonneg]
      have := Nat.floor_le (div_nonneg hL.le lenY_bounds.1.le)
      rwa [le_div_iff₀ lenY_bounds.1] at this
    have hsb : s < lenY := by
      dsimp [s]; have := Nat.lt_floor_add_one (L / lenY)
      rw [div_lt_iff₀ lenY_bounds.1] at this; linarith
    have heval := hchain k s ⟨hs0, hsb.le⟩
    rw [show t₀ + (k : ℝ) * lenY + s = t₀ + L from by dsimp [s]; ring,
      hγ.2.2.1 t₀, ht₀] at heval
    by_cases hs_zero : s = 0
    · rw [hs_zero, sphArc_zero _ _ hsin.ne'] at heval
      have hk_pos : 0 < k := by
        by_contra hk0; simp [Nat.eq_zero_of_not_pos hk0, s] at hs_zero; linarith
      have heq_a : a₀ = a₀ + k • ε := vtxPt_inj heval
      have : k < 5 := hk_lt
      interval_cases k <;> rcases hε with rfl | rfl <;> fin_cases a₀ <;> cases heq_a
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hpos1 : 0 < sphArc (vtxPt (a₀ + k • ε)) (vtxPt (a₀ + (k + 1) • ε)) lenY s
          (a₀ + k • ε) := by
        have hne' : a₀ + k • ε ≠ a₀ + (k + 1) • ε := by
          rw [succ_nsmul, ← add_assoc]
          have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> intro h <;> cases h
          exact fun h => hε0 (add_left_cancel (a := a₀ + k • ε) (by rw [add_zero]; exact h.symm))
        simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_self,
          vtxPt_apply_ne hne', mul_one, mul_zero, add_zero]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [lenY_bounds.2]))
            hsin
      have hpos2 : 0 < sphArc (vtxPt (a₀ + k • ε)) (vtxPt (a₀ + (k + 1) • ε)) lenY s
          (a₀ + (k + 1) • ε) := by
        have hne' : a₀ + (k + 1) • ε ≠ a₀ + k • ε := by
          rw [succ_nsmul, ← add_assoc]
          have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> intro h <;> cases h
          exact fun h => hε0 (add_left_cancel (a := a₀ + k • ε) (by rw [add_zero]; exact h))
        simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_self,
          vtxPt_apply_ne hne', mul_one, mul_zero, zero_add]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hsp (by linarith [lenY_bounds.2])) hsin
      rw [← heval] at hpos1 hpos2
      have h1 : a₀ + k • ε = a₀ := by by_contra h; rw [vtxPt_apply_ne h] at hpos1; linarith
      have h2 : a₀ + (k + 1) • ε = a₀ := by by_contra h; rw [vtxPt_apply_ne h] at hpos2; linarith
      have h3 : a₀ + k • ε = a₀ + (k + 1) • ε := h1.trans h2.symm
      rw [succ_nsmul, ← add_assoc] at h3
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> intro h <;> cases h
      exact hε0 (add_left_cancel (a := a₀ + k • ε) (by rw [add_zero]; exact h3.symm))
  unfold lenY at hLge
  linarith [Real.pi_pos]

lemma extraLarge_Y : IsExtraLarge complexY := by
  refine ⟨hasSystoleGtTwoPi_Y, fun σ hσ => ?_⟩
  have hdiag : ∀ u : LinkVert complexY σ, (linkComplex complexY σ).len u u = 0 :=
    fun u => by simp [linkComplex]
  refine hasSystoleGtTwoPi_of_discrete hdiag fun τ hτ => ?_
  by_contra hgt; push Not at hgt
  have hdisj : Disjoint σ (τ.image Subtype.val) :=
    Finset.disjoint_left.mpr fun v hvs hvt => by
      rcases Finset.mem_image.mp hvt with ⟨u, _, rfl⟩; exact u.2.1 hvs
  have hcard := card_le_two_Y hτ.2
  have hci : (τ.image Subtype.val).card = τ.card :=
    Finset.card_image_of_injective τ Subtype.val_injective
  rw [Finset.card_union_of_disjoint hdisj, hci] at hcard
  have hσ1 : 1 ≤ σ.card := Finset.one_le_card.mpr (valid_Y.2.2.1 σ hσ)
  omega

/-! ## Section 3: The 2-dimensional extra-large complex `X` on `Fin 11 × Bool` -/

abbrev VX := Fin 11 × Bool

noncomputable def thetaX : ℝ := Real.arccos (-3 / 4)

noncomputable def alphaX : ℝ := Real.arccos (1 / 6)

def apx (i : Fin 11) (s : Bool) : VX :=
  match s with
  | false => (i + 1, false)
  | true => (i + 3, true)

def prevBlk (x : VX) : Fin 11 :=
  match x.2 with
  | false => x.1 - 1
  | true => x.1 - 3

lemma apx_prevBlk (x : VX) : apx (prevBlk x) x.2 = x := by
  rcases x with ⟨i, false | true⟩ <;> simp [apx, prevBlk]

lemma eq_prevBlk_iff {i : Fin 11} {s : Bool} {x : VX} :
    apx i s = x ↔ i = prevBlk x ∧ s = x.2 := by
  rcases x with ⟨j, false | true⟩ <;> cases s <;> simp [apx, prevBlk] <;>
    exact ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩

def triFace (i : Fin 11) (s : Bool) : Finset VX :=
  {(i, false), (i, true), apx i s}

def blkVerts (i : Fin 11) : Finset VX :=
  {(i, false), (i, true), apx i false, apx i true}

lemma triFace_subset_blkVerts (i : Fin 11) (s : Bool) : triFace i s ⊆ blkVerts i := by
  cases s <;> intro x hx <;> simp [triFace, blkVerts] at hx ⊢ <;> tauto

lemma fin11_shift_ne (i : Fin 11) :
    i + 1 ≠ i ∧ i + 3 ≠ i ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i - 1 ∧ i + 1 ≠ i - 3 ∧
      i + 3 ≠ i - 1 ∧ i + 3 ≠ i - 3 ∧ i - 1 ≠ i ∧ i - 3 ≠ i ∧ i - 1 ≠ i - 3 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

lemma apx_fst_ne (i : Fin 11) (s : Bool) : (apx i s).1 ≠ i := by
  have h := fin11_shift_ne i
  cases s <;> simp [apx, h.1, h.2.1]

lemma apx_false_ne_true (i : Fin 11) : apx i false ≠ apx i true := by
  intro h; cases congr_arg Prod.snd h

lemma apx_not_mem_triFace (i : Fin 11) (s : Bool) : apx i (!s) ∉ triFace i s := by
  simp only [triFace, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun h => apx_fst_ne i (!s) (congr_arg Prod.fst h),
    fun h => apx_fst_ne i (!s) (congr_arg Prod.fst h), ?_⟩
  cases s <;> simp [apx_false_ne_true i, (apx_false_ne_true i).symm]

lemma blkVerts_inter_subsingleton {i j : Fin 11} (hij : i ≠ j) {u v : VX}
    (hui : u ∈ blkVerts i) (huj : u ∈ blkVerts j)
    (hvi : v ∈ blkVerts i) (hvj : v ∈ blkVerts j) : u = v := by
  simp only [blkVerts, apx, Finset.mem_insert, Finset.mem_singleton] at hui huj hvi hvj
  have hsub : ∀ {w : VX},
      (w = (i, false) ∨ w = (i, true) ∨ w = (i + 1, false) ∨ w = (i + 3, true)) →
      (w = (j, false) ∨ w = (j, true) ∨ w = (j + 1, false) ∨ w = (j + 3, true)) →
      (j = i + 1 ∧ w = (i + 1, false)) ∨ (j = i - 1 ∧ w = (i, false)) ∨
        (j = i + 3 ∧ w = (i + 3, true)) ∨ (j = i - 3 ∧ w = (i, true)) := by
    intro w h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h
    · exact absurd h hij
    · exact Or.inr (Or.inl ⟨by rw [h]; abel, rfl⟩)
    · exact absurd h hij
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; abel, rfl⟩))
    · exact Or.inl ⟨h.symm, rfl⟩
    · exact absurd (add_right_cancel h) hij
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, rfl⟩))
    · exact absurd (add_right_cancel h) hij
  have huniq : ∀ {w : VX},
      ((j = i + 1 ∧ w = (i + 1, false)) ∨ (j = i - 1 ∧ w = (i, false)) ∨
        (j = i + 3 ∧ w = (i + 3, true)) ∨ (j = i - 3 ∧ w = (i, true))) →
      w = (if j = i + 1 then (i + 1, false) else if j = i - 1 then (i, false)
           else if j = i + 3 then (i + 3, true) else (i, true)) := by
    obtain ⟨_, _, h13, h1m1, h1m3, h3m1, h3m3, _, _, hm1m3⟩ := fin11_shift_ne i
    rintro w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [h1m1.symm]
    · simp [h13.symm, h3m1]
    · simp [h1m3.symm, hm1m3.symm, h3m3.symm]
  exact (huniq (hsub hui huj)).trans (huniq (hsub hvi hvj)).symm

noncomputable def complexX : SphComplex VX where
  faces := {σ | σ.Nonempty ∧ ∃ (i : Fin 11) (s : Bool), σ ⊆ triFace i s}
  len u v := if u = v then 0 else if u.1 = v.1 then thetaX else alphaX

lemma thetaX_bounds : 0 < thetaX ∧ thetaX < Real.pi :=
  ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩

lemma alphaX_bounds : 0 < alphaX ∧ alphaX < Real.pi :=
  ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩

lemma cos_thetaX : Real.cos thetaX = -3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)

lemma cos_alphaX : Real.cos alphaX = 1 / 6 := Real.cos_arccos (by norm_num) (by norm_num)

lemma sin_thetaX : Real.sin thetaX = Real.sqrt 7 / 4 := by
  unfold thetaX; rw [Real.sin_arccos]; norm_num

lemma sin_alphaX : Real.sin alphaX = Real.sqrt 35 / 6 := by
  unfold alphaX; rw [Real.sin_arccos]; norm_num

lemma thetaX_gt : 3 * Real.pi / 4 < thetaX := by
  have hc : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hlt : Real.cos thetaX < Real.cos (3 * Real.pi / 4) := by
    rw [cos_thetaX, hc]
    have : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_contra hle; push Not at hle
  exact not_le_of_gt hlt (Real.strictAntiOn_cos.antitoneOn
    ⟨thetaX_bounds.1.le, thetaX_bounds.2.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle)

lemma alphaX_gt : 2 * Real.pi / 5 < alphaX := by
  set c := Real.cos (2 * Real.pi / 5)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_lt : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have heq_cos : Real.cos (2 * (2 * Real.pi / 5)) = Real.cos (3 * (2 * Real.pi / 5)) := by
    rw [show 3 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * (2 * Real.pi / 5) from by ring,
      Real.cos_two_pi_sub]
  rw [Real.cos_two_mul, Real.cos_three_mul] at heq_cos
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    have : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have hgt : (1 / 6 : ℝ) < c := by nlinarith
  have hlt : Real.cos alphaX < c := by rwa [cos_alphaX]
  by_contra hle; push Not at hle
  exact not_le_of_gt hlt (Real.strictAntiOn_cos.antitoneOn
    ⟨alphaX_bounds.1.le, alphaX_bounds.2.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle)

lemma arccos_neg_five_ninths_gt : 2 * Real.pi / 3 < Real.arccos (-5 / 9) := by
  have hlt : (-5 / 9 : ℝ) < Real.cos (2 * Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = lenY from rfl, cos_lenY]; norm_num
  rw [← Real.arccos_cos (show 0 ≤ 2 * Real.pi / 3 by linarith [Real.pi_pos])
    (show 2 * Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])]
  exact Real.arccos_lt_arccos (by norm_num) hlt
    (by rw [show 2 * Real.pi / 3 = lenY from rfl, cos_lenY]; norm_num)

lemma alphaX_le_diag : alphaX ≤ Real.arccos (-5 / 9) :=
  Real.antitone_arccos (by norm_num)

lemma diag_le_thetaX : Real.arccos (-5 / 9) ≤ thetaX :=
  Real.antitone_arccos (by norm_num)

lemma thetaX_lt_two_alphaX : thetaX < 2 * alphaX := by
  have h1 : 2 * alphaX < Real.pi := by
    have : alphaX < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h2 : Real.cos (2 * alphaX) < Real.cos thetaX := by
    rw [Real.cos_two_mul, cos_alphaX, cos_thetaX]; norm_num
  by_contra hle; push Not at hle
  exact not_le_of_gt h2 (Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith [alphaX_bounds.1], h1.le⟩ ⟨thetaX_bounds.1.le, thetaX_bounds.2.le⟩ hle)

/-! ### Isometric open-hemisphere `S² ⊂ ℝ³` realization of every block of `X` -/

abbrev Vec3 := Fin 3 → ℝ

def dot3 (p q : Vec3) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

noncomputable def s2Dist (p q : Vec3) : ℝ := Real.arccos (dot3 p q)

lemma dot3_symm (p q : Vec3) : dot3 p q = dot3 q p := by unfold dot3; ring

lemma dot3_self_nonneg (p : Vec3) : 0 ≤ dot3 p p := by
  unfold dot3; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

lemma dot3_self_eq_zero {p : Vec3} : dot3 p p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [dot3]⟩
  unfold dot3 at h
  ext k; fin_cases k <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

lemma dot3_sq_le (p q : Vec3) : dot3 p q ^ 2 ≤ dot3 p p * dot3 q q := by
  unfold dot3
  nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
    sq_nonneg (p 1 * q 2 - p 2 * q 1)]

lemma s2Dist_triangle {p q r : Vec3} (hp : dot3 p p = 1) (hq : dot3 q q = 1) (hr : dot3 r r = 1) :
    s2Dist p r ≤ s2Dist p q + s2Dist q r := by
  set a := s2Dist p q
  set b := s2Dist q r
  by_cases hab : Real.pi ≤ a + b
  · exact (Real.arccos_le_pi _).trans hab
  · push Not at hab
    have hca : Real.cos a = dot3 p q := by
      have h := dot3_sq_le p q; rw [hp, hq] at h
      exact Real.cos_arccos (by nlinarith) (by nlinarith)
    have hcb : Real.cos b = dot3 q r := by
      have h := dot3_sq_le q r; rw [hq, hr] at h
      exact Real.cos_arccos (by nlinarith) (by nlinarith)
    have hcr : Real.cos (s2Dist p r) = dot3 p r := by
      have h := dot3_sq_le p r; rw [hp, hr] at h
      exact Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsa : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsb : 0 ≤ Real.sin b :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    let p' : Vec3 := p - Real.cos a • q
    let r' : Vec3 := r - Real.cos b • q
    have hpp : dot3 p' p' = Real.sin a ^ 2 := by
      have : dot3 p' p' = dot3 p p - 2 * Real.cos a * dot3 p q + Real.cos a ^ 2 * dot3 q q := by
        simp [p', dot3]; ring
      rw [this, hp, hq, ← hca]; nlinarith [Real.sin_sq_add_cos_sq a]
    have hrr : dot3 r' r' = Real.sin b ^ 2 := by
      have : dot3 r' r' = dot3 r r - 2 * Real.cos b * dot3 q r + Real.cos b ^ 2 * dot3 q q := by
        simp [r', dot3]; ring
      rw [this, hr, hq, ← hcb]; nlinarith [Real.sin_sq_add_cos_sq b]
    have hpr : dot3 p' r' = dot3 p r - Real.cos a * Real.cos b := by
      have : dot3 p' r' = dot3 p r - Real.cos a * dot3 q r - Real.cos b * dot3 p q +
          Real.cos a * Real.cos b * dot3 q q := by simp [p', r', dot3]; ring
      rw [this, hq, ← hca, ← hcb]; ring
    have hcs := dot3_sq_le p' r'
    rw [hpp, hrr, hpr] at hcs
    have hcos : Real.cos (a + b) ≤ Real.cos (s2Dist p r) := by
      rw [Real.cos_add, hcr]; nlinarith [mul_nonneg hsa hsb]
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hcos (Real.strictAntiOn_cos
      ⟨add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _), hab.le⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt)

lemma s2_midpoint_eq {p q m : Vec3} (hp : dot3 p p = 1) (hq : dot3 q q = 1) (hm : dot3 m m = 1)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (_hεp : 2 * ε ≤ Real.pi)
    (h1 : s2Dist p m = ε) (h2 : s2Dist m q = ε) (h3 : s2Dist p q = 2 * ε) :
    p + q = (2 * Real.cos ε) • m := by
  have hc1 : dot3 p m = Real.cos ε := by
    have h := dot3_sq_le p m; rw [hp, hm] at h
    rw [← h1]; unfold s2Dist; rw [Real.cos_arccos (by nlinarith) (by nlinarith)]
  have hc2 : dot3 m q = Real.cos ε := by
    have h := dot3_sq_le m q; rw [hm, hq] at h
    rw [← h2]; unfold s2Dist; rw [Real.cos_arccos (by nlinarith) (by nlinarith)]
  have hc3 : dot3 p q = Real.cos (2 * ε) := by
    have h := dot3_sq_le p q; rw [hp, hq] at h
    rw [← h3]; unfold s2Dist; rw [Real.cos_arccos (by nlinarith) (by nlinarith)]
  let w : Vec3 := p + q - (2 * Real.cos ε) • m
  have hw : dot3 w w = 0 := by
    have hexp : dot3 w w = dot3 p p + dot3 q q + 4 * Real.cos ε ^ 2 * dot3 m m +
        2 * dot3 p q - 4 * Real.cos ε * (dot3 p m + dot3 m q) := by
      simp [w, dot3]; ring
    rw [hexp, hp, hq, hm, hc1, hc2, hc3, Real.cos_two_mul]; ring
  exact sub_eq_zero.mp (dot3_self_eq_zero.mp hw)

noncomputable def pBase (c : Bool) : Vec3 :=
  match c with
  | false => ![Real.sqrt (1 / 8), Real.sqrt (7 / 8), 0]
  | true => ![Real.sqrt (1 / 8), -Real.sqrt (7 / 8), 0]

noncomputable def pApex (s : Bool) : Vec3 :=
  match s with
  | false => ![Real.sqrt 2 / 3, 0, Real.sqrt 7 / 3]
  | true => ![Real.sqrt 2 / 3, 0, -Real.sqrt 7 / 3]

lemma dot3_pBase (c₁ c₂ : Bool) :
    dot3 (pBase c₁) (pBase c₂) = if c₁ = c₂ then 1 else -3 / 4 := by
  have h1 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  cases c₁ <;> cases c₂ <;> simp [dot3, pBase] <;> field_simp <;> nlinarith

lemma dot3_pApex (s₁ s₂ : Bool) :
    dot3 (pApex s₁) (pApex s₂) = if s₁ = s₂ then 1 else -5 / 9 := by
  cases s₁ <;> cases s₂ <;> simp [dot3, pApex] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]

lemma dot3_pBase_pApex (c s : Bool) : dot3 (pBase c) (pApex s) = 1 / 6 := by
  have h : (Real.sqrt 8)⁻¹ * (Real.sqrt 2 / 3) = 1 / 6 := by
    rw [inv_mul_eq_div, div_div,
      show (8 : ℝ) = 2 ^ 2 * 2 from by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]; norm_num
  cases c <;> cases s <;> simp [dot3, pBase, pApex] <;> linarith

noncomputable def blkMap (i : Fin 11) (x : VX → ℝ) : Vec3 :=
  x (i, false) • pBase false + x (i, true) • pBase true +
    x (apx i false) • pApex false + x (apx i true) • pApex true

lemma blkMap_vtx_base (i : Fin 11) (c : Bool) : blkMap i (vtxPt (i, c)) = pBase c := by
  have h0 : apx i false ≠ (i, c) := fun h => apx_fst_ne i false (congr_arg Prod.fst h)
  have h1 : apx i true ≠ (i, c) := fun h => apx_fst_ne i true (congr_arg Prod.fst h)
  cases c <;> simp [blkMap, vtxPt, h0, h1]

lemma blkMap_vtx_apx (i : Fin 11) (s : Bool) : blkMap i (vtxPt (apx i s)) = pApex s := by
  have hb0 : (i, false) ≠ apx i s := fun h => apx_fst_ne i s (congr_arg Prod.fst h.symm)
  have hb1 : (i, true) ≠ apx i s := fun h => apx_fst_ne i s (congr_arg Prod.fst h.symm)
  have h01 := apx_false_ne_true i
  cases s <;> simp [blkMap, vtxPt, hb0, hb1, h01, h01.symm]

lemma dot3_blkMap_eq_gramForm (i : Fin 11) (s : Bool) {x y : VX → ℝ}
    (hx : ∀ v, v ∉ triFace i s → x v = 0) (hy : ∀ v, v ∉ triFace i s → y v = 0) :
    dot3 (blkMap i x) (blkMap i y) = gramForm complexX x y := by
  have hb01 : ((i, false) : VX) ≠ (i, true) := by simp
  have hb0a : ((i, false) : VX) ≠ apx i s := fun h => apx_fst_ne i s (congr_arg Prod.fst h.symm)
  have hb1a : ((i, true) : VX) ≠ apx i s := fun h => apx_fst_ne i s (congr_arg Prod.fst h.symm)
  have hsum3 : ∀ f : VX → ℝ, (∀ v, v ∉ triFace i s → f v = 0) →
      ∑ v : VX, f v = f (i, false) + f (i, true) + f (apx i s) := fun f hf => by
    rw [← Finset.sum_subset (Finset.subset_univ (triFace i s)) (fun v _ hv => hf v hv)]
    dsimp [triFace]
    rw [Finset.sum_insert (by simp [hb01, hb0a]), Finset.sum_pair hb1a, add_assoc]
  have hother : x (apx i (!s)) = 0 ∧ y (apx i (!s)) = 0 := by
    have hnot : apx i (!s) ∉ triFace i s := apx_not_mem_triFace i s
    exact ⟨hx _ hnot, hy _ hnot⟩
  have hrhs : gramForm complexX x y =
      x (i, false) * y (i, false) + x (i, true) * y (i, true) + x (apx i s) * y (apx i s) +
      (-3 / 4) * (x (i, false) * y (i, true) + x (i, true) * y (i, false)) +
      (1 / 6) * (x (i, false) * y (apx i s) + x (apx i s) * y (i, false) +
        x (i, true) * y (apx i s) + x (apx i s) * y (i, true)) := by
    unfold gramForm
    rw [hsum3 _ (fun v hv => by simp [hx v hv])]
    rw [hsum3 _ (fun v hv => by simp [hy v hv]),
      hsum3 _ (fun v hv => by simp [hy v hv]),
      hsum3 _ (fun v hv => by simp [hy v hv])]
    have haf := apx_fst_ne i s
    simp only [complexX, ↓reduceIte, hb01, hb01.symm, hb0a, hb0a.symm, hb1a, hb1a.symm,
      haf, haf.symm, Real.cos_zero, cos_thetaX, cos_alphaX]
    ring
  rw [hrhs]
  have hlin : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ),
      dot3 (a₀ • pBase false + a₁ • pBase true + a₂ • pApex s)
        (b₀ • pBase false + b₁ • pBase true + b₂ • pApex s) =
      a₀ * b₀ * dot3 (pBase false) (pBase false) +
      a₁ * b₁ * dot3 (pBase true) (pBase true) +
      a₂ * b₂ * dot3 (pApex s) (pApex s) +
      (a₀ * b₁ + a₁ * b₀) * dot3 (pBase false) (pBase true) +
      a₀ * b₂ * dot3 (pBase false) (pApex s) +
      a₂ * b₀ * dot3 (pBase false) (pApex s) +
      a₁ * b₂ * dot3 (pBase true) (pApex s) +
      a₂ * b₁ * dot3 (pBase true) (pApex s) := fun _ _ _ _ _ _ => by simp [dot3]; ring
  have hbx : blkMap i x =
      x (i, false) • pBase false + x (i, true) • pBase true + x (apx i s) • pApex s := by
    cases s <;> simp [blkMap] at hother ⊢ <;> simp [hother.1]
  have hby : blkMap i y =
      y (i, false) • pBase false + y (i, true) • pBase true + y (apx i s) • pApex s := by
    cases s <;> simp [blkMap] at hother ⊢ <;> simp [hother.2]
  rw [hbx, hby, hlin, dot3_pBase, dot3_pBase, dot3_pBase, dot3_pApex,
    dot3_pBase_pApex, dot3_pBase_pApex]
  simp; ring

lemma blkMap_eq_zero_iff (i : Fin 11) (s : Bool) {x : VX → ℝ}
    (hx : ∀ v, v ∉ triFace i s → x v = 0) : blkMap i x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [blkMap]⟩
  have hnot : apx i (!s) ∉ triFace i s := apx_not_mem_triFace i s
  have hoth : x (apx i (!s)) = 0 := hx _ hnot
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  have hs18 : 0 < Real.sqrt (1 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hs78 : 0 < Real.sqrt (7 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h2eq : blkMap i x 2 =
      (x (apx i false) - x (apx i true)) * (Real.sqrt 7 / 3) := by
    simp [blkMap, pBase, pApex]; ring
  have h1eq : blkMap i x 1 =
      (x (i, false) - x (i, true)) * Real.sqrt (7 / 8) := by
    simp [blkMap, pBase, pApex]; ring
  have h0eq : blkMap i x 0 =
      (x (i, false) + x (i, true)) * Real.sqrt (1 / 8) +
      (x (apx i false) + x (apx i true)) * (Real.sqrt 2 / 3) := by
    simp [blkMap, pBase, pApex]; ring
  rw [h, Pi.zero_apply] at h0eq h1eq h2eq
  have hxa_diff : x (apx i false) = x (apx i true) := by nlinarith
  have hxaf : x (apx i false) = 0 := by
    cases s
    · simpa [hxa_diff] using hoth
    · simpa using hoth
  have hxat : x (apx i true) = 0 := hxa_diff ▸ hxaf
  have hxa : x (apx i s) = 0 := by cases s <;> [exact hxaf; exact hxat]
  have hsub : x (i, false) = x (i, true) := by nlinarith
  have hxb0 : x (i, false) = 0 := by rw [hxaf, hxat, ← hsub] at h0eq; nlinarith
  ext v
  by_cases hv : v ∈ triFace i s
  · simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [hxb0, ← hsub, hxa]
  · exact hx v hv

lemma valid_X : IsValidSphComplex complexX := by
  have hsym : ∀ u v : VX, complexX.len u v = complexX.len v u := fun u v => by
    dsimp [complexX]; by_cases h : u = v <;> by_cases h1 : u.1 = v.1 <;> simp [h, h1, eq_comm]
  have hdiag : ∀ v : VX, complexX.len v v = 0 := fun v => by simp [complexX]
  refine ⟨⟨{(0, false)}, by simp, 0, false, by simp [triFace]⟩, ?_, fun _ h => h.1, ?_,
    hsym, hdiag, ?_, ?_⟩
  · rintro ⟨i, false | true⟩ <;> exact ⟨by simp, i, false, by simp [triFace]⟩
  · rintro σ ⟨_, i, s, hσ⟩ τ hτ hne
    exact ⟨hne, i, s, hτ.trans hσ⟩
  · intro u v huv _
    dsimp [complexX]; rw [if_neg huv]
    split_ifs <;> [exact thetaX_bounds; exact alphaX_bounds]
  · rintro σ ⟨_, i, s, hσ⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.ext fun u v => by simp [gramMatrix, hsym u.1 v.1]) fun c hc => ?_
    let x : VX → ℝ := fun v => if hv : v ∈ σ then c ⟨v, hv⟩ else 0
    have hxs : ∀ v, v ∉ σ → x v = 0 := fun v hv => dif_neg hv
    have hxt : ∀ v, v ∉ triFace i s → x v = 0 := fun v hv => hxs v (fun hs => hv (hσ hs))
    have hxne : x ≠ 0 := by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hc
      intro h0; exact hu (by simpa [x, u.2] using congr_fun h0 u.1)
    have hbm_ne : blkMap i x ≠ 0 := fun h0 => hxne ((blkMap_eq_zero_iff i s hxt).mp h0)
    have hpos : 0 < dot3 (blkMap i x) (blkMap i x) :=
      lt_of_le_of_ne (dot3_self_nonneg _) fun h0 => hbm_ne (dot3_self_eq_zero.mp h0.symm)
    rw [dot3_blkMap_eq_gramForm i s hxt hxt, gramForm_eq_dotProduct complexX σ hxs hxs] at hpos
    simpa [x] using hpos

lemma connected_X : IsConnected (Carrier complexX) := by
  refine isConnected_carrier_of_edges valid_X (0, false) ?_
  have hstep : ∀ i : Fin 11, ({(i, false), (i + 1, false)} : Finset VX) ∈ complexX.faces :=
    fun i => ⟨by simp, i, false, fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [triFace, apx]⟩
  have hbase : ∀ i : Fin 11, ({(i, false), (i, true)} : Finset VX) ∈ complexX.faces :=
    fun i => ⟨by simp, i, false, fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [triFace]⟩
  have hfalse : ∀ n : ℕ, Relation.ReflTransGen
      (fun a b : VX => ({a, b} : Finset VX) ∈ complexX.faces)
      (0, false) (Fin.ofNat 11 n, false) := by
    intro n; induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      have : Fin.ofNat 11 (n + 1) = Fin.ofNat 11 n + 1 := Fin.ext (by simp [Fin.ofNat, Fin.add_def])
      rw [this]; exact ih.tail (hstep _)
  have hfi : ∀ i : Fin 11, Fin.ofNat 11 i.1 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  rintro ⟨i, false | true⟩
  · simpa [hfi i] using hfalse i.1
  · exact (hfi i ▸ hfalse i.1).tail (hbase i)

/-! ### Link classification and link systoles of `X` -/

lemma card_le_three_X {σ : Finset VX} (hσ : σ ∈ complexX.faces) : σ.card ≤ 3 := by
  rcases hσ with ⟨_, i, s, hσ⟩
  refine (Finset.card_le_card hσ).trans ?_
  dsimp [triFace]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))

lemma pair_mem_X_neighbors (x y : VX) (hxy : y ≠ x) :
    ({x, y} : Finset VX) ∈ complexX.faces ↔
      y = (x.1, !x.2) ∨ y = apx x.1 false ∨ y = apx x.1 true ∨
        y = (prevBlk x, false) ∨ y = (prevBlk x, true) := by
  constructor
  · rintro ⟨_, i, s, hsub⟩
    have hx : x ∈ triFace i s := hsub (by simp)
    have hy : y ∈ triFace i s := hsub (by simp)
    simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | hx
    · rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · cases s <;> simp
    · rcases hy with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hxy
      · cases s <;> simp
    · obtain ⟨rfl, rfl⟩ := eq_prevBlk_iff.mp hx.symm
      rcases hy with rfl | rfl | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [apx_prevBlk] at hy; exact absurd hy hxy
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by simp, x.1, false, fun z hz => ?_⟩
      rcases x with ⟨i, false | true⟩ <;> simp [triFace] at hz ⊢ <;> tauto
    · exact ⟨by simp, x.1, false, fun z hz => by
        rcases x with ⟨i, false | true⟩ <;> simp [triFace] at hz ⊢ <;> tauto⟩
    · exact ⟨by simp, x.1, true, fun z hz => by
        rcases x with ⟨i, false | true⟩ <;> simp [triFace] at hz ⊢ <;> tauto⟩
    · exact ⟨by simp, prevBlk x, x.2, fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [triFace, apx_prevBlk]⟩
    · exact ⟨by simp, prevBlk x, x.2, fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [triFace, apx_prevBlk]⟩

lemma triple_mem_X_with (x u w : VX) (hux : u ≠ x) (hwx : w ≠ x) (huw : u ≠ w) :
    ({x, u, w} : Finset VX) ∈ complexX.faces ↔
      ({u, w} : Finset VX) = {(x.1, !x.2), apx x.1 false} ∨
      ({u, w} : Finset VX) = {(x.1, !x.2), apx x.1 true} ∨
      ({u, w} : Finset VX) = {(prevBlk x, false), (prevBlk x, true)} := by
  constructor
  · rintro ⟨_, i, s, hsub⟩
    have hx : x ∈ triFace i s := hsub (by simp)
    have hcard_xuw : ({x, u, w} : Finset VX).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hux.symm, hwx.symm]), Finset.card_pair huw]
    have heq : ({x, u, w} : Finset VX) = triFace i s :=
      Finset.eq_of_subset_of_card_le hsub (by
        have h3 : (triFace i s).card ≤ 3 :=
          (Finset.card_insert_le ((i, false) : VX) {(i, true), apx i s}).trans
            (Nat.succ_le_succ (Finset.card_insert_le _ _))
        omega)
    have herase : ({u, w} : Finset VX) = (triFace i s).erase x := by
      rw [← heq, Finset.erase_insert (by simp [hux.symm, hwx.symm])]
    simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | hx
    · have : (triFace i s).erase (i, false) = {(i, true), apx i s} := by
        ext z; simp only [triFace, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hne, hz⟩ => hz.resolve_left hne, fun hz => ⟨?_, Or.inr hz⟩⟩
        rcases hz with rfl | rfl
        · simp
        · exact fun h => apx_fst_ne i s (congr_arg Prod.fst h)
      rw [herase, this]; cases s <;> simp
    · have : (triFace i s).erase (i, true) = {(i, false), apx i s} := by
        ext z; simp only [triFace, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hne, hz⟩ => hz.imp id (·.resolve_left hne), fun hz => ⟨?_, ?_⟩⟩
        · rcases hz with rfl | rfl
          · simp
          · exact fun h => apx_fst_ne i s (congr_arg Prod.fst h)
        · rcases hz with rfl | rfl <;> simp
      rw [herase, this]; cases s <;> simp
    · obtain ⟨rfl, rfl⟩ := eq_prevBlk_iff.mp hx.symm
      right; right; rw [herase]
      ext z; simp only [triFace, apx_prevBlk, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      have hp : prevBlk x ≠ x.1 := by
        have h := fin11_shift_ne x.1
        rcases x with ⟨j, false | true⟩ <;> simp [prevBlk, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]
      refine ⟨fun ⟨hne, hz⟩ => ?_, fun hz => ?_⟩
      · rcases hz with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hne
      rcases hz with rfl | rfl <;> exact ⟨fun h => hp (congr_arg Prod.fst h), by simp⟩
  · have hpair_sub : ∀ {a b : VX} {T : Finset VX},
        ({u, w} : Finset VX) = {a, b} → x ∈ T → a ∈ T → b ∈ T → ({x, u, w} : Finset VX) ⊆ T := by
      intro a b T heq hxT haT hbT z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | hz
      · exact hxT
      · have : z ∈ ({a, b} : Finset VX) := heq ▸ by simp [hz]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> assumption
    rintro (h | h | h)
    · exact ⟨by simp, x.1, false, hpair_sub h
        (by rcases x with ⟨i, false | true⟩ <;> simp [triFace])
        (by rcases x with ⟨i, false | true⟩ <;> simp [triFace]) (by simp [triFace])⟩
    · exact ⟨by simp, x.1, true, hpair_sub h
        (by rcases x with ⟨i, false | true⟩ <;> simp [triFace])
        (by rcases x with ⟨i, false | true⟩ <;> simp [triFace]) (by simp [triFace])⟩
    · exact ⟨by simp, prevBlk x, x.2, hpair_sub h
        (by simp [triFace, apx_prevBlk]) (by simp [triFace]) (by simp [triFace])⟩

lemma x_neighbors_distinct (x : VX) :
    let v0 : VX := (x.1, !x.2)
    let v1 : VX := apx x.1 false
    let v2 : VX := apx x.1 true
    let v3 : VX := (prevBlk x, false)
    let v4 : VX := (prevBlk x, true)
    v0 ≠ x ∧ v1 ≠ x ∧ v2 ≠ x ∧ v3 ≠ x ∧ v4 ≠ x ∧
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
    v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
  rcases x with ⟨i, false | true⟩
  all_goals
    have h := fin11_shift_ne i
    dsimp [apx, prevBlk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro heq <;> simp only [Prod.mk.injEq, reduceCtorEq] at heq <;>
      tauto

lemma link_systole_X {σ : Finset VX} (hσ : σ ∈ complexX.faces) :
    HasSystoleGtTwoPi (linkComplex complexX σ) := by
  have hprops := linkComplex_props valid_X hσ
  by_cases hcard : 2 ≤ σ.card
  · refine hasSystoleGtTwoPi_of_discrete hprops.2.2.2.2.1 fun τ hτ => ?_
    by_contra hgt; push Not at hgt
    have hdisj : Disjoint σ (τ.image Subtype.val) :=
      Finset.disjoint_left.mpr fun v hvs hvt => by
        rcases Finset.mem_image.mp hvt with ⟨u, _, rfl⟩; exact u.2.1 hvs
    have hc := card_le_three_X hτ.2
    have hci : (τ.image Subtype.val).card = τ.card :=
      Finset.card_image_of_injective τ Subtype.val_injective
    rw [Finset.card_union_of_disjoint hdisj, hci] at hc
    omega
  · have hc1 : σ.card = 1 :=
      le_antisymm (by omega) (Finset.one_le_card.mpr (valid_X.2.2.1 σ hσ))
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    intro L γ hL hγ
    have hd := x_neighbors_distinct x
    have hmk : ∀ v : VX, v ≠ x →
        (v = (x.1, !x.2) ∨ v = apx x.1 false ∨ v = apx x.1 true ∨
          v = (prevBlk x, false) ∨ v = (prevBlk x, true)) →
        v ∉ ({x} : Finset VX) ∧ insert v ({x} : Finset VX) ∈ complexX.faces := by
      intro v hv hor
      refine ⟨Finset.notMem_singleton.mpr hv, ?_⟩
      rw [Finset.pair_comm]; exact (pair_mem_X_neighbors x v hv).mpr hor
    let u0 : LinkVert complexX {x} := ⟨(x.1, !x.2), hmk _ hd.1 (by simp)⟩
    let u1 : LinkVert complexX {x} := ⟨apx x.1 false, hmk _ hd.2.1 (by simp)⟩
    let u2 : LinkVert complexX {x} := ⟨apx x.1 true, hmk _ hd.2.2.1 (by simp)⟩
    let u3 : LinkVert complexX {x} := ⟨(prevBlk x, false), hmk _ hd.2.2.2.1 (by simp)⟩
    let u4 : LinkVert complexX {x} := ⟨(prevBlk x, true), hmk _ hd.2.2.2.2.1 (by simp)⟩
    have hedge_iff : ∀ a b : LinkVert complexX {x}, a ≠ b →
        (({a, b} : Finset (LinkVert complexX {x})) ∈ (linkComplex complexX {x}).faces ↔
          ({a.1, b.1} : Finset VX) = {(x.1, !x.2), apx x.1 false} ∨
          ({a.1, b.1} : Finset VX) = {(x.1, !x.2), apx x.1 true} ∨
          ({a.1, b.1} : Finset VX) = {(prevBlk x, false), (prevBlk x, true)}) := by
      intro a b hab
      have hset : ({x} : Finset VX) ∪ ({a, b} : Finset (LinkVert complexX {x})).image Subtype.val =
          {x, a.1, b.1} := by
        refine Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases Finset.mem_union.mp hz with h1 | h2
          · simp [Finset.mem_singleton.mp h1]
          · rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp
            · simp [Finset.mem_singleton.mp hw']
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a _))
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem Subtype.val
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      show (({a, b} : Finset _).Nonempty ∧ _) ↔ _
      simp only [Finset.insert_nonempty, true_and, hset]
      exact triple_mem_X_with x a.1 b.1 (Finset.notMem_singleton.mp a.2.1)
        (Finset.notMem_singleton.mp b.2.1) (fun h => hab (Subtype.ext h))
    have hleaf_zero : ∀ (w u : LinkVert complexX {x}), u ≠ w →
        ({w, u} : Finset _) ∈ (linkComplex complexX {x}).faces →
        (∀ z : LinkVert complexX {x}, z ≠ w →
          ({w, z} : Finset _) ∈ (linkComplex complexX {x}).faces → z = u) →
        ∀ t : ℝ, γ t w = 0 :=
      fun w u huw hf hl => leaf_coord_zero hprops.2.2.2.1 hprops.2.2.2.2.1
        hprops.2.2.2.2.2.2.1 hprops.2.1 hL hγ huw hf hl
    have hpair_eq : ∀ {a b c d : VX}, ({a, b} : Finset VX) = {c, d} →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a b c d heq
      have ha : a ∈ ({c, d} : Finset VX) := heq ▸ by simp
      have hb : b ∈ ({c, d} : Finset VX) := heq ▸ by simp
      have hc : c ∈ ({a, b} : Finset VX) := heq.symm ▸ by simp
      have hd' : d ∈ ({a, b} : Finset VX) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd'
      tauto
    obtain ⟨_, _, _, _, _, d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := hd
    have hchk : ∀ {w u : LinkVert complexX {x}}, u ≠ w →
        ({w, u} : Finset _) ∈ (linkComplex complexX {x}).faces →
        (∀ z : VX,
          ({w.1, z} : Finset VX) = {(x.1, !x.2), apx x.1 false} ∨
          ({w.1, z} : Finset VX) = {(x.1, !x.2), apx x.1 true} ∨
          ({w.1, z} : Finset VX) = {(prevBlk x, false), (prevBlk x, true)} → z = u.1) →
        ∀ t, γ t w = 0 := fun huw hf hl =>
      hleaf_zero _ _ huw hf fun z hzw hfz => Subtype.ext (hl z.1 ((hedge_iff _ z hzw.symm).mp hfz))
    have hp1 : ∀ {a b c d : VX}, a ≠ c → a ≠ d → ({a, b} : Finset VX) = {c, d} → False :=
      fun h1 h2 he => (hpair_eq he).elim (fun h => h1 h.1) (fun h => h2 h.1)
    have hp2 : ∀ {a b c : VX}, a ≠ c → ({a, b} : Finset VX) = {a, c} → b = c :=
      fun h1 he => (hpair_eq he).elim (fun h => h.2) (fun h => absurd h.1 h1)
    have hp3 : ∀ {a b c : VX}, a ≠ c → ({a, b} : Finset VX) = {c, a} → b = c :=
      fun h1 he => (hpair_eq he).elim (fun h => absurd h.1 h1) (fun h => h.2)
    have hz1 : ∀ t, γ t u1 = 0 := hchk (fun h => d01 (congr_arg Subtype.val h))
      ((hedge_iff u1 u0 (fun h => d01 (congr_arg Subtype.val h).symm)).mpr
        (Or.inl (Finset.pair_comm _ _)))
      fun z h => h.elim (hp3 d01.symm) fun h => h.elim
        (fun e => (hp1 d01.symm d12 e).elim) (fun e => (hp1 d13 d14 e).elim)
    have hz2 : ∀ t, γ t u2 = 0 := hchk (fun h => d02 (congr_arg Subtype.val h))
      ((hedge_iff u2 u0 (fun h => d02 (congr_arg Subtype.val h).symm)).mpr
        (Or.inr (Or.inl (Finset.pair_comm _ _))))
      fun z h => h.elim (fun e => (hp1 d02.symm d12.symm e).elim) fun h => h.elim
        (hp3 d02.symm) (fun e => (hp1 d23 d24 e).elim)
    have hz3 : ∀ t, γ t u3 = 0 := hchk (fun h => d34 (congr_arg Subtype.val h).symm)
      ((hedge_iff u3 u4 (fun h => d34 (congr_arg Subtype.val h))).mpr (Or.inr (Or.inr rfl)))
      fun z h => h.elim (fun e => (hp1 d03.symm d13.symm e).elim) fun h => h.elim
        (fun e => (hp1 d03.symm d23.symm e).elim) (hp2 d34)
    have hz4 : ∀ t, γ t u4 = 0 := hchk (fun h => d34 (congr_arg Subtype.val h))
      ((hedge_iff u4 u3 (fun h => d34 (congr_arg Subtype.val h).symm)).mpr
        (Or.inr (Or.inr (Finset.pair_comm _ _))))
      fun z h => h.elim (fun e => (hp1 d04.symm d14.symm e).elim) fun h => h.elim
        (fun e => (hp1 d04.symm d24.symm e).elim) (hp3 d34.symm)
    refine False.elim (no_geodesic_of_all_vtx hγ fun t => ⟨u0, ?_⟩)
    rcases hγ.2.1 t with ⟨_, _, hx⟩
    refine eq_vtxPt_of_mem_singleton hprops.2.2.2.2.1 ⟨hx.1, fun z hz => ?_, hx.2.2⟩
    have hzu0 : z ≠ u0 := Finset.notMem_singleton.mp hz
    have hpair : ({x, z.1} : Finset VX) ∈ complexX.faces := by
      rw [Finset.pair_comm]; exact z.2.2
    rcases (pair_mem_X_neighbors x z.1 (Finset.notMem_singleton.mp z.2.1)).mp hpair with
      h | h | h | h | h
    · exact absurd (Subtype.ext h) hzu0
    · rw [show z = u1 from Subtype.ext h]; exact hz1 t
    · rw [show z = u2 from Subtype.ext h]; exact hz2 t
    · rw [show z = u3 from Subtype.ext h]; exact hz3 t
    · rw [show z = u4 from Subtype.ext h]; exact hz4 t

/-! ### Global 2D systole `HasSystoleGtTwoPi complexX` -/

def ClosBlock (i : Fin 11) : Set (VX → ℝ) :=
  Cell complexX (triFace i false) ∪ Cell complexX (triFace i true)

def OpenBlock (i : Fin 11) : Set (VX → ℝ) :=
  {x ∈ ClosBlock i | ∀ v : VX, x ≠ vtxPt v}

lemma blkMap_unit {i : Fin 11} {x : VX → ℝ} (hx : x ∈ ClosBlock i) :
    dot3 (blkMap i x) (blkMap i x) = 1 := by
  rcases hx with hx | hx
  · rw [dot3_blkMap_eq_gramForm i false hx.2.1 hx.2.1, cell_norm hx]
  · rw [dot3_blkMap_eq_gramForm i true hx.2.1 hx.2.1, cell_norm hx]

lemma blkMap_zero_pos {i : Fin 11} {x : VX → ℝ} (hx : x ∈ ClosBlock i) :
    0 < blkMap i x 0 := by
  have hs18 : 0 < Real.sqrt (1 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (1 / 8) ≤ Real.sqrt 2 / 3 := by
    have : Real.sqrt (1 / 8) = Real.sqrt 2 / 4 := by
      rw [show (1 / 8 : ℝ) = 2 / 4 ^ 2 from by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  rcases hx with hx | hx
  · have hpos := cell_sum_pos hx
    have hnot : apx i true ∉ triFace i false := apx_not_mem_triFace i false
    have hsum : ∑ v : VX, x v ≤ x (i, false) + x (i, true) + x (apx i false) := by
      rw [← Finset.sum_subset (Finset.subset_univ (triFace i false)) (fun v _ hv => hx.2.1 v hv)]
      dsimp [triFace]
      have h1 : ∀ (a : VX) (S : Finset VX), ∑ v ∈ insert a S, x v ≤ x a + ∑ v ∈ S, x v := by
        intro a S; by_cases ha : a ∈ S
        · rw [Finset.insert_eq_of_mem ha]; linarith [hx.1 a]
        · rw [Finset.sum_insert ha]
      linarith [h1 (i, false) {(i, true), apx i false}, h1 (i, true) {apx i false},
        Finset.sum_singleton x (apx i false)]
    have h0 : blkMap i x 0 = x (i, false) * Real.sqrt (1 / 8) + x (i, true) * Real.sqrt (1 / 8) +
        x (apx i false) * (Real.sqrt 2 / 3) := by
      simp [blkMap, pBase, pApex, hx.2.1 _ hnot]
    rw [h0]
    nlinarith [hx.1 (i, false), hx.1 (i, true), hx.1 (apx i false)]
  · have hpos := cell_sum_pos hx
    have hnot : apx i false ∉ triFace i true := apx_not_mem_triFace i true
    have hsum : ∑ v : VX, x v ≤ x (i, false) + x (i, true) + x (apx i true) := by
      rw [← Finset.sum_subset (Finset.subset_univ (triFace i true)) (fun v _ hv => hx.2.1 v hv)]
      dsimp [triFace]
      have h1 : ∀ (a : VX) (S : Finset VX), ∑ v ∈ insert a S, x v ≤ x a + ∑ v ∈ S, x v := by
        intro a S; by_cases ha : a ∈ S
        · rw [Finset.insert_eq_of_mem ha]; linarith [hx.1 a]
        · rw [Finset.sum_insert ha]
      linarith [h1 (i, false) {(i, true), apx i true}, h1 (i, true) {apx i true},
        Finset.sum_singleton x (apx i true)]
    have h0 : blkMap i x 0 = x (i, false) * Real.sqrt (1 / 8) + x (i, true) * Real.sqrt (1 / 8) +
        x (apx i true) * (Real.sqrt 2 / 3) := by
      simp [blkMap, pBase, pApex, hx.2.1 _ hnot]
    rw [h0]
    nlinarith [hx.1 (i, false), hx.1 (i, true), hx.1 (apx i true)]

lemma closBlock_inter_eq_vtx {i j : Fin 11} (hij : i ≠ j) {x : VX → ℝ}
    (hxi : x ∈ ClosBlock i) (hxj : x ∈ ClosBlock j) :
    ∃ u : VX, u ∈ blkVerts i ∧ u ∈ blkVerts j ∧ x = vtxPt u := by
  have hsuppi : ∀ v, v ∉ blkVerts i → x v = 0 := fun v hv => by
    rcases hxi with h | h <;> exact h.2.1 v (fun hs => hv (triFace_subset_blkVerts i _ hs))
  have hsuppj : ∀ v, v ∉ blkVerts j → x v = 0 := fun v hv => by
    rcases hxj with h | h <;> exact h.2.1 v (fun hs => hv (triFace_subset_blkVerts j _ hs))
  have hpos : 0 < ∑ v : VX, x v := by rcases hxi with h | h <;> exact cell_sum_pos h
  have hnn : ∀ v, 0 ≤ x v := by rcases hxi with h | h <;> exact h.1
  have hnorm : gramForm complexX x x = 1 := by rcases hxi with h | h <;> exact h.2.2
  obtain ⟨u, _, hxu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hui : u ∈ blkVerts i := by by_contra h; exact hxu (hsuppi u h)
  have huj : u ∈ blkVerts j := by by_contra h; exact hxu (hsuppj u h)
  refine ⟨u, hui, huj, eq_vtxPt_of_mem_singleton valid_X.2.2.2.2.2.1 ⟨hnn, fun v hv => ?_, hnorm⟩⟩
  have hvu : v ≠ u := Finset.notMem_singleton.mp hv
  by_contra hxv
  have hvi : v ∈ blkVerts i := by by_contra h; exact hxv (hsuppi v h)
  have hvj : v ∈ blkVerts j := by by_contra h; exact hxv (hsuppj v h)
  exact hvu (blkVerts_inter_subsingleton hij hvi hvj hui huj)

lemma s2Dist_blkVerts (i : Fin 11) {u v : VX} (hu : u ∈ blkVerts i) (hv : v ∈ blkVerts i)
    (huv : u ≠ v) :
    s2Dist (blkMap i (vtxPt u)) (blkMap i (vtxPt v)) =
      if u.1 = i ∧ v.1 = i then thetaX
      else if u.1 ≠ i ∧ v.1 ≠ i then Real.arccos (-5 / 9)
      else alphaX := by
  have haf := apx_fst_ne i false
  have hat := apx_fst_ne i true
  have hft := apx_false_ne_true i
  simp only [blkVerts, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl huv
  all_goals
    simp only [blkMap_vtx_base, blkMap_vtx_apx, s2Dist, dot3_pBase, dot3_pApex,
      dot3_pBase_pApex, dot3_symm (pApex _) (pBase _), ne_eq, haf, hat, ↓reduceIte,
      and_self, and_false, false_and, not_true_eq_false, not_false_eq_true, reduceCtorEq,
      thetaX, alphaX]

lemma s2Dist_blkVerts_bounds (i : Fin 11) {u v : VX} (hu : u ∈ blkVerts i) (hv : v ∈ blkVerts i)
    (huv : u ≠ v) :
    alphaX ≤ s2Dist (blkMap i (vtxPt u)) (blkMap i (vtxPt v)) ∧
      s2Dist (blkMap i (vtxPt u)) (blkMap i (vtxPt v)) ≤ thetaX := by
  rw [s2Dist_blkVerts i hu hv huv]
  split_ifs
  · exact ⟨alphaX_le_diag.trans diag_le_thetaX, le_rfl⟩
  · exact ⟨alphaX_le_diag, diag_le_thetaX⟩
  · exact ⟨le_rfl, alphaX_le_diag.trans diag_le_thetaX⟩

lemma chain_in_block_ge (i : Fin 11) :
    ∀ (m : ℕ) (p : Fin (m + 1) → VX → ℝ),
      (∀ j : Fin m, ∃ s : Bool, p j.castSucc ∈ Cell complexX (triFace i s) ∧
        p j.succ ∈ Cell complexX (triFace i s)) →
      p 0 ∈ ClosBlock i →
      s2Dist (blkMap i (p 0)) (blkMap i (p (Fin.last m))) ≤
        ∑ j : Fin m, cellDist complexX (p j.castSucc) (p j.succ) := by
  intro m; induction m with
  | zero =>
    intro p _ hp0
    simp [s2Dist, blkMap_unit hp0, Real.arccos_one]
  | succ m ih =>
    intro p hc hp0
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k => p k.castSucc) (fun j => hc j.castSucc) hp0
    obtain ⟨s, ha, hb⟩ := hc (Fin.last m)
    have hstep : cellDist complexX (p (Fin.last m).castSucc) (p (Fin.last m).succ) =
        s2Dist (blkMap i (p (Fin.last m).castSucc)) (blkMap i (p (Fin.last m).succ)) := by
      rw [cellDist_eq_arccos, s2Dist, dot3_blkMap_eq_gramForm i s ha.2.1 hb.2.1]
    have hmid : p (Fin.last m).castSucc ∈ ClosBlock i :=
        by cases s <;> [exact Or.inl ha; exact Or.inr ha]
    have hend : p (Fin.last m).succ ∈ ClosBlock i :=
        by cases s <;> [exact Or.inl hb; exact Or.inr hb]
    have htri := s2Dist_triangle (blkMap_unit hp0) (blkMap_unit hmid) (blkMap_unit hend)
    have hprev' : s2Dist (blkMap i (p 0)) (blkMap i (p (Fin.last m).castSucc)) ≤
        ∑ j : Fin m, cellDist complexX (p j.castSucc.castSucc) (p j.castSucc.succ) := hprev
    rw [← hstep] at htri
    exact (Fin.succ_last m ▸ htri).trans (add_le_add_left hprev' _)

lemma exists_min_fin : ∀ {n : ℕ} {P : Fin n → Prop}, (∃ j : Fin n, P j) →
    ∃ k : Fin n, P k ∧ ∀ j : Fin n, j.1 < k.1 → ¬ P j
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | n + 1, P, ⟨j, hj⟩ => by
    by_cases h0 : P 0
    · exact ⟨0, h0, fun i hi => absurd hi (Nat.not_lt_zero i.1)⟩
    · have hex : ∃ i : Fin n, P i.succ := by
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 from fun h => h0 (h ▸ hj))
        exact ⟨i, hj⟩
      obtain ⟨k, hk, hmin⟩ := exists_min_fin hex
      refine ⟨k.succ, hk, fun i hi => ?_⟩
      by_cases hi0 : i = 0
      · exact hi0 ▸ h0
      · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        exact hmin i' (Nat.lt_of_succ_lt_succ hi)

lemma chain_vtx_ge_alpha :
    ∀ (m : ℕ) (p : Fin (m + 1) → VX → ℝ) (u v : VX),
      p 0 = vtxPt u → p (Fin.last m) = vtxPt v → u ≠ v →
      (∀ j : Fin m, ∃ σ ∈ complexX.faces, p j.castSucc ∈ Cell complexX σ ∧
        p j.succ ∈ Cell complexX σ) →
      alphaX ≤ ∑ j : Fin m, cellDist complexX (p j.castSucc) (p j.succ) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p u v hp0 hpl huv hc
    have hstep_blk : ∀ j : Fin m, ∃ (i : Fin 11) (s : Bool),
        p j.castSucc ∈ Cell complexX (triFace i s) ∧ p j.succ ∈ Cell complexX (triFace i s) := by
      intro j
      obtain ⟨σ, ⟨_, i, s, hsub⟩, ha, hb⟩ := hc j
      exact ⟨i, s, cell_subset_of_subset complexX hsub ha, cell_subset_of_subset complexX hsub hb⟩
    rcases m with _ | m'
    · exfalso; exact huv (vtxPt_inj (hp0.symm.trans hpl))
    · obtain ⟨i₀, s₀, ha₀, hb₀⟩ := hstep_blk 0
      have hp0_blk : p 0 ∈ ClosBlock i₀ := by cases s₀ <;> [exact Or.inl ha₀; exact Or.inr ha₀]
      have hui₀ : u ∈ blkVerts i₀ := by
        by_contra h
        have : p 0 u = 0 := by
          rcases hp0_blk with hc0 | hc0 <;>
            exact hc0.2.1 u (fun hs => h (triFace_subset_blkVerts i₀ _ hs))
        rw [hp0, vtxPt_apply_self] at this; norm_num at this
      by_cases hall : ∀ j : Fin (m' + 1), ∃ s : Bool,
          p j.castSucc ∈ Cell complexX (triFace i₀ s) ∧ p j.succ ∈ Cell complexX (triFace i₀ s)
      · have hle := chain_in_block_ge i₀ (m' + 1) p hall hp0_blk
        have hvi₀ : v ∈ blkVerts i₀ := by
          obtain ⟨sl, _, hbl⟩ := hall (Fin.last m')
          by_contra h
          have : p (Fin.last (m' + 1)) v = 0 :=
            hbl.2.1 v (fun hs => h (triFace_subset_blkVerts i₀ sl hs))
          rw [hpl, vtxPt_apply_self] at this; norm_num at this
        rw [hp0, hpl] at hle
        exact (s2Dist_blkVerts_bounds i₀ hui₀ hvi₀ huv).1.trans hle
      · push Not at hall
        obtain ⟨kf, hknot, hkmin⟩ := exists_min_fin hall
        let k : ℕ := kf.1
        have hk : k < m' + 1 := kf.2
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : kf = 0 := Fin.ext (by change k = 0; omega)
          rw [hk0] at hknot
          exact hknot s₀ ha₀ hb₀
        have hprev : ∀ j : Fin k, ∃ s : Bool,
            p ⟨j.1, by omega⟩ ∈ Cell complexX (triFace i₀ s) ∧
            p ⟨j.1 + 1, by omega⟩ ∈ Cell complexX (triFace i₀ s) := fun j => by
          have h := hkmin ⟨j.1, by omega⟩ j.2
          push Not at h; exact h
        obtain ⟨s_prev, _, hpk_i⟩ := hprev ⟨k - 1, by omega⟩
        have hpk_ci : p ⟨k, by omega⟩ ∈ ClosBlock i₀ := by
          have heq : (⟨k - 1 + 1, by omega⟩ : Fin (m' + 2)) = ⟨k, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel hk_pos)
          rw [heq] at hpk_i
          cases s_prev <;> [exact Or.inl hpk_i; exact Or.inr hpk_i]
        obtain ⟨i₁, s₁, hpk_j, hpk1_j⟩ := hstep_blk kf
        have hij : i₀ ≠ i₁ := fun he => hknot s₁ (he ▸ hpk_j) (he ▸ hpk1_j)
        have hpk_cj : p ⟨k, by omega⟩ ∈ ClosBlock i₁ := by
          cases s₁ <;> [exact Or.inl hpk_j; exact Or.inr hpk_j]
        obtain ⟨w, hwi₀, _, hpw⟩ := closBlock_inter_eq_vtx hij hpk_ci hpk_cj
        -- Split sum at k
        have hsplit : (∑ j : Fin (m' + 1), cellDist complexX (p j.castSucc) (p j.succ)) =
            (∑ j : Fin k, cellDist complexX (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) +
            (∑ j : Fin (m' + 1 - k),
              cellDist complexX (p ⟨k + j.1, by omega⟩) (p ⟨k + j.1 + 1, by omega⟩)) := by
          have hm_eq : m' + 1 = k + (m' + 1 - k) := by omega
          let e : Fin (k + (m' + 1 - k)) ≃ Fin (m' + 1) := finCongr hm_eq.symm
          rw [← Equiv.sum_comp e, Fin.sum_univ_add]
          congr 1
        rw [hsplit]
        by_cases huw : u ≠ w
        · have h1 := chain_in_block_ge i₀ k (fun r => p ⟨r.1, by omega⟩) hprev hp0_blk
          change s2Dist (blkMap i₀ (p 0)) (blkMap i₀ (p ⟨k, by omega⟩)) ≤ _ at h1
          rw [hp0, hpw] at h1
          have h2 : 0 ≤ ∑ j : Fin (m' + 1 - k),
              cellDist complexX (p ⟨k + j.1, by omega⟩) (p ⟨k + j.1 + 1, by omega⟩) :=
            Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _
          exact (s2Dist_blkVerts_bounds i₀ hui₀ hwi₀ huw).1.trans (h1.trans (le_add_of_nonneg_right
              h2))
        · push Not at huw; subst huw
          have h1 : 0 ≤ ∑ j : Fin k,
              cellDist complexX (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) :=
            Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _
          have h2 := ih (m' + 1 - k) (by omega) (fun r => p ⟨k + r.1, by omega⟩) u v
            (by simpa using hpw) (by convert hpl using 2; ext; simp; omega) huv
            (fun j => hc ⟨k + j.1, by omega⟩)
          exact le_add_of_nonneg_of_le h1 h2

lemma chain_vtx_blk_ge (i : Fin 11) :
    ∀ (m : ℕ) (p : Fin (m + 1) → VX → ℝ) (u v : VX),
      u ∈ blkVerts i → v ∈ blkVerts i → p 0 = vtxPt u → p (Fin.last m) = vtxPt v →
      (∀ j : Fin m, ∃ σ ∈ complexX.faces, p j.castSucc ∈ Cell complexX σ ∧
        p j.succ ∈ Cell complexX σ) →
      s2Dist (blkMap i (vtxPt u)) (blkMap i (vtxPt v)) ≤
        ∑ j : Fin m, cellDist complexX (p j.castSucc) (p j.succ) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p u v hui hvi hp0 hpl hc
    have hstep_blk : ∀ j : Fin m, ∃ (k : Fin 11) (b : Bool),
        p j.castSucc ∈ Cell complexX (triFace k b) ∧ p j.succ ∈ Cell complexX (triFace k b) := by
      intro j; obtain ⟨σ, ⟨_, k, b, hsub⟩, ha, hb⟩ := hc j
      exact ⟨k, b, cell_subset_of_subset complexX hsub ha, cell_subset_of_subset complexX hsub hb⟩
    by_cases huv : u = v
    · subst huv
      have hu_ci : vtxPt u ∈ ClosBlock i := by
        simp only [blkVerts, Finset.mem_insert, Finset.mem_singleton] at hui
        rcases hui with rfl | rfl | rfl | rfl
        · exact Or.inl (vtxPt_mem_cell valid_X.2.2.2.2.2.1 (by simp [triFace]))
        · exact Or.inl (vtxPt_mem_cell valid_X.2.2.2.2.2.1 (by simp [triFace]))
        · exact Or.inl (vtxPt_mem_cell valid_X.2.2.2.2.2.1 (by simp [triFace]))
        · exact Or.inr (vtxPt_mem_cell valid_X.2.2.2.2.2.1 (by simp [triFace]))
      rw [s2Dist, blkMap_unit hu_ci, Real.arccos_one]
      exact Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _
    · rcases m with _ | m'
      · exact absurd (vtxPt_inj (hp0.symm.trans hpl)) huv
      · obtain ⟨j₀, b₀, ha₀, hb₀⟩ := hstep_blk 0
        have hp0_j₀ : p 0 ∈ ClosBlock j₀ := by cases b₀ <;> [exact Or.inl ha₀; exact Or.inr ha₀]
        have huj₀ : u ∈ blkVerts j₀ := by
          by_contra h
          have : p 0 u = 0 := ha₀.2.1 u (fun hs => h (triFace_subset_blkVerts j₀ b₀ hs))
          rw [hp0, vtxPt_apply_self] at this; norm_num at this
        by_cases hall : ∀ j : Fin (m' + 1), ∃ b : Bool,
            p j.castSucc ∈ Cell complexX (triFace j₀ b) ∧
            p j.succ ∈ Cell complexX (triFace j₀ b)
        · by_cases hij : i = j₀
          · subst hij
            have h := chain_in_block_ge i (m' + 1) p hall hp0_j₀
            rwa [hp0, hpl] at h
          · exfalso
            obtain ⟨bl, _, hbl⟩ := hall (Fin.last m')
            have hvj₀ : v ∈ blkVerts j₀ := by
              by_contra h
              have := hbl.2.1 v (fun hs => h (triFace_subset_blkVerts j₀ bl hs))
              rw [Fin.succ_last, hpl, vtxPt_apply_self] at this; norm_num at this
            exact huv (blkVerts_inter_subsingleton hij hui huj₀ hvi hvj₀)
        · push Not at hall
          obtain ⟨kf, hknot, hkmin⟩ := exists_min_fin hall
          let k : ℕ := kf.1
          have hk : k < m' + 1 := kf.2
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : kf = 0 := Fin.ext (by change k = 0; omega)
            rw [hk0] at hknot; exact hknot b₀ ha₀ hb₀
          have hpref : ∀ j : Fin k, ∃ b : Bool,
              p ⟨j.1, by omega⟩ ∈ Cell complexX (triFace j₀ b) ∧
              p ⟨j.1 + 1, by omega⟩ ∈ Cell complexX (triFace j₀ b) := fun j => by
            have h := hkmin ⟨j.1, by omega⟩ j.2; push Not at h; exact h
          have hpk_j₀ : p ⟨k, by omega⟩ ∈ ClosBlock j₀ := by
            obtain ⟨b, _, hb⟩ := hpref ⟨k - 1, by omega⟩
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin (m' + 2)) = ⟨k, by omega⟩ :=
              Fin.ext (Nat.sub_add_cancel hk_pos)
            rw [heq] at hb; cases b <;> [exact Or.inl hb; exact Or.inr hb]
          obtain ⟨j₁, b₁, ha₁, hb₁⟩ := hstep_blk kf
          have hj₀₁ : j₀ ≠ j₁ := fun he => hknot b₁ (he ▸ ha₁) (he ▸ hb₁)
          obtain ⟨w, hwj₀, _, hpw⟩ := closBlock_inter_eq_vtx hj₀₁ hpk_j₀
            (by cases b₁ <;> [exact Or.inl ha₁; exact Or.inr ha₁])
          have hsplit : (∑ j : Fin (m' + 1), cellDist complexX (p j.castSucc) (p j.succ)) =
              (∑ j : Fin k, cellDist complexX (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) +
              (∑ j : Fin (m' + 1 - k),
                cellDist complexX (p ⟨k + j.1, by omega⟩) (p ⟨k + j.1 + 1, by omega⟩)) := by
            have hm_eq : m' + 1 = k + (m' + 1 - k) := by omega
            rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_add]; congr 1
          rw [hsplit]
          by_cases huw : u = w
          · subst huw
            have h1 : 0 ≤ ∑ j : Fin k,
                cellDist complexX (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) :=
              Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _
            have h2 := ih (m' + 1 - k) (by omega) (fun r => p ⟨k + r.1, by omega⟩) u v hui hvi
              (by simpa using hpw) (by convert hpl using 2; ext; simp; omega)
              (fun j => hc ⟨k + j.1, by omega⟩)
            exact le_add_of_nonneg_of_le h1 h2
          · by_cases hwv : w = v
            · subst hwv
              have hij : i = j₀ := by
                by_contra hne
                exact huw (blkVerts_inter_subsingleton hne hui huj₀ hvi hwj₀)
              subst hij
              have h1 := chain_in_block_ge i k (fun r => p ⟨r.1, by omega⟩) hpref hp0_j₀
              change s2Dist (blkMap _ (p 0)) (blkMap _ (p ⟨k, by omega⟩)) ≤ _ at h1
              rw [hp0, hpw] at h1
              have h2 : 0 ≤ ∑ j : Fin (m' + 1 - k),
                  cellDist complexX (p ⟨k + j.1, by omega⟩) (p ⟨k + j.1 + 1, by omega⟩) :=
                Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _
              exact h1.trans (le_add_of_nonneg_right h2)
            · have h1 := chain_in_block_ge j₀ k (fun r => p ⟨r.1, by omega⟩) hpref hp0_j₀
              change s2Dist (blkMap _ (p 0)) (blkMap _ (p ⟨k, by omega⟩)) ≤ _ at h1
              rw [hp0, hpw] at h1
              have h1' := (s2Dist_blkVerts_bounds j₀ huj₀ hwj₀ huw).1.trans h1
              have h2 := chain_vtx_ge_alpha (m' + 1 - k) (fun r => p ⟨k + r.1, by omega⟩) w v
                (by simpa using hpw) (by convert hpl using 2; ext; simp; omega) hwv
                (fun j => hc ⟨k + j.1, by omega⟩)
              exact (s2Dist_blkVerts_bounds i hui hvi huv).2.trans
                ((by linarith [thetaX_lt_two_alphaX] : thetaX ≤ alphaX + alphaX).trans
                  (add_le_add h1' h2))

lemma chain_blk_ge_s2Dist (i : Fin 11) {x y : VX → ℝ} (hx : x ∈ ClosBlock i)
    (hy : y ∈ ClosBlock i) {s : ℝ} (hs : s ∈ ChainLengths complexX x y) :
    s2Dist (blkMap i x) (blkMap i y) ≤ s := by
  rcases hs with ⟨m, p, hp0, hpl, hc, rfl⟩
  have hstep_blk : ∀ j : Fin m, ∃ (k : Fin 11) (b : Bool),
      p j.castSucc ∈ Cell complexX (triFace k b) ∧ p j.succ ∈ Cell complexX (triFace k b) := by
    intro j; obtain ⟨σ, ⟨_, k, b, hsub⟩, ha, hb⟩ := hc j
    exact ⟨k, b, cell_subset_of_subset complexX hsub ha, cell_subset_of_subset complexX hsub hb⟩
  by_cases hall : ∀ j : Fin m, ∃ b : Bool,
      p j.castSucc ∈ Cell complexX (triFace i b) ∧ p j.succ ∈ Cell complexX (triFace i b)
  · have := chain_in_block_ge i m p hall (hp0 ▸ hx)
    rwa [hp0, hpl] at this
  · push Not at hall
    obtain ⟨kf₁, hk₁_not, hk₁_min⟩ := exists_min_fin hall
    let k₁ : ℕ := kf₁.1
    have hk₁ : k₁ < m := kf₁.2
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k₁) hk₁
    have hpref : ∀ j : Fin k₁, ∃ b : Bool,
        p ⟨j.1, by omega⟩ ∈ Cell complexX (triFace i b) ∧
        p ⟨j.1 + 1, by omega⟩ ∈ Cell complexX (triFace i b) := fun j => by
      have h := hk₁_min ⟨j.1, by omega⟩ j.2; push Not at h; exact h
    have hpk₁_i : p ⟨k₁, by omega⟩ ∈ ClosBlock i := by
      by_cases h0 : k₁ = 0
      · convert hx using 1; rw [← hp0]; congr 1; exact Fin.ext h0
      · obtain ⟨b, _, hb⟩ := hpref ⟨k₁ - 1, by omega⟩
        have heq : (⟨k₁ - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k₁, by omega⟩ :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
        rw [heq] at hb; cases b <;> [exact Or.inl hb; exact Or.inr hb]
    obtain ⟨j₁, b₁, ha₁, hb₁⟩ := hstep_blk kf₁
    have hij₁ : i ≠ j₁ := fun he => hk₁_not b₁ (he ▸ ha₁) (he ▸ hb₁)
    obtain ⟨u, hui, _, hpu⟩ := closBlock_inter_eq_vtx hij₁ hpk₁_i
      (by cases b₁ <;> [exact Or.inl ha₁; exact Or.inr ha₁])
    let revIdx : Fin m → Fin m := fun r => ⟨m - 1 - r.1, by omega⟩
    have hex2 : ∃ r : Fin m, ∀ b : Bool,
        p (revIdx r).castSucc ∈ Cell complexX (triFace i b) →
          p (revIdx r).succ ∉ Cell complexX (triFace i b) := by
      refine ⟨⟨m - 1 - k₁, by omega⟩, ?_⟩
      have hrev : revIdx ⟨m - 1 - k₁, by omega⟩ = kf₁ :=
        Fin.ext (show m - 1 - (m - 1 - k₁) = k₁ by omega)
      rw [hrev]; exact hk₁_not
    obtain ⟨rf₂, hr₂_not, hr₂_min⟩ := exists_min_fin hex2
    let r₂ : ℕ := rf₂.1
    have hr₂ : r₂ < m := rf₂.2
    let k₂ : ℕ := m - r₂
    have hk₂_def : k₂ = m - r₂ := rfl
    have hk₁₂ : k₁ + 1 ≤ k₂ := by
      by_contra hlt
      have hrlt : m - 1 - k₁ < r₂ := by omega
      have hmin := hr₂_min ⟨m - 1 - k₁, by omega⟩ hrlt
      have hrev : revIdx ⟨m - 1 - k₁, by omega⟩ = kf₁ :=
        Fin.ext (show m - 1 - (m - 1 - k₁) = k₁ by omega)
      rw [hrev] at hmin; exact hmin hk₁_not
    have hsuff : ∀ j : Fin r₂, ∃ b : Bool,
        p ⟨k₂ + j.1, by omega⟩ ∈ Cell complexX (triFace i b) ∧
        p ⟨k₂ + j.1 + 1, by omega⟩ ∈ Cell complexX (triFace i b) := fun j => by
      have h := hr₂_min ⟨r₂ - 1 - j.1, by omega⟩ (show r₂ - 1 - j.1 < r₂ by omega)
      push Not at h; obtain ⟨b, h1, h2⟩ := h
      have he1 : (revIdx ⟨r₂ - 1 - j.1, by omega⟩).castSucc = ⟨k₂ + j.1, by omega⟩ :=
        Fin.ext (show m - 1 - (r₂ - 1 - j.1) = m - r₂ + j.1 by omega)
      have he2 : (revIdx ⟨r₂ - 1 - j.1, by omega⟩).succ = ⟨k₂ + j.1 + 1, by omega⟩ :=
        Fin.ext (show m - 1 - (r₂ - 1 - j.1) + 1 = m - r₂ + j.1 + 1 by omega)
      exact ⟨b, he1 ▸ h1, he2 ▸ h2⟩
    have hpk₂_i : p ⟨k₂, by omega⟩ ∈ ClosBlock i := by
      by_cases h0 : r₂ = 0
      · have : (⟨k₂, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hk₂_def, h0])
        rw [this, hpl]; exact hy
      · obtain ⟨b, ha, _⟩ := hsuff ⟨0, by omega⟩
        have heq : (⟨k₂ + 0, by omega⟩ : Fin (m + 1)) = ⟨k₂, by omega⟩ := Fin.ext (by simp)
        rw [heq] at ha; cases b <;> [exact Or.inl ha; exact Or.inr ha]
    have hrev2 : revIdx rf₂ = ⟨k₂ - 1, by omega⟩ :=
      Fin.ext (show m - 1 - r₂ = m - r₂ - 1 by omega)
    obtain ⟨j₂, b₂, ha₂, hb₂⟩ := hstep_blk (revIdx rf₂)
    have hij₂ : i ≠ j₂ := fun he => hr₂_not b₂ (he ▸ ha₂) (he ▸ hb₂)
    obtain ⟨v, hvi, _, hpv⟩ := closBlock_inter_eq_vtx hij₂ hpk₂_i (by
      have heq : (revIdx rf₂).succ = ⟨k₂, by omega⟩ :=
        Fin.ext (show m - 1 - r₂ + 1 = m - r₂ by omega)
      rw [heq] at hb₂; cases b₂ <;> [exact Or.inl hb₂; exact Or.inr hb₂])
    have hsplit3 : (∑ j : Fin m, cellDist complexX (p j.castSucc) (p j.succ)) =
        (∑ j : Fin k₁, cellDist complexX (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) +
        (∑ j : Fin (k₂ - k₁),
          cellDist complexX (p ⟨k₁ + j.1, by omega⟩) (p ⟨k₁ + j.1 + 1, by omega⟩)) +
        (∑ j : Fin r₂, cellDist complexX (p ⟨k₂ + j.1, by omega⟩) (p ⟨k₂ + j.1 + 1, by omega⟩)) :=
            by
      have hm1 : m = (k₁ + (k₂ - k₁)) + r₂ := by omega
      rw [← Equiv.sum_comp (finCongr hm1.symm), Fin.sum_univ_add, Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by congr 2 <;> (ext; simp [k₂]; omega)
    rw [hsplit3]
    have hs1 := chain_in_block_ge i k₁ (fun r => p ⟨r.1, by omega⟩) hpref (hp0 ▸ hx)
    change s2Dist (blkMap i (p 0)) (blkMap i (p ⟨k₁, by omega⟩)) ≤ _ at hs1
    rw [hp0, hpu] at hs1
    have hs3 := chain_in_block_ge i r₂ (fun r => p ⟨k₂ + r.1, by omega⟩) hsuff
      (by simpa using hpk₂_i)
    rw [show (⟨k₂ + (0 : Fin (r₂ + 1)).1, by omega⟩ : Fin (m + 1)) = ⟨k₂, by omega⟩ from
      by ext; simp, hpv,
      show (⟨k₂ + (Fin.last r₂).1, by omega⟩ : Fin (m + 1)) = Fin.last m from
      by ext; simp [k₂]; omega, hpl] at hs3
    have hs2 := chain_vtx_blk_ge i (k₂ - k₁) (fun r => p ⟨k₁ + r.1, by omega⟩) u v hui hvi
      (by simpa using hpu) (by convert hpv using 2; ext; simp; omega)
      (fun j => hc ⟨k₁ + j.1, by omega⟩)
    have ht1 := s2Dist_triangle (blkMap_unit hx) (blkMap_unit (hpu ▸ hpk₁_i))
      (blkMap_unit (hpv ▸ hpk₂_i))
    have ht2 := s2Dist_triangle (blkMap_unit hx) (blkMap_unit (hpv ▸ hpk₂_i)) (blkMap_unit hy)
    exact (by linarith : s2Dist (blkMap i x) (blkMap i y) ≤
      s2Dist (blkMap i x) (blkMap i (vtxPt u)) +
        s2Dist (blkMap i (vtxPt u)) (blkMap i (vtxPt v)) +
        s2Dist (blkMap i (vtxPt v)) (blkMap i y)).trans (add_le_add (add_le_add hs1 hs2) hs3)

lemma s2Dist_add_of_pos_comb {p q m : Vec3} (hp : dot3 p p = 1) (hq : dot3 q q = 1)
    (hm : dot3 m m = 1) (hpq : -1 < dot3 p q) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hcomb : b • p + a • q = r • m) :
    s2Dist p m + s2Dist m q = s2Dist p q := by
  set θ := s2Dist p q
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθp : θ < Real.pi := Real.arccos_lt_pi.mpr hpq
  have hcθ : Real.cos θ = dot3 p q := by
    have h := dot3_sq_le p q; rw [hp, hq] at h
    exact Real.cos_arccos hpq.le (by nlinarith)
  have hsθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθp.le
  have hr2 : r ^ 2 = b ^ 2 + 2 * a * b * Real.cos θ + a ^ 2 := by
    have h := congr_arg (fun v => dot3 v v) hcomb
    have h1 : dot3 (b • p + a • q) (b • p + a • q) =
        b ^ 2 * dot3 p p + 2 * a * b * dot3 p q + a ^ 2 * dot3 q q := by simp [dot3]; ring
    have h2 : dot3 (r • m) (r • m) = r ^ 2 * dot3 m m := by simp [dot3]; ring
    rw [h1, h2, hp, hq, hm, ← hcθ] at h; linarith
  have hdpm : dot3 p m = (b + a * Real.cos θ) / r := by
    have h := congr_arg (dot3 p) hcomb
    have h1 : dot3 p (b • p + a • q) = b * dot3 p p + a * dot3 p q := by simp [dot3]; ring
    have h2 : dot3 p (r • m) = r * dot3 p m := by simp [dot3]; ring
    rw [h1, h2, hp, ← hcθ] at h; field_simp [hr.ne']; linarith
  have hdmq : dot3 m q = (a + b * Real.cos θ) / r := by
    have h := congr_arg (fun v => dot3 v q) hcomb
    have h1 : dot3 (b • p + a • q) q = b * dot3 p q + a * dot3 q q := by simp [dot3]; ring
    have h2 : dot3 (r • m) q = r * dot3 m q := by simp [dot3]; ring
    rw [h1, h2, hq, ← hcθ] at h; field_simp [hr.ne']; linarith
  set d₁ := s2Dist p m
  set d₂ := s2Dist m q
  have hcd₁ : Real.cos d₁ = (b + a * Real.cos θ) / r := by
    rw [← hdpm]; have h := dot3_sq_le p m; rw [hp, hm] at h
    exact Real.cos_arccos (by nlinarith) (by nlinarith)
  have hcd₂ : Real.cos d₂ = (a + b * Real.cos θ) / r := by
    rw [← hdmq]; have h := dot3_sq_le m q; rw [hm, hq] at h
    exact Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsd₁_sq : Real.sin d₁ ^ 2 = (a * Real.sin θ / r) ^ 2 := by
    have h1 : r ^ 2 * Real.sin d₁ ^ 2 + (b + a * Real.cos θ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq d₁; rw [hcd₁] at this; field_simp [hr.ne'] at this; linarith
    have h2 := Real.sin_sq_add_cos_sq θ
    field_simp [hr.ne']
    linear_combination h1 + hr2 - a ^ 2 * h2
  have hsd₁ : Real.sin d₁ = a * Real.sin θ / r := by
    have h1 : 0 ≤ Real.sin d₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have h2 : 0 ≤ a * Real.sin θ / r := div_nonneg (mul_nonneg ha hsθ) hr.le
    nlinarith
  have hd₁_le : d₁ ≤ θ := by
    have hsin_sub : Real.sin (θ - d₁) = b * Real.sin θ / r := by
      rw [Real.sin_sub, hcd₁, hsd₁]; field_simp [hr.ne']; ring
    by_cases hθz : θ = 0
    · have : Real.cos d₁ = 1 := by
        rw [hcd₁, hθz, Real.cos_zero]
        rw [hθz, Real.cos_zero] at hr2
        have hab : r = a + b := by nlinarith
        field_simp [hr.ne']; linarith
      have hd₁0 : d₁ = 0 := by
        have := congr_arg Real.arccos this
        rwa [Real.arccos_cos (show 0 ≤ d₁ from Real.arccos_nonneg _)
          (show d₁ ≤ Real.pi from Real.arccos_le_pi _), Real.arccos_one] at this
      linarith
    · have hsθ_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθz)) hθp
      by_contra hlt; push Not at hlt
      have : Real.sin (θ - d₁) < 0 := by
        rw [show θ - d₁ = -(d₁ - θ) from by ring, Real.sin_neg]
        exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by have h1 : d₁ ≤ Real.pi := Real.arccos_le_pi _
              have h2 : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz); linarith))
      linarith [div_nonneg (mul_nonneg hb hsθ_pos.le) hr.le]
  have hcos_sub : Real.cos (θ - d₁) = Real.cos d₂ := by
    rw [Real.cos_sub, hcd₁, hsd₁, hcd₂]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination a * Real.sin_sq_add_cos_sq θ
  have hd₂_eq : θ - d₁ = d₂ := by
    have hd₁0 : 0 ≤ d₁ := Real.arccos_nonneg _
    have hd₂0 : 0 ≤ d₂ := Real.arccos_nonneg _
    have hd₂p : d₂ ≤ Real.pi := Real.arccos_le_pi _
    have := congr_arg Real.arccos hcos_sub
    rwa [Real.arccos_cos (by linarith) (by linarith), Real.arccos_cos hd₂0 hd₂p] at this
  linarith

lemma sphDist_closBlock_eq (i : Fin 11) {x y : VX → ℝ} (hx : x ∈ ClosBlock i)
    (hy : y ∈ ClosBlock i) :
    (ChainLengths complexX x y).Nonempty ∧
      sphDist complexX x y = s2Dist (blkMap i x) (blkMap i y) := by
  suffices hex : ∃ s ∈ ChainLengths complexX x y, s ≤ s2Dist (blkMap i x) (blkMap i y) by
    rcases hex with ⟨s, hs, hle⟩
    exact ⟨⟨s, hs⟩, le_antisymm ((csInf_le (bddBelow_chainLengths _ _ _) hs).trans hle)
      (le_csInf ⟨s, hs⟩ fun _ ht => chain_blk_ge_s2Dist i hx hy ht)⟩
  have htf : ∀ b : Bool, triFace i b ∈ complexX.faces := fun b =>
    ⟨by simp [triFace], i, b, Finset.Subset.refl _⟩
  have hsame : ∀ b : Bool, x ∈ Cell complexX (triFace i b) → y ∈ Cell complexX (triFace i b) →
      ∃ s ∈ ChainLengths complexX x y, s ≤ s2Dist (blkMap i x) (blkMap i y) := fun b hxb hyb =>
    ⟨_, chainLengths_single (htf b) hxb hyb, by
      rw [cellDist_eq_arccos, s2Dist, dot3_blkMap_eq_gramForm i b hxb.2.1 hyb.2.1]⟩
  have hcross : ∀ {u v : VX → ℝ}, u ∈ Cell complexX (triFace i false) →
      v ∈ Cell complexX (triFace i true) →
      ∃ s ∈ ChainLengths complexX u v, s ≤ s2Dist (blkMap i u) (blkMap i v) := by
    intro u v hu hv
    set a := u (apx i false)
    set b := v (apx i true)
    have ha0 : 0 ≤ a := hu.1 _
    have hb0 : 0 ≤ b := hv.1 _
    by_cases hab : a + b = 0
    · have ha : a = 0 := by linarith
      have hu' : u ∈ Cell complexX (triFace i true) := ⟨hu.1, fun z hz => by
        by_cases hzf : z = apx i false
        · exact hzf ▸ ha
        · exact hu.2.1 z fun hzt => by
            simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at hzt hz
            tauto, hu.2.2⟩
      exact ⟨_, chainLengths_single (htf true) hu' hv, by
        rw [cellDist_eq_arccos, s2Dist, dot3_blkMap_eq_gramForm i true hu'.2.1 hv.2.1]⟩
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha0 hb0) (Ne.symm hab)
      have hut : u (apx i true) = 0 :=
        hu.2.1 _ (apx_not_mem_triFace i false)
      have hvf : v (apx i false) = 0 :=
        hv.2.1 _ (apx_not_mem_triFace i true)
      set c₀ := b * u (i, false) + a * v (i, false) + (4 / 3) * a * b
      set c₁ := b * u (i, true) + a * v (i, true) + (4 / 3) * a * b
      let w0 : VX → ℝ := fun z =>
        if z = (i, false) then c₀ else if z = (i, true) then c₁ else 0
      have hw0_supp : ∀ b' : Bool, ∀ z, z ∉ triFace i b' → w0 z = 0 := fun b' z hz => by
        simp [w0, show z ≠ (i, false) from fun h => hz (by simp [triFace, h]),
          show z ≠ (i, true) from fun h => hz (by simp [triFace, h])]
      have hcomb0 : b • blkMap i u + a • blkMap i v = blkMap i w0 := by
        have hb01 : ((i, false) : VX) ≠ (i, true) := by simp
        have haf0 : apx i false ≠ (i, false) := fun h => apx_fst_ne i false (congr_arg Prod.fst h)
        have haf1 : apx i false ≠ (i, true) := fun h => apx_fst_ne i false (congr_arg Prod.fst h)
        have hat0 : apx i true ≠ (i, false) := fun h => apx_fst_ne i true (congr_arg Prod.fst h)
        have hat1 : apx i true ≠ (i, true) := fun h => apx_fst_ne i true (congr_arg Prod.fst h)
        have hs18 : Real.sqrt (1 / 8) = Real.sqrt 2 / 4 := by
          rw [show (1 / 8 : ℝ) = 2 / 4 ^ 2 from by norm_num, Real.sqrt_div (by norm_num),
            Real.sqrt_sq (by norm_num)]
        ext k; fin_cases k
        · dsimp only [blkMap, pBase, pApex, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, w0, c₀, c₁, a, b]
          simp only [↓reduceIte, hb01.symm, haf0, haf1, hat0, hat1, hut, hvf, hs18]; ring
        · dsimp only [blkMap, pBase, pApex, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, w0, c₀, c₁, a, b]
          simp only [↓reduceIte, hb01.symm, haf0, haf1, hat0, hat1, hut, hvf]; ring
        · dsimp only [blkMap, pBase, pApex, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, w0, c₀, c₁, a, b]
          simp only [↓reduceIte, hb01.symm, haf0, haf1, hat0, hat1, hut, hvf]; ring
      have hw0_0 : 0 < blkMap i w0 0 := by
        rw [← hcomb0]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hpu := blkMap_zero_pos (Or.inl hu)
        have hpv := blkMap_zero_pos (Or.inr hv)
        by_cases ha_pos : 0 < a
        · nlinarith
        · have hb_pos : 0 < b := by linarith
          nlinarith
      have hgw_pos : 0 < gramForm complexX w0 w0 := by
        rw [← dot3_blkMap_eq_gramForm i false (hw0_supp false) (hw0_supp false)]
        exact lt_of_le_of_ne (dot3_self_nonneg _) fun h0 =>
          hw0_0.ne' (congr_fun (dot3_self_eq_zero.mp h0.symm) 0)
      set r := Real.sqrt (gramForm complexX w0 w0)
      have hr : 0 < r := Real.sqrt_pos.mpr hgw_pos
      let z : VX → ℝ := (1 / r) • w0
      have hz_cell : ∀ b' : Bool, z ∈ Cell complexX (triFace i b') := fun b' => by
        refine ⟨fun q => mul_nonneg (by positivity) ?_, fun q hq =>
            by simp [z, hw0_supp b' q hq], ?_⟩
        · dsimp [w0]; split_ifs
          · dsimp [c₀]; nlinarith [hu.1 (i, false), hv.1 (i, false)]
          · dsimp [c₁]; nlinarith [hu.1 (i, true), hv.1 (i, true)]
          · exact le_rfl
        · change gramForm complexX z z = 1
          dsimp [z]; rw [gramForm_smul_left, gramForm_smul_right]
          field_simp [hr.ne']; exact (Real.sq_sqrt hgw_pos.le).symm
      have hcomb : b • blkMap i u + a • blkMap i v = r • blkMap i z := by
        rw [hcomb0]; ext k; simp [blkMap, z]; field_simp [hr.ne']
      have hpq : -1 < dot3 (blkMap i u) (blkMap i v) := by
        by_contra hle; push Not at hle
        have hcs := dot3_sq_le (blkMap i u) (blkMap i v)
        rw [blkMap_unit (Or.inl hu), blkMap_unit (Or.inr hv)] at hcs
        have heq : dot3 (blkMap i u) (blkMap i v) = -1 := by nlinarith
        have h0 : dot3 (blkMap i u + blkMap i v) (blkMap i u + blkMap i v) = 0 := by
          have : dot3 (blkMap i u + blkMap i v) (blkMap i u + blkMap i v) =
              dot3 (blkMap i u) (blkMap i u) + 2 * dot3 (blkMap i u) (blkMap i v) +
                dot3 (blkMap i v) (blkMap i v) := by simp [dot3]; ring
          rw [this, blkMap_unit (Or.inl hu), blkMap_unit (Or.inr hv), heq]; ring
        have := congr_fun (dot3_self_eq_zero.mp h0) 0
        simp only [Pi.add_apply, Pi.zero_apply] at this
        linarith [blkMap_zero_pos (Or.inl hu), blkMap_zero_pos (Or.inr hv)]
      have hadd := s2Dist_add_of_pos_comb (blkMap_unit (Or.inl hu)) (blkMap_unit (Or.inr hv))
        (blkMap_unit (Or.inl (hz_cell false))) hpq ha0 hb0 hr hcomb
      refine ⟨cellDist complexX u z + cellDist complexX z v,
        chainLengths_add (chainLengths_single (htf false) hu (hz_cell false))
          (chainLengths_single (htf true) (hz_cell true) hv), ?_⟩
      rw [cellDist_eq_arccos, cellDist_eq_arccos,
        ← dot3_blkMap_eq_gramForm i false hu.2.1 (hz_cell false).2.1,
        ← dot3_blkMap_eq_gramForm i true (hz_cell true).2.1 hv.2.1]
      exact hadd.le
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hsame false hx hy
  · exact hcross hx hy
  · obtain ⟨s, hs, hle⟩ := hcross hy hx
    exact ⟨s, chainLengths_symm_mem valid_X.2.2.2.2.1 hs,
      by rwa [s2Dist, dot3_symm] at hle⟩
  · exact hsame true hx hy

lemma continuous_blkMap (i : Fin 11) : Continuous (blkMap i) := by
  unfold blkMap
  exact (((((continuous_apply _).smul continuous_const).add
    ((continuous_apply _).smul continuous_const)).add
    ((continuous_apply _).smul continuous_const)).add
    ((continuous_apply _).smul continuous_const))

lemma no_single_block_geodesic (i : Fin 11) {L : ℝ} (hL : 0 < L) {γ : ℝ → VX → ℝ}
    (hγ : IsClosedGeodesic complexX L γ) (hall : ∀ t : ℝ, γ t ∈ ClosBlock i) : False := by
  let f : ℝ → ℝ := fun t => blkMap i (γ t) 0
  have hf_cont : Continuous f := (continuous_apply 0).comp ((continuous_blkMap i).comp hγ.1)
  have hf_per : ∀ n : ℤ, ∀ r : ℝ, f (r + n * L) = f r :=
    periodic_int fun r => by simp [f, hγ.2.2.1 r]
  obtain ⟨tm, _, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hL.le) hf_cont.continuousOn
  have hmin : ∀ t : ℝ, f tm ≤ f t := fun t => by
    set k : ℤ := ⌊t / L⌋
    have hk1 : (k : ℝ) * L ≤ t := by have := Int.floor_le (t / L); rwa [le_div_iff₀ hL] at this
    have hk2 : t < ((k : ℝ) + 1) * L := by
      have := Int.lt_floor_add_one (t / L); rwa [div_lt_iff₀ hL] at this
    rw [show t = (t - k * L) + k * L from by ring, hf_per k]
    exact hmin_Icc ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 tm
  set ε := min δ (Real.pi / 2) / 2
  have hε : 0 < ε := half_pos (lt_min hδ (by linarith [Real.pi_pos]))
  have hεδ : ε < δ := (half_lt_self (lt_min hδ (by linarith [Real.pi_pos]))).trans_le
    (min_le_left _ _)
  have hεp : 2 * ε ≤ Real.pi / 2 := by
    have : ε ≤ Real.pi / 2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hd1 : s2Dist (blkMap i (γ (tm - ε))) (blkMap i (γ tm)) = ε := by
    rw [← (sphDist_closBlock_eq i (hall _) (hall _)).2,
      (hloc (tm - ε) tm (by simp [abs_of_pos hε, hεδ]) (by simp [hδ])).2]
    simp [abs_of_pos hε]
  have hd2 : s2Dist (blkMap i (γ tm)) (blkMap i (γ (tm + ε))) = ε := by
    rw [← (sphDist_closBlock_eq i (hall _) (hall _)).2,
      (hloc tm (tm + ε) (by simp [hδ]) (by simp [abs_of_pos hε, hεδ])).2,
      show tm - (tm + ε) = -ε from by ring, abs_neg, abs_of_pos hε]
  have hd3 : s2Dist (blkMap i (γ (tm - ε))) (blkMap i (γ (tm + ε))) = 2 * ε := by
    rw [← (sphDist_closBlock_eq i (hall _) (hall _)).2,
      (hloc (tm - ε) (tm + ε) (by simp [abs_of_pos hε, hεδ]) (by simp [abs_of_pos hε, hεδ])).2,
      show (tm - ε) - (tm + ε) = -(2 * ε) from by ring, abs_neg, abs_of_pos (by linarith)]
  have hmid := congr_fun (s2_midpoint_eq (blkMap_unit (hall _)) (blkMap_unit (hall _))
    (blkMap_unit (hall _)) hε.le (by linarith [Real.pi_pos]) hd1 hd2 hd3) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmid
  have hcos_lt : Real.cos ε < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε.le, by linarith [Real.pi_pos]⟩ hε
  have hpos : 0 < f tm := blkMap_zero_pos (hall tm)
  nlinarith [hmin (tm - ε), hmin (tm + ε)]

lemma block_transit_exact (i : Fin 11) {L : ℝ} {γ : ℝ → VX → ℝ}
    (hγ : IsClosedGeodesic complexX L γ) {a b : ℝ} (hab : a < b)
    (hblk : ∀ t ∈ Set.Icc a b, γ t ∈ ClosBlock i) :
    s2Dist (blkMap i (γ a)) (blkMap i (γ b)) = b - a ∧ b - a < Real.pi := by
  let q : ℝ → Vec3 := fun t => blkMap i (γ t)
  have hq_unit : ∀ t ∈ Set.Icc a b, dot3 (q t) (q t) = 1 := fun t ht => blkMap_unit (hblk t ht)
  have hq_pos : ∀ t ∈ Set.Icc a b, 0 < q t 0 := fun t ht => blkMap_zero_pos (hblk t ht)
  let S : Set ℝ := {r ∈ Set.Ioc 0 (b - a) | ∀ s ∈ Set.Icc 0 r, s2Dist (q a) (q (a + s)) = s}
  obtain ⟨δ₀, hδ₀, hloc₀⟩ := hγ.2.2.2 a
  set r₀ := min δ₀ (b - a) / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hδ₀ (sub_pos.mpr hab))
  have hr₀S : r₀ ∈ S := by
    refine ⟨⟨hr₀, (half_lt_self (lt_min hδ₀ (sub_pos.mpr hab))).trans_le (min_le_right _ _) |>.le⟩,
      fun s ⟨hs0, hsr⟩ => ?_⟩
    have hsδ : s < δ₀ := hsr.trans_lt
      ((half_lt_self (lt_min hδ₀ (sub_pos.mpr hab))).trans_le (min_le_left _ _))
    have hsb : s ≤ b - a := hsr.trans
      ((half_lt_self (lt_min hδ₀ (sub_pos.mpr hab))).trans_le (min_le_right _ _)).le
    have h1 := (sphDist_closBlock_eq i (hblk a ⟨le_rfl, hab.le⟩)
      (hblk (a + s) ⟨by linarith, by linarith⟩)).2
    have h2 := (hloc₀ a (a + s) (by simp [hδ₀])
      (by rw [add_sub_cancel_left, abs_of_nonneg hs0]; exact hsδ)).2
    rw [← h1, h2, show a - (a + s) = -s from by ring, abs_neg, abs_of_nonneg hs0]
  have hbdd : BddAbove S := ⟨b - a, fun _ hr => hr.1.2⟩
  set rm := sSup S
  have hrm_pos : 0 < rm := lt_of_lt_of_le hr₀ (le_csSup hbdd hr₀S)
  have hrm_le : rm ≤ b - a := csSup_le ⟨r₀, hr₀S⟩ fun _ hr => hr.1.2
  have hrm_all : ∀ s ∈ Set.Icc 0 rm, s2Dist (q a) (q (a + s)) = s := by
    intro s hs
    by_cases hlt : s < rm
    · obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ hlt
      exact hrS.2 s ⟨hs.1, hsr.le⟩
    · have hseq : s = rm := le_antisymm hs.2 (not_lt.mp hlt)
      subst hseq
      have hcont : Continuous (fun u : ℝ => s2Dist (q a) (q (a + u))) :=
        Real.continuous_arccos.comp ((((continuous_const.mul ((continuous_apply 0).comp
          ((continuous_blkMap i).comp (hγ.1.comp (continuous_const.add continuous_id))))).add
          (continuous_const.mul ((continuous_apply 1).comp
          ((continuous_blkMap i).comp (hγ.1.comp (continuous_const.add continuous_id)))))).add
          (continuous_const.mul ((continuous_apply 2).comp
          ((continuous_blkMap i).comp (hγ.1.comp (continuous_const.add continuous_id)))))))
      have hlim : Filter.Tendsto (fun n : ℕ => rm - rm / (n + 2 : ℝ))
          Filter.atTop (nhds rm) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
      have heqn : ∀ n : ℕ, s2Dist (q a) (q (a + (rm - rm / (n + 2 : ℝ)))) =
          rm - rm / (n + 2 : ℝ) := fun n => by
        have hp : 0 < rm / (n + 2 : ℝ) := div_pos hrm_pos (by positivity)
        have hge : 0 ≤ rm - rm / (n + 2 : ℝ) := sub_nonneg.mpr
          (div_le_self hrm_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        obtain ⟨r, hrS, hr'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ (sub_lt_self rm hp)
        exact hrS.2 _ ⟨hge, hr'.le⟩
      have ht1 := hcont.continuousAt.tendsto.comp hlim
      have ht1' : Filter.Tendsto (fun n : ℕ => rm - rm / (n + 2 : ℝ)) Filter.atTop
          (nhds (s2Dist (q a) (q (a + rm)))) := ht1.congr fun n => heqn n
      exact tendsto_nhds_unique ht1' hlim
  have hrm_lt_pi : rm < Real.pi := by
    by_contra hge; push Not at hge
    have heq := hrm_all Real.pi ⟨Real.pi_pos.le, hge⟩
    have hc : dot3 (q a) (q (a + Real.pi)) = -1 := by
      have hcs := dot3_sq_le (q a) (q (a + Real.pi))
      rw [hq_unit a ⟨le_rfl, hab.le⟩, hq_unit (a + Real.pi) ⟨by linarith [Real.pi_pos],
          by linarith⟩] at hcs
      have : Real.cos (s2Dist (q a) (q (a + Real.pi))) = dot3 (q a) (q (a + Real.pi)) :=
        Real.cos_arccos (by nlinarith) (by nlinarith)
      rw [← this, heq, Real.cos_pi]
    have h0 : dot3 (q a + q (a + Real.pi)) (q a + q (a + Real.pi)) = 0 := by
      have : dot3 (q a + q (a + Real.pi)) (q a + q (a + Real.pi)) =
          dot3 (q a) (q a) + 2 * dot3 (q a) (q (a + Real.pi)) +
            dot3 (q (a + Real.pi)) (q (a + Real.pi)) := by simp [dot3]; ring
      rw [this, hq_unit a ⟨le_rfl, hab.le⟩,
        hq_unit (a + Real.pi) ⟨by linarith [Real.pi_pos], by linarith⟩, hc]; ring
    have := congr_fun (dot3_self_eq_zero.mp h0) 0
    simp only [Pi.add_apply, Pi.zero_apply] at this
    linarith [hq_pos a ⟨le_rfl, hab.le⟩, hq_pos (a + Real.pi) ⟨by linarith [Real.pi_pos],
        by linarith⟩]
  have hrm_eq : rm = b - a := by
    by_contra hne
    have hlt : rm < b - a := lt_of_le_of_ne hrm_le hne
    obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 (a + rm)
    set h₀ := min (min δ (Real.pi - rm)) (min rm (b - a - rm)) / 2
    have hh₀ : 0 < h₀ := half_pos (lt_min (lt_min hδ (by linarith)) (lt_min hrm_pos (by linarith)))
    have hm_pos : 0 < min (min δ (Real.pi - rm)) (min rm (b - a - rm)) :=
      lt_min (lt_min hδ (by linarith)) (lt_min hrm_pos (by linarith))
    have hbound : h₀ < min (min δ (Real.pi - rm)) (min rm (b - a - rm)) := half_lt_self hm_pos
    have hhδ : h₀ < δ := hbound.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hhpi : h₀ < Real.pi - rm := hbound.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hhrm : h₀ < rm := hbound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hhb : h₀ < b - a - rm := hbound.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hext : rm + h₀ ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, fun s ⟨hs0, hsr⟩ => ?_⟩
      by_cases hle : s ≤ rm
      · exact hrm_all s ⟨hs0, hle⟩
      · push Not at hle
        set u := s - rm
        have hu0 : 0 < u := by linarith
        have huh : u ≤ h₀ := by linarith
        have h1 : s2Dist (q (a + rm - u)) (q (a + rm)) = u := by
          rw [← (sphDist_closBlock_eq i (hblk _ ⟨by linarith, by linarith⟩)
            (hblk _ ⟨by linarith, by linarith⟩)).2,
            (hloc (a + rm - u) (a + rm) (by simp [abs_of_pos hu0]; linarith) (by simp [hδ])).2]
          simp [abs_of_pos hu0]
        have h2 : s2Dist (q (a + rm)) (q (a + rm + u)) = u := by
          rw [← (sphDist_closBlock_eq i (hblk _ ⟨by linarith, by linarith⟩)
            (hblk _ ⟨by linarith, by linarith⟩)).2,
            (hloc (a + rm) (a + rm + u) (by simp [hδ]) (by simp [abs_of_pos hu0]; linarith)).2,
            show (a + rm) - (a + rm + u) = -u from by ring, abs_neg, abs_of_pos hu0]
        have h3 : s2Dist (q (a + rm - u)) (q (a + rm + u)) = 2 * u := by
          rw [← (sphDist_closBlock_eq i (hblk _ ⟨by linarith, by linarith⟩)
            (hblk _ ⟨by linarith, by linarith⟩)).2,
            (hloc (a + rm - u) (a + rm + u) (by simp [abs_of_pos hu0]; linarith)
              (by simp [abs_of_pos hu0]; linarith)).2,
            show (a + rm - u) - (a + rm + u) = -(2 * u) from by ring, abs_neg,
            abs_of_pos (by linarith)]
        have hmid := congr_arg (dot3 (q a)) (s2_midpoint_eq
          (hq_unit _ ⟨by linarith, by linarith⟩) (hq_unit _ ⟨by linarith, by linarith⟩)
          (hq_unit _ ⟨by linarith, by linarith⟩) hu0.le (by linarith) h1 h2 h3)
        have hlin : dot3 (q a) (q (a + rm - u)) + dot3 (q a) (q (a + rm + u)) =
            2 * Real.cos u * dot3 (q a) (q (a + rm)) := by
          have hA : dot3 (q a) (q (a + rm - u) + q (a + rm + u)) =
              dot3 (q a) (q (a + rm - u)) + dot3 (q a) (q (a + rm + u)) := by simp [dot3]; ring
          have hB : dot3 (q a) ((2 * Real.cos u) • q (a + rm)) =
              2 * Real.cos u * dot3 (q a) (q (a + rm)) := by simp [dot3]; ring
          linarith
        have hcm : dot3 (q a) (q (a + rm)) = Real.cos rm := by
          have hcs := dot3_sq_le (q a) (q (a + rm))
          rw [hq_unit a ⟨le_rfl, hab.le⟩, hq_unit _ ⟨by linarith, by linarith⟩] at hcs
          have h1 : -1 ≤ dot3 (q a) (q (a + rm)) := by
            nlinarith [sq_nonneg (dot3 (q a) (q (a + rm)) + 1)]
          have h2 : dot3 (q a) (q (a + rm)) ≤ 1 := by
            nlinarith [sq_nonneg (dot3 (q a) (q (a + rm)) - 1)]
          conv_rhs => rw [← hrm_all rm ⟨hrm_pos.le, le_rfl⟩]
          exact (Real.cos_arccos h1 h2).symm
        have hcl : dot3 (q a) (q (a + rm - u)) = Real.cos (rm - u) := by
          have hcs := dot3_sq_le (q a) (q (a + rm - u))
          rw [hq_unit a ⟨le_rfl, hab.le⟩, hq_unit _ ⟨by linarith, by linarith⟩] at hcs
          have he := hrm_all (rm - u) ⟨by linarith, by linarith⟩
          rw [show a + (rm - u) = a + rm - u from by ring] at he
          rw [← he]; exact (Real.cos_arccos (by nlinarith) (by nlinarith)).symm
        have hcr : dot3 (q a) (q (a + rm + u)) = Real.cos (rm + u) := by
          rw [hcl, hcm] at hlin
          have : 2 * Real.cos u * Real.cos rm - Real.cos (rm - u) = Real.cos (rm + u) := by
            rw [Real.cos_sub rm u, Real.cos_add rm u]; ring
          linarith
        rw [show a + s = a + rm + u from by dsimp [u]; ring, s2Dist, hcr,
          Real.arccos_cos (by linarith) (by linarith)]
        dsimp [u]; ring
    linarith [le_csSup hbdd hext]
  exact ⟨by simpa [hrm_eq] using hrm_all (b - a) ⟨(sub_pos.mpr hab).le, hrm_eq.symm.le⟩,
    hrm_eq ▸ hrm_lt_pi⟩

lemma no_vtx_bounce_in_block (i : Fin 11) {u : VX} (hu : u ∈ blkVerts i) {L : ℝ}
    {γ : ℝ → VX → ℝ} (hγ : IsClosedGeodesic complexX L γ) {t η : ℝ} (hη : 0 < η)
    (htu : γ t = vtxPt u) (hblk : ∀ r ∈ Set.Icc (t - η) (t + η), γ r ∈ ClosBlock i) : False := by
  obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 t
  set ε := min (min δ η) (Real.pi / 2) / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min hδ hη) (by linarith [Real.pi_pos]))
  have hb : ε < min (min δ η) (Real.pi / 2) :=
    half_lt_self (lt_min (lt_min hδ hη) (by linarith [Real.pi_pos]))
  have hεδ : ε < δ := hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεη : ε < η := hb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεp : ε < Real.pi / 2 := hb.trans_le (min_le_right _ _)
  have h1 : s2Dist (blkMap i (γ (t - ε))) (blkMap i (vtxPt u)) = ε := by
    rw [← htu, ← (sphDist_closBlock_eq i (hblk _ ⟨by linarith, by linarith⟩)
      (hblk t ⟨by linarith, by linarith⟩)).2,
      (hloc (t - ε) t (by simp [abs_of_pos hε, hεδ]) (by simp [hδ])).2]
    simp [abs_of_pos hε]
  have h2 : s2Dist (blkMap i (vtxPt u)) (blkMap i (γ (t + ε))) = ε := by
    rw [← htu, ← (sphDist_closBlock_eq i (hblk t ⟨by linarith, by linarith⟩)
      (hblk _ ⟨by linarith, by linarith⟩)).2,
      (hloc t (t + ε) (by simp [hδ]) (by simp [abs_of_pos hε, hεδ])).2,
      show t - (t + ε) = -ε from by ring, abs_neg, abs_of_pos hε]
  have h3 : s2Dist (blkMap i (γ (t - ε))) (blkMap i (γ (t + ε))) = 2 * ε := by
    rw [← (sphDist_closBlock_eq i (hblk _ ⟨by linarith, by linarith⟩)
      (hblk _ ⟨by linarith, by linarith⟩)).2,
      (hloc (t - ε) (t + ε) (by simp [abs_of_pos hε, hεδ]) (by simp [abs_of_pos hε, hεδ])).2,
      show (t - ε) - (t + ε) = -(2 * ε) from by ring, abs_neg, abs_of_pos (by linarith)]
  set qm := blkMap i (γ (t - ε))
  set qp := blkMap i (γ (t + ε))
  set q0 := blkMap i (vtxPt u)
  have hmid := s2_midpoint_eq (blkMap_unit (hblk _ ⟨by linarith, by linarith⟩))
    (blkMap_unit (hblk _ ⟨by linarith, by linarith⟩))
    (blkMap_unit (htu ▸ hblk t ⟨by linarith, by linarith⟩))
    hε.le (by linarith) h1 h2 h3
  have hne_qm : qm ≠ q0 := fun he => by
    rw [he, s2Dist, blkMap_unit (htu ▸ hblk t ⟨by linarith, by linarith⟩), Real.arccos_one] at h1
    linarith
  -- Extreme-point linear functional separating q0 from the other 3 vertices of blkVerts i
  have hextr : ∃ w : Vec3, dot3 w q0 = 0 ∧
      ∀ x ∈ ClosBlock i, dot3 w (blkMap i x) ≤ 0 ∧
        (dot3 w (blkMap i x) = 0 → blkMap i x = q0) := by
    have hs18 : 0 < Real.sqrt (1 / 8) := Real.sqrt_pos.mpr (by norm_num)
    have hs78 : 0 < Real.sqrt (7 / 8) := Real.sqrt_pos.mpr (by norm_num)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hnn_x : ∀ x ∈ ClosBlock i,
        0 ≤ x (i, false) ∧ 0 ≤ x (i, true) ∧ 0 ≤ x (apx i false) ∧ 0 ≤ x (apx i true) :=
      fun x hx => by rcases hx with h | h <;> exact ⟨h.1 _, h.1 _, h.1 _, h.1 _⟩
    have hlin4 : ∀ (w : Vec3) (x : VX → ℝ), dot3 w (blkMap i x) =
        x (i, false) * dot3 w (pBase false) + x (i, true) * dot3 w (pBase true) +
        x (apx i false) * dot3 w (pApex false) + x (apx i true) * dot3 w (pApex true) :=
      fun _ _ => by simp [blkMap, dot3]; ring
    have hmk_eq : ∀ {x : VX → ℝ} {p : Vec3}, x ∈ ClosBlock i → dot3 p p = 1 →
        (∃ c : ℝ, 0 ≤ c ∧ blkMap i x = c • p) → blkMap i x = p := by
      intro x p hx hp ⟨c, hc, heq⟩
      have hu' := blkMap_unit hx
      rw [heq, show dot3 (c • p) (c • p) = c ^ 2 * dot3 p p from by simp [dot3]; ring,
        hp, mul_one] at hu'
      have hc1 : c = 1 := by nlinarith
      rw [heq, hc1, one_smul]
    have hzero3 : ∀ {a₁ a₂ a₃ d₁ d₂ d₃ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        d₁ < 0 → d₂ < 0 → d₃ < 0 → a₁ * d₁ + a₂ * d₂ + a₃ * d₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
      intro a₁ a₂ a₃ d₁ d₂ d₃ ha1 ha2 ha3 hd1 hd2 hd3 hs
      have p1 : a₁ * d₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha1 hd1.le
      have p2 : a₂ * d₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha2 hd2.le
      have p3 : a₃ * d₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3 hd3.le
      have z1 : a₁ * d₁ = 0 := le_antisymm p1 (by
        have : -(a₁ * d₁) = a₂ * d₂ + a₃ * d₃ := by linear_combination -hs
        exact neg_nonpos.mp (this ▸ add_nonpos p2 p3))
      have z2 : a₂ * d₂ = 0 := le_antisymm p2 (by
        have : -(a₂ * d₂) = a₁ * d₁ + a₃ * d₃ := by linear_combination -hs
        exact neg_nonpos.mp (this ▸ add_nonpos p1 p3))
      have z3 : a₃ * d₃ = 0 := le_antisymm p3 (by
        have : -(a₃ * d₃) = a₁ * d₁ + a₂ * d₂ := by linear_combination -hs
        exact neg_nonpos.mp (this ▸ add_nonpos p1 p2))
      exact ⟨(mul_eq_zero.mp z1).resolve_right hd1.ne,
             (mul_eq_zero.mp z2).resolve_right hd2.ne,
             (mul_eq_zero.mp z3).resolve_right hd3.ne⟩
    have hn1 : -Real.sqrt (7 / 8) * Real.sqrt (1 / 8) < 0 := by
      linarith [mul_pos hs78 hs18]
    have hn2 : -Real.sqrt (7 / 8) * (Real.sqrt 2 / 3) < 0 := by
      linarith [mul_pos hs78 (div_pos hs2 (by norm_num : (0 : ℝ) < 3))]
    have hn3 : -Real.sqrt 7 * Real.sqrt (1 / 8) < 0 := by linarith [mul_pos hs7 hs18]
    have hn4 : -Real.sqrt 7 * (Real.sqrt 2 / 3) < 0 := by
      linarith [mul_pos hs7 (div_pos hs2 (by norm_num : (0 : ℝ) < 3))]
    have hn5 : Real.sqrt 2 * (-Real.sqrt 7 / 3) < 0 := by
      have : Real.sqrt 2 * (-Real.sqrt 7 / 3) = -(Real.sqrt 2 * (Real.sqrt 7 / 3)) := by ring
      rw [this]; linarith [mul_pos hs2 (div_pos hs7 (by norm_num : (0 : ℝ) < 3))]
    have hcheck : ∀ (w : Vec3) (k : Fin 4),
        (k = 0 → q0 = pBase false ∧ dot3 w (pBase false) = 0 ∧ dot3 w (pBase true) < 0 ∧
          dot3 w (pApex false) < 0 ∧ dot3 w (pApex true) < 0) →
        (k = 1 → q0 = pBase true ∧ dot3 w (pBase false) < 0 ∧ dot3 w (pBase true) = 0 ∧
          dot3 w (pApex false) < 0 ∧ dot3 w (pApex true) < 0) →
        (k = 2 → q0 = pApex false ∧ dot3 w (pBase false) < 0 ∧ dot3 w (pBase true) < 0 ∧
          dot3 w (pApex false) = 0 ∧ dot3 w (pApex true) < 0) →
        (k = 3 → q0 = pApex true ∧ dot3 w (pBase false) < 0 ∧ dot3 w (pBase true) < 0 ∧
          dot3 w (pApex false) < 0 ∧ dot3 w (pApex true) = 0) →
        dot3 w q0 = 0 ∧ ∀ x ∈ ClosBlock i, dot3 w (blkMap i x) ≤ 0 ∧
          (dot3 w (blkMap i x) = 0 → blkMap i x = q0) := by
      intro w k h0 h1 h2 h3
      fin_cases k
      · obtain ⟨hq, e0, e1, e2, e3⟩ := h0 rfl
        refine ⟨hq ▸ e0, fun x hx => ?_⟩
        obtain ⟨c0, c1, c2, c3⟩ := hnn_x x hx
        rw [hlin4, e0, mul_zero, zero_add]
        refine ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos c1 e1.le,
          mul_nonpos_of_nonneg_of_nonpos c2 e2.le, mul_nonpos_of_nonneg_of_nonpos c3 e3.le],
          fun hz => ?_⟩
        obtain ⟨z1, z2, z3⟩ := hzero3 c1 c2 c3 e1 e2 e3 (by linarith)
        exact hq ▸ hmk_eq hx (by simp [dot3_pBase]) ⟨_, c0, by simp [blkMap, z1, z2, z3]⟩
      · obtain ⟨hq, e0, e1, e2, e3⟩ := h1 rfl
        refine ⟨hq ▸ e1, fun x hx => ?_⟩
        obtain ⟨c0, c1, c2, c3⟩ := hnn_x x hx
        rw [hlin4, e1, mul_zero, add_zero]
        refine ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos c0 e0.le,
          mul_nonpos_of_nonneg_of_nonpos c2 e2.le, mul_nonpos_of_nonneg_of_nonpos c3 e3.le],
          fun hz => ?_⟩
        obtain ⟨z0, z2, z3⟩ := hzero3 c0 c2 c3 e0 e2 e3 (by linarith)
        exact hq ▸ hmk_eq hx (by simp [dot3_pBase]) ⟨_, c1, by simp [blkMap, z0, z2, z3]⟩
      · obtain ⟨hq, e0, e1, e2, e3⟩ := h2 rfl
        refine ⟨hq ▸ e2, fun x hx => ?_⟩
        obtain ⟨c0, c1, c2, c3⟩ := hnn_x x hx
        rw [hlin4, e2, mul_zero, add_zero]
        refine ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos c0 e0.le,
          mul_nonpos_of_nonneg_of_nonpos c1 e1.le, mul_nonpos_of_nonneg_of_nonpos c3 e3.le],
          fun hz => ?_⟩
        obtain ⟨z0, z1, z3⟩ := hzero3 c0 c1 c3 e0 e1 e3 (by linarith)
        exact hq ▸ hmk_eq hx (by simp [dot3_pApex]) ⟨_, c2, by simp [blkMap, z0, z1, z3]⟩
      · obtain ⟨hq, e0, e1, e2, e3⟩ := h3 rfl
        refine ⟨hq ▸ e3, fun x hx => ?_⟩
        obtain ⟨c0, c1, c2, c3⟩ := hnn_x x hx
        rw [hlin4, e3, mul_zero, add_zero]
        refine ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos c0 e0.le,
          mul_nonpos_of_nonneg_of_nonpos c1 e1.le, mul_nonpos_of_nonneg_of_nonpos c2 e2.le],
          fun hz => ?_⟩
        obtain ⟨z0, z1, z2⟩ := hzero3 c0 c1 c2 e0 e1 e2 (by linarith)
        exact hq ▸ hmk_eq hx (by simp [dot3_pApex]) ⟨_, c3, by simp [blkMap, z0, z1, z2]⟩
    have hd_eval : ∀ (a b c : ℝ),
        dot3 ![a, b, c] (pBase false) = a * Real.sqrt (1 / 8) + b * Real.sqrt (7 / 8) ∧
        dot3 ![a, b, c] (pBase true) = a * Real.sqrt (1 / 8) - b * Real.sqrt (7 / 8) ∧
        dot3 ![a, b, c] (pApex false) = a * (Real.sqrt 2 / 3) + c * (Real.sqrt 7 / 3) ∧
        dot3 ![a, b, c] (pApex true) = a * (Real.sqrt 2 / 3) - c * (Real.sqrt 7 / 3) :=
      fun a b c => ⟨by simp [dot3, pBase], by simp [dot3, pBase]; ring,
        by simp [dot3, pApex], by simp [dot3, pApex]; ring⟩
    simp only [blkVerts, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · obtain ⟨e0, e1, e2, e3⟩ := hd_eval (-Real.sqrt (7 / 8)) (Real.sqrt (1 / 8)) 0
      exact ⟨_, hcheck _ 0 (fun _ => ⟨blkMap_vtx_base i false, by linarith, by linarith,
        by linarith,
            by linarith⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · obtain ⟨e0, e1, e2, e3⟩ := hd_eval (-Real.sqrt (7 / 8)) (-Real.sqrt (1 / 8)) 0
      exact ⟨_, hcheck _ 1 (by intro h; cases h) (fun _ => ⟨blkMap_vtx_base i true, by linarith,
        by linarith, by linarith, by linarith⟩) (by intro h; cases h) (by intro h; cases h)⟩
    · obtain ⟨e0, e1, e2, e3⟩ := hd_eval (-Real.sqrt 7) 0 (Real.sqrt 2)
      exact ⟨_, hcheck _ 2 (by intro h; cases h) (by intro h; cases h)
        (fun _ => ⟨blkMap_vtx_apx i false, by linarith, by linarith, by linarith, by linarith⟩)
        (by intro h; cases h)⟩
    · obtain ⟨e0, e1, e2, e3⟩ := hd_eval (-Real.sqrt 7) 0 (-Real.sqrt 2)
      exact ⟨_, hcheck _ 3 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (fun _ => ⟨blkMap_vtx_apx i true, by linarith, by linarith, by linarith, by linarith⟩)⟩
  obtain ⟨w, hw0, hw⟩ := hextr
  have hsum : dot3 w qm + dot3 w qp = 0 := by
    have h := congr_arg (dot3 w) hmid
    have hA : dot3 w (qm + qp) = dot3 w qm + dot3 w qp := by simp [dot3]; ring
    have hB : dot3 w ((2 * Real.cos ε) • q0) = 2 * Real.cos ε * dot3 w q0 := by simp [dot3]; ring
    rw [hA, hB, hw0, mul_zero] at h; exact h
  have hle_m := (hw (γ (t - ε)) (hblk (t - ε) ⟨by linarith, by linarith⟩)).1
  have hle_p := (hw (γ (t + ε)) (hblk (t + ε) ⟨by linarith, by linarith⟩)).1
  exact hne_qm ((hw (γ (t - ε)) (hblk (t - ε) ⟨by linarith, by linarith⟩)).2 (by linarith))

lemma isClosed_closBlock (i : Fin 11) : IsClosed (ClosBlock i) :=
  (isClosed_cell complexX _).union (isClosed_cell complexX _)

lemma open_interval_single_block {L : ℝ} {γ : ℝ → VX → ℝ} (hγ : IsClosedGeodesic complexX L γ)
    {S : Set ℝ} (hconn : IsPreconnected S) (hne : S.Nonempty)
    (hnovtx : ∀ t ∈ S, ∀ v : VX, γ t ≠ vtxPt v) :
    ∃ i : Fin 11, ∀ t ∈ S, γ t ∈ OpenBlock i := by
  have hcov_pt : ∀ t ∈ S, ∃ i : Fin 11, γ t ∈ OpenBlock i := fun t ht => by
    rcases hγ.2.1 t with ⟨σ, ⟨_, i, b, hsub⟩, hx⟩
    exact ⟨i, by
      cases b
      · exact Or.inl (cell_subset_of_subset complexX hsub hx)
      · exact Or.inr (cell_subset_of_subset complexX hsub hx), hnovtx t ht⟩
  have hopen_i : ∀ i : Fin 11, IsOpen {t : ℝ | γ t ∉ (⋃ v : VX, {vtxPt v}) ∧
      ∀ j : Fin 11, j ≠ i → γ t ∉ ClosBlock j} := fun i => by
    have h1 : IsClosed (⋃ v : VX, ({vtxPt v} : Set (VX → ℝ))) :=
      isClosed_iUnion_of_finite fun v => isClosed_singleton
    have h2 : IsClosed (⋃ j ∈ (Finset.univ.erase i : Finset (Fin 11)), ClosBlock j) :=
      (Finset.finite_toSet _).isClosed_biUnion fun j _ => isClosed_closBlock j
    have heq : {t : ℝ | γ t ∉ (⋃ v : VX, {vtxPt v}) ∧
        ∀ j : Fin 11, j ≠ i → γ t ∉ ClosBlock j} =
        γ ⁻¹' ((⋃ v : VX, {vtxPt v}) ∪
          ⋃ j ∈ (Finset.univ.erase i : Finset (Fin 11)), ClosBlock j)ᶜ := by
      ext t; simp [and_comm, eq_comm]
    rw [heq]; exact (h1.union h2).isOpen_compl.preimage hγ.1
  have hmem_open : ∀ t ∈ S, ∀ i : Fin 11, γ t ∈ OpenBlock i ↔
      t ∈ {r : ℝ | γ r ∉ (⋃ v : VX, {vtxPt v}) ∧ ∀ j : Fin 11, j ≠ i → γ r ∉ ClosBlock j} := by
    intro t ht i
    refine ⟨fun ⟨hc, hnv⟩ => ⟨fun hm => by
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hm; exact hnv v hv,
      fun j hji hcj => ?_⟩, fun ⟨_, hnj⟩ => ?_⟩
    · obtain ⟨u, _, _, heq⟩ := closBlock_inter_eq_vtx hji.symm hc hcj
      exact hnv u heq
    · obtain ⟨k, hkc⟩ := hcov_pt t ht
      by_cases hki : k = i
      · exact hki ▸ hkc
      · exact absurd hkc.1 (hnj k hki)
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := hcov_pt t₀ ht₀
  refine ⟨i₀, fun t ht => ?_⟩
  by_contra hnt
  let U₁ := {r : ℝ | γ r ∉ (⋃ v : VX, {vtxPt v}) ∧ ∀ j : Fin 11, j ≠ i₀ → γ r ∉ ClosBlock j}
  let U₂ := ⋃ i ∈ (Finset.univ.erase i₀ : Finset (Fin 11)),
    {r : ℝ | γ r ∉ (⋃ v : VX, {vtxPt v}) ∧ ∀ j : Fin 11, j ≠ i → γ r ∉ ClosBlock j}
  have hU₂ : IsOpen U₂ := isOpen_biUnion fun i _ => hopen_i i
  have hsub : S ⊆ U₁ ∪ U₂ := fun r hr => by
    obtain ⟨k, hk⟩ := hcov_pt r hr
    by_cases hki : k = i₀
    · exact Or.inl ((hmem_open r hr i₀).mp (hki ▸ hk))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
        ((hmem_open r hr k).mp hk))
  obtain ⟨r, hrS, hr1, hr2⟩ := hconn U₁ U₂ (hopen_i i₀) hU₂ hsub
    ⟨t₀, ht₀, (hmem_open t₀ ht₀ i₀).mp hi₀⟩
    ⟨t, ht, (hsub ht).resolve_left fun h => hnt ((hmem_open t ht i₀).mpr h)⟩
  simp only [U₂, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hr2
  obtain ⟨k, hki, hrk⟩ := hr2
  exact hrk.2 i₀ hki.symm ((hmem_open r hrS i₀).mpr hr1).1

lemma vtx_times_separated {L : ℝ} {γ : ℝ → VX → ℝ} (hγ : IsClosedGeodesic complexX L γ)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) {u v : VX} (h1 : γ t₁ = vtxPt u) (h2 : γ t₂ = vtxPt v) :
    alphaX ≤ t₂ - t₁ := by
  by_contra hsmall; push Not at hsmall
  have hdiff_vtx : ∀ {a b : ℝ} {w₁ w₂ : VX}, a ≤ b → b - a < alphaX →
      γ a = vtxPt w₁ → γ b = vtxPt w₂ → w₁ = w₂ := by
    intro a b w₁ w₂ hab hba ha hb
    by_contra hne
    have ⟨⟨s, hs⟩, hle⟩ := geodesic_dist_le hγ hab
    have hge : alphaX ≤ sphDist complexX (γ a) (γ b) := le_csInf ⟨s, hs⟩ fun r hr => by
      rcases hr with ⟨m, p, hp0, hpl, hc, rfl⟩
      exact chain_vtx_ge_alpha m p w₁ w₂ (hp0.trans ha) (hpl.trans hb) hne hc
    linarith
  have huv : u = v := hdiff_vtx hlt.le hsmall h1 h2
  subst huv
  -- Check if there is any interior point not equal to vtxPt u
  have hnovtx : ∀ t ∈ Set.Ioo t₁ t₂, ∀ w : VX, γ t ≠ vtxPt w := by
    by_contra hex; push Not at hex
    -- Actually, if all t ∈ (t₁, t₂) satisfy γ t = vtxPt u, contradiction with local isometry;
    -- otherwise a nonempty connected component of {t ∈ (t₁, t₂) | γ t ≠ vtxPt u} has both
    -- endpoints at vtxPt u!
    have hnotall : ∃ s ∈ Set.Ioo t₁ t₂, γ s ≠ vtxPt u := by
      obtain ⟨δ, hδ, hloc⟩ := hγ.2.2.2 t₁
      set s := t₁ + min δ (t₂ - t₁) / 2
      have hsp1 : 0 < min δ (t₂ - t₁) / 2 := half_pos (lt_min hδ (sub_pos.mpr hlt))
      have hsp2 : min δ (t₂ - t₁) / 2 < t₂ - t₁ :=
        (half_lt_self (lt_min hδ (sub_pos.mpr hlt))).trans_le (min_le_right _ _)
      refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, fun heq => ?_⟩
      have hd := (hloc t₁ s (by simp [hδ]) (by
        dsimp [s]; rw [add_sub_cancel_left, abs_of_pos (half_pos (lt_min hδ (sub_pos.mpr hlt)))]
        exact (half_lt_self (lt_min hδ (sub_pos.mpr hlt))).trans_le (min_le_left _ _))).2
      rw [h1, heq] at hd
      have h0d : sphDist complexX (vtxPt u) (vtxPt u) = 0 :=
        le_antisymm (csInf_le (bddBelow_chainLengths _ _ _) (chainLengths_refl _ _))
          (le_csInf ⟨0, chainLengths_refl _ _⟩ fun _ => chainLengths_nonneg)
      have hsp : 0 < s - t₁ := by dsimp [s]; rw [add_sub_cancel_left]; exact hsp1
      rw [h0d, show t₁ - s = -(s - t₁) from by ring, abs_neg, abs_of_pos hsp] at hd
      linarith
    obtain ⟨s₀, hs₀, hs₀_ne⟩ := hnotall
    have hnovtx_all : ∀ t ∈ Set.Icc t₁ t₂, ∀ w : VX, γ t = vtxPt w → w = u := fun t ht w hw =>
      (hdiff_vtx ht.1 (by linarith [ht.2]) h1 hw).symm
    let A := {t ∈ Set.Icc t₁ s₀ | γ t = vtxPt u}
    let B := {t ∈ Set.Icc s₀ t₂ | γ t = vtxPt u}
    set a := sSup A
    set b := sInf B
    have haA : a ∈ A :=
      ⟨(isClosed_Icc.inter (isClosed_eq hγ.1 continuous_const)).csSup_mem
        ⟨t₁, ⟨le_rfl, hs₀.1.le⟩, h1⟩ ⟨s₀, fun _ h => h.1.2⟩ |>.1,
       (isClosed_Icc.inter (isClosed_eq hγ.1 continuous_const)).csSup_mem
        ⟨t₁, ⟨le_rfl, hs₀.1.le⟩, h1⟩ ⟨s₀, fun _ h => h.1.2⟩ |>.2⟩
    have hbB : b ∈ B :=
      (isClosed_Icc.inter (isClosed_eq hγ.1 continuous_const)).csInf_mem
        ⟨t₂, ⟨hs₀.2.le, le_rfl⟩, h2⟩ ⟨s₀, fun _ h => h.1.1⟩
    have has : a < s₀ := lt_of_le_of_ne haA.1.2 fun he => hs₀_ne (he ▸ haA.2)
    have hsb : s₀ < b := lt_of_le_of_ne hbB.1.1 fun he => hs₀_ne (he ▸ hbB.2)
    have hopen_ab : ∀ t ∈ Set.Ioo a b, ∀ w : VX, γ t ≠ vtxPt w := fun t ht w hw => by
      have hwu := hnovtx_all t ⟨by linarith [haA.1.1, ht.1], by linarith [hbB.1.2, ht.2]⟩ w hw
      subst hwu
      by_cases hts : t ≤ s₀
      · have hmA : t ∈ A := ⟨⟨by linarith [haA.1.1, ht.1], hts⟩, hw⟩
        exact not_lt_of_ge (le_csSup ⟨s₀, fun _ h => h.1.2⟩ hmA) ht.1
      · have hmB : t ∈ B := ⟨⟨by linarith, by linarith [hbB.1.2, ht.2]⟩, hw⟩
        exact not_lt_of_ge (csInf_le ⟨s₀, fun _ h => h.1.1⟩ hmB) ht.2
    obtain ⟨i, hi⟩ := open_interval_single_block hγ isPreconnected_Ioo ⟨s₀, has, hsb⟩ hopen_ab
    have hclos : ∀ t ∈ Set.Icc a b, γ t ∈ ClosBlock i := fun t ht => by
      by_cases hta : t = a
      · subst hta
        exact (isClosed_closBlock i).mem_of_tendsto
          (hγ.1.continuousAt.tendsto.comp
            (show Filter.Tendsto (fun n : ℕ =>
                a + (b - a) / (n + 2 : ℝ)) Filter.atTop (nhds a) from by
              simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))))
          (Filter.Eventually.of_forall fun n => (hi _ ⟨by
            have : 0 < (b - a) / (n + 2 : ℝ) := div_pos (by linarith) (by positivity); linarith, by
            have : (b - a) / (n + 2 : ℝ) < b - a :=
              div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith⟩).1)
      · by_cases htb : t = b
        · subst htb
          exact (isClosed_closBlock i).mem_of_tendsto
            (hγ.1.continuousAt.tendsto.comp
              (show Filter.Tendsto (fun n : ℕ =>
                  b - (b - a) / (n + 2 : ℝ)) Filter.atTop (nhds b) from by
                simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))))
            (Filter.Eventually.of_forall fun n => (hi _ ⟨by
              have : (b - a) / (n + 2 : ℝ) < b - a :=
                div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith, by
              have : 0 < (b - a) / (n + 2 : ℝ) :=
                  div_pos (by linarith) (by positivity); linarith⟩).1)
        · exact (hi t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩).1
    have ⟨hd, _⟩ := block_transit_exact i hγ (has.trans hsb) hclos
    rw [haA.2, hbB.2, s2Dist, blkMap_unit (haA.2 ▸ hclos a ⟨le_rfl, (has.trans hsb).le⟩),
      Real.arccos_one] at hd
    linarith
  obtain ⟨i, hi⟩ := open_interval_single_block hγ isPreconnected_Ioo
    ⟨(t₁ + t₂) / 2, by linarith, by linarith⟩ hnovtx
  have hclos : ∀ t ∈ Set.Icc t₁ t₂, γ t ∈ ClosBlock i := fun t ht => by
    have hcl_set : IsClosed (γ ⁻¹' ClosBlock i) := (isClosed_closBlock i).preimage hγ.1
    have hsub : Set.Ioo t₁ t₂ ⊆ γ ⁻¹' ClosBlock i := fun r hr => (hi r hr).1
    exact (closure_minimal hsub hcl_set) (by rwa [closure_Ioo hlt.ne])
  have ⟨hd, _⟩ := block_transit_exact i hγ hlt hclos
  rw [h1, h2, s2Dist, blkMap_unit (h1 ▸ hclos t₁ ⟨le_rfl, hlt.le⟩), Real.arccos_one] at hd
  linarith

lemma hasSystoleGtTwoPi_X : HasSystoleGtTwoPi complexX := by
  intro L γ hL hγ
  -- Step 1: γ visits at least one vertex (otherwise it stays in a single OpenBlock i)
  obtain ⟨t₀, v₀, ht₀⟩ : ∃ (t₀ : ℝ) (v₀ : VX), γ t₀ = vtxPt v₀ := by
    by_contra hno; push Not at hno
    obtain ⟨i, hi⟩ := open_interval_single_block hγ isPreconnected_univ ⟨0, trivial⟩
      (fun t _ v => hno t v)
    exact no_single_block_geodesic i hL hγ (fun t => (hi t trivial).1)
  -- Step 2: Every vertex visit after t is separated by ≥ alphaX, so build finite chain t₀ < ... <
  -- t_r = t₀ + L
  let isVtx : (VX → ℝ) → Prop := fun x => ∃ v : VX, x = vtxPt v
  have hclosed_vtx : IsClosed {t : ℝ | isVtx (γ t)} := by
    have : {t : ℝ | isVtx (γ t)} = ⋃ v : VX, {t : ℝ | γ t = vtxPt v} := by ext t; simp [isVtx]
    rw [this]; exact isClosed_iUnion_of_finite fun v => isClosed_eq hγ.1 continuous_const
  have hnext : ∀ t : ℝ, t < t₀ + L → isVtx (γ t) →
      ∃ t' : ℝ, t < t' ∧ t' ≤ t₀ + L ∧ isVtx (γ t') ∧
        ∀ s ∈ Set.Ioo t t', ¬ isVtx (γ s) := by
    intro t ht hv
    let B := {s ∈ Set.Icc (t + alphaX) (t₀ + L) | isVtx (γ s)}
    have hneB : B.Nonempty := ⟨t₀ + L, ⟨by
      obtain ⟨u, hu⟩ := hv
      have := vtx_times_separated hγ ht hu ((hγ.2.2.1 t₀).trans ht₀); linarith, le_rfl⟩,
      v₀, (hγ.2.2.1 t₀).trans ht₀⟩
    set t' := sInf B
    have ht'B : t' ∈ B := (isClosed_Icc.inter hclosed_vtx).csInf_mem hneB
      ⟨t + alphaX, fun _ h => h.1.1⟩
    refine ⟨t', by linarith [ht'B.1.1, alphaX_bounds.1], ht'B.1.2, ht'B.2, fun s hs hsv => ?_⟩
    obtain ⟨u, hu⟩ := hv; obtain ⟨w, hw⟩ := hsv
    have hge := vtx_times_separated hγ hs.1 hu hw
    have hsB : s ∈ B := ⟨⟨by linarith, by linarith [ht'B.1.2, hs.2]⟩, ⟨w, hw⟩⟩
    exact not_lt_of_ge (csInf_le ⟨t + alphaX, fun _ h => h.1.1⟩ hsB) hs.2
  -- Build bounded-length step sequence reaching t₀ + L in r ≤ ⌊L / alphaX⌋₊ + 1 steps
  obtain ⟨r, hr_pos, ts, hts0, htsl, hmono, hvtx, hopen⟩ :
      ∃ (r : ℕ), 0 < r ∧ ∃ ts : ℕ → ℝ,
        ts 0 = t₀ ∧ ts r = t₀ + L ∧
        (∀ m < r, ts m < ts (m + 1)) ∧
        (∀ m ≤ r, isVtx (γ (ts m))) ∧
        (∀ m < r, ∀ s ∈ Set.Ioo (ts m) (ts (m + 1)), ¬ isVtx (γ s)) := by
    let step : ℝ → ℝ := fun t =>
      if h : t < t₀ + L ∧ isVtx (γ t) then (hnext t h.1 h.2).choose else t₀ + L
    let ts : ℕ → ℝ := fun m => step^[m] t₀
    have hts_inv : ∀ m : ℕ, ts m ≤ t₀ + L ∧ isVtx (γ (ts m)) ∧
        (ts m < t₀ + L → (m : ℝ) * alphaX ≤ ts m - t₀) := by
      intro m; induction m with
      | zero => simp [ts, hL.le, show isVtx (γ t₀) from ⟨v₀, ht₀⟩]
      | succ m ih =>
        have hsucc : ts (m + 1) = step (ts m) := Function.iterate_succ_apply' step m t₀
        rw [hsucc]
        by_cases hlt : ts m < t₀ + L
        · have cond : ts m < t₀ + L ∧ isVtx (γ (ts m)) := ⟨hlt, ih.2.1⟩
          have hsp := (hnext (ts m) hlt ih.2.1).choose_spec
          have heq : step (ts m) = (hnext (ts m) hlt ih.2.1).choose := dif_pos cond
          rw [heq]
          refine ⟨hsp.2.1, hsp.2.2.1, fun hlt' => ?_⟩
          obtain ⟨u1, hu1⟩ := ih.2.1; obtain ⟨u2, hu2⟩ := hsp.2.2.1
          have hsep := vtx_times_separated hγ hsp.1 hu1 hu2
          have hprev := ih.2.2 hlt
          push_cast; linarith
        · have hmeq : ts m = t₀ + L := le_antisymm ih.1 (not_lt.mp hlt)
          have : step (ts m) = t₀ + L := dif_neg fun h => hlt h.1
          rw [this]; exact ⟨le_rfl, ⟨v₀, (hγ.2.2.1 t₀).trans ht₀⟩, fun h => absurd h (lt_irrefl _)⟩
    have hex_r : ∃ r : ℕ, ts r = t₀ + L := by
      set M : ℕ := ⌊L / alphaX⌋₊ + 1
      refine ⟨M, le_antisymm (hts_inv M).1 ?_⟩
      by_contra hlt; push Not at hlt
      have hge := (hts_inv M).2.2 hlt
      have hgt : L < (M : ℝ) * alphaX := by
        dsimp [M]; push_cast
        have := Nat.lt_floor_add_one (L / alphaX)
        rwa [div_lt_iff₀ alphaX_bounds.1] at this
      linarith
    let r := Nat.find hex_r
    have hr_eq : ts r = t₀ + L := Nat.find_spec hex_r
    have hr_pos : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega
      simp [hr0, ts] at hr_eq; linarith
    have hlt_r : ∀ m < r, ts m < t₀ + L := fun m hm =>
      lt_of_le_of_ne (hts_inv m).1 (Nat.find_min hex_r hm)
    refine ⟨r, hr_pos, ts, rfl, hr_eq, fun m hm => ?_, fun m _ => (hts_inv m).2.1, fun m hm => ?_⟩
    · have cond : ts m < t₀ + L ∧ isVtx (γ (ts m)) := ⟨hlt_r m hm, (hts_inv m).2.1⟩
      rw [show ts (m + 1) = step (ts m) from Function.iterate_succ_apply' step m t₀]
      dsimp only [step]; rw [dif_pos cond]
      exact (hnext (ts m) cond.1 cond.2).choose_spec.1
    · have cond : ts m < t₀ + L ∧ isVtx (γ (ts m)) := ⟨hlt_r m hm, (hts_inv m).2.1⟩
      rw [show ts (m + 1) = step (ts m) from Function.iterate_succ_apply' step m t₀]
      dsimp only [step]; rw [dif_pos cond]
      exact (hnext (ts m) cond.1 cond.2).choose_spec.2.2.2
  -- Extract vertices vs m and blocks blks m for m < r
  have hseg : ∀ m : Fin r, ∃ i : Fin 11,
      ∀ s ∈ Set.Icc (ts m.1) (ts (m.1 + 1)), γ s ∈ ClosBlock i := fun m => by
    have hlt := hmono m.1 m.2
    obtain ⟨i, hi⟩ := open_interval_single_block hγ isPreconnected_Ioo
      ⟨(ts m.1 + ts (m.1 + 1)) / 2, by linarith, by linarith⟩
      (fun s hs v hv => hopen m.1 m.2 s hs ⟨v, hv⟩)
    refine ⟨i, fun s hs => ?_⟩
    exact (closure_minimal (fun u hu => (hi u hu).1)
      ((isClosed_closBlock i).preimage hγ.1)) (by rwa [closure_Ioo hlt.ne])
  let blks : Fin r → Fin 11 := fun m => (hseg m).choose
  have hblks : ∀ (m : Fin r), ∀ s ∈ Set.Icc (ts m.1) (ts (m.1 + 1)), γ s ∈ ClosBlock (blks m) :=
    fun m => (hseg m).choose_spec
  let vs : ℕ → VX := fun m => if hm : m ≤ r then (hvtx m hm).choose else v₀
  have hvs : ∀ m ≤ r, γ (ts m) = vtxPt (vs m) := fun m hm => by
    simp only [vs, hm, ↓reduceDIte]; exact (hvtx m hm).choose_spec
  have hvs_periodic : vs r = vs 0 :=
    vtxPt_inj ((hvs r le_rfl).symm.trans ((htsl ▸ hγ.2.2.1 t₀).trans (hts0 ▸ hvs 0 (Nat.zero_le
        r))))
  have hvs_mem : ∀ m : Fin r, vs m.1 ∈ blkVerts (blks m) ∧ vs (m.1 + 1) ∈ blkVerts (blks m) := by
    intro m
    have hlt := hmono m.1 m.2
    have hmem : ∀ {w : VX} {s : ℝ}, s ∈ Set.Icc (ts m.1) (ts (m.1 + 1)) → γ s = vtxPt w →
        w ∈ blkVerts (blks m) := by
      intro w s hs hw
      by_contra hn
      have : γ s w = 0 := by
        rcases hblks m s hs with hc | hc <;>
          exact hc.2.1 w (fun ht => hn (triFace_subset_blkVerts (blks m) _ ht))
      rw [hw, vtxPt_apply_self] at this; norm_num at this
    exact ⟨hmem ⟨le_rfl, hlt.le⟩ (hvs m.1 m.2.le),
      hmem ⟨hlt.le, le_rfl⟩ (hvs (m.1 + 1) (Nat.succ_le_of_lt m.2))⟩
  have hseg_len : ∀ m : Fin r,
      ts (m.1 + 1) - ts m.1 =
        s2Dist (blkMap (blks m) (vtxPt (vs m.1))) (blkMap (blks m) (vtxPt (vs (m.1 + 1)))) ∧
      vs m.1 ≠ vs (m.1 + 1) := fun m => by
    have hlt := hmono m.1 m.2
    have ⟨hd, _⟩ := block_transit_exact (blks m) hγ hlt (hblks m)
    rw [hvs m.1 m.2.le, hvs (m.1 + 1) (Nat.succ_le_of_lt m.2)] at hd
    refine ⟨hd.symm, fun he => ?_⟩
    rw [he, s2Dist, blkMap_unit (hvs (m.1 + 1) (Nat.succ_le_of_lt m.2) ▸
      hblks m (ts (m.1 + 1)) ⟨hlt.le, le_rfl⟩), Real.arccos_one] at hd
    linarith
  have hsum_L : L = ∑ m : Fin r, (ts (m.1 + 1) - ts m.1) := by
    have htel : ∀ k : ℕ, ∑ m : Fin k, (ts (m.1 + 1) - ts m.1) = ts k - ts 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Fin.sum_univ_castSucc]; simp [ih]
    rw [htel r, htsl, hts0]; ring
  -- Case r ≥ 5: L ≥ 5 * alphaX > 2π
  by_cases hr5 : 5 ≤ r
  · have hge : (r : ℝ) * alphaX ≤ L := by
      rw [hsum_L]
      have : ∀ m : Fin r, alphaX ≤ ts (m.1 + 1) - ts m.1 := fun m => by
        rw [(hseg_len m).1]
        exact (s2Dist_blkVerts_bounds (blks m) (hvs_mem m).1 (hvs_mem m).2 (hseg_len m).2).1
      calc (r : ℝ) * alphaX = ∑ _ : Fin r, alphaX := by simp
        _ ≤ ∑ m : Fin r, (ts (m.1 + 1) - ts m.1) := Finset.sum_le_sum fun m _ => this m
    have hr5' : (5 : ℝ) ≤ r := by exact_mod_cast hr5
    nlinarith [alphaX_gt, alphaX_bounds.1, Real.pi_pos]
  · -- Case 1 ≤ r ≤ 4: consecutive blocks are distinct and follow steps in {±1, ±3} mod 11
    let nxt : Fin r → Fin r := fun m => ⟨(m.1 + 1) % r, Nat.mod_lt _ hr_pos⟩
    have hblks_ne : ∀ m : Fin r, blks (nxt m) ≠ blks m := by
      intro m heq
      set i := blks m
      by_cases hlast : m.1 + 1 < r
      · have hnxt : nxt m = ⟨m.1 + 1, hlast⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
        rw [hnxt] at heq
        set η := min (ts (m.1 + 1) - ts m.1) (ts (m.1 + 2) - ts (m.1 + 1))
        have hη : 0 < η := lt_min (sub_pos.mpr (hmono m.1 m.2)) (sub_pos.mpr (hmono _ hlast))
        have hmin1 : η ≤ ts (m.1 + 1) - ts m.1 := min_le_left _ _
        have hmin2 : η ≤ ts (m.1 + 2) - ts (m.1 + 1) := min_le_right _ _
        exact no_vtx_bounce_in_block i (hvs_mem m).2 hγ hη
          (hvs (m.1 + 1) (Nat.succ_le_of_lt m.2)) fun s hs => by
            by_cases hle : s ≤ ts (m.1 + 1)
            · exact hblks m s ⟨by linarith [hs.1], hle⟩
            · exact heq ▸ hblks ⟨m.1 + 1, hlast⟩ s ⟨by linarith, by linarith [hs.2]⟩
      · have hmr : m.1 + 1 = r := by omega
        have hnxt : nxt m = ⟨0, hr_pos⟩ := Fin.ext (by simp [nxt, hmr])
        rw [hnxt] at heq
        set η := min (ts r - ts m.1) (ts 1 - ts 0)
        have hη : 0 < η := lt_min (sub_pos.mpr (by have := hmono m.1 m.2; rwa [hmr] at this))
          (sub_pos.mpr (hmono 0 hr_pos))
        have hmin1 : η ≤ ts r - ts m.1 := min_le_left _ _
        have hmin2 : η ≤ ts 1 - ts 0 := min_le_right _ _
        exact no_vtx_bounce_in_block i (hmr ▸ (hvs_mem m).2) hγ hη (hvs r le_rfl) fun s hs => by
          by_cases hle : s ≤ ts r
          · exact hblks m s ⟨by linarith [hs.1], by rwa [hmr]⟩
          · have : γ s = γ (s - L) := by
              conv_lhs => rw [show s = (s - L) + L from by ring]; exact hγ.2.2.1 _
            rw [this]
            exact heq ▸ hblks ⟨0, hr_pos⟩ (s - L)
              ⟨by linarith [htsl, hts0], by linarith [hs.2, htsl, hts0]⟩
    -- Classify each transition blks m → blks (nxt m) through shared vertex vs (m.1 + 1)
    have hvs_nxt : ∀ m : Fin r, vs (m.1 + 1) = vs (nxt m).1 := fun m => by
      by_cases hlt : m.1 + 1 < r
      · simp [nxt, Nat.mod_eq_of_lt hlt]
      · have hmr : m.1 + 1 = r := by omega
        simp [nxt, hmr, hvs_periodic]
    have hstep_z : ∀ m : Fin r, ∃ z : ℤ,
        (z = 1 ∨ z = 3 ∨ z = -1 ∨ z = -3) ∧
        blks (nxt m) = blks m + z • (1 : Fin 11) ∧
        (0 < z ↔ (vs (m.1 + 1)).1 ≠ blks m) ∧
        (0 < z ↔ (vs (nxt m).1).1 = blks (nxt m)) := by
      intro m
      set i := blks m
      set j := blks (nxt m)
      set w := vs (m.1 + 1)
      have hwi : w ∈ blkVerts i := (hvs_mem m).2
      have hwj : w ∈ blkVerts j := by dsimp [w]; rw [hvs_nxt m]; exact (hvs_mem (nxt m)).1
      have hij : i ≠ j := (hblks_ne m).symm
      have hw_eq : w = vs (nxt m).1 := hvs_nxt m
      have hsh := fin11_shift_ne i
      simp only [blkVerts, apx, Finset.mem_insert, Finset.mem_singleton] at hwi hwj
      rcases hwi with hw1 | hw1 | hw1 | hw1 <;> rcases hwj with hw2 | hw2 | hw2 | hw2
      all_goals
        have heq := hw1.symm.trans hw2
        simp only [Prod.mk.injEq, reduceCtorEq, and_false, and_true] at heq
      · exact absurd heq hij
      · have hj : j = i - 1 := by rw [heq]; abel
        refine ⟨-1, by simp, by simp [hj, sub_eq_add_neg], ?_, ?_⟩
        · simp [hw1]
        · rw [← hw_eq, hw1, hj]; simp [hsh.2.2.2.2.2.2.2.1.symm]
      · exact absurd heq hij
      · have hj : j = i - 3 := by rw [heq]; abel
        refine ⟨-3, by simp, by rw [hj]; ext; simp [sub_eq_add_neg]; rfl, ?_, ?_⟩
        · simp [hw1]
        · rw [← hw_eq, hw1, hj]; simp [hsh.2.2.2.2.2.2.2.2.1.symm]
      · refine ⟨1, by simp, by simp [heq.symm], ?_, ?_⟩
        · simp [hw1, hsh.1]
        · rw [← hw_eq, hw1, ← heq]; simp
      · exact absurd (add_right_cancel heq) hij
      · refine ⟨3, by simp, by rw [← heq]; congr 1, ?_, ?_⟩
        · simp [hw1, hsh.2.1]
        · rw [← hw_eq, hw1, ← heq]; simp
      · exact absurd (add_right_cancel heq) hij
    let zs : Fin r → ℤ := fun m => (hstep_z m).choose
    have hzs_val : ∀ m : Fin r, zs m = 1 ∨ zs m = 3 ∨ zs m = -1 ∨ zs m = -3 :=
      fun m => (hstep_z m).choose_spec.1
    have hzs_sum_mod : (∑ m : Fin r, zs m) • (1 : Fin 11) = 0 := by
      have hsz : (∑ m : Fin r, zs m) • (1 : Fin 11) = ∑ m : Fin r, zs m • (1 : Fin 11) :=
        Finset.sum_smul
      rw [hsz]
      have : ∀ m : Fin r, zs m • (1 : Fin 11) = blks (nxt m) - blks m := fun m => by
        rw [(hstep_z m).choose_spec.2.1]; abel
      simp_rw [this, Finset.sum_sub_distrib]
      have hperm : ∑ m : Fin r, blks (nxt m) = ∑ m : Fin r, blks m := by
        let e : Fin r ≃ Fin r :=
          { toFun := nxt
            invFun := fun m => ⟨(m.1 + r - 1) % r, Nat.mod_lt _ hr_pos⟩
            left_inv := fun m => Fin.ext <| by
              dsimp [nxt]
              by_cases h : m.1 + 1 < r
              · rw [Nat.mod_eq_of_lt h, show m.1 + 1 + r - 1 = m.1 + r from by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
              · have hmr : m.1 + 1 = r := by omega
                rw [hmr, Nat.mod_self, zero_add, show r - 1 = m.1 from by omega,
                  Nat.mod_eq_of_lt m.2]
            right_inv := fun m => Fin.ext <| by
              dsimp [nxt]
              by_cases h : m.1 = 0
              · rw [h, zero_add, Nat.mod_eq_of_lt (show r - 1 < r by omega),
                  show r - 1 + 1 = r from by omega, Nat.mod_self]
              · rw [show m.1 + r - 1 = (m.1 - 1) + r from by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m.1 - 1 < r by omega),
                      show m.1 - 1 + 1 = m.1 from by omega,
                  Nat.mod_eq_of_lt m.2] }
        exact Equiv.sum_comp e blks
      rw [hperm, sub_self]
    have hdiv11 : (11 : ℤ) ∣ ∑ m : Fin r, zs m := by
      set S : ℤ := ∑ m : Fin r, zs m
      have h11 : (11 : ℤ) • (1 : Fin 11) = 0 := rfl
      have hrem : (S % 11).toNat • (1 : Fin 11) = 0 := by
        have hnn : 0 ≤ S % 11 := Int.emod_nonneg S (by norm_num)
        have heq : S = (S / 11) * 11 + ((S % 11).toNat : ℤ) := by omega
        have hm := hzs_sum_mod
        change S • (1 : Fin 11) = 0 at hm
        rw [heq, add_zsmul, mul_zsmul, h11, smul_zero, zero_add, natCast_zsmul] at hm
        exact hm
      have hlt11 : (S % 11).toNat < 11 := by
        have := Int.emod_lt_of_pos S (by norm_num : (0 : ℤ) < 11)
        have := Int.emod_nonneg S (by norm_num : (11 : ℤ) ≠ 0)
        omega
      have hval : (S % 11).toNat = 0 := by
        have hk : (S % 11).toNat < 11 := hlt11
        interval_cases (S % 11).toNat <;> first | rfl | cases hrem
      have : S % 11 = 0 := by
        have := Int.emod_nonneg S (by norm_num : (11 : ℤ) ≠ 0); omega
      exact Int.dvd_of_emod_eq_zero this
    have hno_back : ∀ m : Fin r, zs (nxt m) ≠ -zs m := by
      intro m hneg
      have hret : blks (nxt (nxt m)) = blks m := by
        have e1 : blks (nxt (nxt m)) = blks (nxt m) + zs (nxt m) • (1 : Fin 11) :=
          (hstep_z (nxt m)).choose_spec.2.1
        have e2 : blks (nxt m) = blks m + zs m • (1 : Fin 11) := (hstep_z m).choose_spec.2.1
        rw [e1, e2, hneg, neg_zsmul]; abel
      have hw1_i : vs (nxt m).1 ∈ blkVerts (blks m) := (hvs_nxt m) ▸ (hvs_mem m).2
      have hw1_j : vs (nxt m).1 ∈ blkVerts (blks (nxt m)) := (hvs_mem (nxt m)).1
      have hw2_j : vs ((nxt m).1 + 1) ∈ blkVerts (blks (nxt m)) := (hvs_mem (nxt m)).2
      have hw2_i : vs ((nxt m).1 + 1) ∈ blkVerts (blks m) :=
        hret ▸ (hvs_nxt (nxt m)) ▸ (hvs_mem (nxt (nxt m))).1
      exact (hseg_len (nxt m)).2
        (blkVerts_inter_subsingleton (hblks_ne m).symm hw1_i hw1_j hw2_i hw2_j)
    have hzs_odd : ∀ m : Fin r, -3 ≤ zs m ∧ zs m ≤ 3 ∧ zs m % 2 = 1 := fun m => by
      rcases hzs_val m with h | h | h | h <;> omega
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
    · -- r = 1
      rw [Fin.sum_univ_one] at hdiv11
      have := hzs_odd 0; omega
    · -- r = 2
      rw [Fin.sum_univ_two] at hdiv11
      have hnb : zs 1 ≠ -zs 0 := hno_back 0
      have := hzs_odd 0; have := hzs_odd 1; omega
    · -- r = 3: sum of 3 odd numbers in [-9, 9] cannot be divisible by 11
      rw [Fin.sum_univ_three] at hdiv11
      have := hzs_odd 0; have := hzs_odd 1; have := hzs_odd 2; omega
    · -- r = 4: sum of 4 odd numbers in [-12, 12] divisible by 11 must be 0, forcing (+,-) and (-,+)
      rw [Fin.sum_univ_four] at hdiv11
      have hsum0 : zs 0 + zs 1 + zs 2 + zs 3 = 0 := by
        have := hzs_odd 0; have := hzs_odd 1; have := hzs_odd 2; have := hzs_odd 3; omega
      have hlen_lower : ∀ (prev cur : Fin 4), nxt prev = cur →
          (if 0 < zs prev ∧ zs cur < 0 then 3 * Real.pi / 4
           else if zs prev < 0 ∧ 0 < zs cur then 2 * Real.pi / 3
           else 2 * Real.pi / 5) < ts (cur.1 + 1) - ts cur.1 := by
        intro prev cur hpc
        rw [(hseg_len cur).1,
          s2Dist_blkVerts (blks cur) (hvs_mem cur).1 (hvs_mem cur).2 (hseg_len cur).2]
        have hp_iff : 0 < zs prev ↔ (vs cur.1).1 = blks cur := by
          exact hpc ▸ (hstep_z prev).choose_spec.2.2.2
        have hc_iff : 0 < zs cur ↔ (vs (cur.1 + 1)).1 ≠ blks cur :=
          (hstep_z cur).choose_spec.2.2.1
        have hzc_ne : zs cur ≠ 0 := by rcases hzs_val cur with h | h | h | h <;> omega
        have hzp_ne : zs prev ≠ 0 := by rcases hzs_val prev with h | h | h | h <;> omega
        by_cases hp : 0 < zs prev <;> by_cases hc : 0 < zs cur
        · have h1 := hp_iff.mp hp; have h2 := hc_iff.mp hc
          have hnc : ¬ (zs cur < 0) := by omega
          have hnp : ¬ (zs prev < 0) := by omega
          simp only [hp, hnc, hnp, and_false, false_and, ↓reduceIte, ne_eq, h1, h2,
            not_true_eq_false, not_false_eq_true]; exact alphaX_gt
        · have h1 := hp_iff.mp hp
          have h2 : (vs (cur.1 + 1)).1 = blks cur := by by_contra h; exact hc (hc_iff.mpr h)
          have hclt : zs cur < 0 := by omega
          simp only [hp, hclt, h1, h2, and_self, ↓reduceIte]; exact thetaX_gt
        · have h1 : (vs cur.1).1 ≠ blks cur := fun h => hp (hp_iff.mpr h)
          have h2 := hc_iff.mp hc
          have hplt : zs prev < 0 := by omega
          have hnc : ¬ (zs cur < 0) := by omega
          simp only [hp, hc, hplt, hnc, and_self, ↓reduceIte, ne_eq, h1, h2,
            not_false_eq_true]; exact arccos_neg_five_ninths_gt
        · have h1 : (vs cur.1).1 ≠ blks cur := fun h => hp (hp_iff.mpr h)
          have h2 : (vs (cur.1 + 1)).1 = blks cur := by by_contra h; exact hc (hc_iff.mpr h)
          have hplt : zs prev < 0 := by omega
          have hclt : zs cur < 0 := by omega
          simp only [hp, hc, hplt, and_false, false_and, ↓reduceIte, ne_eq, h1, h2,
            not_true_eq_false, not_false_eq_true]; exact alphaX_gt
      have hl0 := hlen_lower 3 0 rfl
      have hl1 := hlen_lower 0 1 rfl
      have hl2 := hlen_lower 1 2 rfl
      have hl3 := hlen_lower 2 3 rfl
      rw [hsum_L, Fin.sum_univ_four]
      have hz_nz : ∀ m : Fin 4, zs m ≠ 0 := fun m => by
        rcases hzs_val m with h | h | h | h <;> omega
      have hpos_some : 0 < zs 0 ∨ 0 < zs 1 ∨ 0 < zs 2 ∨ 0 < zs 3 := by
        have := hz_nz 0; omega
      have hneg_some : zs 0 < 0 ∨ zs 1 < 0 ∨ zs 2 < 0 ∨ zs 3 < 0 := by
        have := hz_nz 0; omega
      have hniff : ∀ m : Fin 4, zs m < 0 ↔ ¬ (0 < zs m) := fun m =>
        ⟨fun h h' => by omega, fun h => lt_of_le_of_ne (not_lt.mp h) (hz_nz m)⟩
      simp only [hniff] at hl0 hl1 hl2 hl3
      by_cases s0 : 0 < zs 0 <;> by_cases s1 : 0 < zs 1 <;>
        by_cases s2 : 0 < zs 2 <;> by_cases s3 : 0 < zs 3
      all_goals simp only [s0, s1, s2, s3, not_true_eq_false, not_false_eq_true, and_self,
        and_false, false_and, ↓reduceIte] at hl0 hl1 hl2 hl3
      · exfalso; omega
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · exfalso; omega

lemma extraLarge_X : IsExtraLarge complexX :=
  ⟨hasSystoleGtTwoPi_X, fun _ hσ => link_systole_X hσ⟩

/-! ## Section 4: Universal 4-cycle bound on near-orthogonal bipartite suspensions -/

lemma abs_arccos_sub_le_two {c₁ c₂ : ℝ} (h₁ : |c₁| ≤ 1 / 2) (h₂ : |c₂| ≤ 1 / 2) :
    |Real.arccos c₁ - Real.arccos c₂| ≤ 2 * |c₁ - c₂| := by
  have haux : ∀ {a b : ℝ}, -1 / 2 ≤ a → a ≤ b → b ≤ 1 / 2 →
      Real.arccos a - Real.arccos b ≤ 2 * (b - a) := by
    intro a b ha hab hb
    set α := Real.arccos a
    set β := Real.arccos b
    have hβα : β ≤ α := Real.antitone_arccos hab
    have hβ_lo : Real.pi / 3 ≤ β := by
      rw [← Real.arccos_cos (show 0 ≤ Real.pi / 3 by linarith [Real.pi_pos])
        (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])]
      exact Real.antitone_arccos (by rwa [Real.cos_pi_div_three])
    have hα_hi : α ≤ 2 * Real.pi / 3 := by
      rw [← Real.arccos_cos (show 0 ≤ 2 * Real.pi / 3 by linarith [Real.pi_pos])
        (show 2 * Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])]
      exact Real.antitone_arccos
        (by rw [show 2 * Real.pi / 3 = lenY from rfl, cos_lenY]; linarith)
    have hdiff : b - a = 2 * Real.sin ((α + β) / 2) * Real.sin ((α - β) / 2) := by
      have hca : Real.cos α = a := Real.cos_arccos (by linarith) (by linarith)
      have hcb : Real.cos β = b := Real.cos_arccos (by linarith) (by linarith)
      rw [← hca, ← hcb]
      have h1 := Real.cos_sub ((α + β) / 2) ((α - β) / 2)
      have h2 := Real.cos_add ((α + β) / 2) ((α - β) / 2)
      rw [show (α + β) / 2 - (α - β) / 2 = β from by ring] at h1
      rw [show (α + β) / 2 + (α - β) / 2 = α from by ring] at h2
      linarith
    set m := (α + β) / 2
    set u := (α - β) / 2
    have hsm : Real.sqrt 3 / 2 ≤ Real.sin m := by
      have hm_lo : Real.pi / 3 ≤ m := by change Real.pi / 3 ≤ (α + β) / 2; linarith
      have hm_hi : m ≤ 2 * Real.pi / 3 := by change (α + β) / 2 ≤ 2 * Real.pi / 3; linarith
      by_cases hm : m ≤ Real.pi / 2
      · rw [← Real.sin_pi_div_three]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hm hm_lo
      · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    have hsu : (3 / 4) * u ≤ Real.sin u := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hup : 0 < u := lt_of_le_of_ne (by dsimp [u]; linarith) (Ne.symm hu0)
        have huhi : u ≤ 1 := by
          have : u ≤ Real.pi / 6 := by dsimp [u]; linarith
          linarith [Real.pi_lt_four]
        have hcube := Real.sin_gt_sub_cube hup
        have : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
        linarith
    have hs3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have : (1 / 2) * (α - β) ≤ b - a := by
      rw [hdiff]
      have h1 : (3 / 4) * (3 / 4) * u ≤ Real.sin m * Real.sin u := by
        calc (3 / 4) * (3 / 4) * u = (3 / 4) * ((3 / 4) * u) := by ring
          _ ≤ Real.sin m * Real.sin u :=
            mul_le_mul (by linarith) hsu (by linarith) (by linarith)
      have : α - β = 2 * u := by dsimp [u]; ring
      linarith
    linarith
  have ⟨h1a, h1b⟩ := abs_le.mp h₁
  have ⟨h2a, h2b⟩ := abs_le.mp h₂
  rcases le_total c₁ c₂ with h | h
  · have hge : Real.arccos c₂ ≤ Real.arccos c₁ :=
      Real.antitone_arccos h
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact haux (by linarith) h (by linarith)
  · have hge : Real.arccos c₁ ≤ Real.arccos c₂ :=
      Real.antitone_arccos h
    rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux (by linarith) h (by linarith)

lemma isCompact_cell {V : Type*} [Fintype V] {K : SphComplex V} {σ : Finset V}
    (hbound : ∀ x ∈ Cell K σ, ∀ v : V, x v ≤ 5) : IsCompact (Cell K σ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cell K σ) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨5, fun x hx => (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun v => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 v)]
  exact hbound x hx v

structure IsBipSusp {U : Type*} [Fintype U] [DecidableEq U] (K : SphComplex U)
    (A B : Finset U) (ym yp : U) : Prop where
  sym : ∀ u v : U, K.len u v = K.len v u
  diag : ∀ v : U, K.len v v = 0
  pd : ∀ σ ∈ K.faces, (gramMatrix K σ).PosDef
  down : ∀ σ ∈ K.faces, ∀ τ : Finset U, τ ⊆ σ → τ.Nonempty → τ ∈ K.faces
  disjAB : Disjoint A B
  ym_not : ym ∉ A ∧ ym ∉ B
  yp_not : yp ∉ A ∧ yp ∉ B
  ym_ne_yp : ym ≠ yp
  cover : ∀ u : U, u ∈ A ∨ u ∈ B ∨ u = ym ∨ u = yp
  sing : ∀ u : U, ({u} : Finset U) ∈ K.faces
  susp : ∀ τ ∈ K.faces, τ ⊆ A ∨ τ ⊆ B →
    insert ym τ ∈ K.faces ∧ insert yp τ ∈ K.faces
  split_face : ∀ σ ∈ K.faces,
    σ ⊆ insert ym A ∨ σ ⊆ insert yp A ∨ σ ⊆ insert ym B ∨ σ ⊆ insert yp B
  near_orth : ∀ u : U, u ∈ A ∨ u ∈ B →
    |Real.cos (K.len u ym)| ≤ 1 / 1000 ∧ |Real.cos (K.len u yp)| ≤ 1 / 1000
  eq_norm : ∀ τ ∈ K.faces, τ ⊆ A ∨ τ ⊆ B →
    ∀ w : U → ℝ, (∀ u, u ∉ τ → w u = 0) → (∑ u : U, |w u|) ^ 2 ≤ 25 * gramForm K w w

lemma bipSusp_eq_dist_bounds {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    {τ : Finset U} (hτ : τ ∈ K.faces) (hτAB : τ ⊆ A ∨ τ ⊆ B)
    {x : U → ℝ} (hx : x ∈ Cell K τ) {y : U} (hy : y = ym ∨ y = yp) :
    |gramForm K x (vtxPt y)| ≤ 1 / 200 ∧
      Real.pi / 2 - 1 / 50 ≤ cellDist K x (vtxPt y) ∧
      cellDist K x (vtxPt y) ≤ Real.pi / 2 + 1 / 50 := by
  have hsum : ∑ u : U, x u ≤ 5 := by
    have h := hK.eq_norm τ hτ hτAB x hx.2.1
    rw [cell_norm hx, mul_one] at h
    have heq : ∑ u : U, |x u| = ∑ u : U, x u :=
      Finset.sum_congr rfl fun u _ => abs_of_nonneg (hx.1 u)
    rw [heq] at h
    nlinarith [Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => hx.1 u]
  have hcos : |gramForm K x (vtxPt y)| ≤ 1 / 200 := by
    rw [gramForm_vtxPt_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ u : U, |x u * Real.cos (K.len u y)| ≤ x u * (1 / 1000) := fun u => by
      by_cases hu : u ∈ τ
      · rw [abs_mul, abs_of_nonneg (hx.1 u)]
        have huAB : u ∈ A ∨ u ∈ B := hτAB.imp (fun h => h hu) (fun h => h hu)
        refine mul_le_mul_of_nonneg_left ?_ (hx.1 u)
        rcases hy with rfl | rfl
        · exact (hK.near_orth u huAB).1
        · exact (hK.near_orth u huAB).2
      · simp [hx.2.1 u hu]
    calc ∑ u : U, |x u * Real.cos (K.len u y)|
        ≤ ∑ u : U, x u * (1 / 1000) := Finset.sum_le_sum fun u _ => hpt u
      _ = (∑ u : U, x u) * (1 / 1000) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 / 200 := by linarith
  have hdiff := abs_arccos_sub_le_two (hcos.trans (by norm_num)) (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
  rw [Real.arccos_zero, sub_zero] at hdiff
  have ⟨h1, h2⟩ := abs_le.mp hdiff
  exact ⟨hcos, by rw [cellDist_eq_arccos]; linarith, by rw [cellDist_eq_arccos]; linarith⟩

lemma bipSusp_proj_lip {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    {τ : Finset U} (hτ : τ ∈ K.faces) (hτA : τ ⊆ A)
    {a b : U → ℝ} (ha : a ∈ Cell K (insert ym τ)) (hb : b ∈ Cell K (insert ym τ))
    (hda : 3 / 4 ≤ cellDist K a (vtxPt ym)) (hdb : 3 / 4 ≤ cellDist K b (vtxPt ym)) :
    let cut : (U → ℝ) → U → ℝ := fun z u => if u = ym then 0 else z u
    let proj : (U → ℝ) → U → ℝ := fun z =>
      (1 / Real.sqrt (gramForm K (cut z) (cut z))) • cut z
    proj a ∈ Cell K τ ∧ proj b ∈ Cell K τ ∧
      |cellDist K (proj b) (vtxPt yp) - cellDist K (proj a) (vtxPt yp)| ≤ cellDist K a b := by
  intro cut proj
  have hym_not_τ : ym ∉ τ := fun h => hK.ym_not.1 (hτA h)
  have hσ_face : insert ym τ ∈ K.faces := (hK.susp τ hτ (Or.inl hτA)).1
  have hσ_pd := hK.pd _ hσ_face
  have hτ_pd := hK.pd τ hτ
  have hcut_supp : ∀ {z : U → ℝ}, (∀ u, u ∉ insert ym τ → z u = 0) →
      ∀ u, u ∉ τ → cut z u = 0 := fun hz u hu => by
    dsimp [cut]; split_ifs with h
    · rfl
    · exact hz u (by simp [h, hu])
  have hdecomp : ∀ z : U → ℝ, z = cut z + z ym • vtxPt ym := fun z => by
    ext u; dsimp [cut, vtxPt]; by_cases h : u = ym <;> simp [h]
  have hcos34 : Real.cos (3 / 4) ≤ 3 / 4 := by
    have h1 := Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 8 by norm_num)
    have h2 : Real.cos (3 / 4) = 1 - 2 * Real.sin (3 / 8) ^ 2 := by
      rw [show (3 / 4 : ℝ) = 2 * (3 / 8) from by ring, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (3 / 8)
    nlinarith
  have hrad : ∀ {z : U → ℝ}, z ∈ Cell K (insert ym τ) → 3 / 4 ≤ cellDist K z (vtxPt ym) →
      let r := Real.sqrt (gramForm K (cut z) (cut z))
      3 / 5 ≤ r ∧ proj z ∈ Cell K τ ∧ z = r • proj z + z ym • vtxPt ym := by
    intro z hz hdz
    have hcs := hcut_supp hz.2.1
    have hcz_ne : cut z ≠ 0 := by
      intro h0
      have hzym : z = vtxPt ym := eq_vtxPt_of_mem_singleton hK.diag ⟨hz.1, fun u hu => by
        have hne : u ≠ ym := Finset.notMem_singleton.mp hu
        have := congr_fun h0 u; simpa [cut, hne] using this, hz.2.2⟩
      rw [hzym, cellDist_self (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self ym))] at hdz
      linarith
    have hg_pos : 0 < gramForm K (cut z) (cut z) := gramForm_self_pos hτ_pd hcs hcz_ne
    set r := Real.sqrt (gramForm K (cut z) (cut z))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hg_pos
    have hp_cell : proj z ∈ Cell K τ := by
      refine ⟨fun u =>
          mul_nonneg (by positivity) (by dsimp [cut]; split_ifs <;> [exact le_rfl; exact hz.1 u]),
        fun u hu => by simp [proj, hcs u hu], ?_⟩
      change gramForm K (proj z) (proj z) = 1
      dsimp [proj]; rw [gramForm_smul_left, gramForm_smul_right]
      change (1 / r) * ((1 / r) * gramForm K (cut z) (cut z)) = 1
      have hsq : r ^ 2 = gramForm K (cut z) (cut z) := Real.sq_sqrt hg_pos.le
      rw [← hsq]; field_simp [hr_pos.ne']
    have hdec : z = r • proj z + z ym • vtxPt ym := by
      change z = r • ((1 / r) • cut z) + z ym • vtxPt ym
      rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]; exact hdecomp z
    have hc_abs : |gramForm K (proj z) (vtxPt ym)| ≤ 1 / 200 :=
      (bipSusp_eq_dist_bounds hK hτ (Or.inl hτA) hp_cell (Or.inl rfl)).1
    set c := gramForm K (proj z) (vtxPt ym)
    set t := z ym
    have ht0 : 0 ≤ t := hz.1 ym
    have hnorm : r ^ 2 + 2 * r * t * c + t ^ 2 = 1 := by
      have h : gramForm K z z = 1 := cell_norm hz
      conv_lhs at h => rw [hdec]
      simp only [gramForm_add_left, gramForm_add_right, gramForm_smul_left, gramForm_smul_right,
        gramForm_symm hK.sym (vtxPt ym) (proj z), cell_norm hp_cell, gramForm_vtxPt, hK.diag,
        Real.cos_zero] at h
      linarith
    have hgram_le : r * c + t ≤ 3 / 4 := by
      have hcos_le : Real.cos (cellDist K z (vtxPt ym)) ≤ Real.cos (3 / 4) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith, cellDist_le_pi _ _ _⟩ hdz
      have hcc := cos_cellDist hK.sym hσ_pd hz
        (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
      rw [hcc] at hcos_le
      conv_lhs at hcos_le => rw [hdec]
      simp only [gramForm_add_left, gramForm_smul_left, gramForm_vtxPt, hK.diag,
        Real.cos_zero] at hcos_le
      linarith
    have ⟨hc1, hc2⟩ := abs_le.mp hc_abs
    have hr_hi : r ≤ 2 := by
      have : (r * c) ^ 2 ≤ r ^ 2 / 4 := by
        have : c ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg (t + r * c), sq_nonneg r]
    have ht_hi : t ≤ 76 / 100 := by nlinarith
    have hr_lo : 3 / 5 ≤ r := by nlinarith
    exact ⟨hr_lo, hp_cell, hdec⟩
  obtain ⟨hra, hpa, hdeca⟩ := hrad ha hda
  obtain ⟨hrb, hpb, hdecb⟩ := hrad hb hdb
  refine ⟨hpa, hpb, ?_⟩
  set ra := Real.sqrt (gramForm K (cut a) (cut a))
  set rb := Real.sqrt (gramForm K (cut b) (cut b))
  set d := cellDist K a b
  have hd0 : 0 ≤ d := cellDist_nonneg _ _ _
  have hdiff_norm : gramForm K (a - b) (a - b) ≤ d ^ 2 := by
    have h1 : gramForm K (a - b) (a - b) = 2 * (1 - Real.cos d) := by
      rw [gramForm_sub_left, gramForm_sub_right, gramForm_sub_right, gramForm_symm hK.sym b a,
        cell_norm ha, cell_norm hb, cos_cellDist hK.sym hσ_pd ha hb]; ring
    have h2 : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      have := Real.cos_two_mul (d / 2)
      rw [show 2 * (d / 2) = d from by ring] at this
      linear_combination -this - 2 * Real.sin_sq_add_cos_sq (d / 2)
    have h3 : |Real.sin (d / 2)| ≤ d / 2 := by
      simpa [abs_of_nonneg ((div_nonneg hd0 zero_le_two))] using (@Real.abs_sin_le_abs (d / 2))
    have h4 : Real.sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := by
      have := sq_le_sq.mpr (h3.trans_eq (abs_of_nonneg ((div_nonneg hd0 zero_le_two))).symm)
      simpa using this
    linarith
  let w : U → ℝ := cut a - cut b
  have hw_supp : ∀ u, u ∉ τ → w u = 0 := fun u hu => by
    simp [w, hcut_supp ha.2.1 u hu, hcut_supp hb.2.1 u hu]
  have hgw_nn : 0 ≤ gramForm K w w := gramForm_self_nonneg hτ_pd hw_supp
  set sw := ∑ u : U, |w u|
  have hsw_sq : sw ^ 2 ≤ 25 * gramForm K w w := hK.eq_norm τ hτ (Or.inl hτA) w hw_supp
  have hsw_le : sw ≤ 5 * Real.sqrt (gramForm K w w) := by
    have hnn : 0 ≤ sw := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : sw ^ 2 ≤ (5 * Real.sqrt (gramForm K w w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hgw_nn]; linarith
    nlinarith [Real.sqrt_nonneg (gramForm K w w)]
  have hw_ym : |gramForm K w (vtxPt ym)| ≤ sw / 1000 := by
    rw [gramForm_vtxPt_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : U, |w u * Real.cos (K.len u ym)|
        ≤ ∑ u : U, |w u| * (1 / 1000) := Finset.sum_le_sum fun u _ => by
          by_cases hu : u ∈ τ
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              (hK.near_orth u (Or.inl (hτA hu))).1 (abs_nonneg _)
          · simp [hw_supp u hu]
      _ = sw / 1000 := by rw [← Finset.sum_mul]; ring
  have hgw_le : gramForm K w w ≤ 2 * d ^ 2 := by
    set dt := a ym - b ym
    have hab_eq : a - b = w + dt • vtxPt ym := by
      ext u; simp [w, cut, dt, vtxPt]; split_ifs with h <;> [subst h; skip] <;> ring
    have hexp : gramForm K (a - b) (a - b) =
        gramForm K w w + 2 * dt * gramForm K w (vtxPt ym) + dt ^ 2 := by
      rw [hab_eq]
      simp only [gramForm_add_left, gramForm_add_right, gramForm_smul_left, gramForm_smul_right,
        gramForm_symm hK.sym (vtxPt ym) w, gramForm_vtxPt, hK.diag, Real.cos_zero]
      ring
    have hcross : |2 * dt * gramForm K w (vtxPt ym)| ≤ dt ^ 2 + (1 / 4) * gramForm K w w := by
      have h1 : |dt * gramForm K w (vtxPt ym)| ≤ |dt| * (5 * Real.sqrt (gramForm K w w) / 1000) :=
          by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_ym.trans (by linarith)) (abs_nonneg _)
      have h2 : |2 * dt * gramForm K w (vtxPt ym)| = 2 * |dt * gramForm K w (vtxPt ym)| := by
        rw [mul_assoc, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [sq_nonneg (|dt| - (1 / 200) * Real.sqrt (gramForm K w w)),
        sq_abs dt, Real.sq_sqrt hgw_nn]
    linarith [neg_abs_le (2 * dt * gramForm K w (vtxPt ym))]
  have hsqrt_gw : Real.sqrt (gramForm K w w) ≤ 2 * d := by
    have : gramForm K w w ≤ (2 * d) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by linarith))
  have hr_diff : |ra - rb| ≤ 2 * d := by
    have hcs := gramForm_sq_le hK.sym hτ_pd (hcut_supp ha.2.1) (hcut_supp hb.2.1)
    have hgw_exp : gramForm K w w = ra ^ 2 - 2 * gramForm K (cut a) (cut b) + rb ^ 2 := by
      dsimp [w]
      rw [gramForm_sub_left, gramForm_sub_right, gramForm_sub_right,
        gramForm_symm hK.sym (cut b) (cut a),
        Real.sq_sqrt (gramForm_self_nonneg hτ_pd (hcut_supp ha.2.1)),
        Real.sq_sqrt (gramForm_self_nonneg hτ_pd (hcut_supp hb.2.1))]
      ring
    have hprod : gramForm K (cut a) (cut b) ≤ ra * rb := by
      rw [← Real.sq_sqrt (gramForm_self_nonneg hτ_pd (hcut_supp ha.2.1)),
        ← Real.sq_sqrt (gramForm_self_nonneg hτ_pd (hcut_supp hb.2.1))] at hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (gramForm K (cut a) (cut a)))
        (Real.sqrt_nonneg (gramForm K (cut b) (cut b)))]
    have hsq : |ra - rb| ^ 2 ≤ (2 * d) ^ 2 := by rw [sq_abs]; nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  have hsum_pb : ∑ u : U, proj b u ≤ 5 := by
    have h := hK.eq_norm τ hτ (Or.inl hτA) (proj b) hpb.2.1
    rw [cell_norm hpb, mul_one, show (∑ u : U, |proj b u|) = ∑ u : U, proj b u from
      Finset.sum_congr rfl fun u _ => abs_of_nonneg (hpb.1 u)] at h
    nlinarith [Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => hpb.1 u]
  have hdiff_l1 : ∑ u : U, |proj a u - proj b u| ≤ 40 * d := by
    have hpt : ∀ u : U, ra * |proj a u - proj b u| ≤ |w u| + |rb - ra| * proj b u := fun u => by
      have hra_p : 0 < ra := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) hra
      have hrb_p : 0 < rb := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) hrb
      have hid : ra * (proj a u - proj b u) = w u + (rb - ra) * proj b u := by
        have h1 : ra * proj a u = cut a u := by
          change ra * (1 / ra * cut a u) = cut a u; field_simp [hra_p.ne']
        have h2 : rb * proj b u = cut b u := by
          change rb * (1 / rb * cut b u) = cut b u; field_simp [hrb_p.ne']
        dsimp [w]; linarith
      calc ra * |proj a u - proj b u|
          = |ra * (proj a u - proj b u)| := by rw [abs_mul, abs_of_pos hra_p]
        _ = |w u + (rb - ra) * proj b u| := by rw [hid]
        _ ≤ |w u| + |(rb - ra) * proj b u| := abs_add_le _ _
        _ = |w u| + |rb - ra| * proj b u := by rw [abs_mul, abs_of_nonneg (hpb.1 u)]
    have hsum : ra * ∑ u : U, |proj a u - proj b u| ≤ sw + |ra - rb| * ∑ u : U, proj b u := by
      rw [Finset.mul_sum, abs_sub_comm ra rb, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => hpt u
    have h1 : sw ≤ 10 * d := by linarith
    have h2 : |ra - rb| * ∑ u : U, proj b u ≤ 10 * d :=
      (mul_le_mul hr_diff hsum_pb (Finset.sum_nonneg fun u _ => hpb.1 u) (by linarith)).trans_eq
        (by ring)
    have h3 : 0 ≤ ∑ u : U, |proj a u - proj b u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hgram_diff : |gramForm K (proj b) (vtxPt yp) - gramForm K (proj a) (vtxPt yp)| ≤
      (40 / 1000) * d := by
    rw [← gramForm_sub_left, gramForm_vtxPt_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : U, |(proj b - proj a) u * Real.cos (K.len u yp)|
        ≤ ∑ u : U, |proj a u - proj b u| * (1 / 1000) := Finset.sum_le_sum fun u _ => by
          by_cases hu : u ∈ τ
          · simp only [Pi.sub_apply, abs_mul, abs_sub_comm (proj b u)]
            exact mul_le_mul_of_nonneg_left (hK.near_orth u (Or.inl (hτA hu))).2 (abs_nonneg _)
          · simp [hpa.2.1 u hu, hpb.2.1 u hu]
      _ = (∑ u : U, |proj a u - proj b u|) * (1 / 1000) := (Finset.sum_mul _ _ _).symm
      _ ≤ (40 / 1000) * d := by linarith
  have hca := (bipSusp_eq_dist_bounds hK hτ (Or.inl hτA) hpa (Or.inr rfl)).1
  have hcb := (bipSusp_eq_dist_bounds hK hτ (Or.inl hτA) hpb (Or.inr rfl)).1
  have harc := abs_arccos_sub_le_two (hcb.trans (by norm_num)) (hca.trans (by norm_num))
  simp only [← cellDist_eq_arccos] at harc
  linarith

lemma bipSusp_symm_AB {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp) :
    IsBipSusp K B A ym yp where
  sym := hK.sym
  diag := hK.diag
  pd := hK.pd
  down := hK.down
  disjAB := hK.disjAB.symm
  ym_not := ⟨hK.ym_not.2, hK.ym_not.1⟩
  yp_not := ⟨hK.yp_not.2, hK.yp_not.1⟩
  ym_ne_yp := hK.ym_ne_yp
  cover := fun u => by rcases hK.cover u with h | h | h | h <;> tauto
  sing := hK.sing
  susp := fun τ hτ h => hK.susp τ hτ h.symm
  split_face := fun σ hσ => by rcases hK.split_face σ hσ with h | h | h | h <;> tauto
  near_orth := fun u h => hK.near_orth u h.symm
  eq_norm := fun τ hτ h => hK.eq_norm τ hτ h.symm

lemma bipSusp_symm_poles {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp) :
    IsBipSusp K A B yp ym where
  sym := hK.sym
  diag := hK.diag
  pd := hK.pd
  down := hK.down
  disjAB := hK.disjAB
  ym_not := hK.yp_not
  yp_not := hK.ym_not
  ym_ne_yp := hK.ym_ne_yp.symm
  cover := fun u => by rcases hK.cover u with h | h | h | h <;> tauto
  sing := hK.sing
  susp := fun τ hτ h => (hK.susp τ hτ h).symm
  split_face := fun σ hσ => by rcases hK.split_face σ hσ with h | h | h | h <;> tauto
  near_orth := fun u h => (hK.near_orth u h).symm
  eq_norm := hK.eq_norm

lemma bipSusp_pole_dist_ge {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    {τA τB : Finset U} (hτA : τA ∈ K.faces) (hA : τA ⊆ A) (hτB : τB ∈ K.faces) (hB : τB ⊆ B)
    {pA pB : U → ℝ} (hpA : pA ∈ Cell K τA) (hpB : pB ∈ Cell K τB)
    {u₁ u₂ : ℝ} (hu₁0 : 0 ≤ u₁) (hu₁ : u₁ ≤ 1 / 4) (hu₂0 : 0 ≤ u₂) (hu₂ : u₂ ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ ChainLengths K
      (sphArc pA (vtxPt ym) (cellDist K pA (vtxPt ym)) (cellDist K pA (vtxPt ym) - u₁))
      (sphArc (vtxPt ym) pB (cellDist K (vtxPt ym) pB) u₂)) :
    u₁ + u₂ ≤ s := by
  have hd1b := bipSusp_eq_dist_bounds hK hτA (Or.inl hA) hpA (Or.inl rfl)
  have hd2b := bipSusp_eq_dist_bounds hK hτB (Or.inr hB) hpB (Or.inl rfl)
  set d₁ := cellDist K pA (vtxPt ym)
  set d₂ := cellDist K (vtxPt ym) pB
  have hd₁0 : 1 < d₁ := by linarith [hd1b.2.1, Real.pi_gt_three]
  have hd₁p : d₁ < Real.pi := by linarith [hd1b.2.2, Real.pi_gt_three]
  have hd₂_sym : d₂ = cellDist K pB (vtxPt ym) := cellDist_symm hK.sym _ _
  have hd₂0 : 1 < d₂ := by linarith [hd2b.2.1, hd₂_sym, Real.pi_gt_three]
  have hd₂p : d₂ < Real.pi := by linarith [hd2b.2.2, hd₂_sym, Real.pi_gt_three]
  -- Global 1-Lipschitz potential Φ on Carrier K separating A-side (≤ 0) from B-side (≥ 0)
  let Φ : (U → ℝ) → ℝ := fun z =>
    if ∃ u ∈ A, 0 < z u then
      -(if 0 < z yp then min 1 (cellDist K z (vtxPt yp)) else min 1 (cellDist K z (vtxPt ym)))
    else if ∃ u ∈ B, 0 < z u then
      (if 0 < z yp then min 1 (cellDist K z (vtxPt yp)) else min 1 (cellDist K z (vtxPt ym)))
    else 0
  have hval_side : ∀ {y : U}, (y = ym ∨ y = yp) → ∀ {τ : Finset U}, τ ∈ K.faces →
      (τ ⊆ A ∨ τ ⊆ B) → ∀ {z : U → ℝ}, z ∈ Cell K (insert y τ) →
      Φ z = (if τ ⊆ A then -1 else 1) * min 1 (cellDist K z (vtxPt y)) := by
    intro y hy τ hτ hτAB z hz
    have hy_not : y ∉ A ∧ y ∉ B :=
        by rcases hy with rfl | rfl <;> [exact hK.ym_not; exact hK.yp_not]
    have hy'_zero : z (if y = ym then yp else ym) = 0 := by
      refine hz.2.1 _ fun hm => ?_
      simp only [Finset.mem_insert] at hm
      rcases hy with hy' | hy' <;> subst hy'
      · simp only [↓reduceIte] at hm
        exact hm.elim hK.ym_ne_yp.symm fun h =>
          hτAB.elim (fun s => hK.yp_not.1 (s h)) (fun s => hK.yp_not.2 (s h))
      · simp only [if_neg hK.ym_ne_yp.symm] at hm
        exact hm.elim hK.ym_ne_yp fun h =>
          hτAB.elim (fun s => hK.ym_not.1 (s h)) (fun s => hK.ym_not.2 (s h))
    rcases hτAB with hsubA | hsubB
    · have hnoB : ¬ ∃ u ∈ B, 0 < z u := fun ⟨u, huB, hpos⟩ => by
        have : z u = 0 := hz.2.1 u (by
          simp only [Finset.mem_insert]; rintro (rfl | huτ)
          · exact hy_not.2 huB
          · exact Finset.disjoint_left.mp hK.disjAB (hsubA huτ) huB)
        linarith
      by_cases hexA : ∃ u ∈ A, 0 < z u
      · dsimp only [Φ]
        rw [if_pos hexA, if_pos hsubA, neg_one_mul]
        congr 1
        rcases hy with hy1 | hy1
        · rw [hy1] at hy'_zero ⊢; simp only [↓reduceIte] at hy'_zero
          rw [hy'_zero, if_neg (lt_irrefl 0)]
        · rw [hy1]; by_cases hzyp : 0 < z yp
          · exact if_pos hzyp
          · rw [if_neg hzyp]
            have hz0 : z yp = 0 := le_antisymm (not_lt.mp hzyp) (hz.1 yp)
            have hzτ : z ∈ Cell K τ := ⟨hz.1, fun u hu => by
              by_cases h : u = y
              · rw [h, hy1]; exact hz0
              · exact hz.2.1 u (fun hm => (Finset.mem_insert.mp hm).elim h hu), hz.2.2⟩
            have h1 := (bipSusp_eq_dist_bounds hK hτ (Or.inl hsubA) hzτ (Or.inl rfl)).2.1
            have h2 := (bipSusp_eq_dist_bounds hK hτ (Or.inl hsubA) hzτ (Or.inr rfl)).2.1
            rw [min_eq_left (by linarith [h1, Real.pi_gt_three]),
              min_eq_left (by linarith [h2, Real.pi_gt_three])]
      · have hzy : z = vtxPt y := eq_vtxPt_of_mem_singleton hK.diag ⟨hz.1, fun u hu => by
          have huy : u ≠ y := Finset.notMem_singleton.mp hu
          by_cases huτ : u ∈ τ
          · push Not at hexA; exact le_antisymm (hexA u (hsubA huτ)) (hz.1 u)
          · exact hz.2.1 u (fun hm => (Finset.mem_insert.mp hm).elim huy huτ), hz.2.2⟩
        dsimp only [Φ]; rw [if_neg hexA, if_neg hnoB, hzy,
          cellDist_self (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self y)),
          min_eq_right zero_le_one, mul_zero]
    · have hnoA : ¬ ∃ u ∈ A, 0 < z u := fun ⟨u, huA, hpos⟩ => by
        have : z u = 0 := hz.2.1 u (by
          simp only [Finset.mem_insert]; rintro (rfl | huτ)
          · exact hy_not.1 huA
          · exact Finset.disjoint_left.mp hK.disjAB huA (hsubB huτ))
        linarith
      by_cases hexB : ∃ u ∈ B, 0 < z u
      · have hnotA : ¬ (τ ⊆ A) := by
          obtain ⟨u, huB, hpos⟩ := hexB
          have huτ : u ∈ τ := by
            by_contra hnot
            have : z u = 0 := hz.2.1 u fun hm =>
              (Finset.mem_insert.mp hm).elim (fun h => hy_not.2 (h ▸ huB)) hnot
            linarith
          exact fun hsA => Finset.disjoint_left.mp hK.disjAB (hsA huτ) huB
        dsimp only [Φ]
        rw [if_neg hnoA, if_pos hexB, if_neg hnotA, one_mul]
        rcases hy with hy1 | hy1
        · rw [hy1] at hy'_zero ⊢; simp only [↓reduceIte] at hy'_zero
          rw [hy'_zero, if_neg (lt_irrefl 0)]
        · rw [hy1]; by_cases hzyp : 0 < z yp
          · exact if_pos hzyp
          · rw [if_neg hzyp]
            have hz0 : z yp = 0 := le_antisymm (not_lt.mp hzyp) (hz.1 yp)
            have hzτ : z ∈ Cell K τ := ⟨hz.1, fun u hu => by
              by_cases h : u = y
              · rw [h, hy1]; exact hz0
              · exact hz.2.1 u (fun hm => (Finset.mem_insert.mp hm).elim h hu), hz.2.2⟩
            have h1 := (bipSusp_eq_dist_bounds hK hτ (Or.inr hsubB) hzτ (Or.inl rfl)).2.1
            have h2 := (bipSusp_eq_dist_bounds hK hτ (Or.inr hsubB) hzτ (Or.inr rfl)).2.1
            rw [min_eq_left (by linarith [h1, Real.pi_gt_three]),
              min_eq_left (by linarith [h2, Real.pi_gt_three])]
      · have hzy : z = vtxPt y := eq_vtxPt_of_mem_singleton hK.diag ⟨hz.1, fun u hu => by
          have huy : u ≠ y := Finset.notMem_singleton.mp hu
          by_cases huτ : u ∈ τ
          · push Not at hexB; exact le_antisymm (hexB u (hsubB huτ)) (hz.1 u)
          · exact hz.2.1 u (fun hm => (Finset.mem_insert.mp hm).elim huy huτ), hz.2.2⟩
        dsimp only [Φ]; rw [if_neg hnoA, if_neg hexB, hzy,
          cellDist_self (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self y)),
          min_eq_right zero_le_one, mul_zero]
  have hΦ_lip : ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ,
      |Φ x - Φ w| ≤ cellDist K x w := by
    intro σ hσ x hx w hw
    have hcase : ∀ (y : U) (S : Finset U), (y = ym ∨ y = yp) → (S = A ∨ S = B) →
        σ ⊆ insert y S → |Φ x - Φ w| ≤ cellDist K x w := by
      intro y S hy hS hsub
      set τ := σ.erase y
      by_cases hτe : τ.Nonempty
      · have hτ_sub : τ ⊆ S := fun u hu => by
          have ⟨hne, hm⟩ := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hsub hm)).resolve_left hne
        have hτf : τ ∈ K.faces := hK.down σ hσ τ (Finset.erase_subset y σ) hτe
        have hτAB : τ ⊆ A ∨ τ ⊆ B :=
            by rcases hS with rfl | rfl <;> [exact Or.inl hτ_sub; exact Or.inr hτ_sub]
        have hins_f : insert y τ ∈ K.faces := by
          rcases hy with rfl | rfl <;> [exact (hK.susp τ hτf hτAB).1; exact (hK.susp τ hτf hτAB).2]
        have hσ_ins : σ ⊆ insert y τ := fun u hu => by
          by_cases h : u = y <;> simp [τ, h, hu]
        have hx' := cell_subset_of_subset K hσ_ins hx
        have hw' := cell_subset_of_subset K hσ_ins hw
        have hy' : vtxPt y ∈ Cell K (insert y τ) :=
            vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)
        rw [hval_side hy hτf hτAB hx', hval_side hy hτf hτAB hw', ← mul_sub, abs_mul,
          show |if τ ⊆ A then (-1 : ℝ) else 1| = 1 from by split_ifs <;> norm_num, one_mul]
        have hmin_lip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
          rw [abs_le]; constructor <;>
            rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
            simp only [min_eq_left, min_eq_right, ha, hb] <;>
            linarith [le_abs_self (a - b), neg_abs_le (a - b)]
        refine (hmin_lip _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [cellDist_triangle hK.sym (hK.pd _ hins_f) hw' hx' hy',
            cellDist_symm hK.sym x w]
        · linarith [cellDist_triangle hK.sym (hK.pd _ hins_f) hx' hw' hy']
      · rw [Finset.not_nonempty_iff_eq_empty] at hτe
        have hsub1 : σ ⊆ {y} := fun u hu => by
          by_cases h : u = y
          · simp [h]
          · exact absurd (hτe ▸ Finset.mem_erase.mpr ⟨h, hu⟩) (Finset.notMem_empty u)
        rw [eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K hsub1 hx),
          eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K hsub1 hw), sub_self, abs_zero]
        exact cellDist_nonneg _ _ _
    rcases hK.split_face σ hσ with h | h | h | h
    · exact hcase ym A (Or.inl rfl) (Or.inl rfl) h
    · exact hcase yp A (Or.inr rfl) (Or.inl rfl) h
    · exact hcase ym B (Or.inl rfl) (Or.inr rfl) h
    · exact hcase yp B (Or.inr rfl) (Or.inr rfl) h
  -- Evaluate Φ at endpoints and telescope
  have hfA : insert ym τA ∈ K.faces := (hK.susp τA hτA (Or.inl hA)).1
  have hfB : insert ym τB ∈ K.faces := (hK.susp τB hτB (Or.inr hB)).1
  set z₁ := sphArc pA (vtxPt ym) d₁ (d₁ - u₁)
  set z₂ := sphArc (vtxPt ym) pB d₂ u₂
  have hz₁ : z₁ ∈ Cell K (insert ym τA) :=
    sphArc_mem_cell hK.sym (hK.pd _ hfA)
      (cell_subset_of_subset K (Finset.subset_insert ym τA) hpA)
      (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl (by linarith) hd₁p (by linarith)
          (by linarith)
  have hz₂ : z₂ ∈ Cell K (insert ym τB) :=
    sphArc_mem_cell hK.sym (hK.pd _ hfB)
      (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
      (cell_subset_of_subset K (Finset.subset_insert ym τB) hpB)
      rfl (by linarith) hd₂p hu₂0 (by linarith)
  have hΦ1 : Φ z₁ = -u₁ := by
    rw [hval_side (Or.inl rfl) hτA (Or.inl hA) hz₁, if_pos hA]
    have hcd : cellDist K z₁ (vtxPt ym) = u₁ := by
      have := cellDist_sphArc_right (s := d₁ - u₁) hK.sym (hK.pd _ hfA)
        (cell_subset_of_subset K (Finset.subset_insert ym τA) hpA)
        (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl (by linarith) hd₁p
        (by linarith) (by linarith)
      change cellDist K z₁ (vtxPt ym) = d₁ - (d₁ - u₁) at this
      linarith
    rw [hcd, min_eq_right (by linarith)]; ring
  have hΦ2 : Φ z₂ = u₂ := by
    have hτB_ne : τB.Nonempty := by
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cell_sum_pos hpB).ne'
      exact ⟨u, by by_contra h; exact hu (hpB.2.1 u h)⟩
    have hnA : ¬ (τB ⊆ A) := by
      obtain ⟨u, hu⟩ := hτB_ne
      exact fun hs => Finset.disjoint_left.mp hK.disjAB (hs hu) (hB hu)
    rw [hval_side (Or.inl rfl) hτB (Or.inr hB) hz₂, if_neg hnA]
    have hcd : cellDist K z₂ (vtxPt ym) = u₂ := by
      rw [cellDist_symm hK.sym]
      exact cellDist_sphArc_left hK.sym (hK.pd _ hfB)
        (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
        (cell_subset_of_subset K (Finset.subset_insert ym τB) hpB)
        rfl (by linarith) hd₂p hu₂0 (by linarith)
    rw [hcd, min_eq_right (by linarith)]; ring
  rcases hs with ⟨m, p, hp0, hpl, hc, rfl⟩
  have htel := fin_sum_sub Φ m p
  have hsum_ge : Φ (p (Fin.last m)) - Φ (p 0) ≤
      ∑ j : Fin m, cellDist K (p j.castSucc) (p j.succ) := by
    rw [htel]
    exact Finset.sum_le_sum fun j _ => by
      obtain ⟨σ, hσ, ha, hb⟩ := hc j
      exact (le_abs_self _).trans (hΦ_lip σ hσ _ hb _ ha |>.trans_eq (cellDist_symm hK.sym _ _))
  rw [hp0, hpl, hΦ1, hΦ2] at hsum_ge
  linarith

lemma bipSusp_equator_dist_ge {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    (hne_B : B.Nonempty)
    {τA : Finset U} (hτA : τA ∈ K.faces) (hA : τA ⊆ A)
    {pA : U → ℝ} (hpA : pA ∈ Cell K τA)
    (hminA : ∀ τ ∈ K.faces, τ ⊆ A → ∀ x ∈ Cell K τ,
      cellDist K pA (vtxPt ym) + cellDist K pA (vtxPt yp) ≤
        cellDist K x (vtxPt ym) + cellDist K x (vtxPt yp))
    {u₁ u₂ : ℝ} (hu₁0 : 0 ≤ u₁) (hu₁ : u₁ ≤ 1 / 4) (hu₂0 : 0 ≤ u₂) (hu₂ : u₂ ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ ChainLengths K
      (sphArc (vtxPt yp) pA (cellDist K (vtxPt yp) pA) (cellDist K (vtxPt yp) pA - u₁))
      (sphArc pA (vtxPt ym) (cellDist K pA (vtxPt ym)) u₂)) :
    u₁ + u₂ ≤ s := by
  have hKp := bipSusp_symm_poles hK
  have hd1b := bipSusp_eq_dist_bounds hK hτA (Or.inl hA) hpA (Or.inl rfl)
  have hd4b := bipSusp_eq_dist_bounds hK hτA (Or.inl hA) hpA (Or.inr rfl)
  set d₁ := cellDist K pA (vtxPt ym)
  set d₄ := cellDist K (vtxPt yp) pA
  have hd₄_sym : d₄ = cellDist K pA (vtxPt yp) := cellDist_symm hK.sym _ _
  have hd₁0 : 314 / 200 - 1 / 50 < d₁ := by linarith [hd1b.2.1, Real.pi_gt_d2]
  have hd₁p : d₁ < Real.pi := by linarith [hd1b.2.2, Real.pi_gt_three]
  have hd₄0 : 314 / 200 - 1 / 50 < d₄ :=
      by linarith [hd4b.2.1, hd₄_sym, Real.pi_gt_three, Real.pi_gt_d2]
  have hd₄p : d₄ < Real.pi := by linarith [hd4b.2.2, hd₄_sym, Real.pi_gt_three]
  have hfAp : insert yp τA ∈ K.faces := (hK.susp τA hτA (Or.inl hA)).2
  have hfAm : insert ym τA ∈ K.faces := (hK.susp τA hτA (Or.inl hA)).1
  set z₁ := sphArc (vtxPt yp) pA d₄ (d₄ - u₁)
  set z₂ := sphArc pA (vtxPt ym) d₁ u₂
  have hz₁ : z₁ ∈ Cell K (insert yp τA) :=
    sphArc_mem_cell hK.sym (hK.pd _ hfAp) (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
      (cell_subset_of_subset K (Finset.subset_insert yp τA) hpA)
      rfl (by linarith) hd₄p (by linarith) (by linarith)
  have hz₂ : z₂ ∈ Cell K (insert ym τA) :=
    sphArc_mem_cell hK.sym (hK.pd _ hfAm)
      (cell_subset_of_subset K (Finset.subset_insert ym τA) hpA)
      (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
      rfl (by linarith) hd₁p hu₂0 (by linarith)
  have hdz₁_yp : cellDist K z₁ (vtxPt yp) = d₄ - u₁ := by
    rw [cellDist_symm hK.sym]
    exact cellDist_sphArc_left hK.sym (hK.pd _ hfAp) (vtxPt_mem_cell hK.diag
        (Finset.mem_insert_self _ _))
      (cell_subset_of_subset K (Finset.subset_insert yp τA) hpA)
      rfl (by linarith) hd₄p (by linarith) (by linarith)
  have hdz₂_ym : cellDist K z₂ (vtxPt ym) = d₁ - u₂ :=
    cellDist_sphArc_right hK.sym (hK.pd _ hfAm)
      (cell_subset_of_subset K (Finset.subset_insert ym τA) hpA)
      (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
      rfl (by linarith) hd₁p hu₂0 (by linarith)
  -- Clean global 1-Lipschitz cap distance to pole y ∈ {ym, yp}: min (5/4) (cellDist z y) on
  -- y-half, 5/4 on y'-half!
  have hpole_lip : ∀ (y : U), (y = ym ∨ y = yp) →
      let y' := if y = ym then yp else ym
      let ψ : (U → ℝ) → ℝ := fun z =>
        if 0 < z y' then 5 / 4 else min (5 / 4) (cellDist K z (vtxPt y))
      ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ, |ψ x - ψ w| ≤ cellDist K x w := by
    intro y hy y' ψ σ hσ x hx w hw
    have hyy' : y' ≠ y := by rcases hy with rfl | rfl <;> simp [y', hK.ym_ne_yp, hK.ym_ne_yp.symm]
    have hy'_or : y' = ym ∨ y' = yp := by rcases hy with rfl | rfl <;> simp [y']
    have hmin_lip : ∀ a b : ℝ, |min (5 / 4) a - min (5 / 4) b| ≤ |a - b| := fun a b => by
      rw [abs_le]; constructor <;>
        rcases le_total (5 / 4) a with ha | ha <;> rcases le_total (5 / 4) b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    have hsplit_y : (∃ S, (S = A ∨ S = B) ∧ σ ⊆ insert y S) ∨
        (∃ S, (S = A ∨ S = B) ∧ σ ⊆ insert y' S) := by
      rcases hy with rfl | rfl <;> simp only [y', ↓reduceIte, hK.ym_ne_yp.symm] <;>
        rcases hK.split_face σ hσ with h | h | h | h
      · exact Or.inl ⟨A, Or.inl rfl, h⟩
      · exact Or.inr ⟨A, Or.inl rfl, h⟩
      · exact Or.inl ⟨B, Or.inr rfl, h⟩
      · exact Or.inr ⟨B, Or.inr rfl, h⟩
      · exact Or.inr ⟨A, Or.inl rfl, h⟩
      · exact Or.inl ⟨A, Or.inl rfl, h⟩
      · exact Or.inr ⟨B, Or.inr rfl, h⟩
      · exact Or.inl ⟨B, Or.inr rfl, h⟩
    rcases hsplit_y with ⟨S, hS, hsub⟩ | ⟨S, hS, hsub⟩
    · have hno : ∀ z ∈ Cell K σ, ¬ (0 < z y') := fun z hz hp => by
        have : z y' = 0 :=
            hz.2.1 y' fun hm => (Finset.mem_insert.mp (hsub hm)).elim hyy' fun h => by
          rcases hS with rfl | rfl <;> rcases hy'_or with h' | h'
          · exact hK.ym_not.1 (h' ▸ h)
          · exact hK.yp_not.1 (h' ▸ h)
          · exact hK.ym_not.2 (h' ▸ h)
          · exact hK.yp_not.2 (h' ▸ h)
        linarith
      simp only [ψ, hno x hx, hno w hw, ↓reduceIte]
      set τ := σ.erase y
      by_cases hτe : τ.Nonempty
      · have hτAB : τ ⊆ A ∨ τ ⊆ B := by
          have hs : τ ⊆ S := fun u hu =>
            (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hu))).resolve_left
              (Finset.mem_erase.mp hu).1
          rcases hS with rfl | rfl <;> [exact Or.inl hs; exact Or.inr hs]
        have hτf : τ ∈ K.faces := hK.down σ hσ τ (Finset.erase_subset y σ) hτe
        have hins_f : insert y τ ∈ K.faces := by
          rcases hy with rfl | rfl <;> [exact (hK.susp τ hτf hτAB).1; exact (hK.susp τ hτf hτAB).2]
        have hsub' : σ ⊆ insert y τ := fun u hu => by by_cases h : u = y <;> simp [τ, h, hu]
        refine (hmin_lip _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [cellDist_triangle hK.sym (hK.pd _ hins_f) (cell_subset_of_subset K hsub' hw)
            (cell_subset_of_subset K hsub' hx) (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _
                _)),
            cellDist_symm hK.sym x w]
        · linarith [cellDist_triangle hK.sym (hK.pd _ hins_f) (cell_subset_of_subset K hsub' hx)
            (cell_subset_of_subset K hsub' hw) (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _
                _))]
      · rw [Finset.not_nonempty_iff_eq_empty] at hτe
        have h1 : σ ⊆ {y} := fun u hu => by
          by_cases h : u = y
          · simp [h]
          · exact absurd (hτe ▸ Finset.mem_erase.mpr ⟨h, hu⟩) (Finset.notMem_empty u)
        rw [eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K h1 hx),
          eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K h1 hw), sub_self, abs_zero]
        exact cellDist_nonneg _ _ _
    · have hval : ∀ z ∈ Cell K σ, ψ z = 5 / 4 := fun z hz => by
        dsimp [ψ]; split_ifs with hp
        · rfl
        · have hz0 : z y' = 0 := le_antisymm (not_lt.mp hp) (hz.1 y')
          have hze : z ∈ Cell K (σ.erase y') := ⟨hz.1, fun u hu => by
            by_cases h : u = y'
            · exact h ▸ hz0
            · exact hz.2.1 u fun hm => hu (Finset.mem_erase.mpr ⟨h, hm⟩), hz.2.2⟩
          obtain ⟨u₀, _, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cell_sum_pos hze).ne'
          have hu₀e : u₀ ∈ σ.erase y' := by by_contra h; exact hu₀ (hze.2.1 u₀ h)
          have hτf : σ.erase y' ∈ K.faces := hK.down σ hσ _ (Finset.erase_subset _ _) ⟨u₀, hu₀e⟩
          have hτAB : σ.erase y' ⊆ A ∨ σ.erase y' ⊆ B := by
            have hs : σ.erase y' ⊆ S := fun u hu =>
              (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hu))).resolve_left
                (Finset.mem_erase.mp hu).1
            rcases hS with rfl | rfl <;> [exact Or.inl hs; exact Or.inr hs]
          have hlo := (bipSusp_eq_dist_bounds hK hτf hτAB hze hy).2.1
          exact min_eq_left (by linarith [Real.pi_gt_three])
      rw [hval x hx, hval w hw, sub_self, abs_zero]; exact cellDist_nonneg _ _ _
  have htel_lip : ∀ (ψ : (U → ℝ) → ℝ),
      (∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ, |ψ x - ψ w| ≤ cellDist K x w) →
      ∀ (n : ℕ) (q : Fin (n + 1) → U → ℝ),
        (∀ j : Fin n, ∃ σ ∈ K.faces, q j.castSucc ∈ Cell K σ ∧ q j.succ ∈ Cell K σ) →
        |ψ (q 0) - ψ (q (Fin.last n))| ≤ ∑ j : Fin n, cellDist K (q j.castSucc) (q j.succ) := by
    intro ψ hlip n; induction n with
    | zero => intro q _; simp
    | succ n ih =>
      intro q hcq
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => q i.castSucc) (fun j => hcq j.castSucc)
      obtain ⟨σ, hσ, ha, hb⟩ := hcq (Fin.last n)
      have h2 := hlip σ hσ _ ha _ hb
      simp only [Fin.castSucc_zero, Fin.succ_last] at h1 h2 ⊢
      exact (abs_sub_le (ψ (q 0)) (ψ (q (Fin.last n).castSucc)) (ψ (q (Fin.last (n + 1))))).trans
        (add_le_add h1 h2)
  rcases hs with ⟨m, p, hp0, hpl, hc, rfl⟩
  let ψm : (U → ℝ) → ℝ := fun z =>
    if 0 < z yp then 5 / 4 else min (5 / 4) (cellDist K z (vtxPt ym))
  let ψp : (U → ℝ) → ℝ := fun z =>
    if 0 < z ym then 5 / 4 else min (5 / 4) (cellDist K z (vtxPt yp))
  have hψm_lip : ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ, |ψm x - ψm w| ≤ cellDist K x w := by
    simpa [ψm] using hpole_lip ym (Or.inl rfl)
  have hψp_lip : ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ, |ψp x - ψp w| ≤ cellDist K x w := by
    simpa [ψp, hK.ym_ne_yp.symm] using hpole_lip yp (Or.inr rfl)
  have hψp_0 : 5 / 4 ≤ ψp (p 0) := by
    rw [hp0]; dsimp [ψp]; split_ifs
    · exact le_rfl
    · rw [hdz₁_yp]; exact le_min le_rfl (by linarith [Real.pi_gt_three])
  have hψm_l : 5 / 4 ≤ ψm (p (Fin.last m)) := by
    rw [hpl]; dsimp [ψm]; split_ifs
    · exact le_rfl
    · rw [hdz₂_ym]; exact le_min le_rfl (by linarith [Real.pi_gt_three])
  -- Case 1: Some p i approaches within 3/4 of ym or yp => total length ≥ 5/4 - 3/4 = 1/2 ≥ u₁ + u₂!
  by_cases hclose : ∃ i : Fin (m + 1), ψm (p i) < 3 / 4 ∨ ψp (p i) < 3 / 4
  · rcases hclose with ⟨i, him | hip⟩
    · have hsuff := htel_lip ψm hψm_lip (m - i.1) (fun r => p ⟨i.1 + r.1, by omega⟩)
        (fun j => hc ⟨i.1 + j.1, by omega⟩)
      have hsub_sum : (∑ j : Fin (m - i.1),
          cellDist K (p ⟨i.1 + j.1, by omega⟩) (p ⟨i.1 + j.1 + 1, by omega⟩)) ≤
          ∑ j : Fin m, cellDist K (p j.castSucc) (p j.succ) := by
        have hm_eq : m = i.1 + (m - i.1) := by omega
        rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _)
      have h0i : (⟨i.1 + 0, by omega⟩ : Fin (m + 1)) = i := by ext; simp
      have hli : (⟨i.1 + (m - i.1), by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      simp only [Fin.val_zero, Fin.val_last, h0i, hli] at hsuff
      have hhalf : 1 / 2 ≤ |ψm (p i) - ψm (p (Fin.last m))| := by
        have := neg_abs_le (ψm (p i) - ψm (p (Fin.last m))); linarith
      exact (by linarith : u₁ + u₂ ≤ 1 / 2).trans (hhalf.trans (hsuff.trans hsub_sum))
    · have hpref := htel_lip ψp hψp_lip i.1 (fun r => p ⟨r.1, by omega⟩)
        (fun j => hc ⟨j.1, by omega⟩)
      have hsub_sum : (∑ j : Fin i.1,
          cellDist K (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) ≤
          ∑ j : Fin m, cellDist K (p j.castSucc) (p j.succ) := by
        have hm_eq : m = i.1 + (m - i.1) := by omega
        rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_add]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => cellDist_nonneg _ _ _)
      simp only [Fin.val_last, show (⟨(0 : Fin (i.1 + 1)).1, by omega⟩ : Fin (m + 1)) = 0 from rfl,
        show (⟨i.1, by omega⟩ : Fin (m + 1)) = i from rfl] at hpref
      have hhalf : 1 / 2 ≤ |ψp (p 0) - ψp (p i)| := by
        have := le_abs_self (ψp (p 0) - ψp (p i)); linarith
      exact (by linarith : u₁ + u₂ ≤ 1 / 2).trans (hhalf.trans (hpref.trans hsub_sum))
  · -- Case 2: Every p i stays ≥ 3/4 from both poles, hence strictly on the A-side!
    push Not at hclose
    have hnot_pole : ∀ i : Fin (m + 1), p i ≠ vtxPt ym ∧ p i ≠ vtxPt yp := fun i => by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have h := (hclose i).1
        simp [ψm, he, vtxPt_apply_ne hK.ym_ne_yp.symm,
          cellDist_self (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self ym))] at h
        linarith
      · have h := (hclose i).2
        simp [ψp, he, vtxPt_apply_ne hK.ym_ne_yp,
          cellDist_self (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self yp))] at h
        linarith
    have hall_A : ∀ i : Fin (m + 1), ∃ u ∈ A, 0 < p i u := by
      intro i; induction i using Fin.induction with
      | zero =>
        rw [hp0]
        obtain ⟨u, _, hpu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cell_sum_pos hpA).ne'
        have huA : u ∈ A := hA (by by_contra h; exact hpu (hpA.2.1 u h))
        have hup : 0 < pA u := lt_of_le_of_ne (hpA.1 u) (Ne.symm hpu)
        refine ⟨u, huA, ?_⟩
        have huy : u ≠ yp := fun h => hK.yp_not.1 (h ▸ huA)
        simp only [z₁, sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vtxPt_apply_ne huy,
          mul_zero, zero_add]
        exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd₄p)) hup
      | succ j ih =>
        obtain ⟨u, huA, hup⟩ := ih
        obtain ⟨σ, hσ, ha, hb⟩ := hc j
        have huσ : u ∈ σ := by by_contra h; linarith [ha.2.1 u h]
        have hσA : σ ⊆ insert ym A ∨ σ ⊆ insert yp A := by
          rcases hK.split_face σ hσ with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exfalso; rcases Finset.mem_insert.mp (h huσ) with rfl | huB
            · exact hK.ym_not.1 huA
            · exact Finset.disjoint_left.mp hK.disjAB huA huB
          · exfalso; rcases Finset.mem_insert.mp (h huσ) with rfl | huB
            · exact hK.yp_not.1 huA
            · exact Finset.disjoint_left.mp hK.disjAB huA huB
        by_contra hno; push Not at hno
        rcases hσA with hsub | hsub
        · exact (hnot_pole j.succ).1 (eq_vtxPt_of_mem_singleton hK.diag ⟨hb.1, fun v hv => by
            have hvy : v ≠ ym := Finset.notMem_singleton.mp hv
            by_cases hvA : v ∈ A
            · exact le_antisymm (hno v hvA) (hb.1 v)
            · exact hb.2.1 v fun hm => (Finset.mem_insert.mp (hsub hm)).elim hvy hvA, hb.2.2⟩)
        · exact (hnot_pole j.succ).2 (eq_vtxPt_of_mem_singleton hK.diag ⟨hb.1, fun v hv => by
            have hvy : v ≠ yp := Finset.notMem_singleton.mp hv
            by_cases hvA : v ∈ A
            · exact le_antisymm (hno v hvA) (hb.1 v)
            · exact hb.2.1 v fun hm => (Finset.mem_insert.mp (hsub hm)).elim hvy hvA, hb.2.2⟩)
    have hstep_A : ∀ j : Fin m, ∃ τ ∈ K.faces, τ ⊆ A ∧
        ((p j.castSucc ∈ Cell K (insert ym τ) ∧ p j.succ ∈ Cell K (insert ym τ)) ∨
         (p j.castSucc ∈ Cell K (insert yp τ) ∧ p j.succ ∈ Cell K (insert yp τ))) := by
      intro j
      obtain ⟨σ, hσ, ha, hb⟩ := hc j
      obtain ⟨u, huA, hup⟩ := hall_A j.castSucc
      have huσ : u ∈ σ := by by_contra h; linarith [ha.2.1 u h]
      rcases hK.split_face σ hσ with h | h | h | h
      · have hue : u ∈ σ.erase ym := Finset.mem_erase.mpr
          ⟨fun he => hK.ym_not.1 (he ▸ huA), huσ⟩
        have hτA' : σ.erase ym ⊆ A := fun v hv =>
          (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hv))).resolve_left
            (Finset.mem_erase.mp hv).1
        have hsub' : σ ⊆ insert ym (σ.erase ym) := fun v hv => by
          by_cases hv' : v = ym <;> simp [hv', hv]
        exact ⟨σ.erase ym, hK.down σ hσ _ (Finset.erase_subset _ _) ⟨u, hue⟩, hτA',
          Or.inl ⟨cell_subset_of_subset K hsub' ha, cell_subset_of_subset K hsub' hb⟩⟩
      · have hue : u ∈ σ.erase yp := Finset.mem_erase.mpr
          ⟨fun he => hK.yp_not.1 (he ▸ huA), huσ⟩
        have hτA' : σ.erase yp ⊆ A := fun v hv =>
          (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hv))).resolve_left
            (Finset.mem_erase.mp hv).1
        have hsub' : σ ⊆ insert yp (σ.erase yp) := fun v hv => by
          by_cases hv' : v = yp <;> simp [hv', hv]
        exact ⟨σ.erase yp, hK.down σ hσ _ (Finset.erase_subset _ _) ⟨u, hue⟩, hτA',
          Or.inr ⟨cell_subset_of_subset K hsub' ha, cell_subset_of_subset K hsub' hb⟩⟩
      · exfalso; rcases Finset.mem_insert.mp (h huσ) with rfl | huB
        · exact hK.ym_not.1 huA
        · exact Finset.disjoint_left.mp hK.disjAB huA huB
      · exfalso; rcases Finset.mem_insert.mp (h huσ) with rfl | huB
        · exact hK.yp_not.1 huA
        · exact Finset.disjoint_left.mp hK.disjAB huA huB
    -- Find last index k with p k ym = 0 (note p 0 = z₁ has z₁ ym = 0)
    have hp0_ym : p 0 ym = 0 := by
      rw [hp0]; exact hz₁.2.1 ym (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp fun h =>
          hK.ym_not.1 (hA h))
    have hpl_yp : p (Fin.last m) yp = 0 := by
      rw [hpl]; exact hz₂.2.1 yp (fun hm =>
          (Finset.mem_insert.mp hm).elim hK.ym_ne_yp.symm fun h => hK.yp_not.1 (hA h))
    let S_idx : Finset (Fin (m + 1)) := Finset.univ.filter fun i => p i ym = 0
    have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0_ym⟩⟩
    let ks : Fin (m + 1) := S_idx.max' hS_ne
    have hks_ym : p ks ym = 0 := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
    have hgt_ym : ∀ i : Fin (m + 1), ks < i → 0 < p i ym := fun i hi => by
      have hne : p i ym ≠ 0 := fun h0 =>
        not_lt_of_ge (Finset.le_max' S_idx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)) hi
      have hi_pos : 0 < i.1 := Nat.lt_of_le_of_lt (Nat.zero_le ks.1) (Fin.lt_def.mp hi)
      obtain ⟨σ, _, _, hb⟩ := hc ⟨i.1 - 1, by omega⟩
      have heqi : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i := by ext; simp; omega
      rw [heqi] at hb
      exact lt_of_le_of_ne (hb.1 ym) hne.symm
    have hks_SA : ∃ τ ∈ K.faces, τ ⊆ A ∧ p ks ∈ Cell K τ := by
      by_cases hlast : ks.1 = m
      · have hkseq : ks = Fin.last m := Fin.ext hlast
        rw [hkseq] at hks_ym ⊢
        have hpm : p (Fin.last m) ∈ Cell K (insert ym τA) := hpl.symm ▸ hz₂
        refine ⟨τA, hτA, hA, ⟨hpm.1, fun u hu => ?_, hpm.2.2⟩⟩
        by_cases huy : u = ym
        · exact huy ▸ hks_ym
        · exact hpm.2.1 u (by simp [huy, hu])
      · obtain ⟨τ, hτ, hτs, hor⟩ := hstep_A ⟨ks.1, by omega⟩
        have hsucc_pos : 0 < p ⟨ks.1 + 1, by omega⟩ ym :=
          hgt_ym ⟨ks.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        rcases hor with ⟨ha, _⟩ | ⟨_, hb⟩
        · have ha' : p ks ∈ Cell K (insert ym τ) := ha
          exact ⟨τ, hτ, hτs, ⟨ha'.1, fun u hu => by
            by_cases h : u = ym
            · exact h ▸ hks_ym
            · exact ha'.2.1 u (by simp [h, hu]), ha'.2.2⟩⟩
        · exfalso
          have : p ⟨ks.1 + 1, by omega⟩ ym = 0 :=
            hb.2.1 ym (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp fun h =>
                hK.ym_not.1 (hτs h))
          linarith
    -- Define radial-projection potential ξ for prefix [0, ks]
    let cut : (U → ℝ) → U → ℝ := fun z u => if u = ym then 0 else z u
    let proj : (U → ℝ) → U → ℝ := fun z =>
      (1 / Real.sqrt (gramForm K (cut z) (cut z))) • cut z
    let ξ : (U → ℝ) → ℝ := fun z =>
      if z ym = 0 then cellDist K z (vtxPt yp) else cellDist K (proj z) (vtxPt yp)
    have hξ_step : ∀ j : Fin m, ξ (p j.succ) - ξ (p j.castSucc) ≤
        cellDist K (p j.castSucc) (p j.succ) := by
      intro j
      obtain ⟨τ, hτ, hτs, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hstep_A j
      · have hda : 3 / 4 ≤ cellDist K (p j.castSucc) (vtxPt ym) := by
          have h := (hclose j.castSucc).1
          have h0 : p j.castSucc yp = 0 :=
            ha.2.1 yp (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp.symm fun h =>
                hK.yp_not.1 (hτs h))
          simp only [ψm, h0, lt_irrefl, ↓reduceIte, le_min_iff] at h; exact h.2
        have hdb : 3 / 4 ≤ cellDist K (p j.succ) (vtxPt ym) := by
          have h := (hclose j.succ).1
          have h0 : p j.succ yp = 0 :=
            hb.2.1 yp (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp.symm fun h =>
                hK.yp_not.1 (hτs h))
          simp only [ψm, h0, lt_irrefl, ↓reduceIte, le_min_iff] at h; exact h.2
        have hproj_id : ∀ z ∈ Cell K (insert ym τ), z ym = 0 → proj z = z := fun z hz h0 => by
          have hcut : cut z = z :=
              by ext u; dsimp [cut]; split_ifs with h <;> [exact (h ▸ h0).symm; rfl]
          simp [proj, hcut, cell_norm hz]
        have hval : ∀ z ∈ Cell K (insert ym τ), ξ z = cellDist K (proj z) (vtxPt yp) :=
          fun z hz => by dsimp [ξ]; split_ifs with h0 <;> [rw [hproj_id z hz h0]; rfl]
        rw [hval _ hb, hval _ ha]
        exact (le_abs_self _).trans (bipSusp_proj_lip hK hτ hτs ha hb hda hdb).2.2
      · have ha0 : p j.castSucc ym = 0 :=
          ha.2.1 ym (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp fun h =>
              hK.ym_not.1 (hτs h))
        have hb0 : p j.succ ym = 0 :=
          hb.2.1 ym (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp fun h =>
              hK.ym_not.1 (hτs h))
        simp only [ξ, ha0, hb0, ↓reduceIte]
        have hins := (hK.susp τ hτ (Or.inl hτs)).2
        linarith [cellDist_triangle hK.sym (hK.pd _ hins) hb ha (vtxPt_mem_cell hK.diag
            (Finset.mem_insert_self _ _)),
          cellDist_symm hK.sym (p j.castSucc) (p j.succ)]
    have hsuff_step : ∀ j : Fin m, ks.1 ≤ j.1 →
        cellDist K (p j.castSucc) (vtxPt ym) - cellDist K (p j.succ) (vtxPt ym) ≤
          cellDist K (p j.castSucc) (p j.succ) := fun j hkj => by
      obtain ⟨τ, hτ, hτs, ⟨ha, hb⟩ | ⟨_, hb⟩⟩ := hstep_A j
      · have hins := (hK.susp τ hτ (Or.inl hτs)).1
        have htri := cellDist_triangle hK.sym (hK.pd _ hins) ha hb
          (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
        linarith
      · have hpos := hgt_ym j.succ (Fin.lt_def.mpr (Nat.lt_succ_of_le hkj))
        have h0 : p j.succ ym = 0 :=
          hb.2.1 ym (fun hm => (Finset.mem_insert.mp hm).elim hK.ym_ne_yp fun h =>
              hK.ym_not.1 (hτs h))
        linarith
    have hsplit : (∑ j : Fin m, cellDist K (p j.castSucc) (p j.succ)) =
        (∑ j : Fin ks.1, cellDist K (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) +
        (∑ j : Fin (m - ks.1),
          cellDist K (p ⟨ks.1 + j.1, by omega⟩) (p ⟨ks.1 + j.1 + 1, by omega⟩)) := by
      have hm_eq : m = ks.1 + (m - ks.1) := by omega
      rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_add]; congr 1
    have htel1 : ∀ n : ℕ, ∀ hn : n ≤ m,
        ξ (p ⟨n, by omega⟩) - ξ (p 0) ≤
          ∑ j : Fin n, cellDist K (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn; rw [Fin.sum_univ_castSucc]
        have h1 := ih (by omega)
        have h2 : ξ (p ⟨n + 1, by omega⟩) - ξ (p ⟨n, by omega⟩) ≤
            cellDist K (p ⟨n, by omega⟩) (p ⟨n + 1, by omega⟩) := hξ_step ⟨n, by omega⟩
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
    have htel2 : ∀ n : ℕ, ∀ hn : ks.1 + n ≤ m,
        cellDist K (p ks) (vtxPt ym) - cellDist K (p ⟨ks.1 + n, by omega⟩) (vtxPt ym) ≤
          ∑ j : Fin n, cellDist K (p ⟨ks.1 + j.1, by omega⟩) (p ⟨ks.1 + j.1 + 1, by omega⟩) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn; rw [Fin.sum_univ_castSucc]
        exact (sub_add_sub_cancel (cellDist K (p ks) (vtxPt ym))
          (cellDist K (p ⟨ks.1 + n, by omega⟩) (vtxPt ym))
          (cellDist K (p ⟨ks.1 + (n + 1), by omega⟩) (vtxPt ym))).symm.le.trans
          (add_le_add (ih (by omega))
            (hsuff_step ⟨ks.1 + n, by omega⟩ (Nat.le_add_right ks.1 n)))
    have h1 := htel1 ks.1 (Nat.le_of_lt_succ ks.2)
    have h2 := htel2 (m - ks.1) (by omega)
    have hξ0 : ξ (p 0) = d₄ - u₁ := by
      change (if p 0 ym = 0 then _ else _) = _
      rw [if_pos hp0_ym, hp0, hdz₁_yp]
    have hξks : ξ (p ks) = cellDist K (p ks) (vtxPt yp) := by simp [ξ, hks_ym]
    have hlast_eq : (⟨ks.1 + (m - ks.1), by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp; omega
    rw [show (⟨ks.1, by omega⟩ : Fin (m + 1)) = ks from rfl, hξks, hξ0] at h1
    rw [hlast_eq, hpl, hdz₂_ym] at h2
    obtain ⟨τk, hτk, hτkA, hpks⟩ := hks_SA
    have hmin_ks := hminA τk hτk hτkA (p ks) hpks
    linarith [hsplit, hd₄_sym]

lemma bipSusp_arc_lower {U : Type*} [Fintype U] [DecidableEq U]
    {K : SphComplex U} {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp) :
    ∀ (y : U), (y = ym ∨ y = yp) → ∀ (τ : Finset U) (p : U → ℝ),
    τ ∈ K.faces → (τ ⊆ A ∨ τ ⊆ B) → p ∈ Cell K τ →
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 →
      ∀ r ∈ ChainLengths K p (sphArc p (vtxPt y) (cellDist K p (vtxPt y)) v), v ≤ r) →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ cellDist K p (vtxPt y) → v - u ≤ 1 / 8 →
    ∀ r ∈ ChainLengths K (sphArc p (vtxPt y) (cellDist K p (vtxPt y)) u)
      (sphArc p (vtxPt y) (cellDist K p (vtxPt y)) v), v - u ≤ r := by
  intro y hy τ p hτ hτAB hp hnear0 u v hu huv hv hvu r hr
  set d := cellDist K p (vtxPt y)
  have hdb := bipSusp_eq_dist_bounds hK hτ hτAB hp hy
  set M := Real.pi / 2 - 1 / 50
  have hdp : d < Real.pi := by linarith [hdb.2.2, Real.pi_gt_three]
  have hd0 : 0 < d := by dsimp only [d, M] at *; linarith [hdb.2.1, Real.pi_gt_three]
  by_cases hdu : u < d - M
  · have hv4 : v ≤ 1 / 4 := by dsimp [M] at hdu; linarith [hdb.2.2]
    have hins : insert y τ ∈ K.faces := by
      rcases hy with rfl | rfl <;> [exact (hK.susp τ hτ hτAB).1; exact (hK.susp τ hτ hτAB).2]
    have hpre := chainLengths_single hins
      (cell_subset_of_subset K (Finset.subset_insert _ _) hp)
      (sphArc_mem_cell hK.sym (hK.pd _ hins)
        (cell_subset_of_subset K (Finset.subset_insert _ _) hp)
        (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl hd0 hdp hu (huv.trans hv))
    rw [cellDist_sphArc_left hK.sym (hK.pd _ hins)
      (cell_subset_of_subset K (Finset.subset_insert _ _) hp)
      (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl hd0 hdp hu (huv.trans hv)] at hpre
    linarith [hnear0 v (hu.trans huv) hv4 (u + r) (chainLengths_add hpre hr)]
  · have hduM : d - u ≤ M := by linarith
    set y' := if y = ym then yp else ym
    have hyy' : y' ≠ y := by rcases hy with rfl | rfl <;> simp [y', hK.ym_ne_yp, hK.ym_ne_yp.symm]
    have hy'_or : y' = ym ∨ y' = yp := by rcases hy with rfl | rfl <;> simp [y']
    let ψ : (U → ℝ) → ℝ := fun z => if 0 < z y' then M else min M (cellDist K z (vtxPt y))
    have hψ_step : ∀ σ ∈ K.faces, ∀ x ∈ Cell K σ, ∀ w ∈ Cell K σ,
        ψ x - ψ w ≤ cellDist K x w := by
      intro σ hσ x hx w hw
      have hsp : (∃ S', (S' = A ∨ S' = B) ∧ σ ⊆ insert y S') ∨
          (∃ S', (S' = A ∨ S' = B) ∧ σ ⊆ insert y' S') := by
        rcases hy with rfl | rfl <;> simp only [y', ↓reduceIte, hK.ym_ne_yp.symm] <;>
          rcases hK.split_face σ hσ with h | h | h | h
        · exact Or.inl ⟨A, Or.inl rfl, h⟩
        · exact Or.inr ⟨A, Or.inl rfl, h⟩
        · exact Or.inl ⟨B, Or.inr rfl, h⟩
        · exact Or.inr ⟨B, Or.inr rfl, h⟩
        · exact Or.inr ⟨A, Or.inl rfl, h⟩
        · exact Or.inl ⟨A, Or.inl rfl, h⟩
        · exact Or.inr ⟨B, Or.inr rfl, h⟩
        · exact Or.inl ⟨B, Or.inr rfl, h⟩
      rcases hsp with ⟨S', hS', hsub⟩ | ⟨S', hS', hsub⟩
      · have hno : ∀ z ∈ Cell K σ, ¬ (0 < z y') := fun z hz hpos => by
          have := hz.2.1 y' fun hm => (Finset.mem_insert.mp (hsub hm)).elim hyy' fun h => by
            rcases hS' with rfl | rfl <;> rcases hy'_or with h' | h'
            · exact hK.ym_not.1 (h' ▸ h)
            · exact hK.yp_not.1 (h' ▸ h)
            · exact hK.ym_not.2 (h' ▸ h)
            · exact hK.yp_not.2 (h' ▸ h)
          linarith
        simp only [ψ, hno x hx, hno w hw, ↓reduceIte]
        set τ' := σ.erase y
        by_cases hτe : τ'.Nonempty
        · have hτ'AB : τ' ⊆ A ∨ τ' ⊆ B := by
            have hs : τ' ⊆ S' := fun q hq =>
              (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hq))).resolve_left
                (Finset.mem_erase.mp hq).1
            rcases hS' with rfl | rfl <;> [exact Or.inl hs; exact Or.inr hs]
          have hτ'f := hK.down σ hσ τ' (Finset.erase_subset y σ) hτe
          have hins : insert y τ' ∈ K.faces := by
            rcases hy with rfl | rfl
            · exact (hK.susp τ' hτ'f hτ'AB).1
            · exact (hK.susp τ' hτ'f hτ'AB).2
          have hs' : σ ⊆ insert y τ' := fun q hq => by by_cases h : q = y <;> simp [τ', h, hq]
          have htri := cellDist_triangle hK.sym (hK.pd _ hins)
            (cell_subset_of_subset K hs' hx) (cell_subset_of_subset K hs' hw)
            (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _))
          rcases le_total M (cellDist K x (vtxPt y)) with h1 | h1 <;>
            rcases le_total M (cellDist K w (vtxPt y)) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2]; linarith [cellDist_nonneg K x w]
          · rw [min_eq_left h1, min_eq_right h2]; linarith
          · rw [min_eq_right h1, min_eq_left h2]; linarith [cellDist_nonneg K x w]
          · rw [min_eq_right h1, min_eq_right h2]; linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hτe
          have h1 : σ ⊆ {y} := fun q hq => by
            by_cases h : q = y
            · simp [h]
            · have hm : q ∈ τ' := Finset.mem_erase.mpr ⟨h, hq⟩
              rw [hτe] at hm; exact absurd hm (Finset.notMem_empty q)
          rw [eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K h1 hx),
            eq_vtxPt_of_mem_singleton hK.diag (cell_subset_of_subset K h1 hw), sub_self]
          exact cellDist_nonneg _ _ _
      · have hval : ∀ z ∈ Cell K σ, ψ z = M := fun z hz => by
          dsimp [ψ]; split_ifs with hpos
          · rfl
          · have hz0 : z y' = 0 := le_antisymm (not_lt.mp hpos) (hz.1 y')
            have hze : z ∈ Cell K (σ.erase y') := ⟨hz.1, fun q hq => by
              by_cases h : q = y'
              · exact h ▸ hz0
              · exact hz.2.1 q fun hm => hq (Finset.mem_erase.mpr ⟨h, hm⟩), hz.2.2⟩
            obtain ⟨u₀, _, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cell_sum_pos hze).ne'
            have hu₀e : u₀ ∈ σ.erase y' := by by_contra h; exact hu₀ (hze.2.1 u₀ h)
            have hτ'f := hK.down σ hσ _ (Finset.erase_subset _ _) ⟨u₀, hu₀e⟩
            have hτ'AB : σ.erase y' ⊆ A ∨ σ.erase y' ⊆ B := by
              have hs : σ.erase y' ⊆ S' := fun q hq =>
                (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hq))).resolve_left
                  (Finset.mem_erase.mp hq).1
              rcases hS' with rfl | rfl <;> [exact Or.inl hs; exact Or.inr hs]
            exact min_eq_left (bipSusp_eq_dist_bounds hK hτ'f hτ'AB hze hy).2.1
        rw [hval x hx, hval w hw, sub_self]; exact cellDist_nonneg _ _ _
    rcases hr with ⟨m, q, hq0, hql, hcq, rfl⟩
    have htel : ψ (q 0) - ψ (q (Fin.last m)) ≤
        ∑ j : Fin m, cellDist K (q j.castSucc) (q j.succ) := by
      clear hq0 hql
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        obtain ⟨σ, hσ, ha, hb⟩ := hcq (Fin.last m)
        have h1 := ih (fun i => q i.castSucc) (fun j => hcq j.castSucc)
        have h2 := hψ_step σ hσ _ ha _ hb
        have he0 : q (Fin.castSucc (0 : Fin (m + 1))) = q 0 := rfl
        have hel : q (Fin.castSucc (Fin.last m)) = q (Fin.last m).castSucc := rfl
        have hes : q (Fin.last m).succ = q (Fin.last (m + 1)) := rfl
        have hsc : ∀ j : Fin m, j.succ.castSucc = j.castSucc.succ := fun _ => rfl
        simp_rw [hsc] at h1; rw [he0, hel] at h1; rw [hes] at h2 ⊢; linarith
    have hins : insert y τ ∈ K.faces := by
      rcases hy with rfl | rfl <;> [exact (hK.susp τ hτ hτAB).1; exact (hK.susp τ hτ hτAB).2]
    have hval_arc : ∀ t : ℝ, 0 ≤ t → t ≤ d → d - t ≤ M →
        ψ (sphArc p (vtxPt y) d t) = d - t := fun t ht0 htd hdtM => by
      have hc := sphArc_mem_cell hK.sym (hK.pd _ hins)
        (cell_subset_of_subset K (Finset.subset_insert _ _) hp)
        (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl hd0 hdp ht0 htd
      have h0 : sphArc p (vtxPt y) d t y' = 0 := hc.2.1 y' fun hm =>
        (Finset.mem_insert.mp hm).elim hyy' fun h => by
          rcases hτAB with hs | hs <;> rcases hy'_or with h' | h'
          · exact hK.ym_not.1 (h' ▸ hs h)
          · exact hK.yp_not.1 (h' ▸ hs h)
          · exact hK.ym_not.2 (h' ▸ hs h)
          · exact hK.yp_not.2 (h' ▸ hs h)
      dsimp only [ψ]
      rw [h0, if_neg (lt_irrefl 0),
        cellDist_sphArc_right hK.sym (hK.pd _ hins)
          (cell_subset_of_subset K (Finset.subset_insert _ _) hp)
          (vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)) rfl hd0 hdp ht0 htd,
        min_eq_right hdtM]
    rw [hq0, hql, hval_arc u hu (huv.trans hv) hduM,
      hval_arc v (hu.trans huv) hv (by linarith)] at htel
    linarith

lemma periodic_of_Icc {α : Type*} [TopologicalSpace α] {L : ℝ} (hL : 0 < L)
    (γ0 : ℝ → α) (hγ0_cont : ContinuousOn γ0 (Set.Icc 0 L))
    {p0 : α} (hγ0_end : γ0 0 = p0 ∧ γ0 L = p0) :
    let γ : ℝ → α := fun t => γ0 (t - (Int.floor (t / L) : ℝ) * L)
    (∀ t : ℝ, 0 ≤ t - (Int.floor (t / L) : ℝ) * L ∧ t - (Int.floor (t / L) : ℝ) * L < L) ∧
    (∀ t : ℝ, γ (t + L) = γ t) ∧
    (∀ s ∈ Set.Icc 0 L, γ s = γ0 s) ∧
    (∀ (n : ℤ) (t : ℝ), γ (t + (n : ℝ) * L) = γ t) ∧
    Continuous γ := by
  intro γ
  have hmod : ∀ t : ℝ, 0 ≤ t - (⌊t / L⌋ : ℝ) * L ∧ t - (⌊t / L⌋ : ℝ) * L < L := fun t =>
    ⟨sub_nonneg.mpr ((le_div_iff₀ hL).mp (Int.floor_le (t / L))),
     sub_lt_iff_lt_add.mpr (by
       have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L)); linarith)⟩
  have hγ_per : ∀ t : ℝ, γ (t + L) = γ t := fun t => by
    dsimp only [γ]
    have hfl : ⌊(t + L) / L⌋ = ⌊t / L⌋ + 1 := by
      rw [show (t + L) / L = t / L + 1 from by field_simp [hL.ne'], Int.floor_add_one]
    rw [hfl]; congr 1; push_cast; ring
  have hγ_eq : ∀ s ∈ Set.Icc 0 L, γ s = γ0 s := fun s hs => by
    by_cases hsL : s < L
    · have hf : ⌊s / L⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hs.1 hL.le,
          by simpa using (div_lt_one hL).mpr hsL⟩
      dsimp only [γ]; rw [hf]; simp
    · have hseq : s = L := le_antisymm hs.2 (not_lt.mp hsL)
      subst s; rw [show γ L = γ (0 + L) from by simp, hγ_per,
        show γ 0 = γ0 0 from by simp [γ], hγ0_end.1, hγ0_end.2]
  have hγ_per_int : ∀ n : ℤ, ∀ t : ℝ, γ (t + n * L) = γ t := periodic_int hγ_per
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]; intro t
    set k := ⌊t / L⌋
    set r := t - (k : ℝ) * L
    have hr := hmod t
    by_cases hr0 : 0 < r
    · have heq : γ =ᶠ[nhds t] fun x => γ0 (x - (k : ℝ) * L) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo ((k : ℝ) * L) (((k : ℝ) + 1) * L)
          from ⟨by linarith [hr.1], by linarith [hr.2]⟩)] with x hx
        rw [show γ x = γ ((x - (k : ℝ) * L) + k * L) from by congr 1; ring,
          hγ_per_int k, hγ_eq _ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      have hca : ContinuousAt (fun x => γ0 (x - (k : ℝ) * L)) t :=
        ContinuousAt.comp (g := γ0) (f := fun x => x - (k : ℝ) * L)
          (hγ0_cont.continuousAt (Icc_mem_nhds hr0 hr.2))
          (continuous_id.sub continuous_const).continuousAt
      exact hca.congr heq.symm
    · have hreq : r = 0 := le_antisymm (not_lt.mp hr0) hr.1
      have hteq : t = (k : ℝ) * L := by linarith
      let glue : ℝ → α := fun u => if 0 ≤ u then γ0 u else γ0 (u + L)
      have hglue : ContinuousAt glue 0 := by
        have h1 : ContinuousWithinAt γ0 (Set.Ici 0) 0 :=
          (hγ0_cont.continuousWithinAt ⟨le_rfl, hL.le⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE hL)
        have h2 : ContinuousWithinAt (fun u => γ0 (u + L)) (Set.Iic 0) 0 := by
          have hc : ContinuousWithinAt γ0 (Set.Iic L) L :=
            (hγ0_cont.continuousWithinAt ⟨hL.le, le_rfl⟩).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsLE hL)
          have hadd : ContinuousWithinAt (fun u : ℝ => u + L) (Set.Iic 0) 0 :=
            (continuous_id.add continuous_const).continuousWithinAt
          exact ContinuousWithinAt.comp (g := γ0) (f := fun u : ℝ => u + L)
            (by simpa using hc) hadd (fun u (hu : u ≤ 0) => show u + L ≤ L by linarith)
        have h1' : ContinuousWithinAt glue (Set.Ici 0) 0 :=
          h1.congr (fun u (hu : 0 ≤ u) => if_pos hu) (if_pos le_rfl)
        have h2' : ContinuousWithinAt glue (Set.Iic 0) 0 :=
          h2.congr (fun u hu => by
            by_cases h0 : u = 0
            · subst u; dsimp only [glue]; rw [if_pos le_rfl, zero_add, hγ0_end.1, hγ0_end.2]
            · exact if_neg fun h => h0 (le_antisymm hu h))
            (by dsimp only [glue]; rw [if_pos le_rfl, zero_add, hγ0_end.1, hγ0_end.2])
        exact continuousAt_iff_continuous_left_right.mpr ⟨h2', h1'⟩
      have heq : γ =ᶠ[nhds t] fun x => glue (x - t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (t - L) (t + L)
          from ⟨by linarith, by linarith⟩)] with x hx
        dsimp [glue]; split_ifs with hxt
        · rw [show γ x = γ ((x - t) + k * L) from by rw [hteq]; congr 1; ring,
            hγ_per_int k, hγ_eq _ ⟨hxt, by linarith [hx.2]⟩]
        · rw [show γ x = γ ((x - t + L) + (k - 1 : ℤ) * L) from by
              rw [hteq]; push_cast; congr 1; ring,
            hγ_per_int (k - 1), hγ_eq _ ⟨by linarith [hx.1], by linarith⟩]
      have hca : ContinuousAt (fun x => glue (x - t)) t :=
        ContinuousAt.comp (g := glue) (f := fun x => x - t)
          (by rw [sub_self]; exact hglue) (continuous_id.sub continuous_const).continuousAt
      exact hca.congr heq.symm
  exact ⟨hmod, hγ_per, hγ_eq, hγ_per_int, hγ_cont⟩

lemma closedGeodesic_of_short {U : Type*} [Fintype U] {K : SphComplex U} {L : ℝ} {γ : ℝ → U → ℝ}
    (hγ_cont : Continuous γ) (hγ_carr : ∀ t : ℝ, γ t ∈ Carrier K)
    (hγ_per : ∀ t : ℝ, γ (t + L) = γ t)
    (hshort_le : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / 4 →
      ∃ s ∈ ChainLengths K (γ a) (γ b), s ≤ b - a)
    (hshort_ge : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / 8 →
      ∀ s ∈ ChainLengths K (γ a) (γ b), b - a ≤ s)
    (hsym : ∀ u v : U, K.len u v = K.len v u) :
    IsClosedGeodesic K L γ := by
  refine ⟨hγ_cont, hγ_carr, hγ_per, fun t => ⟨1 / 16, by norm_num, fun s₁ s₂ h1 h2 => ?_⟩⟩
  have b1 := abs_lt.mp h1; have b2 := abs_lt.mp h2
  rcases le_total s₁ s₂ with hle | hle
  · obtain ⟨s, hs, hup⟩ := hshort_le s₁ s₂ hle (by linarith)
    refine ⟨⟨s, hs⟩, ?_⟩
    rw [abs_of_nonpos (by linarith), neg_sub]
    exact le_antisymm ((csInf_le (bddBelow_chainLengths _ _ _) hs).trans hup)
      (le_csInf ⟨s, hs⟩ (hshort_ge s₁ s₂ hle (by linarith)))
  · obtain ⟨s, hs, hup⟩ := hshort_le s₂ s₁ hle (by linarith)
    refine ⟨⟨s, chainLengths_symm_mem hsym hs⟩, ?_⟩
    rw [sphDist_symm hsym, abs_of_nonneg (by linarith)]
    exact le_antisymm ((csInf_le (bddBelow_chainLengths _ _ _) hs).trans hup)
      (le_csInf ⟨s, hs⟩ (hshort_ge s₂ s₁ hle (by linarith)))

lemma fourCycle_contOn {U : Type*} {p₀ p₁ p₂ p₃ : U → ℝ} {d₁ d₂ d₃ d₄ L : ℝ}
    (hd2 : 0 < d₂) (hd3 : 0 < d₃)
    (hs1 : Real.sin d₁ ≠ 0) (hs2 : Real.sin d₂ ≠ 0)
    (hs3 : Real.sin d₃ ≠ 0) (hs4 : Real.sin d₄ ≠ 0) :
    ContinuousOn (fun s : ℝ =>
      if s ≤ d₁ then sphArc p₀ p₁ d₁ s
      else if s ≤ d₁ + d₂ then sphArc p₁ p₂ d₂ (s - d₁)
      else if s ≤ d₁ + d₂ + d₃ then sphArc p₂ p₃ d₃ (s - d₁ - d₂)
      else sphArc p₃ p₀ d₄ (s - d₁ - d₂ - d₃)) (Set.Icc 0 L) := by
  have hc12 : Continuous (fun s =>
      if s ≤ d₁ then sphArc p₀ p₁ d₁ s else sphArc p₁ p₂ d₂ (s - d₁)) :=
    Continuous.if_le (continuous_sphArc _ _ _)
      ((continuous_sphArc _ _ _).comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun s hs => by
        subst s; simp [sphArc_end _ _ hs1, sphArc_zero _ _ hs2]
  have hc123 : Continuous (fun s =>
      if s ≤ d₁ + d₂ then (if s ≤ d₁ then sphArc p₀ p₁ d₁ s else sphArc p₁ p₂ d₂ (s - d₁))
      else sphArc p₂ p₃ d₃ (s - d₁ - d₂)) :=
    Continuous.if_le hc12
      ((continuous_sphArc _ _ _).comp ((continuous_id.sub continuous_const).sub continuous_const))
      continuous_id continuous_const fun s hs => by
        subst s; rw [if_neg (by linarith : ¬ (d₁ + d₂ ≤ d₁))]
        simp [sphArc_end _ _ hs2, sphArc_zero _ _ hs3, add_sub_cancel_left]
  have hc4 : Continuous (fun s => sphArc p₃ p₀ d₄ (s - d₁ - d₂ - d₃)) :=
    (continuous_sphArc p₃ p₀ d₄).comp
      (((continuous_id.sub continuous_const).sub continuous_const).sub continuous_const)
  refine (Continuous.congr (Continuous.if_le hc123 hc4
      continuous_id continuous_const fun s hs => by
        change s = d₁ + d₂ + d₃ at hs
        rw [hs, if_neg (by linarith : ¬ (d₁ + d₂ + d₃ ≤ d₁ + d₂)),
          show d₁ + d₂ + d₃ - d₁ - d₂ = d₃ from by ring, sub_self,
          sphArc_end p₂ p₃ hs3, sphArc_zero p₃ p₀ hs4]) fun s => ?_).continuousOn
  dsimp only [id]
  by_cases h1 : s ≤ d₁
  · rw [if_pos (by linarith : s ≤ d₁ + d₂ + d₃), if_pos (by linarith : s ≤ d₁ + d₂), if_pos h1,
      if_pos h1]
  · by_cases h2 : s ≤ d₁ + d₂
    · rw [if_pos (by linarith : s ≤ d₁ + d₂ + d₃), if_pos h2, if_neg h1, if_neg h1, if_pos h2]
    · by_cases h3 : s ≤ d₁ + d₂ + d₃
      · rw [if_pos h3, if_neg h2, if_neg h1, if_neg h2, if_pos h3]
      · rw [if_neg h3, if_neg h1, if_neg h2, if_neg h3]

lemma fourCycle_short_le {U : Type*} [Fintype U] {K : SphComplex U}
    (hsym : ∀ u v : U, K.len u v = K.len v u)
    (hpd : ∀ σ ∈ K.faces, (gramMatrix K σ).PosDef)
    {p₀ p₁ p₂ p₃ : U → ℝ} {σ₁ σ₂ σ₃ σ₄ : Finset U}
    (hf1 : σ₁ ∈ K.faces) (hf2 : σ₂ ∈ K.faces) (hf3 : σ₃ ∈ K.faces) (hf4 : σ₄ ∈ K.faces)
    (h01 : p₀ ∈ Cell K σ₁) (h11 : p₁ ∈ Cell K σ₁)
    (h12 : p₁ ∈ Cell K σ₂) (h22 : p₂ ∈ Cell K σ₂)
    (h23 : p₂ ∈ Cell K σ₃) (h33 : p₃ ∈ Cell K σ₃)
    (h34 : p₃ ∈ Cell K σ₄) (h04 : p₀ ∈ Cell K σ₄)
    (hd_lo : 1 < cellDist K p₀ p₁ ∧ 1 < cellDist K p₁ p₂ ∧
      1 < cellDist K p₂ p₃ ∧ 1 < cellDist K p₃ p₀)
    (hd_hi : cellDist K p₀ p₁ < Real.pi ∧ cellDist K p₁ p₂ < Real.pi ∧
      cellDist K p₂ p₃ < Real.pi ∧ cellDist K p₃ p₀ < Real.pi)
    {γ0 γ : ℝ → U → ℝ} {L : ℝ}
    (hL_def : L = cellDist K p₀ p₁ + cellDist K p₁ p₂ + cellDist K p₂ p₃ + cellDist K p₃ p₀)
    (hγ0_def : γ0 = fun s =>
      if s ≤ cellDist K p₀ p₁ then sphArc p₀ p₁ (cellDist K p₀ p₁) s
      else if s ≤ cellDist K p₀ p₁ + cellDist K p₁ p₂ then
        sphArc p₁ p₂ (cellDist K p₁ p₂) (s - cellDist K p₀ p₁)
      else if s ≤ cellDist K p₀ p₁ + cellDist K p₁ p₂ + cellDist K p₂ p₃ then
        sphArc p₂ p₃ (cellDist K p₂ p₃) (s - cellDist K p₀ p₁ - cellDist K p₁ p₂)
      else sphArc p₃ p₀ (cellDist K p₃ p₀)
        (s - cellDist K p₀ p₁ - cellDist K p₁ p₂ - cellDist K p₂ p₃))
    (hγ0_end : γ0 0 = p₀ ∧ γ0 L = p₀)
    (hmod : ∀ t : ℝ, 0 ≤ t - (Int.floor (t / L) : ℝ) * L ∧ t - (Int.floor (t / L) : ℝ) * L < L)
    (hγ_eq : ∀ s ∈ Set.Icc 0 L, γ s = γ0 s)
    (hγ_per_int : ∀ (n : ℤ) (t : ℝ), γ (t + (n : ℝ) * L) = γ t)
    (a b : ℝ) (hab : a ≤ b) (hba : b - a ≤ 1 / 4) :
    ∃ s ∈ ChainLengths K (γ a) (γ b), s ≤ b - a := by
  set d₁ := cellDist K p₀ p₁; set d₂ := cellDist K p₁ p₂
  set d₃ := cellDist K p₂ p₃; set d₄ := cellDist K p₃ p₀
  have hL : 0 < L := by linarith [hL_def, hd_lo.1, hd_lo.2.1, hd_lo.2.2.1, hd_lo.2.2.2]
  have hs2 : Real.sin d₂ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.1).ne'
  have hs3 : Real.sin d₃ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.2.1).ne'
  have hs4 : Real.sin d₄ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.2.2).ne'
  have hjoin : ∀ {x y z : U → ℝ} {c₁ c₂ : ℝ},
      (∃ s ∈ ChainLengths K x y, s ≤ c₁) → (∃ s ∈ ChainLengths K y z, s ≤ c₂) →
      ∃ s ∈ ChainLengths K x z, s ≤ c₁ + c₂ := by
    rintro x y z c₁ c₂ ⟨s₁, h1, l1⟩ ⟨s₂, h2, l2⟩
    exact ⟨s₁ + s₂, chainLengths_add h1 h2, add_le_add l1 l2⟩
  have harc1 : ∀ {σ : Finset U} {x y : U → ℝ} {d u v : ℝ},
      σ ∈ K.faces → x ∈ Cell K σ → y ∈ Cell K σ → cellDist K x y = d →
      0 < d → d < Real.pi → 0 ≤ u → u ≤ v → v ≤ d →
      ∃ s ∈ ChainLengths K (sphArc x y d u) (sphArc x y d v), s ≤ v - u := by
    intro σ x y d u v hσ hx hy hd hd0 hdpi hu huv hv
    refine ⟨cellDist K (sphArc x y d u) (sphArc x y d v),
      chainLengths_single hσ
        (sphArc_mem_cell hsym (hpd σ hσ) hx hy hd.symm hd0 hdpi hu (huv.trans hv))
        (sphArc_mem_cell hsym (hpd σ hσ) hx hy hd.symm hd0 hdpi (hu.trans huv) hv), ?_⟩
    rw [cellDist_sphArc hsym (hpd σ hσ) hx hy hd.symm hd0 hdpi
      hu (huv.trans hv) (hu.trans huv) hv, abs_of_nonpos (by linarith), neg_sub]
  have hstep : ∀ {a₀ a₁ a₂ : ℝ},
      (∀ u v, a₀ ≤ u → u ≤ v → v ≤ a₁ → ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u) →
      (∀ u v, a₁ ≤ u → u ≤ v → v ≤ a₂ → ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u) →
      ∀ u v, a₀ ≤ u → u ≤ v → v ≤ a₂ → ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u := by
    intro a₀ a₁ a₂ H1 H2 u v hu huv hv
    by_cases hv1 : v ≤ a₁
    · exact H1 u v hu huv hv1
    · by_cases hu1 : a₁ ≤ u
      · exact H2 u v hu1 huv hv
      · obtain ⟨s, hs, hl⟩ := hjoin (H1 u a₁ hu (by linarith) le_rfl)
          (H2 a₁ v le_rfl (by linarith) hv)
        exact ⟨s, hs, by linarith⟩
  have hseg1 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ d₁ → ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u := by
    intro u v hu huv hv
    have hg : ∀ w ≤ d₁, γ0 w = sphArc p₀ p₁ d₁ w := fun w hw => by rw [hγ0_def]; exact if_pos hw
    rw [hg u (huv.trans hv), hg v hv]
    exact harc1 hf1 h01 h11 rfl (by linarith) hd_hi.1 hu huv hv
  have hseg2 : ∀ u v, d₁ ≤ u → u ≤ v → v ≤ d₁ + d₂ →
      ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u := by
    intro u v hu huv hv
    have hg : ∀ w, d₁ ≤ w → w ≤ d₁ + d₂ → γ0 w = sphArc p₁ p₂ d₂ (w - d₁) := fun w h1 h2 => by
      rw [hγ0_def]; dsimp only; by_cases he : w ≤ d₁
      · have hw : w = d₁ := le_antisymm he h1
        rw [if_pos he, hw, sub_self, sphArc_end _ _
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.1).ne', sphArc_zero _ _ hs2]
      · rw [if_neg he, if_pos h2]
    rw [hg u hu (huv.trans hv), hg v (hu.trans huv) hv]
    obtain ⟨s, hs, hl⟩ := harc1 (u := u - d₁) (v := v - d₁) hf2 h12 h22 rfl
      (by linarith) hd_hi.2.1 (by linarith) (by linarith) (by linarith)
    exact ⟨s, hs, by linarith⟩
  have hseg3 : ∀ u v, d₁ + d₂ ≤ u → u ≤ v → v ≤ d₁ + d₂ + d₃ →
      ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u := by
    intro u v hu huv hv
    have hg : ∀ w, d₁ + d₂ ≤ w → w ≤ d₁ + d₂ + d₃ → γ0 w = sphArc p₂ p₃ d₃ (w - d₁ - d₂) :=
      fun w h1 h2 => by
        rw [hγ0_def]; dsimp only; rw [if_neg (by linarith : ¬ (w ≤ d₁))]
        by_cases he : w ≤ d₁ + d₂
        · rw [if_pos he, show w = d₁ + d₂ from le_antisymm he h1, add_sub_cancel_left,
            sub_self, sphArc_end _ _ hs2, sphArc_zero _ _ hs3]
        · rw [if_neg he, if_pos h2]
    rw [hg u hu (huv.trans hv), hg v (hu.trans huv) hv]
    obtain ⟨s, hs, hl⟩ := harc1 (u := u - d₁ - d₂) (v := v - d₁ - d₂) hf3 h23 h33 rfl
      (by linarith) hd_hi.2.2.1 (by linarith) (by linarith) (by linarith)
    exact ⟨s, hs, by linarith⟩
  have hseg4 : ∀ u v, d₁ + d₂ + d₃ ≤ u → u ≤ v → v ≤ L →
      ∃ s ∈ ChainLengths K (γ0 u) (γ0 v), s ≤ v - u := by
    intro u v hu huv hv
    have hg : ∀ w, d₁ + d₂ + d₃ ≤ w → γ0 w = sphArc p₃ p₀ d₄ (w - d₁ - d₂ - d₃) := fun w h1 => by
      rw [hγ0_def]; dsimp only
      rw [if_neg (by linarith : ¬ (w ≤ d₁)), if_neg (by linarith : ¬ (w ≤ d₁ + d₂))]
      by_cases he : w ≤ d₁ + d₂ + d₃
      · rw [if_pos he, show w = d₁ + d₂ + d₃ from le_antisymm he h1,
          show d₁ + d₂ + d₃ - d₁ - d₂ = d₃ from by ring, sub_self,
          sphArc_end _ _ hs3, sphArc_zero _ _ hs4]
      · rw [if_neg he]
    rw [hg u hu, hg v (hu.trans huv)]
    obtain ⟨s, hs, hl⟩ := harc1 (u := u - d₁ - d₂ - d₃) (v := v - d₁ - d₂ - d₃)
      hf4 h34 h04 rfl (by linarith) hd_hi.2.2.2 (by linarith) (by linarith)
      (by linarith [hL_def])
    exact ⟨s, hs, by linarith⟩
  have hlip := hstep (hstep hseg1 hseg2) (hstep hseg3 hseg4)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, chainLengths_refl K (γ a), by simp⟩
  set k := Int.floor (a / L)
  set r₁ := a - (k : ℝ) * L
  set r₂ := r₁ + (b - a)
  have hr₁ := hmod a
  have hg1 : γ a = γ r₁ := by
    conv_lhs => rw [show a = r₁ + (k : ℝ) * L from by dsimp [r₁]; ring]
    exact hγ_per_int k r₁
  have hg2 : γ b = γ r₂ := by
    conv_lhs => rw [show b = r₂ + (k : ℝ) * L from by dsimp [r₁, r₂]; ring]
    exact hγ_per_int k r₂
  rw [hg1, hg2]
  by_cases hr₂L : r₂ ≤ L
  · rw [hγ_eq r₁ ⟨hr₁.1, hr₁.2.le⟩, hγ_eq r₂ ⟨by linarith [hr₁.1], hr₂L⟩]
    obtain ⟨s, hs, hl⟩ := hlip r₁ r₂ hr₁.1 (by linarith) hr₂L
    exact ⟨s, hs, by linarith⟩
  · have e1 := hlip r₁ L hr₁.1 hr₁.2.le le_rfl
    have e2 := hlip 0 (r₂ - L) le_rfl (by linarith) (by linarith)
    rw [← hγ_eq r₁ ⟨hr₁.1, hr₁.2.le⟩, hγ0_end.2, ← hγ0_end.1] at e1
    rw [show γ r₂ = γ ((r₂ - L) + (1 : ℤ) * L) from by push_cast; congr 1; ring,
      hγ_per_int 1, hγ_eq (r₂ - L) ⟨by linarith, by linarith⟩]
    obtain ⟨s, hs, hl⟩ := hjoin e1 e2
    exact ⟨s, hs, by linarith⟩

lemma bipSusp_exists_min {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    (S : Finset U) (v : U) (hSAB : S = A ∨ S = B) (hv : v ∈ S) :
    ∃ (τ : Finset U) (p : U → ℝ), τ ∈ K.faces ∧ τ ⊆ S ∧ p ∈ Cell K τ ∧
      ∀ τ' ∈ K.faces, τ' ⊆ S → ∀ x ∈ Cell K τ',
        cellDist K p (vtxPt ym) + cellDist K p (vtxPt yp) ≤
          cellDist K x (vtxPt ym) + cellDist K x (vtxPt yp) := by
  let g : (U → ℝ) → ℝ := fun x => cellDist K x (vtxPt ym) + cellDist K x (vtxPt yp)
  have hg_cont : Continuous g :=
    (continuous_cellDist_left K (vtxPt ym)).add (continuous_cellDist_left K (vtxPt yp))
  have hex_min : ∀ (S : Finset U) (v : U), (S = A ∨ S = B) → v ∈ S →
      ∃ (τ : Finset U) (p : U → ℝ), τ ∈ K.faces ∧ τ ⊆ S ∧ p ∈ Cell K τ ∧
        ∀ τ' ∈ K.faces, τ' ⊆ S → ∀ x ∈ Cell K τ', g p ≤ g x := by
    intro S v hS hv
    let EqS : Set (U → ℝ) := ⋃ τ ∈ (Finset.univ.powerset.filter
      fun τ : Finset U => τ ∈ K.faces ∧ τ ⊆ S), Cell K τ
    have hcomp : IsCompact EqS := (Finset.finite_toSet _).isCompact_biUnion fun τ hτ => by
      have ⟨hτf, hτS⟩ := (Finset.mem_filter.mp hτ).2
      refine isCompact_cell fun x hx u => ?_
      have h :=
          hK.eq_norm τ hτf (by rcases hS with rfl | rfl <;> [exact Or.inl hτS; exact Or.inr hτS])
        x hx.2.1
      rw [cell_norm hx, mul_one] at h
      have hle : x u ≤ ∑ w : U, |x w| := (le_abs_self _).trans
        (Finset.single_le_sum (fun w _ => abs_nonneg (x w)) (Finset.mem_univ u))
      have : ∑ w : U, |x w| ≤ 5 := by
        nlinarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => abs_nonneg (x w)]
      linarith
    have hv_mem : vtxPt v ∈ EqS := Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hK.sing v, Finset.singleton_subset_iff.mpr hv⟩)
      (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self v))
    obtain ⟨p, hpEq, hmin⟩ := hcomp.exists_isMinOn ⟨vtxPt v, hv_mem⟩ hg_cont.continuousOn
    simp only [EqS, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and] at hpEq
    obtain ⟨τ, ⟨hτf, hτS⟩, hpτ⟩ := hpEq
    refine ⟨τ, p, hτf, hτS, hpτ, fun τ' hτ'f hτ'S x hx => hmin (Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hτ'f, hτ'S⟩) hx)⟩
  exact hex_min S v hSAB hv

lemma sphArc_rev {U : Type*} (x y : U → ℝ) (d t : ℝ) :
    sphArc x y d t = sphArc y x d (d - t) := by
  ext u; simp only [sphArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel]; ring

lemma bipSusp_near_pair {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp) (hne_B : B.Nonempty)
    {τA : Finset U} (hτA : τA ∈ K.faces) (hτAs : τA ⊆ A) {pA : U → ℝ} (hpA : pA ∈ Cell K τA)
    (hminA : ∀ τ ∈ K.faces, τ ⊆ A → ∀ x ∈ Cell K τ,
      cellDist K pA (vtxPt ym) + cellDist K pA (vtxPt yp) ≤
        cellDist K x (vtxPt ym) + cellDist K x (vtxPt yp))
    (hs1 : Real.sin (cellDist K pA (vtxPt ym)) ≠ 0)
    (hs4 : Real.sin (cellDist K (vtxPt yp) pA) ≠ 0) :
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 →
      ∀ r ∈ ChainLengths K pA (sphArc pA (vtxPt ym) (cellDist K pA (vtxPt ym)) v), v ≤ r) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 →
      ∀ r ∈ ChainLengths K pA (sphArc pA (vtxPt yp) (cellDist K pA (vtxPt yp)) v), v ≤ r) := by
  set d₁ := cellDist K pA (vtxPt ym); set d₄ := cellDist K (vtxPt yp) pA
  refine ⟨fun v hv0 hv4 r hr => ?_, fun v hv0 hv4 r hr => ?_⟩
  · have hr1 : r ∈ ChainLengths K (sphArc (vtxPt yp) pA d₄ (d₄ - 0))
        (sphArc pA (vtxPt ym) d₁ v) := by rwa [sub_zero, sphArc_end (vtxPt yp) pA hs4]
    linarith [bipSusp_equator_dist_ge hK hne_B hτA hτAs hpA hminA
      le_rfl (by norm_num) hv0 hv4 hr1]
  · have hr' := chainLengths_symm_mem hK.sym hr
    rw [← cellDist_symm hK.sym (vtxPt yp) pA, sphArc_rev] at hr'
    have hr1 : r ∈ ChainLengths K (sphArc (vtxPt yp) pA d₄ (d₄ - v))
        (sphArc pA (vtxPt ym) d₁ 0) := by rwa [sphArc_zero pA (vtxPt ym) hs1]
    linarith [bipSusp_equator_dist_ge hK hne_B hτA hτAs hpA hminA
      hv0 hv4 le_rfl (by norm_num) hr1]

lemma fourCycle_mem_carrier {U : Type*} [Fintype U] {K : SphComplex U}
    (hsym : ∀ u v : U, K.len u v = K.len v u) (hpd : ∀ σ ∈ K.faces, (gramMatrix K σ).PosDef)
    {p₀ p₁ p₂ p₃ : U → ℝ} {σ₁ σ₂ σ₃ σ₄ : Finset U}
    (hf1 : σ₁ ∈ K.faces) (hf2 : σ₂ ∈ K.faces) (hf3 : σ₃ ∈ K.faces) (hf4 : σ₄ ∈ K.faces)
    (h01 : p₀ ∈ Cell K σ₁) (h11 : p₁ ∈ Cell K σ₁)
    (h12 : p₁ ∈ Cell K σ₂) (h22 : p₂ ∈ Cell K σ₂)
    (h23 : p₂ ∈ Cell K σ₃) (h33 : p₃ ∈ Cell K σ₃)
    (h34 : p₃ ∈ Cell K σ₄) (h04 : p₀ ∈ Cell K σ₄)
    (hd_lo : 1 < cellDist K p₀ p₁ ∧ 1 < cellDist K p₁ p₂ ∧
      1 < cellDist K p₂ p₃ ∧ 1 < cellDist K p₃ p₀)
    (hd_hi : cellDist K p₀ p₁ < Real.pi ∧ cellDist K p₁ p₂ < Real.pi ∧
      cellDist K p₂ p₃ < Real.pi ∧ cellDist K p₃ p₀ < Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hsL : s < cellDist K p₀ p₁ + cellDist K p₁ p₂ + cellDist K p₂ p₃ + cellDist K p₃ p₀) :
    (if s ≤ cellDist K p₀ p₁ then sphArc p₀ p₁ (cellDist K p₀ p₁) s
     else if s ≤ cellDist K p₀ p₁ + cellDist K p₁ p₂ then
       sphArc p₁ p₂ (cellDist K p₁ p₂) (s - cellDist K p₀ p₁)
     else if s ≤ cellDist K p₀ p₁ + cellDist K p₁ p₂ + cellDist K p₂ p₃ then
       sphArc p₂ p₃ (cellDist K p₂ p₃) (s - cellDist K p₀ p₁ - cellDist K p₁ p₂)
     else sphArc p₃ p₀ (cellDist K p₃ p₀)
       (s - cellDist K p₀ p₁ - cellDist K p₁ p₂ - cellDist K p₂ p₃)) ∈ Carrier K := by
  split_ifs with h1 h2 h3
  · exact ⟨_, hf1, sphArc_mem_cell hsym (hpd _ hf1) h01 h11 rfl (by linarith) hd_hi.1 hs0 h1⟩
  · exact ⟨_, hf2, sphArc_mem_cell hsym (hpd _ hf2) h12 h22 rfl (by linarith) hd_hi.2.1
      (by linarith) (by linarith)⟩
  · exact ⟨_, hf3, sphArc_mem_cell hsym (hpd _ hf3) h23 h33 rfl (by linarith) hd_hi.2.2.1
      (by linarith) (by linarith)⟩
  · exact ⟨_, hf4, sphArc_mem_cell hsym (hpd _ hf4) h34 h04 rfl (by linarith) hd_hi.2.2.2
      (by linarith) (by linarith)⟩

lemma bipartite_susp_four_cycle_gt_two_pi {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    {A B : Finset U} {ym yp : U} (hK : IsBipSusp K A B ym yp)
    (hsys : HasSystoleGtTwoPi K) {a b : U} (ha : a ∈ A) (hb : b ∈ B) :
    2 * Real.pi < cellDist K (vtxPt a) (vtxPt ym) + cellDist K (vtxPt a) (vtxPt yp) +
      cellDist K (vtxPt b) (vtxPt ym) + cellDist K (vtxPt b) (vtxPt yp) := by
  have hex_min := bipSusp_exists_min hK
  obtain ⟨τA, pA, hτA, hτAs, hpA, hminA⟩ := hex_min A a (Or.inl rfl) ha
  obtain ⟨τB, pB, hτB, hτBs, hpB, hminB⟩ := hex_min B b (Or.inr rfl) hb
  set d₁ := cellDist K pA (vtxPt ym)
  set d₂ := cellDist K (vtxPt ym) pB
  set d₃ := cellDist K pB (vtxPt yp)
  set d₄ := cellDist K (vtxPt yp) pA
  have hd1b := bipSusp_eq_dist_bounds hK hτA (Or.inl hτAs) hpA (Or.inl rfl)
  have hd2b := bipSusp_eq_dist_bounds hK hτB (Or.inr hτBs) hpB (Or.inl rfl)
  have hd3b := bipSusp_eq_dist_bounds hK hτB (Or.inr hτBs) hpB (Or.inr rfl)
  have hd4b := bipSusp_eq_dist_bounds hK hτA (Or.inl hτAs) hpA (Or.inr rfl)
  have hd₂_eq : d₂ = cellDist K pB (vtxPt ym) := cellDist_symm hK.sym _ _
  have hd₄_eq : d₄ = cellDist K pA (vtxPt yp) := cellDist_symm hK.sym _ _
  have hd_lo : 1 < d₁ ∧ 1 < d₂ ∧ 1 < d₃ ∧ 1 < d₄ :=
    ⟨by linarith [hd1b.2.1, Real.pi_gt_three], by linarith [hd2b.2.1, hd₂_eq, Real.pi_gt_three],
     by linarith [hd3b.2.1, Real.pi_gt_three], by linarith [hd4b.2.1, hd₄_eq, Real.pi_gt_three]⟩
  have hd_hi : d₁ < Real.pi ∧ d₂ < Real.pi ∧ d₃ < Real.pi ∧ d₄ < Real.pi :=
    ⟨by linarith [hd1b.2.2, Real.pi_gt_three], by linarith [hd2b.2.2, hd₂_eq, Real.pi_gt_three],
     by linarith [hd3b.2.2, Real.pi_gt_three], by linarith [hd4b.2.2, hd₄_eq, Real.pi_gt_three]⟩
  set L := d₁ + d₂ + d₃ + d₄
  have hL : 0 < L := by linarith [hd_lo.1, hd_lo.2.1, hd_lo.2.2.1, hd_lo.2.2.2]
  have hs1 : Real.sin d₁ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.1).ne'
  have hs2 : Real.sin d₂ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.1).ne'
  have hs3 : Real.sin d₃ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.2.1).ne'
  have hs4 : Real.sin d₄ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hd_hi.2.2.2).ne'
  -- Build L-periodic 4-arc closed geodesic γ
  let γ0 : ℝ → U → ℝ := fun s =>
    if s ≤ d₁ then sphArc pA (vtxPt ym) d₁ s
    else if s ≤ d₁ + d₂ then sphArc (vtxPt ym) pB d₂ (s - d₁)
    else if s ≤ d₁ + d₂ + d₃ then sphArc pB (vtxPt yp) d₃ (s - d₁ - d₂)
    else sphArc (vtxPt yp) pA d₄ (s - d₁ - d₂ - d₃)
  have hγ0_cont : ContinuousOn γ0 (Set.Icc 0 L) :=
    fourCycle_contOn (by linarith [hd_lo.2.1]) (by linarith [hd_lo.2.2.1]) hs1 hs2 hs3 hs4
  have hγ0_end : γ0 0 = pA ∧ γ0 L = pA := by
    refine ⟨by dsimp only [γ0]; rw [if_pos (by linarith [hd_lo.1])]; exact sphArc_zero _ _ hs1, ?_⟩
    dsimp only [γ0]
    rw [if_neg (by dsimp only [L]; linarith), if_neg (by dsimp only [L]; linarith),
      if_neg (by dsimp only [L]; linarith),
      show L - d₁ - d₂ - d₃ = d₄ from by dsimp only [L]; ring]
    exact sphArc_end _ _ hs4
  let γ : ℝ → U → ℝ := fun t => γ0 (t - (Int.floor (t / L) : ℝ) * L)
  obtain ⟨hmod, hγ_per, hγ_eq, hγ_per_int, hγ_cont⟩ :=
    periodic_of_Icc hL γ0 hγ0_cont hγ0_end
  change ∀ s ∈ Set.Icc 0 L, γ s = γ0 s at hγ_eq
  change ∀ (n : ℤ) (t : ℝ), γ (t + (n : ℝ) * L) = γ t at hγ_per_int
  have hf1 : insert ym τA ∈ K.faces := (hK.susp τA hτA (Or.inl hτAs)).1
  have hf2 : insert ym τB ∈ K.faces := (hK.susp τB hτB (Or.inr hτBs)).1
  have hf3 : insert yp τB ∈ K.faces := (hK.susp τB hτB (Or.inr hτBs)).2
  have hf4 : insert yp τA ∈ K.faces := (hK.susp τA hτA (Or.inl hτAs)).2
  have hpA1 : pA ∈ Cell K (insert ym τA) := cell_subset_of_subset K (Finset.subset_insert _ _) hpA
  have hpB2 : pB ∈ Cell K (insert ym τB) := cell_subset_of_subset K (Finset.subset_insert _ _) hpB
  have hpB3 : pB ∈ Cell K (insert yp τB) := cell_subset_of_subset K (Finset.subset_insert _ _) hpB
  have hpA4 : pA ∈ Cell K (insert yp τA) := cell_subset_of_subset K (Finset.subset_insert _ _) hpA
  have hym1 : vtxPt ym ∈ Cell K (insert ym τA) :=
      vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)
  have hym2 : vtxPt ym ∈ Cell K (insert ym τB) :=
      vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)
  have hyp3 : vtxPt yp ∈ Cell K (insert yp τB) :=
      vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)
  have hyp4 : vtxPt yp ∈ Cell K (insert yp τA) :=
      vtxPt_mem_cell hK.diag (Finset.mem_insert_self _ _)
  have hγ_carr : ∀ t : ℝ, γ t ∈ Carrier K := fun t =>
    fourCycle_mem_carrier hK.sym hK.pd hf1 hf2 hf3 hf4 hpA1 hym1 hym2 hpB2 hpB3 hyp3 hyp4 hpA4
      hd_lo hd_hi (hmod t).1 (hmod t).2
  have hshort_le : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / 4 →
      ∃ s ∈ ChainLengths K (γ a) (γ b), s ≤ b - a :=
    fourCycle_short_le hK.sym hK.pd hf1 hf2 hf3 hf4
      hpA1 hym1 hym2 hpB2 hpB3 hyp3 hyp4 hpA4 hd_lo hd_hi rfl rfl hγ0_end hmod hγ_eq hγ_per_int
  have harc_lower := bipSusp_arc_lower hK
  have hminB' : ∀ τ ∈ K.faces, τ ⊆ B → ∀ x ∈ Cell K τ,
      cellDist K pB (vtxPt yp) + cellDist K pB (vtxPt ym) ≤
        cellDist K x (vtxPt yp) + cellDist K x (vtxPt ym) := fun τ hτ hs x hx => by
    linarith [hminB τ hτ hs x hx]
  obtain ⟨hnear_pA_ym, hnear_pA_yp⟩ :=
    bipSusp_near_pair hK ⟨b, hb⟩ hτA hτAs hpA hminA hs1 hs4
  obtain ⟨hnear_pB_yp, hnear_pB_ym⟩ :=
    bipSusp_near_pair (bipSusp_symm_poles (bipSusp_symm_AB hK)) ⟨a, ha⟩ hτB hτBs hpB hminB' hs3 hs2
  have hshort_ge : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → t₂ - t₁ ≤ 1 / 8 →
      ∀ r ∈ ChainLengths K (γ t₁) (γ t₂), t₂ - t₁ ≤ r := by
    intro t₁ t₂ h12 hdiff r hr
    set k := ⌊t₁ / L⌋
    set r₁ := t₁ - (k : ℝ) * L
    set r₂ := t₂ - (k : ℝ) * L
    have hr₁ := hmod t₁
    have hg1 : γ t₁ = γ r₁ := by
      conv_lhs => rw [show t₁ = r₁ + k * L from by dsimp [r₁]; ring]; exact hγ_per_int k r₁
    have hg2 : γ t₂ = γ r₂ := by
      conv_lhs => rw [show t₂ = r₂ + k * L from by dsimp [r₂]; ring]; exact hγ_per_int k r₂
    rw [hg1, hg2] at hr
    have hd12 : r₂ - r₁ = t₂ - t₁ := by dsimp [r₁, r₂]; ring
    rw [← hd12]
    by_cases hr₂L : r₂ ≤ L
    · rw [hγ_eq r₁ ⟨hr₁.1, hr₁.2.le⟩, hγ_eq r₂ ⟨by linarith [hr₁.1], hr₂L⟩] at hr
      dsimp only [γ0] at hr
      by_cases c1 : r₁ ≤ d₁
      · rw [if_pos c1] at hr
        by_cases c2 : r₂ ≤ d₁
        · rw [if_pos c2] at hr
          exact harc_lower ym (Or.inl rfl) τA pA hτA (Or.inl hτAs) hpA hnear_pA_ym
            r₁ r₂ hr₁.1 (by linarith) c2 (by linarith) r hr
        · rw [if_neg c2, if_pos (by linarith)] at hr
          have hr1 : r ∈ ChainLengths K (sphArc pA (vtxPt ym) d₁ (d₁ - (d₁ - r₁)))
              (sphArc (vtxPt ym) pB d₂ (r₂ - d₁)) := by rwa [sub_sub_cancel]
          have := bipSusp_pole_dist_ge hK hτA hτAs hτB hτBs hpA hpB
            (by linarith : 0 ≤ d₁ - r₁) (by linarith) (by linarith : 0 ≤ r₂ - d₁) (by linarith) hr1
          linarith
      · rw [if_neg c1] at hr
        by_cases c2 : r₁ ≤ d₁ + d₂
        · rw [if_pos c2] at hr
          by_cases c3 : r₂ ≤ d₁ + d₂
          · rw [if_neg (by linarith), if_pos c3] at hr
            have hr' := chainLengths_symm_mem hK.sym hr
            rw [sphArc_rev _ _ d₂ (r₂ - d₁), sphArc_rev _ _ d₂ (r₁ - d₁), hd₂_eq] at hr'
            have := harc_lower ym (Or.inl rfl) τB pB hτB (Or.inr hτBs) hpB hnear_pB_ym
              (cellDist K pB (vtxPt ym) - (r₂ - d₁)) (cellDist K pB (vtxPt ym) - (r₁ - d₁))
              (by rw [← hd₂_eq]; linarith) (by linarith) (by linarith) (by linarith) r hr'
            linarith
          · rw [if_neg (by linarith), if_neg c3, if_pos (by linarith)] at hr
            have hr1 : r ∈ ChainLengths K (sphArc (vtxPt ym) pB d₂ (d₂ - (d₁ + d₂ - r₁)))
                (sphArc pB (vtxPt yp) d₃ (r₂ - d₁ - d₂)) := by
              rwa [show d₂ - (d₁ + d₂ - r₁) = r₁ - d₁ from by ring]
            have := bipSusp_equator_dist_ge (bipSusp_symm_poles (bipSusp_symm_AB hK)) ⟨a, ha⟩
              hτB hτBs hpB hminB' (by linarith : 0 ≤ d₁ + d₂ - r₁) (by linarith)
              (by linarith : 0 ≤ r₂ - d₁ - d₂) (by linarith) hr1
            linarith
        · rw [if_neg c2] at hr
          by_cases c3 : r₁ ≤ d₁ + d₂ + d₃
          · rw [if_pos c3] at hr
            by_cases c4 : r₂ ≤ d₁ + d₂ + d₃
            · rw [if_neg (by linarith), if_neg (by linarith), if_pos c4] at hr
              have := harc_lower yp (Or.inr rfl) τB pB hτB (Or.inr hτBs) hpB hnear_pB_yp
                (r₁ - d₁ - d₂) (r₂ - d₁ - d₂) (by linarith) (by linarith) (by linarith)
                (by linarith) r hr
              linarith
            · rw [if_neg (by linarith), if_neg (by linarith), if_neg c4] at hr
              have hr1 : r ∈ ChainLengths K (sphArc pB (vtxPt yp) d₃ (d₃ - (d₁ + d₂ + d₃ - r₁)))
                  (sphArc (vtxPt yp) pA d₄ (r₂ - d₁ - d₂ - d₃)) := by
                rwa [show d₃ - (d₁ + d₂ + d₃ - r₁) = r₁ - d₁ - d₂ from by ring]
              have := bipSusp_pole_dist_ge (bipSusp_symm_poles (bipSusp_symm_AB hK))
                hτB hτBs hτA hτAs hpB hpA
                (by linarith : 0 ≤ d₁ + d₂ + d₃ - r₁) (by linarith)
                (by linarith : 0 ≤ r₂ - d₁ - d₂ - d₃) (by linarith) hr1
              linarith
          · rw [if_neg c3, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at hr
            have hr' := chainLengths_symm_mem hK.sym hr
            rw [sphArc_rev _ _ d₄ (r₂ - d₁ - d₂ - d₃),
              sphArc_rev _ _ d₄ (r₁ - d₁ - d₂ - d₃), hd₄_eq] at hr'
            have := harc_lower yp (Or.inr rfl) τA pA hτA (Or.inl hτAs) hpA hnear_pA_yp
              (cellDist K pA (vtxPt yp) - (r₂ - d₁ - d₂ - d₃))
              (cellDist K pA (vtxPt yp) - (r₁ - d₁ - d₂ - d₃))
              (by rw [← hd₄_eq]; linarith) (by linarith) (by linarith) (by linarith) r hr'
            linarith
    · rw [hγ_eq r₁ ⟨hr₁.1, hr₁.2.le⟩,
        show γ r₂ = γ ((r₂ - L) + (1 : ℤ) * L) from by push_cast; congr 1; ring,
        hγ_per_int 1, hγ_eq (r₂ - L) ⟨by linarith, by linarith⟩] at hr
      dsimp only [γ0] at hr
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_pos (by linarith)] at hr
      have hr1 : r ∈ ChainLengths K (sphArc (vtxPt yp) pA d₄ (d₄ - (L - r₁)))
          (sphArc pA (vtxPt ym) d₁ (r₂ - L)) := by
        rwa [show d₄ - (L - r₁) = r₁ - d₁ - d₂ - d₃ from by dsimp only [L]; ring]
      have := bipSusp_equator_dist_ge hK ⟨b, hb⟩ hτA hτAs hpA hminA
        (by linarith : 0 ≤ L - r₁) (by linarith) (by linarith : 0 ≤ r₂ - L) (by linarith) hr1
      linarith
  have hgeo : IsClosedGeodesic K L γ :=
    closedGeodesic_of_short hγ_cont hγ_carr hγ_per hshort_le hshort_ge hK.sym
  have hgt := hsys L γ hL hgeo
  have hma := hminA {a} (hK.sing a) (Finset.singleton_subset_iff.mpr ha)
    (vtxPt a) (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self a))
  have hmb := hminB {b} (hK.sing b) (Finset.singleton_subset_iff.mpr hb)
    (vtxPt b) (vtxPt_mem_cell hK.diag (Finset.mem_singleton_self b))
  dsimp only [L] at hgt
  linarith [hd₂_eq, hd₄_eq]

/-! ## Section 5: All-orders metric perturbation obstruction on `X * Y` -/

abbrev VXY := VX ⊕ VY

noncomputable def eps0 : ℝ := 1 / 100000000

lemma eps0_pos : 0 < eps0 := by unfold eps0; norm_num

lemma mem_join_faces_iff (ρ : Finset VXY) :
    ρ ∈ (sphericalJoin complexX complexY).faces ↔
      ρ.Nonempty ∧
        (leftVerts ρ = ∅ ∨ leftVerts ρ ∈ complexX.faces) ∧
        (rightVerts ρ = ∅ ∨ rightVerts ρ ∈ complexY.faces) := Iff.rfl

lemma mk_join_face {σ : Finset VX} {τ : Finset VY}
    (hσ : σ = ∅ ∨ σ ∈ complexX.faces) (hτ : τ = ∅ ∨ τ ∈ complexY.faces)
    (hne : σ.Nonempty ∨ τ.Nonempty) :
    (σ.image Sum.inl ∪ τ.image Sum.inr) ∈ (sphericalJoin complexX complexY).faces := by
  have hL : leftVerts (σ.image Sum.inl ∪ τ.image Sum.inr) = σ := by
    ext x; simp [leftVerts]
  have hR : rightVerts (σ.image Sum.inl ∪ τ.image Sum.inr) = τ := by
    ext y; simp [rightVerts]
  refine ⟨?_, by rwa [hL], by rwa [hR]⟩
  rcases hne with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨Sum.inl x, by simp [hx]⟩
  · exact ⟨Sum.inr y, by simp [hy]⟩

lemma arccos_le_pi_div_two_sub_add_sq {c : ℝ} (hc : |c| ≤ 1 / 2) :
    Real.arccos c ≤ Real.pi / 2 - c + c ^ 2 := by
  have ⟨h1, h2⟩ := abs_le.mp hc
  set u := Real.pi / 2 - Real.arccos c
  have hu_sin : Real.sin u = c := by
    dsimp [u]; rw [Real.sin_pi_div_two_sub, Real.cos_arccos (by linarith) (by linarith)]
  have hu_lo : -(Real.pi / 2) ≤ u := by
    dsimp [u]; linarith [Real.arccos_le_pi c]
  have hu_hi : u ≤ Real.pi / 2 := by
    dsimp [u]; linarith [Real.arccos_nonneg c]
  suffices h : c - c ^ 2 ≤ u by dsimp [u] at h; linarith
  by_cases hc0 : 0 ≤ c
  · have ht0 : 0 ≤ c - c ^ 2 := by nlinarith
    have hsin : Real.sin (c - c ^ 2) ≤ Real.sin u := by
      rw [hu_sin]
      have := (@Real.abs_sin_le_abs (c - c ^ 2))
      rw [abs_of_nonneg ht0] at this
      exact (le_abs_self _).trans (this.trans (by nlinarith))
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hsin (Real.strictMonoOn_sin
      ⟨hu_lo, hu_hi⟩ ⟨by linarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩ hlt)
  · push Not at hc0
    set r := -c
    have hr0 : 0 < r := by linarith
    have hrhi : r ≤ 1 / 2 := by linarith
    have hcube := Real.sin_gt_sub_cube (show 0 < r + r ^ 2 by nlinarith)
    have hgt : r < Real.sin (r + r ^ 2) := by
      have h1 : (r + r ^ 2) ^ 3 ≤ r ^ 2 * (27 / 16) := by
        have h3 : (1 + r) ^ 3 ≤ 27 / 8 := by nlinarith [sq_nonneg (1 / 2 - r)]
        rw [show (r + r ^ 2) ^ 3 = r ^ 2 * (r * (1 + r) ^ 3) from by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg r)
      have hr2p : 0 < r ^ 2 := sq_pos_of_pos hr0
      linarith
    have hsin : Real.sin (c - c ^ 2) < Real.sin u := by
      rw [hu_sin, show c - c ^ 2 = -(r + r ^ 2) from by dsimp [r]; ring, Real.sin_neg]
      dsimp [r] at hgt; linarith
    by_contra hlt; push Not at hlt
    exact not_le_of_gt hsin (Real.strictMonoOn_sin.monotoneOn
      ⟨hu_lo, hu_hi⟩
      ⟨by dsimp [r] at hrhi; nlinarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩ hlt.le)

lemma abs_inv_sqrt_sub {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ 4 * |a - b| := by
  have hsa : 1 / 2 ≤ Real.sqrt a := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from by norm_num]
    exact Real.sqrt_le_sqrt ha
  have hsb : 1 / 2 ≤ Real.sqrt b := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from by norm_num]
    exact Real.sqrt_le_sqrt hb
  have hpa : 0 < Real.sqrt a := by linarith
  have hpb : 0 < Real.sqrt b := by linarith
  have hid : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    field_simp [hpa.ne', hpb.ne']
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by linarith)
    nlinarith
  have hden : 1 / 4 ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
    have : 1 / 4 ≤ Real.sqrt a * Real.sqrt b := by nlinarith
    nlinarith
  have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by linarith
  rw [hid, abs_div, abs_sub_comm, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  nlinarith [abs_nonneg (a - b)]

lemma mulVec_eq_of_mul_one {ι : Type*} [Fintype ι] {G Ginv : Matrix ι ι ℝ}
    (hG : G.PosDef) (hGG : ∀ x : ι → ℝ, G.mulVec (Ginv.mulVec x) = x)
    (r q : ι → ℝ) (hmul : G.mulVec q = r) :
    Ginv.mulVec r = q := by
  have hmi : G.mulVec (Ginv.mulVec r) = G.mulVec q := (hGG r).trans hmul.symm
  by_contra hne
  have hp := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial, Matrix.mulVec_sub, hmi, sub_self, dotProduct_zero,
    lt_self_iff_false] at hp

lemma linkInner_of_mulVec {V : Type*} {K : SphComplex V} {σ : Finset V}
    (hpd : (gramMatrix K σ).PosDef) (u w : V) (q : σ → ℝ)
    (hmul : (gramMatrix K σ).mulVec q = fun b : σ => Real.cos (K.len w b.1)) :
    linkInner K σ u w =
      Real.cos (K.len u w) - dotProduct (fun a : σ => Real.cos (K.len u a.1)) q := by
  obtain ⟨Ginv, hGG, -, hli⟩ := linkInner_inv hpd
  rw [hli u w]
  exact congr_arg (fun v => Real.cos (K.len u w) - dotProduct _ v)
    (mulVec_eq_of_mul_one hpd hGG _ q hmul)

lemma linkInner_pair {V : Type*} [DecidableEq V] {K : SphComplex V} {a₀ a₁ : V} (hne : a₀ ≠ a₁)
    (hpd : (gramMatrix K {a₀, a₁}).PosDef) (hsym : ∀ u v, K.len u v = K.len v u)
    (hdiag : ∀ v, K.len v v = 0) (u w : V) :
    let g := Real.cos (K.len a₀ a₁)
    let u₀ := Real.cos (K.len u a₀)
    let u₁ := Real.cos (K.len u a₁)
    let w₀ := Real.cos (K.len w a₀)
    let w₁ := Real.cos (K.len w a₁)
    1 - g ^ 2 ≠ 0 ∧
      linkInner K {a₀, a₁} u w =
        Real.cos (K.len u w) - (u₀ * (w₀ - g * w₁) + u₁ * (w₁ - g * w₀)) / (1 - g ^ 2) := by
  intro g u₀ u₁ w₀ w₁
  set σ : Finset V := {a₀, a₁}
  have hsum2 : ∀ f : σ → ℝ, ∑ x, f x = f ⟨a₀, by simp [σ]⟩ + f ⟨a₁, by simp [σ]⟩ :=
    sum_coe_pair hne
  have hdet_ne : 1 - g ^ 2 ≠ 0 := fun h0 => by
    have hg2 : g ^ 2 = 1 := by linarith
    let c : σ → ℝ := fun x => if x.1 = a₀ then 1 else -g
    have hcne : c ≠ 0 := fun h =>
      (one_ne_zero (α := ℝ)) (by simpa [c] using congr_fun h ⟨a₀, by simp [σ]⟩)
    have hpos := hpd.dotProduct_mulVec_pos hcne
    simp only [star_trivial, dotProduct, Matrix.mulVec, hsum2, c, ↓reduceIte, hne.symm,
      gramMatrix, hdiag, Real.cos_zero, hsym a₁ a₀] at hpos
    change 0 < 1 * (1 * 1 + g * -g) + -g * (g * 1 + 1 * -g) at hpos
    linarith
  refine ⟨hdet_ne, ?_⟩
  let q : σ → ℝ := fun x =>
    if x.1 = a₀ then (w₀ - g * w₁) / (1 - g ^ 2) else (w₁ - g * w₀) / (1 - g ^ 2)
  have hmul : (gramMatrix K σ).mulVec q = fun b : σ => Real.cos (K.len w b.1) := by
    ext ⟨b, hb⟩
    simp only [Matrix.mulVec, dotProduct, hsum2, q, ↓reduceIte, hne.symm, gramMatrix,
      Finset.mem_insert, Finset.mem_singleton, σ] at hb ⊢
    rcases hb with rfl | rfl
    · simp only [hdiag, Real.cos_zero]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
      dsimp only [g, w₀, w₁]; ring
    · simp only [hdiag, Real.cos_zero, hsym b a₀]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
      dsimp only [g, w₀, w₁]; ring
  rw [linkInner_of_mulVec hpd u w q hmul]; congr 1
  simp only [dotProduct, hsum2, q, ↓reduceIte, hne.symm]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]

lemma linkInner_triple {V : Type*} [DecidableEq V] {K : SphComplex V} {a₀ a₁ a₂ : V}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (hpd : (gramMatrix K {a₀, a₁, a₂}).PosDef) (hsym : ∀ u v, K.len u v = K.len v u)
    (hdiag : ∀ v, K.len v v = 0) (u w : V) :
    let c := Real.cos (K.len a₀ a₁)
    let p₀ := -Real.cos (K.len a₀ a₂)
    let p₁ := -Real.cos (K.len a₁ a₂)
    let det := 1 - c ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * c * p₀ * p₁
    let r₀ := Real.cos (K.len u a₀)
    let r₁ := Real.cos (K.len u a₁)
    let r₂ := Real.cos (K.len u a₂)
    let s₀ := Real.cos (K.len w a₀)
    let s₁ := Real.cos (K.len w a₁)
    let s₂ := Real.cos (K.len w a₂)
    det ≠ 0 →
      linkInner K {a₀, a₁, a₂} u w = Real.cos (K.len u w) -
        (r₀ * ((1 - p₁ ^ 2) * s₀ + (-c + p₀ * p₁) * s₁ + (p₀ - c * p₁) * s₂) +
         r₁ * ((-c + p₀ * p₁) * s₀ + (1 - p₀ ^ 2) * s₁ + (p₁ - c * p₀) * s₂) +
         r₂ * ((p₀ - c * p₁) * s₀ + (p₁ - c * p₀) * s₁ + (1 - c ^ 2) * s₂)) / det := by
  intro c p₀ p₁ det r₀ r₁ r₂ s₀ s₁ s₂ hdet
  set σ : Finset V := {a₀, a₁, a₂}
  have hsum3 : ∀ f : σ → ℝ,
      ∑ x, f x = f ⟨a₀, by simp [σ]⟩ + f ⟨a₁, by simp [σ]⟩ + f ⟨a₂, by simp [σ]⟩ :=
    sum_coe_triple h01 h02 h12
  let q : σ → ℝ := fun x =>
    if x.1 = a₀ then ((1 - p₁ ^ 2) * s₀ + (-c + p₀ * p₁) * s₁ + (p₀ - c * p₁) * s₂) / det
    else if x.1 = a₁ then ((-c + p₀ * p₁) * s₀ + (1 - p₀ ^ 2) * s₁ + (p₁ - c * p₀) * s₂) / det
    else ((p₀ - c * p₁) * s₀ + (p₁ - c * p₀) * s₁ + (1 - c ^ 2) * s₂) / det
  have hc02 : Real.cos (K.len a₀ a₂) = -p₀ := by dsimp [p₀]; ring
  have hc12 : Real.cos (K.len a₁ a₂) = -p₁ := by dsimp [p₁]; ring
  have hmul : (gramMatrix K σ).mulVec q = fun b : σ => Real.cos (K.len w b.1) := by
    ext ⟨b, hb⟩
    simp only [Matrix.mulVec, dotProduct, hsum3, q, ↓reduceIte, h01.symm, h02.symm, h12.symm,
      gramMatrix, Finset.mem_insert, Finset.mem_singleton, σ] at hb ⊢
    rcases hb with rfl | rfl | rfl
    · simp only [hdiag, Real.cos_zero]; rw [hc02]
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hdet]
      dsimp only [det, c, p₀, p₁, s₀, s₁, s₂]; ring
    · simp only [hdiag, Real.cos_zero]; rw [hsym b a₀, hc12]
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hdet]
      dsimp only [det, c, p₀, p₁, s₀, s₁, s₂]; ring
    · simp only [hdiag, Real.cos_zero]; rw [hsym b a₀, hsym b a₁, hc02, hc12]
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hdet]
      dsimp only [det, c, p₀, p₁, s₀, s₁, s₂]; ring
  rw [linkInner_of_mulVec hpd u w q hmul]; congr 1
  simp only [dotProduct, hsum3, q, ↓reduceIte, h01.symm, h02.symm, h12.symm]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]

lemma pair_norm_le_25 {U : Type*} [Fintype U] [DecidableEq U] {K : SphComplex U}
    (hsym : ∀ u v, K.len u v = K.len v u) (hdiag : ∀ v, K.len v v = 0)
    {τ : Finset U} (hcard : τ.card ≤ 2)
    (hcos : ∀ u ∈ τ, ∀ v ∈ τ, u ≠ v → |Real.cos (K.len u v)| ≤ 9 / 10)
    (w : U → ℝ) (hw : ∀ u, u ∉ τ → w u = 0) :
    (∑ u : U, |w u|) ^ 2 ≤ 25 * gramForm K w w := by
  have hc : τ.card = 0 ∨ τ.card = 1 ∨ τ.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0; subst h0
    have : ∀ u, w u = 0 := fun u => hw u (by simp)
    simp [gramForm, this]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hsum : ∑ u : U, |w u| = |w a| := by
      rw [Finset.sum_eq_single a]
      · intro u _ hu; simp [hw u (Finset.notMem_singleton.mpr hu)]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hgf : gramForm K w w = w a ^ 2 := by
      unfold gramForm
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · rw [hdiag, Real.cos_zero]; ring
      · intro u _ hu; simp [hw u (Finset.notMem_singleton.mpr hu)]
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro u _ hu; simp [hw u (Finset.notMem_singleton.mpr hu)]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum, hgf, sq_abs]; nlinarith [sq_nonneg (w a)]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hsum : ∀ f : U → ℝ, (∀ u, u ∉ ({a, b} : Finset U) → f u = 0) →
        ∑ u : U, f u = f a + f b := fun f hf => by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun u _ hu => hf u hu),
        Finset.sum_pair hab]
    have hs1 : ∑ u : U, |w u| = |w a| + |w b| := hsum _ fun u hu => by simp [hw u hu]
    have hgf : gramForm K w w = w a ^ 2 + 2 * w a * w b * Real.cos (K.len a b) + w b ^ 2 := by
      unfold gramForm
      rw [hsum _ (fun u hu => by simp [hw u hu]),
        hsum _ (fun u hu => by simp [hw u hu]),
        hsum _ (fun u hu => by simp [hw u hu])]
      simp only [hdiag, Real.cos_zero, hsym b a]; ring
    have hc' := hcos a (by simp) b (by simp) hab
    have hprod : -((9 / 10) * (|w a| * |w b|)) ≤ w a * w b * Real.cos (K.len a b) := by
      have : |w a * w b * Real.cos (K.len a b)| ≤ (9 / 10) * (|w a| * |w b|) := by
        rw [abs_mul, abs_mul, mul_comm (|w a| * |w b|)]
        exact mul_le_mul_of_nonneg_right hc' (by positivity)
      linarith [neg_abs_le (w a * w b * Real.cos (K.len a b))]
    rw [hs1, hgf]
    nlinarith [sq_abs (w a), sq_abs (w b), sq_nonneg (|w a| - |w b|),
      abs_nonneg (w a), abs_nonneg (w b)]

lemma edge_dyy_coarse {ct p₀ p₁ s₀ s₁ s₂ : ℝ}
    (hct_b : |ct| ≤ 1) (hp0_b : |p₀| ≤ 1 / 1000000) (hp1_b : |p₁| ≤ 1 / 1000000)
    (hs0_b : |s₀| ≤ 1 / 1000000) (hs1_b : |s₁| ≤ 1 / 1000000) (hs2_b : |s₂| ≤ 3 / 5)
    (hc1_b : |1 - p₁ ^ 2| ≤ 1) (hc2_b : |1 - p₀ ^ 2| ≤ 1) (hc3_b : |-ct + p₀ * p₁| ≤ 2)
    (hc4_b : |p₀ - ct * p₁| ≤ 2 / 1000000) (hc5_b : |p₁ - ct * p₀| ≤ 2 / 1000000)
    (hdet_lo : 2 / 5 ≤ 1 - ct ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * ct * p₀ * p₁ ∧
      1 - ct ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * ct * p₀ * p₁ ≤ 1 / 2) :
    1 / 2 ≤ 1 -
      (s₀ * ((1 - p₁ ^ 2) * s₀ + (-ct + p₀ * p₁) * s₁ + (p₀ - ct * p₁) * s₂) +
       s₁ * ((-ct + p₀ * p₁) * s₀ + (1 - p₀ ^ 2) * s₁ + (p₁ - ct * p₀) * s₂) +
       s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁ + (1 - ct ^ 2) * s₂)) /
      (1 - ct ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * ct * p₀ * p₁) := by
  set det := 1 - ct ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * ct * p₀ * p₁
  have hdet_p : 0 < det := by linarith [hdet_lo.1]
  have hm2 : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → 0 ≤ A → |a * b| ≤ A * B :=
    fun ha hb hA => by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  have hsq : ∀ {t B : ℝ}, 0 ≤ B → |t| ≤ B → t ^ 2 ≤ B * B := by
    intro t B hB ht
    have h := hm2 ht ht hB; rwa [← sq, abs_of_nonneg (sq_nonneg t)] at h
  have b1 : s₀ * ((1 - p₁ ^ 2) * s₀ + (-ct + p₀ * p₁) * s₁ + (p₀ - ct * p₁) * s₂) ≤
      1 / 1000 := by
    refine (le_abs_self _).trans ((hm2 (B := 1) hs0_b ?_ (by norm_num)).trans (by norm_num))
    have e1 := hm2 hc1_b hs0_b zero_le_one
    have e2 := hm2 hc3_b hs1_b (by norm_num)
    have e3 := hm2 hc4_b hs2_b (by norm_num)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have b2 : s₁ * ((-ct + p₀ * p₁) * s₀ + (1 - p₀ ^ 2) * s₁ + (p₁ - ct * p₀) * s₂) ≤
      1 / 1000 := by
    refine (le_abs_self _).trans ((hm2 (B := 1) hs1_b ?_ (by norm_num)).trans (by norm_num))
    have e1 := hm2 hc3_b hs0_b (by norm_num)
    have e2 := hm2 hc2_b hs1_b zero_le_one
    have e3 := hm2 hc5_b hs2_b (by norm_num)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have b3 : s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁ + (1 - ct ^ 2) * s₂) ≤
      9 / 25 * (1 - ct ^ 2) + 1 / 1000 := by
    have hs22 : s₂ ^ 2 ≤ 9 / 25 := (hsq (by norm_num) hs2_b).trans_eq (by norm_num)
    have hct1 : 0 ≤ 1 - ct ^ 2 := by linarith [hsq zero_le_one hct_b]
    have hs2ct : (1 - ct ^ 2) * s₂ ^ 2 ≤ 9 / 25 * (1 - ct ^ 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs22 hct1
    have d1 : |s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁)| ≤ 1 / 1000 := by
      refine (hm2 (B := 1 / 1000) hs2_b ?_ (by norm_num)).trans (by norm_num)
      have e1 := (hm2 hc4_b hs0_b (by norm_num)).trans (by norm_num : _ ≤ (1 / 2000 : ℝ))
      have e2 := (hm2 hc5_b hs1_b (by norm_num)).trans (by norm_num : _ ≤ (1 / 2000 : ℝ))
      exact (abs_add_le _ _).trans (by linarith)
    rw [show s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁ + (1 - ct ^ 2) * s₂) =
      s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁) + (1 - ct ^ 2) * s₂ ^ 2 from by ring]
    linarith [(le_abs_self _).trans d1]
  have hct_det : 1 - ct ^ 2 ≤ det + 1 / 100 := by
    have q0 := (hsq (by norm_num) hp0_b).trans (by norm_num : _ ≤ (1 / 1000 : ℝ))
    have q1 := (hsq (by norm_num) hp1_b).trans (by norm_num : _ ≤ (1 / 1000 : ℝ))
    have qm := abs_le.mp ((hm2 (hm2 hct_b hp0_b zero_le_one) hp1_b (by norm_num)).trans
      (by norm_num : _ ≤ (1 / 1000 : ℝ)))
    dsimp only [det]; linarith
  have hQ : (s₀ * ((1 - p₁ ^ 2) * s₀ + (-ct + p₀ * p₁) * s₁ + (p₀ - ct * p₁) * s₂) +
      s₁ * ((-ct + p₀ * p₁) * s₀ + (1 - p₀ ^ 2) * s₁ + (p₁ - ct * p₀) * s₂) +
      s₂ * ((p₀ - ct * p₁) * s₀ + (p₁ - ct * p₀) * s₁ + (1 - ct ^ 2) * s₂)) / det ≤ 1 / 2 := by
    rw [div_le_iff₀ hdet_p]; linarith [hdet_lo.1, hdet_lo.2]
  linarith

lemma orth_ratio_fin {n d₁ d₂ : ℝ} (hn : |n| ≤ 1 / 10000) (h1 : 1 / 2 ≤ d₁) (h2 : 1 / 2 ≤ d₂) :
    |n / (Real.sqrt d₁ * Real.sqrt d₂)| ≤ 1 / 1000 := by
  have hd : 1 / 2 ≤ Real.sqrt d₁ * Real.sqrt d₂ := by
    rw [← Real.sqrt_mul (by linarith), show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from by norm_num]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul h1 h2 (by norm_num) (by linarith)])
  have hdp : 0 < Real.sqrt d₁ * Real.sqrt d₂ := by linarith
  rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]; linarith

lemma edge_link_orth_aux {Z : SphComplex VXY}
    (hZ : IsValidSphComplex Z) (i : Fin 11) (k : VY) (s : Bool) (yv : VY)
    (hσZ : ({Sum.inl (i, false), Sum.inl (i, true), Sum.inr k} : Finset VXY) ∈ Z.faces)
    (hct_close : |Real.cos (Z.len (Sum.inl (i, false)) (Sum.inl (i, true))) - (-3 / 4)| ≤ eps0)
    (hca0 : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, false))) - 1 / 6| ≤ eps0)
    (hca1 : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, true))) - 1 / 6| ≤ eps0)
    (hcb : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k)) - (-1 / 2)| ≤ eps0)
    (hjoin_uv : ∀ (x : VX) (y : VY), |Real.cos (Z.len (Sum.inl x) (Sum.inr y))| ≤ eps0) :
    let σ : Finset VXY := {Sum.inl (i, false), Sum.inl (i, true), Sum.inr k}
    |linkInner Z σ (Sum.inl (apx i s)) (Sum.inr yv) /
      (Real.sqrt (linkInner Z σ (Sum.inl (apx i s)) (Sum.inl (apx i s))) *
        Real.sqrt (linkInner Z σ (Sum.inr yv) (Sum.inr yv)))| ≤ 1 / 1000 := by
  intro σ
  set ct := Real.cos (Z.len (Sum.inl (i, false)) (Sum.inl (i, true)))
  set p₀ := -Real.cos (Z.len (Sum.inl (i, false)) (Sum.inr k))
  set p₁ := -Real.cos (Z.len (Sum.inl (i, true)) (Sum.inr k))
  set det := 1 - ct ^ 2 - p₀ ^ 2 - p₁ ^ 2 + 2 * ct * p₀ * p₁
  have hp0 : |p₀| ≤ eps0 := by simpa [p₀] using hjoin_uv (i, false) k
  have hp1 : |p₁| ≤ eps0 := by simpa [p₁] using hjoin_uv (i, true) k
  have hdet_lo : 2 / 5 ≤ det ∧ det ≤ 1 / 2 := by
    have h1 := abs_le.mp hct_close; have h2 := abs_le.mp hp0; have h3 := abs_le.mp hp1
    have he : eps0 = 1 / 100000000 := rfl
    rw [he] at h1 h2 h3
    have hct2 : 9 / 16 - 1 / 1000 ≤ ct ^ 2 ∧ ct ^ 2 ≤ 9 / 16 + 1 / 1000 := by
      have hd : |ct ^ 2 - 9 / 16| ≤ 1 / 1000 := by
        rw [show ct ^ 2 - 9 / 16 = (ct - 3 / 4) * (ct - (-3 / 4)) from by ring, abs_mul]
        have b1 : |ct - 3 / 4| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have b2 : |ct - (-3 / 4)| ≤ 1 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have := abs_le.mp hd; constructor <;> linarith
    have hp02 : 0 ≤ p₀ ^ 2 ∧ p₀ ^ 2 ≤ 1 / 1000 := ⟨sq_nonneg p₀, by
      have b : |p₀| ≤ 1 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [sq, ← abs_of_nonneg (mul_self_nonneg p₀), abs_mul]
      exact (mul_le_mul b b (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
    have hp12 : 0 ≤ p₁ ^ 2 ∧ p₁ ^ 2 ≤ 1 / 1000 := ⟨sq_nonneg p₁, by
      have b : |p₁| ≤ 1 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [sq, ← abs_of_nonneg (mul_self_nonneg p₁), abs_mul]
      exact (mul_le_mul b b (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
    have hcpp : |ct * p₀ * p₁| ≤ 1 / 1000 := by
      rw [abs_mul, abs_mul]
      calc |ct| * |p₀| * |p₁|
          ≤ 1 * 1 * (1 / 1000) := mul_le_mul
            (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
              (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
        _ = 1 / 1000 := by norm_num
    have h4 := abs_le.mp hcpp
    dsimp only [det]; constructor <;> linarith
  have htri := fun u v => linkInner_triple (K := Z)
    (a₀ := Sum.inl (i, false)) (a₁ := Sum.inl (i, true)) (a₂ := Sum.inr k)
    (by simp) (by simp) (by simp) (hZ.2.2.2.2.2.2.2 σ hσZ) hZ.2.2.2.2.1 hZ.2.2.2.2.2.1 u v
    (by linarith [hdet_lo.1] : det ≠ 0)
  have hdet_p : 0 < det := by linarith [hdet_lo.1]
  have he0 : eps0 = 1 / 100000000 := rfl
  have hm2 : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → 0 ≤ A → |a * b| ≤ A * B :=
    fun ha hb hA => by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  have he1 : eps0 ≤ 1 / 1000000 := by rw [he0]; norm_num
  have hct_b : |ct| ≤ 1 := by
    have := abs_le.mp hct_close; rw [he0] at this; rw [abs_le]; constructor <;> linarith
  have hp0_b : |p₀| ≤ 1 / 1000000 := hp0.trans he1
  have hp1_b : |p₁| ≤ 1 / 1000000 := hp1.trans he1
  have ha0_b : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, false)))| ≤ 1 / 5 := by
    have := abs_le.mp (hca0); rw [he0] at this; rw [abs_le]; constructor <;> linarith
  have ha1_b : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, true)))| ≤ 1 / 5 := by
    have := abs_le.mp (hca1); rw [he0] at this; rw [abs_le]; constructor <;> linarith
  have hak_b : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inr k))| ≤ 1 / 1000000 :=
    (hjoin_uv (apx i s) k).trans he1
  have hay_b : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inr yv))| ≤ 1 / 1000000 :=
    (hjoin_uv (apx i s) yv).trans he1
  have hy0_b : |Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, false)))| ≤ 1 / 1000000 := by
    rw [hZ.2.2.2.2.1]; exact (hjoin_uv (i, false) yv).trans he1
  have hy1_b : |Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, true)))| ≤ 1 / 1000000 := by
    rw [hZ.2.2.2.2.1]; exact (hjoin_uv (i, true) yv).trans he1
  have hyk_b : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k))| ≤ 3 / 5 := by
    have := abs_le.mp (hcb); rw [he0] at this; rw [abs_le]; constructor <;> linarith
  have hsq_le : ∀ {t B : ℝ}, 0 ≤ B → |t| ≤ B → 0 ≤ t ^ 2 ∧ t ^ 2 ≤ B * B := by
    intro t B hB ht; refine ⟨sq_nonneg t, ?_⟩
    have h := hm2 ht ht hB
    rwa [← sq, abs_of_nonneg (sq_nonneg t)] at h
  have hc1_b : |1 - p₁ ^ 2| ≤ 1 := by
    have := hsq_le (by norm_num) hp1_b; rw [abs_le]; constructor <;> linarith
  have hc2_b : |1 - p₀ ^ 2| ≤ 1 := by
    have := hsq_le (by norm_num) hp0_b; rw [abs_le]; constructor <;> linarith
  have hc3_b : |-ct + p₀ * p₁| ≤ 2 := by
    have := abs_le.mp hct_b; have := abs_le.mp (hm2 hp0_b hp1_b (by norm_num))
    rw [abs_le]; constructor <;> linarith
  have hc4_b : |p₀ - ct * p₁| ≤ 2 / 1000000 := by
    have := abs_le.mp (hm2 hct_b hp1_b zero_le_one); have := abs_le.mp hp0_b
    rw [abs_le]; constructor <;> linarith
  have hc5_b : |p₁ - ct * p₀| ≤ 2 / 1000000 := by
    have := abs_le.mp (hm2 hct_b hp0_b zero_le_one); have := abs_le.mp hp1_b
    rw [abs_le]; constructor <;> linarith
  have hc6_b : |1 - ct ^ 2| ≤ 1 := by
    have := hsq_le zero_le_one hct_b; rw [abs_le]; constructor <;> linarith
  have hnum : |linkInner Z σ (Sum.inl (apx i s)) (Sum.inr yv)| ≤ 1 / 10000 := by
    rw [htri]
    have ht1 : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, false))) *
        ((1 - p₁ ^ 2) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, false))) +
         (-ct + p₀ * p₁) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, true))) +
         (p₀ - ct * p₁) * Real.cos (Z.len (Sum.inr yv) (Sum.inr k)))| ≤ 2 / 1000000 := by
      refine (hm2 (B := 5 / 1000000) ha0_b ?_ (by norm_num)).trans (by norm_num)
      have b1 := hm2 hc1_b hy0_b zero_le_one
      have b2 := hm2 hc3_b hy1_b (by norm_num)
      have b3 := hm2 hc4_b hyk_b (by norm_num)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have ht2 : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, true))) *
        ((-ct + p₀ * p₁) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, false))) +
         (1 - p₀ ^ 2) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, true))) +
         (p₁ - ct * p₀) * Real.cos (Z.len (Sum.inr yv) (Sum.inr k)))| ≤ 2 / 1000000 := by
      refine (hm2 (B := 5 / 1000000) ha1_b ?_ (by norm_num)).trans (by norm_num)
      have b1 := hm2 hc3_b hy0_b (by norm_num)
      have b2 := hm2 hc2_b hy1_b zero_le_one
      have b3 := hm2 hc5_b hyk_b (by norm_num)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have ht3 : |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inr k)) *
        ((p₀ - ct * p₁) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, false))) +
         (p₁ - ct * p₀) * Real.cos (Z.len (Sum.inr yv) (Sum.inl (i, true))) +
         (1 - ct ^ 2) * Real.cos (Z.len (Sum.inr yv) (Sum.inr k)))| ≤ 2 / 1000000 := by
      refine (hm2 (B := 1) hak_b ?_ (by norm_num)).trans (by norm_num)
      have b1 := hm2 hc4_b hy0_b (by norm_num)
      have b2 := hm2 hc5_b hy1_b (by norm_num)
      have b3 := hm2 hc6_b hyk_b zero_le_one
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hQ : ∀ {N : ℝ}, |N| ≤ 6 / 1000000 → |N / det| ≤ 1 / 50000 := fun hN => by
      rw [abs_div, abs_of_pos hdet_p, div_le_iff₀ hdet_p]; linarith [hN, hdet_lo.1]
    have hN3 := hQ (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by norm_num)))
    exact (abs_sub _ _).trans (by linarith [hay_b, hN3])
  have hdww : 1 / 2 ≤ linkInner Z σ (Sum.inl (apx i s)) (Sum.inl (apx i s)) := by
    rw [htri, hZ.2.2.2.2.2.1, Real.cos_zero]
    set r₀ := Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, false)))
    set r₁ := Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, true)))
    set r₂ := Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inr k))
    have e1 := abs_le.mp (hca0); have e2 := abs_le.mp (hca1)
    have e3 := abs_le.mp hct_close; rw [he0] at e1 e2 e3
    have h13_b : |-ct + p₀ * p₁| ≤ 4 / 5 := by
      have := abs_le.mp (hm2 hp0_b hp1_b (by norm_num))
      rw [abs_le]; constructor <;> linarith
    have b1 : r₀ * ((1 - p₁ ^ 2) * r₀ + (-ct + p₀ * p₁) * r₁ + (p₀ - ct * p₁) * r₂) ≤ 9 / 100 :=
        by
      refine (le_abs_self _).trans
        ((hm2 (B := 9 / 20) ha0_b ?_ (by norm_num)).trans (by norm_num))
      have d1 := hm2 hc1_b ha0_b zero_le_one; have d2 := hm2 h13_b ha1_b (by norm_num)
      have d3 := hm2 hc4_b hak_b (by norm_num)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have b2 : r₁ * ((-ct + p₀ * p₁) * r₀ + (1 - p₀ ^ 2) * r₁ + (p₁ - ct * p₀) * r₂) ≤ 9 / 100 :=
        by
      refine (le_abs_self _).trans
        ((hm2 (B := 9 / 20) ha1_b ?_ (by norm_num)).trans (by norm_num))
      have d1 := hm2 h13_b ha0_b (by norm_num); have d2 := hm2 hc2_b ha1_b zero_le_one
      have d3 := hm2 hc5_b hak_b (by norm_num)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have b3 : r₂ * ((p₀ - ct * p₁) * r₀ + (p₁ - ct * p₀) * r₁ + (1 - ct ^ 2) * r₂) ≤ 1 / 1000 :=
        by
      refine (le_abs_self _).trans ((hm2 (B := 1) hak_b ?_ (by norm_num)).trans (by norm_num))
      have := hm2 hc4_b ha0_b (by norm_num); have := hm2 hc5_b ha1_b (by norm_num)
      have := hm2 hc6_b hak_b zero_le_one
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hQ : (r₀ * ((1 - p₁ ^ 2) * r₀ + (-ct + p₀ * p₁) * r₁ + (p₀ - ct * p₁) * r₂) +
        r₁ * ((-ct + p₀ * p₁) * r₀ + (1 - p₀ ^ 2) * r₁ + (p₁ - ct * p₀) * r₂) +
        r₂ * ((p₀ - ct * p₁) * r₀ + (p₁ - ct * p₀) * r₁ + (1 - ct ^ 2) * r₂)) / det ≤ 1 / 2 := by
      rw [div_le_iff₀ hdet_p]; linarith [hdet_lo.1]
    linarith
  have hdyy : 1 / 2 ≤ linkInner Z σ (Sum.inr yv) (Sum.inr yv) := by
    rw [htri, hZ.2.2.2.2.2.1, Real.cos_zero]
    exact edge_dyy_coarse hct_b hp0_b hp1_b hy0_b hy1_b hyk_b hc1_b hc2_b hc3_b hc4_b hc5_b hdet_lo
  exact orth_ratio_fin hnum hdww hdyy

lemma edge_link_bipSusp {Z : SphComplex VXY}
    (hpert : IsMetricPerturbation (sphericalJoin complexX complexY) Z eps0)
    (i : Fin 11) (k : VY) :
    let σ : Finset VXY := {Sum.inl (i, false), Sum.inl (i, true), Sum.inr k}
    σ ∈ Z.faces ∧
    ∃ (w₀ w₁ ym yp : LinkVert Z σ),
      w₀.1 = Sum.inl (apx i false) ∧ w₁.1 = Sum.inl (apx i true) ∧
      ym.1 = Sum.inr (k - 1) ∧ yp.1 = Sum.inr (k + 1) ∧
      IsBipSusp (linkComplex Z σ) {w₀} {w₁} ym yp := by
  intro σ
  have hZ := hpert.1
  have hfaces := hpert.2.1
  have hlen := hpert.2.2
  have hcos_close : ∀ u v : VXY, u ≠ v →
      ({u, v} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces →
      |Real.cos (Z.len u v) - Real.cos ((sphericalJoin complexX complexY).len u v)| ≤ eps0 :=
    fun u v huv hf => (Real.abs_cos_sub_cos_le _ _).trans (hlen u v huv hf).le
  have hσJ : σ ∈ (sphericalJoin complexX complexY).faces := by
    have : σ = ({(i, false), (i, true)} : Finset VX).image Sum.inl ∪
        ({k} : Finset VY).image Sum.inr := by ext z; simp [σ]
    rw [this]
    exact mk_join_face (Or.inr ⟨by simp, i, false, fun z hz => by simp [triFace] at hz ⊢; tauto⟩)
      (Or.inr (Or.inl ⟨k, rfl⟩)) (Or.inl ⟨(i, false), by simp⟩)
  have hσZ : σ ∈ Z.faces := hfaces ▸ hσJ
  refine ⟨hσZ, ?_⟩
  have hmk_w : ∀ s : Bool, (Sum.inl (apx i s) : VXY) ∉ σ ∧
      insert (Sum.inl (apx i s)) σ ∈ Z.faces := fun s => by
    have hne0 : apx i s ≠ (i, false) := fun h => apx_fst_ne i s (congr_arg Prod.fst h)
    have hne1 : apx i s ≠ (i, true) := fun h => apx_fst_ne i s (congr_arg Prod.fst h)
    refine ⟨by simp [σ, hne0, hne1],
      hfaces ▸ ?_⟩
    have : insert (Sum.inl (apx i s)) σ =
        (triFace i s).image Sum.inl ∪ ({k} : Finset VY).image Sum.inr := by
      ext z; simp [σ, triFace]; tauto
    rw [this]
    exact mk_join_face (Or.inr ⟨by simp [triFace], i, s, Finset.Subset.refl _⟩)
      (Or.inr (Or.inl ⟨k, rfl⟩)) (Or.inl ⟨apx i s, by simp [triFace]⟩)
  have hmk_y : ∀ y : VY, (y = k - 1 ∨ y = k + 1) →
      (Sum.inr y : VXY) ∉ σ ∧ insert (Sum.inr y) σ ∈ Z.faces := fun y hy => by
    have hyk : y ≠ k := by
      rcases hy with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
    refine ⟨by simp [σ, hyk], hfaces ▸ ?_⟩
    have : insert (Sum.inr y) σ = ({(i, false), (i, true)} : Finset VX).image Sum.inl ∪
        ({k, y} : Finset VY).image Sum.inr := by ext z; simp [σ]; tauto
    rw [this]
    exact mk_join_face (Or.inr ⟨by simp, i, false, fun z hz => by simp [triFace] at hz ⊢; tauto⟩)
      (Or.inr ((pair_mem_Y_iff hyk.symm).mpr (by
        rcases hy with rfl | rfl <;> [exact Or.inr (by abel); exact Or.inl rfl])))
      (Or.inr ⟨k, by simp⟩)
  let w₀ : LinkVert Z σ := ⟨Sum.inl (apx i false), hmk_w false⟩
  let w₁ : LinkVert Z σ := ⟨Sum.inl (apx i true), hmk_w true⟩
  let ym : LinkVert Z σ := ⟨Sum.inr (k - 1), hmk_y (k - 1) (Or.inl rfl)⟩
  let yp : LinkVert Z σ := ⟨Sum.inr (k + 1), hmk_y (k + 1) (Or.inr rfl)⟩
  have hprops := linkComplex_props hZ hσZ
  have hw01 : w₀ ≠ w₁ := fun h =>
    apx_false_ne_true i (Sum.inl.inj (congr_arg Subtype.val h))
  have hymp : ym ≠ yp := fun h => by
    have : k - 1 = k + 1 := Sum.inr.inj (congr_arg Subtype.val h)
    fin_cases k <;> cases this
  have hcover : ∀ u : LinkVert Z σ, u = w₀ ∨ u = w₁ ∨ u = ym ∨ u = yp := fun u => by
    rcases u with ⟨x | y, hnot, hins⟩
    rw [hfaces] at hins
    · have hxf : ({(i, false), (i, true), x} : Finset VX) ∈ complexX.faces := by
        have hL : leftVerts (insert (Sum.inl x) σ) = {(i, false), (i, true), x} := by
          ext z; simp [leftVerts, σ]; tauto
        have hLf : leftVerts _ = ∅ ∨ leftVerts _ ∈ complexX.faces := hins.2.1
        rw [hL] at hLf; exact hLf.resolve_left (Finset.insert_ne_empty _ _)
      rcases hxf with ⟨_, j, s, hsub⟩
      have h0 : (i, false) ∈ triFace j s := hsub (by simp)
      have h1 : (i, true) ∈ triFace j s := hsub (by simp)
      have hji : j = i := by
        simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with h | h | h
        · exact (congr_arg Prod.fst h).symm
        · exact absurd (congr_arg Prod.snd h) Bool.false_ne_true
        · rcases h1 with h' | h' | h'
          · exact absurd (congr_arg Prod.snd h') Bool.false_ne_true.symm
          · exact (congr_arg Prod.fst h').symm
          · exact absurd (congr_arg Prod.snd (h.trans h'.symm)) Bool.false_ne_true
      subst j
      have hx : x ∈ triFace i s := hsub (by simp)
      simp only [triFace, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd (by simp [σ]) hnot
      · exact absurd (by simp [σ]) hnot
      · cases s
        · exact Or.inl (Subtype.ext rfl)
        · exact Or.inr (Or.inl (Subtype.ext rfl))
    · have hyk : y ≠ k := fun h => hnot (by simp [σ, h])
      have hyf : ({k, y} : Finset VY) ∈ complexY.faces := by
        have hR : rightVerts (insert (Sum.inr y) σ) = {k, y} := by
          ext z; simp [rightVerts, σ]; tauto
        have hinsJ : insert (Sum.inr y) σ ∈ (sphericalJoin complexX complexY).faces :=
          by rwa [← hfaces]
        have hRf : rightVerts _ = ∅ ∨ rightVerts _ ∈ complexY.faces := hinsJ.2.2
        rw [hR] at hRf; exact hRf.resolve_left (Finset.insert_ne_empty _ _)
      rcases (pair_mem_Y_iff hyk.symm).mp hyf with rfl | hky
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
      · have : y = k - 1 := eq_sub_of_add_eq hky.symm
        subst this; exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
  -- Compute coarse near-orthogonality |cos(L.len w y)| ≤ 1/1000
  have hjoin_uv : ∀ (x : VX) (y : VY), |Real.cos (Z.len (Sum.inl x) (Sum.inr y))| ≤ eps0 :=
    fun x y => by
      have hf : ({Sum.inl x, Sum.inr y} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces :=
          by
        have : ({Sum.inl x, Sum.inr y} : Finset VXY) =
            ({x} : Finset VX).image Sum.inl ∪ ({y} : Finset VY).image Sum.inr := by ext z; simp
        rw [this]
        exact mk_join_face (Or.inr (valid_X.2.1 x)) (Or.inr (valid_Y.2.1 y)) (Or.inl ⟨x, by simp⟩)
      have h := hcos_close (Sum.inl x) (Sum.inr y) (by simp) hf
      simpa [sphericalJoin, Real.cos_pi_div_two] using h
  have hct_close : |Real.cos (Z.len (Sum.inl (i, false)) (Sum.inl (i, true))) - (-3 / 4)| ≤ eps0 :=
      by
    have hf : ({(Sum.inl (i, false) : VXY), Sum.inl (i, true)} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inl (i, false) : VXY), Sum.inl (i, true)} : Finset VXY) =
          ({(i, false), (i, true)} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by
        ext z; simp
      rw [this]
      exact mk_join_face (Or.inr ⟨by simp, i, false, fun z hz => by simp [triFace] at hz ⊢; tauto⟩)
        (Or.inl rfl) (Or.inl ⟨(i, false), by simp⟩)
    have h := hcos_close _ _ (by simp) hf
    simpa [sphericalJoin, complexX, cos_thetaX] using h
  have hca_close : ∀ (c s : Bool),
      |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, c))) - 1 / 6| ≤ eps0 := fun c s => by
    have hne : apx i s ≠ (i, c) := fun h => apx_fst_ne i s (congr_arg Prod.fst h)
    have hf : ({(Sum.inl (apx i s) : VXY), Sum.inl (i, c)} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inl (apx i s) : VXY), Sum.inl (i, c)} : Finset VXY) =
          ({apx i s, (i, c)} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by
        ext z; simp
      rw [this]
      exact mk_join_face (Or.inr ⟨by simp, i, s, fun z hz => by
        cases c <;> simp [triFace] at hz ⊢ <;> tauto⟩) (Or.inl rfl) (Or.inl ⟨apx i s, by simp⟩)
    have h := hcos_close _ _ (by simp [hne]) hf
    simpa [sphericalJoin, complexX, hne, apx_fst_ne i s, cos_alphaX] using h
  have hcb_close : ∀ y : VY, (y = k - 1 ∨ y = k + 1) →
      |Real.cos (Z.len (Sum.inr y) (Sum.inr k)) - (-1 / 2)| ≤ eps0 := fun y hy => by
    have hyk : y ≠ k := by
      rcases hy with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
    have hf : ({(Sum.inr y : VXY), Sum.inr k} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inr y : VXY), Sum.inr k} : Finset VXY) =
          (∅ : Finset VX).image Sum.inl ∪ ({y, k} : Finset VY).image Sum.inr := by ext z; simp
      rw [this]
      exact mk_join_face (Or.inl rfl) (Or.inr ((pair_mem_Y_iff hyk).mpr (by
        rcases hy with rfl | rfl <;> [exact Or.inl (by abel); exact Or.inr rfl])))
        (Or.inr ⟨y, by simp⟩)
    have h := hcos_close _ _ (by simp [hyk]) hf
    simpa [sphericalJoin, complexY, hyk, cos_lenY] using h
  have horth_wy : ∀ (w y : LinkVert Z σ), (w = w₀ ∨ w = w₁) → (y = ym ∨ y = yp) →
      |Real.cos ((linkComplex Z σ).len w y)| ≤ 1 / 1000 := by
    intro w y hw hy
    obtain ⟨s, rfl⟩ : ∃ s : Bool, w = (if s then w₁ else w₀) := by
      rcases hw with rfl | rfl <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]
    have hw_val : (if s then w₁ else w₀).1 = Sum.inl (apx i s) := by cases s <;> rfl
    obtain ⟨yv, hyv, hy_val⟩ : ∃ yv : VY, (yv = k - 1 ∨ yv = k + 1) ∧ y.1 = Sum.inr yv := by
      rcases hy with rfl | rfl
      · exact ⟨k - 1, Or.inl rfl, rfl⟩
      · exact ⟨k + 1, Or.inr rfl, rfl⟩
    have hwy : (if s then w₁ else w₀) ≠ y := fun h => by
      have := congr_arg Subtype.val h; rw [hw_val, hy_val] at this; cases this
    have hrat : |linkInner Z σ (Sum.inl (apx i s)) (Sum.inr yv) /
        (Real.sqrt (linkInner Z σ (Sum.inl (apx i s)) (Sum.inl (apx i s))) *
          Real.sqrt (linkInner Z σ (Sum.inr yv) (Sum.inr yv)))| ≤ 1 / 1000 :=
      edge_link_orth_aux hZ i k s yv hσZ hct_close (hca_close false s) (hca_close true s)
        (hcb_close yv hyv) hjoin_uv
    dsimp [linkComplex]
    rw [if_neg hwy, hw_val, hy_val,
      Real.cos_arccos (by linarith [(abs_le.mp hrat).1]) (by linarith [(abs_le.mp hrat).2])]
    exact hrat
  have hmk_wy : ∀ (s : Bool) (yv : VY), (yv = k - 1 ∨ yv = k + 1) →
      σ ∪ ({Sum.inl (apx i s), Sum.inr yv} : Finset VXY) ∈ Z.faces := fun s yv hyv => by
    rw [hfaces]
    have hyk : yv ≠ k := by
      rcases hyv with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
    have : σ ∪ ({Sum.inl (apx i s), Sum.inr yv} : Finset VXY) =
        (triFace i s).image Sum.inl ∪ ({k, yv} : Finset VY).image Sum.inr := by
      ext z; simp [σ, triFace]; tauto
    rw [this]
    exact mk_join_face (Or.inr ⟨by simp [triFace], i, s, Finset.Subset.refl _⟩)
      (Or.inr ((pair_mem_Y_iff hyk.symm).mpr (by
        rcases hyv with rfl | rfl <;> [exact Or.inr (by abel); exact Or.inl rfl])))
      (Or.inl ⟨apx i s, by simp [triFace]⟩)
  refine ⟨w₀, w₁, ym, yp, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { sym := hprops.2.2.2.1
      diag := hprops.2.2.2.2.1
      pd := hprops.2.2.2.2.2.2.2
      down := hprops.2.1
      disjAB := by simp [hw01]
      ym_not := And.intro
        (fun h => by cases congr_arg Subtype.val (Finset.mem_singleton.mp h))
        (fun h => by cases congr_arg Subtype.val (Finset.mem_singleton.mp h))
      yp_not := And.intro
        (fun h => by cases congr_arg Subtype.val (Finset.mem_singleton.mp h))
        (fun h => by cases congr_arg Subtype.val (Finset.mem_singleton.mp h))
      ym_ne_yp := hymp
      cover := fun u => by simp [hcover u]
      sing := hprops.2.2.1
      susp := fun τ hτ hAB => by
        rcases hAB with hs | hs
        · have hτeq : τ = {w₀} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hτ.1, fun u hu => Finset.mem_singleton.mp (hs hu)⟩
          subst hτeq
          have himg2 : ∀ (a b : LinkVert Z σ),
              σ ∪ (insert a ({b} : Finset (LinkVert Z σ))).image Subtype.val =
                σ ∪ {b.1, a.1} := fun a b => Finset.ext fun z => by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun h => h.imp_right fun hi => ?_, fun h => h.imp_right fun hi => ?_⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
              rcases Finset.mem_insert.mp hu with rfl | hb'
              · exact Or.inr rfl
              · exact Or.inl (congr_arg Subtype.val (Finset.mem_singleton.mp hb'))
            · rcases hi with rfl | rfl
              · exact Finset.mem_image_of_mem Subtype.val
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              · exact Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a {b})
          refine ⟨⟨Finset.insert_nonempty _ _, ?_⟩, ⟨Finset.insert_nonempty _ _, ?_⟩⟩
          · rw [himg2]; exact hmk_wy false (k - 1) (Or.inl rfl)
          · rw [himg2]; exact hmk_wy false (k + 1) (Or.inr rfl)
        · have hτeq : τ = {w₁} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hτ.1, fun u hu => Finset.mem_singleton.mp (hs hu)⟩
          subst hτeq
          have himg2 : ∀ (a b : LinkVert Z σ),
              σ ∪ (insert a ({b} : Finset (LinkVert Z σ))).image Subtype.val =
                σ ∪ {b.1, a.1} := fun a b => Finset.ext fun z => by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun h => h.imp_right fun hi => ?_, fun h => h.imp_right fun hi => ?_⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
              rcases Finset.mem_insert.mp hu with rfl | hb'
              · exact Or.inr rfl
              · exact Or.inl (congr_arg Subtype.val (Finset.mem_singleton.mp hb'))
            · rcases hi with rfl | rfl
              · exact Finset.mem_image_of_mem Subtype.val
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              · exact Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a {b})
          refine ⟨⟨Finset.insert_nonempty _ _, ?_⟩, ⟨Finset.insert_nonempty _ _, ?_⟩⟩
          · rw [himg2]; exact hmk_wy true (k - 1) (Or.inl rfl)
          · rw [himg2]; exact hmk_wy true (k + 1) (Or.inr rfl)
      split_face := fun τ hτ => by
        have hnw : ¬ (w₀ ∈ τ ∧ w₁ ∈ τ) := fun ⟨h0, h1⟩ => by
          have hf : σ ∪ τ.image Subtype.val ∈ (sphericalJoin complexX complexY).faces :=
            hfaces ▸ hτ.2
          have hL := hf.2.1.resolve_left (Finset.ne_empty_of_mem
            (show (i, false) ∈ leftVerts _ by simp [leftVerts, σ]))
          have h4 : (blkVerts i).card ≤ 3 := (Finset.card_le_card fun z hz => by
            simp only [blkVerts, Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [leftVerts, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inl (by simp [σ])
            · exact Or.inl (by simp [σ])
            · exact Or.inr (Finset.mem_image_of_mem Subtype.val h0)
            · exact Or.inr (Finset.mem_image_of_mem Subtype.val h1)).trans (card_le_three_X hL)
          have h4eq : (blkVerts i).card = 4 := by
            dsimp [blkVerts]
            have hn1 : (i, false) ∉ ({(i, true), apx i false, apx i true} : Finset VX) := by
              intro hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h
              · exact Bool.false_ne_true (congr_arg Prod.snd h)
              · exact apx_fst_ne i false (congr_arg Prod.fst h).symm
              · exact apx_fst_ne i true (congr_arg Prod.fst h).symm
            have hn2 : (i, true) ∉ ({apx i false, apx i true} : Finset VX) := fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact apx_fst_ne i false (congr_arg Prod.fst h).symm
              · exact apx_fst_ne i true (congr_arg Prod.fst h).symm
            rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
              Finset.card_pair (apx_false_ne_true i)]
          omega
        have hny : ¬ (ym ∈ τ ∧ yp ∈ τ) := fun ⟨hm, hp⟩ => by
          have hf : σ ∪ τ.image Subtype.val ∈ (sphericalJoin complexX complexY).faces :=
            hfaces ▸ hτ.2
          have hR := hf.2.2.resolve_left (Finset.ne_empty_of_mem
            (show k ∈ rightVerts _ by simp [rightVerts, σ]))
          have h3 : ({k, k - 1, k + 1} : Finset VY).card ≤ 2 :=
            (Finset.card_le_card fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              simp only [rightVerts, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union]
              rcases hz with rfl | rfl | rfl
              · exact Or.inl (by simp [σ])
              · exact Or.inr (Finset.mem_image_of_mem Subtype.val hm)
              · exact Or.inr (Finset.mem_image_of_mem Subtype.val hp)).trans (card_le_two_Y hR)
          have h3eq : ({k, k - 1, k + 1} : Finset VY).card = 3 := by
            fin_cases k <;> rfl
          omega
        have hm_self : ∀ (a b : LinkVert Z σ), a ∈ insert a ({b} : Finset (LinkVert Z σ)) :=
          fun a b => Finset.mem_insert_self a {b}
        have hm_snd : ∀ (a b : LinkVert Z σ), b ∈ insert a ({b} : Finset (LinkVert Z σ)) :=
          fun a b => Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        by_cases h1 : w₁ ∈ τ <;> by_cases hp : yp ∈ τ
        · right; right; right; intro u hu
          rcases hcover u with rfl | rfl | rfl | rfl
          · exact absurd ⟨hu, h1⟩ hnw
          · exact hm_snd yp w₁
          · exact absurd ⟨hu, hp⟩ hny
          · exact hm_self yp w₁
        · right; right; left; intro u hu
          rcases hcover u with rfl | rfl | rfl | rfl
          · exact absurd ⟨hu, h1⟩ hnw
          · exact hm_snd ym w₁
          · exact hm_self ym w₁
          · exact absurd hu hp
        · right; left; intro u hu
          rcases hcover u with rfl | rfl | rfl | rfl
          · exact hm_snd yp w₀
          · exact absurd hu h1
          · exact absurd ⟨hu, hp⟩ hny
          · exact hm_self yp w₀
        · left; intro u hu
          rcases hcover u with rfl | rfl | rfl | rfl
          · exact hm_snd ym w₀
          · exact absurd hu h1
          · exact hm_self ym w₀
          · exact absurd hu hp
      near_orth := fun u hu => by
        have hu' : u = w₀ ∨ u = w₁ := by simpa using hu
        exact ⟨horth_wy u ym hu' (Or.inl rfl), horth_wy u yp hu' (Or.inr rfl)⟩
      eq_norm := fun τ _ hAB w hw => pair_norm_le_25 hprops.2.2.2.1 hprops.2.2.2.2.1
        (by rcases hAB with hs | hs <;>
            exact (Finset.card_le_card hs).trans (by simp))
        (fun u hu v hv huv => by
          exfalso; rcases hAB with hs | hs <;>
            exact huv ((Finset.mem_singleton.mp (hs hu)).trans
              (Finset.mem_singleton.mp (hs hv)).symm)) w hw }

lemma finset_pair_eq_or {α : Type*} [DecidableEq α] {p q r s : α}
    (he : ({p, q} : Finset α) = {r, s}) : (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have h1 : p ∈ ({r, s} : Finset α) := he ▸ Finset.mem_insert_self p {q}
  have h2 : q ∈ ({r, s} : Finset α) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have h3 : r ∈ ({p, q} : Finset α) := he.symm ▸ Finset.mem_insert_self r {s}
  have h4 : s ∈ ({p, q} : Finset α) :=
    he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4; tauto

lemma link_eq_case {cab cax cbx gx ak bk cab0 cax0 cbx0 N A B : ℝ}
    (hgx : |gx| ≤ 1 / 10000) (hak : |ak| ≤ 1 / 10000) (hbk : |bk| ≤ 1 / 10000)
    (hcab : |cab - cab0| ≤ 1 / 10000) (hcax : |cax - cax0| ≤ 1 / 10000)
    (hcbx : |cbx - cbx0| ≤ 1 / 10000)
    (hcab0 : |cab0| ≤ 1) (hcax0 : |cax0| ≤ 1) (hcbx0 : |cbx0| ≤ 1)
    (hN0 : 0 ≤ N) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hN : |cab0 - cax0 * cbx0| + 1 / 100 ≤ N)
    (hA : A + 1 / 100 ≤ 1 - cax0 ^ 2) (hB : B + 1 / 100 ≤ 1 - cbx0 ^ 2)
    (hok : N ^ 2 ≤ (81 / 100) * (A * B)) :
    (cab * (1 - gx ^ 2) - (cax * (cbx - gx * bk) + ak * (bk - gx * cbx))) ^ 2 ≤
      (81 / 100) *
        ((1 - gx ^ 2 - (cax * (cax - gx * ak) + ak * (ak - gx * cax))) *
         (1 - gx ^ 2 - (cbx * (cbx - gx * bk) + bk * (bk - gx * cbx)))) := by
  have hm : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → 0 ≤ X → |x * y| ≤ X * Y := by
    intro x y X Y hx hy hX; rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hX
  have bcab : |cab| ≤ 2 := by
    have := abs_le.mp hcab; have := abs_le.mp hcab0; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have bcax : |cax| ≤ 2 := by
    have := abs_le.mp hcax; have := abs_le.mp hcax0; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have bcbx : |cbx| ≤ 2 := by
    have := abs_le.mp hcbx; have := abs_le.mp hcbx0; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have bg2 : gx ^ 2 ≤ 1 / 10000 := by
    have h := (hm hgx hgx (by norm_num)).trans (by norm_num : _ ≤ (1 / 10000 : ℝ))
    rwa [← sq, abs_of_nonneg (sq_nonneg gx)] at h
  have hprod : ∀ {p q p0 q0 : ℝ}, |p - p0| ≤ 1 / 10000 → |q - q0| ≤ 1 / 10000 →
      |p| ≤ 2 → |q0| ≤ 1 → |p * q - p0 * q0| ≤ 1 / 1000 := by
    intro p q p0 q0 hp hq hp2 hq0
    rw [show p * q - p0 * q0 = p * (q - q0) + (p - p0) * q0 from by ring]
    have e1 := (hm hp2 hq (by norm_num)).trans (by norm_num : _ ≤ (1 / 2000 : ℝ))
    have e2 := (hm hp hq0 (by norm_num)).trans (by norm_num : _ ≤ (1 / 2000 : ℝ))
    exact (abs_add_le _ _).trans (by linarith)
  have htail : ∀ {c u v : ℝ}, |c| ≤ 2 → |u| ≤ 1 / 10000 → |v| ≤ 1 / 10000 →
      |u * (v - gx * c)| ≤ 1 / 1000 := by
    intro c u v hc hu hv
    have e0 := (hm hgx hc (by norm_num)).trans (by norm_num : _ ≤ (1 / 1000 : ℝ))
    have e1 : |v - gx * c| ≤ 1 := (abs_sub _ _).trans (by linarith)
    exact (hm hu e1 (by norm_num)).trans (by norm_num)
  have hgx3 : ∀ {c v : ℝ}, |c| ≤ 2 → |v| ≤ 1 / 10000 → |c * (gx * v)| ≤ 1 / 1000 := by
    intro c v hc hv
    exact (hm hc (hm hgx hv (by norm_num)) (by norm_num)).trans (by norm_num)
  have bN : |cab * (1 - gx ^ 2) - (cax * (cbx - gx * bk) + ak * (bk - gx * cbx))| ≤ N := by
    rw [show cab * (1 - gx ^ 2) - (cax * (cbx - gx * bk) + ak * (bk - gx * cbx)) =
      (cab0 - cax0 * cbx0) + (cab - cab0) - cab * gx ^ 2 - (cax * cbx - cax0 * cbx0) +
        cax * (gx * bk) - ak * (bk - gx * cbx) from by ring]
    have e1 := abs_le.mp hcab
    have e2 := abs_le.mp ((hm bcab (show |gx ^ 2| ≤ 1 / 10000 by
      rwa [abs_of_nonneg (sq_nonneg gx)]) (by norm_num)).trans (by norm_num : _ ≤ (1 / 1000 : ℝ)))
    have e3 := abs_le.mp (hprod hcax hcbx bcax hcbx0)
    have e4 := abs_le.mp (hgx3 bcax hbk)
    have e5 := abs_le.mp (htail bcbx hak hbk)
    have e0 := abs_le.mp (le_rfl : |cab0 - cax0 * cbx0| ≤ |cab0 - cax0 * cbx0|)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiag : ∀ {c c0 u D : ℝ}, |c - c0| ≤ 1 / 10000 → |c| ≤ 2 → |c0| ≤ 1 →
      |u| ≤ 1 / 10000 → D + 1 / 100 ≤ 1 - c0 ^ 2 →
      D ≤ 1 - gx ^ 2 - (c * (c - gx * u) + u * (u - gx * c)) := by
    intro c c0 u D hc hc2 hc0 hu hD
    rw [show 1 - gx ^ 2 - (c * (c - gx * u) + u * (u - gx * c)) =
      (1 - c0 ^ 2) - gx ^ 2 - (c * c - c0 * c0) + c * (gx * u) - u * (u - gx * c) from by ring]
    have e1 := abs_le.mp (hprod hc hc hc2 hc0)
    have e2 := abs_le.mp (hgx3 hc2 hu)
    have e3 := abs_le.mp (htail hc2 hu hu)
    linarith [sq c0]
  have bA := hdiag hcax bcax hcax0 hak hA
  have bB := hdiag hcbx bcbx hcbx0 hbk hB
  have hN2 : (cab * (1 - gx ^ 2) - (cax * (cbx - gx * bk) + ak * (bk - gx * cbx))) ^ 2 ≤ N ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hN0])
  have hAB := mul_le_mul bA bB hB0 (hA0.trans bA)
  linarith

lemma link_eq_sq_le {cab cax cbx gx ak bk cab0 cax0 cbx0 : ℝ}
    (hgx : |gx| ≤ eps0) (hak : |ak| ≤ eps0) (hbk : |bk| ≤ eps0)
    (hcab : |cab - cab0| ≤ eps0) (hcax : |cax - cax0| ≤ eps0) (hcbx : |cbx - cbx0| ≤ eps0)
    (h3 : (cab0 = 1 / 6 ∧
        ((cax0 = -3 / 4 ∧ cbx0 = 1 / 6) ∨ (cax0 = 1 / 6 ∧ cbx0 = -3 / 4))) ∨
      (cab0 = -3 / 4 ∧ cax0 = 1 / 6 ∧ cbx0 = 1 / 6)) :
    (cab - (cax * (cbx - gx * bk) + ak * (bk - gx * cbx)) / (1 - gx ^ 2)) ^ 2 ≤
      (81 / 100) *
        ((1 - (cax * (cax - gx * ak) + ak * (ak - gx * cax)) / (1 - gx ^ 2)) *
         (1 - (cbx * (cbx - gx * bk) + bk * (bk - gx * cbx)) / (1 - gx ^ 2))) := by
  have he : ∀ {t : ℝ}, t ≤ eps0 → t ≤ 1 / 10000 := fun h =>
    h.trans (by unfold eps0; norm_num)
  have hd_pos : 0 < 1 - gx ^ 2 := by
    have := abs_le.mp (he hgx); nlinarith
  have h1 : ∀ p : ℝ, cab - p / (1 - gx ^ 2) = (cab * (1 - gx ^ 2) - p) / (1 - gx ^ 2) := fun p =>
    by rw [sub_div, mul_div_cancel_right₀ cab hd_pos.ne']
  have h2 : ∀ q : ℝ, 1 - q / (1 - gx ^ 2) = (1 - gx ^ 2 - q) / (1 - gx ^ 2) := fun q => by
    rw [sub_div, div_self hd_pos.ne']
  rw [h1, h2, h2, div_pow]
  have hmul : ∀ a b d : ℝ, (81 / 100) * (a / d * (b / d)) = (81 / 100) * (a * b) / d ^ 2 :=
    fun _ _ _ => by ring
  rw [hmul]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rcases h3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
  · exact link_eq_case (he hgx) (he hak) (he hbk) (he hcab) (he hcax) (he hcbx)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (N := 1 / 3) (A := 2 / 5) (B := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact link_eq_case (he hgx) (he hak) (he hbk) (he hcab) (he hcax) (he hcbx)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (N := 1 / 3) (A := 9 / 10) (B := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact link_eq_case (he hgx) (he hak) (he hbk) (he hcab) (he hcax) (he hcbx)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (N := 4 / 5) (A := 19 / 20) (B := 19 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma card_triple_Y (k : VY) : ({k, k - 1, k + 1} : Finset VY).card = 3 := by
  fin_cases k <;> rfl

lemma vtx_orth_ratio_le {num daa dyy ax gx ak yx yk : ℝ}
    (hnum : |num| ≤ 1 / 10000) (hdet : 9 / 10 ≤ 1 - gx ^ 2)
    (b_ax : |ax| ≤ 4 / 5) (b_gx : |gx| ≤ 1 / 100000) (b_ak : |ak| ≤ 1 / 100000)
    (b_yx : |yx| ≤ 1 / 100000) (b_yk : |yk| ≤ 3 / 5)
    (hdaa_eq : daa = 1 - (ax * (ax - gx * ak) + ak * (ak - gx * ax)) / (1 - gx ^ 2))
    (hdyy_eq : dyy = 1 - (yx * (yx - gx * yk) + yk * (yk - gx * yx)) / (1 - gx ^ 2)) :
    |num / (Real.sqrt daa * Real.sqrt dyy)| ≤ 1 / 1000 := by
  have hdp : 0 < 1 - gx ^ 2 := by linarith
  have hm : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → 0 ≤ P → |p * q| ≤ P * Q := by
    intro p q P Q hp hq hP; rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hP
  have hdaa : 1 / 4 ≤ daa := by
    rw [hdaa_eq]
    have d1 := hm (Q := 5 / 6) b_ax (((abs_sub _ _).trans
      (add_le_add b_ax (hm b_gx b_ak (by norm_num)))).trans (by norm_num)) (by norm_num)
    have d2 := hm (Q := 1) b_ak (((abs_sub _ _).trans
      (add_le_add b_ak (hm b_gx b_ax (by norm_num)))).trans (by norm_num)) (by norm_num)
    have hN : (ax * (ax - gx * ak) + ak * (ak - gx * ax)) / (1 - gx ^ 2) ≤ 3 / 4 := by
      rw [div_le_iff₀ hdp]
      have := ((le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add d1 d2))).trans
        (by norm_num : _ ≤ (67 / 100 : ℝ))
      linarith
    linarith
  have hdyy : 1 / 2 ≤ dyy := by
    rw [hdyy_eq]
    have d1 := hm (Q := 1) b_yx (((abs_sub _ _).trans
      (add_le_add b_yx (hm b_gx b_yk (by norm_num)))).trans (by norm_num)) (by norm_num)
    have d2 := hm (Q := 13 / 20) b_yk (((abs_sub _ _).trans
      (add_le_add b_yk (hm b_gx b_yx (by norm_num)))).trans (by norm_num)) (by norm_num)
    have hN : (yx * (yx - gx * yk) + yk * (yk - gx * yx)) / (1 - gx ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hdp]
      have := ((le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add d1 d2))).trans
        (by norm_num : _ ≤ (2 / 5 : ℝ))
      linarith
    linarith
  have hden : 1 / 4 ≤ Real.sqrt daa * Real.sqrt dyy := by
    rw [← Real.sqrt_mul (by linarith), show (1 / 4 : ℝ) = Real.sqrt (1 / 16) from by norm_num]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul hdaa hdyy (by norm_num) (by linarith)])
  have hden_p : 0 < Real.sqrt daa * Real.sqrt dyy := by linarith
  rw [abs_div, abs_of_pos hden_p, div_le_iff₀ hden_p]; linarith

lemma vtx_link_bipSusp {Z : SphComplex VXY}
    (hpert : IsMetricPerturbation (sphericalJoin complexX complexY) Z eps0)
    (x : VX) (k : VY) :
    let σ : Finset VXY := {Sum.inl x, Sum.inr k}
    σ ∈ Z.faces ∧
    ∃ (A B : Finset (LinkVert Z σ)) (u₀ u₃ u₄ ym yp : LinkVert Z σ),
      u₀ ∈ A ∧ u₃ ∈ B ∧ u₄ ∈ B ∧
      u₀.1 = Sum.inl (x.1, !x.2) ∧
      u₃.1 = Sum.inl (prevBlk x, false) ∧ u₄.1 = Sum.inl (prevBlk x, true) ∧
      ym.1 = Sum.inr (k - 1) ∧ yp.1 = Sum.inr (k + 1) ∧
      IsBipSusp (linkComplex Z σ) A B ym yp := by
  intro σ
  have hZ := hpert.1; have hfaces := hpert.2.1; have hlen := hpert.2.2
  have hcos_close : ∀ u v : VXY, u ≠ v →
      ({u, v} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces →
      |Real.cos (Z.len u v) - Real.cos ((sphericalJoin complexX complexY).len u v)| ≤ eps0 :=
    fun u v huv hf => (Real.abs_cos_sub_cos_le _ _).trans (hlen u v huv hf).le
  have hσJ : σ ∈ (sphericalJoin complexX complexY).faces := by
    have : σ = ({x} : Finset VX).image Sum.inl ∪ ({k} : Finset VY).image Sum.inr := by
      ext z; simp [σ]
    rw [this]; exact mk_join_face (Or.inr (valid_X.2.1 x)) (Or.inr (valid_Y.2.1 k))
      (Or.inl ⟨x, by simp⟩)
  have hσZ : σ ∈ Z.faces := hfaces ▸ hσJ
  refine ⟨hσZ, ?_⟩
  have hd := x_neighbors_distinct x
  have hmk_x : ∀ v : VX, v ≠ x → ({x, v} : Finset VX) ∈ complexX.faces →
      (Sum.inl v : VXY) ∉ σ ∧ insert (Sum.inl v) σ ∈ Z.faces := fun v hv hf => by
    refine ⟨by simp [σ, hv], hfaces ▸ ?_⟩
    have : insert (Sum.inl v) σ =
        ({x, v} : Finset VX).image Sum.inl ∪ ({k} : Finset VY).image Sum.inr := by
      ext z; simp [σ]; tauto
    rw [this]; exact mk_join_face (Or.inr hf) (Or.inr (valid_Y.2.1 k)) (Or.inl ⟨x, by simp⟩)
  have hmk_y : ∀ y : VY, (y = k - 1 ∨ y = k + 1) →
      (Sum.inr y : VXY) ∉ σ ∧ insert (Sum.inr y) σ ∈ Z.faces := fun y hy => by
    have hyk : y ≠ k := by
      rcases hy with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
    refine ⟨by simp [σ, hyk], hfaces ▸ ?_⟩
    have : insert (Sum.inr y) σ =
        ({x} : Finset VX).image Sum.inl ∪ ({k, y} : Finset VY).image Sum.inr := by
      ext z; simp [σ]; tauto
    rw [this]; exact mk_join_face (Or.inr (valid_X.2.1 x))
      (Or.inr ((pair_mem_Y_iff hyk.symm).mpr (by
        rcases hy with rfl | rfl <;> [exact Or.inr (by abel); exact Or.inl rfl])))
      (Or.inr ⟨k, by simp⟩)
  let u₀ : LinkVert Z σ := ⟨Sum.inl (x.1, !x.2),
    hmk_x _ hd.1 ((pair_mem_X_neighbors x _ hd.1).mpr (by simp))⟩
  let u₁ : LinkVert Z σ := ⟨Sum.inl (apx x.1 false),
    hmk_x _ hd.2.1 ((pair_mem_X_neighbors x _ hd.2.1).mpr (by simp))⟩
  let u₂ : LinkVert Z σ := ⟨Sum.inl (apx x.1 true),
    hmk_x _ hd.2.2.1 ((pair_mem_X_neighbors x _ hd.2.2.1).mpr (by simp))⟩
  let u₃ : LinkVert Z σ := ⟨Sum.inl (prevBlk x, false),
    hmk_x _ hd.2.2.2.1 ((pair_mem_X_neighbors x _ hd.2.2.2.1).mpr (by simp))⟩
  let u₄ : LinkVert Z σ := ⟨Sum.inl (prevBlk x, true),
    hmk_x _ hd.2.2.2.2.1 ((pair_mem_X_neighbors x _ hd.2.2.2.2.1).mpr (by simp))⟩
  let ym : LinkVert Z σ := ⟨Sum.inr (k - 1), hmk_y (k - 1) (Or.inl rfl)⟩
  let yp : LinkVert Z σ := ⟨Sum.inr (k + 1), hmk_y (k + 1) (Or.inr rfl)⟩
  let A : Finset (LinkVert Z σ) := {u₀, u₁, u₂}
  let B : Finset (LinkVert Z σ) := {u₃, u₄}
  have hprops := linkComplex_props hZ hσZ
  have hymp : ym ≠ yp := fun h => by
    have : k - 1 = k + 1 := Sum.inr.inj (congr_arg Subtype.val h)
    fin_cases k <;> cases this
  have hcover : ∀ u : LinkVert Z σ, u ∈ A ∨ u ∈ B ∨ u = ym ∨ u = yp := fun u => by
    rcases u with ⟨v | y, hnot, hins⟩; rw [hfaces] at hins
    · have hvx : v ≠ x := fun h => hnot (by simp [σ, h])
      have hvf : ({x, v} : Finset VX) ∈ complexX.faces := by
        have hL : leftVerts (insert (Sum.inl v) σ) = {x, v} := by ext z; simp [leftVerts, σ]; tauto
        have hLf : leftVerts _ = ∅ ∨ leftVerts _ ∈ complexX.faces := hins.2.1
        rw [hL] at hLf; exact hLf.resolve_left (Finset.insert_ne_empty _ _)
      rcases (pair_mem_X_neighbors x v hvx).mp hvf with h | h | h | h | h
      · exact Or.inl (by simp [A, show (⟨Sum.inl v, hnot,
          hfaces.symm ▸ hins⟩ : LinkVert Z σ) = u₀ from Subtype.ext (by simp [u₀, h])])
      · exact Or.inl (by simp [A, show (⟨Sum.inl v, hnot,
          hfaces.symm ▸ hins⟩ : LinkVert Z σ) = u₁ from Subtype.ext (by simp [u₁, h])])
      · exact Or.inl (by simp [A, show (⟨Sum.inl v, hnot,
          hfaces.symm ▸ hins⟩ : LinkVert Z σ) = u₂ from Subtype.ext (by simp [u₂, h])])
      · exact Or.inr (Or.inl (by simp [B, show (⟨Sum.inl v, hnot,
          hfaces.symm ▸ hins⟩ : LinkVert Z σ) = u₃ from Subtype.ext (by simp [u₃, h])]))
      · exact Or.inr (Or.inl (by simp [B, show (⟨Sum.inl v, hnot,
          hfaces.symm ▸ hins⟩ : LinkVert Z σ) = u₄ from Subtype.ext (by simp [u₄, h])]))
    · have hyk : y ≠ k := fun h => hnot (by simp [σ, h])
      have hyf : ({k, y} : Finset VY) ∈ complexY.faces := by
        have hR : rightVerts (insert (Sum.inr y) σ) = {k, y} :=
            by ext z; simp [rightVerts, σ]; tauto
        have hinsJ : insert (Sum.inr y) σ ∈ (sphericalJoin complexX complexY).faces :=
          hfaces ▸ hins
        have hRf : rightVerts _ = ∅ ∨ rightVerts _ ∈ complexY.faces := hinsJ.2.2
        rw [hR] at hRf; exact hRf.resolve_left (Finset.insert_ne_empty _ _)
      rcases (pair_mem_Y_iff hyk.symm).mp hyf with rfl | hky
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
      · have : y = k - 1 := eq_sub_of_add_eq hky.symm
        subst this; exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
  have hjoin_uv : ∀ (a : VX) (y : VY), |Real.cos (Z.len (Sum.inl a) (Sum.inr y))| ≤ eps0 :=
    fun a y => by
      have hf : ({Sum.inl a, Sum.inr y} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces :=
          by
        have : ({Sum.inl a, Sum.inr y} : Finset VXY) =
            ({a} : Finset VX).image Sum.inl ∪ ({y} : Finset VY).image Sum.inr := by ext z; simp
        rw [this]; exact mk_join_face (Or.inr (valid_X.2.1 a)) (Or.inr (valid_Y.2.1 y))
          (Or.inl ⟨a, by simp⟩)
      simpa [sphericalJoin, Real.cos_pi_div_two] using hcos_close _ _ (by simp) hf
  have hX_close : ∀ a b : VX, a ≠ b → ({a, b} : Finset VX) ∈ complexX.faces →
      |Real.cos (Z.len (Sum.inl a) (Sum.inl b)) - Real.cos (complexX.len a b)| ≤ eps0 :=
    fun a b hab hf => by
      have hfJ : ({(Sum.inl a : VXY), Sum.inl b} : Finset VXY) ∈
          (sphericalJoin complexX complexY).faces := by
        have : ({(Sum.inl a : VXY), Sum.inl b} : Finset VXY) =
            ({a, b} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by ext z; simp
        rw [this]; exact mk_join_face (Or.inr hf) (Or.inl rfl) (Or.inl ⟨a, by simp⟩)
      simpa [sphericalJoin] using hcos_close _ _ (by simp [hab]) hfJ
  have hcb_close : ∀ y : VY, (y = k - 1 ∨ y = k + 1) →
      |Real.cos (Z.len (Sum.inr y) (Sum.inr k)) - (-1 / 2)| ≤ eps0 := fun y hy => by
    have hyk : y ≠ k := by
      rcases hy with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
    have hf : ({(Sum.inr y : VXY), Sum.inr k} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inr y : VXY), Sum.inr k} : Finset VXY) =
          (∅ : Finset VX).image Sum.inl ∪ ({y, k} : Finset VY).image Sum.inr := by ext z; simp
      rw [this]; exact mk_join_face (Or.inl rfl) (Or.inr ((pair_mem_Y_iff hyk).mpr (by
        rcases hy with rfl | rfl <;> [exact Or.inl (by abel); exact Or.inr rfl])))
        (Or.inr ⟨y, by simp⟩)
    simpa [sphericalJoin, complexY, hyk, cos_lenY] using hcos_close _ _ (by simp [hyk]) hf
  have hpair2 := fun u w => (linkInner_pair (K := Z) (a₀ := Sum.inl x) (a₁ := Sum.inr k)
    (by simp) (hZ.2.2.2.2.2.2.2 σ hσZ) hZ.2.2.2.2.1 hZ.2.2.2.2.2.1 u w).2
  set gx := Real.cos (Z.len (Sum.inl x) (Sum.inr k))
  have hgx : |gx| ≤ eps0 := hjoin_uv x k
  have hdet_pos : 9 / 10 ≤ 1 - gx ^ 2 := by
    have := abs_le.mp hgx; unfold eps0 at *; nlinarith
  have hx_cos_bd : ∀ a : VX, a ≠ x → ({x, a} : Finset VX) ∈ complexX.faces →
      |Real.cos (Z.len (Sum.inl a) (Sum.inl x))| ≤ 4 / 5 := fun a ha hf => by
    have hc := hX_close a x ha (by rwa [Finset.pair_comm])
    have hc0 : |Real.cos (complexX.len a x)| ≤ 3 / 4 := by
      dsimp [complexX]; rw [if_neg ha]
      split_ifs <;> [rw [cos_thetaX]; rw [cos_alphaX]] <;> norm_num
    have := abs_le.mp hc; have := abs_le.mp hc0; unfold eps0 at *
    rw [abs_le]; constructor <;> linarith
  have horth_ay : ∀ (u y : LinkVert Z σ), (u ∈ A ∨ u ∈ B) → (y = ym ∨ y = yp) →
      |Real.cos ((linkComplex Z σ).len u y)| ≤ 1 / 1000 := by
    intro u y hu hy
    obtain ⟨a, hax, haxf, hu_val⟩ :
        ∃ a : VX, a ≠ x ∧ ({x, a} : Finset VX) ∈ complexX.faces ∧ u.1 = Sum.inl a := by
      have hm : u = u₀ ∨ u = u₁ ∨ u = u₂ ∨ u = u₃ ∨ u = u₄ := by
        simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hu; tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hd.1, (pair_mem_X_neighbors x _ hd.1).mpr (by simp), rfl⟩
      · exact ⟨_, hd.2.1, (pair_mem_X_neighbors x _ hd.2.1).mpr (by simp), rfl⟩
      · exact ⟨_, hd.2.2.1, (pair_mem_X_neighbors x _ hd.2.2.1).mpr (by simp), rfl⟩
      · exact ⟨_, hd.2.2.2.1, (pair_mem_X_neighbors x _ hd.2.2.2.1).mpr (by simp), rfl⟩
      · exact ⟨_, hd.2.2.2.2.1, (pair_mem_X_neighbors x _ hd.2.2.2.2.1).mpr (by simp), rfl⟩
    obtain ⟨yv, hyv, hy_val⟩ : ∃ yv : VY, (yv = k - 1 ∨ yv = k + 1) ∧ y.1 = Sum.inr yv := by
      rcases hy with rfl | rfl <;> [exact ⟨k - 1, Or.inl rfl, rfl⟩; exact ⟨k + 1, Or.inr rfl, rfl⟩]
    have huy : u ≠ y := fun h => by
      have := congr_arg Subtype.val h; rw [hu_val, hy_val] at this; cases this
    have hcax := abs_le.mp (hx_cos_bd a hax haxf)
    have hdp2 : 0 < 1 - gx ^ 2 := by linarith
    have he0 : eps0 = 1 / 100000000 := rfl
    have hnum : |linkInner Z σ (Sum.inl a) (Sum.inr yv)| ≤ 1 / 10000 := by
      rw [hpair2]
      have c1 := abs_le.mp hgx; have c2 := abs_le.mp (hjoin_uv a k)
      have c3 := abs_le.mp (hjoin_uv a yv); have c4 := abs_le.mp (hjoin_uv x yv)
      have c5 := abs_le.mp (hcb_close yv hyv)
      rw [he0] at c1 c2 c3 c4 c5
      have hm2 : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → 0 ≤ P → |p * q| ≤ P * Q := by
        intro p q P Q hp hq hP; rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hP
      have b_ax : |Real.cos (Z.len (Sum.inl a) (Sum.inl x))| ≤ 4 / 5 := hx_cos_bd a hax haxf
      have b_yx : |Real.cos (Z.len (Sum.inr yv) (Sum.inl x))| ≤ 1 / 100000 := by
        rw [hZ.2.2.2.2.1]; exact (hjoin_uv x yv).trans (by rw [he0]; norm_num)
      have b_gx : |gx| ≤ 1 / 100000 := hgx.trans (by rw [he0]; norm_num)
      have b_ak : |Real.cos (Z.len (Sum.inl a) (Sum.inr k))| ≤ 1 / 100000 :=
        (hjoin_uv a k).trans (by rw [he0]; norm_num)
      have b_ay : |Real.cos (Z.len (Sum.inl a) (Sum.inr yv))| ≤ 1 / 100000 :=
        (hjoin_uv a yv).trans (by rw [he0]; norm_num)
      have b_yk : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k))| ≤ 3 / 5 :=
        abs_le.mpr ⟨by linarith [c5.1], by linarith [c5.2]⟩
      have h1 : |Real.cos (Z.len (Sum.inl a) (Sum.inl x)) *
          (Real.cos (Z.len (Sum.inr yv) (Sum.inl x)) -
            gx * Real.cos (Z.len (Sum.inr yv) (Sum.inr k)))| ≤ 2 / 100000 :=
        (hm2 (Q := 2 / 100000) b_ax ((abs_sub _ _).trans
          (by linarith [b_yx, hm2 b_gx b_yk (by norm_num)])) (by norm_num)).trans (by norm_num)
      have h2 : |Real.cos (Z.len (Sum.inl a) (Sum.inr k)) *
          (Real.cos (Z.len (Sum.inr yv) (Sum.inr k)) -
            gx * Real.cos (Z.len (Sum.inr yv) (Sum.inl x)))| ≤ 1 / 100000 :=
        (hm2 (Q := 1) b_ak ((abs_sub _ _).trans
          (by linarith [b_yk, hm2 b_gx b_yx (by norm_num)])) (by norm_num)).trans (by norm_num)
      have hQ : ∀ {N : ℝ}, |N| ≤ 3 / 100000 → |N / (1 - gx ^ 2)| ≤ 1 / 20000 := fun hN => by
        rw [abs_div, abs_of_pos hdp2, div_le_iff₀ hdp2]; linarith [hN, hdet_pos]
      have hN2 := hQ (((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by norm_num))
      exact (abs_sub _ _).trans (by linarith [b_ay, hN2])
    have hm2' : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → 0 ≤ P → |p * q| ≤ P * Q := by
      intro p q P Q hp hq hP; rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hP
    have b_ax : |Real.cos (Z.len (Sum.inl a) (Sum.inl x))| ≤ 4 / 5 := hx_cos_bd a hax haxf
    have b_gx : |gx| ≤ 1 / 100000 := hgx.trans (by rw [he0]; norm_num)
    have b_ak : |Real.cos (Z.len (Sum.inl a) (Sum.inr k))| ≤ 1 / 100000 :=
      (hjoin_uv a k).trans (by rw [he0]; norm_num)
    have b_yx : |Real.cos (Z.len (Sum.inr yv) (Sum.inl x))| ≤ 1 / 100000 := by
      rw [hZ.2.2.2.2.1]; exact (hjoin_uv x yv).trans (by rw [he0]; norm_num)
    have b_yk : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k))| ≤ 3 / 5 := by
      have c5 := abs_le.mp (hcb_close yv hyv); rw [he0] at c5
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrat : |linkInner Z σ (Sum.inl a) (Sum.inr yv) /
        (Real.sqrt (linkInner Z σ (Sum.inl a) (Sum.inl a)) *
          Real.sqrt (linkInner Z σ (Sum.inr yv) (Sum.inr yv)))| ≤ 1 / 1000 :=
      vtx_orth_ratio_le hnum hdet_pos b_ax b_gx b_ak b_yx b_yk
        (by rw [hpair2, hZ.2.2.2.2.2.1, Real.cos_zero])
        (by rw [hpair2, hZ.2.2.2.2.2.1, Real.cos_zero])
    dsimp [linkComplex]
    rw [if_neg huy, hu_val, hy_val,
      Real.cos_arccos (by linarith [(abs_le.mp hrat).1]) (by linarith [(abs_le.mp hrat).2])]
    exact hrat
  -- Bound link edge cosine inside A ∪ B by 9/10 (exact values 1/√5 ≈ 0.447 and -4/5 = -0.8)
  have heq_cos : ∀ τ ∈ (linkComplex Z σ).faces, τ ⊆ A ∨ τ ⊆ B →
      τ.card ≤ 2 ∧ ∀ u ∈ τ, ∀ v ∈ τ, u ≠ v →
        |Real.cos ((linkComplex Z σ).len u v)| ≤ 9 / 10 := by
    intro τ hτ hAB
    have hinl : ∀ u ∈ τ, ∃ a : VX, u.1 = Sum.inl a := fun u hu => by
      rcases hAB with hs | hs
      · have hm := hs hu
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · have hm := hs hu
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact ⟨_, rfl⟩
    have hfJ : σ ∪ τ.image Subtype.val ∈ (sphericalJoin complexX complexY).faces := hfaces ▸ hτ.2
    have hLf : leftVerts (σ ∪ τ.image Subtype.val) ∈ complexX.faces :=
      hfJ.2.1.resolve_left (Finset.ne_empty_of_mem (show x ∈ leftVerts _ by simp [leftVerts, σ]))
    have hcard : τ.card ≤ 2 := by
      have h3 := card_le_three_X hLf
      have hinj : ∀ (u : LinkVert Z σ) (hu : u ∈ τ) (v : LinkVert Z σ) (hv : v ∈ τ),
          (hinl u hu).choose = (hinl v hv).choose → u = v :=
        fun u hu v hv h => Subtype.ext ((hinl u hu).choose_spec.trans
          ((congr_arg Sum.inl h).trans (hinl v hv).choose_spec.symm))
      let imgX : Finset VX := τ.attach.image fun u => (hinl u.1 u.2).choose
      have hx_not : x ∉ imgX := by
        simp only [imgX, Finset.mem_image, Finset.mem_attach, true_and]
        rintro ⟨⟨u, hu⟩, h⟩
        exact u.2.1 (by rw [(hinl u hu).choose_spec, h]; exact Finset.mem_insert_self _ _)
      have hsub : insert x imgX ⊆ leftVerts (σ ∪ τ.image Subtype.val) := by
        intro z hz; simp only [leftVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inl (by simp [σ])
        · simp only [imgX, Finset.mem_image, Finset.mem_attach, true_and] at hz
          obtain ⟨⟨u, hu⟩, rfl⟩ := hz
          exact Or.inr ((hinl u hu).choose_spec ▸ Finset.mem_image_of_mem Subtype.val hu)
      have hcimg : imgX.card = τ.card := by
        rw [Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (hinj a.1 a.2 b.1 b.2 h)),
          Finset.card_attach]
      have := (Finset.card_le_card hsub).trans h3
      rw [Finset.card_insert_of_notMem hx_not, hcimg] at this; omega
    refine ⟨hcard, fun u hu v hv huv => ?_⟩
    obtain ⟨a, hua⟩ := hinl u hu; obtain ⟨b, hvb⟩ := hinl v hv
    have hab : a ≠ b := fun h => huv (Subtype.ext (hua.trans (h ▸ hvb.symm)))
    have hax : a ≠ x := fun h => u.2.1 (by simp [σ, hua, h])
    have hbx : b ≠ x := fun h => v.2.1 (by simp [σ, hvb, h])
    have htri_X : ({x, a, b} : Finset VX) ∈ complexX.faces :=
      valid_X.2.2.2.1 _ hLf {x, a, b} (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [leftVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        rcases hz with rfl | rfl | rfl
        · exact Or.inl (by simp [σ])
        · exact Or.inr (hua ▸ Finset.mem_image_of_mem Subtype.val hu)
        · exact Or.inr (hvb ▸ Finset.mem_image_of_mem Subtype.val hv)) (by simp)
    have hpair_eq : ∀ {p q r s : VX}, ({p, q} : Finset VX) = {r, s} →
        (p = r ∧ q = s) ∨ (p = s ∧ q = r) := fun he => finset_pair_eq_or he
    have hmem3_a : a ∈ ({x, a, b} : Finset VX) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self a {b})
    have hmem3_b : b ∈ ({x, a, b} : Finset VX) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hmem3_x : x ∈ ({x, a, b} : Finset VX) := Finset.mem_insert_self x {a, b}
    have hpair_sub : ∀ {p q : VX}, p ∈ ({x, a, b} : Finset VX) →
        q ∈ ({x, a, b} : Finset VX) → ({p, q} : Finset VX) ∈ complexX.faces :=
      fun hp hq => valid_X.2.2.2.1 _ htri_X _
        (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
        (Finset.insert_nonempty _ _)
    have hcab := hX_close a b hab (hpair_sub hmem3_a hmem3_b)
    have hcax := hX_close a x hax (hpair_sub hmem3_a hmem3_x)
    have hcbx := hX_close b x hbx (hpair_sub hmem3_b hmem3_x)
    have hrat_bd : |linkInner Z σ (Sum.inl a) (Sum.inl b)| ≤
        (9 / 10) * (Real.sqrt (linkInner Z σ (Sum.inl a) (Sum.inl a)) *
          Real.sqrt (linkInner Z σ (Sum.inl b) (Sum.inl b))) := by
      have hsq : linkInner Z σ (Sum.inl a) (Sum.inl b) ^ 2 ≤
          (81 / 100) * (linkInner Z σ (Sum.inl a) (Sum.inl a) *
            linkInner Z σ (Sum.inl b) (Sum.inl b)) := by
        have h3cases : (Real.cos (complexX.len a b) = 1 / 6 ∧
            ((Real.cos (complexX.len a x) = -3 / 4 ∧ Real.cos (complexX.len b x) = 1 / 6) ∨
             (Real.cos (complexX.len a x) = 1 / 6 ∧ Real.cos (complexX.len b x) = -3 / 4))) ∨
          (Real.cos (complexX.len a b) = -3 / 4 ∧
            Real.cos (complexX.len a x) = 1 / 6 ∧ Real.cos (complexX.len b x) = 1 / 6) := by
          rcases (triple_mem_X_with x a b hax hbx hab).mp htri_X with h | h | h
          · left; rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [complexX, hab, hax, hbx, (apx_fst_ne x.1 false).symm, apx_fst_ne x.1 false,
                cos_thetaX, cos_alphaX]
            · simp [complexX, hab, hax, hbx, apx_fst_ne x.1 false, cos_thetaX, cos_alphaX]
          · left; rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [complexX, hab, hax, hbx, (apx_fst_ne x.1 true).symm, apx_fst_ne x.1 true,
                cos_thetaX, cos_alphaX]
            · simp [complexX, hab, hax, hbx, apx_fst_ne x.1 true, cos_thetaX, cos_alphaX]
          · right
            have hp : prevBlk x ≠ x.1 := fun he => by
              rcases x with ⟨j, false | true⟩
              · exact hd.2.2.2.1 (Prod.ext he rfl)
              · exact hd.2.2.2.2.1 (Prod.ext he rfl)
            rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [complexX, hab, hax, hbx, hp, cos_thetaX, cos_alphaX]
        rw [hpair2, hpair2, hpair2, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.1, Real.cos_zero]
        exact link_eq_sq_le hgx (hjoin_uv a k) (hjoin_uv b k) hcab hcax hcbx h3cases
      have hpa := hprops.2.2.2.2.2.1 u
      have hpb := hprops.2.2.2.2.2.1 v
      rw [hua] at hpa; rw [hvb] at hpb
      have hrhs_nn : 0 ≤ (9 / 10) * (Real.sqrt (linkInner Z σ (Sum.inl a) (Sum.inl a)) *
          Real.sqrt (linkInner Z σ (Sum.inl b) (Sum.inl b))) := by positivity
      refine (abs_le_of_sq_le_sq' ?_ hrhs_nn).2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hpa.le, Real.sq_sqrt hpb.le,
        show (9 / 10 : ℝ) ^ 2 = 81 / 100 from by norm_num]
      exact hsq
    have hden_pos : 0 < Real.sqrt (linkInner Z σ (Sum.inl a) (Sum.inl a)) *
        Real.sqrt (linkInner Z σ (Sum.inl b) (Sum.inl b)) :=
      mul_pos (Real.sqrt_pos.mpr (hua ▸ hprops.2.2.2.2.2.1 u))
        (Real.sqrt_pos.mpr (hvb ▸ hprops.2.2.2.2.2.1 v))
    have hrat : |linkInner Z σ (Sum.inl a) (Sum.inl b) /
        (Real.sqrt (linkInner Z σ (Sum.inl a) (Sum.inl a)) *
          Real.sqrt (linkInner Z σ (Sum.inl b) (Sum.inl b)))| ≤ 9 / 10 := by
      rwa [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    dsimp [linkComplex]
    rw [if_neg huv, hua, hvb,
      Real.cos_arccos (by linarith [(abs_le.mp hrat).1]) (by linarith [(abs_le.mp hrat).2])]
    exact hrat
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun u huA huB => ?_
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at huA huB
    have hval : ∀ {p q : LinkVert Z σ} {a b : VX}, p.1 = Sum.inl a → q.1 = Sum.inl b →
        a ≠ b → p ≠ q :=
            fun hp hq hab h => hab (Sum.inl.inj (hp.symm.trans ((congr_arg _ h).trans hq)))
    rcases huA with rfl | rfl | rfl <;> rcases huB with h | h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.1 h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.2.1 h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.2.2.2.1 h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.2.2.2.2.1 h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    · exact hval rfl rfl hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
  refine ⟨A, B, u₀, u₃, u₄, ym, yp, by simp [A], by simp [B], by simp [B],
    rfl, rfl, rfl, rfl, rfl,
    { sym := hprops.2.2.2.1
      diag := hprops.2.2.2.2.1
      pd := hprops.2.2.2.2.2.2.2
      down := hprops.2.1
      disjAB := hdisjAB
      ym_not := And.intro
        (by rintro h; simp [A] at h; rcases h with h | h | h <;> cases congr_arg Subtype.val h)
        (by rintro h; simp [B] at h; rcases h with h | h <;> cases congr_arg Subtype.val h)
      yp_not := And.intro
        (by rintro h; simp [A] at h; rcases h with h | h | h <;> cases congr_arg Subtype.val h)
        (by rintro h; simp [B] at h; rcases h with h | h <;> cases congr_arg Subtype.val h)
      ym_ne_yp := hymp
      cover := hcover
      sing := hprops.2.2.1
      susp := fun τ hτ hAB => by
        have hτJ : σ ∪ τ.image Subtype.val ∈ (sphericalJoin complexX complexY).faces :=
          hfaces ▸ hτ.2
        have hLf : leftVerts (σ ∪ τ.image Subtype.val) ∈ complexX.faces :=
          hτJ.2.1.resolve_left (Finset.ne_empty_of_mem (show x ∈ leftVerts _ by simp [leftVerts,
              σ]))
        have hadd_y : ∀ (y : LinkVert Z σ) (yv : VY), y.1 = Sum.inr yv →
            (yv = k - 1 ∨ yv = k + 1) → insert y τ ∈ (linkComplex Z σ).faces :=
          fun y yv hyv hor => by
            refine ⟨Finset.insert_nonempty y τ,
              (Set.ext_iff.mp hfaces (σ ∪ (insert y τ).image Subtype.val)).mpr
                ⟨⟨Sum.inl x, by simp [σ]⟩, Or.inr ?_, Or.inr ?_⟩⟩
            · have heq : leftVerts (σ ∪ (insert y τ).image Subtype.val) =
                  leftVerts (σ ∪ τ.image Subtype.val) := by
                ext z; simp only [leftVerts, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union]
                refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
                · rcases Finset.mem_image.mp h with ⟨w, hw, hwz⟩
                  rcases Finset.mem_insert.mp hw with rfl | hw
                  · rw [hyv] at hwz; cases hwz
                  · exact Finset.mem_image.mpr ⟨w, hw, hwz⟩
                · rcases Finset.mem_image.mp h with ⟨w, hw, hwz⟩
                  exact Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hw, hwz⟩
              rwa [heq]
            · have hR : rightVerts (σ ∪ (insert y τ).image Subtype.val) = {k, yv} := by
                ext z; simp only [rightVerts, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union]
                refine ⟨fun h => ?_, fun h => ?_⟩
                · rcases h with h | h
                  · simp [σ] at h; simp [h]
                  · rcases Finset.mem_image.mp h with ⟨w, hw, hwz⟩
                    rcases Finset.mem_insert.mp hw with rfl | hw
                    · rw [hyv] at hwz; simp [Sum.inr.inj hwz]
                    · exfalso
                      have hne_lr : ∀ v : VX, (Sum.inl v : VXY) ≠ Sum.inr z := by simp
                      rcases hAB with hs | hs
                      · rcases Finset.mem_insert.mp (hs hw) with rfl | h1
                        · exact hne_lr _ hwz
                        · rcases Finset.mem_insert.mp h1 with rfl | h2
                          · exact hne_lr _ hwz
                          · rw [Finset.mem_singleton.mp h2] at hwz; exact hne_lr _ hwz
                      · rcases Finset.mem_insert.mp (hs hw) with rfl | h1
                        · exact hne_lr _ hwz
                        · rw [Finset.mem_singleton.mp h1] at hwz; exact hne_lr _ hwz
                · rcases Finset.mem_insert.mp h with rfl | h
                  · exact Or.inl (by simp [σ])
                  · rw [Finset.mem_singleton.mp h]
                    exact Or.inr (Finset.mem_image.mpr ⟨y, Finset.mem_insert_self y τ, hyv⟩)
              rw [hR]
              have hyk : yv ≠ k := by
                rcases hor with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
              exact (pair_mem_Y_iff hyk.symm).mpr (by
                rcases hor with rfl | rfl <;> [exact Or.inr (by abel); exact Or.inl rfl])
        exact ⟨hadd_y ym (k - 1) rfl (Or.inl rfl), hadd_y yp (k + 1) rfl (Or.inr rfl)⟩
      split_face := fun τ hτ => by
        have hfJ : σ ∪ τ.image Subtype.val ∈ (sphericalJoin complexX complexY).faces :=
          hfaces ▸ hτ.2
        have hnoAB : ¬ ((∃ a ∈ A, a ∈ τ) ∧ (∃ b ∈ B, b ∈ τ)) := by
          rintro ⟨⟨a, haA, haτ⟩, ⟨b, hbB, hbτ⟩⟩
          have hLf : leftVerts (σ ∪ τ.image Subtype.val) ∈ complexX.faces :=
            hfJ.2.1.resolve_left (Finset.ne_empty_of_mem (show x ∈ leftVerts _ by simp [leftVerts,
                σ]))
          obtain ⟨va, hva⟩ : ∃ va : VX, a.1 = Sum.inl va := by
            simp [A] at haA; rcases haA with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
          obtain ⟨vb, hvb⟩ : ∃ vb : VX, b.1 = Sum.inl vb := by
            simp [B] at hbB; rcases hbB with rfl | rfl <;> exact ⟨_, rfl⟩
          have hab : va ≠ vb := fun h =>
            Finset.disjoint_left.mp hdisjAB haA (Subtype.ext (hva.trans (h ▸ hvb.symm)) ▸ hbB)
          have hax : va ≠ x := fun h => a.2.1 (by simp [σ, hva, h])
          have hbx : vb ≠ x := fun h => b.2.1 (by simp [σ, hvb, h])
          have h3 : ({x, va, vb} : Finset VX) ∈ complexX.faces :=
            valid_X.2.2.2.1 _ hLf {x, va, vb} (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              simp only [leftVerts, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union]
              rcases hz with rfl | rfl | rfl
              · exact Or.inl (by simp [σ])
              · exact Or.inr (Finset.mem_image.mpr ⟨a, haτ, hva⟩)
              · exact Or.inr (Finset.mem_image.mpr ⟨b, hbτ, hvb⟩))
              (Finset.insert_nonempty _ _)
          have hvb_or : vb = (prevBlk x, false) ∨ vb = (prevBlk x, true) := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at hbB
            rcases hbB with rfl | rfl
            · exact Or.inl (Sum.inl.inj hvb.symm)
            · exact Or.inr (Sum.inl.inj hvb.symm)
          have hva_or : va = (x.1, !x.2) ∨ va = apx x.1 false ∨ va = apx x.1 true := by
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA
            rcases haA with rfl | rfl | rfl
            · exact Or.inl (Sum.inl.inj hva.symm)
            · exact Or.inr (Or.inl (Sum.inl.inj hva.symm))
            · exact Or.inr (Or.inr (Sum.inl.inj hva.symm))
          have hne_ab : ∀ {p q : VX},
              (p = (x.1, !x.2) ∨ p = apx x.1 false ∨ p = apx x.1 true) →
              (q = (prevBlk x, false) ∨ q = (prevBlk x, true)) → p ≠ q := by
            rintro _ _ (rfl | rfl | rfl) (rfl | rfl)
            · exact hd.2.2.2.2.2.2.2.1
            · exact hd.2.2.2.2.2.2.2.2.1
            · exact hd.2.2.2.2.2.2.2.2.2.2.1
            · exact hd.2.2.2.2.2.2.2.2.2.2.2.1
            · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1
            · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rcases (triple_mem_X_with x va vb hax hbx hab).mp h3 with h | h | h
          · have hm : vb ∈ ({(x.1, !x.2), apx x.1 false} : Finset VX) := h ▸ by simp
            rcases Finset.mem_insert.mp hm with h' | h'
            · exact hne_ab (Or.inl rfl) hvb_or h'.symm
            · exact hne_ab (Or.inr (Or.inl rfl)) hvb_or (Finset.mem_singleton.mp h').symm
          · have hm : vb ∈ ({(x.1, !x.2), apx x.1 true} : Finset VX) := h ▸ by simp
            rcases Finset.mem_insert.mp hm with h' | h'
            · exact hne_ab (Or.inl rfl) hvb_or h'.symm
            · exact hne_ab (Or.inr (Or.inr rfl)) hvb_or (Finset.mem_singleton.mp h').symm
          · have hm : va ∈ ({(prevBlk x, false), (prevBlk x, true)} : Finset VX) := h ▸ by simp
            rcases Finset.mem_insert.mp hm with h' | h'
            · exact hne_ab hva_or (Or.inl rfl) h'
            · exact hne_ab hva_or (Or.inr rfl) (Finset.mem_singleton.mp h')
        have hny : ¬ (ym ∈ τ ∧ yp ∈ τ) := fun ⟨hm, hp⟩ => by
          have hRf :=
              hfJ.2.2.resolve_left (Finset.ne_empty_of_mem (show k ∈ rightVerts _ by simp
              [rightVerts, σ]))
          have h3 : ({k, k - 1, k + 1} : Finset VY).card ≤ 2 :=
            (Finset.card_le_card fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              simp only [rightVerts, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union]
              rcases hz with rfl | rfl | rfl
              · exact Or.inl (by simp [σ])
              · exact Or.inr (Finset.mem_image_of_mem Subtype.val hm)
              · exact Or.inr (Finset.mem_image_of_mem Subtype.val hp)).trans (card_le_two_Y hRf)
          have h3eq : ({k, k - 1, k + 1} : Finset VY).card = 3 := card_triple_Y k
          omega
        by_cases hB : ∃ b ∈ B, b ∈ τ <;> by_cases hp : yp ∈ τ
        · right; right; right; intro u hu
          rcases hcover u with h | h | rfl | rfl
          · exact absurd ⟨⟨u, h, hu⟩, hB⟩ hnoAB
          · exact Finset.mem_insert_of_mem h
          · exact absurd ⟨hu, hp⟩ hny
          · exact Finset.mem_insert_self _ _
        · right; right; left; intro u hu
          rcases hcover u with h | h | rfl | rfl
          · exact absurd ⟨⟨u, h, hu⟩, hB⟩ hnoAB
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self _ _
          · exact absurd hu hp
        · right; left; intro u hu
          rcases hcover u with h | h | rfl | rfl
          · exact Finset.mem_insert_of_mem h
          · exact absurd ⟨u, h, hu⟩ hB
          · exact absurd ⟨hu, hp⟩ hny
          · exact Finset.mem_insert_self _ _
        · left; intro u hu
          rcases hcover u with h | h | rfl | rfl
          · exact Finset.mem_insert_of_mem h
          · exact absurd ⟨u, h, hu⟩ hB
          · exact Finset.mem_insert_self _ _
          · exact absurd hu hp
      near_orth := fun u hu => ⟨horth_ay u ym hu (Or.inl rfl), horth_ay u yp hu (Or.inr rfl)⟩
      eq_norm := fun τ hτ hAB w hw => pair_norm_le_25 hprops.2.2.2.1 hprops.2.2.2.2.1
        (heq_cos τ hτ hAB).1 (heq_cos τ hτ hAB).2 w hw }⟩

/-! ### First-order link angle bounds and Farkas contraction -/

lemma arccos_ratio_bound {num P d₁ d₂ d0 MU : ℝ}
    (hMU_nn : 0 ≤ MU) (hMU_hi : MU ≤ eps0)
    (hd0_lo : 11 / 20 ≤ d0) (hP_bd : |P| ≤ 4 * MU)
    (hnum_err : |num - (-P)| ≤ 62 * eps0 * MU)
    (hd1_pos : 0 < d₁) (hprod_err : |d₁ * d₂ - d0 ^ 2| ≤ 12 * eps0) :
    let rat := num / (Real.sqrt d₁ * Real.sqrt d₂)
    |rat| ≤ 1 / 2 ∧
      Real.arccos rat ≤ Real.pi / 2 + P / d0 + 500 * eps0 * MU := by
  intro rat
  have hd0_pos : 0 < d0 := by linarith
  have hd02_lo : 121 / 400 ≤ d0 ^ 2 := by
    have : (11 / 20 : ℝ) * (11 / 20) ≤ d0 * d0 :=
      mul_le_mul hd0_lo hd0_lo (by norm_num) hd0_pos.le
    linarith
  have hdd_lo : 1 / 4 ≤ d₁ * d₂ := by
    have := abs_le.mp hprod_err; unfold eps0 at *; linarith
  have hinv_err : |1 / Real.sqrt (d₁ * d₂) - 1 / d0| ≤ 48 * eps0 := by
    have hd02_q : 1 / 4 ≤ d0 ^ 2 := by linarith
    have h := abs_inv_sqrt_sub hdd_lo hd02_q
    rw [Real.sqrt_sq hd0_pos.le] at h
    exact h.trans (by linarith)
  have hid : rat - (-P / d0) =
      (num - (-P)) * (1 / d0) + num * (1 / Real.sqrt (d₁ * d₂) - 1 / d0) := by
    dsimp [rat]; rw [Real.sqrt_mul hd1_pos.le]; ring
  have hnum_bd : |num| ≤ 5 * MU := by
    have hne : |num - (-P)| ≤ MU := by
      have : 62 * eps0 * MU ≤ 1 * MU :=
        mul_le_mul_of_nonneg_right (by unfold eps0; norm_num) hMU_nn
      linarith [hnum_err]
    have := abs_le.mp hne; have := abs_le.mp hP_bd; rw [abs_le]; constructor <;> linarith
  have hinv_hi : 1 / d0 ≤ 2 := by rw [div_le_iff₀ hd0_pos]; linarith
  have h1 : |(num - (-P)) * (1 / d0)| ≤ 124 * eps0 * MU := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hd0_pos)]
    exact (mul_le_mul hnum_err hinv_hi (one_div_nonneg.mpr hd0_pos.le)
      (mul_nonneg (by unfold eps0; norm_num) hMU_nn)).trans_eq (by ring)
  have h2 : |num * (1 / Real.sqrt (d₁ * d₂) - 1 / d0)| ≤ 240 * eps0 * MU := by
    rw [abs_mul]
    exact (mul_le_mul hnum_bd hinv_err (abs_nonneg _)
      (mul_nonneg (by norm_num) hMU_nn)).trans_eq (by ring)
  have hrat_err : |rat - (-P / d0)| ≤ 364 * eps0 * MU := by
    rw [hid]; exact (abs_add_le _ _).trans (by linarith)
  have hPd : |-P / d0| ≤ 8 * MU := by
    rw [show -P / d0 = -(P * (1 / d0)) from by ring, abs_neg, abs_mul,
      abs_of_pos (one_div_pos.mpr hd0_pos)]
    exact (mul_le_mul hP_bd hinv_hi (one_div_nonneg.mpr hd0_pos.le)
      (mul_nonneg (by norm_num) hMU_nn)).trans_eq (by ring)
  have hrat_abs : |rat| ≤ 9 * MU := by
    have hre : |rat - (-P / d0)| ≤ MU := by
      have : 364 * eps0 * MU ≤ 1 * MU :=
        mul_le_mul_of_nonneg_right (by unfold eps0; norm_num) hMU_nn
      linarith [hrat_err]
    have := abs_le.mp hre; have := abs_le.mp hPd; rw [abs_le]; constructor <;> linarith
  have hrat_half : |rat| ≤ 1 / 2 :=
    hrat_abs.trans ((mul_le_mul_of_nonneg_left hMU_hi (by norm_num)).trans
      (by unfold eps0; norm_num))
  have hrat_sq : rat ^ 2 ≤ 81 * eps0 * MU := by
    have : |rat| * |rat| ≤ (9 * eps0) * (9 * MU) :=
      mul_le_mul (hrat_abs.trans (mul_le_mul_of_nonneg_left hMU_hi (by norm_num)))
        hrat_abs (abs_nonneg _) (mul_nonneg (by norm_num) eps0_pos.le)
    rw [← sq, sq_abs] at this; linarith
  refine ⟨hrat_half, ?_⟩
  have harc := arccos_le_pi_div_two_sub_add_sq hrat_half
  have hre := (abs_le.mp hrat_err).1
  have hem : 0 ≤ eps0 * MU := mul_nonneg eps0_pos.le hMU_nn
  have hpn : P / d0 = -(-P / d0) := by ring
  linarith

lemma edge_num_t6 {ct a₀ a₁ u₀ u₁ v₀ v₁ uw MU : ℝ}
    (hct1 : |ct| ≤ 1) (ha01 : |a₀| ≤ 1) (ha11 : |a₁| ≤ 1) (hMU_hi : MU ≤ eps0)
    (b0 : |u₀| ≤ MU) (b1 : |u₁| ≤ MU) (bw : |uw| ≤ MU) (c0 : |v₀| ≤ MU) (c1 : |v₁| ≤ MU) :
    |-a₀ * u₁ ^ 2 * v₀ + a₀ * u₀ * u₁ * v₁ + a₁ * u₀ * u₁ * v₀ - a₁ * u₀ ^ 2 * v₁ -
      uw * (u₀ - ct * u₁) * v₀ - uw * (u₁ - ct * u₀) * v₁| ≤ 8 * (eps0 * MU) := by
  have hcub : ∀ {a b c d : ℝ}, |a| ≤ 1 → |b| ≤ MU → |c| ≤ MU → |d| ≤ MU →
      |a * b * c * d| ≤ eps0 * MU := by
    intro a b c d ha hb hc hd
    rw [abs_mul, abs_mul, abs_mul]
    calc |a| * |b| * |c| * |d|
        ≤ 1 * eps0 * 1 * MU := mul_le_mul
          (mul_le_mul (mul_le_mul ha (hb.trans hMU_hi) (abs_nonneg _) zero_le_one)
            (hc.trans (hMU_hi.trans (by unfold eps0; norm_num)))
            (abs_nonneg _) (by linarith [eps0_pos]))
          hd (abs_nonneg _) (by linarith [eps0_pos])
      _ = eps0 * MU := by ring
  have k1 : |a₀ * u₁ ^ 2 * v₀| ≤ eps0 * MU := by
    simpa [sq, mul_assoc] using hcub ha01 b1 b1 c0
  have k2 := hcub ha01 b0 b1 c1
  have k3 := hcub ha11 b0 b1 c0
  have k4 : |a₁ * u₀ ^ 2 * v₁| ≤ eps0 * MU := by
    simpa [sq, mul_assoc] using hcub ha11 b0 b0 c1
  have k5 := hcub (abs_one.le) bw b0 c0
  have k6 := hcub hct1 bw b1 c0
  have k7 := hcub (abs_one.le) bw b1 c1
  have k8 := hcub hct1 bw b0 c1
  rw [show -a₀ * u₁ ^ 2 * v₀ + a₀ * u₀ * u₁ * v₁ + a₁ * u₀ * u₁ * v₀ - a₁ * u₀ ^ 2 * v₁ -
      uw * (u₀ - ct * u₁) * v₀ - uw * (u₁ - ct * u₀) * v₁ =
    -(a₀ * u₁ ^ 2 * v₀) + a₀ * u₀ * u₁ * v₁ + a₁ * u₀ * u₁ * v₀ - a₁ * u₀ ^ 2 * v₁ +
      ct * uw * u₁ * v₀ - 1 * uw * u₀ * v₀ + ct * uw * u₀ * v₁ - 1 * uw * u₁ * v₁ from by ring]
  have := abs_le.mp k1; have := abs_le.mp k2; have := abs_le.mp k3; have := abs_le.mp k4
  have := abs_le.mp k5; have := abs_le.mp k6; have := abs_le.mp k7; have := abs_le.mp k8
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_add6_23 {x1 x2 x3 x4 x5 x6 e : ℝ}
    (b1 : |x1| ≤ e) (b2 : |x2| ≤ 4 * e) (b3 : |x3| ≤ 4 * e)
    (b4 : |x4| ≤ 4 * e) (b5 : |x5| ≤ 2 * e) (b6 : |x6| ≤ 8 * e) :
    |x1 + x2 + x3 + x4 + x5 + x6| ≤ 23 * e := by
  have := abs_le.mp b1; have := abs_le.mp b2; have := abs_le.mp b3
  have := abs_le.mp b4; have := abs_le.mp b5; have := abs_le.mp b6
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma edge_num_err_aux {num ct a₀ a₁ cb u₀ u₁ uw v₀ v₁ vw MU : ℝ}
    (hMU_nn : 0 ≤ MU) (hMU_hi : MU ≤ eps0)
    (hct : |ct - (-3 / 4)| ≤ eps0) (ha0 : |a₀ - 1 / 6| ≤ eps0)
    (ha1 : |a₁ - 1 / 6| ≤ eps0) (hcb : |cb - (-1 / 2)| ≤ eps0)
    (b0 : |u₀| ≤ MU) (b1 : |u₁| ≤ MU) (bw : |uw| ≤ MU)
    (c0 : |v₀| ≤ MU) (c1 : |v₁| ≤ MU)
    (hdet_pos : 3 / 8 ≤ 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)
    (hnum_eq : num = -vw -
      (a₀ * ((1 - u₁ ^ 2) * (-v₀) + (-ct + u₀ * u₁) * (-v₁) + (u₀ - ct * u₁) * cb) +
       a₁ * ((-ct + u₀ * u₁) * (-v₀) + (1 - u₀ ^ 2) * (-v₁) + (u₁ - ct * u₀) * cb) +
       (-uw) * ((u₀ - ct * u₁) * (-v₀) + (u₁ - ct * u₀) * (-v₁) + (1 - ct ^ 2) * cb)) /
      (1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)) :
    |num - (-(vw + (1 / 2) * uw - (2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁))))| ≤
      62 * eps0 * MU := by
  set det := 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁
  set P := vw + (1 / 2) * uw - (2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁))
  let dt := ct - (-3 / 4); let da₀ := a₀ - 1 / 6
  let da₁ := a₁ - 1 / 6; let dcb := cb - (-1 / 2)
  have hct_e : ct = -3 / 4 + dt := by dsimp [dt]; ring
  have ha₀_e : a₀ = 1 / 6 + da₀ := by dsimp [da₀]; ring
  have ha₁_e : a₁ = 1 / 6 + da₁ := by dsimp [da₁]; ring
  have hcb_e : cb = -1 / 2 + dcb := by dsimp [dcb]; ring
  have halg : (num - (-P)) * det =
      (-(2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁)) + (1 / 2) * uw) *
        (-u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁) +
      da₀ * (v₀ - ct * v₁ - (u₀ - ct * u₁) * cb) +
      da₁ * (-ct * v₀ + v₁ - (u₁ - ct * u₀) * cb) +
      dt * (-(7 / 6) * (v₀ + v₁) - (7 / 12) * (u₀ + u₁) +
        (2 / 3) * dt * (v₀ + v₁ + (1 / 2) * (u₀ + u₁))) +
      dcb * (-(7 / 24) * (u₀ + u₁) + (1 / 6) * dt * (u₀ + u₁) + uw * (1 - ct ^ 2)) +
      (-a₀ * u₁ ^ 2 * v₀ + a₀ * u₀ * u₁ * v₁ + a₁ * u₀ * u₁ * v₀ - a₁ * u₀ ^ 2 * v₁ -
       uw * (u₀ - ct * u₁) * v₀ - uw * (u₁ - ct * u₀) * v₁) := by
    have hdp : det ≠ 0 := by linarith
    have hsub : ∀ x : ℝ, -vw - x / det - (-P) = (-vw + P) - x / det := fun _ => by ring
    rw [hnum_eq, hsub, sub_mul, div_mul_cancel₀ _ hdp]
    dsimp only [P, det, dt, da₀, da₁, dcb]; ring
  have hbm : ∀ {a b : ℝ} {C : ℝ}, 0 ≤ C → |a| ≤ eps0 → |b| ≤ C * MU →
      |a * b| ≤ C * (eps0 * MU) := fun _ ha hb => by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) eps0_pos.le).trans_eq (by ring)
  have hct1 : |ct| ≤ 1 := by
    have := abs_le.mp hct; rw [hct_e, abs_le]; unfold eps0 at *; constructor <;> linarith
  have hcb1 : |cb| ≤ 1 := by
    have := abs_le.mp hcb; rw [hcb_e, abs_le]; unfold eps0 at *; constructor <;> linarith
  have ha01 : |a₀| ≤ 1 := by
    have :=
        abs_le.mp ha0; rw [ha₀_e, abs_le]; unfold eps0 at *; constructor <;> linarith
  have ha11 : |a₁| ≤ 1 := by
    have := abs_le.mp ha1; rw [ha₁_e, abs_le]; unfold eps0 at *; constructor <;> linarith
  have hlin4 : ∀ {p q r t : ℝ}, |p| ≤ MU → |q| ≤ MU → |r| ≤ MU → |t| ≤ MU →
      |p - ct * q - (t - ct * r) * cb| ≤ 4 * MU := by
    intro p q r t hp hq hr ht
    have h1 : |ct * q| ≤ MU := by
      rw [abs_mul]; exact (mul_le_mul hct1 hq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |ct * r| ≤ MU := by
      rw [abs_mul]; exact (mul_le_mul hct1 hr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : |(t - ct * r) * cb| ≤ 2 * MU := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul hcb1 ((abs_sub _ _).trans (by linarith))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have := abs_le.mp hp; have := abs_le.mp h1; have := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith
  have t1 : |(-(2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁)) + (1 / 2) * uw) *
      (-u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)| ≤ eps0 * MU := by
    have hA : |-(2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁)) + (1 / 2) * uw| ≤ 1 / 4 := by
      have := abs_le.mp (b0.trans hMU_hi); have := abs_le.mp (b1.trans hMU_hi)
      have := abs_le.mp (bw.trans hMU_hi); have := abs_le.mp (c0.trans hMU_hi)
      have := abs_le.mp (c1.trans hMU_hi); unfold eps0 at *
      rw [abs_le]; constructor <;> linarith
    have hB : |-u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁| ≤ 4 * (eps0 * MU) := by
      have s0 : u₀ ^ 2 ≤ eps0 * MU := by
        have h := hbm zero_le_one (b0.trans hMU_hi) (by simpa using b0)
        rwa [one_mul, ← sq, abs_of_nonneg (sq_nonneg u₀)] at h
      have s1 : u₁ ^ 2 ≤ eps0 * MU := by
        have h := hbm zero_le_one (b1.trans hMU_hi) (by simpa using b1)
        rwa [one_mul, ← sq, abs_of_nonneg (sq_nonneg u₁)] at h
      have s01 : |ct * u₀ * u₁| ≤ eps0 * MU := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hct1 (b0.trans hMU_hi) (abs_nonneg _) zero_le_one)
          b1 (abs_nonneg _) (mul_nonneg zero_le_one eps0_pos.le)).trans_eq (by ring)
      have := abs_le.mp s01; rw [abs_le]; constructor <;> linarith [sq_nonneg u₀, sq_nonneg u₁]
    rw [abs_mul]
    exact (mul_le_mul hA hB (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have t2 := hbm (by norm_num) ha0 (hlin4 c0 c1 b1 b0)
  have t3 : |da₁ * (-ct * v₀ + v₁ - (u₁ - ct * u₀) * cb)| ≤ 4 * (eps0 * MU) :=
    hbm (by norm_num) ha1 (by
      rw [show -ct * v₀ + v₁ = v₁ - ct * v₀ from by ring]; exact hlin4 c1 c0 b0 b1)
  have t4 : |dt * (-(7 / 6) * (v₀ + v₁) - (7 / 12) * (u₀ + u₁) +
      (2 / 3) * dt * (v₀ + v₁ + (1 / 2) * (u₀ + u₁)))| ≤ 4 * (eps0 * MU) :=
    hbm (by norm_num) hct (by
      have hd1 := hbm (by norm_num : (0 : ℝ) ≤ 3) hct (show |v₀ + v₁ + (1 / 2) * (u₀ + u₁)| ≤
        3 * MU by
        have := abs_le.mp b0; have := abs_le.mp b1; have := abs_le.mp c0; have := abs_le.mp c1
        rw [abs_le]; constructor <;> linarith)
      have hd2 : |dt * (v₀ + v₁ + (1 / 2) * (u₀ + u₁))| ≤ (1 / 2) * MU :=
        hd1.trans (by
          have h3e : 3 * eps0 ≤ 1 / 2 := by unfold eps0; norm_num
          linarith [mul_le_mul_of_nonneg_right h3e hMU_nn])
      have := abs_le.mp hd2; have := abs_le.mp b0; have := abs_le.mp b1
      have := abs_le.mp c0; have := abs_le.mp c1
      rw [abs_le]; constructor <;> linarith)
  have t5 : |dcb * (-(7 / 24) * (u₀ + u₁) + (1 / 6) * dt * (u₀ + u₁) + uw * (1 - ct ^ 2))| ≤
      2 * (eps0 * MU) :=
    hbm (by norm_num) hcb (by
      have hd1 : |dt * (u₀ + u₁)| ≤ MU :=
        (hbm (by norm_num : (0 : ℝ) ≤ 2) hct (show |u₀ + u₁| ≤ 2 * MU by
          have := abs_le.mp b0; have := abs_le.mp b1
          rw [abs_le]; constructor <;> linarith)).trans
          (by
            have h2e : 2 * eps0 ≤ 1 := by unfold eps0; norm_num
            linarith [mul_le_mul_of_nonneg_right h2e hMU_nn])
      have h1c : |1 - ct ^ 2| ≤ 1 := by
        have hct2 : ct ^ 2 ≤ 1 := by
          rw [sq, ← abs_of_nonneg (mul_self_nonneg ct), abs_mul]
          exact (mul_le_mul hct1 hct1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hct0 : 0 ≤ ct ^ 2 := sq_nonneg ct
        rw [abs_le]; constructor <;> linarith
      have huw' : |uw * (1 - ct ^ 2)| ≤ MU := by
        rw [abs_mul]; exact (mul_le_mul bw h1c (abs_nonneg _) hMU_nn).trans_eq (mul_one _)
      have := abs_le.mp b0; have := abs_le.mp b1; have := abs_le.mp hd1; have := abs_le.mp huw'
      rw [abs_le]; constructor <;> linarith)
  have t6' := edge_num_t6 hct1 ha01 ha11 hMU_hi b0 b1 bw c0 c1
  have htot : |(num - (-P)) * det| ≤ 23 * (eps0 * MU) := by
    rw [halg]; exact abs_add6_23 t1 t2 t3 t4 t5 t6'
  have hdp0 : 0 < det := by linarith
  have hem : 0 ≤ eps0 * MU := mul_nonneg eps0_pos.le hMU_nn
  rw [abs_mul, abs_of_pos hdp0, mul_comm] at htot
  have hmn : (3 / 8) * |num - (-P)| ≤ 23 * (eps0 * MU) :=
    (mul_le_mul_of_nonneg_right hdet_pos (abs_nonneg _)).trans htot
  linarith [show 62 * eps0 * MU = 62 * (eps0 * MU) from by ring]

lemma edge_dww_err_aux {dww ct a₀ a₁ u₀ u₁ uw : ℝ}
    (hct : |ct - (-3 / 4)| ≤ eps0) (ha0 : |a₀ - 1 / 6| ≤ eps0) (ha1 : |a₁ - 1 / 6| ≤ eps0)
    (hu0_e : |u₀| ≤ eps0) (hu1_e : |u₁| ≤ eps0) (huw_e : |uw| ≤ eps0)
    (hdet_close : |1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁ - 7 / 16| ≤ 2 * eps0)
    (hdet_pos : 3 / 8 ≤ 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)
    (heq : dww = 1 -
      (a₀ * ((1 - u₁ ^ 2) * a₀ + (-ct + u₀ * u₁) * a₁ + (u₀ - ct * u₁) * (-uw)) +
       a₁ * ((-ct + u₀ * u₁) * a₀ + (1 - u₀ ^ 2) * a₁ + (u₁ - ct * u₀) * (-uw)) +
       (-uw) * ((u₀ - ct * u₁) * a₀ + (u₁ - ct * u₀) * a₁ + (1 - ct ^ 2) * (-uw))) /
      (1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)) :
    |dww - 7 / 9| ≤ 6 * eps0 := by
  set det := 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁
  have hct1_g : |ct| ≤ 1 := by
    have := abs_le.mp hct; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
  have hm2_e : ∀ {p q B : ℝ}, 0 ≤ B → |p| ≤ B → |q| ≤ eps0 → |p * q| ≤ B * eps0 := by
    intro p q B hB hp hq; rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hB
  have hsq_e : ∀ {t : ℝ}, |t| ≤ eps0 → 0 ≤ t ^ 2 ∧ t ^ 2 ≤ (1 / 1000) * eps0 := by
    intro t ht
    refine ⟨sq_nonneg t, ?_⟩
    have : |t| * |t| ≤ (1 / 1000) * eps0 :=
      mul_le_mul (ht.trans (by unfold eps0; norm_num)) ht (abs_nonneg _) (by norm_num)
    rwa [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg t)] at this
  set Nw := a₀ * ((1 - u₁ ^ 2) * a₀ + (-ct + u₀ * u₁) * a₁ + (u₀ - ct * u₁) * (-uw)) +
       a₁ * ((-ct + u₀ * u₁) * a₀ + (1 - u₀ ^ 2) * a₁ + (u₁ - ct * u₀) * (-uw)) +
       (-uw) * ((u₀ - ct * u₁) * a₀ + (u₁ - ct * u₀) * a₁ + (1 - ct ^ 2) * (-uw))
  have hN_err : |Nw - 7 / 72| ≤ (3 / 2) * eps0 := by
    have h1 : |a₀ ^ 2 + a₁ ^ 2 - 2 * ct * a₀ * a₁ - 7 / 72| ≤ (7 / 5) * eps0 := by
      have hid : a₀ ^ 2 + a₁ ^ 2 - 2 * ct * a₀ * a₁ - 7 / 72 =
          (a₀ + 1 / 6 - 2 * ct * a₁) * (a₀ - 1 / 6) +
          (a₁ + 1 / 6 - (1 / 3) * ct) * (a₁ - 1 / 6) +
          (-(1 / 18)) * (ct - (-3 / 4)) := by ring
      have k1 : |(a₀ + 1 / 6 - 2 * ct * a₁) * (a₀ - 1 / 6)| ≤ (3 / 4) * eps0 :=
        hm2_e (by norm_num) (by
          have hca1 : |ct * a₁| ≤ 1 / 5 := by
            rw [abs_mul]
            refine (mul_le_mul hct1_g ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            have :=
                abs_le.mp ha1; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
          have := abs_le.mp ha0; have := abs_le.mp hca1
          unfold eps0 at *; rw [abs_le]; constructor <;> linarith) ha0
      have k2 : |(a₁ + 1 / 6 - (1 / 3) * ct) * (a₁ - 1 / 6)| ≤ (59 / 100) * eps0 :=
        hm2_e (by norm_num) (by
          have := abs_le.mp ha1; have := abs_le.mp hct
          unfold eps0 at *; rw [abs_le]; constructor <;> linarith) ha1
      have k3 : |-(1 / 18) * (ct - (-3 / 4))| ≤ (1 / 18) * eps0 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith [hct]
      rw [hid]; have := abs_le.mp k1; have := abs_le.mp k2; have := abs_le.mp k3
      rw [abs_le]; constructor <;> linarith
    have hrem : |Nw - (a₀ ^ 2 + a₁ ^ 2 - 2 * ct * a₀ * a₁)| ≤ (1 / 10) * eps0 := by
      have hid : Nw - (a₀ ^ 2 + a₁ ^ 2 - 2 * ct * a₀ * a₁) =
          -(a₀ ^ 2 * u₁ ^ 2) - a₁ ^ 2 * u₀ ^ 2 + 2 * (a₀ * a₁ * (u₀ * u₁)) -
          2 * (a₀ * (u₀ - ct * u₁) * uw) - 2 * (a₁ * (u₁ - ct * u₀) * uw) +
          (1 - ct ^ 2) * uw ^ 2 := by dsimp only [Nw]; ring
      have ha0b : |a₀| ≤ 1 := by
        have := abs_le.mp ha0; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      have ha1b : |a₁| ≤ 1 := by
        have := abs_le.mp ha1; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      have p1 : |a₀ ^ 2 * u₁ ^ 2| ≤ (1 / 1000) * eps0 := by
        rw [abs_of_nonneg (by positivity)]
        have ha2 : a₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha0b]
        exact (mul_le_of_le_one_left (sq_nonneg u₁) ha2).trans (hsq_e hu1_e).2
      have p2 : |a₁ ^ 2 * u₀ ^ 2| ≤ (1 / 1000) * eps0 := by
        rw [abs_of_nonneg (by positivity)]
        have ha2 : a₁ ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha1b]
        exact (mul_le_of_le_one_left (sq_nonneg u₀) ha2).trans (hsq_e hu0_e).2
      have p3 : |a₀ * a₁ * (u₀ * u₁)| ≤ (1 / 1000) * eps0 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul ((mul_le_mul ha0b ha1b (abs_nonneg _) zero_le_one).trans_eq (one_mul
            _))
          (hm2_e (by norm_num) (hu0_e.trans (by unfold eps0; norm_num)) hu1_e)
          (abs_nonneg _) zero_le_one |> fun h => h.trans_eq (one_mul _)
      have p4 : |a₀ * (u₀ - ct * u₁) * uw| ≤ (1 / 100) * eps0 := by
        have : |u₀ - ct * u₁| ≤ 2 * eps0 :=
          (abs_sub _ _).trans (by linarith [hu0_e, hm2_e zero_le_one hct1_g hu1_e])
        have h2e : 2 * eps0 ≤ 1 / 100 := by unfold eps0; norm_num
        exact hm2_e (B := 1 / 100) (by norm_num) (by
          rw [abs_mul]; exact (mul_le_mul ha0b (this.trans h2e)
            (abs_nonneg _) (by norm_num)).trans (by norm_num)) huw_e
      have p5 : |a₁ * (u₁ - ct * u₀) * uw| ≤ (1 / 100) * eps0 := by
        have : |u₁ - ct * u₀| ≤ 2 * eps0 :=
          (abs_sub _ _).trans (by linarith [hu1_e, hm2_e zero_le_one hct1_g hu0_e])
        have h2e : 2 * eps0 ≤ 1 / 100 := by unfold eps0; norm_num
        exact hm2_e (B := 1 / 100) (by norm_num) (by
          rw [abs_mul]; exact (mul_le_mul ha1b (this.trans h2e)
            (abs_nonneg _) (by norm_num)).trans (by norm_num)) huw_e
      have p6 : |(1 - ct ^ 2) * uw ^ 2| ≤ (1 / 1000) * eps0 := by
        have h1c : 0 ≤ 1 - ct ^ 2 ∧ 1 - ct ^ 2 ≤ 1 :=
          ⟨by nlinarith [abs_le.mp hct1_g], by linarith [sq_nonneg ct]⟩
        rw [abs_of_nonneg (mul_nonneg h1c.1 (sq_nonneg _))]
        exact (mul_le_of_le_one_left (sq_nonneg _) h1c.2).trans (hsq_e huw_e).2
      rw [hid]
      have := abs_le.mp p1; have := abs_le.mp p2; have := abs_le.mp p3
      have := abs_le.mp p4; have := abs_le.mp p5; have := abs_le.mp p6
      rw [abs_le]; constructor <;> linarith
    have := abs_le.mp h1; have := abs_le.mp hrem; rw [abs_le]; constructor <;> linarith
  have hdp : 0 < det := by linarith
  have hrat_w : 1 - Nw / det - 7 / 9 =
      ((2 / 9) * (det - 7 / 16) - (Nw - 7 / 72)) / det := by
    rw [eq_div_iff hdp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hdp.ne']; ring
  rw [heq, hrat_w, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  have := abs_le.mp hdet_close; have := abs_le.mp hN_err
  have : |(2 / 9) * (det - 7 / 16) - (Nw - 7 / 72)| ≤ 2 * eps0 := by
    rw [abs_le]; constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left hdet_pos eps0_pos.le]

lemma edge_dyy_err_aux {dyy ct cb u₀ u₁ v₀ v₁ : ℝ}
    (hct : |ct - (-3 / 4)| ≤ eps0) (hcb : |cb - (-1 / 2)| ≤ eps0)
    (hu0_e : |u₀| ≤ eps0) (hu1_e : |u₁| ≤ eps0)
    (hv0_e : |v₀| ≤ eps0) (hv1_e : |v₁| ≤ eps0)
    (hct2_e : |ct ^ 2 - 9 / 16| ≤ (16 / 10) * eps0)
    (hdet_close : |1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁ - 7 / 16| ≤ 2 * eps0)
    (hdet_pos : 3 / 8 ≤ 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)
    (heq : dyy = 1 -
      ((-v₀) * ((1 - u₁ ^ 2) * (-v₀) + (-ct + u₀ * u₁) * (-v₁) + (u₀ - ct * u₁) * cb) +
       (-v₁) * ((-ct + u₀ * u₁) * (-v₀) + (1 - u₀ ^ 2) * (-v₁) + (u₁ - ct * u₀) * cb) +
       cb * ((u₀ - ct * u₁) * (-v₀) + (u₁ - ct * u₀) * (-v₁) + (1 - ct ^ 2) * cb)) /
      (1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁)) :
    |dyy - 3 / 4| ≤ 6 * eps0 := by
  set det := 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁
  have hct1_g : |ct| ≤ 1 := by
    have := abs_le.mp hct; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
  have hm2_e : ∀ {p q B : ℝ}, 0 ≤ B → |p| ≤ B → |q| ≤ eps0 → |p * q| ≤ B * eps0 := by
    intro p q B hB hp hq; rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hB
  have hsq_e : ∀ {t : ℝ}, |t| ≤ eps0 → 0 ≤ t ^ 2 ∧ t ^ 2 ≤ (1 / 1000) * eps0 := by
    intro t ht
    refine ⟨sq_nonneg t, ?_⟩
    have : |t| * |t| ≤ (1 / 1000) * eps0 :=
      mul_le_mul (ht.trans (by unfold eps0; norm_num)) ht (abs_nonneg _) (by norm_num)
    rwa [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg t)] at this
  set Ny := (-v₀) * ((1 - u₁ ^ 2) * (-v₀) + (-ct + u₀ * u₁) * (-v₁) + (u₀ - ct * u₁) * cb) +
       (-v₁) * ((-ct + u₀ * u₁) * (-v₀) + (1 - u₀ ^ 2) * (-v₁) + (u₁ - ct * u₀) * cb) +
       cb * ((u₀ - ct * u₁) * (-v₀) + (u₁ - ct * u₀) * (-v₁) + (1 - ct ^ 2) * cb)
  have hcb2 : |cb ^ 2 - 1 / 4| ≤ (11 / 10) * eps0 := by
    rw [show cb ^ 2 - 1 / 4 = (cb - (-1 / 2)) * (cb - 1 / 2) from by ring, abs_mul, mul_comm]
    refine mul_le_mul ?_ hcb (abs_nonneg _) (by norm_num)
    have := abs_le.mp hcb; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
  have hcbb : |cb| ≤ 1 := by
    have := abs_le.mp hcb; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
  have hN_err : |Ny - 7 / 64| ≤ (3 / 2) * eps0 := by
    have h1 : |(1 - ct ^ 2) * cb ^ 2 - 7 / 64| ≤ eps0 := by
      have hid : (1 - ct ^ 2) * cb ^ 2 - 7 / 64 =
          (1 - ct ^ 2) * (cb ^ 2 - 1 / 4) - (1 / 4) * (ct ^ 2 - 9 / 16) := by ring
      have h1c : |1 - ct ^ 2| ≤ 1 / 2 := by
        have := abs_le.mp hct2_e; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      have k1 : |(1 - ct ^ 2) * (cb ^ 2 - 1 / 4)| ≤ (11 / 20) * eps0 := by
        rw [abs_mul]; exact (mul_le_mul h1c hcb2 (abs_nonneg _) (by norm_num)).trans_eq (by
            ring)
      rw [hid]; have := abs_le.mp k1; have := abs_le.mp hct2_e
      rw [abs_le]; constructor <;> linarith
    have hrem : |Ny - (1 - ct ^ 2) * cb ^ 2| ≤ (1 / 2) * eps0 := by
      have hid : Ny - (1 - ct ^ 2) * cb ^ 2 =
          (1 - u₁ ^ 2) * v₀ ^ 2 + (1 - u₀ ^ 2) * v₁ ^ 2 + 2 * ((-ct + u₀ * u₁) * (v₀ * v₁)) -
          2 * (cb * (u₀ - ct * u₁) * v₀) - 2 * (cb * (u₁ - ct * u₀) * v₁) :=
              by dsimp only [Ny]; ring
      have p1 : |(1 - u₁ ^ 2) * v₀ ^ 2| ≤ (1 / 1000) * eps0 := by
        have hu : 0 ≤ 1 - u₁ ^ 2 ∧ 1 - u₁ ^ 2 ≤ 1 :=
          ⟨by have :=
              (hsq_e hu1_e).2; unfold eps0 at this; linarith, by linarith [sq_nonneg u₁]⟩
        rw [abs_of_nonneg (mul_nonneg hu.1 (sq_nonneg _))]
        exact (mul_le_of_le_one_left (sq_nonneg _) hu.2).trans (hsq_e hv0_e).2
      have p2 : |(1 - u₀ ^ 2) * v₁ ^ 2| ≤ (1 / 1000) * eps0 := by
        have hu : 0 ≤ 1 - u₀ ^ 2 ∧ 1 - u₀ ^ 2 ≤ 1 :=
          ⟨by have :=
              (hsq_e hu0_e).2; unfold eps0 at this; linarith, by linarith [sq_nonneg u₀]⟩
        rw [abs_of_nonneg (mul_nonneg hu.1 (sq_nonneg _))]
        exact (mul_le_of_le_one_left (sq_nonneg _) hu.2).trans (hsq_e hv1_e).2
      have p3 : |(-ct + u₀ * u₁) * (v₀ * v₁)| ≤ (2 / 1000) * eps0 := by
        have h13 : |-ct + u₀ * u₁| ≤ 2 := by
          have := abs_le.mp hct1_g
          have h01 := abs_le.mp (hm2_e (by norm_num : (0 : ℝ) ≤ 1)
            (hu0_e.trans (by unfold eps0; norm_num)) hu1_e)
          unfold eps0 at h01; rw [abs_le]; constructor <;> linarith
        have hvv : |v₀ * v₁| ≤ (1 / 1000) * eps0 :=
          hm2_e (by norm_num) (hv0_e.trans (by unfold eps0; norm_num)) hv1_e
        rw [abs_mul]; exact (mul_le_mul h13 hvv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have p4 : |cb * (u₀ - ct * u₁) * v₀| ≤ (1 / 100) * eps0 := by
        have : |u₀ - ct * u₁| ≤ 2 * eps0 :=
          (abs_sub _ _).trans (by linarith [hu0_e, hm2_e zero_le_one hct1_g hu1_e])
        have h2e : 2 * eps0 ≤ 1 / 100 := by unfold eps0; norm_num
        exact hm2_e (B := 1 / 100) (by norm_num) (by
          rw [abs_mul]; exact (mul_le_mul hcbb (this.trans h2e)
            (abs_nonneg _) (by norm_num)).trans (by norm_num)) hv0_e
      have p5 : |cb * (u₁ - ct * u₀) * v₁| ≤ (1 / 100) * eps0 := by
        have : |u₁ - ct * u₀| ≤ 2 * eps0 :=
          (abs_sub _ _).trans (by linarith [hu1_e, hm2_e zero_le_one hct1_g hu0_e])
        have h2e : 2 * eps0 ≤ 1 / 100 := by unfold eps0; norm_num
        exact hm2_e (B := 1 / 100) (by norm_num) (by
          rw [abs_mul]; exact (mul_le_mul hcbb (this.trans h2e)
            (abs_nonneg _) (by norm_num)).trans (by norm_num)) hv1_e
      rw [hid]
      have := abs_le.mp p1; have := abs_le.mp p2; have := abs_le.mp p3
      have := abs_le.mp p4; have := abs_le.mp p5
      rw [abs_le]; constructor <;> linarith
    have := abs_le.mp h1; have := abs_le.mp hrem; rw [abs_le]; constructor <;> linarith
  have hdp : 0 < det := by linarith
  have hrat_y : 1 - Ny / det - 3 / 4 =
      ((1 / 4) * (det - 7 / 16) - (Ny - 7 / 64)) / det := by
    rw [eq_div_iff hdp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hdp.ne']; ring
  rw [heq, hrat_y, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  have := abs_le.mp hdet_close; have := abs_le.mp hN_err
  have : |(1 / 4) * (det - 7 / 16) - (Ny - 7 / 64)| ≤ 2 * eps0 := by
    rw [abs_le]; constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left hdet_pos eps0_pos.le]

lemma edge_link_ineq {Z : SphComplex VXY}
    (hpert : IsMetricPerturbation (sphericalJoin complexX complexY) Z eps0)
    (hXL : IsExtraLarge Z)
    {MU : ℝ} (hMU_nn : 0 ≤ MU) (hMU_hi : MU ≤ eps0)
    (hu_bd : ∀ (x : VX) (k : VY), |-Real.cos (Z.len (Sum.inl x) (Sum.inr k))| ≤ MU)
    (i : Fin 11) (k : VY) :
    let u : VX → VY → ℝ := fun x y => -Real.cos (Z.len (Sum.inl x) (Sum.inr y))
    let V : VX → VY → ℝ := fun x y => u x (y - 1) + u x y + u x (y + 1)
    (-(2000 * eps0 * MU)) ≤
      V (apx i false) k + V (apx i true) k - (4 / 3) * (V (i, false) k + V (i, true) k) := by
  intro u V
  have hZ := hpert.1; have hfaces := hpert.2.1
  have hcos_close : ∀ a b : VXY, a ≠ b →
      ({a, b} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces →
      |Real.cos (Z.len a b) - Real.cos ((sphericalJoin complexX complexY).len a b)| ≤ eps0 :=
    fun a b hab hf => (Real.abs_cos_sub_cos_le _ _).trans (hpert.2.2 a b hab hf).le
  let σ : Finset VXY := {Sum.inl (i, false), Sum.inl (i, true), Sum.inr k}
  obtain ⟨hσZ, w₀, w₁, ym, yp, hw₀, hw₁, hym, hyp, hbip⟩ := edge_link_bipSusp hpert i k
  have h4 := bipartite_susp_four_cycle_gt_two_pi hbip (hXL.2 σ hσZ)
    (Finset.mem_singleton_self w₀) (Finset.mem_singleton_self w₁)
  -- Each of the 4 angles satisfies cellDist w y ≤ π/2 - pred(w, y) / d0 + 20 * eps0 * MU
  set d0 : ℝ := Real.sqrt (7 / 12)
  have hd0_lo : 3 / 4 ≤ d0 := by
    dsimp [d0]; rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) from by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hd0_hi : d0 ≤ 1 := by
    dsimp [d0]; rw [show (1 : ℝ) = Real.sqrt 1 from by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hct : |Real.cos (Z.len (Sum.inl (i, false)) (Sum.inl (i, true))) - (-3 / 4)| ≤ eps0 := by
    have hf : ({(Sum.inl (i, false) : VXY), Sum.inl (i, true)} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inl (i, false) : VXY), Sum.inl (i, true)} : Finset VXY) =
          ({(i, false), (i, true)} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by
        ext z; simp
      rw [this]; exact mk_join_face
        (Or.inr ⟨by simp, i, false, fun z hz => by simp [triFace] at hz ⊢; tauto⟩)
        (Or.inl rfl) (Or.inl ⟨(i, false), by simp⟩)
    simpa [sphericalJoin, complexX, cos_thetaX] using hcos_close _ _ (by simp) hf
  have hang : ∀ (w y : LinkVert Z σ) (s : Bool) (yv : VY),
      w.1 = Sum.inl (apx i s) → y.1 = Sum.inr yv → (yv = k - 1 ∨ yv = k + 1) →
      cellDist (linkComplex Z σ) (vtxPt w) (vtxPt y) ≤ Real.pi / 2 +
        (u (apx i s) yv + (1 / 2) * u (apx i s) k -
          (2 / 3) * (u (i, false) yv + u (i, true) yv +
            (1 / 2) * (u (i, false) k + u (i, true) k))) / d0 +
        500 * eps0 * MU := by
    intro w y s yv hw hy hyv
    have hwy : w ≠ y := fun h => by
      have := congr_arg Subtype.val h; rw [hw, hy] at this; cases this
    have hca : ∀ c : Bool,
        |Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, c))) - 1 / 6| ≤ eps0 := fun c => by
      have hne : apx i s ≠ (i, c) := fun h => apx_fst_ne i s (congr_arg Prod.fst h)
      have hf : ({(Sum.inl (apx i s) : VXY), Sum.inl (i, c)} : Finset VXY) ∈
          (sphericalJoin complexX complexY).faces := by
        have : ({(Sum.inl (apx i s) : VXY), Sum.inl (i, c)} : Finset VXY) =
            ({apx i s, (i, c)} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by
          ext z; simp
        rw [this]; exact mk_join_face (Or.inr ⟨by simp, i, s, fun z hz => by
          cases c <;> simp [triFace] at hz ⊢ <;> tauto⟩) (Or.inl rfl) (Or.inl ⟨apx i s, by simp⟩)
      simpa [sphericalJoin, complexX, hne, apx_fst_ne i s, cos_alphaX] using
        hcos_close _ _ (by simp [hne]) hf
    have hcb : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k)) - (-1 / 2)| ≤ eps0 := by
      have hyk : yv ≠ k := by
        rcases hyv with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
      have hf : ({(Sum.inr yv : VXY), Sum.inr k} : Finset VXY) ∈
          (sphericalJoin complexX complexY).faces := by
        have : ({(Sum.inr yv : VXY), Sum.inr k} : Finset VXY) =
            (∅ : Finset VX).image Sum.inl ∪ ({yv, k} : Finset VY).image Sum.inr := by ext z; simp
        rw [this]; exact mk_join_face (Or.inl rfl) (Or.inr ((pair_mem_Y_iff hyk).mpr (by
          rcases hyv with rfl | rfl <;> [exact Or.inl (by abel); exact Or.inr rfl])))
          (Or.inr ⟨yv, by simp⟩)
      simpa [sphericalJoin, complexY, hyk, cos_lenY] using hcos_close _ _ (by simp [hyk]) hf
    set ct := Real.cos (Z.len (Sum.inl (i, false)) (Sum.inl (i, true)))
    set a₀ := Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, false)))
    set a₁ := Real.cos (Z.len (Sum.inl (apx i s)) (Sum.inl (i, true)))
    set cb := Real.cos (Z.len (Sum.inr yv) (Sum.inr k))
    set u₀ := u (i, false) k; set u₁ := u (i, true) k; set uw := u (apx i s) k
    set v₀ := u (i, false) yv; set v₁ := u (i, true) yv; set vw := u (apx i s) yv
    set det := 1 - ct ^ 2 - u₀ ^ 2 - u₁ ^ 2 + 2 * ct * u₀ * u₁
    have hsq_e : ∀ {z : ℝ}, |z| ≤ eps0 → 0 ≤ z ^ 2 ∧ z ^ 2 ≤ (1 / 1000) * eps0 := by
      intro z hz; refine ⟨sq_nonneg z, ?_⟩
      have : |z| * |z| ≤ (1 / 1000) * eps0 :=
        mul_le_mul (hz.trans (by unfold eps0; norm_num)) hz (abs_nonneg _) (by norm_num)
      rwa [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg z)] at this
    have hct1_g : |ct| ≤ 1 := by
      have := abs_le.mp hct; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
    have hu0_e : |u₀| ≤ eps0 := (hu_bd (i, false) k).trans hMU_hi
    have hu1_e : |u₁| ≤ eps0 := (hu_bd (i, true) k).trans hMU_hi
    have huw_e : |uw| ≤ eps0 := (hu_bd (apx i s) k).trans hMU_hi
    have hv0_e : |v₀| ≤ eps0 := (hu_bd (i, false) yv).trans hMU_hi
    have hv1_e : |v₁| ≤ eps0 := (hu_bd (i, true) yv).trans hMU_hi
    have hcuu : |ct * u₀ * u₁| ≤ (1 / 1000) * eps0 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        ((mul_le_mul hct1_g (hu0_e.trans (by unfold eps0; norm_num))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        hu1_e (abs_nonneg _) (by norm_num)
    have hct2_e : |ct ^ 2 - 9 / 16| ≤ (16 / 10) * eps0 := by
      rw [show ct ^ 2 - 9 / 16 = (ct - (-3 / 4)) * (ct - 3 / 4) from by ring, abs_mul, mul_comm]
      refine mul_le_mul ?_ hct (abs_nonneg _) (by norm_num)
      have := abs_le.mp hct; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
    have hdet_close : |det - 7 / 16| ≤ 2 * eps0 := by
      have := abs_le.mp hct2_e; have := hsq_e hu0_e; have := hsq_e hu1_e; have := abs_le.mp hcuu
      dsimp only [det]; rw [abs_le]; constructor <;> linarith
    have hdet_pos : 3 / 8 ≤ det := by
      have := abs_le.mp hdet_close; unfold eps0 at *; linarith
    have htri := fun p q => linkInner_triple (K := Z)
      (a₀ := Sum.inl (i, false)) (a₁ := Sum.inl (i, true)) (a₂ := Sum.inr k)
      (by simp) (by simp) (by simp) (hZ.2.2.2.2.2.2.2 σ hσZ) hZ.2.2.2.2.1 hZ.2.2.2.2.2.1 p q
      (by linarith [hdet_pos] : det ≠ 0)
    set num := linkInner Z σ (Sum.inl (apx i s)) (Sum.inr yv)
    set P := vw + (1 / 2) * uw - (2 / 3) * (v₀ + v₁ + (1 / 2) * (u₀ + u₁))
    have hP_bd : |P| ≤ 4 * MU := by
      dsimp [P]
      have := abs_le.mp (hu_bd (apx i s) yv); have := abs_le.mp (hu_bd (apx i s) k)
      have := abs_le.mp (hu_bd (i, false) yv); have := abs_le.mp (hu_bd (i, true) yv)
      have := abs_le.mp (hu_bd (i, false) k); have := abs_le.mp (hu_bd (i, true) k)
      rw [abs_le]; constructor <;> linarith
    have hnum_err : |num - (-P)| ≤ 62 * eps0 * MU := by
      have hnum_eq : num = -vw -
          (a₀ * ((1 - u₁ ^ 2) * (-v₀) + (-ct + u₀ * u₁) * (-v₁) + (u₀ - ct * u₁) * cb) +
           a₁ * ((-ct + u₀ * u₁) * (-v₀) + (1 - u₀ ^ 2) * (-v₁) + (u₁ - ct * u₀) * cb) +
           (-uw) * ((u₀ - ct * u₁) * (-v₀) + (u₁ - ct * u₀) * (-v₁) + (1 - ct ^ 2) * cb)) / det :=
               by
        have h := htri (Sum.inl (apx i s)) (Sum.inr yv)
        simp only [hZ.2.2.2.2.1 (Sum.inr yv) (Sum.inl _)] at h
        simpa [num, ct, a₀, a₁, cb, u₀, u₁, uw, v₀, v₁, vw, u, det] using h
      exact edge_num_err_aux hMU_nn hMU_hi hct (hca false) (hca true) hcb
        (hu_bd (i, false) k) (hu_bd (i, true) k) (hu_bd (apx i s) k)
        (hu_bd (i, false) yv) (hu_bd (i, true) yv) hdet_pos hnum_eq
    set dww := linkInner Z σ (Sum.inl (apx i s)) (Sum.inl (apx i s))
    set dyy := linkInner Z σ (Sum.inr yv) (Sum.inr yv)
    have hdww_err : |dww - 7 / 9| ≤ 6 * eps0 := by
      have heq : dww = 1 -
          (a₀ * ((1 - u₁ ^ 2) * a₀ + (-ct + u₀ * u₁) * a₁ + (u₀ - ct * u₁) * (-uw)) +
           a₁ * ((-ct + u₀ * u₁) * a₀ + (1 - u₀ ^ 2) * a₁ + (u₁ - ct * u₀) * (-uw)) +
           (-uw) * ((u₀ - ct * u₁) * a₀ + (u₁ - ct * u₀) * a₁ + (1 - ct ^ 2) * (-uw))) / det := by
        simpa [dww, hZ.2.2.2.2.2.1, Real.cos_zero, ct, a₀, a₁, u₀, u₁, uw, u, det] using
          htri (Sum.inl (apx i s)) (Sum.inl (apx i s))
      exact edge_dww_err_aux hct (hca false) (hca true)
        hu0_e hu1_e huw_e hdet_close hdet_pos heq
    have hdyy_err : |dyy - 3 / 4| ≤ 6 * eps0 := by
      have heq : dyy = 1 -
          ((-v₀) * ((1 - u₁ ^ 2) * (-v₀) + (-ct + u₀ * u₁) * (-v₁) + (u₀ - ct * u₁) * cb) +
           (-v₁) * ((-ct + u₀ * u₁) * (-v₀) + (1 - u₀ ^ 2) * (-v₁) + (u₁ - ct * u₀) * cb) +
           cb * ((u₀ - ct * u₁) * (-v₀) + (u₁ - ct * u₀) * (-v₁) + (1 - ct ^ 2) * cb)) / det := by
        have h := htri (Sum.inr yv) (Sum.inr yv)
        simp only [hZ.2.2.2.2.1 (Sum.inr yv) (Sum.inl _)] at h
        simpa [dyy, hZ.2.2.2.2.2.1, Real.cos_zero, ct, cb, u₀, u₁, v₀, v₁, u, det] using h
      exact edge_dyy_err_aux hct hcb hu0_e hu1_e hv0_e hv1_e
        hct2_e hdet_close hdet_pos heq
    have hprod_d : |dww * dyy - 7 / 12| ≤ 12 * eps0 := by
      have hid : dww * dyy - 7 / 12 = dyy * (dww - 7 / 9) + (7 / 9) * (dyy - 3 / 4) := by ring
      have hdy1 : |dyy| ≤ 1 := by
        have := abs_le.mp hdyy_err; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      have p1 : |dyy * (dww - 7 / 9)| ≤ 6 * eps0 := by
        rw [abs_mul]; exact (mul_le_mul hdy1 hdww_err (abs_nonneg _) zero_le_one).trans_eq (by ring)
      have p2 : |(7 / 9) * (dyy - 3 / 4)| ≤ 6 * eps0 := by
        have := abs_le.mp hdyy_err; rw [abs_le]; constructor <;> linarith
      rw [hid]
      have := abs_le.mp p1; have := abs_le.mp p2; rw [abs_le]; constructor <;> linarith
    have hdww_pos : 0 < dww := by have := abs_le.mp hdww_err; unfold eps0 at *; linarith
    have hd0_sq : d0 ^ 2 = 7 / 12 := Real.sq_sqrt (by norm_num)
    have hd0_55 : 11 / 20 ≤ d0 := by linarith [hd0_lo]
    obtain ⟨hrat_half, harc_bd⟩ := arccos_ratio_bound hMU_nn hMU_hi hd0_55
      hP_bd hnum_err hdww_pos (by rwa [hd0_sq])
    set rat := num / (Real.sqrt dww * Real.sqrt dyy)
    have hcd_eq : cellDist (linkComplex Z σ) (vtxPt w) (vtxPt y) = Real.arccos rat := by
      rw [cellDist_eq_arccos, gramForm_vtxPt]
      dsimp [linkComplex]; rw [if_neg hwy, hw, hy,
        Real.cos_arccos (by linarith [(abs_le.mp hrat_half).1])
          (by linarith [(abs_le.mp hrat_half).2])]
    rw [hcd_eq]; exact harc_bd
  have h1 := hang w₀ ym false (k - 1) hw₀ hym (Or.inl rfl)
  have h2 := hang w₀ yp false (k + 1) hw₀ hyp (Or.inr rfl)
  have h3 := hang w₁ ym true (k - 1) hw₁ hym (Or.inl rfl)
  have h4' := hang w₁ yp true (k + 1) hw₁ hyp (Or.inr rfl)
  have hsum : 0 < (V (apx i false) k + V (apx i true) k -
      (4 / 3) * (V (i, false) k + V (i, true) k)) / d0 + 2000 * eps0 * MU := by
    have hcomb : (V (apx i false) k + V (apx i true) k -
        (4 / 3) * (V (i, false) k + V (i, true) k)) / d0 =
      (u (apx i false) (k - 1) + (1 / 2) * u (apx i false) k -
        (2 / 3) * (u (i, false) (k - 1) + u (i, true) (k - 1) +
          (1 / 2) * (u (i, false) k + u (i, true) k))) / d0 +
      (u (apx i false) (k + 1) + (1 / 2) * u (apx i false) k -
        (2 / 3) * (u (i, false) (k + 1) + u (i, true) (k + 1) +
          (1 / 2) * (u (i, false) k + u (i, true) k))) / d0 +
      (u (apx i true) (k - 1) + (1 / 2) * u (apx i true) k -
        (2 / 3) * (u (i, false) (k - 1) + u (i, true) (k - 1) +
          (1 / 2) * (u (i, false) k + u (i, true) k))) / d0 +
      (u (apx i true) (k + 1) + (1 / 2) * u (apx i true) k -
        (2 / 3) * (u (i, false) (k + 1) + u (i, true) (k + 1) +
          (1 / 2) * (u (i, false) k + u (i, true) k))) / d0 := by
      dsimp only [V]; ring
    rw [hcomb]; linarith
  have hpos_d0 : 0 < d0 := by linarith
  have hmul := mul_lt_mul_of_pos_right hsum hpos_d0
  rw [zero_mul, add_mul, div_mul_cancel₀ _ hpos_d0.ne'] at hmul
  have : 2000 * eps0 * MU * d0 ≤ 2000 * eps0 * MU :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) eps0_pos.le) hMU_nn) hd0_hi
  linarith

lemma vtx_num_err_aux {num cz cb c0 ux uz0 vx vz MU : ℝ}
    (hMU_nn : 0 ≤ MU) (hMU_hi : MU ≤ eps0)
    (hc0_bd : |c0| ≤ 3 / 4) (hczx : |cz - c0| ≤ eps0) (hcb : |cb - (-1 / 2)| ≤ eps0)
    (bux : |ux| ≤ MU) (buz : |uz0| ≤ MU) (bvx : |vx| ≤ MU)
    (hdet_pos : 9 / 10 ≤ 1 - ux ^ 2)
    (heq : num = -vz - (cz * (-vx - (-ux) * cb) + (-uz0) * (cb - (-ux) * (-vx))) /
      (1 - ux ^ 2)) :
    |num - (-(vz + (1 / 2) * uz0 - c0 * (vx + (1 / 2) * ux)))| ≤ 15 * eps0 * MU := by
  set det := 1 - ux ^ 2
  set P := vz + (1 / 2) * uz0 - c0 * (vx + (1 / 2) * ux)
  let dcz := cz - c0; let dcb := cb - (-1 / 2)
  have halg : (num - (-P)) * det =
      dcz * (vx + (1 / 2) * ux) + dcb * (uz0 - cz * ux) +
      ux ^ 2 * (-(1 / 2) * uz0 + c0 * vx + (1 / 2) * c0 * ux) - uz0 * ux * vx := by
    have hdp : det ≠ 0 := by linarith
    have hsub : ∀ x : ℝ, -vz - x / det - (-P) = (-vz + P) - x / det := fun _ => by ring
    rw [heq, hsub, sub_mul, div_mul_cancel₀ _ hdp]
    dsimp only [P, det, dcz, dcb]; ring
  have hbm : ∀ {a b C : ℝ}, 0 ≤ C → |a| ≤ eps0 → |b| ≤ C * MU →
      |a * b| ≤ C * (eps0 * MU) := fun _ ha hb => by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) eps0_pos.le).trans_eq (by ring)
  have hcz1 : |cz| ≤ 1 := by
    have := abs_le.mp hczx; have := abs_le.mp hc0_bd; unfold eps0 at *
    rw [abs_le]; constructor <;> linarith
  have t1 : |dcz * (vx + (1 / 2) * ux)| ≤ 2 * (eps0 * MU) :=
    hbm (by norm_num) hczx (by
      have := abs_le.mp bvx; have := abs_le.mp bux; rw [abs_le]; constructor <;> linarith)
  have t2 : |dcb * (uz0 - cz * ux)| ≤ 2 * (eps0 * MU) :=
    hbm (by norm_num : (0 : ℝ) ≤ 2) hcb (show |uz0 - cz * ux| ≤ 2 * MU by
    have hcu : |cz * ux| ≤ MU := by
      rw [abs_mul]
      exact (mul_le_mul hcz1 bux (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have := abs_le.mp buz; have := abs_le.mp hcu; rw [abs_le]; constructor <;> linarith)
  have hux2 : ux ^ 2 ≤ eps0 * MU := by
    have := hbm zero_le_one (bux.trans hMU_hi) (by simpa using bux)
    rwa [one_mul, ← sq, abs_of_nonneg (sq_nonneg _)] at this
  have t3 : |ux ^ 2 * (-(1 / 2) * uz0 + c0 * vx + (1 / 2) * c0 * ux)| ≤ 2 * (eps0 * MU) := by
    have : |-(1 / 2) * uz0 + c0 * vx + (1 / 2) * c0 * ux| ≤ 2 := by
      have h1 : |c0 * vx| ≤ 1 := by
        have hv1 : |vx| ≤ 1 := bvx.trans (hMU_hi.trans (by unfold eps0; norm_num))
        rw [abs_mul]
        exact (mul_le_mul hc0_bd hv1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h2 : |c0 * ux| ≤ 1 := by
        have hu1 : |ux| ≤ 1 := bux.trans (hMU_hi.trans (by unfold eps0; norm_num))
        rw [abs_mul]
        exact (mul_le_mul hc0_bd hu1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have := abs_le.mp (buz.trans hMU_hi); have := abs_le.mp h1; have := abs_le.mp h2
      unfold eps0 at *; rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hux2 this (abs_nonneg _)
      (mul_nonneg eps0_pos.le hMU_nn)).trans_eq (by ring)
  have t4 : |uz0 * ux * vx| ≤ eps0 * MU := by
    have hu1 : |ux| ≤ 1 := bux.trans (hMU_hi.trans (by unfold eps0; norm_num))
    rw [abs_mul, abs_mul]
    exact (mul_le_mul ((mul_le_mul (buz.trans hMU_hi) hu1
      (abs_nonneg _) eps0_pos.le).trans_eq (mul_one _))
      bvx (abs_nonneg _) eps0_pos.le).trans_eq (by ring)
  have htot : |(num - (-P)) * det| ≤ 8 * (eps0 * MU) := by
    have hem : 0 ≤ eps0 * MU := mul_nonneg eps0_pos.le hMU_nn
    rw [halg]
    have := abs_le.mp t1; have := abs_le.mp t2; have := abs_le.mp t3; have := abs_le.mp t4
    rw [abs_le]; constructor <;> linarith
  have hdp0 : 0 < det := by linarith
  rw [abs_mul, abs_of_pos hdp0, mul_comm] at htot
  have hem : 0 ≤ eps0 * MU := mul_nonneg eps0_pos.le hMU_nn
  have hmn : (9 / 10) * |num - (-P)| ≤ 8 * (eps0 * MU) :=
    (mul_le_mul_of_nonneg_right hdet_pos (abs_nonneg (num - (-P)))).trans htot
  linarith [show 15 * eps0 * MU = 15 * (eps0 * MU) from by ring]

lemma vtx_diag_err_aux {dzz dyy cz cb c0 s0 ux uz0 vx : ℝ}
    (hcs_id : c0 ^ 2 + s0 ^ 2 = 1) (hc0_bd : |c0| ≤ 3 / 4)
    (hczx : |cz - c0| ≤ eps0) (hcb : |cb - (-1 / 2)| ≤ eps0)
    (hux_e : |ux| ≤ eps0) (huz_e : |uz0| ≤ eps0) (hvx_e : |vx| ≤ eps0)
    (hdet_pos : 9 / 10 ≤ 1 - ux ^ 2)
    (heqz : dzz = 1 - (cz * (cz - (-ux) * (-uz0)) + (-uz0) * (-uz0 - (-ux) * cz)) /
      (1 - ux ^ 2))
    (heqy : dyy = 1 - ((-vx) * (-vx - (-ux) * cb) + cb * (cb - (-ux) * (-vx))) /
      (1 - ux ^ 2)) :
    |dzz - s0 ^ 2| ≤ 4 * eps0 ∧ |dyy - 3 / 4| ≤ 4 * eps0 := by
  set det := 1 - ux ^ 2
  have hsq_e2 : ∀ {w : ℝ}, |w| ≤ eps0 → 0 ≤ w ^ 2 ∧ w ^ 2 ≤ (1 / 1000) * eps0 := by
    intro w hw; refine ⟨sq_nonneg w, ?_⟩
    have : |w| * |w| ≤ (1 / 1000) * eps0 :=
      mul_le_mul (hw.trans (by unfold eps0; norm_num)) hw (abs_nonneg _) (by norm_num)
    rwa [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg w)] at this
  refine ⟨?_, ?_⟩
  · have heq := heqz
    have hs02 : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
    have hdp : 0 < det := by linarith
    have hcz2 : |cz ^ 2 - c0 ^ 2| ≤ 2 * eps0 := by
      rw [show cz ^ 2 - c0 ^ 2 = (cz + c0) * (cz - c0) from by ring, abs_mul]
      refine mul_le_mul ?_ hczx (abs_nonneg _) (by norm_num)
      have := abs_le.mp hczx; have := abs_le.mp hc0_bd; unfold eps0 at *
      rw [abs_le]; constructor <;> linarith
    have hcuz : |cz * ux * uz0| ≤ (1 / 1000) * eps0 := by
      have hcz1 : |cz| ≤ 1 := by
        have := abs_le.mp hczx; have := abs_le.mp hc0_bd; unfold eps0 at *
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        ((mul_le_mul hcz1 (hux_e.trans (by unfold eps0; norm_num))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        huz_e (abs_nonneg _) (by norm_num)
    have hc02 : 0 ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ 1 := ⟨sq_nonneg c0, by nlinarith [abs_le.mp hc0_bd]⟩
    have hcu2 : |c0 ^ 2 * ux ^ 2| ≤ (1 / 1000) * eps0 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (sq_nonneg ux) hc02.2).trans (hsq_e2 hux_e).2
    have hrat_d : 1 - (cz * (cz - (-ux) * (-uz0)) + (-uz0) * (-uz0 - (-ux) * cz)) / det -
        (1 - c0 ^ 2) =
        (-(cz ^ 2 - c0 ^ 2) - c0 ^ 2 * ux ^ 2 - uz0 ^ 2 + 2 * (cz * ux * uz0)) / det := by
      rw [eq_div_iff hdp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hdp.ne']
      dsimp only [det]; ring
    rw [heq, hs02, hrat_d, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have := abs_le.mp hcz2; have := abs_le.mp hcuz; have := abs_le.mp hcu2; have := hsq_e2 huz_e
    have : |-(cz ^ 2 - c0 ^ 2) - c0 ^ 2 * ux ^ 2 - uz0 ^ 2 + 2 * (cz * ux * uz0)| ≤ 3 * eps0 := by
      rw [abs_le]; constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_left hdet_pos eps0_pos.le]
  · have heq := heqy
    have hdp : 0 < det := by linarith
    have hcb2 : |cb ^ 2 - 1 / 4| ≤ (11 / 10) * eps0 := by
      rw [show cb ^ 2 - 1 / 4 = (cb - 1 / 2) * (cb - (-1 / 2)) from by ring, abs_mul]
      refine mul_le_mul ?_ hcb (abs_nonneg _) (by norm_num)
      have := abs_le.mp hcb; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
    have hcuv : |cb * ux * vx| ≤ (1 / 1000) * eps0 := by
      have hcb1 : |cb| ≤ 1 := by
        have := abs_le.mp hcb; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        ((mul_le_mul hcb1 (hux_e.trans (by unfold eps0; norm_num))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        hvx_e (abs_nonneg _) (by norm_num)
    have hrat_d : 1 - ((-vx) * (-vx - (-ux) * cb) + cb * (cb - (-ux) * (-vx))) / det - 3 / 4 =
        (-(cb ^ 2 - 1 / 4) - (1 / 4) * ux ^ 2 - vx ^ 2 + 2 * (cb * ux * vx)) / det := by
      rw [eq_div_iff hdp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hdp.ne']
      dsimp only [det]; ring
    rw [heq, hrat_d, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have := abs_le.mp hcb2; have := abs_le.mp hcuv; have := hsq_e2 hux_e; have := hsq_e2 hvx_e
    have : |-(cb ^ 2 - 1 / 4) - (1 / 4) * ux ^ 2 - vx ^ 2 + 2 * (cb * ux * vx)| ≤ 2 * eps0 := by
      rw [abs_le]; constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_left hdet_pos eps0_pos.le]

lemma vtx_link_ineq {Z : SphComplex VXY}
    (hpert : IsMetricPerturbation (sphericalJoin complexX complexY) Z eps0)
    (hXL : IsExtraLarge Z)
    {MU : ℝ} (hMU_nn : 0 ≤ MU) (hMU_hi : MU ≤ eps0)
    (hu_bd : ∀ (x : VX) (k : VY), |-Real.cos (Z.len (Sum.inl x) (Sum.inr k))| ≤ MU)
    (x : VX) (c : Bool) (k : VY) :
    let u : VX → VY → ℝ := fun a y => -Real.cos (Z.len (Sum.inl a) (Sum.inr y))
    let V : VX → VY → ℝ := fun a y => u a (y - 1) + u a y + u a (y + 1)
    (-(2000 * eps0 * MU)) ≤
      (V (x.1, !x.2) k + (3 / 4) * V x k) / (Real.sqrt 7 / 4) +
      (V (prevBlk x, c) k - (1 / 6) * V x k) / (Real.sqrt 35 / 6) := by
  intro u V
  have hZ := hpert.1
  have hcos_close : ∀ a b : VXY, a ≠ b →
      ({a, b} : Finset VXY) ∈ (sphericalJoin complexX complexY).faces →
      |Real.cos (Z.len a b) - Real.cos ((sphericalJoin complexX complexY).len a b)| ≤ eps0 :=
    fun a b hab hf => (Real.abs_cos_sub_cos_le _ _).trans (hpert.2.2 a b hab hf).le
  let σ : Finset VXY := {Sum.inl x, Sum.inr k}
  obtain ⟨hσZ, A, B, u₀, u₃, u₄, ym, yp, hu₀A, hu₃B, hu₄B, hu₀v, hu₃v, hu₄v, hym, hyp, hbip⟩ :=
    vtx_link_bipSusp hpert x k
  let ub : LinkVert Z σ := if c then u₄ else u₃
  have hubB : ub ∈ B := by dsimp only [ub]; cases c <;> [exact hu₃B; exact hu₄B]
  have hubv : ub.1 = Sum.inl (prevBlk x, c) :=
      by dsimp only [ub]; cases c <;> [exact hu₃v; exact hu₄v]
  have h4 := bipartite_susp_four_cycle_gt_two_pi hbip (hXL.2 σ hσZ) hu₀A hubB
  have hang2 : ∀ (uz y : LinkVert Z σ) (z : VX) (yv : VY) (c0 s0 : ℝ),
      uz.1 = Sum.inl z → y.1 = Sum.inr yv → (yv = k - 1 ∨ yv = k + 1) →
      z ≠ x → ({x, z} : Finset VX) ∈ complexX.faces →
      Real.cos (complexX.len z x) = c0 → c0 ^ 2 + s0 ^ 2 = 1 → |c0| ≤ 3 / 4 → 13 / 20 ≤ s0 →
      cellDist (linkComplex Z σ) (vtxPt uz) (vtxPt y) ≤ Real.pi / 2 +
        (u z yv + (1 / 2) * u z k - c0 * (u x yv + (1 / 2) * u x k)) /
          (s0 * (Real.sqrt 3 / 2)) + 500 * eps0 * MU := by
    intro uz y z yv c0 s0 huz hy hyv hzx hzxf hc0eq hcs_id hc0_bd hs0_lo
    have huzy : uz ≠ y := fun h => by
      have := congr_arg Subtype.val h; rw [huz, hy] at this; cases this
    have hczx : |Real.cos (Z.len (Sum.inl z) (Sum.inl x)) - c0| ≤ eps0 := by
      have hf : ({(Sum.inl z : VXY), Sum.inl x} : Finset VXY) ∈
          (sphericalJoin complexX complexY).faces := by
        have : ({(Sum.inl z : VXY), Sum.inl x} : Finset VXY) =
            ({z, x} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by ext q; simp
        rw [this]; exact mk_join_face (Or.inr (by rwa [Finset.pair_comm])) (Or.inl rfl)
          (Or.inl ⟨z, by simp⟩)
      simpa [sphericalJoin, hc0eq] using hcos_close _ _ (by simp [hzx]) hf
    have hcb : |Real.cos (Z.len (Sum.inr yv) (Sum.inr k)) - (-1 / 2)| ≤ eps0 := by
      have hyk : yv ≠ k := by
        rcases hyv with rfl | rfl <;> [exact fin5_sub_one_ne k; exact fin5_add_one_ne k]
      have hf : ({(Sum.inr yv : VXY), Sum.inr k} : Finset VXY) ∈
          (sphericalJoin complexX complexY).faces := by
        have : ({(Sum.inr yv : VXY), Sum.inr k} : Finset VXY) =
            (∅ : Finset VX).image Sum.inl ∪ ({yv, k} : Finset VY).image Sum.inr := by ext q; simp
        rw [this]; exact mk_join_face (Or.inl rfl) (Or.inr ((pair_mem_Y_iff hyk).mpr (by
          rcases hyv with rfl | rfl <;> [exact Or.inl (by abel); exact Or.inr rfl])))
          (Or.inr ⟨yv, by simp⟩)
      simpa [sphericalJoin, complexY, hyk, cos_lenY] using hcos_close _ _ (by simp [hyk]) hf
    have hp2 := fun p q => (linkInner_pair (K := Z) (a₀ := Sum.inl x) (a₁ := Sum.inr k)
      (by simp) (hZ.2.2.2.2.2.2.2 σ hσZ) hZ.2.2.2.2.1 hZ.2.2.2.2.2.1 p q).2
    set cz := Real.cos (Z.len (Sum.inl z) (Sum.inl x))
    set cb := Real.cos (Z.len (Sum.inr yv) (Sum.inr k))
    set ux := u x k; set uz0 := u z k; set vx := u x yv; set vz := u z yv
    have bux : |ux| ≤ MU := hu_bd x k
    have buz : |uz0| ≤ MU := hu_bd z k
    have bvx : |vx| ≤ MU := hu_bd x yv
    have bvz : |vz| ≤ MU := hu_bd z yv
    set det := 1 - ux ^ 2
    have hdet_pos : 9 / 10 ≤ det := by
      dsimp [det]; have := abs_le.mp (bux.trans hMU_hi); unfold eps0 at *; nlinarith
    set num := linkInner Z σ (Sum.inl z) (Sum.inr yv)
    set P := vz + (1 / 2) * uz0 - c0 * (vx + (1 / 2) * ux)
    have hP_bd : |P| ≤ 3 * MU := by
      dsimp [P]
      have h1 : |c0 * (vx + (1 / 2) * ux)| ≤ (3 / 2) * MU := by
        rw [abs_mul]
        have : |vx + (1 / 2) * ux| ≤ (3 / 2) * MU := by
          have := abs_le.mp bvx; have := abs_le.mp bux; rw [abs_le]; constructor <;> linarith
        exact (mul_le_mul hc0_bd this (abs_nonneg _) (by norm_num)).trans (by linarith)
      have := abs_le.mp bvz; have := abs_le.mp buz; have := abs_le.mp h1
      rw [abs_le]; constructor <;> linarith
    have hnum_err : |num - (-P)| ≤ 15 * eps0 * MU := by
      have heq : num = -vz - (cz * (-vx - (-ux) * cb) + (-uz0) * (cb - (-ux) * (-vx))) / det := by
        have h := hp2 (Sum.inl z) (Sum.inr yv)
        simp only [hZ.2.2.2.2.1 (Sum.inr yv) (Sum.inl _)] at h
        simpa [num, cz, cb, ux, uz0, vx, vz, u, det] using h
      exact vtx_num_err_aux hMU_nn hMU_hi hc0_bd hczx hcb bux buz bvx hdet_pos heq
    set dzz := linkInner Z σ (Sum.inl z) (Sum.inl z)
    set dyy := linkInner Z σ (Sum.inr yv) (Sum.inr yv)
    set d0 : ℝ := s0 * (Real.sqrt 3 / 2)
    have hd0_sq : d0 ^ 2 = s0 ^ 2 * (3 / 4) := by
      dsimp [d0]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hd0_lo : 11 / 20 ≤ d0 := by
      have hs3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 17 / 10 by norm_num)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hp : (13 / 20 : ℝ) * (17 / 20) ≤ s0 * (Real.sqrt 3 / 2) :=
        mul_le_mul hs0_lo (by linarith) (by norm_num) (by linarith)
      dsimp [d0]; linarith
    have heqz : dzz = 1 - (cz * (cz - (-ux) * (-uz0)) + (-uz0) * (-uz0 - (-ux) * cz)) / det := by
      simpa [dzz, hZ.2.2.2.2.2.1, Real.cos_zero, cz, ux, uz0, u, det] using
        hp2 (Sum.inl z) (Sum.inl z)
    have heqy : dyy = 1 - ((-vx) * (-vx - (-ux) * cb) + cb * (cb - (-ux) * (-vx))) / det := by
      have h := hp2 (Sum.inr yv) (Sum.inr yv)
      simp only [hZ.2.2.2.2.1 (Sum.inr yv) (Sum.inl _)] at h
      simpa [dyy, hZ.2.2.2.2.2.1, Real.cos_zero, cb, ux, vx, u, det] using h
    obtain ⟨hdzz_err, hdyy_err⟩ := vtx_diag_err_aux hcs_id hc0_bd hczx hcb
      (bux.trans hMU_hi) (buz.trans hMU_hi) (bvx.trans hMU_hi) hdet_pos heqz heqy
    have hs0_hi : s0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg c0]
    have hprod_d : |dzz * dyy - d0 ^ 2| ≤ 10 * eps0 := by
      have hid : dzz * dyy - s0 ^ 2 * (3 / 4) =
          dyy * (dzz - s0 ^ 2) + s0 ^ 2 * (dyy - 3 / 4) := by ring
      have hdy1 : |dyy| ≤ 1 := by
        have := abs_le.mp hdyy_err; unfold eps0 at *; rw [abs_le]; constructor <;> linarith
      have p1 : |dyy * (dzz - s0 ^ 2)| ≤ 6 * eps0 := by
        rw [abs_mul]
        exact (mul_le_mul hdy1 hdzz_err (abs_nonneg _) zero_le_one).trans (by linarith [eps0_pos])
      have p2 : |s0 ^ 2 * (dyy - 3 / 4)| ≤ 4 * eps0 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s0)]
        exact (mul_le_mul hs0_hi hdyy_err (abs_nonneg _) zero_le_one).trans_eq (by ring)
      rw [hd0_sq, hid]
      have := abs_le.mp p1; have := abs_le.mp p2; rw [abs_le]; constructor <;> linarith
    have hdzz_pos : 0 < dzz := by
      have := abs_le.mp hdzz_err
      have hs02_lo : (13 / 20 : ℝ) * (13 / 20) ≤ s0 * s0 :=
        mul_le_mul hs0_lo hs0_lo (by norm_num) (by linarith)
      rw [← sq] at hs02_lo; unfold eps0 at *; linarith
    have hem : 0 ≤ eps0 * MU := mul_nonneg eps0_pos.le hMU_nn
    obtain ⟨hrat_half, harc_bd⟩ := arccos_ratio_bound hMU_nn hMU_hi hd0_lo
      (hP_bd.trans (by linarith)) (hnum_err.trans (by linarith)) hdzz_pos
      (hprod_d.trans (by linarith [eps0_pos]))
    set rat := num / (Real.sqrt dzz * Real.sqrt dyy)
    have hcd : cellDist (linkComplex Z σ) (vtxPt uz) (vtxPt y) = Real.arccos rat := by
      rw [cellDist_eq_arccos, gramForm_vtxPt]; dsimp [linkComplex]
      rw [if_neg huzy, huz, hy,
        Real.cos_arccos (by linarith [(abs_le.mp hrat_half).1])
          (by linarith [(abs_le.mp hrat_half).2])]
    rw [hcd]; exact harc_bd
  have hd := x_neighbors_distinct x
  have hst_id : (-3 / 4 : ℝ) ^ 2 + (Real.sqrt 7 / 4) ^ 2 = 1 := by
    rw [div_pow (Real.sqrt 7), Real.sq_sqrt (by norm_num)]; norm_num
  have hsa_id : (1 / 6 : ℝ) ^ 2 + (Real.sqrt 35 / 6) ^ 2 = 1 := by
    rw [div_pow (Real.sqrt 35), Real.sq_sqrt (by norm_num)]; norm_num
  have hst_lo : (13 / 20 : ℝ) ≤ Real.sqrt 7 / 4 := by
    have : (13 / 5 : ℝ) ≤ Real.sqrt 7 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 13 / 5 by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hsa_lo : (13 / 20 : ℝ) ≤ Real.sqrt 35 / 6 := by
    have : (5 : ℝ) ≤ Real.sqrt 35 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hzx0 : (x.1, !x.2) ≠ x := hd.1
  have hzxc : (prevBlk x, c) ≠ x := by cases c <;> [exact hd.2.2.2.1; exact hd.2.2.2.2.1]
  have hcos0 : Real.cos (complexX.len (x.1, !x.2) x) = -3 / 4 := by
    dsimp [complexX]; rw [if_neg hzx0, if_pos rfl, cos_thetaX]
  have hcosc : Real.cos (complexX.len (prevBlk x, c) x) = 1 / 6 := by
    have hp : prevBlk x ≠ x.1 := fun h => by
      rcases x with ⟨j, false | true⟩
      · exact hd.2.2.2.1 (Prod.ext h rfl)
      · exact hd.2.2.2.2.1 (Prod.ext h rfl)
    dsimp [complexX]; rw [if_neg hzxc, if_neg hp, cos_alphaX]
  have hf0 : ({x, (x.1, !x.2)} : Finset VX) ∈ complexX.faces :=
    (pair_mem_X_neighbors x _ hzx0).mpr (by simp)
  have hfc : ({x, (prevBlk x, c)} : Finset VX) ∈ complexX.faces :=
    (pair_mem_X_neighbors x _ hzxc).mpr (by cases c <;> simp)
  have a1 := hang2 u₀ ym (x.1, !x.2) (k - 1) (-3 / 4) (Real.sqrt 7 / 4)
    hu₀v hym (Or.inl rfl) hzx0 hf0 hcos0 hst_id (by norm_num) hst_lo
  have a2 := hang2 u₀ yp (x.1, !x.2) (k + 1) (-3 / 4) (Real.sqrt 7 / 4)
    hu₀v hyp (Or.inr rfl) hzx0 hf0 hcos0 hst_id (by norm_num) hst_lo
  have a3 := hang2 ub ym (prevBlk x, c) (k - 1) (1 / 6) (Real.sqrt 35 / 6)
    hubv hym (Or.inl rfl) hzxc hfc hcosc hsa_id (by norm_num) hsa_lo
  have a4 := hang2 ub yp (prevBlk x, c) (k + 1) (1 / 6) (Real.sqrt 35 / 6)
    hubv hyp (Or.inr rfl) hzxc hfc hcosc hsa_id (by norm_num) hsa_lo
  set sb : ℝ := Real.sqrt 3 / 2
  have hsb_pos : 0 < sb := by dsimp [sb]; positivity
  have hsb_hi : sb ≤ 1 := by
    dsimp [sb]
    have : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hsum : 0 < ((V (x.1, !x.2) k + (3 / 4) * V x k) / (Real.sqrt 7 / 4) +
      (V (prevBlk x, c) k - (1 / 6) * V x k) / (Real.sqrt 35 / 6)) / sb + 2000 * eps0 * MU := by
    have hdiv : ∀ (p q : ℝ), p / (q * sb) = (p / q) / sb := fun p q => div_mul_eq_div_div p q sb
    simp only [hdiv] at a1 a2 a3 a4
    have : ((V (x.1, !x.2) k + (3 / 4) * V x k) / (Real.sqrt 7 / 4) +
        (V (prevBlk x, c) k - (1 / 6) * V x k) / (Real.sqrt 35 / 6)) / sb =
      ((u (x.1, !x.2) (k - 1) + (1 / 2) * u (x.1, !x.2) k -
        (-3 / 4) * (u x (k - 1) + (1 / 2) * u x k)) / (Real.sqrt 7 / 4)) / sb +
      ((u (x.1, !x.2) (k + 1) + (1 / 2) * u (x.1, !x.2) k -
        (-3 / 4) * (u x (k + 1) + (1 / 2) * u x k)) / (Real.sqrt 7 / 4)) / sb +
      ((u (prevBlk x, c) (k - 1) + (1 / 2) * u (prevBlk x, c) k -
        (1 / 6) * (u x (k - 1) + (1 / 2) * u x k)) / (Real.sqrt 35 / 6)) / sb +
      ((u (prevBlk x, c) (k + 1) + (1 / 2) * u (prevBlk x, c) k -
        (1 / 6) * (u x (k + 1) + (1 / 2) * u x k)) / (Real.sqrt 35 / 6)) / sb := by
      dsimp [V]; ring
    linarith
  have hmul := mul_lt_mul_of_pos_right hsum hsb_pos
  rw [zero_mul, add_mul, div_mul_cancel₀ _ hsb_pos.ne'] at hmul
  have : 2000 * eps0 * MU * sb ≤ 2000 * eps0 * MU :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) eps0_pos.le) hMU_nn) hsb_hi
  linarith

lemma join_cos_all_zero {Z : SphComplex VXY}
    (hpert : IsMetricPerturbation (sphericalJoin complexX complexY) Z eps0)
    (hXL : IsExtraLarge Z) :
    ∀ (x : VX) (k : VY), Real.cos (Z.len (Sum.inl x) (Sum.inr k)) = 0 := by
  let u : VX → VY → ℝ := fun x k => -Real.cos (Z.len (Sum.inl x) (Sum.inr k))
  let S : Finset ℝ := Finset.univ.image fun p : VX × VY => |u p.1 p.2|
  have hS_ne : S.Nonempty :=
    ⟨|u (0, false) 0|, Finset.mem_image.mpr ⟨((0, false), 0), Finset.mem_univ _, rfl⟩⟩
  set MU := S.max' hS_ne
  have hu_bd : ∀ (x : VX) (k : VY), |u x k| ≤ MU := fun x k =>
    Finset.le_max' S |u x k| (Finset.mem_image.mpr ⟨(x, k), Finset.mem_univ _, rfl⟩)
  have hMU_nn : 0 ≤ MU := (abs_nonneg _).trans (hu_bd (0, false) 0)
  have hMU_hi : MU ≤ eps0 := Finset.max'_le S hS_ne _ fun r hr => by
    obtain ⟨⟨x, k⟩, _, rfl⟩ := Finset.mem_image.mp hr
    have hf : ({(Sum.inl x : VXY), Sum.inr k} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inl x : VXY), Sum.inr k} : Finset VXY) =
          ({x} : Finset VX).image Sum.inl ∪ ({k} : Finset VY).image Sum.inr := by ext q; simp
      rw [this]; exact mk_join_face (Or.inr (valid_X.2.1 x)) (Or.inr (valid_Y.2.1 k))
        (Or.inl ⟨x, by simp⟩)
    simpa [u, sphericalJoin, Real.cos_pi_div_two] using
      (Real.abs_cos_sub_cos_le (Z.len (Sum.inl x) (Sum.inr k))
        ((sphericalJoin complexX complexY).len (Sum.inl x) (Sum.inr k))).trans
        (hpert.2.2 _ _ (by simp) hf).le
  set η : ℝ := 2000 * eps0 * MU
  have hη_nn : 0 ≤ η := mul_nonneg (mul_nonneg (by norm_num) eps0_pos.le) hMU_nn
  let V : VX → VY → ℝ := fun x k => u x (k - 1) + u x k + u x (k + 1)
  have hV_bound : ∀ k : VY, ∀ x : VX, |V x k| ≤ 3200 * η := by
    intro k
    let E : Fin 11 → ℝ := fun i =>
      V (apx i false) k + V (apx i true) k - (4 / 3) * (V (i, false) k + V (i, true) k)
    set st : ℝ := Real.sqrt 7 / 4
    set sa : ℝ := Real.sqrt 35 / 6
    let F : VX × Bool → ℝ := fun p =>
      (V (p.1.1, !p.1.2) k + (3 / 4) * V p.1 k) / st +
      (V (prevBlk p.1, p.2) k - (1 / 6) * V p.1 k) / sa
    have hE_ge : ∀ i : Fin 11, -η ≤ E i := fun i =>
      edge_link_ineq hpert hXL hMU_nn hMU_hi hu_bd i k
    have hF_ge : ∀ p : VX × Bool, -η ≤ F p := fun p =>
      vtx_link_ineq hpert hXL hMU_nn hMU_hi hu_bd p.1 p.2 k
    have hsum_VX : ∀ f : VX → ℝ, ∑ x : VX, f x = ∑ i : Fin 11, (f (i, false) + f (i, true)) :=
      fun f => by rw [Fintype.sum_prod_type]; simp [add_comm]
    have hsum_shift : ∀ (d : Fin 11) (f : Fin 11 → ℝ), ∑ i : Fin 11, f (i + d) = ∑ i : Fin 11,
        f i :=
      fun d f => Equiv.sum_comp (Equiv.addRight d) f
    have hsumE : ∑ i : Fin 11, E i = -(1 / 3) * ∑ x : VX, V x k := by
      dsimp [E, apx]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_shift 1 (fun i => V (i, false) k), hsum_shift 3 (fun i => V (i, true) k), hsum_VX]
      ring
    set K0 : ℝ := (7 / 2) / st + (5 / 3) / sa
    have hK0_bounds : 6 ≤ K0 ∧ K0 ≤ 8 := by
      have hs7 : (5 / 2 : ℝ) ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ 11 / 4 :=
        ⟨by rw [← Real.sqrt_sq (show (0 : ℝ) ≤
            5 / 2 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num),
         by rw [← Real.sqrt_sq (show (0 : ℝ) ≤
             11 / 4 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num)⟩
      have hs35 : (29 / 5 : ℝ) ≤ Real.sqrt 35 ∧ Real.sqrt 35 ≤ 6 :=
        ⟨by rw [← Real.sqrt_sq (show (0 : ℝ) ≤
            29 / 5 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num),
         by rw [← Real.sqrt_sq (show (0 : ℝ) ≤
             6 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num)⟩
      have h1 : 5 ≤ (7 / 2) / st ∧ (7 / 2) / st ≤ 6 := by
        dsimp [st]; constructor
        · rw [le_div_iff₀ (by linarith)]; linarith
        · rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : 1 ≤ (5 / 3) / sa ∧ (5 / 3) / sa ≤ 2 := by
        dsimp [sa]; constructor
        · rw [le_div_iff₀ (by linarith)]; linarith
        · rw [div_le_iff₀ (by linarith)]; linarith
      dsimp [K0]; constructor <;> linarith
    have hsumF : ∑ p : VX × Bool, F p = K0 * ∑ x : VX, V x k := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; dsimp only [F, prevBlk]
      have hflip : ∑ x : VX, V (x.1, !x.2) k = ∑ x : VX, V x k := by
        rw [hsum_VX, hsum_VX]
        exact Finset.sum_congr rfl fun i _ => add_comm _ _
      have hpre : ∀ c : Bool,
          ∑ x : VX, V ((match x.2 with | false => x.1 - 1 | true => x.1 - 3), c) k =
            2 * ∑ i : Fin 11, V (i, c) k := fun c => by
        rw [hsum_VX, Finset.sum_add_distrib]
        have s1 : ∑ i : Fin 11, V (i - 1, c) k = ∑ i : Fin 11, V (i, c) k := by
          simpa [sub_eq_add_neg] using hsum_shift (-1) (fun i => V (i, c) k)
        have s3 : ∑ i : Fin 11, V (i - 3, c) k = ∑ i : Fin 11, V (i, c) k := by
          simpa [sub_eq_add_neg] using hsum_shift (-3) (fun i => V (i, c) k)
        simp only [s1, s3]; ring
      have hst_ne : st ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
      have hsa_ne : sa ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
      trans ((2 * ∑ x : VX, V (x.1, !x.2) k + (3 / 2) * ∑ x : VX, V x k) / st +
        ((∑ x : VX, V ((match x.2 with | false => x.1 - 1 | true => x.1 - 3), false) k) +
         (∑ x : VX, V ((match x.2 with | false => x.1 - 1 | true => x.1 - 3), true) k) -
         (1 / 3) * ∑ x : VX, V x k) / sa)
      · simp only [add_div, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.mul_sum]
        ring
      rw [hflip, hpre false, hpre true]
      have htot : 2 * ∑ i : Fin 11, V (i, false) k + 2 * ∑ i : Fin 11, V (i, true) k =
          2 * ∑ x : VX, V x k := by
        rw [hsum_VX, Finset.sum_add_distrib (f := fun i => V (i, false) k)]; ring
      rw [htot]; dsimp [K0]; field_simp [hst_ne, hsa_ne]; ring
    set cw : ℝ := 1 / (3 * K0)
    have hcw_lo : 1 / 24 ≤ cw := by
      dsimp [cw]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hcw_hi : cw ≤ 1 / 18 := by
      dsimp [cw]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hfarkas : (∑ i : Fin 11, (E i + η)) + cw * (∑ p : VX × Bool, (F p + η)) =
        (11 + 44 * cw) * η := by
      have h0 : (∑ i : Fin 11, E i) + cw * (∑ p : VX × Bool, F p) = 0 := by
        rw [hsumE, hsumF]; dsimp [cw]; field_simp [(show 0 < K0 by linarith).ne']; ring
      have hc1 : (Finset.univ : Finset (Fin 11)).card = 11 := by simp
      have hc2 : (Finset.univ : Finset (VX × Bool)).card = 44 := by simp
      simp only [Finset.sum_add_distrib, Finset.sum_const, hc1, hc2, nsmul_eq_mul]
      linear_combination h0
    have hW : (11 + 44 * cw) * η ≤ 14 * η := by nlinarith
    have hE_abs : ∀ i : Fin 11, |E i| ≤ 14 * η := fun i => by
      have h1 : E i + η ≤ ∑ j : Fin 11, (E j + η) :=
        Finset.single_le_sum (f := fun j => E j + η)
          (fun j _ => by linarith [hE_ge j]) (Finset.mem_univ i)
      have h2 : 0 ≤ cw * ∑ p : VX × Bool, (F p + η) :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => by linarith [hF_ge p])
      rw [abs_le]; constructor <;> linarith [hE_ge i]
    have hF_abs : ∀ p : VX × Bool, |F p| ≤ 336 * η := fun p => by
      have h1 : F p + η ≤ ∑ q : VX × Bool, (F q + η) :=
        Finset.single_le_sum (f := fun q => F q + η)
          (fun q _ => by linarith [hF_ge q]) (Finset.mem_univ p)
      have h2 : 0 ≤ ∑ j : Fin 11, (E j + η) :=
        Finset.sum_nonneg fun j _ => by linarith [hE_ge j]
      have h3 : cw * (F p + η) ≤ 14 * η := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ cw by linarith)
        linarith
      have h4 : (1 / 24) * (F p + η) ≤ 14 * η :=
        (mul_le_mul_of_nonneg_right hcw_lo (by linarith [hF_ge p])).trans h3
      rw [abs_le]; constructor <;> linarith [hF_ge p]
    have hpair_diff : ∀ i : Fin 11, |V (i, false) k - V (i, true) k| ≤ 672 * η := fun i => by
      have hsub : F ((i + 1, false), false) - F ((i + 1, false), true) =
          (V (i, false) k - V (i, true) k) / sa := by
        dsimp only [F, prevBlk]; rw [add_sub_cancel_right]; ring
      have hdiff : |(V (i, false) k - V (i, true) k) / sa| ≤ 672 * η := by
        rw [← hsub]
        have := abs_le.mp (hF_abs ((i + 1, false), false))
        have := abs_le.mp (hF_abs ((i + 1, false), true))
        rw [abs_le]; constructor <;> linarith
      have hsa_pos : 0 < sa := by dsimp [sa]; positivity
      have hsa_le1 : sa ≤ 1 := by
        dsimp [sa]
        have : Real.sqrt 35 ≤ 6 := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 6 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      rw [abs_div, abs_of_pos hsa_pos, div_le_iff₀ hsa_pos] at hdiff
      exact hdiff.trans (mul_le_of_le_one_right (by linarith) hsa_le1)
    -- 3/4-contraction on T i := V (i, false) k
    let ST : Finset ℝ := Finset.univ.image fun i : Fin 11 => |V (i, false) k|
    have hST_ne : ST.Nonempty := ⟨|V (0, false) k|, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    set MT := ST.max' hST_ne
    have hT_le : ∀ i : Fin 11, |V (i, false) k| ≤ MT := fun i =>
      Finset.le_max' ST _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨im, _, him⟩ := Finset.mem_image.mp (Finset.max'_mem ST hST_ne)
    have hMT_step : (8 / 3) * MT ≤ 2 * MT + 1600 * η := by
      have he := hE_abs im
      have hid : (8 / 3) * V (im, false) k =
          V (im + 1, false) k + V (im + 3, false) k +
          (V (im + 3, true) k - V (im + 3, false) k) +
          (4 / 3) * (V (im, false) k - V (im, true) k) - E im := by
        dsimp [E, apx]; ring
      have h1 := abs_le.mp (hT_le (im + 1))
      have h2 := abs_le.mp (hT_le (im + 3))
      have h3 := abs_le.mp (hpair_diff (im + 3))
      have h4 := abs_le.mp (hpair_diff im)
      have h5 := abs_le.mp he
      have habs : |(8 / 3) * V (im, false) k| ≤ 2 * MT + 1600 * η := by
        rw [hid, abs_le]; constructor <;> linarith
      rw [abs_mul, show |(8 / 3 : ℝ)| = 8 / 3 by norm_num, him] at habs
      exact habs
    have hMT_bd : MT ≤ 2400 * η := by linarith
    rintro ⟨i, false | true⟩
    · exact (hT_le i).trans (by linarith)
    · have := abs_le.mp (hT_le i); have := abs_le.mp (hpair_diff i)
      rw [abs_le]; constructor <;> linarith
  -- Invert V(x, k) = u(x, k-1) + u(x, k) + u(x, k+1) on Fin 5:
  -- 3 u(x, k) = -V(x, k) + 2 V(x, k+1) - V(x, k+2) - V(x, k+3) + 2 V(x, k+4)
  obtain ⟨⟨xm, km⟩, _, hxm⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
  have hinv5 : 3 * u xm km =
      -V xm km + 2 * V xm (km + 1) - V xm (km + 2) - V xm (km + 3) + 2 * V xm (km + 4) := by
    dsimp [V]
    have e1 : km + 1 - 1 = km := by abel
    have e2 : km + 1 + 1 = km + 2 := by abel
    have e3 : km + 2 - 1 = km + 1 := by abel
    have e4 : km + 2 + 1 = km + 3 := by abel
    have e5 : km + 3 - 1 = km + 2 := by abel
    have e6 : km + 3 + 1 = km + 4 := by abel
    have e7 : km + 4 - 1 = km + 3 := by abel
    have e8 : km + 4 + 1 = km := by fin_cases km <;> rfl
    have e9 : km - 1 = km + 4 := by fin_cases km <;> rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; ring
  have h3MU : 3 * MU ≤ 7 * (3200 * η) := by
    have : |3 * u xm km| ≤ 7 * (3200 * η) := by
      rw [hinv5]
      have := abs_le.mp (hV_bound km xm); have := abs_le.mp (hV_bound (km + 1) xm)
      have := abs_le.mp (hV_bound (km + 2) xm); have := abs_le.mp (hV_bound (km + 3) xm)
      have := abs_le.mp (hV_bound (km + 4) xm)
      rw [abs_le]; constructor <;> linarith
    rwa [abs_mul, show |(3 : ℝ)| = 3 by norm_num, hxm] at this
  have hMU_zero : MU = 0 := by
    dsimp [η] at h3MU; unfold eps0 at h3MU; linarith
  intro x k
  have h0 : u x k = 0 := abs_eq_zero.mp (le_antisymm ((hu_bd x k).trans_eq hMU_zero) (abs_nonneg _))
  dsimp [u] at h0; linarith

theorem not_main : ¬ (type_of% @OMA.S_mo_229639.main) := by
  intro hmain
  obtain ⟨Z, hpert, hXL⟩ :=
    hmain VX VY complexX complexY valid_X valid_Y connected_X connected_Y
      extraLarge_X extraLarge_Y eps0 eps0_pos
  have hzero := join_cos_all_zero hpert hXL
  let σ : Finset VXY := {Sum.inl (0, false), Sum.inl (0, true), Sum.inr 0}
  obtain ⟨hσZ, w₀, w₁, ym, yp, hw₀, hw₁, hym, hyp, hbip⟩ := edge_link_bipSusp hpert 0 0
  have h4 := bipartite_susp_four_cycle_gt_two_pi hbip (hXL.2 σ hσZ)
    (Finset.mem_singleton_self w₀) (Finset.mem_singleton_self w₁)
  have hZ := hpert.1
  set ct := Real.cos (Z.len (Sum.inl (0, false)) (Sum.inl (0, true)))
  have hdet_ne : 1 - ct ^ 2 - 0 ^ 2 - 0 ^ 2 + 2 * ct * 0 * 0 ≠ 0 := by
    have hf : ({(Sum.inl (0, false) : VXY), Sum.inl (0, true)} : Finset VXY) ∈
        (sphericalJoin complexX complexY).faces := by
      have : ({(Sum.inl (0, false) : VXY), Sum.inl (0, true)} : Finset VXY) =
          ({(0, false), (0, true)} : Finset VX).image Sum.inl ∪ (∅ : Finset VY).image Sum.inr := by
        ext q; simp
      rw [this]; exact mk_join_face
        (Or.inr ⟨by simp, 0, false, fun z hz => by simp [triFace] at hz ⊢; tauto⟩)
        (Or.inl rfl) (Or.inl ⟨(0, false), by simp⟩)
    have hc := (Real.abs_cos_sub_cos_le (Z.len (Sum.inl (0, false)) (Sum.inl (0, true)))
      ((sphericalJoin complexX complexY).len (Sum.inl (0, false)) (Sum.inl (0, true)))).trans
      (hpert.2.2 _ _ (by simp) hf).le
    simp only [sphericalJoin, complexX, show ((0, false) : VX) ≠ (0, true) by simp, ↓reduceIte,
      cos_thetaX] at hc
    have := abs_le.mp hc; unfold eps0 at *; intro h0; nlinarith
  have hright : ∀ (w y : LinkVert Z σ) (s : Bool) (yv : VY),
      w.1 = Sum.inl (apx 0 s) → y.1 = Sum.inr yv →
      cellDist (linkComplex Z σ) (vtxPt w) (vtxPt y) = Real.pi / 2 := by
    intro w y s yv hw hy
    have hwy : w ≠ y := fun h => by
      have := congr_arg Subtype.val h; rw [hw, hy] at this; cases this
    have hli : linkInner Z σ (Sum.inl (apx 0 s)) (Sum.inr yv) = 0 := by
      have h := linkInner_triple (K := Z)
        (a₀ := Sum.inl (0, false)) (a₁ := Sum.inl (0, true)) (a₂ := Sum.inr 0)
        (by simp) (by simp) (by simp) (hZ.2.2.2.2.2.2.2 σ hσZ) hZ.2.2.2.2.1 hZ.2.2.2.2.2.1
        (Sum.inl (apx 0 s)) (Sum.inr yv)
        (by simpa [hzero (0, false) 0, hzero (0, true) 0, ct] using hdet_ne)
      simp only [hzero, hZ.2.2.2.2.1 (Sum.inr yv) (Sum.inl _), neg_zero, mul_zero,
        add_zero, zero_add, zero_mul, sub_zero, zero_div] at h
      exact h
    rw [cellDist_eq_arccos, gramForm_vtxPt]; dsimp [linkComplex]
    rw [if_neg hwy, hw, hy, hli, zero_div, Real.cos_arccos (by norm_num) (by norm_num),
      Real.arccos_zero]
  rw [hright w₀ ym false (0 - 1) hw₀ hym, hright w₀ yp false (0 + 1) hw₀ hyp,
    hright w₁ ym true (0 - 1) hw₁ hym, hright w₁ yp true (0 + 1) hw₁ hyp] at h4
  linarith

end OMA.Mo229639Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229639.main) :=
  OMA.Mo229639Proof.not_main
