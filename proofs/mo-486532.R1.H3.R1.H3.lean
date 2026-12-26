import OMAReductions.R_mo_486532_R1_H3_R1
import Mathlib

-- Credit: @longvvy

open OMA.S_mo_486532
open Set Filter Topology
noncomputable section
namespace StarPlane

/-!
The plane is equipped with a decreasing sequence of gauges. At each finite
stage, every vector of sup norm at least one can be completed to a basis of
covolume 100 whose off-line lattice points are strictly outside the body.
A small shortening of the first vector then gives a single exceptional pair.
We retain these witnesses in compact sets of bases (records).

For a subcritical basis (u,v), use the four vectors u,v,u+v,u-v after an
integral change of basis into a thin cone. A nonzero derivation d of the
reals supplies a sign on lines via Q(x) = det(x,d(x)). We arrange that
protected rays in the first two sets have positive sign, those in the
last two have negative sign. The parallelogram identity leaves a free
ray on which the body can be extended. The sign is only used to separate
compact sets. Every actual change to a gauge is continuous.

The compact selection argument is in lock, two_signs and choose_signs.
The stage construction is in chart_step and advance_round. The passage
to the limit, including the compactness argument for the exceptional
pairs, is in finish.
-/

abbrev V := Fin 2 → ℝ
abbrev Z := Fin 2 → ℤ
abbrev L := V × V

def area (x y : V) := x 0 * y 1 - x 1 * y 0

lemma cont_area : Continuous (fun x : V × V => area x.1 x.2) := by
  unfold area
  fun_prop

def node (a : L) (z : Z) := (z 0 : ℝ) • a.1 + (z 1 : ℝ) • a.2

lemma cont_node (z : Z) : Continuous (fun a : L => node a z) := by
  unfold node
  fun_prop

def vol (a : L) := |area a.1 a.2|

lemma cont_vol : Continuous vol := cont_area.abs

def color (d : Derivation ℚ ℝ ℝ) (v : V) := area v (d ∘ v)

lemma color_scale (d : Derivation ℚ ℝ ℝ) (v : V) (t : ℝ) :
    color d (t • v) = t^2 * color d v := by
  simp only [color, area, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

lemma color_quad (d : Derivation ℚ ℝ ℝ) (x y : V) :
    color d (x+y) + color d (x-y) = 2 * (color d x + color d y) := by
  simp only [color, area, Function.comp_apply, Pi.add_apply, Pi.sub_apply, map_add, map_sub]
  ring


section FieldPart
open Algebra Polynomial TrivSqZeroExt

lemma smooth_field (K : Type) [Field K] [CharZero K] [Algebra K ℝ] :
    Algebra.FormallySmooth K ℝ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℝ
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

lemma smooth_poly (x : ℝ) (hx : Transcendental ℚ x) :
    letI := (aeval (R := ℚ) x).toRingHom.toAlgebra
    Algebra.FormallySmooth ℚ[X] ℝ := by
  let := (aeval (R := ℚ) x).toRingHom.toAlgebra
  let K := FractionRing ℚ[X]
  have inj : Function.Injective (algebraMap ℚ[X] ℝ) := transcendental_iff_injective.mp hx
  let f : K →+* ℝ := IsFractionRing.lift (K := K) inj
  let := f.toAlgebra
  have : IsScalarTower ℚ[X] K ℝ := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap (K := K) inj p).symm
  have := smooth_field K
  have : FormallySmooth ℚ[X] K := .of_isLocalization (nonZeroDivisors ℚ[X])
  exact .comp _ K _


abbrev DualR := TrivSqZeroExt ℝ ℝ

lemma build_deriv (f : ℝ →+* DualR) (hf : ∀ r, (f r).fst = r)
    (x : ℝ) (hx : (f x).snd = 1) : ∃ d : Derivation ℚ ℝ ℝ, d x = 1 := by
  let F : ℝ →ₐ[ℚ] DualR :=
    { f with
      commutes' := fun r => DFunLike.congr_fun
        (Subsingleton.elim (f.comp (algebraMap ℚ ℝ)) (algebraMap ℚ DualR)) r }
  let D := ((sndHom ℝ ℝ).restrictScalars ℚ).comp F.toLinearMap
  refine ⟨⟨D, ?_, ?_⟩, hx⟩
  · change (f 1).snd = 0
    rw [map_one]; rfl
  · intro a b
    change (f (a*b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, snd_mul, hf, hf]
    change a * (f b).snd + (f a).snd * b = _
    ring

lemma real_deriv : ∃ (d : Derivation ℚ ℝ ℝ) (x : ℝ), d x = 1 := by
  let x := liouvilleNumber 2
  have hx : Transcendental ℚ x :=
    fun h => transcendental_liouvilleNumber (m := 2) le_rfl
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  let t : DualR := (x, 1)
  let := (aeval (R := ℚ) x).toRingHom.toAlgebra
  let := (aeval (R := ℚ) t).toRingHom.toAlgebra
  have : FormallySmooth ℚ[X] ℝ := smooth_poly x hx
  have heq : (fstHom ℚ ℝ ℝ).comp (aeval t) = aeval x := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  let g : DualR →ₐ[ℚ[X]] ℝ :=
    { (fstHom ℚ ℝ ℝ).toRingHom with commutes' := fun p => AlgHom.congr_fun heq p }
  have hg : Function.Surjective g := fun a => ⟨(a, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq ℝ ℝ⟩
  let f := FormallySmooth.liftOfSurjective (AlgHom.id ℚ[X] ℝ) g hg hn
  have hfx : f x = t := by
    have h : f (aeval x (X : ℚ[X])) = aeval t X := f.commutes X
    simpa using h
  obtain ⟨d, hd⟩ := build_deriv f.toRingHom
    (FormallySmooth.liftOfSurjective_apply (AlgHom.id ℚ[X] ℝ) g hg hn)
    x (by change (f x).snd = 1; rw [hfx]; rfl)
  exact ⟨d, x, hd⟩
end FieldPart


lemma dense_D (d : Derivation ℚ ℝ ℝ) (x : ℝ) (h : d x = 1) (a b : ℝ)
    {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 (a,b)) : ∃ t, (t, d t) ∈ s := by
  have hc : Continuous (fun u : ℝ × ℝ => (u.1 + u.2*x, u.2)) := by fun_prop
  have hh : (fun u : ℝ × ℝ => (u.1 + u.2*x, u.2)) ⁻¹' s ∈ 𝓝 (a-b*x,b) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hs)
  rw [nhds_prod_eq] at hh
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hh
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_interior (s := u))
    ⟨_, mem_interior_iff_mem_nhds.mpr hu⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_interior (s := v))
    ⟨_, mem_interior_iff_mem_nhds.mpr hv⟩
  refine ⟨(r : ℝ) + (q : ℝ)*x, ?_⟩
  have dr (z : ℚ) : d (z : ℝ) = 0 := by
    simpa using d.map_algebraMap z
  rw [map_add, dr, zero_add, Derivation.leibniz, dr, h, smul_zero, add_zero,
    smul_eq_mul, mul_one]
  exact huv (show ((r : ℝ), (q : ℝ)) ∈ u ×ˢ v from
    ⟨interior_subset hr, interior_subset hq⟩)

def shear (a : L) (t : ℝ) : L := (a.1, a.2 + t • a.1)

lemma vol_shear (a : L) (t : ℝ) : vol (shear a t) = vol a := by
  simp only [vol, shear, area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; ring

lemma shear_color (d : Derivation ℚ ℝ ℝ) (a : L) (z : Z) (t : ℝ) :
    color d (node (shear a t) z) =
      area (node (shear a t) z) (d ∘ node a z + (z 1 : ℝ) • t • (d ∘ a.1))
      - d t * (z 1 : ℝ)^2 * area a.1 a.2 := by
  have hn : node (shear a t) z = node a z + (z 1 : ℝ) • t • a.1 := by
    simp [node, shear, smul_add, add_assoc]
  have dz : d (z 1 : ℝ) = 0 := by simp
  rw [hn]
  simp only [color, area, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, Derivation.leibniz, dz]
  unfold node
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma shear_finite (d : Derivation ℚ ℝ ℝ) (x : ℝ) (hd : d x = 1)
    (a : L) (ha : 0 < vol a) (s : Finset Z) (hz : ∀ z ∈ s, z 1 ≠ 0)
    (e : ℝ) (he : e ≠ 0) (U : Set L) (hu : U ∈ 𝓝 a) :
    ∃ b ∈ U, b.1 = a.1 ∧ vol b = vol a ∧
      ∀ z ∈ s, 0 < e * color d (node b z) := by
  have hn : area a.1 a.2 ≠ 0 := abs_pos.mp ha
  have hb : ∀ᶠ m : ℝ in atTop, ∀ z ∈ s,
      0 < e * (color d (node a z) - (-m * e * area a.1 a.2) * (z 1 : ℝ)^2 * area a.1 a.2) := by
    refine (eventually_all_finset s).mpr ?_
    intro z h
    have h1 : (z 1 : ℝ) ≠ 0 := by exact_mod_cast hz z h
    have h2 : 0 < e^2 * (z 1 : ℝ)^2 * (area a.1 a.2)^2 := by positivity
    filter_upwards [eventually_gt_atTop (-e * color d (node a z) /
      (e^2 * (z 1 : ℝ)^2 * (area a.1 a.2)^2))] with m hm
    linarith [(div_lt_iff₀ h2).mp hm]
  obtain ⟨m, hm⟩ := hb.exists
  let B := -m * e * area a.1 a.2
  let f (z : Z) (r : ℝ × ℝ) := e *
    (area (node (shear a r.1) z) (d ∘ node a z + (z 1 : ℝ) • r.1 • (d ∘ a.1))
      - r.2 * (z 1 : ℝ)^2 * area a.1 a.2)
  have h0 : shear a 0 = a := by simp [shear]
  have good : ∀ᶠ r : ℝ × ℝ in 𝓝 (0,B), shear a r.1 ∈ U ∧ ∀ z ∈ s, 0 < f z r := by
    refine Eventually.and ?_ ((eventually_all_finset s).mpr ?_)
    · have hc : Continuous (fun r : ℝ × ℝ => shear a r.1) := by unfold shear; fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa only [h0] using hu)
    · intro z h
      have hc : Continuous (f z) := by
        unfold f area node shear
        fun_prop
      apply hc.continuousAt.eventually (lt_mem_nhds ?_)
      simpa only [f, B, h0, zero_smul, smul_zero, add_zero, color] using hm z h
  obtain ⟨t, ht, hf⟩ := dense_D d x hd 0 B good
  refine ⟨_, ht, rfl, vol_shear a t, fun z h => ?_⟩
  rw [shear_color]
  exact hf z h


lemma abs_area (x y : V) : |area x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h (i : Fin 2) (x : V) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  unfold area
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul (h 0 x) (h 1 y) (abs_nonneg _) (norm_nonneg _),
    mul_le_mul (h 1 x) (h 0 y) (abs_nonneg _) (norm_nonneg _)]

lemma area_flip (x y : V) : area x y = -area y x := by unfold area; ring

lemma area_scale (x y : V) (t : ℝ) : area (t • x) y = t * area x y := by
  simp only [area, Pi.smul_apply, smul_eq_mul]; ring

lemma area_node (a : L) (z w : Z) :
    area (node a z) (node a w) = ((z 0 * w 1 - z 1 * w 0 : ℤ) : ℝ) * area a.1 a.2 := by
  simp only [area, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
  ring

lemma area_lower (a : L) (z w : Z) (h : area (node a z) (node a w) ≠ 0) :
    vol a ≤ |area (node a z) (node a w)| := by
  rw [area_node] at h ⊢
  rw [abs_mul]
  have hn := left_ne_zero_of_mul h
  have hi : (1 : ℝ) ≤ |((z 0 * w 1 - z 1 * w 0 : ℤ) : ℝ)| := by
    have hi : (z 0 * w 1 - z 1 * w 0 : ℤ) ≠ 0 := by exact_mod_cast hn
    have hp := abs_pos.mpr hi
    exact_mod_cast show 1 ≤ |z 0 * w 1 - z 1 * w 0| by omega
  exact le_mul_of_one_le_left (abs_nonneg _) hi

lemma coord_est (a : L) (z : Z) (i : Fin 2) :
    |(z i : ℝ)| * vol a ≤ 2 * ‖node a z‖ * ‖a‖ := by
  have h0 : area (node a z) a.2 = (z 0 : ℝ) * area a.1 a.2 := by
    simp only [area, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : area (node a z) a.1 = -(z 1 : ℝ) * area a.1 a.2 := by
    simp only [area, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold vol
  fin_cases i
  · change |(z 0 : ℝ)| * _ ≤ _
    rw [← abs_mul, ← h0]
    exact (abs_area _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le a) (by positivity))
  · change |(z 1 : ℝ)| * _ ≤ _
    rw [← abs_neg (z 1 : ℝ), ← abs_mul, ← h1]
    exact (abs_area _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le a) (by positivity))

lemma bounded_nodes (a : L) (ha : 0 < vol a) (R : ℝ) :
    ∃ s : Set Z, s.Finite ∧ ∀ᶠ b in 𝓝 a, ∀ z, ‖node b z‖ ≤ R → z ∈ s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R * ‖a‖ / vol a)
  refine ⟨Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)), finite_Icc .., ?_⟩
  have h := (div_lt_iff₀ ha).mp hN
  filter_upwards [cont_vol.continuousAt.eventually (lt_mem_nhds ha),
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.mul cont_vol)).mem_nhds h]
    with b hb hh
  intro z hz
  have hi (i) : |z i| ≤ (N : ℤ) := by
    have : |(z i : ℝ)| * vol b < (N : ℝ) * vol b :=
      lt_of_le_of_lt ((coord_est b z i).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 * ‖node b z‖ ≤ 2 * R) (norm_nonneg b))) hh
    exact_mod_cast (lt_of_mul_lt_mul_right this hb.le).le
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩


def regular (g : StarBody 2) := ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ g.gauge v

def safe (g : StarBody 2) (a : L) := ∀ z : Z, z 1 ≠ 0 → 1 < g.gauge (node a z)

lemma safe_nhds {g : StarBody 2} (hg : regular g) {a : L}
    (ha : 0 < vol a) (hs : safe g a) : ∀ᶠ b in 𝓝 a, safe g b := by
  obtain ⟨c,hc,h⟩ := hg
  obtain ⟨s, hsf, hb⟩ := bounded_nodes a ha (1/c)
  have hh : ∀ᶠ b in 𝓝 a, ∀ z ∈ s, z 1 ≠ 0 → 1 < g.gauge (node b z) := by
    refine hsf.eventually_all.mpr ?_
    intro z _
    by_cases hz : z 1 = 0
    · simp [hz]
    · filter_upwards [(g.continuous.comp (cont_node z)).continuousAt.eventually
        (lt_mem_nhds (hs z hz))] with b h using fun _ => h
  filter_upwards [hh, hb] with b h1 h2
  intro z hz
  by_contra! nh
  have h3 : ‖node b z‖ ≤ 1/c := (le_div_iff₀ hc).mpr (by linarith [h (node b z)])
  exact (h1 z (h2 z h3) hz).not_ge nh


def mat (a : L) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.1 0, a.2 0; a.1 1, a.2 1]

lemma mat_det (a : L) : (mat a).det = area a.1 a.2 := by
  simp [mat, Matrix.det_fin_two, area, mul_comm]

lemma mat_node (a : L) (z : Z) :
    (mat a).mulVec (fun i => (z i : ℝ)) = node a z := by
  funext i
  fin_cases i <;> simp [node, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat, mul_comm]

lemma col_eq (a : L) (i : Fin 2) : mat a i 0 = a.1 i := by fin_cases i <;> rfl

def bites (g : StarBody 2) (a : L) :=
  ∀ z : Z, z ≠ 0 → z ≠ Pi.single 0 (1 : ℤ) →
    z ≠ Pi.single 0 (-1 : ℤ) → 1 ≤ g.gauge (node a z)

lemma single_line (z : Z) (hz : z 1 = 0) : z = Pi.single 0 (z 0) := by
  funext i
  fin_cases i <;> simp [hz]

lemma bites_of_safe {g : StarBody 2} {a : L}
    (h : safe g a) (hp : 1/2 < g.gauge a.1) : bites g a := by
  intro z hz h1 h2
  by_cases hy : z 1 = 0
  · have z0 : z 0 ≠ 0 := fun h0 => hz (by rw [single_line z hy, h0]; simp)
    have z1 : z 0 ≠ 1 := fun h0 => h1 (by rw [single_line z hy, h0])
    have z2 : z 0 ≠ -1 := fun h0 => h2 (by rw [single_line z hy, h0])
    have h3 : (2:ℝ) ≤ |(z 0:ℝ)| := by exact_mod_cast show 2 ≤ |z 0| by rw [abs_eq_max_neg]; omega
    simp only [node, hy, Int.cast_zero, zero_smul, add_zero, g.homogeneous]
    nlinarith
  · exact (h z hy).le

lemma admissible_from_bite {g : StarBody 2} {a : L} (ha : 0 < vol a)
    (hs : bites g a) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧
      ∀ z : Z, z ≠ 0 → 1 ≤ g.gauge (A.mulVec (fun i => (z i : ℝ))) := by
  refine ⟨mat ((2:ℝ) • a), ?_, ?_⟩
  · have hh : area a.1 a.2 ≠ 0 := abs_pos.mp ha
    rw [mat_det]
    convert mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hh using 1
    simp [area]; ring
  · intro z hz
    let w : Z := (2:ℤ) • z
    have hw : w ≠ 0 := smul_ne_zero (by decide) hz
    have h1 : w ≠ Pi.single 0 (1 : ℤ) := by
      intro h
      have hh := congrFun h 0
      simp [w] at hh
      omega
    have h2 : w ≠ Pi.single 0 (-1 : ℤ) := by
      intro h
      have hh := congrFun h 0
      simp [w] at hh
      omega
    rw [mat_node, show node ((2:ℝ) • a) z = node a w by
      simp [node, w, smul_smul, mul_comm]]
    exact hs w hw h1 h2


def axis : V := ![1,0]
def topV : V := ![0,1]

def Hit (g : StarBody 2) (b : L) :=
  ∃ z : Z, z ≠ 0 ∧ g.gauge (node b z) < 1

def Box (n : ℕ) := {b : L | ‖b‖ ≤ (n:ℝ) ∧ 1 ≤ (n:ℝ) * vol b ∧
    1 ≤ (n:ℝ) * (100 - vol b)}

lemma box_compact (n : ℕ) : IsCompact (Box n) := by
  have hc : IsClosed (Box n) :=
    (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_const.mul cont_vol)).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub cont_vol))))
  exact (isCompact_closedBall (0:L) n).of_isClosed_subset hc
    (fun b hb => by simpa [Metric.mem_closedBall] using hb.1)

lemma box_exhaust (b : L) (h : 0 < vol b) (h' : vol b < 100) :
    ∃ n, b ∈ Box n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖b‖ (max (1 / vol b) (1 / (100 - vol b))))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ h, div_lt_iff₀ (sub_pos.mpr h')] at hn
  exact ⟨n, hn.1.le, hn.2.1.le, hn.2.2.le⟩

structure Record where
  pool : Set L
  compact : IsCompact pool
  bounds : ∀ a ∈ pool, 99 < vol a ∧ vol a < 100

def Record.live (r : Record) (g : StarBody 2) := ∃ a ∈ r.pool, bites g a
def Record.near (r : Record) (p : V) (δ : ℝ) := ∀ a ∈ r.pool, ‖a.1 - p‖ < δ

def Falls (g : ℕ → StarBody 2) := ∀ n v, (g (n+1)).gauge v ≤ (g n).gauge v
def low (g : ℕ → StarBody 2) (v : V) := ⨅ n, (g n).gauge v

lemma low_le (g : ℕ → StarBody 2) (v : V) (n : ℕ) : low g v ≤ (g n).gauge v :=
  ciInf_le ⟨0, by rintro _ ⟨i,rfl⟩; exact (g i).nonnegative v⟩ n

lemma low_ge (g : ℕ → StarBody 2) (v : V) {x : ℝ} (hx : ∀ n, x ≤ (g n).gauge v) :
    x ≤ low g v := le_ciInf hx

lemma live_limit (g : ℕ → StarBody 2) (hf : Falls g)
    (G : StarBody 2) (hg : G.gauge = low g) (r : Record)
    (hr : ∀ᶠ n in atTop, r.live (g n)) : r.live G := by
  let s (n : ℕ) := r.pool ∩ {a | bites (g n) a}
  have hc (n : ℕ) : IsCompact (s n) := by
    refine r.compact.inter_right ?_
    simp only [bites, Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const ((g n).continuous.comp (cont_node _))
  have hmono : Antitone s := by
    refine antitone_nat_of_succ_le ?_
    intro i a ha
    exact ⟨ha.1, fun z hz u v => (ha.2 z hz u v).trans (hf i _)⟩
  have hn (i) : (s i).Nonempty := by
    obtain ⟨j,hj,a,ha,h⟩ := ((eventually_ge_atTop i).and hr).exists
    exact ⟨a,hmono hj ⟨ha,h⟩⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun i => hmono (Nat.le_succ i)) hn (hc 0) (fun i => (hc i).isClosed)
  rw [mem_iInter] at ha
  refine ⟨a, (ha 0).1, fun z hz u v => ?_⟩
  rw [hg]
  exact low_ge _ _ fun n => (ha n).2 z hz u v


lemma target_of_limit (g : ℕ → StarBody 2) (hf : Falls g)
    (G : StarBody 2) (hg : G.gauge = low g)
    (hx : G.gauge axis = 0) (hy : G.gauge topV = 1)
    (hB : ∀ n, ∀ b ∈ Box n, Hit (g n) b)
    (hR : ∀ p, G.gauge p = 1 → ∀ δ : ℝ, 0 < δ →
      ∃ r : Record, r.near p δ ∧ ∀ᶠ n in atTop, r.live (g n)) :
    OMA.R_mo_486532_R1_H3_R1.H3 := by
  have bite (p) (hp : G.gauge p = 1) (δ : ℝ) (hd : 0 < δ) :
      ∃ a, 0 < vol a ∧ vol a < 100 ∧ ‖a.1-p‖ < δ ∧ bites G a := by
    obtain ⟨r,hn,hr⟩ := hR p hp δ hd
    obtain ⟨a,ha,hs⟩ := live_limit g hf G hg r hr
    exact ⟨a, lt_trans (by norm_num) (r.bounds a ha).1, (r.bounds a ha).2, hn a ha, hs⟩
  obtain ⟨a,ha,_,_,hs⟩ := bite topV hy 1 one_pos
  refine ⟨2, by decide, G, 100, by norm_num, admissible_from_bite ha hs, ?_,
    ⟨axis, ?_, hx⟩, ?_⟩
  · intro B hdet hb
    let b : L := (fun i => B i 0, fun i => B i 1)
    have hm : mat b = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hv : vol b = |B.det| := by rw [vol, ← mat_det, hm]
    obtain ⟨n,hn⟩ := box_exhaust b (hv.symm ▸ abs_pos.mpr hdet) (hv.trans_lt hb)
    obtain ⟨z,hz,ht⟩ := hB n b hn
    refine ⟨z,hz,?_⟩
    rw [← hm, mat_node, hg]
    exact (low_le g _ n).trans_lt ht
  · intro h
    have h0 := congrFun h 0
    simp [axis] at h0
  · intro p hp δ hδ
    obtain ⟨b,hb,hc,hp',ho⟩ := bite p hp δ hδ
    refine ⟨mat b, ?_, ?_, ?_, ?_⟩
    · rw [mat_det]; exact abs_pos.mp hb
    · rw [mat_det]; exact hc
    · intro i
      change |mat b i 0 - _| < _
      rw [col_eq]
      exact lt_of_le_of_lt (norm_le_pi_norm (b.1-p) i) hp'
    · intro z hz h1 h2
      rw [mat_node]
      exact ho z hz h1 h2


def tol (n : ℕ) := 1 / ((n:ℝ) + 1)

lemma tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

lemma tol_lim : Tendsto tol atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

def Tight (g h : StarBody 2) (n : ℕ) :=
  ∀ x, h.gauge x ≤ g.gauge x ∧ (2 * tol n * ‖x‖ < g.gauge x → h.gauge x = g.gauge x)

lemma stabilize (g : ℕ → StarBody 2) (h : ∀ n, Tight (g n) (g (n+1)) n)
    (n : ℕ) (v : V) (hv : 2 * tol n * ‖v‖ < (g n).gauge v) :
    low g v = (g n).gauge v := by
  refine le_antisymm (low_le ..) (low_ge _ _ fun i => ?_)
  rcases le_total i n with hi | hi
  · exact (antitone_nat_of_succ_le (f := fun k => (g k).gauge v)
      (fun k => (h k v).1)) hi
  · induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have h' : 2 * tol i ≤ 2 * tol n := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold tol
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
      exact ih.trans ((h i v).2
        ((mul_le_mul_of_nonneg_right h' (norm_nonneg v)).trans_lt (hv.trans_le ih))).ge

lemma low_cont (g : ℕ → StarBody 2) (h : ∀ n, Tight (g n) (g (n+1)) n) :
    Continuous (low g) := by
  refine continuous_iff_continuousAt.mpr fun v => tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    by_cases hx' : x < 0
    · exact Eventually.of_forall fun w =>
        hx'.trans_le (low_ge _ _ fun n => (g n).nonnegative w)
    have hv : 0 < low g v := lt_of_le_of_lt (not_lt.mp hx') hx
    obtain ⟨n, hn⟩ := (((tol_lim.const_mul 2).mul_const ‖v‖).eventually
      (gt_mem_nhds (show 2 * 0 * ‖v‖ < low g v by simpa using hv))).exists
    have hv' : 2 * tol n * ‖v‖ < (g n).gauge v := hn.trans_le (low_le ..)
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_norm)
      (g n).continuous).mem_nhds hv',
      (g n).continuous.continuousAt.eventually (lt_mem_nhds (hx.trans_le (low_le g v n)))]
      with w hw hw'
    rw [stabilize g h n w hw]; exact hw'
  · intro x hx
    have : ∃ n, (g n).gauge v < x := by
      by_contra! hn
      exact hx.not_ge (low_ge _ _ hn)
    obtain ⟨n, hn⟩ := this
    filter_upwards [(g n).continuous.continuousAt.eventually (gt_mem_nhds hn)]
      with w hw using (low_le g w n).trans_lt hw

def limitBody (g : ℕ → StarBody 2) (h : ∀ n, Tight (g n) (g (n+1)) n) : StarBody 2 where
  gauge := low g
  continuous := low_cont g h
  nonnegative v := low_ge g v fun n => (g n).nonnegative v
  homogeneous t v := by
    refine le_antisymm ?_ (low_ge _ _ fun n => ?_)
    · by_cases ht : t = 0
      · subst t
        exact (low_le g ((0:ℝ) • v) 0).trans (by rw [(g 0).homogeneous]; simp)
      rw [← div_le_iff₀' (abs_pos.mpr ht)]
      apply low_ge
      intro n
      rw [div_le_iff₀' (abs_pos.mpr ht), ← (g n).homogeneous]
      exact low_le ..
    · rw [(g n).homogeneous]
      exact mul_le_mul_of_nonneg_left (low_le ..) (abs_nonneg _)


def Ready (g : StarBody 2) :=
  regular g ∧ (∀ v, g.gauge v ≤ ‖v‖) ∧ g.gauge topV = 1 ∧
  ∀ p : V, 1 ≤ ‖p‖ → ∃ q : V, vol (p,q) = 100 ∧ safe g (p,q)

def Active (g : StarBody 2) (r : Record) :=
  ∃ a ∈ interior r.pool, safe g a ∧ 1/2 < g.gauge a.1 ∧ 100 * (g.gauge a.1)^2 < vol a

lemma active_live {g : StarBody 2} {r : Record} (h : Active g r) : r.live g := by
  obtain ⟨a,ha,hh,hp,_⟩ := h
  exact ⟨a,interior_subset ha,bites_of_safe hh hp⟩

lemma make_record {g : StarBody 2} (h : Ready g) {p : V} (hp : g.gauge p = 1)
    {δ : ℝ} (hd : 0 < δ) : ∃ r : Record, Active g r ∧ r.near p δ := by
  obtain ⟨q,hq,hs⟩ := h.2.2.2 p (hp ▸ h.2.1 p)
  let F (t : ℝ) : L := (t • p, q)
  have hf : Continuous F := by unfold F; fun_prop
  have h1 : F 1 = (p,q) := by simp [F]
  have he : ∀ᶠ t : ℝ in 𝓝 1, 99/100 < t ∧ ‖(F t).1 - p‖ < δ ∧ safe g (F t) := by
    have hc : Continuous (fun t => ‖(F t).1 - p‖) := by fun_prop
    refine (lt_mem_nhds (by norm_num : (99:ℝ)/100 < 1) : ∀ᶠ t in 𝓝 (1:ℝ), 99/100 < t).and
      ((hc.continuousAt.eventually (gt_mem_nhds ?_)).and (hf.continuousAt.eventually ?_))
    · simpa [h1] using hd
    · rw [h1]; exact safe_nhds h.1 (by rw [hq]; norm_num) hs
  obtain ⟨t, ⟨ht, hc, hs'⟩,hlt⟩ :=
    ((he.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and self_mem_nhdsWithin).exists
  change t < 1 at hlt
  have ht' : 0 < t := by linarith
  have hv : vol (F t) = t * 100 := by
    change |area (t • p) q| = _
    rw [area_scale, abs_mul, abs_of_pos ht']
    exact congrArg (t * ·) hq
  have hg : g.gauge (F t).1 = t := by
    change g.gauge (t • p) = t
    rw [g.homogeneous, hp, mul_one, abs_of_pos ht']
  have hu : ∀ᶠ a in 𝓝 (F t), (99 < vol a ∧ vol a < 100) ∧ ‖a.1-p‖ < δ :=
    ((cont_vol.continuousAt.eventually (lt_mem_nhds (by linarith : 99 < vol (F t)))).and
      (cont_vol.continuousAt.eventually (gt_mem_nhds (by linarith : vol (F t) < 100)))).and
      ((show Continuous (fun a : L => ‖a.1-p‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds hc))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hsub' : Metric.closedBall (F t) (ε/2) ⊆ Metric.ball (F t) ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨⟨_, isCompact_closedBall (F t) (ε/2),
    fun a ha => (hsub (hsub' ha)).1⟩, ⟨F t,?_,hs',?_,?_⟩, fun a ha => (hsub (hsub' ha)).2⟩
  · exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by linarith))
  · rw [hg]; linarith
  · rw [hg,hv]; nlinarith


def start : StarBody 2 where
  gauge := fun v => ‖v‖
  continuous := continuous_norm
  nonnegative := norm_nonneg
  homogeneous := by simp [norm_smul, Real.norm_eq_abs]

lemma start_ready : Ready start := by
  refine ⟨⟨1,one_pos,fun x => by simp [start]⟩,fun v => le_rfl,?_,?_⟩
  · show ‖(![0,1] : V)‖ = 1
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg one_pos.le]
      intro i; fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![0,1] : V) 1
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖p i‖) Finset.univ_nonempty
  have hpi : |p i| = ‖p‖ := by
    apply le_antisymm (norm_le_pi_norm p i)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun j => hi j (Finset.mem_univ _)
  have hp0 : p i ≠ 0 := abs_pos.mp (by linarith)
  let k : ℤ := ⌊‖p‖ / 4⌋ + 1
  have hk : ‖p‖ / 4 < (k:ℝ) := by
    unfold k; push_cast; exact Int.lt_floor_add_one _
  have hk' : (k:ℝ) ≤ ‖p‖ / 4 + 1 := by
    unfold k; push_cast; linarith [Int.floor_le (‖p‖ / 4)]
  have hkpos : 0 < (k:ℝ) := by linarith
  obtain ⟨q,h0,hv⟩ : ∃ q : V, q i = p i / k ∧ area p q = 100 := by
    fin_cases i
    · refine ⟨![p 0 / k, (100 + p 1 * (p 0 / k)) / p 0], rfl, ?_⟩
      change p 0 ≠ 0 at hp0
      simp [area, mul_div_cancel₀ _ hp0]
    · refine ⟨![(p 0 * (p 1 / k) - 100) / p 1, p 1 / k], rfl, ?_⟩
      change p 1 ≠ 0 at hp0
      simp [area, mul_div_cancel₀ _ hp0]
  refine ⟨q, by simp [vol, hv], ?_⟩
  intro z hz
  by_contra! hh
  change ‖node (p,q) z‖ ≤ 1 at hh
  have he : area p (node (p,q) z) = (z 1:ℝ) * 100 := by
    rw [← hv]
    simp only [node, area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu := abs_area p (node (p,q) z)
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<100)] at hu
  have ha : |(z 1:ℝ)| < (k:ℝ) := by nlinarith
  have ha' : |z 1| < k := by exact_mod_cast ha
  have h2 : 2 ≤ k := by have := abs_pos.mpr hz; omega
  have hm : z 0 * k + z 1 ≠ 0 := by
    intro eq
    have hs : z 0 ≠ 0 := fun e => hz (by simpa [e] using eq)
    have hb : 1 ≤ |z 0| := by have := abs_pos.mpr hs; omega
    have hq : |z 0 * k| = |z 1| := by rw [show z 0 * k = -z 1 by omega, abs_neg]
    rw [abs_mul, abs_of_pos (by omega : 0 < k)] at hq
    nlinarith
  have hm' : (1:ℝ) ≤ |((z 0 * k + z 1 : ℤ):ℝ)| := by
    have := abs_pos.mpr hm
    exact_mod_cast (show 1 ≤ |z 0 * k + z 1| by omega)
  have heq : node (p,q) z i * k = ((z 0 * k + z 1 : ℤ):ℝ) * p i := by
    simp only [node, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, Int.cast_add, Int.cast_mul]
    field_simp
  have hi' := congrArg abs heq
  rw [abs_mul, abs_of_pos hkpos, abs_mul, hpi] at hi'
  have hle : |node (p,q) z i| ≤ 1 := (norm_le_pi_norm _ _).trans hh
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h2
  nlinarith


lemma record_cover {g : StarBody 2} (h : Ready g) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Set Record, S.Finite ∧ (∀ r ∈ S, Active g r) ∧
      ∀ p, g.gauge p = 1 → ∃ r ∈ S, r.near p δ := by
  classical
  have hc : IsCompact {p | g.gauge p = 1} := by
    obtain ⟨c,hc,hg⟩ := h.1
    refine (isCompact_closedBall (0:V) (1/c)).of_isClosed_subset
      (isClosed_eq g.continuous continuous_const) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
    exact (hg x).trans_eq hx
  let B := {p | g.gauge p = 1}
  choose r hr using fun p : B => make_record h p.property (half_pos hd)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun p : B => Metric.ball (p:V) (δ/2)) (fun _ => Metric.isOpen_ball)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self (half_pos hd)⟩)
  refine ⟨r '' (t : Set B), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨p,_,rfl⟩; exact (hr p).1
  · intro p hp
    obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (ht hp)
    refine ⟨r q, ⟨q,hq,rfl⟩, fun a ha => ?_⟩
    have h1 := (hr q).2 a ha
    rw [← dist_eq_norm] at h1 ⊢
    rw [Metric.mem_ball,dist_comm] at hpq
    linarith [dist_triangle a.1 (q:V) p]

def Advance :=
  ∀ (n : ℕ) (g : StarBody 2), Ready g → g.gauge axis ≤ tol n →
  ∀ S : Set Record, S.Finite → (∀ r ∈ S, Active g r) →
    ∃ k : StarBody 2, Ready k ∧ k.gauge axis ≤ tol (n+1) ∧ Tight g k n ∧
      (∀ b ∈ Box (n+1), Hit k b) ∧ (∀ r ∈ S, Active k r)

structure Round (n : ℕ) where
  g : StarBody 2
  ready : Ready g
  small : g.gauge axis ≤ tol n
  hits : ∀ b ∈ Box n, Hit g b
  S : Set Record
  fin : S.Finite
  ok : ∀ r ∈ S, Active g r

def initial : Round 0 where
  g := start
  ready := start_ready
  small := by
    change ‖axis‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg (tol_pos _).le]
    intro i; fin_cases i <;> simp [axis,tol]
  hits b hb := by have := hb.2.1; norm_num at this
  S := ∅
  fin := finite_empty
  ok := by simp


lemma finish (step : Advance) : OMA.R_mo_486532_R1_H3_R1.H3 := by
  have next (n) (a : Round n) :
      ∃ b : Round (n+1), a.S ⊆ b.S ∧ Tight a.g b.g n ∧
        ∀ p, a.g.gauge p = 1 → ∃ r ∈ b.S, r.near p (tol n) := by
    obtain ⟨t,ht,ha,hc⟩ := record_cover a.ready (tol_pos n)
    have hfin := a.fin.union ht
    obtain ⟨k,hk,hx,hg,hb,hr⟩ := step n a.g a.ready a.small _ hfin
      (fun r h => h.elim (a.ok r) (ha r))
    refine ⟨⟨k,hk,hx,hb,_,hfin,hr⟩,subset_union_left,hg,?_⟩
    intro p hp
    obtain ⟨r,h1,h2⟩ := hc p hp
    exact ⟨r,Or.inr h1,h2⟩
  choose F hF using next
  let a : ∀ n, Round n := Nat.rec initial F
  let g := fun n => (a n).g
  have htight (n) : Tight (g n) (g (n+1)) n := (hF n (a n)).2.1
  let G := limitBody g htight
  have sm : Monotone (fun n => (a n).S) :=
    monotone_nat_of_le_succ fun n => (hF n (a n)).1
  have hit (n : ℕ) : ∀ b ∈ Box n, Hit (g n) b := (a n).hits
  refine target_of_limit g (fun n v => (htight n v).1) G rfl ?_ ?_ hit ?_
  · exact le_antisymm (ge_of_tendsto' tol_lim
      (fun n => (low_le g axis n).trans (a n).small)) (G.nonnegative _)
  · apply le_antisymm ((low_le g topV 0).trans_eq (a 0).ready.2.2.1)
    exact low_ge _ _ fun n => (a n).ready.2.2.1.ge
  intro p hp δ hd
  obtain ⟨n,hn,hn'⟩ := ((tol_lim.eventually (gt_mem_nhds hd)).and
    (((tol_lim.const_mul 2).mul_const ‖p‖).eventually (gt_mem_nhds
    (show 2 * 0 * ‖p‖ < G.gauge p by rw [mul_zero,zero_mul,hp]; norm_num)))).exists
  have hpn : (a n).g.gauge p = 1 :=
    (stabilize g htight n p (hn'.trans_le (low_le ..))).symm.trans hp
  obtain ⟨r,hr,h1⟩ := (hF n (a n)).2.2 p hpn
  refine ⟨r, fun b hb => (h1 b hb).trans hn, ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  exact active_live ((a m).ok r (sm hm hr))


def block (a : L) (x : V) (P : Set Z) :=
  ∃ z ∈ P, ∃ t : ℝ, |t| ≤ 1 ∧ node a z = t • x

def off : Set Z := {z | z 1 ≠ 0}
def nontriv : Set Z := {z | z ≠ 0}

lemma node_ne {a : L} (ha : 0 < vol a) {z : Z} (hz : z ≠ 0) : node a z ≠ 0 := by
  intro e
  apply hz
  funext i
  have h := coord_est a z i
  rw [e, norm_zero, mul_zero, zero_mul] at h
  by_contra h0
  change z i ≠ 0 at h0
  have hp : 0 < |(z i:ℝ)| := abs_pos.mpr (by exact_mod_cast h0)
  exact (mul_pos hp ha).not_ge h

lemma line_vol {a : L} {x y : V} (ha : 0 < vol a) {P : Set Z} (hP : P ⊆ nontriv)
    (hx : block a x P) (hy : block a y P) (hxy : area x y ≠ 0) :
    vol a ≤ |area x y| := by
  obtain ⟨z,hz,t,ht,e⟩ := hx
  obtain ⟨w,hw,r,hr,f⟩ := hy
  have h0 : t ≠ 0 := fun h => node_ne ha (hP hz) (e.trans (by simp [h]))
  have h1 : r ≠ 0 := fun h => node_ne ha (hP hw) (f.trans (by simp [h]))
  have he : area (node a z) (node a w) = t * r * area x y := by
    rw [e, f, area_scale, area_flip, area_scale, area_flip y x]; ring
  have h := area_lower a z w (by rw [he]; exact mul_ne_zero (mul_ne_zero h0 h1) hxy)
  rw [he, abs_mul, abs_mul] at h
  exact h.trans (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ ht (abs_nonneg r) hr))

lemma no_block_near (P : Set Z) {a : L} (ha : 0 < vol a) {x : V}
    (hx : ¬block a x P) : ∀ᶠ q : L × V in 𝓝 (a,x), ¬block q.1 q.2 P := by
  obtain ⟨s,hs,hb⟩ := bounded_nodes a ha (‖x‖+1)
  let K := (s ∩ P) ×ˢ (Icc (-1:ℝ) 1)
  have hK : IsCompact K := (hs.inter_of_left P).isCompact.prod isCompact_Icc
  have hc : Continuous (fun r : (L × V) × (Z × ℝ) =>
      node r.1.1 r.2.1 - r.2.2 • r.1.2) := by
    unfold node
    fun_prop
  have ho : ∀ᶠ q : L × V in 𝓝 (a,x), ∀ k ∈ K, node q.1 k.1 - k.2 • q.2 ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro k h
    exact (isOpen_ne_fun hc continuous_const).mem_nhds
      (x := ((a,x),k)) (fun e => hx ⟨k.1,h.1.2,k.2,abs_le.mpr h.2,sub_eq_zero.mp e⟩)
  filter_upwards [ho,
    (continuous_fst.tendsto (a,x)).eventually hb,
    (continuous_snd.norm.tendsto (a,x)).eventually (gt_mem_nhds (lt_add_one ‖x‖))]
    with q h1 h2 h3
  rintro ⟨z,hz,t,ht,e⟩
  have hz' : z ∈ s := h2 z (by
    rw [e,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans h3.le)
  exact h1 (z,t) ⟨⟨hz',hz⟩,abs_le.mp ht⟩ (sub_eq_zero.mpr e)


def Fits (p : V) (a : L) := a.1 = p ∧ vol a = 100

def Spans (X : Set V) (U : Set L) := ∀ p ∈ X, ∃ a, Fits p a ∧ a ∈ interior U

lemma nearby_fits {p : V} {a : L} (h : Fits p a) {U : Set L} (hu : a ∈ interior U) :
    ∀ᶠ y in 𝓝 p, ∃ b, Fits y b ∧ b ∈ interior U := by
  obtain ⟨rfl,h⟩ := h
  let f (y : V) := (y, (100/vol (y,a.2)) • a.2)
  have hv : vol (a.1,a.2) ≠ 0 := by change vol a ≠ 0; linarith
  have hc : ContinuousAt f a.1 := continuousAt_id.prodMk
    ((continuousAt_const.div ((cont_vol.comp
      (continuous_id.prodMk continuous_const)).continuousAt) hv).smul continuousAt_const)
  have ha : f a.1 = a := by
    unfold f
    rw [show vol (a.1,a.2) = 100 from h]
    norm_num
  filter_upwards [hc.eventually (isOpen_interior.eventually_mem (ha.symm ▸ hu :
      f a.1 ∈ interior U)),
    (cont_vol.comp (continuous_id.prodMk (continuous_const (y := a.2)))).continuousAt.eventually
      (lt_mem_nhds (show 0 < vol (a.1,a.2) by exact h.symm ▸ (by norm_num : (0:ℝ)<100)))]
    with y h1 h2
  refine ⟨f y, ⟨rfl,?_⟩, h1⟩
  change 0 < vol (y,a.2) at h2
  change |area y ((100/vol (y,a.2)) • a.2)| = _
  rw [area_flip, abs_neg, area_scale, abs_mul, abs_of_pos (by positivity : 0 < 100/vol (y,a.2)),
    area_flip a.2 y, abs_neg]
  exact div_mul_cancel₀ _ h2.ne'

lemma compact_cover {X : Set V} (hx : IsCompact X) (C : Set L → Prop)
    (h : ∀ p ∈ X, ∃ U : Set L, IsCompact U ∧ C U ∧ ∃ a, Fits p a ∧ a ∈ interior U) :
    ∃ s : Set (Set L), s.Finite ∧ (∀ U ∈ s, IsCompact U ∧ C U) ∧
      ∀ p ∈ X, ∃ U ∈ s, ∃ a, Fits p a ∧ a ∈ interior U := by
  classical
  let T := {U : Set L // IsCompact U ∧ C U}
  let f (U : T) := {p | ∃ a, Fits p a ∧ a ∈ interior U.val}
  have ho (U : T) : IsOpen (f U) := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨a,ha,hb⟩
    exact nearby_fits ha hb
  obtain ⟨s,hs⟩ := hx.elim_finite_subcover f ho (by
    intro p hp
    obtain ⟨U,hu,hc,hh⟩ := h p hp
    exact mem_iUnion.mpr ⟨⟨U,hu,hc⟩,hh⟩)
  refine ⟨Subtype.val '' (s : Set T), s.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨U,_,rfl⟩; exact U.property
  · intro p hp
    obtain ⟨U,hu,hf⟩ := mem_iUnion₂.mp (hs hp)
    exact ⟨_,⟨U,hu,rfl⟩,hf⟩


lemma box_around {a : L} {P : L → Prop} (h : ∀ᶠ b in 𝓝 a, P b) :
    ∃ U : Set L, IsCompact U ∧ a ∈ interior U ∧ ∀ b ∈ U, P b := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨_,isCompact_closedBall a (r/2), mem_interior_iff_mem_nhds.mpr
    (Metric.closedBall_mem_nhds _ (half_pos hr)),
    fun b hb => h (Metric.closedBall_subset_ball (by linarith : r/2 < r) hb)⟩

lemma tighten {X : Set V} (hx : IsCompact X) {U : Set L} (hu : Spans X U)
    {P : L → Prop} (h : ∀ a ∈ interior U, vol a = 100 →
      ∃ b ∈ interior U, Fits a.1 b ∧ ∀ᶠ c in 𝓝 b, P c) :
    ∃ K ⊆ U, IsCompact K ∧ Spans X K ∧ ∀ c ∈ K, P c := by
  obtain ⟨s,hs,h1,h2⟩ := compact_cover hx (fun K => K ⊆ U ∧ ∀ c ∈ K, P c) (by
    intro p hp
    obtain ⟨a,⟨rfl,hv⟩,ha⟩ := hu p hp
    obtain ⟨b,hb,hf,hc⟩ := h a ha hv
    have hub : ∀ᶠ x in 𝓝 b, x ∈ U := mem_interior_iff_mem_nhds.mp hb
    obtain ⟨K,hK,hi,he⟩ := box_around (hub.and hc)
    exact ⟨K,hK,⟨fun x hx => (he x hx).1,fun x hx => (he x hx).2⟩,b,hf,hi⟩)
  refine ⟨⋃₀ s, sUnion_subset (fun K hK => (h1 K hK).2.1),
    hs.isCompact_sUnion (fun K hK => (h1 K hK).1),?_,?_⟩
  · intro p hp
    obtain ⟨K,hK,a,ha,hb⟩ := h2 p hp
    exact ⟨a,ha,interior_mono (subset_sUnion_of_mem hK) hb⟩
  · rintro c ⟨K,hK,hc⟩; exact (h1 K hK).2.2 c hc

lemma narrow {X : Set V} (hx : IsCompact X) {U : Set L} (hu : Spans X U)
    {P : L → Prop} (h : ∀ a ∈ interior U, vol a = 100 → ∀ᶠ c in 𝓝 a, P c) :
    ∃ K ⊆ U, IsCompact K ∧ Spans X K ∧ ∀ c ∈ K, P c :=
  tighten hx hu fun a ha hv => ⟨a,ha,⟨rfl,hv⟩,h a ha hv⟩

lemma tame {a : L} (ha : 0 < vol a) (d : Derivation ℚ ℝ ℝ) (x : ℝ) (hd : d x = 1)
    (R : ℝ) (e : ℝ) (he : e ≠ 0) {U : Set L} (hU : a ∈ interior U) :
    ∃ b ∈ interior U, b.1 = a.1 ∧ vol b = vol a ∧
      ∀ z ∈ off, ‖node b z‖ ≤ R → 0 < e * color d (node b z) := by
  classical
  obtain ⟨s,hs,hb⟩ := bounded_nodes a ha R
  let t := (hs.inter_of_left off).toFinset
  have hi : ∀ᶠ b in 𝓝 a, b ∈ interior U := isOpen_interior.mem_nhds hU
  have hm (z : Z) : z ∈ t ↔ z ∈ s ∩ off := by simp [t]
  obtain ⟨b,⟨hu,hb'⟩,h1,h2,h3⟩ := shear_finite d x hd a ha t
    (fun z hz => ((hm z).mp hz).2) e he _ (hi.and hb)
  exact ⟨b, hu,h1,h2,fun z hz hn => h3 z ((hm z).mpr ⟨hb' z hn,hz⟩)⟩


lemma parallel {u v : V} (hu : u ≠ 0) (h : area u v = 0) :
    ∃ t : ℝ, v = t • u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro e; apply hu; ext i; fin_cases i <;> simp [h0,e]
    have h2 : v 0 = 0 := by
      simpa [area,h0,h1] using h
    refine ⟨v 1 / u 1, ?_⟩
    ext i; fin_cases i <;> simp [h0,h1,h2]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp
      unfold area at h
      field_simp; linarith

lemma keep_direction {a : L} {z : Z} (hz : z ∈ off) (hv : vol a = 100) :
    ∃ f : V → L, ContinuousAt f a.1 ∧ f a.1 = a ∧
      ∀ᶠ p in 𝓝 a.1, Fits p (f p) ∧ ContinuousAt f p ∧ ∃ t : ℝ, node (f p) z = t • node a z := by
  let n := (z 1 : ℝ)
  let m := (z 0 : ℝ)
  have hn : n ≠ 0 := by change z 1 ≠ 0 at hz; unfold n; exact_mod_cast hz
  let x := node a z
  let D (p : V) := area p x
  have ha : D a.1 ≠ 0 := by
    have he : D a.1 = n * area a.1 a.2 := by
      simp only [D, x, n, area, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact mul_ne_zero hn (abs_pos.mp (show 0 < vol a by linarith))
  let k (p : V) := D a.1 / D p
  let f (p : V) : L := (p, n⁻¹ • (k p • x - m • p))
  have hc : Continuous D := by unfold D area; fun_prop
  have h1 : k a.1 = 1 := div_self ha
  have hf : f a.1 = a := by
    unfold f
    rw [h1, one_smul]
    change (a.1, n⁻¹ • (m • a.1 + n • a.2 - m • a.1)) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ hn]
  have hk : ContinuousAt k a.1 := continuousAt_const.div hc.continuousAt ha
  refine ⟨f, by unfold f; fun_prop, hf, ?_⟩
  filter_upwards [hc.continuousAt.eventually_ne ha] with p hp
  have he : node (f p) z = k p • x := by
    change m • p + n • n⁻¹ • (k p • x - m • p) = _
    rw [smul_inv_smul₀ hn, add_sub_cancel]
  have hi (u : L) : area u.1 (node u z) = n * area u.1 u.2 := by
    simp only [n, area, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have he' : area (f p).1 (f p).2 = area a.1 a.2 := by
    apply mul_left_cancel₀ hn
    rw [← hi, ← hi, he, area_flip, area_scale, area_flip x]
    change -(D a.1 / D p * - D p) = D a.1
    rw [mul_neg, neg_neg,div_mul_cancel₀ _ hp]
  have hkp : ContinuousAt k p := continuousAt_const.div hc.continuousAt hp
  exact ⟨⟨rfl,by unfold vol; rw [he']; exact hv⟩,by unfold f; fun_prop,k p,he⟩


def Holds (X : Set V) (U : Set L) := ∀ p ∈ X, ∃ a ∈ U, Fits p a

lemma no_block_set {T : Set V} (hT : IsCompact T) {a : L} (ha : 0 < vol a)
    {P : Set Z} (hn : ∀ x ∈ T, ¬block a x P) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ T, ¬block b x P :=
  hT.eventually_forall_of_forall_eventually fun x hx => no_block_near P ha (hn x hx)

lemma held_compact {X : Set V} (hx : IsCompact X) (C : L → Prop)
    (h : ∀ p ∈ X, ∃ f : V → L, ContinuousAt f p ∧
      ∀ᶠ y in 𝓝 p, Fits y (f y) ∧ C (f y) ∧ ContinuousAt f y) :
    ∃ K : Set L, IsCompact K ∧ Holds X K ∧ ∀ a ∈ K, C a := by
  classical
  have localK (p) (hp : p ∈ X) : ∃ K : Set L, IsCompact K ∧ (∀ a ∈ K, C a) ∧
      ∀ᶠ y in 𝓝 p, ∃ a ∈ K, Fits y a := by
    obtain ⟨f,_,hf⟩ := h p hp
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hf
    let B := Metric.closedBall p (r/2)
    have hb : B ⊆ Metric.ball p r := Metric.closedBall_subset_ball (by linarith)
    refine ⟨f '' B, (isCompact_closedBall p (r/2)).image_of_continuousOn
      (fun y hy => (hr' (hb hy)).2.2.continuousWithinAt), ?_, ?_⟩
    · rintro _ ⟨y,hy,rfl⟩; exact (hr' (hb hy)).2.1
    · filter_upwards [Metric.closedBall_mem_nhds p (half_pos hr)] with y hy
      exact ⟨f y, mem_image_of_mem _ hy,(hr' (hb hy)).1⟩
  choose K hk using fun p : X => localK p p.property
  obtain ⟨t,ht⟩ := hx.elim_finite_subcover
    (fun p : X => interior {y | ∃ a ∈ K p, Fits y a}) (fun _ => isOpen_interior)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem_interior_iff_mem_nhds.mpr (hk ⟨p,hp⟩).2.2⟩)
  refine ⟨⋃ p ∈ t, K p, t.finite_toSet.isCompact_biUnion (fun p _ => (hk p).1),?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp (ht hp)
    obtain ⟨a,ha,h⟩ := interior_subset hq'
    exact ⟨a,mem_iUnion₂.mpr ⟨q,hq,ha⟩,h⟩
  · intro a ha
    obtain ⟨q,_,hq⟩ := mem_iUnion₂.mp ha
    exact (hk q).2.1 a hq


def GoodSign (d : Derivation ℚ ℝ ℝ) (e : ℝ) (T : Set V) (a : L) :=
  ∀ x ∈ T, block a x off → 0 < e * color d x

lemma sign_scale {d : Derivation ℚ ℝ ℝ} {e : ℝ} {t : ℝ} {x : V}
    (h : 0 < e * color d (t • x)) : 0 < e * color d x := by
  rw [color_scale] at h
  by_contra! h'
  exact (not_lt.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h'])) h

lemma off_ne {z : Z} (hz : z ∈ off) : z ≠ 0 :=
  fun e => hz (congrFun e 1)

lemma lock {X : Set V} (hx : IsCompact X) {U : Set L} (hu : Spans X U)
    {T : Set V} (hT : IsCompact T) (hvol : ∀ x ∈ T, ∀ y ∈ T, |area x y| < 100)
    {d : Derivation ℚ ℝ ℝ} {r : ℝ} (hd : d r = 1) {e : ℝ} (he : e ≠ 0) :
    ∃ K : Set L, IsCompact K ∧ Holds X K ∧
      ∀ a ∈ K, a ∈ interior U ∧ vol a = 100 ∧ GoodSign d e T a := by
  obtain ⟨R,hR⟩ := hT.isBounded.exists_norm_le
  apply held_compact hx
  intro p hp
  obtain ⟨a,⟨rfl,hv⟩,ha⟩ := hu p hp
  obtain ⟨b,hb,h1,h2,h3⟩ := tame (by linarith : 0 < vol a) d r hd R e he ha
  have hvb := h2.trans hv
  have hpos : 0 < vol b := by linarith
  rw [← h1]
  by_cases H : ∃ x ∈ T, block b x off
  · obtain ⟨x,hx,z,hz,t,ht,heq⟩ := H
    obtain ⟨f,hf,hf',hh⟩ := keep_direction hz hvb
    have hcol : 0 < e * color d x := by
      apply sign_scale (t := t)
      rw [← heq]
      exact h3 z hz (by
        rw [heq,norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hR x hx))
    refine ⟨f,hf,?_⟩
    have hbnd : ∀ᶠ c in 𝓝 (f b.1), ∀ y ∈ T, |area (node c z) y| < 100 := by
      rw [hf']
      apply hT.eventually_forall_of_forall_eventually
      intro y hy
      have hc := (cont_area.comp (((cont_node z).comp (continuous_fst (Y := V))).prodMk continuous_snd)).abs
      apply (hc.tendsto (b,y)).eventually (gt_mem_nhds ?_)
      change |area (node b z) y| < _
      rw [heq, area_scale, abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht) (hvol x hx y hy)
    filter_upwards [hh, hf.eventually hbnd, hf.eventually (isOpen_interior.eventually_mem
      (show f b.1 ∈ interior U by rw [hf']; exact hb))] with p hp hbnd' hu'
    refine ⟨hp.1,⟨hu',hp.1.2,?_⟩,hp.2.1⟩
    intro y hy hy'
    obtain ⟨s,hs⟩ := hp.2.2
    rw [heq,smul_smul] at hs
    have hp' : 0 < vol (f p) := by rw [hp.1.2]; norm_num
    have hx0 : x ≠ 0 := fun h => node_ne hpos (off_ne hz) (by rw [heq,h,smul_zero])
    obtain ⟨w,hw,u,hu,hw'⟩ := hy'
    have ha0 : area x y = 0 := by
      by_contra hn
      have ht0 : s*t ≠ 0 := fun h => node_ne hp' (off_ne hz) (by rw [hs,h,zero_smul])
      have hu0 : u ≠ 0 := fun h => node_ne hp' (off_ne hw) (by rw [hw',h,zero_smul])
      have hav : area (node (f p) z) (node (f p) w) = s*t*u*area x y := by
        rw [hs,hw',area_scale,area_flip x,area_scale,area_flip y]; ring
      have hl := area_lower (f p) z w (by
        rw [hav]; exact mul_ne_zero (mul_ne_zero ht0 hu0) hn)
      rw [hp.1.2,hw',area_flip,abs_neg,area_scale,abs_mul,area_flip y,abs_neg] at hl
      exact (hbnd' y hy).not_ge (hl.trans (mul_le_of_le_one_left (abs_nonneg _) hu))
    obtain ⟨k,rfl⟩ := parallel hx0 ha0
    have hk : k ≠ 0 := fun h => node_ne hp' (off_ne hw) (by rw [hw',h,zero_smul,smul_zero])
    rw [color_scale, mul_left_comm]
    exact mul_pos (sq_pos_of_ne_zero hk) hcol
  · push Not at H
    let f (p : V) : L := (p,(100 / vol (p,b.2)) • b.2)
    have h0 : f b.1 = b := by simp [f,show vol (b.1,b.2) = 100 from hvb]
    have hc (p) (h : 0 < vol (p,b.2)) : ContinuousAt f p := by
      have hn : vol (p,b.2) ≠ 0 := h.ne'
      unfold f vol area at *
      fun_prop
    have hc' := hc b.1 hpos
    have hi : ∀ᶠ c in 𝓝 (f b.1), c ∈ interior U ∧ ∀ x ∈ T, ¬block c x off := by
      rw [h0]
      exact (isOpen_interior.eventually_mem hb).and (no_block_set hT hpos H)
    refine ⟨f,hc',?_⟩
    filter_upwards [hc'.eventually hi,
      (cont_vol.comp (continuous_id.prodMk (continuous_const (y := b.2)))).continuousAt.eventually
        (lt_mem_nhds (show 0 < vol (b.1,b.2) from hpos))] with p hp hp'
    change 0 < vol (p,b.2) at hp'
    have H : vol (f p) = 100 := by
      change |area p ((100/vol (p,b.2)) • b.2)| = _
      rw [area_flip, abs_neg, area_scale, abs_mul, abs_of_pos (by positivity : 0 < 100/vol (p,b.2)),
        area_flip b.2 p, abs_neg]
      exact div_mul_cancel₀ _ hp'.ne'
    exact ⟨⟨rfl,H⟩,⟨hp.1,H,fun x h hx => (hp.2 x h hx).elim⟩,hc p hp'⟩


lemma patch_induction {X : Set V} (hx : IsCompact X) (P : Set V → Prop)
    (he : P ∅) (hu : ∀ A ⊆ X, IsCompact A → P A → ∀ B ⊆ X, IsCompact B → P B → P (A ∪ B))
    (hl : ∀ x ∈ X, ∃ A ⊆ X, IsCompact A ∧ A ∈ 𝓝[X] x ∧ P A) : P X := by
  have : ∃ A ⊆ X, IsCompact A ∧ X ⊆ A ∧ P A := by
    apply hx.induction_on (p := fun Y => ∃ A ⊆ X, IsCompact A ∧ Y ⊆ A ∧ P A)
    · exact ⟨∅, empty_subset _, isCompact_empty, Subset.rfl, he⟩
    · rintro s t h ⟨A,hA,hc,ht,hp⟩
      exact ⟨A,hA,hc,h.trans ht,hp⟩
    · rintro s t ⟨A,hA,hc,hs,hp⟩ ⟨B,hB,hd,ht,hq⟩
      exact ⟨A ∪ B, union_subset hA hB, hc.union hd, union_subset_union hs ht,
        hu A hA hc hp B hB hd hq⟩
    · intro x h
      obtain ⟨A,hA,hc,hn,hp⟩ := hl x h
      exact ⟨A,hn,A,hA,hc,Subset.rfl,hp⟩
  obtain ⟨A,hA,_,ht,hp⟩ := this
  rwa [Subset.antisymm ht hA]

lemma spans_local {X : Set V} (hx : IsCompact X) {p : V} {a : L} {U : Set L}
    (h : Fits p a) (hu : a ∈ interior U) :
    ∃ A ⊆ X, IsCompact A ∧ A ∈ 𝓝[X] p ∧ Spans A U := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (nearby_fits h hu)
  refine ⟨X ∩ Metric.closedBall p (r/2),inter_subset_left, hx.inter_right Metric.isClosed_closedBall,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hr))),?_⟩
  exact fun y h => hr' (Metric.closedBall_subset_ball (by linarith : r/2 < r) h.2)

lemma spans_union {X Y : Set V} {U W : Set L} (h : Spans X U) (k : Spans Y W) :
    Spans (X ∪ Y) (U ∪ W) := by
  rintro p (hp|hp)
  · obtain ⟨a,ha,hb⟩ := h p hp
    exact ⟨a,ha,interior_mono subset_union_left hb⟩
  · obtain ⟨a,ha,hb⟩ := k p hp
    exact ⟨a,ha,interior_mono subset_union_right hb⟩

def Apart (J : L → L → Prop) (U W : Set L) := ∀ a ∈ U, ∀ b ∈ W, J a b

lemma apart_mono {J : L → L → Prop} {U W U' W' : Set L} (h : Apart J U W)
    (hu : U' ⊆ U) (hw : W' ⊆ W) : Apart J U' W' :=
  fun a ha b hb => h a (hu ha) b (hw hb)

lemma separate {X : Set V} {U : Set L} (hx : IsCompact X)
    (J : L → L → Prop)
    (hl : ∀ p ∈ X, ∃ W ⊆ U, Apart J W W ∧ ∃ a, Fits p a ∧ a ∈ interior W)
    (hd : ∀ A B, IsCompact A → IsCompact B → ∀ Y ⊆ U, ∀ Z ⊆ U, Spans A Y → Spans B Z →
      ∃ Y' ⊆ Y, ∃ Z' ⊆ Z, Spans A Y' ∧ Spans B Z' ∧ Apart J Y' Z') :
    ∃ W ⊆ U, Apart J W W ∧ Spans X W := by
  refine patch_induction hx (fun X => ∃ W ⊆ U, Apart J W W ∧ Spans X W)
    ⟨∅,empty_subset _,by simp [Apart],by simp [Spans]⟩ ?_ ?_
  · rintro A _ ha ⟨Y,hy,hy',hA⟩ B _ hb ⟨Z,hz,hz',hB⟩
    obtain ⟨M,hm,N,hn,hM,hN,hMN⟩ := hd A B ha hb Y hy Z hz hA hB
    obtain ⟨V',hv,W,hw,hV,hW,hVW⟩ := hd B A hb ha N (hn.trans hz) M (hm.trans hy) hN hM
    refine ⟨W ∪ V',union_subset (hw.trans (hm.trans hy)) (hv.trans (hn.trans hz)),?_,
      spans_union hW hV⟩
    rintro a (h|h) b (k|k)
    · exact hy' _ (hm (hw h)) _ (hm (hw k))
    · exact hMN _ (hw h) _ (hv k)
    · exact hVW _ h _ k
    · exact hz' _ (hn (hv h)) _ (hn (hv k))
  · intro p hp
    obtain ⟨W,hw,hJ,a,hf,ha⟩ := hl p hp
    obtain ⟨A,hA,hc,hn,hS⟩ := spans_local hx hf ha
    exact ⟨A,hA,hc,hn,W,hw,hJ,hS⟩


lemma widen {A B : Set V} {Y Z : Set L} {J : L → L → Prop}
    {K M : Set L} (hk : IsCompact K) (hm : IsCompact M) (hK : Holds A K) (hM : Holds B M)
    (hy : K ⊆ interior Y) (hz : M ⊆ interior Z)
    (h : ∀ a ∈ K, ∀ b ∈ M, ∀ᶠ x : L × L in 𝓝 (a,b), J x.1 x.2) :
    ∃ Y' ⊆ Y, ∃ Z' ⊆ Z, Spans A Y' ∧ Spans B Z' ∧ Apart J Y' Z' := by
  obtain ⟨G,H,hg,hh,hg',hh',hgh⟩ := generalized_tube_lemma hk hm
    (isOpen_interior (s := {x : L × L | J x.1 x.2}))
    (by rintro ⟨a,b⟩ ⟨ha,hb⟩; exact mem_interior_iff_mem_nhds.mpr (h a ha b hb))
  refine ⟨Y ∩ G,inter_subset_left,Z ∩ H,inter_subset_left,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,hf⟩ := hK p hp
    exact ⟨a,hf,by rw [interior_inter,hg.interior_eq]; exact ⟨hy ha,hg' ha⟩⟩
  · intro p hp
    obtain ⟨a,ha,hf⟩ := hM p hp
    exact ⟨a,hf,by rw [interior_inter,hh.interior_eq]; exact ⟨hz ha,hh' ha⟩⟩
  · intro a ha b hb
    have hmem := interior_subset (hgh (show (a,b) ∈ G ×ˢ H from ⟨ha.2,hb.2⟩))
    exact hmem

lemma two_signs {X : Set V} {U : Set L} (hx : IsCompact X) (hu : Spans X U)
    {T W : Set V} (hT : IsCompact T) (hW : IsCompact W)
    (ht : ∀ x ∈ T, ∀ y ∈ T, |area x y| < 100)
    (hw : ∀ x ∈ W, ∀ y ∈ W, |area x y| < 100)
    {d : Derivation ℚ ℝ ℝ} {r : ℝ} (hd : d r = 1)
    (J : L → L → Prop)
    (hj : ∀ a ∈ U, ∀ b ∈ U, vol a = 100 → vol b = 100 →
      GoodSign d (-1) T a → GoodSign d (-1) W b →
      ∀ᶠ c : L × L in 𝓝 (a,b), J c.1 c.2) :
    ∃ Y ⊆ U, IsCompact Y ∧ Holds X Y ∧ Apart J Y Y ∧ ∀ a ∈ Y, vol a = 100 := by
  have hl (p) (hp : p ∈ X) :
      ∃ V' ⊆ U, Apart J V' V' ∧ ∃ a, Fits p a ∧ a ∈ interior V' := by
    obtain ⟨a,⟨rfl,hv⟩,ha⟩ := hu p hp
    obtain ⟨R,hR⟩ := (hT.union hW).isBounded.exists_norm_le
    obtain ⟨b,hb,h1,h2,h3⟩ := tame (by linarith : 0 < vol a) d r hd R (-1) (by norm_num) ha
    have hsg : GoodSign d (-1) (T ∪ W) b := by
      rintro x hx ⟨z,hz,t,ht,e⟩
      apply sign_scale (t := t)
      rw [← e]
      exact h3 z hz (by
        rw [e,norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hR x hx))
    have hq := hj b (interior_subset hb) b (interior_subset hb) (h2.trans hv) (h2.trans hv)
      (fun x h => hsg x (Or.inl h)) (fun x h => hsg x (Or.inr h))
    rw [nhds_prod_eq] at hq
    obtain ⟨G,hg,H,hh,hgh⟩ := mem_prod_iff.mp hq
    refine ⟨U ∩ (G ∩ H),inter_subset_left, fun v hv w hw =>
      hgh (show (v,w) ∈ G ×ˢ H from ⟨hv.2.1,hw.2.2⟩), b, ⟨h1,h2.trans hv⟩,?_⟩
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp hb) (inter_mem hg hh))
  obtain ⟨Y,hy,hY,hS⟩ := separate hx J hl (by
    intro A B hA hB M hm N hn hM hN
    obtain ⟨K,hk,hK,hs⟩ := lock hA hM hT ht hd (by norm_num : (-1:ℝ) ≠ 0)
    obtain ⟨D,hj',hD,hf⟩ := lock hB hN hW hw hd (by norm_num : (-1:ℝ) ≠ 0)
    exact widen hk hj' hK hD (fun a h => (hs a h).1) (fun a h => (hf a h).1)
      (fun a h b k => hj a (hm (interior_subset (hs a h).1))
        b (hn (interior_subset (hf b k).1))
        (hs a h).2.1 (hf b k).2.1 (hs a h).2.2 (hf b k).2.2))
  obtain ⟨K,hk,hK,hs⟩ := lock hx hS hT ht hd (by norm_num : (-1:ℝ) ≠ 0)
  have H : K ⊆ Y := fun a h => interior_subset (hs a h).1
  exact ⟨K,H.trans hy,hk,hK,apart_mono hY H H,fun a h => (hs a h).2.1⟩


lemma pair_rigid {a b : L} (ha : 99 < vol a) (hb : vol b < 100)
    (hne : area b.1 b.2 ≠ 0)
    {z w : Z} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (h0 : s ≠ 0) (h1 : t ≠ 0) (hz : node a z = s • b.1) (hw : node a w = t • b.2) :
    |z 0 * w 1 - z 1 * w 0| = 1 ∧ |s| * |t| * vol b = vol a := by
  let k := z 0 * w 1 - z 1 * w 0
  have he : (k : ℝ) * area a.1 a.2 = s * t * area b.1 b.2 := by
    unfold k
    rw [← area_node, hz,hw,area_scale,area_flip b.1,area_scale,area_flip b.2]; ring
  have hk : k ≠ 0 := by
    intro e
    exact mul_ne_zero (mul_ne_zero h0 h1) hne (he.symm.trans (by rw [e,Int.cast_zero,zero_mul]))
  have eq := congrArg abs he
  simp only [abs_mul] at eq
  change |(k:ℝ)| * vol a = |s| * |t| * vol b at eq
  have hle : |(k:ℝ)| * vol a < 100 :=
    eq.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ hs (abs_nonneg t) ht)) hb)
  have hu : |k| < 2 := by
    have : |(k:ℝ)| < 2 := by nlinarith
    exact_mod_cast this
  have hp := abs_pos.mpr hk
  have hk1 : |k| = 1 := by omega
  exact ⟨hk1, by simpa [show |(k:ℝ)| = 1 by exact_mod_cast hk1] using eq.symm⟩

lemma old_triangle {g : StarBody 2} {a b : L} (ha : 99 < vol a) (hb : vol b < 100)
    (h0 : 0 < vol b) (hp : 100 * (g.gauge a.1)^2 ≤ vol a)
    (hu : block a b.1 nontriv) (hv : block a b.2 nontriv)
    (hsum : block a (b.1+b.2) nontriv) : Hit g b := by
  obtain ⟨z,hz,s,hs,ez⟩ := hu
  obtain ⟨w,hw,t,ht,ew⟩ := hv
  obtain ⟨u,hu,r,hr,eu⟩ := hsum
  have h : 0 < vol a := by linarith
  have sn : s ≠ 0 := fun hs => node_ne h hz (by rw [ez,hs,zero_smul])
  have tn : t ≠ 0 := fun ht => node_ne h hw (by rw [ew,ht,zero_smul])
  have rn : r ≠ 0 := fun hr => node_ne h hu (by rw [eu,hr,zero_smul])
  have hn : area b.1 b.2 ≠ 0 := abs_pos.mp h0
  obtain ⟨hk,he⟩ := pair_rigid ha hb hn hs ht sn tn ez ew
  have h1 : area b.1 (b.1+b.2) = area b.1 b.2 := by simp [area]; ring
  have h2 : area (b.1+b.2) b.2 = area b.1 b.2 := by simp [area]; ring
  have h3 := (pair_rigid (b := (b.1,b.1+b.2)) ha
    (by unfold vol; rw [h1]; exact hb) (by rw [h1]; exact hn) hs hr sn rn ez eu).2
  have h4 := (pair_rigid (b := (b.1+b.2,b.2)) ha
    (by unfold vol; rw [h2]; exact hb) (by rw [h2]; exact hn) hr ht rn tn eu ew).2
  rw [show vol (b.1,b.1+b.2) = vol b from congrArg abs h1] at h3
  rw [show vol (b.1+b.2,b.2) = vol b from congrArg abs h2] at h4
  have hab : |s| = |t| := mul_right_cancel₀ (abs_ne_zero.mpr rn)
    ((mul_right_cancel₀ h0.ne' (h3.trans h4.symm)).trans (mul_comm ..))
  have hlow : g.gauge a.1 < |s| := by
    have hss : 0 < |s| * |s| := mul_pos (abs_pos.mpr sn) (abs_pos.mpr sn)
    rw [← hab] at he
    nlinarith [mul_lt_mul_of_pos_left hb hss,abs_pos.mpr sn]
  have eq : (z 0 * w 1 - z 1 * w 0 : ℤ) • a.1 =
      (w 1 : ℝ) • node a z - (z 1 : ℝ) • node a w := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    ext i
    simp [node]
    ring
  rw [ez,ew] at eq
  have ex : ∃ v : Z, (z 0 * w 1 - z 1 * w 0 : ℤ) • a.1 = s • node b v := by
    rcases abs_eq_abs.mp hab with e | e
    · refine ⟨![w 1, -z 1], eq.trans ?_⟩
      rw [← e]
      ext i; simp [node]; ring
    · refine ⟨![w 1, z 1], eq.trans ?_⟩
      rw [show t = -s by linarith]
      ext i; simp [node]; ring
  obtain ⟨v,hv⟩ := ex
  rw [← Int.cast_smul_eq_zsmul ℝ] at hv
  have hmag : |((z 0 * w 1 - z 1 * w 0 : ℤ):ℝ)| = 1 := by exact_mod_cast hk
  refine ⟨v,?_,?_⟩
  · intro hzero
    have hv0 : a.1 ≠ 0 := by intro e; simp [vol,area,e] at h
    have hc : ((z 0 * w 1 - z 1 * w 0 : ℤ):ℝ) ≠ 0 := abs_pos.mp (hmag.symm ▸ one_pos)
    exact smul_ne_zero hc hv0 (hv.trans (by simp [hzero,node]))
  · have hgg := congrArg g.gauge hv
    rw [g.homogeneous, g.homogeneous, hmag, one_mul] at hgg
    exact lt_of_mul_lt_mul_left (by rw [← hgg, mul_one]; exact hlow) (abs_nonneg s)


lemma dense_four (d : Derivation ℚ ℝ ℝ) {r : ℝ} (hd : d r = 1)
    (a b : L) {P : L → L → Prop} (h : ∀ᶠ z : L × L in 𝓝 (a,b), P z.1 z.2) :
    ∃ c, P c (d ∘ c.1,d ∘ c.2) := by
  let u (i) (v w : V) : ℝ × ℝ := (v i,w i)
  let F (s : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) : L × L :=
    ((![s.1.1.1,s.1.2.1],![s.2.1.1,s.2.2.1]), (![s.1.1.2,s.1.2.2],![s.2.1.2,s.2.2.2]))
  have hc : Continuous F := by
    unfold F
    repeat' first | apply Continuous.prodMk | apply continuous_pi; intro i; fin_cases i
    all_goals dsimp; fun_prop
  let y := ((u 0 a.1 b.1,u 1 a.1 b.1),(u 0 a.2 b.2,u 1 a.2 b.2))
  have hy : F y = (a,b) := by
    ext i <;> fin_cases i <;> rfl
  have hh := (hc.tendsto y).eventually (show ∀ᶠ z in 𝓝 (F y), P z.1 z.2 by rwa [hy])
  unfold y at hh
  rw [nhds_prod_eq] at hh
  obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp hh
  rw [nhds_prod_eq] at hU hW
  obtain ⟨U₁,h₁,U₂,h₂,hu⟩ := mem_prod_iff.mp hU
  obtain ⟨U₃,h₃,U₄,h₄,hw⟩ := mem_prod_iff.mp hW
  obtain ⟨t₁,ht₁⟩ := dense_D d r hd (a.1 0) (b.1 0) h₁
  obtain ⟨t₂,ht₂⟩ := dense_D d r hd (a.1 1) (b.1 1) h₂
  obtain ⟨t₃,ht₃⟩ := dense_D d r hd (a.2 0) (b.2 0) h₃
  obtain ⟨t₄,ht₄⟩ := dense_D d r hd (a.2 1) (b.2 1) h₄
  let c : L := (![t₁,t₂],![t₃,t₄])
  refine ⟨c,?_⟩
  rw [show d ∘ c.1 = ![d t₁,d t₂] by ext i; fin_cases i <;> rfl,
      show d ∘ c.2 = ![d t₃,d t₄] by ext i; fin_cases i <;> rfl]
  exact huw (show (((t₁,d t₁),(t₂,d t₂)),((t₃,d t₃),(t₄,d t₄))) ∈ U ×ˢ W from
    ⟨hu (show ((t₁,d t₁),(t₂,d t₂)) ∈ U₁ ×ˢ U₂ from ⟨ht₁,ht₂⟩),
      hw (show ((t₃,d t₃),(t₄,d t₄)) ∈ U₃ ×ˢ U₄ from ⟨ht₃,ht₄⟩)⟩)

lemma diff_node (d : Derivation ℚ ℝ ℝ) (a : L) (z : Z) :
    d ∘ node a z = node (d ∘ a.1,d ∘ a.2) z := by
  ext i; simp [node,Derivation.leibniz]


def vecField (u v : V) (x : V) : V := (area v x) • v - (area u x) • u
def qform (u v : V) (x : V) := (area u x)^2 - (area v x)^2

lemma qval (u v x : V) : area x (vecField u v x) = qform u v x := by
  simp [vecField,area,qform]; ring

lemma map_node (u v : V) (a : L) (z : Z) :
    node (vecField u v a.1,vecField u v a.2) z = vecField u v (node a z) := by
  ext i; simp [node,vecField,area]; ring

def Paint (e : ℝ) (T : Set V) (a : L) (u v : V) :=
  ∀ x ∈ T, block a x nontriv → 0 < e * qform u v x

def Colored (e : ℝ) (T : Set V) (a b : L) :=
  ∀ z ∈ nontriv, ∀ x ∈ T, ∀ t : ℝ, |t| ≤ 1 → node a z = t • x →
    0 < e * area (node a z) (node b z)

lemma colored_of_paint {e : ℝ} {T : Set V} {a : L} {u v : V} (h : Paint e T a u v)
    (ha : 0 < vol a) : Colored e T a (vecField u v a.1,vecField u v a.2) := by
  intro z hz x hx t ht he
  have hn : t ≠ 0 := fun h => node_ne ha hz (by rw [he,h,zero_smul])
  have hp := h x hx ⟨z,hz,t,ht,he⟩
  rw [map_node,qval,he]
  apply lt_of_lt_of_eq (mul_pos (sq_pos_of_ne_zero hn) hp)
  unfold qform
  rw [area_flip u (t • x),area_scale,area_flip x u,area_flip v (t • x),area_scale,area_flip x v]
  ring

lemma colored_near {e : ℝ} {T : Set V} (hc : IsCompact T) {a b : L} (ha : 0 < vol a)
    (h : Colored e T a b) : ∀ᶠ c : L × L in 𝓝 (a,b), Colored e T c.1 c.2 := by
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨s,hs,hs'⟩ := bounded_nodes a ha R
  have hh : ∀ᶠ c : L × L in 𝓝 (a,b), ∀ z ∈ s ∩ nontriv,
      ∀ y ∈ T ×ˢ Icc (-1:ℝ) 1, node c.1 z = y.2 • y.1 →
        0 < e * area (node c.1 z) (node c.2 z) := by
    apply (hs.inter_of_left nontriv).eventually_all.mpr
    intro z hz
    apply (hc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    by_cases H : node a z = y.2 • y.1
    · have hh : Continuous (fun c : (L × L) × (V × ℝ) =>
          e * area (node c.1.1 z) (node c.1.2 z)) := by
        unfold area node; fun_prop
      filter_upwards [(hh.tendsto ((a,b),y)).eventually (lt_mem_nhds
        (h z hz.2 y.1 hy.1 y.2 (abs_le.mpr hy.2) H))] with p hp using fun _ => hp
    · have hh : Continuous (fun c : (L × L) × (V × ℝ) =>
          node c.1.1 z - c.2.2 • c.2.1) := by unfold node; fun_prop
      filter_upwards [(hh.tendsto ((a,b),y)).eventually (eventually_ne_nhds (sub_ne_zero.mpr H))] with p hp using fun e => (hp (sub_eq_zero.mpr e)).elim
  filter_upwards [hh,(continuous_fst.tendsto (a,b)).eventually hs'] with c h1 h2
  intro z hz x hx t ht he
  have hm : z ∈ s := h2 z (by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hR x hx))
  exact h1 z ⟨hm,hz⟩ (x,t) ⟨hx,abs_le.mp ht⟩ he


def Light (d : Derivation ℚ ℝ ℝ) (e : ℝ) (T : Set V) (a : L) :=
  ∀ x ∈ T, block a x nontriv → 0 < e * color d x

lemma colored_light {d : Derivation ℚ ℝ ℝ} {e : ℝ} {T : Set V} {a : L}
    (h : Colored e T a (d ∘ a.1,d ∘ a.2)) : Light d e T a := by
  rintro x hx ⟨z,hz,t,ht,he⟩
  have hh := h z hz x hx t ht he
  rw [← diff_node] at hh
  apply sign_scale (t := t)
  rwa [← he]

lemma paint_both {d : Derivation ℚ ℝ ℝ} {r : ℝ} (hd : d r = 1)
    {T W : Set V} (hc : IsCompact T) (hw : IsCompact W)
    {a : L} {u v : V} (ha : 0 < vol a)
    (h : Paint 1 T a u v) (h' : Paint (-1) W a u v)
    {P : L → Prop} (hP : ∀ᶠ b in 𝓝 a, P b) :
    ∃ b, P b ∧ Light d 1 T b ∧ Light d (-1) W b := by
  let q : L := (vecField u v a.1,vecField u v a.2)
  obtain ⟨b,hb,h₁,h₂⟩ := dense_four d hd a q
    (P := fun x y => P x ∧ Colored 1 T x y ∧ Colored (-1) W x y)
    (((continuous_fst.tendsto (a,q)).eventually hP).and
      ((colored_near hc ha (colored_of_paint h ha)).and
      (colored_near hw ha (colored_of_paint h' ha))))
  exact ⟨b,hb,colored_light h₁,colored_light h₂⟩

def sumV (b : L) := b.1 + b.2
def difV (b : L) := b.1 - b.2
def plusSet (D : Set L) := Prod.fst '' D ∪ Prod.snd '' D
def minusSet (D : Set L) := sumV '' D ∪ difV '' D

lemma cont_sumV : Continuous sumV := continuous_fst.add continuous_snd
lemma cont_difV : Continuous difV := continuous_fst.sub continuous_snd

lemma plus_compact {D : Set L} (h : IsCompact D) : IsCompact (plusSet D) :=
  (h.image continuous_fst).union (h.image continuous_snd)
lemma minus_compact {D : Set L} (h : IsCompact D) : IsCompact (minusSet D) :=
  (h.image cont_sumV).union (h.image cont_difV)

def Pigment (a b : L) (u v : V) :=
  (block a b.1 nontriv → 0 < qform u v b.1) ∧
  (block a b.2 nontriv → 0 < qform u v b.2) ∧
  (block a (sumV b) nontriv → qform u v (sumV b) < 0) ∧
  (block a (difV b) nontriv → qform u v (difV b) < 0)

lemma pigment_exists {a b : L} (hb : 0 < vol b)
    (h : ¬(block a b.1 nontriv ∧ block a b.2 nontriv ∧ block a (sumV b) nontriv)) :
    ∃ u v, Pigment a b u v := by
  have hp : 0 < (area b.1 b.2)^2 := sq_pos_of_ne_zero (abs_pos.mp hb)
  unfold area at hp
  by_cases hu : block a b.1 nontriv
  · by_cases hv : block a b.2 nontriv
    · have he : ¬block a (sumV b) nontriv := fun hs => h ⟨hu,hv,hs⟩
      refine ⟨(2:ℝ) • difV b,b.1,fun _ => ?_,fun _ => ?_,fun e => (he e).elim,fun _ => ?_⟩
      all_goals simp [qform,area,difV]; linarith
    · refine ⟨b.2,(2:ℝ) • b.1,fun _ => ?_,fun e => (hv e).elim,fun _ => ?_,fun _ => ?_⟩
      all_goals simp [qform,area,sumV,difV]; linarith
  · refine ⟨b.1,(2:ℝ) • b.2,fun e => (hu e).elim,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
    all_goals simp [qform,area,sumV,difV]; linarith


lemma pig_near {a b : L} {u v : V} (ha : 0 < vol a) (h : Pigment a b u v) :
    ∀ᶠ p : L × L in 𝓝 (a,b), Pigment p.1 p.2 u v := by
  have hc : Continuous (qform u v) := by unfold qform area; fun_prop
  have helper (f : L → V) (hf : Continuous f) (P : V → Prop) (ho : IsOpen {x | P x})
      (hh : block a (f b) nontriv → P (f b)) :
      ∀ᶠ p : L × L in 𝓝 (a,b), block p.1 (f p.2) nontriv → P (f p.2) := by
    by_cases H : block a (f b) nontriv
    · filter_upwards [((hf.comp continuous_snd).tendsto (a,b)).eventually
        (ho.eventually_mem (hh H))] with z hz using fun _ => hz
    · filter_upwards [((continuous_fst.prodMk (hf.comp continuous_snd)).tendsto
        (a,b)).eventually (no_block_near nontriv ha H)] with z hz using fun e => (hz e).elim
  exact (helper _ continuous_fst _ (isOpen_lt continuous_const hc) h.1).and
    ((helper _ continuous_snd _ (isOpen_lt continuous_const hc) h.2.1).and
    ((helper _ cont_sumV _ (isOpen_lt hc continuous_const) h.2.2.1).and
    (helper _ cont_difV _ (isOpen_lt hc continuous_const) h.2.2.2)))

lemma pig_compact {K : Set L} (hk : IsCompact K) {b : L}
    (h : ∀ a ∈ K, 0 < vol a ∧ ∃ u v, Pigment a b u v) :
    ∃ D ∈ 𝓝 b, ∀ a ∈ K, ∃ u v, Paint 1 (plusSet D) a u v ∧ Paint (-1) (minusSet D) a u v := by
  classical
  have H : ∀ a ∈ K, ∃ U ∈ 𝓝 a, ∃ D ∈ 𝓝 b, ∃ u v, ∀ a ∈ U, ∀ c ∈ D, Pigment a c u v := by
    intro a ha
    obtain ⟨hv,u,v,hp⟩ := h a ha
    have hh := pig_near hv hp
    rw [nhds_prod_eq] at hh
    obtain ⟨U,hU,D,hD,he⟩ := mem_prod_iff.mp hh
    exact ⟨U,hU,D,hD,u,v,fun x hx y hy => he (show (x,y) ∈ U ×ˢ D from ⟨hx,hy⟩)⟩
  choose! U hU D hD u v he using H
  obtain ⟨t,ht,hc⟩ := hk.elim_nhds_subcover U hU
  let E := ⋂ a ∈ t, D a
  refine ⟨E,(biInter_mem t.finite_toSet).mpr (fun a ha => hD a (ht a ha)),?_⟩
  intro a ha
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hc ha)
  have hh (c) (hc : c ∈ E) := he x (ht x hx) a hx' c (mem_iInter₂.mp hc x hx)
  refine ⟨u x,v x,?_,?_⟩
  · rintro _ (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩) ho
    · simpa using (hh c hc).1 ho
    · simpa using (hh c hc).2.1 ho
  · rintro _ (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩) ho
    · simpa using (hh c hc).2.2.1 ho
    · simpa using (hh c hc).2.2.2 ho

def Small (X : Set V) := ∀ x ∈ X, ∀ y ∈ X, |area x y| < 100

structure Chart (D : Set L) (K : Set L) : Prop where
  compact : IsCompact D
  uv : Small (plusSet D)
  s : Small (sumV '' D)
  t : Small (difV '' D)
  cross : ∀ x ∈ plusSet D, ∀ y ∈ minusSet D, area x y ≠ 0 ∧ |area x y| < 100
  paint : ∀ a ∈ K, ∃ u v, Paint 1 (plusSet D) a u v ∧ Paint (-1) (minusSet D) a u v

lemma small_near {f g : L → V} (hf : Continuous f) (hg : Continuous g)
    (b : L) (hh : |area (f b) (g b)| < 100) :
    ∀ᶠ p : L × L in 𝓝 (b,b), |area (f p.1) (g p.2)| < 100 :=
  ((cont_area.comp ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd))).abs.tendsto
    (b,b)).eventually (gt_mem_nhds hh)

lemma cross_near {f g : L → V} (hf : Continuous f) (hg : Continuous g)
    {b : L} (hh : |area (f b) (g b)| = vol b) (hv : 0 < vol b) (hb : vol b < 100) :
    ∀ᶠ p : L × L in 𝓝 (b,b), area (f p.1) (g p.2) ≠ 0 ∧ |area (f p.1) (g p.2)| < 100 := by
  have he := ((cont_area.comp ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd))).abs.tendsto
    (b,b)).eventually (lt_mem_nhds (hv.trans_eq hh.symm))
  exact (he.mono fun _ h => abs_pos.mp h).and (small_near hf hg b (hh.trans_lt hb))

lemma area_self (x : V) : area x x = 0 := by unfold area; ring

lemma get_chart {K : Set L} (hk : IsCompact K) {b : L}
    (hv : 0 < vol b) (hb : vol b < 100)
    (h : ∀ a ∈ K, 0 < vol a ∧ ∃ u v, Pigment a b u v)
    (U : Set L) (hu : U ∈ 𝓝 b) : ∃ D ⊆ U, b ∈ interior D ∧ Chart D K := by
  obtain ⟨E,hE,hp⟩ := pig_compact hk h
  have h₁ : |area b.1 (sumV b)| = vol b := by unfold vol; congr 1; simp [area,sumV]; ring
  have h₂ : |area b.2 (sumV b)| = vol b := by
    rw [area_flip,abs_neg]; unfold vol; congr 1; simp [area,sumV]; ring
  have h₃ : |area b.1 (difV b)| = vol b := by
    rw [area_flip,abs_neg]; unfold vol; congr 1; simp [area,difV]; ring
  have h₄ : |area b.2 (difV b)| = vol b := by
    rw [area_flip,abs_neg]; unfold vol; congr 1; simp [area,difV]; ring
  have self (f : L → V) (hf : Continuous f) := small_near hf hf b
    (by rw [area_self,abs_zero]; norm_num)
  have H := (self _ continuous_fst).and ((self _ continuous_snd).and
    ((small_near continuous_fst continuous_snd b hb).and
    ((self _ cont_sumV).and ((self _ cont_difV).and
    ((cross_near continuous_fst cont_sumV h₁ hv hb).and
    ((cross_near continuous_snd cont_sumV h₂ hv hb).and
    ((cross_near continuous_fst cont_difV h₃ hv hb).and
    (cross_near continuous_snd cont_difV h₄ hv hb))))))))
  rw [nhds_prod_eq] at H
  obtain ⟨M,hm,N,hn,hMN⟩ := mem_prod_iff.mp H
  obtain ⟨D,hD,hi,hd⟩ := box_around
    (P := fun c => c ∈ U ∩ E ∩ (M ∩ N)) (a := b) (inter_mem (inter_mem hu hE) (inter_mem hm hn))
  have A (x) (hx : x ∈ D) (y) (hy : y ∈ D) :=
    hMN (show (x,y) ∈ M ×ˢ N from ⟨(hd x hx).2.1,(hd y hy).2.2⟩)
  refine ⟨D,fun x hx => (hd x hx).1.1,hi,hD,?_,?_,?_,?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact (A x hx y hy).1
    · exact (A x hx y hy).2.2.1
    · rw [area_flip,abs_neg]; exact (A y hy x hx).2.2.1
    · exact (A x hx y hy).2.1
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact (A x hx y hy).2.2.2.1
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact (A x hx y hy).2.2.2.2.1
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact (A x hx y hy).2.2.2.2.2.1
    · exact (A x hx y hy).2.2.2.2.2.2.2.1
    · exact (A x hx y hy).2.2.2.2.2.2.1
    · exact (A x hx y hy).2.2.2.2.2.2.2.2
  · intro a ha
    obtain ⟨u,v,hp,hm⟩ := hp a ha
    have hh : D ⊆ E := fun x hx => (hd x hx).1.2
    exact ⟨u,v,fun x h => hp x (union_subset_union (image_mono hh) (image_mono hh) h),
      fun x h => hm x (union_subset_union (image_mono hh) (image_mono hh) h)⟩


def shaded (A : Set L) (P : Set Z) (x : V) := ∃ a ∈ A, block a x P

lemma shade_closed {A : Set L} (hA : IsCompact A) (ha : ∀ a ∈ A, 0 < vol a) (P : Set Z) :
    IsClosed {x | shaded A P x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hh : ∀ᶠ y in 𝓝 x, ∀ a ∈ A, ¬block a y P := by
    apply hA.eventually_forall_of_forall_eventually
    intro a h
    exact (continuous_swap.tendsto (x,a)).eventually
      (no_block_near P (ha a h) (x := x) (fun e => hx ⟨a,h,e⟩))
  filter_upwards [hh] with y hy
  rintro ⟨a,h,e⟩; exact hy a h e

def Miss (U : Set L) (T : Set V) := {a ∈ U | ∀ x ∈ T, ¬block a x off}

lemma miss_local {a : L} {U : Set L} {T : Set V} (ha : a ∈ interior U) (hv : 0 < vol a)
    (hc : IsCompact T) (h : ∀ x ∈ T, ¬block a x off) : a ∈ interior (Miss U T) :=
  mem_interior_iff_mem_nhds.mpr
    (inter_mem (mem_interior_iff_mem_nhds.mp ha) (no_block_set hc hv h))

lemma split_compact {X : Set V} (hx : IsCompact X) {U W : Set L}
    (h : ∀ p ∈ X, (∃ a, Fits p a ∧ a ∈ interior U) ∨ ∃ a, Fits p a ∧ a ∈ interior W) :
    ∃ A B : Set V, IsCompact A ∧ IsCompact B ∧ X = A ∪ B ∧ Spans A U ∧ Spans B W := by
  have empty (Y) : Spans ∅ Y := by simp [Spans]
  have un {A B : Set V} {Y} (h : Spans A Y) (k : Spans B Y) : Spans (A ∪ B) Y := by
    simpa using spans_union h k
  refine patch_induction hx (fun X => ∃ A B : Set V, IsCompact A ∧ IsCompact B ∧
    X = A ∪ B ∧ Spans A U ∧ Spans B W)
    ⟨∅,∅,isCompact_empty,isCompact_empty,by simp,empty _,empty _⟩ ?_ ?_
  · rintro _ _ _ ⟨A,B,hA,hB,rfl,h1,h2⟩ _ _ _ ⟨C,D,hC,hD,rfl,h3,h4⟩
    exact ⟨A ∪ C,B ∪ D,hA.union hC,hB.union hD,by ac_rfl,un h1 h3,un h2 h4⟩
  · intro p hp
    rcases h p hp with ⟨a,ha,hb⟩|⟨a,ha,hb⟩
    · obtain ⟨A,hA,hc,hn,hs⟩ := spans_local hx ha hb
      exact ⟨A,hA,hc,hn,A,∅,hc,isCompact_empty,by simp,hs,empty _⟩
    · obtain ⟨A,hA,hc,hn,hs⟩ := spans_local hx ha hb
      exact ⟨A,hA,hc,hn,∅,A,isCompact_empty,hc,by simp,empty _,hs⟩

lemma split_chart {X : Set V} (hx : IsCompact X) {U : Set L} (hu : Spans X U)
    {D K : Set L} (h : Chart D K) :
    ∃ A B : Set V, IsCompact A ∧ IsCompact B ∧ X = A ∪ B ∧
      Spans A (Miss U (minusSet D)) ∧ Spans B (Miss U (plusSet D)) := by
  apply split_compact hx
  intro p hp
  obtain ⟨a,ha,hb⟩ := hu p hp
  have hv : 0 < vol a := by rw [ha.2]; norm_num
  by_cases h1 : ∃ x ∈ plusSet D, block a x off
  · obtain ⟨x,hx,hu⟩ := h1
    refine Or.inl ⟨a,ha,miss_local hb hv (minus_compact h.compact) ?_⟩
    intro y hy he
    obtain ⟨hne,hlt⟩ := h.cross x hx y hy
    exact hlt.not_ge (ha.2.ge.trans (line_vol hv (fun _ hz => off_ne hz) hu he hne))
  · push Not at h1
    exact Or.inr ⟨a,ha,miss_local hb hv (plus_compact h.compact) h1⟩

def Clear (O F : Set L) (x : V) := ¬shaded O nontriv x ∧ ¬shaded F off x

def Breaks (D O F : Set L) := ∀ b ∈ D,
    Clear O F b.1 ∨ Clear O F b.2 ∨ Clear O F (sumV b) ∨ Clear O F (difV b)

def ClashFree (T : Set L) (O : Set L) (a b : L) := ∀ x ∈ T,
  (¬shaded O nontriv (sumV x) ∧ ¬block a (sumV x) off) ∨
  (¬shaded O nontriv (difV x) ∧ ¬block b (difV x) off)

lemma clash_open {T O : Set L} (ht : IsCompact T) (ho : IsCompact O)
    (ho' : ∀ a ∈ O, 0 < vol a) {a b : L} (ha : 0 < vol a) (hb : 0 < vol b)
    (h : ClashFree T O a b) : ∀ᶠ c : L × L in 𝓝 (a,b), ClashFree T O c.1 c.2 := by
  have hs := (shade_closed ho ho' nontriv).isOpen_compl
  apply ht.eventually_forall_of_forall_eventually
  intro x hx
  rcases h x hx with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hc : Continuous (fun z : (L × L) × L => (z.1.1,sumV z.2)) :=
      continuous_fst.fst.prodMk (cont_sumV.comp continuous_snd)
    filter_upwards [(hc.tendsto ((a,b),x)).eventually (no_block_near off ha h2),
      ((cont_sumV.comp continuous_snd).tendsto ((a,b),x)).eventually
        (hs.eventually_mem (show sumV x ∈ _ from h1))] with z hz hz' using Or.inl ⟨hz',hz⟩
  · have hc : Continuous (fun z : (L × L) × L => (z.1.2,difV z.2)) :=
      continuous_fst.snd.prodMk (cont_difV.comp continuous_snd)
    filter_upwards [(hc.tendsto ((a,b),x)).eventually (no_block_near off hb h2),
      ((cont_difV.comp continuous_snd).tendsto ((a,b),x)).eventually
        (hs.eventually_mem (show difV x ∈ _ from h1))] with z hz hz' using Or.inr ⟨hz',hz⟩

lemma choose_signs {X : Set V} (hx : IsCompact X) {U : Set L} (hu : Spans X U)
    {D K : Set L} (h : Chart D K) {O : Set L} (ho : IsCompact O)
    (ho' : ∀ a ∈ O, 0 < vol a) {d : Derivation ℚ ℝ ℝ} {r : ℝ} (hd : d r = 1)
    (hs : ∀ a ∈ O, Light d 1 (plusSet D) a ∧ Light d (-1) (minusSet D) a) :
    ∃ F ⊆ U, IsCompact F ∧ Holds X F ∧ (∀ a ∈ F, vol a = 100) ∧ Breaks D O F := by
  obtain ⟨A,B,hA,hB,rfl,hUA,hUB⟩ := split_chart hx hu h
  obtain ⟨Y,hy,hY,hy'⟩ := lock hA hUA (plus_compact h.compact) h.uv hd one_ne_zero
  have hvol (a) (ha : a ∈ Y) : vol a = 100 := (hy' a ha).2.1
  let S := {v | shaded O nontriv v} ∪ {v | shaded Y off v}
  have hS : IsClosed S := (shade_closed ho ho' _).union
    (shade_closed hy (fun a ha => by rw [hvol a ha]; norm_num) _)
  let T := D ∩ (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' S)
  have hT : IsCompact T := h.compact.inter_right
    ((hS.preimage continuous_fst).inter (hS.preimage continuous_snd))
  have pos (x) (hx : x ∈ plusSet D) (h : x ∈ S) : 0 < color d x := by
    rcases h with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
    · simpa using (hs a ha).1 x hx he
    · simpa using (hy' a ha).2.2 x hx he
  have neg (x) (hx : x ∈ minusSet D) (h : shaded O nontriv x) : color d x < 0 := by
    obtain ⟨a,ha,he⟩ := h
    simpa using (hs a ha).2 x hx he
  have alt (x) (hx : x ∈ T) : 0 < color d (sumV x) ∨ 0 < color d (difV x) := by
    have h1 := pos x.1 (Or.inl ⟨x,hx.1,rfl⟩) hx.2.1
    have h2 := pos x.2 (Or.inr ⟨x,hx.1,rfl⟩) hx.2.2
    unfold sumV difV
    by_contra! H
    linarith [color_quad d x.1 x.2]
  obtain ⟨M,hm,hc,hM,hj,hv⟩ := two_signs hB hUB
    (h.compact.image cont_sumV) (h.compact.image cont_difV) h.s h.t hd (ClashFree T O)
    (by
      intro a _ b _ va vb ha hb
      apply clash_open hT ho ho' (by rw [va];norm_num) (by rw [vb];norm_num)
      intro x hx
      rcases alt x hx with H|H
      · have hm : sumV x ∈ sumV '' D := ⟨x,hx.1,rfl⟩
        exact Or.inl ⟨fun e => (neg _ (Or.inl hm) e).not_ge H.le,
          fun e => by linarith [ha (sumV x) hm e]⟩
      · have hm : difV x ∈ difV '' D := ⟨x,hx.1,rfl⟩
        exact Or.inr ⟨fun e => (neg _ (Or.inr hm) e).not_ge H.le,
          fun e => by linarith [hb (difV x) hm e]⟩)
  have iy (a) (ha : a ∈ Y) := interior_subset (hy' a ha).1
  refine ⟨Y ∪ M,union_subset (fun a ha => (iy a ha).1) (fun a ha => (hm ha).1),
    hy.union hc,?_,?_,?_⟩
  · rintro p (hp|hp)
    · obtain ⟨a,ha,hf⟩ := hY p hp; exact ⟨a,Or.inl ha,hf⟩
    · obtain ⟨a,ha,hf⟩ := hM p hp; exact ⟨a,Or.inr ha,hf⟩
  · rintro a (ha|ha)
    · exact hvol a ha
    · exact hv a ha
  intro b hb
  have p1 (x) (hx : x ∈ plusSet D) (he : ¬Clear O (Y ∪ M) x) : x ∈ S := by
    by_cases H : shaded O nontriv x
    · exact Or.inl H
    have hn : shaded (Y ∪ M) off x := by by_contra n; exact he ⟨H,n⟩
    obtain ⟨a,ha,hq⟩ := hn
    exact ha.elim (fun h => Or.inr ⟨a,h,hq⟩) (fun h => ((hm h).2 x hx hq).elim)
  by_contra! H
  have h1 : b ∈ T := ⟨hb,p1 _ (Or.inl ⟨b,hb,rfl⟩) H.1,p1 _ (Or.inr ⟨b,hb,rfl⟩) H.2.1⟩
  have p2 (x) (hx : x ∈ minusSet D) (he : ¬ Clear O (Y ∪ M) x)
      (hn : ¬shaded O nontriv x) : shaded M off x := by
    have hh : shaded (Y ∪ M) off x := by by_contra n; exact he ⟨hn,n⟩
    obtain ⟨a,ha,hq⟩ := hh
    exact ha.elim (fun h => ((iy a h).2 x hx hq).elim) (fun h => ⟨a,h,hq⟩)
  have s : sumV b ∈ minusSet D := Or.inl ⟨b,hb,rfl⟩
  have t : difV b ∈ minusSet D := Or.inr ⟨b,hb,rfl⟩
  have ne : M.Nonempty := by
    rcases alt b h1 with h|h
    · obtain ⟨a,ha,_⟩ := p2 _ s H.2.2.1 fun e => (neg _ s e).not_ge h.le
      exact ⟨a,ha⟩
    · obtain ⟨a,ha,_⟩ := p2 _ t H.2.2.2 fun e => (neg _ t e).not_ge h.le
      exact ⟨a,ha⟩
  have aux (x) (hx : x ∈ minusSet D) (he : ¬ Clear O (Y ∪ M) x) :
      ∃ a ∈ M, ¬(¬shaded O nontriv x ∧ ¬block a x off) := by
    by_cases hh : shaded O nontriv x
    · obtain ⟨a,ha⟩ := ne; exact ⟨a,ha,fun h => h.1 hh⟩
    · obtain ⟨a,ha,e⟩ := p2 _ hx he hh
      exact ⟨a,ha,fun h => h.2 e⟩
  obtain ⟨a,ha,hsa⟩ := aux _ s H.2.2.1
  obtain ⟨c,hc',htc⟩ := aux _ t H.2.2.2
  exact (hj a ha c hc' b h1).elim hsa htc


def Rays (D : Set L) := plusSet D ∪ minusSet D

def Spare (D : Set L) := ∀ b ∈ D, 0 < vol b ∧
  ∃ t : ℝ, 1 < t ∧ ∀ y ∈ Rays D,
    t * |area b.1 y| < 100 ∧ |area y b.2| < t * vol b

lemma spare_near {b : L} (hv : 0 < vol b) (hb : vol b < 100) :
    ∃ U ∈ 𝓝 b, ∀ D ⊆ U, Spare D := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show (1:ℝ) < 100/vol b by
    rw [lt_div_iff₀ hv,one_mul]; exact hb)
  rw [lt_div_iff₀ hv] at ht'
  have hp : vol b < t * vol b := by nlinarith
  let P (x : L) (y : V) := t * |area x.1 y| < 100 ∧ |area y x.2| < t * vol x
  have hh (f : L → V) (hc : Continuous f) (h : P b (f b)) :
      ∀ᶠ z : L × L in 𝓝 (b,b), P z.1 (f z.2) := by
    have ho : IsOpen {z : L × L | P z.1 (f z.2)} := by
      have h₁ : Continuous (fun z : L × L => t * |area z.1.1 (f z.2)|) := by
        unfold area; fun_prop
      have h₂ : Continuous (fun z : L × L => |area (f z.2) z.1.2|) := by
        unfold area; fun_prop
      exact (isOpen_lt h₁ continuous_const).inter
        (isOpen_lt h₂ (continuous_const.mul (cont_vol.comp continuous_fst)))
    exact ho.mem_nhds h
  have h1 : P b b.1 := by unfold P; rw [area_self,abs_zero,mul_zero]; exact ⟨by norm_num,hp⟩
  have h2 : P b b.2 := by unfold P; rw [area_self,abs_zero]; exact ⟨ht',hv.trans hp⟩
  have h3 : P b (sumV b) := by
    unfold P
    rw [show area b.1 (sumV b) = area b.1 b.2 by simp [area,sumV];ring,
      show area (sumV b) b.2 = area b.1 b.2 by simp [area,sumV];ring]
    exact ⟨ht',hp⟩
  have h4 : P b (difV b) := by
    unfold P
    rw [show area b.1 (difV b) = -area b.1 b.2 by simp [area,difV];ring,abs_neg,
      show area (difV b) b.2 = area b.1 b.2 by simp [area,difV];ring]
    exact ⟨ht',hp⟩
  have H := (hh _ continuous_fst h1).and ((hh _ continuous_snd h2).and
    ((hh _ cont_sumV h3).and (hh _ cont_difV h4)))
  rw [nhds_prod_eq] at H
  obtain ⟨M,hm,N,hn,hMN⟩ := mem_prod_iff.mp H
  refine ⟨M ∩ N ∩ {c | 0 < vol c},inter_mem (inter_mem hm hn)
    (cont_vol.continuousAt.eventually (lt_mem_nhds hv)),?_⟩
  intro D hd x hx
  have h (y) (hy : y ∈ D) :=
    hMN (show (x,y) ∈ M ×ˢ N from ⟨(hd hx).1.1,(hd hy).1.2⟩)
  refine ⟨(hd hx).2,t,ht,?_⟩
  rintro _ ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩))
  · exact (h y hy).1
  · exact (h y hy).2.1
  · exact (h y hy).2.2.1
  · exact (h y hy).2.2.2

def Entire (g : StarBody 2) (a : L) :=
  ∀ z : Z, z ≠ 0 → 1 < g.gauge (node a z)

lemma entire_of_safe {g : StarBody 2} {a : L} (hs : safe g a) (hp : 1 < g.gauge a.1) :
    Entire g a := by
  intro z hz
  by_cases h : z 1 = 0
  · have hn : z 0 ≠ 0 := fun e => hz (by rw [single_line z h,e];simp)
    have : (1:ℝ) ≤ |(z 0:ℝ)| := by
      have := abs_pos.mpr hn
      exact_mod_cast (show 1 ≤ |z 0| by omega)
    simp only [node,h,Int.cast_zero,zero_smul,add_zero,g.homogeneous]
    nlinarith
  exact hs z h

lemma base_spare {g : StarBody 2} (hg : Ready g) (p y : V)
    (hp : 1 < g.gauge p) (hy : 0 < |area p y|) (T : Set V)
    (ht : ∀ x ∈ T, |area p x| < 100 ∧ |area x y| < |area p y|) :
    ∃ a, vol a = 100 ∧ Entire g a ∧ ∀ x ∈ T, ¬block a x nontriv := by
  obtain ⟨q,hv,hs⟩ := hg.2.2.2 p (hp.le.trans (hg.2.1 _))
  refine ⟨(p,q),hv,entire_of_safe hs hp,?_⟩
  rintro x hx ⟨z,hz,t,h1,e⟩
  have he : area p (node (p,q) z) = (z 1 : ℝ) * area p q := by
    simp [node,area]; ring
  have hz1 : z 1 = 0 := by
    by_contra hn
    have hh : (1:ℝ) ≤ |(z 1:ℝ)| := by
      have := abs_pos.mpr hn
      exact_mod_cast (show 1 ≤ |z 1| by omega)
    rw [e,area_flip,area_scale,area_flip x,mul_neg,neg_neg] at he
    have H := congrArg abs he
    rw [abs_mul,abs_mul, show |area p q| = 100 from hv] at H
    exact (ht x hx).1.not_ge (by nlinarith [abs_nonneg (area p x)])
  have hn : z 0 ≠ 0 := fun h => hz (by rw [single_line z hz1,h];simp)
  have hh : (1:ℝ) ≤ |(z 0:ℝ)| := by
    have := abs_pos.mpr hn
    exact_mod_cast (show 1 ≤ |z 0| by omega)
  simp only [node,hz1,Int.cast_zero,zero_smul,add_zero] at e
  have H := congrArg (fun w => |area w y|) e
  rw [area_scale,area_scale,abs_mul,abs_mul] at H
  exact (ht x hx).2.not_ge (by nlinarith [abs_nonneg (area x y)])


def BasisZ (z w : Z) := z 0 * w 1 - z 1 * w 0 = 1
def move (z w : Z) (a : L) : L := (node a z,node a w)
def undo (z w : Z) := move (![w 1,-z 1]) (![-w 0,z 0])

lemma undo_basis {z w : Z} (h : BasisZ z w) : BasisZ ![w 1,-z 1] ![-w 0,z 0] := by
  simp [BasisZ]; unfold BasisZ at h; linarith

lemma undo_move {z w : Z} (h : BasisZ z w) (a : L) : undo z w (move z w a) = a := by
  have hr : (z 0:ℝ) * w 1 - (z 1:ℝ) * w 0 = 1 := by unfold BasisZ at h; exact_mod_cast h
  ext i <;> simp [move,undo,node] <;> first
    | linear_combination a.1 i * hr
    | linear_combination a.2 i * hr

lemma move_vol {z w : Z} (h : BasisZ z w) (a : L) : vol (move z w a) = vol a := by
  unfold vol move BasisZ at *
  dsimp only
  rw [area_node,h,Int.cast_one,one_mul]

lemma move_cont (z w : Z) : Continuous (move z w) := (cont_node z).prodMk (cont_node w)

lemma move_node (z w u : Z) (a : L) :
    node (move z w a) u = node a (u 0 • z + u 1 • w) := by
  ext i; simp [node, move];ring

lemma entire_move {a : L} {g : StarBody 2} {z w} (h : BasisZ z w)
    (ha : 0 < vol a) (he : Entire g a) : Entire g (move z w a) := by
  intro u hu
  rw [move_node]
  apply he
  intro eq
  apply node_ne (a := move z w a) (by rw [move_vol h]; exact ha) hu
  rw [move_node,eq];simp [node]

lemma primitive (z : Z) (hz : z ≠ 0) :
    ∃ u w, BasisZ u w ∧ ∃ n : ℤ, 0 < n ∧ z = n • u := by
  let n : ℤ := (Int.gcd (z 0) (z 1) : ℤ)
  obtain ⟨a,ha⟩ : n ∣ z 0 := Int.gcd_dvd_left ..
  obtain ⟨b,hb⟩ : n ∣ z 1 := Int.gcd_dvd_right ..
  have hn : (0:ℤ) < n := by
    have h : n ≠ 0 := by
      intro h
      apply hz; ext i; fin_cases i <;> simp [ha,hb,h]
    exact lt_of_le_of_ne (by unfold n; positivity) (Ne.symm h)
  let r := Int.gcdA (z 0) (z 1)
  let s := Int.gcdB (z 0) (z 1)
  have e : n = z 0*r + z 1*s := Int.gcd_eq_gcd_ab ..
  refine ⟨![a,b],![-s,r],?_,n,hn,?_⟩
  · rw [ha,hb] at e
    unfold BasisZ; simp
    apply mul_left_cancel₀ hn.ne'
    linarith
  · ext i; fin_cases i <;> simp [ha,hb]

lemma primitive_near {a : L} (ha : 0 < vol a) {v : V} (hv : v ≠ 0)
    {P : V → Prop} (hp : ∀ᶠ x in 𝓝 v, P x) :
    ∃ z w : Z, BasisZ z w ∧ ∃ t : ℝ, 0 < t ∧ P (t • node a z) := by
  let c := area v a.2 / area a.1 a.2
  let d := area a.1 v / area a.1 a.2
  let f (x : ℝ × ℝ) := x.1 • a.1 + x.2 • a.2
  have hn : area a.1 a.2 ≠ 0 := abs_pos.mp ha
  have he : f (c,d) = v := by
    ext i
    fin_cases i <;> simp [f,c,d] <;> field_simp <;> unfold area <;> ring
  have hc : Continuous f := by unfold f; fun_prop
  have H := (hc.tendsto (c,d)).eventually (show ∀ᶠ x in 𝓝 (f (c,d)), P x ∧ x ≠ 0 by
    rw [he]; exact hp.and (eventually_ne_nhds hv))
  rw [nhds_prod_eq] at H
  obtain ⟨U,hU,W,hW,he⟩ := mem_prod_iff.mp H
  obtain ⟨p,hp⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_interior (s := U))
    ⟨_,mem_interior_iff_mem_nhds.mpr hU⟩
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_interior (s := W))
    ⟨_,mem_interior_iff_mem_nhds.mpr hW⟩
  have H := he (show ((p:ℝ),(q:ℝ)) ∈ U ×ˢ W from ⟨interior_subset hp, interior_subset hq⟩)
  change P (f (p,q)) ∧ f (p,q) ≠ 0 at H
  let m : Z := ![p.num * q.den,q.num * p.den]
  let u : ℝ := (p.den:ℝ) * q.den
  have hp0 : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.den_ne_zero
  have hq0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have e : u⁻¹ • node a m = f (p,q) := by
    ext i
    simp [node,m,u,f]
    rw [Rat.cast_def p,Rat.cast_def q]
    field_simp
  have hm : m ≠ 0 := by
    intro h; apply H.2; rw [← e,h];simp [node]
  obtain ⟨z,w,hz,n,hn,ez⟩ := primitive m hm
  refine ⟨z,w,hz,u⁻¹*n, by unfold u; positivity,?_⟩
  rw [← e,ez] at H
  have ee : u⁻¹ • node a (n • z) = (u⁻¹ * n) • node a z := by
    ext i;simp [node];ring
  rw [← ee]; exact H.1


lemma area_combo (v w : V) (a b c d : ℝ) :
    area (a • v + b • w) (c • v + d • w) = (a*d-b*c) * area v w := by
  simp [area];ring

def align (v w y x : V) :=
  (area x w / area y w) • v + (area y x / area v w) • w

lemma aligned (v w : V) (h : area v w ≠ 0) (x : V) : align v w v x = x := by
  ext i; fin_cases i <;> simp [align] <;> field_simp <;> unfold area <;> ring

lemma align_det (v w y : V) (hv : area v w ≠ 0) (hy : area y w ≠ 0) (x z : V) :
    area (align v w y x) (align v w y z) = area x z := by
  unfold align
  rw [area_combo]
  field_simp
  unfold area
  ring

lemma align_node (v w y : V) (a : L) (z : Z) :
    node (align v w y a.1,align v w y a.2) z = align v w y (node a z) := by
  ext i
  simp [align,area,node,div_eq_mul_inv]
  ring

lemma aimed {a : L} (ha : vol a = 100) (U : Set L) (hu : U ∈ 𝓝 a)
    {v : V} (hv : v ≠ 0) :
    ∃ z w : Z, BasisZ z w ∧ ∃ t : ℝ, 0 < t ∧
      ∃ q, vol (t • v,q) = 100 ∧ undo z w (t • v,q) ∈ interior U := by
  obtain ⟨d,hd⟩ : ∃ d : V, area v d ≠ 0 := by
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun e => hv (by ext i;fin_cases i <;> simp [h,e])
      exact ⟨axis,by simp [area,axis,h1]⟩
    · exact ⟨topV,by simp [area,topV,h]⟩
  let f (y : V) : L := (align v d y a.1,align v d y a.2)
  have hc : ContinuousAt f v := by unfold f align area; unfold area at hd; fun_prop
  have he : f v = a := by simp [f,aligned v d hd]
  have HH : ∀ᶠ y in 𝓝 v, area y d ≠ 0 ∧ f y ∈ interior U := by
    have hh : Continuous (fun y => area y d) := by unfold area; fun_prop
    exact (hh.continuousAt.eventually_ne hd).and (hc.eventually
      (isOpen_interior.eventually_mem (he.symm ▸ mem_interior_iff_mem_nhds.mpr hu :
        f v ∈ interior U)))
  obtain ⟨z,w,hb,t,ht,h1,h2⟩ := primitive_near (by linarith : 0 < vol a) hv HH
  let y := t • node a z
  have h3 : node (f y) z = t⁻¹ • v := by
    rw [show node (f y) z = _ from align_node v d y a z]
    have hy : area (node a z) d ≠ 0 := by
      rw [area_scale] at h1
      exact right_ne_zero_of_mul h1
    unfold align y
    rw [area_scale, area_scale, area_self, mul_zero,zero_div,zero_smul,add_zero]
    congr 1
    field_simp
  refine ⟨z,w,hb,t⁻¹,inv_pos.mpr ht,node (f y) w,?_,?_⟩
  · rw [← h3]
    change vol (move z w (f y)) = _
    rw [move_vol hb]
    unfold f vol
    dsimp only
    rw [align_det _ _ _ hd h1]
    exact ha
  · rw [← h3]
    change undo z w (move z w (f y)) ∈ _
    rw [undo_move hb]; exact h2

def extendible (U : Set L) (p : V) :=
  ∃ q, vol (p,q) = 100 ∧
    ∀ g : StarBody 2, (∀ a ∈ U, Entire g a) → safe g (p,q)

lemma large_seq {a : L} (ha : vol a = 100) {U : Set L} (hu : U ∈ 𝓝 a)
    {p : ℕ → V} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {v : V} (hv : v ≠ 0)
    (h : Tendsto (fun n => (s n)⁻¹ • p n) atTop (𝓝 v)) :
    ∀ᶠ n in atTop, extendible U (p n) := by
  obtain ⟨z,w,hb,t,ht,q,hv',hi⟩ := aimed ha U hu hv
  let k (n) : ℤ := ⌊s n / t⌋
  have hk : Tendsto (fun n => (k n:ℝ) / s n) atTop (𝓝 t⁻¹) := by
    have hlo : Tendsto (fun n => t⁻¹ - (s n)⁻¹) atTop (𝓝 t⁻¹) := by
      simpa using (tendsto_const_nhds (x := t⁻¹)).sub hs.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
      have e := Int.lt_floor_add_one (s n / t)
      unfold k
      rw [le_div_iff₀ hn,sub_mul,inv_mul_cancel₀ hn.ne',mul_comm t⁻¹,← div_eq_mul_inv]
      linarith
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
      rw [div_le_iff₀ hn,mul_comm,← div_eq_mul_inv]
      exact Int.floor_le _
  let c n := ((k n:ℝ))⁻¹ • p n
  have hc : Tendsto c atTop (𝓝 (t • v)) := by
    have H := (hk.inv₀ (inv_ne_zero ht.ne')).smul h
    rw [inv_inv] at H
    apply H.congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]
  have hq : area (t • v) q ≠ 0 := abs_pos.mp (show 0 < vol (t • v,q) by linarith)
  let d n := (area (t • v) q / area (c n) q) • q
  have hac := (show Continuous (fun x : V => area x q) by unfold area; fun_prop).continuousAt.tendsto.comp hc
  have hd : Tendsto d atTop (𝓝 q) := by
    simpa [d, Function.comp_def,hq] using
      ((tendsto_const_nhds (x := area (t • v) q)).div hac hq).smul
        (tendsto_const_nhds (x := q))
  have hk' : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
    have h' := hs.atTop_div_const ht
    apply tendsto_atTop.2
    intro M
    filter_upwards [h'.eventually (eventually_ge_atTop (M+1))] with n hn
    change M + 1 ≤ s n / t at hn
    unfold k
    linarith [Int.lt_floor_add_one (s n / t)]
  let b (n) : L := (c n - (k n:ℝ)⁻¹ • d n,d n)
  have hh : Tendsto b atTop (𝓝 (t • v,q)) := by
    simpa [b] using (hc.sub (hk'.inv_tendsto_atTop.smul hd)).prodMk_nhds hd
  have hcont : Continuous (undo z w) := move_cont _ _
  filter_upwards [hh.eventually (hcont.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hi)),
    hk'.eventually (eventually_gt_atTop 0), hac.eventually (eventually_ne_nhds hq)]
    with n hn hn' hn''
  change area (c n) q ≠ 0 at hn''
  have he : area (c n) (d n) = area (t • v) q := by
    unfold d
    rw [area_flip,area_scale,area_flip q,mul_neg,neg_neg,div_mul_cancel₀ _ hn'']
  let u : Z := ![k n,1]
  let r : Z := ![-1,0]
  have hub : BasisZ u r := by simp [BasisZ,u,r]
  have hmove : move u r (b n) = (p n,-(b n).1) := by
    have hmul : (k n:ℝ) • c n = p n := smul_inv_smul₀ hn'.ne' _
    simp [move,node,u,r,b,smul_sub,hmul,smul_inv_smul₀ hn'.ne']
    abel
  have hvol : vol (b n) = 100 := by
    have hA : area (b n).1 (b n).2 = area (c n) (d n) := by simp [b,area]; ring
    rw [vol,hA,he]; exact hv'
  refine ⟨-(b n).1,by rw [← hmove,move_vol hub,hvol],?_⟩
  intro g hg
  have hh' : Entire g (b n) := by
    have eu := hg _ hn
    have h0 : 0 < vol (undo z w (b n)) := by rw [undo,move_vol (undo_basis hb),hvol];norm_num
    have ee := entire_move hb h0 eu
    have hb' := undo_basis hb
    have em := undo_move hb' (b n)
    have ep : move z w (undo z w (b n)) = b n := by
      have l : (![(![-w 0,z 0] : Z) 1,-(![w 1,-z 1] : Z) 1] : Z) = z := by
        ext i;fin_cases i <;> simp
      have r' : (![-(![-w 0,z 0] : Z) 0,(![w 1,-z 1] : Z) 0] : Z) = w := by
        ext i;fin_cases i <;> simp
      unfold undo at em
      rw [l,r'] at em
      exact em
    rwa [ep] at ee
  rw [← hmove]
  exact fun i h => entire_move hub (by rw [hvol];norm_num) hh' i (off_ne h)

lemma all_large {a : L} (ha : vol a = 100) {U : Set L} (hu : U ∈ 𝓝 a) :
    ∃ R : ℝ, ∀ p : V, R < ‖p‖ → extendible U p := by
  by_contra! h
  choose p hn hp using fun n : ℕ => h (n:ℝ)
  have ht : Tendsto (fun n => ‖p n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hn n).le) tendsto_natCast_atTop_atTop
  have hs : ∀ n, ‖p n‖⁻¹ • p n ∈ Metric.sphere (0:V) 1 := by
    intro n
    have hv : 0 < ‖p n‖ := lt_of_le_of_lt (Nat.cast_nonneg _) (hn n)
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  obtain ⟨v,hv,f,hf,hlim⟩ := (isCompact_sphere (0:V) 1).tendsto_subseq hs
  have hv' : v ≠ 0 := by intro e; simp [e] at hv
  obtain ⟨n,he⟩ := (large_seq ha hu (p := p ∘ f) (ht.comp hf.tendsto_atTop) hv' hlim).exists
  exact hp (f n) he


def lowMin (g h : StarBody 2) : StarBody 2 where
  gauge v := min (g.gauge v) (h.gauge v)
  continuous := g.continuous.min h.continuous
  nonnegative v := le_min (g.nonnegative v) (h.nonnegative v)
  homogeneous t v := by rw [g.homogeneous,h.homogeneous,mul_min_of_nonneg _ _ (abs_nonneg _)]

lemma reg_min {g h : StarBody 2} (hg : regular g) (hh : regular h) : regular (lowMin g h) := by
  obtain ⟨a,ha,h1⟩ := hg
  obtain ⟨b,hb,h2⟩ := hh
  refine ⟨min a b,lt_min ha hb,fun v => le_min ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg v)).trans (h1 v)
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg v)).trans (h2 v)

def Zone (g : StarBody 2) (n : ℕ) (x : V) :=
  g.gauge x < 2 * tol n * ‖x‖ ∧ x 0 ≠ 0

def ridge (x : V) (r : ℝ) (v : V) :=
    max (‖v‖ - ‖x‖ - r) (|area v x| - r)

lemma ridge_pos {a : L} {x : V} {P : Set Z} (h : ¬block a x P)
    (z) (hz : z ∈ P) (hx : x ≠ 0) : 0 < ridge x 0 (node a z) := by
  by_cases he : area x (node a z) = 0
  · obtain ⟨t,ht⟩ := parallel hx he
    have h1 : 1 < |t| := lt_of_not_ge fun h1 => h ⟨z,hz,t,h1,ht⟩
    refine lt_of_lt_of_le ?_ (le_max_left ..)
    rw [ht,norm_smul,Real.norm_eq_abs,sub_zero]
    exact sub_pos.mpr (lt_mul_of_one_lt_left (norm_pos_iff.mpr hx) h1)
  · refine lt_of_lt_of_le ?_ (le_max_right ..)
    rw [area_flip,abs_neg,sub_zero]; exact abs_pos.mpr he

lemma ridge_all {A : Set L} (ha : IsCompact A) (hpos : ∀ a ∈ A, 0 < vol a)
    {x : V} (hx : x ≠ 0) {P : Set Z} (hs : ¬shaded A P x) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ a ∈ A, ∀ z ∈ P, 0 < ridge x r (node a z) := by
  apply ha.eventually_forall_of_forall_eventually
  intro a h
  obtain ⟨s,hf,hn⟩ := bounded_nodes a (hpos a h) (‖x‖+1)
  have he : ∀ᶠ y : ℝ × L in 𝓝 (0,a), ∀ z ∈ s ∩ P, 0 < ridge x y.1 (node y.2 z) := by
    apply (hf.inter_of_left P).eventually_all.mpr
    intro z hz
    have hc : Continuous (fun y : ℝ × L => ridge x y.1 (node y.2 z)) := by
      unfold ridge area node
      fun_prop
    exact (hc.tendsto (0,a)).eventually
      (lt_mem_nhds (ridge_pos (a := a) (P := P) (fun hb => hs ⟨a,h,hb⟩) z hz.2 hx))
  filter_upwards [he,(continuous_snd.tendsto ((0:ℝ),a)).eventually hn,
    (continuous_fst.tendsto ((0:ℝ),a)).eventually (gt_mem_nhds zero_lt_one)]
    with y hy hn' hr
  intro z hz
  by_cases hw : ‖node y.2 z‖ ≤ ‖x‖ + 1
  · exact hy z ⟨hn' z hw,hz⟩
  · refine lt_of_lt_of_le ?_ (le_max_left ..)
    change y.1 < 1 at hr
    linarith

def cutter (g : StarBody 2) (n : ℕ) (x : V) (r : ℝ) (hr : 0 < r) : StarBody 2 where
  gauge v := max (max (‖v‖ / (‖x‖+r)) (|area v x| / r))
    (g.gauge v + (g.gauge v - 2*tol n*‖v‖)/r)
  continuous := by have := g.continuous; unfold area; fun_prop
  nonnegative v := le_trans (le_trans (by positivity) (le_max_left ..)) (le_max_left ..)
  homogeneous t v := by
    rw [norm_smul, Real.norm_eq_abs,area_scale,abs_mul,g.homogeneous]
    simp only [mul_max_of_nonneg _ _ (abs_nonneg t)]
    congr 2 <;> ring

lemma reg_cut (g : StarBody 2) (n : ℕ) (x : V) (r : ℝ) (hr : 0 < r) :
    regular (cutter g n x r hr) := by
  refine ⟨(‖x‖+r)⁻¹, by positivity, fun v => ?_⟩
  rw [inv_mul_eq_div]
  exact le_trans (le_max_left ..) (le_max_left ..)

lemma cut_ridge {x v : V} {r : ℝ} (hr : 0 < r) (h : 0 < ridge x r v)
    (g : StarBody 2) (n : ℕ) : 1 < (cutter g n x r hr).gauge v := by
  apply lt_of_lt_of_le _ (le_max_left ..)
  rw [lt_max_iff, lt_div_iff₀ (by positivity),lt_div_iff₀ hr]
  rcases lt_max_iff.mp h with h|h
  · left;linarith
  · right;linarith


structure Cap (g k : StarBody 2) (n : ℕ) (O F : Set L) : Prop where
  reg : regular k
  tight : ∀ x, 2 * tol n * ‖x‖ < g.gauge x → g.gauge x ≤ k.gauge x
  high : 1 ≤ k.gauge topV
  old : ∀ a ∈ O, Entire k a
  new : ∀ a ∈ F, safe k a

lemma cap_min {g k k' : StarBody 2} {n : ℕ} {O F : Set L}
    (h : Cap g k n O F) (h' : Cap g k' n O F) : Cap g (lowMin k k') n O F :=
  ⟨reg_min h.reg h'.reg, fun x hx => le_min (h.tight x hx) (h'.tight x hx),
    le_min h.high h'.high, fun a ha z hz => lt_min (h.old a ha z hz) (h'.old a ha z hz),
    fun a ha z hz => lt_min (h.new a ha z hz) (h'.new a ha z hz)⟩

lemma make_cut {O F : Set L} (ho : IsCompact O) (hf : IsCompact F)
    (h₁ : ∀ a ∈ O, 0 < vol a) (h₂ : ∀ a ∈ F, 0 < vol a)
    {g : StarBody 2} {x : V} {n : ℕ} (hx : Zone g n x) (hc : Clear O F x) :
    ∃ k, Cap g k n O F ∧ k.gauge x < 1 := by
  have hn : x ≠ 0 := fun e => hx.2 (congrFun e 0)
  have hh : 0 < |area topV x| := by simpa [topV,area] using abs_pos.mpr hx.2
  have hh' : ∀ᶠ r in 𝓝 (0:ℝ), r < |area topV x| ∧
      r * (g.gauge x - 1) < 2 * tol n * ‖x‖ - g.gauge x := by
    refine Eventually.and (gt_mem_nhds hh) ?_
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show (0:ℝ) * (g.gauge x - 1) < _ by rw [zero_mul]; exact sub_pos.mpr hx.1))
  have H := (ridge_all ho h₁ hn hc.1).and ((ridge_all hf h₂ hn hc.2).and hh')
  obtain ⟨r,⟨hO,hF,h3,h4⟩,hr⟩ :=
    ((H.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  change (0:ℝ) < r at hr
  refine ⟨cutter g n x r hr,⟨reg_cut ..,?_,?_,
    fun a ha z hz => cut_ridge hr (hO a ha z hz) g n,
    fun a ha z hz => cut_ridge hr (hF a ha z hz) g n⟩,?_⟩
  · intro y hy
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hy.le) hr.le)) (le_max_right ..)
  · exact ((one_le_div hr).mpr h3.le).trans ((le_max_right ..).trans (le_max_left ..))
  · refine max_lt (max_lt ?_ ?_) ?_
    · rw [div_lt_iff₀ (by positivity)]; linarith
    · rw [area_self,abs_zero,zero_div]; exact one_pos
    · rw [← lt_sub_iff_add_lt',div_lt_iff₀ hr]; linarith

lemma cover_cut {D O F : Set L} {g : StarBody 2} {n : ℕ}
    (hc : IsCompact D) (ho : IsCompact O) (hf : IsCompact F)
    (h₁ : ∀ a ∈ O, 0 < vol a) (h₂ : ∀ a ∈ F, 0 < vol a)
    (he : ∃ k, Cap g k n O F)
    (hp : ∀ b ∈ D, ∃ z : Z, z ≠ 0 ∧ Zone g n (node b z) ∧ Clear O F (node b z)) :
    ∃ k, Cap g k n O F ∧ ∀ b ∈ D, Hit k b := by
  obtain ⟨k,hk⟩ := he
  refine hc.induction_on (p := fun X => ∃ k, Cap g k n O F ∧ ∀ b ∈ X, Hit k b)
    ⟨k,hk,by simp⟩ ?_ ?_ ?_
  · rintro A B h ⟨k,hk,hb⟩; exact ⟨k,hk,fun b h' => hb b (h h')⟩
  · rintro A B ⟨k,hk,ha⟩ ⟨k',hk',hb⟩
    refine ⟨_,cap_min hk hk',?_⟩
    rintro b (h|h)
    · obtain ⟨z,hz,he⟩ := ha b h
      exact ⟨z,hz,lt_of_le_of_lt (min_le_left ..) he⟩
    · obtain ⟨z,hz,he⟩ := hb b h
      exact ⟨z,hz,lt_of_le_of_lt (min_le_right ..) he⟩
  · intro b hb
    obtain ⟨z,hz,hv,hs⟩ := hp b hb
    obtain ⟨k,hk,hh⟩ := make_cut ho hf h₁ h₂ hv hs
    exact ⟨{a | k.gauge (node a z) < 1}, mem_nhdsWithin_of_mem_nhds
      ((k.continuous.comp (cont_node z)).continuousAt.eventually (gt_mem_nhds hh)),
      k,hk,fun a ha => ⟨z,hz,ha⟩⟩


def chosen (g₀ g : StarBody 2) (r : Record) (a : L) :=
  a ∈ interior r.pool ∧ safe g a ∧ 1/2 < g.gauge a.1 ∧ 100 * (g₀.gauge a.1)^2 < vol a

def stock (g₀ : StarBody 2) (S : Set Record) :=
  (⋃ r ∈ S, r.pool) ∩ {a | 100 * (g₀.gauge a.1)^2 ≤ vol a}

lemma stock_compact (g₀ : StarBody 2) {S : Set Record} (hs : S.Finite) :
    IsCompact (stock g₀ S) :=
  (hs.isCompact_biUnion fun r _ => r.compact).inter_right
    (isClosed_le (continuous_const.mul ((g₀.continuous.comp continuous_fst).pow 2)) cont_vol)

lemma stock_vol {g₀ : StarBody 2} {S : Set Record} {a : L} (h : a ∈ stock g₀ S) :
    99 < vol a := by
  obtain ⟨r,_,hr⟩ := mem_iUnion₂.mp h.1
  exact (r.bounds a hr).1

structure Keeps (g₀ g : StarBody 2) (n : ℕ) (S : Set Record) : Prop where
  ready : Ready g
  tight : Tight g₀ g n
  lives : ∀ r ∈ S, ∃ a, chosen g₀ g r a

lemma chosen_open {g₀ g : StarBody 2} (hg : regular g) {r : Record} {a : L}
    (h : chosen g₀ g r a) : ∀ᶠ b in 𝓝 a, chosen g₀ g r b := by
  have hvol : 0 < vol a := lt_trans (by norm_num) (r.bounds a (interior_subset h.1)).1
  exact (isOpen_interior.eventually_mem h.1).and ((safe_nhds hg hvol h.2.1).and
    (((g.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds h.2.2.1)).and
    ((isOpen_lt (continuous_const.mul ((g₀.continuous.comp continuous_fst).pow 2))
      cont_vol).eventually_mem h.2.2.2)))

lemma base_neighborhood {g : StarBody 2} (hg : Ready g) {T : Set V} (ht : IsCompact T)
    {a : L} (hv : vol a = 100) (he : Entire g a) (h : ∀ x ∈ T, ¬block a x nontriv) :
    ∃ E : Set L, IsCompact E ∧ (∀ b ∈ E,
      0 < vol b ∧ Entire g b ∧ ∀ x ∈ T, ¬block b x nontriv) ∧
      ∃ R : ℝ, ∀ p : V, R < ‖p‖ → extendible E p := by
  have ha : 0 < vol a := by linarith
  have hs : safe g a := fun z hz => he z (off_ne hz)
  have hp : 1 < g.gauge a.1 := by
    simpa [node] using he ![1,0] (by intro e; have := congrFun e 0; simp at this)
  have H : ∀ᶠ b in 𝓝 a, 0 < vol b ∧ Entire g b ∧ ∀ x ∈ T, ¬block b x nontriv := by
    filter_upwards [cont_vol.continuousAt.eventually (lt_mem_nhds ha),safe_nhds hg.1 ha hs,
      (g.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hp),
      no_block_set ht ha h] with b hv hs hp h using ⟨hv,entire_of_safe hs hp,h⟩
  obtain ⟨E,hc,hi,hh⟩ := box_around H
  exact ⟨E,hc,hh,all_large hv (mem_interior_iff_mem_nhds.mp hi)⟩

def Reservoir (g : StarBody 2) := {a : L | 0 < vol a ∧ safe g a}

lemma reservoir_span {g : StarBody 2} (hg : Ready g) {R : ℝ} :
    Spans {p | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ R} (Reservoir g) := by
  intro p hp
  obtain ⟨q,hv,hs⟩ := hg.2.2.2 p hp.1
  have h0 : 0 < vol (p,q) := by linarith
  exact ⟨_,⟨rfl,hv⟩,mem_interior_iff_mem_nhds.mpr
    ((cont_vol.continuousAt.eventually (lt_mem_nhds h0)).and (safe_nhds hg.1 h0 hs))⟩

lemma compact_ring (R : ℝ) : IsCompact {p : V | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ R} :=
  (isCompact_closedBall (0:V) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun _ h => by simpa [Metric.mem_closedBall] using h.2)

lemma absorb {g₀ g : StarBody 2} {n : ℕ} {S : Set Record} (h : Keeps g₀ g n S)
    {O E F : Set L} (ho : ∀ r ∈ S, ∃ a ∈ O, chosen g₀ g r a)
    (he : ∀ a ∈ E, Entire g a) {R : ℝ} (hr : ∀ p : V, R < ‖p‖ → extendible E p)
    (hf : F ⊆ Reservoir g) (hf' : Holds {p | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ R} F)
    {k : StarBody 2} (hk : Cap g₀ k n (O ∪ E) F) :
    Keeps g₀ (lowMin g k) n S := by
  have hb : ∀ a ∈ E, Entire (lowMin g k) a :=
    fun a ha z hz => lt_min (he a ha z hz) (hk.old a (Or.inr ha) z hz)
  refine ⟨⟨reg_min h.ready.1 hk.reg,fun x => (min_le_left ..).trans (h.ready.2.1 x),
    ?_,?_⟩,?_,?_⟩
  · change min (g.gauge topV) (k.gauge topV) = 1
    rw [h.ready.2.2.1,min_eq_left hk.high]
  · intro p hp
    by_cases h1 : R < ‖p‖
    · obtain ⟨q,hq,hh⟩ := hr p h1
      exact ⟨q,hq,hh _ hb⟩
    obtain ⟨⟨v,q⟩,ha,rfl,hv⟩ := hf' p ⟨hp,not_lt.mp h1⟩
    exact ⟨q,hv,fun z hz => lt_min ((hf ha).2 z hz) (hk.new _ ha z hz)⟩
  · intro v
    refine ⟨(min_le_left ..).trans (h.tight v).1,fun hv => ?_⟩
    change min (g.gauge v) (k.gauge v) = _
    rw [(h.tight v).2 hv,min_eq_left (hk.tight _ hv)]
  · intro r hr
    obtain ⟨a,ha,h1,h2,h3,h4⟩ := ho r hr
    have he' := hk.old a (Or.inl ha)
    have hp : 1 < k.gauge a.1 := by
      simpa [node] using he' ![1,0] (by intro e; have := congrFun e 0; simp at this)
    exact ⟨a,h1,fun z hz => lt_min (h2 z hz) (he' z (off_ne hz)),
      lt_min h3 (by linarith),h4⟩


lemma select_old {g₀ g : StarBody 2} {n : ℕ} {S : Set Record} (h : Keeps g₀ g n S)
    (hS : S.Finite) {T W : Set V} (ht : IsCompact T) (hw : IsCompact W)
    {d : Derivation ℚ ℝ ℝ} {r : ℝ} (hd : d r = 1)
    (hp : ∀ a ∈ stock g₀ S, ∃ u v, Paint 1 T a u v ∧ Paint (-1) W a u v) :
    ∃ O : Set L, IsCompact O ∧ (∀ r ∈ S, ∃ a ∈ O, chosen g₀ g r a) ∧
      ∀ a ∈ O, 0 < vol a ∧ Light d 1 T a ∧ Light d (-1) W a := by
  classical
  have H (s : S) : ∃ b, chosen g₀ g s.val b ∧ Light d 1 T b ∧ Light d (-1) W b := by
    obtain ⟨a,ha⟩ := h.lives s.val s.property
    obtain ⟨u,v,h1,h2⟩ := hp a ⟨mem_iUnion₂.mpr
      ⟨s.val,s.property,interior_subset ha.1⟩,ha.2.2.2.le⟩
    exact paint_both hd ht hw (lt_trans (by norm_num) (s.val.bounds a
      (interior_subset ha.1)).1) h1 h2 (chosen_open h.ready.1 ha)
  choose f hf using H
  let := hS.fintype
  refine ⟨Set.range f,(finite_range _).isCompact,fun s hs => ⟨f ⟨s,hs⟩,
    mem_range_self _,(hf ⟨s,hs⟩).1⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact ⟨lt_trans (by norm_num) (s.val.bounds _ (interior_subset (hf s).1.1)).1,(hf s).2⟩

lemma hit_four {D O F : Set L} {g₀ : StarBody 2} {n : ℕ}
    (hd : Breaks D O F) (hz : ∀ x ∈ Rays D, Zone g₀ n x) (b) (hb : b ∈ D) :
    ∃ z : Z, z ≠ 0 ∧ Zone g₀ n (node b z) ∧ Clear O F (node b z) := by
  rcases hd b hb with h|h|h|h
  · refine ⟨![1,0],by intro e; have := congrFun e 0; simp at this,?_⟩
    rw [show node b ![1,0] = b.1 by simp [node]]
    exact ⟨hz _ (Or.inl (Or.inl ⟨b,hb,rfl⟩)),h⟩
  · refine ⟨![0,1],by intro e; have := congrFun e 1; simp at this,?_⟩
    rw [show node b ![0,1] = b.2 by simp [node]]
    exact ⟨hz _ (Or.inl (Or.inr ⟨b,hb,rfl⟩)),h⟩
  · refine ⟨![1,1],by intro e; have := congrFun e 0; simp at this,?_⟩
    rw [show node b ![1,1] = sumV b by simp [node,sumV]]
    exact ⟨hz _ (Or.inr (Or.inl ⟨b,hb,rfl⟩)),h⟩
  · refine ⟨![1,-1],by intro e; have := congrFun e 0; simp at this,?_⟩
    rw [show node b ![1,-1] = difV b by simp [node,difV,sub_eq_add_neg]]
    exact ⟨hz _ (Or.inr (Or.inr ⟨b,hb,rfl⟩)),h⟩

lemma Hit.mono {b : L} {g k : StarBody 2} (hb : Hit g b) (h : ∀ x, k.gauge x ≤ g.gauge x) :
    Hit k b := by
  obtain ⟨z,hz,hg⟩ := hb
  exact ⟨z,hz,(h _).trans_lt hg⟩

lemma chart_step {g₀ g : StarBody 2} {n : ℕ} {S : Set Record} (h : Keeps g₀ g n S)
    (hS : S.Finite) {D : Set L} (hd : Chart D (stock g₀ S))
    (hz : ∀ x ∈ Rays D, Zone g₀ n x) (hs : Spare D) :
    ∃ k, Keeps g₀ k n S ∧ (∀ x, k.gauge x ≤ g.gauge x) ∧ ∀ b ∈ D, Hit k b := by
  by_cases H : ∀ b ∈ D, Hit g b
  · exact ⟨g,h,fun x => le_rfl,H⟩
  push Not at H
  obtain ⟨b,hb,hn⟩ := H
  obtain ⟨hv,t,ht,hp⟩ := hs b hb
  have h1 : 1 ≤ g.gauge b.1 := by
    by_contra! he
    exact hn ⟨![1,0], by intro e; have := congrFun e 0; simp at this,by simpa [node] using he⟩
  have htp : 0 < t := by linarith
  obtain ⟨a,ha,hee,hnb⟩ := base_spare h.ready (t • b.1) b.2
    (by rw [g.homogeneous,abs_of_pos htp]; nlinarith)
    (by rw [area_scale,abs_mul,abs_of_pos htp]; exact mul_pos htp hv)
    (Rays D) (by intro x hx; rw [area_scale,area_scale,abs_mul,abs_mul,abs_of_pos htp];exact hp x hx)
  have ht := plus_compact hd.compact
  have hw := minus_compact hd.compact
  obtain ⟨E,hE,he,R,hr⟩ := base_neighborhood h.ready (ht.union hw) ha hee hnb
  obtain ⟨d,r,hdr⟩ := real_deriv
  obtain ⟨O,hO,ho,ho'⟩ := select_old h hS ht hw hdr hd.paint
  have hpos : ∀ a ∈ O ∪ E, 0 < vol a := by
    rintro a (ha|ha)
    · exact (ho' a ha).1
    · exact (he a ha).1
  obtain ⟨F,hF,hfc,hf,hv',hbr⟩ := choose_signs (compact_ring R)
    (reservoir_span h.ready) hd (hO.union hE) hpos hdr (by
      rintro a (ha|ha)
      · exact (ho' a ha).2
      · exact ⟨fun x hx e => ((he a ha).2.2 x (Or.inl hx) e).elim,
          fun x hx e => ((he a ha).2.2 x (Or.inr hx) e).elim⟩)
  have hpF : ∀ a ∈ F, 0 < vol a := fun a ha => (hF ha).1
  have H := hit_four hbr hz
  obtain ⟨z,_,hx,hc⟩ := H b hb
  obtain ⟨k,hk,_⟩ := make_cut (hO.union hE) hfc hpos hpF hx hc
  obtain ⟨k',hk',hm⟩ := cover_cut hd.compact (hO.union hE) hfc hpos hpF ⟨k,hk⟩ H
  exact ⟨_, absorb h ho (fun a ha => (he a ha).2.1) hr hF hf hk',
    fun _ => min_le_left ..,fun b hb => (hm b hb).mono (fun _ => min_le_right ..)⟩


lemma axis_step {g₀ g : StarBody 2} {n : ℕ} {S : Set Record}
    (hg : g₀.gauge axis ≤ tol n) (h : Keeps g₀ g n S) (hS : S.Finite) :
    ∃ k, Keeps g₀ k n S ∧ (∀ x, k.gauge x ≤ g.gauge x) ∧ k.gauge axis ≤ tol (n+1) := by
  have hnorm : ‖axis‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg one_pos.le]
      intro i;fin_cases i <;> simp [axis]
    · simpa [axis] using norm_le_pi_norm axis 0
  let m := (tol (n+1))⁻¹
  have hm : 0 < m := inv_pos.mpr (tol_pos _)
  let x := m • axis
  have hz : Zone g₀ n x := by
    unfold Zone x
    rw [g₀.homogeneous,norm_smul,Real.norm_eq_abs,abs_of_pos hm,hnorm,mul_one]
    exact ⟨by nlinarith [tol_pos n], by simp [axis,hm.ne']⟩
  have ht : IsCompact ({x} : Set V) := isCompact_singleton
  have hg' : 0 < g.gauge axis := by
    obtain ⟨c,hc,hg⟩ := h.ready.1
    exact lt_of_lt_of_le (by rw [hnorm,mul_one]; exact hc) (hg axis)
  obtain ⟨t,ht'⟩ := exists_gt (max m (1 / g.gauge axis))
  rw [max_lt_iff,div_lt_iff₀ hg'] at ht'
  have htp := hm.trans ht'.1
  have e1 : area axis topV = 1 := by simp [axis,area,topV]
  obtain ⟨a,ha,hee,hnb⟩ := base_spare h.ready (t • axis) topV
    (by rw [g.homogeneous,abs_of_pos htp]; exact ht'.2)
    (by rw [area_scale,e1,mul_one,abs_of_pos htp]; exact htp)
    {x} (by
      intro y hy
      rw [mem_singleton_iff] at hy; subst y
      unfold x
      rw [area_scale,area_flip axis,area_scale,area_self,area_scale,area_scale,e1]
      simpa [abs_of_pos hm,abs_of_pos htp] using ht'.1)
  obtain ⟨E,hE,he,R,hr⟩ := base_neighborhood h.ready ht ha hee hnb
  obtain ⟨d,r,hdr⟩ := real_deriv
  obtain ⟨O,hO,ho,ho'⟩ := select_old h hS ht isCompact_empty hdr (by
    intro a _
    refine ⟨topV,axis,?_,by simp [Paint]⟩
    intro y hy _
    rw [mem_singleton_iff] at hy; subst y
    unfold x qform
    rw [area_flip topV,area_scale,e1,area_flip axis,area_scale,area_self]
    nlinarith [sq_pos_of_ne_zero hm.ne'])
  have hpos : ∀ a ∈ O ∪ E, 0 < vol a := by
    rintro a (ha|ha)
    · exact (ho' a ha).1
    · exact (he a ha).1
  obtain ⟨F,hfc,hf,hf'⟩ := lock (compact_ring R) (reservoir_span h.ready) ht
    (by rintro v hv w hw; rw [mem_singleton_iff] at hv hw; subst v; subst w; rw [area_self,abs_zero];norm_num) hdr one_ne_zero
  have hF : F ⊆ Reservoir g := fun a ha => interior_subset (hf' a ha).1
  have hcx : color d x = 0 := by simp [x,color,area,axis]
  have H : Clear (O ∪ E) F x := by
    constructor
    · rintro ⟨a,ha,hb⟩
      rcases ha with ha|ha
      · have := (ho' a ha).2.1 x rfl hb; simp [hcx] at this
      · exact (he a ha).2.2 x rfl hb
    · rintro ⟨a,ha,hb⟩
      have := (hf' a ha).2.2 x rfl hb; simp [hcx] at this
  obtain ⟨k,hk,hx⟩ := make_cut (hO.union hE) hfc hpos (fun a ha => (hF ha).1) hz H
  refine ⟨_,absorb h ho (fun a ha => (he a ha).2.1) hr hF hf hk,fun _ => min_le_left ..,
    (min_le_right ..).trans ?_⟩
  unfold x at hx
  rw [k.homogeneous,abs_of_pos hm,show m = (tol (n+1))⁻¹ from rfl,inv_mul_lt_iff₀ (tol_pos (n+1)),mul_one] at hx
  exact hx.le


lemma zone_open (g : StarBody 2) (n : ℕ) : IsOpen {x | Zone g n x} :=
  (isOpen_lt g.continuous (continuous_const.mul continuous_norm)).inter
    (isOpen_ne_fun (continuous_apply _) continuous_const)

lemma zone_scale {g : StarBody 2} {n : ℕ} {x : V} {s : ℝ} (_hs : s ≠ 0)
    (h : Zone g n (s • x)) : Zone g n x := by
  obtain ⟨hh,hn⟩ := h
  rw [g.homogeneous,norm_smul,Real.norm_eq_abs,mul_left_comm (2 * tol n)] at hh
  exact ⟨lt_of_mul_lt_mul_left hh (abs_nonneg _), fun e => hn (by simp [e])⟩

lemma zone_move {g : StarBody 2} {n : ℕ} (hg : g.gauge axis ≤ tol n)
    {b : L} (hb : 0 < vol b) :
    ∃ z w, BasisZ z w ∧ Zone g n (node b z) ∧ Zone g n (node b w) ∧
      Zone g n (sumV (move z w b)) ∧ Zone g n (difV (move z w b)) := by
  have hnorm : ‖axis‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg one_pos.le]
      intro i;fin_cases i <;> simp [axis]
    · simpa [axis] using norm_le_pi_norm axis 0
  have ha : Zone g n axis := ⟨by rw [hnorm];linarith [tol_pos n], by simp [axis]⟩
  obtain ⟨z,w,h,t,ht,hz⟩ := primitive_near hb
    (show axis ≠ 0 by intro e; simp [e] at hnorm)
    (P := Zone g n) ((zone_open g n).eventually_mem ha)
  have hu := zone_scale ht.ne' hz
  have hc : Tendsto (fun k : ℕ => node b z + (k:ℝ)⁻¹ • node b w) atTop (𝓝 (node b z)) := by
    simpa using (tendsto_const_nhds (x := node b z)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul
        (tendsto_const_nhds (x := node b w)))
  let f (k : ℕ) : Z := (k:ℤ) • z + w
  have he : ∀ᶠ k in atTop, Zone g n (node b (f k)) := by
    filter_upwards [hc.eventually ((zone_open g n).eventually_mem hu),
      eventually_gt_atTop 0] with k hk h0
    have hn : (k:ℝ) ≠ 0 := by positivity
    apply zone_scale (inv_ne_zero hn)
    rw [show node b (f k) = (k:ℝ) • node b z + node b w by
      ext i; simp [f,node];ring, smul_add, inv_smul_smul₀ hn]
    exact hk
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  refine ⟨z,f (k+1),?_,hu,hk _ (by omega),?_,?_⟩
  · unfold BasisZ at *
    simp [f];linarith
  · rw [show sumV (move z (f (k+1)) b) = node b (f (k+2)) by
      ext i; simp [sumV,move,f,node];ring]
    exact hk _ (by omega)
  · apply zone_scale (by norm_num : (-1:ℝ) ≠ 0)
    rw [show (-1:ℝ) • difV (move z (f (k+1)) b) = node b (f k) by
      ext i; simp [difV,move,f,node];ring]
    exact hk _ le_rfl

lemma zone_near {g : StarBody 2} {n : ℕ} {b : L}
    (h1 : Zone g n b.1) (h2 : Zone g n b.2)
    (hs : Zone g n (sumV b)) (ht : Zone g n (difV b)) :
    ∃ U ∈ 𝓝 b, ∀ D ⊆ U, ∀ x ∈ Rays D, Zone g n x := by
  let Q := {v | Zone g n v}
  refine ⟨(Prod.fst ⁻¹' Q ∩ Prod.snd ⁻¹' Q) ∩ (sumV ⁻¹' Q ∩ difV ⁻¹' Q),
    inter_mem (inter_mem (continuous_fst.continuousAt.preimage_mem_nhds
      ((zone_open g n).mem_nhds h1)) (continuous_snd.continuousAt.preimage_mem_nhds
      ((zone_open g n).mem_nhds h2))) (inter_mem (cont_sumV.continuousAt.preimage_mem_nhds
      ((zone_open g n).mem_nhds hs)) (cont_difV.continuousAt.preimage_mem_nhds
      ((zone_open g n).mem_nhds ht))),?_⟩
  intro D hd
  rintro _ ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩))
  · exact (hd hy).1.1
  · exact (hd hy).1.2
  · exact (hd hy).2.1
  · exact (hd hy).2.2

lemma hit_of_move {g : StarBody 2} {z w : Z} (h : BasisZ z w)
    {b : L} (hv : 0 < vol b) (hh : Hit g (move z w b)) : Hit g b := by
  obtain ⟨u,hu,he⟩ := hh
  rw [move_node] at he
  refine ⟨_,?_,he⟩
  intro e
  exact node_ne (a := move z w b) (by rw [move_vol h];exact hv) hu (by
    rw [move_node,e];simp [node])

lemma hit_open (g : StarBody 2) : IsOpen {b | Hit g b} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro b ⟨z,hz,he⟩
  filter_upwards [(g.continuous.comp (cont_node z)).continuousAt.eventually
    (gt_mem_nhds he)] with c hc using ⟨z,hz,hc⟩


/-- A single change works on a neighbourhood of the target basis, even if other
changes have already been made during the same round. -/
def Coverable (g₀ : StarBody 2) (n : ℕ) (S : Set Record) (D : Set L) :=
  ∀ g, Keeps g₀ g n S → ∃ k, Keeps g₀ k n S ∧ (∀ x, k.gauge x ≤ g.gauge x) ∧
    ∀ b ∈ D, Hit k b

lemma cover_near {g₀ : StarBody 2} {n : ℕ} {S : Set Record} (hs : S.Finite)
    (hg : g₀.gauge axis ≤ tol n) {b : L} (hv : 0 < vol b) (hb : vol b < 100) :
    ∃ D ∈ 𝓝 b, Coverable g₀ n S D := by
  by_cases h : Hit g₀ b
  · exact ⟨_,(hit_open g₀).mem_nhds h,fun g h' =>
      ⟨g,h',fun _ => le_rfl,fun x hx => Hit.mono hx (fun v => (h'.tight v).1)⟩⟩
  obtain ⟨z,w,hzw,h1,h2,h3,h4⟩ := zone_move hg hv
  let c := move z w b
  have hvc : 0 < vol c := by unfold c; rw [move_vol hzw]; exact hv
  have hbc : vol c < 100 := by unfold c; rw [move_vol hzw]; exact hb
  obtain ⟨U,hu,hu'⟩ := zone_near (b := c) h1 h2 h3 h4
  obtain ⟨W,hw,hw'⟩ := spare_near hvc hbc
  have hh : ∀ a ∈ stock g₀ S, 0 < vol a ∧ ∃ u v, Pigment a c u v := by
    intro a ha
    have hpos := stock_vol ha
    refine ⟨by linarith,pigment_exists hvc ?_⟩
    rintro ⟨e1,e2,e3⟩
    exact h (hit_of_move hzw hv (old_triangle hpos hbc hvc ha.2 e1 e2 e3))
  obtain ⟨D,hD,hi,hc⟩ := get_chart (stock_compact g₀ hs) hvc hbc hh (U ∩ W)
    (inter_mem hu hw)
  refine ⟨(move z w ⁻¹' D) ∩ {x | 0 < vol x},
    inter_mem ((move_cont z w).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hi))
      (cont_vol.continuousAt.eventually (lt_mem_nhds hv)),?_⟩
  intro g h
  obtain ⟨k,hk,hg',hb'⟩ := chart_step h hs hc
    (hu' D (hD.trans inter_subset_left)) (hw' D (hD.trans inter_subset_right))
  exact ⟨k,hk,hg',fun a ha => hit_of_move hzw ha.2 (hb' _ ha.1)⟩

lemma cover_box {g₀ : StarBody 2} {n : ℕ} {S : Set Record} (hs : S.Finite)
    (hg : g₀.gauge axis ≤ tol n) : Coverable g₀ n S (Box (n+1)) := by
  refine (box_compact (n+1)).induction_on (p := Coverable g₀ n S) ?_ ?_ ?_ ?_
  · exact fun g h => ⟨g,h,fun _ => le_rfl,by simp⟩
  · intro A B h hB g h'
    obtain ⟨k,hk,he,hh⟩ := hB g h'
    exact ⟨k,hk,he,fun a ha => hh a (h ha)⟩
  · intro A B hA hB g h
    obtain ⟨k,hk,he,h1⟩ := hA g h
    obtain ⟨k',hk',he',h2⟩ := hB k hk
    refine ⟨k',hk',fun v => (he' v).trans (he v),?_⟩
    rintro b (hb|hb)
    · exact (h1 b hb).mono he'
    · exact h2 b hb
  · intro b hb
    have h1 : 0 < vol b :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hb.2.1) (Nat.cast_nonneg _)
    have h2 : 0 < 100 - vol b :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hb.2.2) (Nat.cast_nonneg _)
    obtain ⟨D,hd,hh⟩ := cover_near hs hg h1 (sub_pos.mp h2)
    exact ⟨D,mem_nhdsWithin_of_mem_nhds hd,hh⟩

lemma advance_round : Advance := by
  intro n g hg ha S hs hS
  have hi : Keeps g g n S := ⟨hg,fun _ => ⟨le_rfl,fun _ => rfl⟩,fun r hr => hS r hr⟩
  obtain ⟨k,hk,_,hB⟩ := cover_box hs ha g hi
  obtain ⟨k',hk',he',hx⟩ := axis_step ha hk hs
  refine ⟨k',hk'.ready,hx,hk'.tight,fun b hb => (hB b hb).mono he',?_⟩
  intro r hr
  obtain ⟨a,hi,h1,h2,h3⟩ := hk'.lives r hr
  refine ⟨a,hi,h1,h2,?_⟩
  have hh := (hk'.tight a.1).1
  nlinarith [g.nonnegative a.1,k'.nonnegative a.1]
end StarPlane

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H3 := by
  exact StarPlane.finish StarPlane.advance_round
