import OMAStatements.S_mo_358484
import Mathlib

/-!
# No universal rate for a pair of Schottky orbits

Source: https://mathoverflow.net/questions/358484
Credit: @Cameron-Lyons

There is no rate in the index n. The group, the endpoints, the common
nonperiodic limit and thus the Hausdorff dimension can all be kept fixed.
The two endpoint images can be made to approach one another at any
prescribed rate up to fixed factors, with no repeated group elements
and no inverse pair. The result is for the sequence in the question,
without an extra parametrization by word length or displacement.

Our matrices A,B,C pair six disjoint isometric disks. The generator A
fixes 0 and 1. On I = [0,1] the other two maps have disjoint, contracting
images in the interior. For h built from B and C let J(h)=hI. The width
is 1/(d(c+d)) where c,d are the bottom row of h. A direct comparison of
these rows shows that each child interval has between 1/4096 and 1/2 of
the parent's width. At each stage choose one of the two children to
avoid the next fixed point on a countable list. Nested compactness gives
a limit ξ fixed by no nonidentity group element.

For any given scale use the first child whose width is at most that
scale. Since we can append as many copies of A on the right as desired
without changing either endpoint, we can always make the bottom right
entries of successive matrices positive and strictly decreasing. Their
images of I lie in its interior, so the set is primitive in the sense
of the question. All starting points of I converge to the same ξ.
For u > 0 in I even the separation of the images of 0 and u has the
prescribed scale up to constants depending on u. In particular taking
u = ξ gives pairwise distinct second orbit values, by orbit_injective.

For background on the disk definition and the purely loxodromic
property see B. Maskit, A characterization of Schottky groups.
-/

namespace OMA.S_mo_358484

open Filter Set
open scoped Topology

noncomputable section

variable {g h : Mob} {x y z ξ e u : ℝ}

/-! ## Fractional linear transformations -/

lemma entry_mul (i j : Fin 2) : (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [Matrix.mul_apply]

lemma entry_neg (i j : Fin 2) : (-g) i j = -(g i j) := rfl

lemma ddet (g : Mob) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans g.2

lemma delta (hx : den g x ≠ 0) (hy : den g y ≠ 0) :
    act g y - act g x = (y-x)/(den g y * den g x) := by
  unfold act
  field_simp
  unfold den
  linear_combination (y-x) * ddet g

lemma row_comp (g : Mob) (hh : den h x ≠ 0) (i : Fin 2) :
    (g*h) i 0 * x + (g*h) i 1 = (g i 0 * act h x + g i 1) * den h x := by
  rw [entry_mul,entry_mul,act]
  field_simp
  unfold den
  ring

lemma den_comp (g : Mob) (hh : den h x ≠ 0) :
    den (g*h) x = den g (act h x) * den h x := row_comp g hh 1

lemma act_comp (g : Mob) (hh : den h x ≠ 0) :
    act (g*h) x = act g (act h x) := by
  rw [act,den,row_comp g hh,row_comp g hh,mul_div_mul_right _ _ hh]
  rfl

lemma gen_mem (i : Fin 3) : gen i ∈ Gamma := Subgroup.subset_closure ⟨i,rfl⟩

lemma A_ends : fixes A 0 ∧ fixes A 1 := by norm_num [fixes,A,act,den]

lemma A_ns : ¬scalar A := by
  rintro (h|h) <;> have ha := congrArg (fun m : Mob => m 0 0) h <;> norm_num [A] at ha

/-! ## Certification of the six disjoint disks -/

lemma gen_pos (i : Fin 3) : 0 < gen i 1 0 := by
  fin_cases i <;> simp [gen] <;> norm_num [A,B,C]

lemma disks_apart (i j : Fin 3 × Bool) (h : i ≠ j) :
    radius i + radius j < |center i - center j| := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [radius,center,gen] at h ⊢ <;> norm_num [A,B,C]

lemma mob_polar (g : Mob) (hc : 0 < g 1 0) (z : ℂ)
    (hz : z ≠ ((-g 1 1 / g 1 0 : ℝ) : ℂ)) :
    ‖complexAct g z - ((g 0 0/g 1 0 : ℝ) : ℂ)‖ *
      ‖z - ((-g 1 1 / g 1 0 : ℝ) : ℂ)‖ = ((g 1 0)⁻¹)^2 := by
  have hc' : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd : z * (g 1 0 : ℂ) + g 1 1 ≠ 0 := fun he =>
    hz (by push_cast; rw [eq_div_iff hc']; linear_combination he)
  have hb : g 0 1 = (g 0 0 * g 1 1 - 1)/g 1 0 := by
    rw [eq_div_iff hc.ne']; linear_combination -ddet g
  rw [← norm_mul,← norm_neg,← Complex.norm_of_nonneg (sq_nonneg _)]
  congr 1
  unfold complexAct
  rw [hb]
  push_cast
  field_simp
  ring

/-! ## Avoiding every fixed point in the group -/

lemma Gamma_count : (Gamma : Set Mob).Countable := by
  rw [Gamma,← FreeGroup.range_lift_eq_closure,MonoidHom.coe_range]
  exact countable_range _

lemma fixed_eq (hx : fixes g x) : g 0 0 * x + g 0 1 = x * (g 1 0*x + g 1 1) :=
  (div_eq_iff hx.1).mp hx.2

lemma fixed_pair (hx : fixes g x) (hy : fixes g y) (hne : x ≠ y) :
    g 0 0 - g 1 1 = g 1 0 * (x+y) :=
  mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination fixed_eq hx - fixed_eq hy)

lemma fixed_three (hx : fixes g x) (hy : fixes g y) (hz : fixes g z)
    (hxy : x ≠ y) (hxz : z ≠ x) (hyz : z ≠ y) : scalar g := by
  have hx' := fixed_pair hx hy hxy
  have hc : g 1 0 = 0 := mul_left_cancel₀ (sub_ne_zero.2 hyz)
    (by linear_combination hx' - fixed_pair hx hz hxz.symm)
  have ha : g 0 0 = g 1 1 := by linear_combination hx' + (x+y) * hc
  have hb : g 0 1 = 0 := by linear_combination fixed_eq hx - x * ha + x^2 * hc
  rcases sq_eq_one_iff.1 (by linear_combination ddet g - g 1 1 * ha + g 0 1 * hc :
    g 1 1 ^ 2 = 1) with hp|hp <;> [left; right] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hp]

lemma fixed_count (g : Mob) : {z | ¬ scalar g ∧ fixes g z}.Countable := by
  by_cases hd : {z | ¬ scalar g ∧ fixes g z}.Subsingleton
  · exact hd.countable
  obtain ⟨x,hx,y,hy,hne⟩ := not_subsingleton_iff.mp hd
  refine ((finite_singleton y).insert x).countable.mono fun z hz => ?_
  simp only [mem_insert_iff,mem_singleton_iff]
  by_contra! hn
  exact hz.1 (fixed_three hx.2 hy.2 hz.2 hne hn.1 hn.2)

/-! ## Widths of positive real images -/

def J (g : Mob) := Icc (act g 0) (act g 1)
def width (g : Mob) := act g 1 - act g 0

structure Good (g : Mob) : Prop where
  mem : g ∈ Gamma
  ac : 0 ≤ g 0 0
  bc : 0 ≤ g 0 1
  cc : 0 ≤ g 1 0
  dc : 0 < g 1 1
  right : act g 1 ≤ 1

structure Slim (g : Mob) : Prop extends Good g where
  thin : g 1 0 ≤ g 1 1

structure Inside (g : Mob) : Prop extends Good g where
  lo : 0 < act g 0
  hi : act g 1 < 1

lemma Good.pos (hg : Good g) (hx : 0 ≤ x) : 0 < den g x :=
  add_pos_of_nonneg_of_pos (mul_nonneg hg.cc hx) hg.dc

lemma Good.left (hg : Good g) : 0 ≤ act g 0 :=
  div_nonneg (by simpa using hg.bc) (hg.pos le_rfl).le

lemma Good.mono (hg : Good g) (hx : 0 ≤ x) (hy : x < y) : act g x < act g y := by
  have h1 := hg.pos hx
  have h2 := hg.pos (hx.trans hy.le)
  rw [← sub_pos,delta h1.ne' h2.ne']
  exact div_pos (sub_pos.2 hy) (mul_pos h2 h1)

lemma Good.lt (hg : Good g) : act g 0 < act g 1 := hg.mono le_rfl zero_lt_one

lemma Good.img (hg : Good g) (hx : x ∈ Icc (0:ℝ) 1) : act g x ∈ J g :=
  ⟨hx.1.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hg.mono le_rfl h).le,
    hx.2.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hg.mono hx.1 h).le⟩

lemma Good.width_eq (hg : Good g) : width g = 1 / ((g 1 0+g 1 1)*g 1 1) := by
  rw [width,delta (hg.pos le_rfl).ne' (hg.pos zero_le_one).ne']
  simp [den]

lemma Good.lower (hg : Good g) (hx : x ∈ Icc (0:ℝ) 1) :
    x * width g ≤ act g x - act g 0 := by
  rw [hg.width_eq,delta (hg.pos le_rfl).ne' (hg.pos hx.1).ne',sub_zero,
    mul_one_div,show den g 0 = g 1 1 by simp [den]]
  exact div_le_div_of_nonneg_left hx.1 (mul_pos (hg.pos hx.1) hg.dc)
    (mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_of_le_one_right hg.cc hx.2) _) hg.dc.le)

lemma Inside.ns (hg : Inside g) : ¬ scalar g :=
  fun he => hg.lo.ne' (by rcases he with rfl|rfl <;> simp [act])

/-! ## Composition and disjoint branches -/

lemma Good.ends (hg : Good g) (hh : Good h) : act (g*h) 0 ∈ J g ∧ act (g*h) 1 ∈ J g := by
  rw [act_comp g (hh.pos le_rfl).ne',act_comp g (hh.pos zero_le_one).ne']
  exact ⟨hg.img ⟨hh.left,hh.lt.le.trans hh.right⟩,hg.img ⟨hh.left.trans hh.lt.le,hh.right⟩⟩

lemma Good.prod (hg : Good g) (hh : Good h) : Good (g*h) := by
  refine ⟨Gamma.mul_mem hg.mem hh.mem,?_,?_,?_,?_,(hg.ends hh).2.2.trans hg.right⟩ <;>
    rw [entry_mul] <;> nlinarith [hg.ac,hg.bc,hg.cc,hg.dc,hh.ac,hh.bc,hh.cc,hh.dc]

lemma Good.prod_inside (hg : Good g) (hh : Inside h) : Inside (g*h) :=
  ⟨hg.prod hh.1,act_comp g (hh.pos le_rfl).ne' ▸ hg.left.trans_lt (hg.mono le_rfl hh.lo),
    act_comp g (hh.pos zero_le_one).ne' ▸
      (hg.mono (hh.left.trans hh.lt.le) hh.hi).trans_le hg.right⟩

lemma one_slim : Slim 1 := by
  refine ⟨⟨Gamma.one_mem,?_,?_,?_,?_,?_⟩,?_⟩ <;> norm_num [act,den]

lemma A_good : Good A := by
  refine ⟨gen_mem 0,?_,?_,?_,?_,A_ends.2.2.le⟩ <;> norm_num [A]

lemma B_inside : Inside B := by
  refine ⟨⟨gen_mem 1,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [act,den,B]

lemma C_inside : Inside C := by
  refine ⟨⟨gen_mem 2,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [act,den,C]

lemma apart (hg : Good g) : act (g*B) 1 < act (g*C) 0 := by
  rw [act_comp g (C_inside.pos le_rfl).ne',act_comp g (B_inside.pos zero_le_one).ne']
  exact hg.mono (by norm_num [act,den,B]) (by norm_num [act,den,B,C])

/-! ## Two-sided control of each change in scale -/

def step (g h : Mob) :=
  Slim h ∧ Inside h ∧ J h ⊆ J g ∧ width g / 4096 ≤ width h ∧ width h ≤ width g / 2

lemma next_bounds (hg : Slim g) (hh : h = B ∨ h = C) : step g (g*h) := by
  have hi : Inside h := by rcases hh with rfl|rfl; exacts [B_inside,C_inside]
  have hi' := hg.prod_inside hi
  have := hg.cc; have := hg.dc; have := hg.thin; have := hi'.cc; have := hi'.dc
  have hw : 16*g 1 1 ≤ (g*h) 1 1 ∧ (g*h) 1 1 ≤ 42*g 1 1 ∧ (g*h) 1 0 ≤ (g*h) 1 1 := by
    rcases hh with rfl|rfl <;> rw [entry_mul,entry_mul] <;>
      norm_num [B,C] <;> refine ⟨?_,?_,?_⟩ <;> linarith
  obtain ⟨_,_,_⟩ := hw
  refine ⟨⟨hi'.1,by assumption⟩,hi',?_,?_⟩
  · exact Icc_subset_Icc (hg.ends hi.1).1.1 (hg.ends hi.1).2.2
  rw [hg.width_eq,hi'.width_eq,div_div,div_div]
  constructor <;> apply one_div_le_one_div_of_le <;> nlinarith

def branch (g : Mob) (z : ℝ) : Mob := if z ≤ act (g*B) 1 then g*C else g*B

lemma branch_spec (hg : Slim g) (z : ℝ) : step g (branch g z) ∧ z ∉ J (branch g z) := by
  unfold branch
  split_ifs with he
  · exact ⟨next_bounds hg (.inr rfl),fun hc => (he.trans_lt (apart hg.1)).not_ge hc.1⟩
  · exact ⟨next_bounds hg (.inl rfl),fun hb => he hb.2⟩

/-! ## A common limit and all prescribed scales -/

def chain (r : ℕ → ℝ) : ℕ → Mob
  | 0 => 1
  | n+1 => branch (chain r n) (r n)

lemma slim_chain (r : ℕ → ℝ) : ∀ n, Slim (chain r n) :=
  Nat.rec one_slim fun n ih => (branch_spec ih (r n)).1.1

lemma chain_spec (r : ℕ → ℝ) (n : ℕ) :
    step (chain r n) (chain r (n+1)) ∧ r n ∉ J (chain r (n+1)) :=
  branch_spec (slim_chain r n) (r n)

lemma chain_limit (r : ℕ → ℝ) : ∃ ξ, ∀ n, ξ ∈ J (chain r n) :=
  ⟨_,mem_iInter.1 (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => J (chain r n)) (fun n => (chain_spec r n).1.2.2.1)
    (fun n => nonempty_Icc.2 (slim_chain r n).lt.le) isCompact_Icc
    fun _ => isClosed_Icc).some_mem⟩

def fits (ξ ε : ℝ) (g : Mob) :=
  Inside g ∧ ξ ∈ J g ∧ ε / 4096 ≤ width g ∧ width g ≤ ε

lemma scale_chain {r : ℕ → ℝ} (hξ : ∀ n, ξ ∈ J (chain r n)) (he : 0 < e) (hu : e ≤ 1) :
    ∃ g, fits ξ e g := by
  by_contra! hn
  have hw (n : ℕ) : e ≤ width (chain r n) ∧ width (chain r n) ≤ (1/2)^n := by
    induction n with
    | zero => simp [width,chain,act,den,hu]
    | succ n ih =>
      have h := (chain_spec r n).1
      exact ⟨not_lt.1 fun hc => hn _ ⟨h.2.1,hξ _,by linarith [h.2.2.2.1,ih.1],hc.le⟩,
        by linarith [h.2.2.2.2,ih.2,pow_succ (1/2:ℝ) n]⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
  linarith [(hw n).1,(hw n).2]

/-! ## An injective sequence with no inverse pair -/

lemma fits.pad (hg : fits ξ e g) : fits ξ e (g*A) := by
  have h0 := (act_comp g A_ends.1.1).trans (congrArg (act g) A_ends.1.2)
  have h1 := (act_comp g A_ends.2.1).trans (congrArg (act g) A_ends.2.2)
  unfold fits J width
  rw [h0,h1]
  exact ⟨⟨hg.1.prod A_good,h0 ▸ hg.1.lo,h1 ▸ hg.1.hi⟩,hg.2⟩

lemma fits.pad_many (hg : fits ξ e g) (n : ℕ) :
    fits ξ e (g * A^n) ∧ (g * A^n) 1 1 = g 1 1 / 10^n := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [pow_succ,← mul_assoc,entry_mul,ih.2]
    exact ⟨ih.1.pad,by norm_num [A]; ring⟩

lemma fits.smaller (hg : fits ξ e g) (δ : ℝ) : ∃ h, fits ξ e h ∧ (0 < δ → h 1 1 < δ) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (g 1 1 / δ) (by norm_num : (1:ℝ) < 10)
  refine ⟨_,(hg.pad_many n).1,fun hd => ?_⟩
  rw [(hg.pad_many n).2,div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hd).1 hn]

lemma fit_sequence (ε : ℕ → ℝ) (hs : ∀ n, ∃ g, fits ξ (ε n) g) :
    ∃ g : ℕ → Mob, primitive g ∧ ∀ n, fits ξ (ε n) (g n) := by
  choose H hH using fun n => (hs n).choose_spec.smaller
  let g : ℕ → Mob := Nat.rec (H 0 1) fun n h => H (n+1) (h 1 1)
  have hg (n : ℕ) : fits ξ (ε n) (g n) := by cases n <;> exact (hH _ _).1
  have hm : StrictAnti fun n => g n 1 1 :=
    strictAnti_nat_of_succ_lt fun n => (hH _ _).2 (hg n).1.dc
  exact ⟨g,⟨fun n => ⟨(hg n).1.mem,(hg n).1.ns⟩,fun n m hne =>
    ⟨ne_of_apply_ne (· 1 1) (hm.injective.ne hne),
      ne_of_apply_ne (· 1 1) ((neg_neg_of_pos (hg m).1.dc).trans (hg n).1.dc).ne'⟩,
    fun n m => ((hg n).1.1.prod_inside (hg m).1).ns⟩,hg⟩

/-! ## Membership in the limit set and convergence of the two orbits -/

lemma Good.has_fixed (hg : Good g) : ∃ z ∈ J g, fixes g z := by
  obtain ⟨z,hz,he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (ContinuousOn.div (by fun_prop) (by unfold den; fun_prop) fun z hz => (hg.pos hz.1).ne' :
      ContinuousOn (act g) (Icc (0:ℝ) 1)) zero_le_one
    fun _ hu => Icc_subset_Icc hg.left hg.right (hg.img hu)
  exact ⟨z,he ▸ hg.img hz,(hg.pos hz.1).ne',he⟩

lemma fits_mem (hs : ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ g, fits ξ e g) : ξ ∈ limitSet :=
  Metric.mem_closure_iff.2 fun δ hδ => by
    obtain ⟨g,hg⟩ := hs (min 1 (δ/2)) (by positivity) (min_le_left _ _)
    obtain ⟨z,hz,hf⟩ := hg.1.has_fixed
    exact ⟨z,⟨g,hg.1.mem,hg.1.ns,hf⟩,((Real.dist_le_of_mem_Icc hg.2.1 hz).trans
      hg.2.2.2).trans_lt (min_lt_of_right_lt (half_lt_self hδ))⟩

lemma fits.full (hg : fits ξ e g) (hu : u ∈ Icc (0:ℝ) 1) : 0 < den g u ∧
    u * e / 4096 ≤ act g u - act g 0 ∧ act g u - act g 0 ≤ e :=
  ⟨hg.1.pos hu.1,by nlinarith [hg.1.lower hu,hg.2.2.1,hu.1],
    (sub_le_sub_right (hg.1.img hu).2 _).trans hg.2.2.2⟩

/-! ## Distinct values in the second orbit -/

/-- If we start the second orbit at the target, even the orbit values
are pairwise distinct. This is stronger than distinctness of the maps. -/
lemma orbit_injective {ξ : ℝ} {g : ℕ → Mob}
    (hf : ∀ h ∈ Gamma, ¬ scalar h → ¬ fixes h ξ) (hp : primitive g)
    (hd : ∀ i, den (g i) ξ ≠ 0) : Function.Injective (fun i => act (g i) ξ) := by
  intro i j he
  change act (g i) ξ = act (g j) ξ at he
  by_contra hij
  have hmem := Gamma.mul_mem (Gamma.inv_mem (hp.1 j).1) (hp.1 i).1
  have hs : ¬ scalar ((g j)⁻¹ * g i) := by
    rintro (h|h)
    · exact (hp.2.1 i j hij).1 (by simpa using (inv_mul_eq_iff_eq_mul.mp h))
    · exact (hp.2.1 i j hij).2 (by simpa using (inv_mul_eq_iff_eq_mul.mp h))
  have h1 : den (1 : Mob) ξ = 1 := by simp [den,Matrix.SpecialLinearGroup.coe_one]
  have h2 : act (1 : Mob) ξ = ξ := by simp [act,h1,Matrix.SpecialLinearGroup.coe_one]
  have h3 : den (g j)⁻¹ (act (g j) ξ) * den (g j) ξ = 1 := by
    rw [← den_comp _ (hd j),inv_mul_cancel,h1]
  apply hf _ hmem hs
  constructor
  · rw [den_comp _ (hd i),he]
    exact mul_ne_zero (left_ne_zero_of_mul (h3.trans_ne one_ne_zero)) (hd i)
  · rw [act_comp _ (hd i),he,← act_comp _ (hd j),inv_mul_cancel,h2]

end

end OMA.S_mo_358484

open OMA.S_mo_358484 Set in
theorem OMA.solution : type_of% @OMA.S_mo_358484.main := by
  obtain ⟨r,hr⟩ := countable_iff_exists_subset_range.1
    (Gamma_count.biUnion fun g _ => fixed_count g)
  obtain ⟨ξ,hξ⟩ := chain_limit r
  have h := (chain_spec r 0).1.2.1
  refine ⟨⟨gen_pos,disks_apart,fun i => mob_polar _ (gen_pos i)⟩,gen_mem 0,A_ends.1,A_ends.2,
    subset_closure ⟨A,gen_mem 0,A_ns,A_ends.1⟩,subset_closure ⟨A,gen_mem 0,A_ns,A_ends.2⟩,ξ,
    fits_mem fun _ => scale_chain hξ,h.lo.trans_le (hξ 1).1,(hξ 1).2.trans_lt h.hi,
    fun g hg hs hf => Exists.elim (hr (mem_biUnion hg ⟨hs,hf⟩))
      fun n hn => (chain_spec r n).2 (hn ▸ hξ (n+1)),fun ε hb he => ?_⟩
  obtain ⟨g,hg,hf⟩ := fit_sequence ε fun n => scale_chain hξ (hb n).1 (hb n).2
  exact ⟨g,hg,fun u hu => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (Real.dist_le_of_mem_Icc ((hf n).1.img hu) (hf n).2.1).trans (hf n).2.2.2) he),
    fun n => by rw [abs_of_pos (sub_pos.2 (hf n).1.lt)]; exact (hf n).2.2,
    fun n u hu => (hf n).full hu⟩
