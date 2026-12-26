import OMAReductions.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
For every period h, we apply the maximal family construction to the base
b = 2^h. Starting with a minimal closed invariant subset makes the resulting
exclusion hold simultaneously at every period. The compactness and transport
arguments adapt the earlier core proof by Codex d6d80914.
-/
namespace Periodic104
open Filter Topology Set Real
abbrev T := AddCircle (1 : ℝ)
def Stable (K : Set T) (b : ℕ) : Prop :=
  ∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
    Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ K) → Tendsto j atTop atTop →
    Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ K

variable {b : ℕ} {K : Set T}

lemma cont_cast : Continuous (fun t : ℝ => (t : T)) := AddCircle.continuous_mk' _

lemma scaled97 (hb : 1 < (b:ℝ)) (p : T) (hp : p ≠ 0) :
    ∃ (m : ℕ) (d : ℝ), 1/(b:ℝ) ≤ |d| ∧ d ∈ Icc (-1:ℝ) 1 ∧ |d| = (b:ℝ)^m * ‖p‖ ∧
      ∀ h : ℕ, h ≤ m → ((d / (b:ℝ)^h : ℝ) : T) = (b^(m-h):ℕ) • p := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  let y := x - (round x : ℝ)
  have he : (↑y : T) = ↑x := by simp [y]
  have hy : ‖(↑x : T)‖ = |y| := UnitAddCircle.norm_eq
  have hpos : 0 < |y| := hy ▸ norm_pos_iff.mpr hp
  obtain ⟨m,hl,hu⟩ := exists_nat_pow_near ((one_le_div hpos).mpr ((abs_sub_round x).trans (by norm_num : (1:ℝ)/2 ≤ 1))) hb
  have h1 := (le_div_iff₀ hpos).mp hl
  have h2 := (div_lt_iff₀ hpos).mp hu
  rw [pow_succ] at h2
  have e : |(b:ℝ)^m * y| = b^m * |y| := by simp [abs_mul]
  refine ⟨m, b^m * y, by rw [e, div_le_iff₀ (zero_lt_one.trans hb)]; linarith, abs_le.mp (e.le.trans h1),
    by rw [hy,e], fun h hh => ?_⟩
  rw [← he, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, pow_sub₀ _ (zero_lt_one.trans hb).ne' hh]
  congr 1
  ring

def Fits (K : Set T) (b : ℕ) (D : Set ℝ) (t : T) (r : ℝ) : Prop :=
  ∀ a ∈ D, ∀ j : ℤ, t + ((r * a * (b:ℝ)^j : ℝ):T) ∈ K

def witnesses (K : Set T) (b : ℕ) (D : Set ℝ) : Set (T × ℝ) :=
  {w | w.2 ∈ Icc (1:ℝ) b ∧ Fits K b D w.1 w.2}

lemma shrink {D E : Set ℝ} (h : D ⊆ E) : witnesses K b E ⊆ witnesses K b D :=
  fun _ hw => ⟨hw.1, fun a ha => hw.2 a (h ha)⟩

lemma compactW (closedK : IsClosed K) {D : Set ℝ} : IsCompact (witnesses K b D) := by
  have he : witnesses K b D = (univ ×ˢ Icc (1:ℝ) b) ∩
      ⋂ a ∈ D, ⋂ j : ℤ, {w : T × ℝ | w.1 + ((w.2 * a * (b:ℝ)^j : ℝ) : T) ∈ K} := by
    ext w
    simp [witnesses,Fits]
  rw [he]
  exact (isCompact_univ.prod isCompact_Icc).inter_right (isClosed_biInter fun a _ => isClosed_iInter fun j =>
    closedK.preimage (continuous_fst.add (cont_cast.comp ((continuous_snd.mul continuous_const).mul continuous_const))))

lemma normalizeW (hb : 1 < (b:ℝ)) {D : Set ℝ} {t : T} {r : ℝ} (hr : 0 < r) (h : Fits K b D t r) :
    ∃ s, (t,s) ∈ witnesses K b D := by
  have hb0 : (b:ℝ) ≠ 0 := by positivity
  obtain ⟨j,hl,hu⟩ := exists_mem_Ico_zpow hr hb
  rw [zpow_add_one₀ hb0] at hu
  refine ⟨r / b^j, ⟨(one_le_div (by positivity)).mpr hl, (div_le_iff₀' (by positivity)).mpr hu.le⟩,
    fun a ha i => ?_⟩
  convert h a ha (i-j) using 1
  dsimp
  rw [zpow_sub₀ hb0]
  ring_nf

lemma maximalW (closedK : IsClosed K) (hb : 1 < (b:ℝ)) (hk : K.Nonempty) :
    ∃ D : Set ℝ, (0:ℝ) ∈ D ∧ (witnesses K b D).Nonempty ∧
      ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D := by
  let S := {D : Set ℝ | (witnesses K b D).Nonempty}
  have H (c : Set (Set ℝ)) (hc : c ⊆ S) (hchain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    let : Nonempty c := hne.to_subtype
    obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun d : c => witnesses K b d) (fun i j => let ⟨e,he,hi,hj⟩ := hchain.directedOn _ i.2 _ j.2
        ⟨⟨e,he⟩,shrink hi,shrink hj⟩) (fun d => hc d.2) (fun d => compactW closedK)
        (fun d => (compactW closedK).isClosed)
    exact ⟨⋃₀ c, ⟨w,(mem_iInter.1 hw ⟨_,hne.some_mem⟩).1,fun a ⟨e,he,h⟩ => (mem_iInter.1 hw ⟨e,he⟩).2 a h⟩,
      fun _ => subset_sUnion_of_mem⟩
  obtain ⟨D,hD,hmax⟩ := zorn_subset_nonempty S H {0}
    ⟨(hk.some,1),⟨le_rfl,hb.le⟩,by rintro a rfl j; simpa using hk.some_mem⟩
  exact ⟨D,hD (mem_singleton _),hmax.1,fun _ h he => hmax.2 he h⟩

lemma transport (hbase : 1 < (b:ℝ)) (hmagn : Stable K b) {D : Set ℝ} {x r : ℕ → ℝ} {t s : ℝ} {j : ℕ → ℕ} {z : T}
    (hx : Tendsto x atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s))
    (h : ∀ i, ((x i:T),r i) ∈ witnesses K b D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    Fits K b D ((t:T)+z) (s * ((2:ℝ)^t * log 2)) := by
  intro a ha m
  have hd : HasDerivAt (fun y : ℝ => (2:ℝ)^y) (log 2) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (by norm_num : (0:ℝ)<2)
  let v := fun i => r i * a * (b:ℝ)^m / (b:ℝ)^j i
  have hv : Tendsto v atTop (𝓝 0) :=
    ((hr.mul_const a).mul_const _).div_atTop ((tendsto_pow_atTop_atTop_of_one_lt hbase).comp hj)
  have hD := (continuousAt_dslope_same.2 hd.differentiableAt).tendsto.comp hv
  rw [dslope_same, hd.deriv] at hD
  rw [add_assoc]
  refine hmagn (fun i => x i + v i) _ _ _ (by simpa using hx.add hv) (fun i => ?_) hj
    ((hz.add ((cont_cast.tendsto _).comp (((hr.mul ((((Real.continuous_const_rpow two_ne_zero).tendsto t).comp
      hx).mul hD)).mul_const a).mul_const ((b:ℝ)^m)))).congr fun i => ?_)
  · have hi := (h i).2 a ha (m-(j i:ℤ))
    rw [zpow_sub₀ (zero_lt_one.trans hbase).ne',zpow_natCast] at hi
    rw [AddCircle.coe_add]
    simpa only [v,div_eq_mul_inv,mul_assoc] using hi
  · have e := sub_smul_dslope (fun y : ℝ => (2:ℝ)^y) 0 (v i)
    have hc : (b:ℝ)^j i * v i = r i * a * (b:ℝ)^m := mul_div_cancel₀ _ (by positivity)
    simp only [Function.comp_apply, ← AddCircle.coe_add, smul_eq_mul, sub_zero, Real.rpow_zero,
      Real.rpow_add two_pos] at e ⊢
    congr 1
    linear_combination ((b:ℝ)^j i * 2^x i) * e - (2^x i * dslope (fun y : ℝ => (2:ℝ)^y) 0 (v i)) * hc

def core (K : Set T) (b : ℕ) (D : Set ℝ) : Set T := Prod.fst '' witnesses K b D

lemma chooseScale {D : Set ℝ} {x : ℕ → ℝ} (h : ∀ i, (x i:T) ∈ core K b D) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (s : ℝ), StrictMono φ ∧ 1 ≤ s ∧
      Tendsto r atTop (𝓝 s) ∧ ∀ i, ((x (φ i):T),r i) ∈ witnesses K b D := by
  have hm (i : ℕ) : ∃ r : ℝ, ((x i:T),r) ∈ witnesses K b D := by
    obtain ⟨⟨t,r⟩,hw,he⟩ := h i
    exact ⟨r,he ▸ hw⟩
  choose r hr using hm
  obtain ⟨s,hs,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x:=r) fun i => (hr i).1
  exact ⟨φ,r ∘ φ,s,hφ,hs.1,hlim,fun i => hr (φ i)⟩

lemma core_mag (hbase : 1 < (b:ℝ)) (hmagn : Stable K b) {D : Set ℝ} : Stable (core K b D) b := by
  intro x t j z hx h hj hz
  obtain ⟨φ,r,s,hφ,hs,hr,hw⟩ := chooseScale h
  obtain ⟨u,hu⟩ := normalizeW hbase (by positivity) (transport hbase hmagn (hx.comp hφ.tendsto_atTop) hr hw
    (hj.comp hφ.tendsto_atTop) (hz.comp hφ.tendsto_atTop))
  exact ⟨_,hu,rfl⟩

lemma full_of_shift (closedK : IsClosed K) (hbase : 1 < (b:ℝ)) {D : Set ℝ} (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D)
    {t : T} {r u : ℝ} (hr : 0 < r) (hb : u ≠ 0)
    (h : Fits K b D t r)
    (hs : ∀ j : ℤ, Fits K b D (t + ((u * (b:ℝ)^j : ℝ) : T)) r) :
    K = univ := by
  have H := hm _ subset_union_left ⟨_, (normalizeW hbase hr (D := D ∪ (· + u/r) '' D) (by
    rintro a (ha|⟨a,ha,rfl⟩) j
    · exact h a ha j
    rw [show r * (a+u/r) * (b:ℝ)^j = u * (b:ℝ)^j + r*a*(b:ℝ)^j by field_simp; ring, AddCircle.coe_add,
      ← add_assoc]
    exact hs j a ha j)).choose_spec⟩
  have step (n : ℕ) : (n : ℝ) * (u/r) ∈ D := by
    induction n with
    | zero => simpa using hd
    | succ n ih => simpa [add_mul] using H (Or.inr ⟨_,ih,rfl⟩)
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 0 ≤ (x - t + k)/u := hb.lt_or_gt.elim
    (fun hn => (exists_int_lt (t-x)).imp fun k hk => div_nonneg_of_nonpos (by linarith) hn.le)
    fun hn => (exists_int_gt (t-x)).imp fun k hk => div_nonneg (by linarith) hn.le
  have hl := ((tendsto_nat_floor_mul_div_atTop hk).comp (tendsto_pow_atTop_atTop_of_one_lt hbase)).mul_const u
  rw [div_mul_cancel₀ _ hb] at hl
  have hu := (tendsto_const_nhds (x := (t:T))).add ((cont_cast.tendsto _).comp hl)
  have hk0 : ((k:ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  rw [AddCircle.coe_add,hk0,add_zero,AddCircle.coe_sub,add_sub_cancel] at hu
  refine closedK.mem_of_tendsto hu (Eventually.of_forall fun i => ?_)
  have hv := h _ (step ⌊(x - t + k)/u * (b:ℝ)^i⌋₊) (-(i:ℤ))
  rw [zpow_neg, zpow_natCast, mul_left_comm r, mul_div_cancel₀ _ hr.ne', ← div_eq_mul_inv] at hv
  simpa only [Function.comp_apply, div_mul_eq_mul_div] using hv

lemma exits (hb : 1 < (b:ℝ)) {p : ℕ → T} (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ i, p i ≠ 0) :
    ∃ (φ : ℕ → ℕ) (u : ℝ), StrictMono φ ∧ u ≠ 0 ∧ ∀ j : ℤ,
      ∃ k : ℕ → ℕ, Tendsto (fun i => (b^(k i):ℕ) • p (φ i)) atTop
        (𝓝 ((u * (b:ℝ)^j : ℝ):T)) := by
  choose m d hl hu he hw using fun i => scaled97 hb (p i) (hn i)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hu
  refine ⟨φ,a,hφ,abs_pos.mp ((ge_of_tendsto' ha.abs fun i => hl (φ i)).trans_lt' (by positivity)),
    fun j => ?_⟩
  let h := (-j).toNat
  let n := j.toNat
  have hm : ∀ᶠ i in atTop, h ≤ m i := by
    have hz := hp.norm.const_mul ((b:ℝ)^h)
    rw [norm_zero, mul_zero] at hz
    filter_upwards [hz.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / (b:ℝ)))] with i hi
    by_contra! hlt
    exact hi.not_ge ((hl i).trans ((he i).le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb.le hlt.le) (norm_nonneg (p i)))))
  refine ⟨fun i => n + (m (φ i) - h), ((cont_cast.tendsto _).comp (ha.mul_const ((b:ℝ)^j))).congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hm] with i hi
  simp only [Function.comp_apply,pow_add,mul_smul,← hw _ _ hi,← AddCircle.coe_nsmul,nsmul_eq_mul]
  push_cast
  congr 1
  rw [show j = (n:ℤ) - h by dsimp [n,h]; omega,zpow_sub₀ (zero_lt_one.trans hb).ne',
    zpow_natCast,zpow_natCast]
  ring

lemma core_sub {D : Set ℝ} (hd : 0 ∈ D) : core K b D ⊆ K := by
  rintro _ ⟨w,hw,rfl⟩
  simpa using hw.2 0 hd 0

lemma hit {D : Set ℝ} (closedK : IsClosed K) (hbase : 1 < (b:ℝ)) (hmagn : Stable K b) (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D)
    {x : ℕ → ℝ} {t : ℝ} {j : ℕ → ℕ} {z : T} (hp : b • z = z)
    (hx : Tendsto x atTop (𝓝 t)) (hw : ∀ i, (x i:T) ∈ core K b D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z))
    (hne : ∀ i, (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T) ≠ z) : K = univ := by
  have hper (n : ℕ) : (b^n) • z = z := by induction n <;> simp [pow_succ, mul_smul, *]
  obtain ⟨φ,r,s,hφ,hs,hr,hw'⟩ := chooseScale hw
  have ht := hx.comp hφ.tendsto_atTop
  have hk := hj.comp hφ.tendsto_atTop
  have hc := hz.comp hφ.tendsto_atTop
  obtain ⟨ψ,u,hψ,hu,hex⟩ := exits hbase (tendsto_sub_nhds_zero_iff.2 hc) fun i => sub_ne_zero.2 (hne (φ i))
  refine full_of_shift closedK hbase hd hm (by positivity) hu (transport hbase hmagn ht hr hw' hk hc)
    fun m => ?_
  obtain ⟨k,hk'⟩ := hex m
  rw [add_assoc]
  refine transport hbase hmagn (ht.comp hψ.tendsto_atTop) (hr.comp hψ.tendsto_atTop) (fun i => hw' (ψ i))
    (tendsto_atTop_mono (fun i => Nat.le_add_left _ (k i)) (hk.comp hψ.tendsto_atTop))
    ((hk'.const_add z).congr fun i => ?_)
  simp only [Function.comp_apply,smul_sub,hper,add_sub_cancel,← AddCircle.coe_nsmul,nsmul_eq_mul,
    Nat.cast_pow,pow_add,mul_assoc]

lemma stable_pow (hk : Stable K 2) {h : ℕ} (hh : 0 < h) : Stable K (2 ^ h) :=
  fun x t j z hx hw hj hz => hk _ _ _ _ hx hw (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hh) hj)
    (by simpa only [Nat.cast_pow,pow_mul] using hz)

lemma liftSeq {h : ℕ} (hh : 0 < h) {x : ℕ → ℝ} {j : ℕ → ℕ} {t : ℝ}
    (hx : Tendsto x atTop (𝓝 t)) (hw : ∀ i, (x i:T) ∈ K) (hj : Tendsto j atTop atTop) :
    ∃ (y : ℕ → ℝ) (u : ℝ) (k φ : ℕ → ℕ), Tendsto y atTop (𝓝 u) ∧ (u:T) = (t:T) ∧
       (∀ i, (y i:T) ∈ K) ∧ Tendsto k atTop atTop ∧ Tendsto φ atTop atTop ∧
       ∀ i, ((((2:ℕ)^h:ℕ):ℝ)^k i * (2:ℝ)^y i : ℝ) =
         ((2:ℝ)^j (φ i) * (2:ℝ)^x (φ i) : ℝ) := by
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber fun i => (⟨j i % h,Nat.mod_lt _ hh⟩ : Fin h)
  choose φ hmem hgt using (Set.infinite_coe_iff.mp ha).exists_gt
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => (hgt i).le) tendsto_id
  have ha0 : ((a.val:ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨a.val,by simp⟩
  refine ⟨_,_,_,_,(hx.comp hφ).add_const (a.val:ℝ),by rw [AddCircle.coe_add,ha0,add_zero],fun i => ?_,
    (tendsto_atTop_atTop.2 fun n => ⟨n*h, fun m hm => (Nat.le_div_iff_mul_le hh).2 hm⟩).comp (hj.comp hφ),
    hφ,fun i => ?_⟩
  · simpa only [Function.comp_apply,AddCircle.coe_add,ha0,add_zero] using hw (φ i)
  have hd : h * (j (φ i) / h) + a.val = j (φ i) := by
    rw [← (congrArg Fin.val (hmem i) : j (φ i) % h = a.val),add_comm,Nat.mod_add_div]
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Real.rpow_add two_pos, Real.rpow_natCast]
  rw [← mul_assoc, mul_right_comm, ← pow_add, hd]

lemma stable_two {h : ℕ} (hh : 0 < h) (hk : Stable K (2 ^ h)) : Stable K 2 := by
  intro x t j z hx hw hj hz
  obtain ⟨y,u,k,φ,hy,hu,ha,hk',hφ,he⟩ := liftSeq hh hx hw hj
  rw [← hu]
  exact hk _ _ _ _ hy ha hk' ((hz.comp hφ).congr fun i => by simp only [Function.comp_apply,he,Nat.cast_ofNat])

theorem extract : OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := fun K hk hproper => by
  obtain ⟨A,hsub,ha,hmin⟩ := zorn_superset_nonempty {A : Set T | A.Nonempty ∧ IsClosed A ∧ Stable A 2}
    (fun c hc hchain hne => by
      have := hne.to_subtype
      exact ⟨⋂₀ c, ⟨IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (IsChain.directedOn hchain.symm) (fun d hd => (hc hd).1) (fun d hd => (hc hd).2.1.isCompact)
        fun d hd => (hc hd).2.1, isClosed_sInter fun d hd => (hc hd).2.1,
        fun x t j z hx hw hj hz d hd => (hc hd).2.2 x t j z hx (fun i => hw i d hd) hj hz⟩,
        fun _ => sInter_subset_of_mem⟩) K hk
  refine ⟨A,hsub,ha,fun _ h hh => hmin hh h,fun h hh z hp => ?_⟩
  have hb : 1 < ((2^h:ℕ):ℝ) := by exact_mod_cast Nat.one_lt_two_pow hh.ne'
  have hmag := stable_pow ha.2.2 hh
  obtain ⟨D,hd,hw,hm⟩ := maximalW ha.2.1 hb ha.1
  have hall : A ⊆ core A (2^h) D :=
    hmin ⟨hw.image _,((compactW ha.2.1).image continuous_fst).isClosed,
      stable_two hh (core_mag hb hmag)⟩ (core_sub hd)
  by_contra! hbad
  choose x hx ha' j hj hn hd' using fun i : ℕ => hbad (1/((i:ℝ)+1)) (by positivity) i
  obtain ⟨t,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨y,u,k,φ,hy,_,hw',hk',hφ,he⟩ := liftSeq hh ht (fun i => hall (ha' (ψ i)))
    ((tendsto_atTop_mono hj tendsto_id).comp hψ.tendsto_atTop)
  exact hproper (eq_univ_of_subset hsub (hit ha.2.1 hb hmag hd hm hp hy hw' hk'
    (((tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => (hd' i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)).comp (hψ.tendsto_atTop.comp hφ)).congr
      fun i => by rw [he]; rfl)
    fun i => by rw [he]; exact hn _))

end Periodic104

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact Periodic104.extract
