import OMAStatements.S_mo_109774
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Problem: A proof of the gluing axiom of a TQFT
-- Upstream: formal-conjectures statements/mo-109774.lean:0 (declaration OMA.S_mo_109774.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/109774 (user22741, CC BY-SA)
-- Bakalov–Kirillov, §4.4, Step 3 and Figure 4.8.
-- Crux: take two coupons of empty type in the same S³. Sewing admits a
-- circle map winding once along a closed path. Cancellation leaves two
-- cubes glued along the whole boundary, on which every circle map lifts.
-- No claim against the gluing law of an anomaly-free TQFT: this disproves
-- the literal single-link surgery instruction in Step 3.

open unitInterval OMA.S_mo_109774

namespace OMA.P_mo_109774

abbrev T := AddCircle (1 : ℝ)
abbrev proj : ℝ → T := fun r => r

def emptyPair : Diagram 0 0 0 where
  port := Fin.elim0
  arc := Fin.elim0
  torus := Fin.elim0
  genus := Fin.elim0
  other := fun j => Fin.elim0 j

lemma legit : Regular emptyPair := by
  refine ⟨?_, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun k => Fin.elim0 k⟩
  rintro (⟨i,_⟩|⟨j,_⟩|⟨l,_⟩)
  · exact Fin.elim0 i
  · exact Fin.elim0 j
  · exact Fin.elim0 l

def outer (x : K) : outside emptyPair :=
  ⟨x, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun k => Fin.elim0 k⟩

def inner (x : K) : spliced emptyPair := ⟨x, fun i => Fin.elim0 i⟩

lemma cover : IsCoveringMap proj := AddCircle.isCoveringMap_coe (1 : ℝ)

def time (x : K) : ℝ := max 0 (min 1 (level x - 1))

lemma ctTime : Continuous time := by
  unfold time level
  fun_prop

lemma turn : proj 0 = proj 1 := by
  symm
  exact AddCircle.coe_period (1 : ℝ)

lemma winding {x y : K} (lo : level x ≤ 1) (hm : reflected x y) :
    proj (time x) = proj (time y) := by
  have hi : 2 ≤ level y := by linarith [hm.2]
  have hx : time x = 0 := max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr lo))
  have hy : time y = 1 := by
    unfold time
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  rw [hx,hy,turn]

def clock : SewParts emptyPair → T
  | .inl x => proj (time x.val)
  | .inr (.inl y) => proj (time y.val)
  | .inr (.inr (j,_)) => Fin.elim0 j

lemma compatible : ∀ a b, Sew emptyPair a b → clock a = clock b := by
  intro a b h
  cases h with
  | side x y same _ => exact congrArg (proj ∘ time) same
  | ends x y _ lo hm => exact winding lo hm
  | faces x y lo hm => exact winding lo.le hm
  | walls i => exact Fin.elim0 i
  | fill j => exact Fin.elim0 j

def phase : Quot (Sew emptyPair) → T := Quot.lift clock compatible

lemma ctPhase : Continuous phase := by
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  refine ⟨cover.continuous.comp (ctTime.comp continuous_subtype_val),?_⟩
  apply continuous_sum_dom.mpr
  refine ⟨cover.continuous.comp (ctTime.comp continuous_subtype_val),?_⟩
  exact continuous_of_const (fun x y => Fin.elim0 x.1)

def seamPath (t : I) := Quot.mk (Sew emptyPair) (.inl (outer (t,0,0)))

lemma noLift (L : Quot (Sew emptyPair) → ℝ) (hl : Continuous L)
    (e : ∀ x, proj (L x) = phase x) : False := by
  have loop : seamPath 0 = seamPath 1 := by
    apply Quot.sound
    apply Sew.ends
    · exact Or.inl rfl
    · change 3 * ((0 : I) : ℝ) ≤ 1
      norm_num
    · refine ⟨rfl, ?_⟩
      change 3 * ((0 : I) : ℝ) + 3 * ((1 : I) : ℝ) = 3
      norm_num
  have hp : Continuous seamPath := by
    unfold seamPath
    apply continuous_quot_mk.comp
    apply continuous_inl.comp
    unfold outer
    fun_prop
  let d : I → ℝ := fun t => L (seamPath t) - time (t,0,0)
  have hc : Continuous d := (hl.comp hp).sub (ctTime.comp (by fun_prop))
  have hd : ∀ t, proj (d t) = 0 := by
    intro t
    change (↑(L (seamPath t) - time (t,0,0)) : T) = 0
    rw [AddCircle.coe_sub,sub_eq_zero]
    exact e (seamPath t)
  have hh := cover.const_of_comp hc (fun i j => (hd i).trans (hd j).symm) 0 1
  have h0 : time (0,0,0) = 0 := by norm_num [time,level]
  have h1 : time (1,0,0) = 1 := by norm_num [time,level]
  unfold d at hh
  rw [loop,h0,h1] at hh
  linarith

def shrink (tx : I × K) : K :=
  (tx.1 * tx.2.1, tx.1 * tx.2.2.1, tx.1 * tx.2.2.2)

lemma cubeLift (f : K → T) (hf : Continuous f) (r : ℝ) (hr : proj r = f (0,0,0)) :
    ∃ L : K → ℝ, Continuous L ∧ L (0,0,0) = r ∧ ∀ x, proj (L x) = f x := by
  have sc {u : I × K → I} (hu : Continuous u) :
      Continuous (fun z : I × K => z.1 * u z) := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp hu)
  have cs : Continuous shrink :=
    (sc continuous_snd.fst).prodMk ((sc continuous_snd.snd.fst).prodMk
      (sc continuous_snd.snd.snd))
  let H : C(I × K, T) := ⟨f ∘ shrink, hf.comp cs⟩
  let R₀ := ContinuousMap.const K r
  have hb : ∀ x, H (0,x) = proj (R₀ x) := by
    intro x
    change f (shrink (0,x)) = proj r
    simp [shrink,hr]
  let L := cover.liftHomotopy H R₀ hb
  have hl : ∀ z, proj (L z) = f (shrink z) :=
    fun z => congrFun (cover.liftHomotopy_lifts H R₀ hb) z
  have fixed : ∀ t : I, proj (L (t,0,0,0)) = f (0,0,0) :=
    fun t => by rw [hl]; simp [shrink]
  refine ⟨fun x => L (1,x), L.continuous.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · have eq := cover.const_of_comp (g := fun t => L (t,0,0,0))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t u => (fixed t).trans (fixed u).symm) 1 0
    exact eq.trans (cover.liftHomotopy_zero H R₀ hb _)
  · intro x
    rw [hl]
    simp [shrink]

lemma boundary {a b : K → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h0 : a (0,0,0) = b (0,0,0))
    (h : ∀ x, skin x → proj (a x) = proj (b x)) :
    ∀ x, skin x → a x = b x := by
  have ends (i : I) (hi : i = 0 ∨ i = 1) (e : a (i,0,0) = b (i,0,0)) (z : D) :
      a (i,z) = b (i,z) := by
    have hu : ∀ w : D, skin (i,w) := fun _ => hi.elim Or.inl (fun h1 => Or.inr (Or.inl h1))
    exact congrFun (cover.eq_of_comp_eq
      (ha.comp (continuous_const.prodMk continuous_id))
      (hb.comp (continuous_const.prodMk continuous_id))
      (funext fun w => h (i,w) (hu w)) (0,0) e) z
  have sides (z : D) (hz : rim z) (t : I) : a (t,z) = b (t,z) := by
    exact congrFun (cover.eq_of_comp_eq
      (ha.comp (continuous_id.prodMk continuous_const))
      (hb.comp (continuous_id.prodMk continuous_const))
      (funext fun s => h (s,z) (Or.inr (Or.inr hz))) 0 (ends 0 (.inl rfl) h0 z)) t
  rintro ⟨t,z⟩ htz
  change t = 0 ∨ t = 1 ∨ rim z at htz
  rcases htz with rfl|rfl|hz
  · exact ends 0 (.inl rfl) h0 z
  · exact ends 1 (.inr rfl) (sides (0,0) (.inl rfl) 1) z
  · exact sides z hz t

def liftParts (a b : K → ℝ) : CutParts emptyPair → ℝ
  | .inl x => a x.val
  | .inr (.inl y) => b y.val
  | .inr (.inr (.inl (j,_))) => Fin.elim0 j
  | .inr (.inr (.inr (j,_))) => Fin.elim0 j

lemma doubleLift (f : Quot (Cut emptyPair) → T) (hf : Continuous f) :
    ∃ L : Quot (Cut emptyPair) → ℝ, Continuous L ∧ ∀ x, proj (L x) = f x := by
  let l : K → Quot (Cut emptyPair) := fun x => Quot.mk _ (.inl (outer x))
  let r : K → Quot (Cut emptyPair) := fun x => Quot.mk _ (.inr (.inl (inner x)))
  have cl : Continuous l :=
    continuous_quot_mk.comp (continuous_inl.comp (show Continuous outer by unfold outer; fun_prop))
  have cr : Continuous r :=
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp (show Continuous inner by unfold inner; fun_prop)))
  have hm : ∀ x, skin x → l x = r x :=
    fun x hx => Quot.sound (Cut.shell (outer x) (inner x) rfl hx)
  obtain ⟨z,hz⟩ : ∃ z, proj z = f (l (0,0,0)) :=
    QuotientAddGroup.mk_surjective _
  obtain ⟨a,ha,az,ae⟩ := cubeLift (f ∘ l) (hf.comp cl) z hz
  obtain ⟨b,hb,bz,be⟩ := cubeLift (f ∘ r) (hf.comp cr) z
    (hz.trans (congrArg f (hm _ (.inl rfl))))
  have agree := boundary ha hb (az.trans bz.symm)
    (fun x hx => (ae x).trans ((congrArg f (hm x hx)).trans (be x).symm))
  have glue : ∀ x y, Cut emptyPair x y → liftParts a b x = liftParts a b y := by
    intro x y he
    cases he with
    | shell x y same h => exact (agree x.val h).trans (congrArg b same)
    | fill j => exact Fin.elim0 j
    | arc i => exact Fin.elim0 i
    | bridge i => exact Fin.elim0 i
  have ct : Continuous (liftParts a b) := by
    apply continuous_sum_dom.mpr
    refine ⟨ha.comp continuous_subtype_val, continuous_sum_dom.mpr ⟨hb.comp continuous_subtype_val,?_⟩⟩
    exact continuous_sum_dom.mpr ⟨continuous_of_const (fun x _ => Fin.elim0 x.1),
      continuous_of_const (fun x _ => Fin.elim0 x.1)⟩
  refine ⟨Quot.lift _ glue,continuous_quot_lift glue ct,?_⟩
  intro x
  induction x using Quot.inductionOn with
  | _ x =>
    rcases x with (x|x|⟨j,_⟩|⟨i,_⟩)
    · exact ae x.val
    · exact be x.val
    · exact Fin.elim0 j
    · exact Fin.elim0 i

end OMA.P_mo_109774

open OMA.P_mo_109774

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109774.main) := by
  intro h
  obtain ⟨e⟩ := h 0 0 0 emptyPair legit
  obtain ⟨L,hl,he⟩ := doubleLift (phase ∘ e.symm) (ctPhase.comp e.symm.continuous)
  apply noLift (L ∘ e) (hl.comp e.continuous)
  intro x
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using he (e x)
