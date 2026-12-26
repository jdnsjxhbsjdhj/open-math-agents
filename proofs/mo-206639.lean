import OMAStatements.S_mo_206639
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

-- Problem: Doubly slice knots and an embedding of 4-manifold
-- Upstream: formal-conjectures statements/mo-206639.lean:0 (declaration OMA.S_mo_206639.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/206639 (user156937, CC BY-SA).
-- Crux: matching only the inner collar gives a locally invertible map with
-- a singleton fiber, hence an ambient map. Transport its germ back along
-- the supported motion conjugated through the first embedding.

open Filter Set Metric OMA.S_mo_206639
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_206639

variable {n : ℕ∞ω} {f j g k w : S4 → S4} {x : S4} {U C V D : Set S4}

private theorem cont (h : Reg n f x) : ContinuousAt f x :=
  ContMDiffAt.continuousAt h

private theorem comp (hg : Reg n g (f x)) (hf : Reg n f x) :
    Reg n (g ∘ f) x := ContMDiffAt.comp x hg hf

private theorem cong (h : Reg n f x) (e : g =ᶠ[𝓝 x] f) :
    Reg n g x := ContMDiffAt.congr_of_eventuallyEq h e

private def Local (n : ℕ∞ω) (w : S4 → S4) (x : S4) : Prop :=
  Reg n w x ∧ ∃ a : S4 → S4, Reg n a (w x) ∧
    (∀ᶠ z in 𝓝 x, a (w z) = z) ∧ ∀ᶠ y in 𝓝 (w x), w (a y) = y

private theorem patch (hu : IsOpen U) (hf : Emb n U f j) (hx : x ∈ U)
    (e : EqOn w f U) : Local n w x := by
  obtain ⟨r, s, l, t⟩ := hf x hx
  refine ⟨cong r (Filter.eventually_of_mem (hu.mem_nhds hx) fun _ hz => e hz), j, ?_⟩
  rw [e hx]
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hu.mem_nhds hx] with z hz
    rw [e hz, (hf z hz).2.2.1]
  · have H := (cont s).preimage_mem_nhds (hu.mem_nhds (l.symm ▸ hx : j (f x) ∈ U))
    filter_upwards [H, t] with y hy h
    exact (e hy).trans h

-- A direct single-sheet argument. On the compact source, the singleton
-- fibers form an open set in the target. Distinct inverse branches remain
-- distinct locally, so this set is closed as well.
private theorem oneSheet (h : ∀ x, Local n w x)
    (h₀ : ∃ y, ∃! x, w x = y) : ∃ W : S4 ≃ S4, Ambient n W ∧ ⇑W = w := by
  classical
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x => cont (h x).1
  let A := {y | ∃! x, w x = y}
  have op : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨x, rfl, u⟩
    obtain ⟨a, _, l, r⟩ := (h x).2
    have H := hw.isClosedMap.eventually_nhds_fiber (p := fun z => a (w z) = z) (w x)
      (fun z hz => by rw [u z hz]; exact l)
    filter_upwards [H, r] with b hb hr
    refine ⟨a b, hr, fun t ht => ?_⟩
    exact (hb t ht).symm.trans (congrArg a ht)
  have cl : IsClosed A := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    by_cases h0 : ∃ x, w x = y
    · obtain ⟨x, rfl⟩ := h0
      have h1 : ∃ z, w z = w x ∧ z ≠ x := by
        by_contra! h1
        exact hy ⟨x, rfl, h1⟩
      obtain ⟨z, hz, ne⟩ := h1
      obtain ⟨a, ra, la, ha⟩ := (h x).2
      obtain ⟨b, rb, lb, hb⟩ := (h z).2
      have Z := lb.self_of_nhds
      rw [hz] at rb hb Z
      have H := ((cont rb).ne_iff_eventually_ne (cont ra)).mp
        (by rwa [Z, la.self_of_nhds])
      filter_upwards [H, ha, hb] with t ht ht₁ ht₂
      exact fun he => ht (ExistsUnique.unique he ht₂ ht₁)
    · have H := hw.isClosedMap.eventually_nhds_fiber (p := fun _ => False) y
        (fun z hz => (h0 ⟨z, hz⟩).elim)
      filter_upwards [H] with t ht
      rintro ⟨z, hz, _⟩
      exact ht z hz
  have : PreconnectedSpace S4 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
                               norm_num) _ _)
  have hA := IsClopen.eq_univ (s := A) ⟨cl, op⟩ h₀
  have cov (y : S4) : ∃! x, w x = y := show y ∈ A from hA ▸ mem_univ y
  let W := Equiv.ofBijective w
    ⟨fun x z e => (cov (w z)).unique e rfl, fun y => (cov y).exists⟩
  refine ⟨W, ⟨fun x => (h x).1, ?_⟩, rfl⟩
  intro y
  obtain ⟨x, rfl⟩ := W.surjective y
  obtain ⟨a, ra, _, ha⟩ := (h x).2
  refine cong ra ?_
  filter_upwards [ha] with t ht
  exact W.injective ((W.apply_symm_apply t).trans ht.symm)

private theorem fill (hc : IsOpen C) (hv : IsOpen V) (cu : C ⊆ U)
    (cover : C ∪ V = univ) (meet : (C ∩ V).Nonempty)
    (hf : Emb n U f j) (hg : Emb n V g k) (agree : EqOn f g (C ∩ V)) :
    ∃ W : S4 ≃ S4, Ambient n W ∧ EqOn W f C := by
  classical
  let w := C.piecewise f g
  have left : EqOn w f C := fun _ h => by simp [w,h]
  have right : EqOn w g V := by
    intro x hx
    by_cases a : x ∈ C
    · exact (left a).trans (agree ⟨a, hx⟩)
    · simp [w,a]
  have cv (x : S4) : x ∈ C ∨ x ∈ V := show x ∈ C ∪ V from cover ▸ mem_univ x
  have loc (x : S4) : Local n w x := by
    rcases cv x with a | b
    · exact patch hc (fun z hz => hf z (cu hz)) a left
    · exact patch hv hg b right
  obtain ⟨x, a, b⟩ := meet
  have un : ∃! z, w z = w x := by
    refine ⟨x, rfl, ?_⟩
    intro z e
    rcases cv z with t | t
    · rw [left t, left a] at e
      exact (hf z (cu t)).2.2.1.symm.trans ((congrArg j e).trans (hf x (cu a)).2.2.1)
    · rw [right t, right b] at e
      exact (hg z t).2.2.1.symm.trans ((congrArg k e).trans (hg x b).2.2.1)
  obtain ⟨W, H, e⟩ := oneSheet loc ⟨w x, un⟩
  exact ⟨W, H, by rw [e]; exact left⟩

private theorem keep (h : S4 ≃ S4) (fix : EqOn h id Dᶜ) (du : D ⊆ U) :
    MapsTo h U U := by
  intro x hx
  by_contra ht
  have he : h (h x) = h x := fix (show h x ∈ Dᶜ from fun hy => ht (du hy))
  exact ht ((h.injective he).symm ▸ hx)

open Classical in
private noncomputable def push (U : Set S4) (f j : S4 → S4) (h : S4 ≃ S4)
    (y : S4) : S4 :=
  if y ∈ f '' U then f (h (j y)) else y

private theorem pushAt (hf : Emb n U f j) (h : S4 ≃ S4) (hx : x ∈ U) :
    push U f j h (f x) = f (h x) := by
  simp only [push, if_pos (mem_image_of_mem f hx), (hf x hx).2.2.1]

private theorem pushInv (hf : Emb n U f j) (h : S4 ≃ S4) (hu : MapsTo h U U) :
    Function.LeftInverse (push U f j h.symm) (push U f j h) := by
  intro y
  by_cases ey : y ∈ f '' U
  · obtain ⟨x, hx, rfl⟩ := ey
    rw [pushAt hf h hx, pushAt hf h.symm (hu hx), h.symm_apply_apply]
  · simp [push, ey]

private theorem pushReg (hf : Emb n U f j) (h : S4 ≃ S4) (rh : ∀ x, Reg n h x)
    (ou : IsOpen U) (cd : IsClosed D) (du : D ⊆ U) (fix : EqOn h id Dᶜ) (y : S4) :
    Reg n (push U f j h) y := by
  by_cases ey : y ∈ f '' U
  · obtain ⟨x, hx, rfl⟩ := ey
    obtain ⟨_, rj, l, r⟩ := hf x hx
    have tj : j (f x) ∈ U := by rwa [l]
    have hu := keep h fix du
    refine cong (comp (g := f) (f := h ∘ j) (hf _ (hu tj)).1
      (comp (rh _) rj)) ?_
    have near := (cont rj).preimage_mem_nhds (ou.mem_nhds tj)
    filter_upwards [near, r] with z hz he
    exact if_pos (show z ∈ f '' U from ⟨j z, hz, he⟩)
  · have c : IsClosed (f '' D) := (cd.isCompact.image_of_continuousOn
      (show ContinuousOn f D from fun x hx => (cont (hf x (du hx)).1).continuousWithinAt)).isClosed
    have yout : y ∈ (f '' D)ᶜ := fun e => ey (image_mono du e)
    refine cong (f := id) contMDiffAt_id ?_
    filter_upwards [c.isOpen_compl.mem_nhds yout] with z hz
    by_cases e : z ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := e
      have nd : x ∈ Dᶜ := fun a => hz (mem_image_of_mem f a)
      rw [pushAt hf h hx, fix nd]
      rfl
    · exact if_neg e

private theorem transfer (hf : Emb n U f j) (ou : IsOpen U)
    (h : S4 ≃ S4) (rh : Ambient n h) (cd : IsClosed D)
    (du : D ⊆ U) (fix : EqOn h id Dᶜ) :
    ∃ B : S4 ≃ S4, Ambient n B ∧ ∀ x ∈ U, B.symm (f (h x)) = f x := by
  have fi : EqOn h.symm id Dᶜ := fun x hx =>
    (h.symm_apply_eq.mpr (fix hx).symm)
  let B : S4 ≃ S4 := ⟨push U f j h, push U f j h.symm,
    pushInv hf h (keep h fix du), pushInv hf h.symm (keep h.symm fi du)⟩
  refine ⟨B, ⟨pushReg hf h rh.1 ou cd du fix, pushReg hf h.symm rh.2 ou cd du fi⟩, ?_⟩
  intro x hx
  exact B.symm_apply_eq.mpr (pushAt hf h hx).symm

private theorem inheritCut {K : Set S4} {tr : Bool} (hk : K ⊆ E)
    (hf : Cut n tr K f) (e : ∀ x ∈ E, g =ᶠ[𝓝 x] f) : Cut n tr K g := by
  constructor
  · rw [hf.1]
    ext x
    by_cases hx : x ∈ E
    · simp [hx, (e x hx).eq_of_nhds]
    · simp [hx]
  · intro ht x hx
    obtain ⟨a, ha, r, s, t⟩ := hf.2 ht x hx
    refine ⟨a, ha, r, s, ?_⟩
    filter_upwards [e x (hk hx), t] with z hz h
    rwa [hz]

theorem solve : type_of% @OMA.S_mo_206639.main := by
  intro n _ U C V ou oc ov cu cover meet eu mark tr K hk
  constructor
  · rintro ⟨F, rF, cut⟩
    have H (A : Set S4) : Emb n A F F.symm := fun x _ =>
      ⟨rF.1 x, rF.2 _, F.symm_apply_apply _, Eventually.of_forall F.apply_symm_apply⟩
    exact ⟨F, F.symm, F, F.symm, H U, H V, fun _ _ => rfl, cut⟩
  · obtain ⟨h, rh, into, D, cd, du, fix⟩ := mark
    rintro ⟨f, j, g, k, hf, hg, agree, cut⟩
    obtain ⟨W, rw', left⟩ := fill oc ov cu cover meet hf hg agree
    obtain ⟨B, rb, inv⟩ := transfer hf ou h rh cd du fix
    let F := (h.trans W).trans B.symm
    have rF : Ambient n F := by
      exact ⟨fun x => comp (g := B.symm) (f := W ∘ h) (rb.2 _) (comp (rw'.1 _) (rh.1 x)),
        fun x => comp (g := h.symm) (f := W.symm ∘ B) (rh.2 _) (comp (rw'.2 _) (rb.1 x))⟩
    refine ⟨F, rF, inheritCut hk cut ?_⟩
    intro x hx
    filter_upwards [ou.mem_nhds (eu hx), (cont (rh.1 x)).preimage_mem_nhds
      (oc.mem_nhds (into hx))] with z hz hc
    change B.symm (W (h z)) = f z
    rw [left hc, inv z hz]

end OMA.P_mo_206639

theorem OMA.solution : type_of% @OMA.S_mo_206639.main :=
  OMA.P_mo_206639.solve
