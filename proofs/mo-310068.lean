import OMAStatements.S_mo_310068

/-!
# The orbit framing from just the involution
Source: https://mathoverflow.net/questions/310068/circle-actions-on-simply-connected-spin-manifolds
Credit: @Cameron-Lyons

Take an invariant metric. Effectiveness makes a principal orbit free:
the principal stabilizer in this abelian action fixes a dense set.
Use its positive unit tangent as first vector. A choice of initial
normal basis gives F by transport, and all choices are homotopic.
Normalize the second normal basis at the start by a constant rotation,
which leaves its class unchanged. Pulling its vectors back by the
action gives exactly the loop d of adapted frames in the statement.
Free nullhomotopy and based nullhomotopy coincide for such a loop
(one can multiply by a time-dependent constant to fix the basepoint).

The spin double cover has sheet switch multiplication by -1. Its
total space P is connected, since both the base and Spin(n) are.
In the fiber the preimage K of the adapted frames is a translate of
Spin(n-1), simply connected for n ≥ 4. These facts give SpinCover and
Adapted. With the Lie tangent framing the induced spin normal framing
is the one for which tangent followed by the normal frame lifts closed.
Indeed it is the projection of a spin frame along the circle, after
fixing the tangent. Compare P. Konstantis, Lemma 3.1,
https://link.springer.com/article/10.1007/s12188-020-00228-6 .
There are just two classes, since π₁ SO(n-1) has order two. For
the framing inducing the bounding spin structure on the orbit the
test reverses: a boundary tangent and radial pair turns once in a disk.

Here is one practical test that needs no fixed point. Take any
oriented frame and any path to its image under the derivative of the
half-turn τ. Lift this path to the spin cover and then lift its τ-image
starting at the new endpoint. Agreement in the Lie convention holds
exactly when the second path ends where the first began. In particular
the answer is common to all principal orbits and only uses τ. If τ
acts freely on the manifold, the equivalent evenLift test just says
M/⟨τ⟩ is spin. An involutive lift commutes with the spin group by
connectedness and covering uniqueness, so the quotient gives a spin
bundle. Conversely pull one back, using uniqueness on simply connected M.

If τ fixes y, its negative tangent eigenspace has even dimension 2r,
the codimension of the fixed component. Split it into r orthogonal
two-planes. In the spin fiber at y take the lifts of their half-turns.
These are products of two perpendicular unit Clifford vectors, hence
square to -1 and commute for disjoint planes. Their product covers the
derivative in a frame diagonalizing it. This gives the data j, z and l
in fixedPointTest, with j identifying the whole spin fiber by right
multiplication from a chosen spin frame. Thus the test is r even, or
codimension divisible by four. Compare Atiyah and Bott, A Lefschetz
fixed point formula for elliptic complexes II, pp. 487–488,
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/abott2.pdf#page=38 .

The arguments below work directly with the covering maps and the
action on frames. In particular no group action on the spin bundle
or comparison of framings is assumed.
-/

namespace OMA.S_mo_310068

open scoped unitInterval

variable {P E K H J : Type} [TopologicalSpace P] [TopologicalSpace E]
  {π : P → E} {s : P → P} {R : ℝ → E → E} [TopologicalSpace K] [TopologicalSpace H]
  [SimplyConnectedSpace K] {q : K → H} {i : K → P} {b : H → E} {k : K} [Group J]

/-- A lift of the half-turn motion, starting at the identity. -/
structure Circuit (π : P → E) (R : ℝ → E → E) where
  go : C(I × P, P)
  start : ∀ x, go (0,x) = x
  over : ∀ t x, π (go (t,x)) = R t (π x)

lemma circuit_exists (C : SpinCover π s) (M : Motion R) : Nonempty (Circuit π R) :=
  let F : C(I × P, E) := ⟨fun a => R a.1 (π a.2), by
    have := C.cov.continuous; have := M.cont; fun_prop⟩
  ⟨C.cov.liftHomotopy F (.id P) (fun _ => M.start _), C.cov.liftHomotopy_zero _ _ _,
    fun t x => congrFun (C.cov.liftHomotopy_lifts F (.id P) (fun _ => M.start _)) (t,x)⟩

/-- The lift of the half-turn itself. -/
def half (L : Circuit π R) : C(P,P) := L.go.curry 1

/-- The same identity applies to a pair of arcs, a global lift, or a
single spin fiber. The two possible choices on a connected domain
differ by a switch which cancels on the second step. -/
lemma two_steps (C : SpinCover π s) (L : Circuit π R)
    {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → P} (hf : Continuous f) (hg : Continuous g)
    (hover : ∀ t, π (g t) = R 1 (π (f t))) (a b : A) (h : g a = f b) :
    g b = half L (half L (f a)) := by
  have eq (t) : π (g t) = π (half L (f t)) := (hover t).trans (L.over 1 _).symm
  rcases C.fiber _ _ (eq a) with ha | ha
  · have h' : ∀ t, g t = half L (f t) :=
      congrFun (C.cov.eq_of_comp_eq hg (by fun_prop) (funext eq) a ha)
    rw [h', ← ha, h]
  · have h' : ∀ t, g t = s (half L (f t)) := congrFun (C.cov.eq_of_comp_eq hg
      (C.cont.comp (by fun_prop)) (funext fun t => (eq t).trans (C.over _).symm) a ha)
    have hs (u) : half L (s u) = s (half L u) := congrFun (C.cov.eq_of_comp_eq
      (g₁ := fun t : I => L.go (t,s u)) (g₂ := fun t => s (L.go (t,u)))
      (by fun_prop) (C.cont.comp (by fun_prop)) (funext fun t => by simp [C.over, L.over])
      0 (by simp [L.start])) 1
    rw [h', ← h, ha, hs, C.flip]

lemma end_over (M : Motion R) (L : Circuit π R) (u : P) : π (half L (half L u)) = π u := by
  norm_num [half, L.over, ← M.add, M.period]

variable [ConnectedSpace P]

lemma even_iff (C : SpinCover π s) (M : Motion R) (L : Circuit π R) (x : P) :
    evenLift π (R 1) ↔ half L (half L x) = x :=
  ⟨fun ⟨T,hT,hπ,hI⟩ => (two_steps C L continuous_id hT hπ x (T x) rfl).symm.trans (hI x),
    fun h => ⟨half L, (half L).2, (L.over 1 ·), congrFun (C.cov.eq_of_comp_eq
      (g₁ := fun u => half L (half L u)) (by fun_prop) continuous_id (funext (end_over M L)) x h)⟩⟩

lemma end_test (C : SpinCover π s) (M : Motion R) (L : Circuit π R)
    (u v : P) (he : π u = π v) :
    half L (half L u) = v ↔ (u = v ↔ evenLift π (R 1)) := by
  rw [even_iff C M L u]
  rcases C.fiber _ _ he.symm with e | e <;> rcases C.fiber _ _ (end_over M L u) with h | h <;>
    simp [e, h, C.free u, (C.free u).symm]

/-! ## Detecting nullhomotopy in the adapted frames -/

lemma null_iff (cov : IsCoveringMap q) (d : Path (q k) (q k)) (D : C(I,K))
    (hD : q ∘ D = d) (h0 : D 0 = k) :
    d.Homotopic (Path.refl (q k)) ↔ D 1 = k := by
  constructor
  · intro h
    have e := cov.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := d.toContinuousMap) (γ₁ := .const I (q k)) h k d.source rfl
    rw [← (cov.eq_liftPath_iff' d.source).mpr ⟨hD,h0⟩] at e
    exact e.trans (DFunLike.congr_fun (cov.liftPath_const (e := k) rfl) 1)
  · intro h1
    let p : Path k k := ⟨D,h0,h1⟩
    rw [← (Path.ext hD : p.map cov.continuous = d)]
    exact (SimplyConnectedSpace.paths_homotopic p (.refl k)).map ⟨q,cov.continuous⟩

/-! ## Lifting the normal framing and reading its endpoint -/

lemma compare_twist (C : SpinCover π s) (A : Adapted π q i b)
    (M : Motion R) (L : Circuit π R) (d : Path (q k) (q k)) :
    closes π R i b k d ↔ (d.Homotopic (Path.refl (q k)) ↔ evenLift π (R 1)) := by
  obtain ⟨D,hD,h0⟩ := A.cov.exists_path_lifts d.toContinuousMap k d.source
  let U : C(I,P) := ⟨fun t => L.go (t, L.go (t, i (D t))), by have := A.cont; fun_prop⟩
  have u0 : U 0 = i k := (L.start _).trans ((L.start _).trans (congrArg i h0))
  have hu (t) : π (U t) = R (2 * (t : ℝ)) (b (d t)) := by
    have ht : q (D t) = d t := congrFun hD t
    change π (L.go _) = _
    rw [L.over, L.over, A.square, ht, two_mul, M.add]
  have eq : π (i (D 1)) = π (i k) := by
    rw [A.square, A.square]
    exact congrArg b ((congrFun hD 1).trans d.target)
  rw [null_iff A.cov d D hD h0, ← A.incl.eq_iff, ← end_test C M L _ _ eq]
  exact ⟨fun ⟨V,v0,v1,hV⟩ => (congrFun (C.cov.eq_of_comp_eq U.continuous V.continuous
    (funext fun t => (hu t).trans (hV t).symm) 0 (u0.trans v0.symm)) 1).trans v1,
    fun h => ⟨U,u0,h,hu⟩⟩

/-! ## A fixed point of the half-turn -/

lemma blocks_square (z : J) (l : List J) (hc : l.Pairwise Commute)
    (hs : ∀ u ∈ l, u^2 = z) : l.prod^2 = z^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, (Commute.list_prod_right l a (List.pairwise_cons.1 hc).1).mul_pow,
      hs a (by simp), ih hc.of_cons (fun u hu => hs u (by simp [hu])), List.length_cons,
      pow_succ']

end OMA.S_mo_310068

/-! ## The two conventions, the two-arc calculation and the fixed point test -/

theorem OMA.solution : type_of% @OMA.S_mo_310068.main :=
  ⟨by
    intro P E K H _ _ _ _ _ _ π s q i b k R C A M
    obtain ⟨L⟩ := OMA.S_mo_310068.circuit_exists C M
    have cmp := OMA.S_mo_310068.compare_twist (k := k) C A M L
    obtain ⟨l,hl,hne⟩ := A.other k
    let p := PathConnectedSpace.somePath k l
    let d := (p.map A.cov.continuous).cast rfl hl.symm
    have h := (cmp (Path.refl _)).trans (iff_true_left (Path.Homotopic.refl _))
    have h' := (cmp d).trans (iff_false_left (mt (OMA.S_mo_310068.null_iff A.cov d
      p.toContinuousMap rfl p.source).1 fun h => hne (p.target.symm.trans h)))
    refine ⟨?_, ?_, cmp, fun U hu => ?_, fun U V ⟨h0,hV⟩ => ?_⟩
    · exact (em _).elim (⟨_,h.2 ·⟩) (⟨_,h'.2 ·⟩)
    · exact (em _).elim (fun he => ⟨_,(h'.1 · he)⟩) (⟨_,mt h.1 ·⟩)
    · exact (C.cov.exists_path_lifts ⟨_, (M.cont.uncurry_left 1).comp
        (C.cov.continuous.comp U.2)⟩ (U 1) hu.symm).imp fun B h => ⟨h.2, congrFun h.1⟩
    · rw [OMA.S_mo_310068.two_steps C L U.continuous V.continuous hV 0 1 h0,
        OMA.S_mo_310068.even_iff C M L],
  by
    intro P E G _ _ _ _ _ _ _ π s R C M j z l hj hin hsign hc hs hact
    obtain ⟨L⟩ := OMA.S_mo_310068.circuit_exists C M
    have hsign₁ : j z = s (j 1) := by simpa using hsign 1
    have hz : z^2 = 1 := hin (by rw [sq, hsign, hsign₁, C.flip])
    have hn : z ≠ 1 := by rintro rfl; exact C.free _ hsign₁.symm
    have h := OMA.S_mo_310068.two_steps C L hj (g := fun x => j (l.prod*x)) (by fun_prop)
      hact 1 (l.prod*1) rfl
    rw [mul_one, ← sq] at h
    rw [OMA.S_mo_310068.even_iff C M L (j 1), ← h, hin.eq_iff,
      OMA.S_mo_310068.blocks_square z l hc hs]
    rcases l.length.even_or_odd' with ⟨m, e | e⟩ <;> simp [e, pow_succ, pow_mul, hz, hn]⟩
