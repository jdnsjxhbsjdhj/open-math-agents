import OMAStatements.S_mo_302895

/-!
Source: https://mathoverflow.net/questions/302895
Credit: @Kay0k1

Algebraic model of the inertia group of oriented smooth structures under
connected sum in high dimensions (n >= 5). An abelian group Theta (modelling
homotopy n-spheres Theta_n under connected sum) acts on a commutative monoid S
(modelling oriented diffeomorphism classes of closed smooth n-manifolds under
connected sum) equivariantly with respect to addition in both summands.

Proved:
1. Subadditivity of inertia groups: I(M1) ⊔ I(M2) <= I(M1 + M2).
2. Canonical Theta-equivariant surjection from Theta / (I(M1) ⊔ I(M2)) onto
   the Theta-orbit of M1 + M2 (hence its cardinality divides the index of
   I(M1) ⊔ I(M2) in Theta when Theta is finite).
3. Witness showing strict inclusion I(M1) ⊔ I(M2) < I(M1 + M2) can occur.

Scope caveat: This proves the abstract group-action and connected-sum algebra
of inertia groups, not the geometric classification of smooth structures on
specific high-dimensional manifolds.
-/

open OMA.S_mo_302895

private lemma inertia_sup_le {Theta S : Type*} [AddCommGroup Theta] [AddCommMonoid S]
    (A : ConnectedSumAction Theta S) (m₁ m₂ : S) :
    inertiaGroup A m₁ ⊔ inertiaGroup A m₂ ≤ inertiaGroup A (m₁ + m₂) := by
  refine sup_le ?_ ?_
  · intro s hs
    change A.act s (m₁ + m₂) = m₁ + m₂
    rw [A.act_add_left]
    change A.act s m₁ + m₂ = m₁ + m₂
    rw [hs]
  · intro s hs
    change A.act s (m₁ + m₂) = m₁ + m₂
    rw [A.act_add_right]
    change m₁ + A.act s m₂ = m₁ + m₂
    rw [hs]

/-- Five-element commutative monoid witnessing strict inertia inclusion:
degree 0 and 1 carry a free `ZMod 2` action, while degree >= 2 collapses to `sink`. -/
private inductive W5 : Type
  | d0 (x : ZMod 2)
  | d1 (x : ZMod 2)
  | sink
deriving DecidableEq

private def wAdd : W5 → W5 → W5
  | .d0 x, .d0 y => .d0 (x + y)
  | .d0 x, .d1 y => .d1 (x + y)
  | .d1 x, .d0 y => .d1 (x + y)
  | .d1 _, .d1 _ => .sink
  | .sink, _ => .sink
  | _, .sink => .sink

private def wAct (s : ZMod 2) : W5 → W5
  | .d0 x => .d0 (x + s)
  | .d1 x => .d1 (x + s)
  | .sink => .sink

private instance : Zero W5 := ⟨.d0 0⟩
private instance : Add W5 := ⟨wAdd⟩

private instance instAddCommMonoidW5 : AddCommMonoid W5 where
  add := wAdd
  zero := .d0 0
  add_assoc := by
    intro a b c
    change wAdd (wAdd a b) c = wAdd a (wAdd b c)
    cases a <;> cases b <;> cases c <;> simp [wAdd, add_assoc]
  zero_add := by
    intro a
    change wAdd (.d0 0) a = a
    cases a <;> simp [wAdd]
  add_zero := by
    intro a
    change wAdd a (.d0 0) = a
    cases a <;> simp [wAdd]
  add_comm := by
    intro a b
    change wAdd a b = wAdd b a
    cases a <;> cases b <;> simp [wAdd, add_comm]
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

private def w5Action : ConnectedSumAction (ZMod 2) W5 :=
  { act := wAct
    zero_act := by intro m; cases m <;> simp [wAct]
    add_act := by intro s t m; cases m <;> simp [wAct] <;> ring
    act_add_left := by
      intro s m₁ m₂
      change wAct s (wAdd m₁ m₂) = wAdd (wAct s m₁) m₂
      cases m₁ <;> cases m₂ <;> simp [wAdd, wAct] <;> ring
    act_add_right := by
      intro s m₁ m₂
      change wAct s (wAdd m₁ m₂) = wAdd m₁ (wAct s m₂)
      cases m₁ <;> cases m₂ <;> simp [wAdd, wAct] <;> ring }

theorem OMA.solution : type_of% @OMA.S_mo_302895.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Theta S _ _ A m₁ m₂
    exact inertia_sup_le A m₁ m₂
  · intro Theta S _ _ A m₁ m₂
    have hle := inertia_sup_le A m₁ m₂
    let f : (Theta ⧸ (inertiaGroup A m₁ ⊔ inertiaGroup A m₂)) →
            {x : S // ∃ s : Theta, A.act s (m₁ + m₂) = x} := fun q =>
      Quotient.liftOn' q (fun s => ⟨A.act s (m₁ + m₂), s, rfl⟩) (by
        intro a b hab
        apply Subtype.ext
        change A.act a (m₁ + m₂) = A.act b (m₁ + m₂)
        have hmem : -a + b ∈ inertiaGroup A (m₁ + m₂) :=
          hle ((QuotientAddGroup.leftRel_apply).mp hab)
        have hfix : A.act (-a + b) (m₁ + m₂) = m₁ + m₂ := hmem
        have h1 : A.act a (A.act (-a + b) (m₁ + m₂)) = A.act a (m₁ + m₂) := by rw [hfix]
        rw [← A.add_act, show a + (-a + b) = b by abel] at h1
        exact h1.symm)
    refine ⟨f, ?_, ?_⟩
    · rintro ⟨x, s, rfl⟩
      exact ⟨QuotientAddGroup.mk s, rfl⟩
    · intro t q
      refine QuotientAddGroup.induction_on q ?_
      intro s
      change A.act (t + s) (m₁ + m₂) = A.act t (A.act s (m₁ + m₂))
      exact A.add_act t s (m₁ + m₂)
  · intro Theta S _ _ _ A m₁ m₂
    have hle := inertia_sup_le A m₁ m₂
    let Q₁ := Theta ⧸ (inertiaGroup A m₁ ⊔ inertiaGroup A m₂)
    let Q₂ := Theta ⧸ inertiaGroup A (m₁ + m₂)
    let orb := {x : S // ∃ s : Theta, A.act s (m₁ + m₂) = x}
    have heq : Nat.card orb = Nat.card Q₂ := by
      let g : Q₂ → orb := fun q =>
        Quotient.liftOn' q (fun s => ⟨A.act s (m₁ + m₂), s, rfl⟩) (by
          intro a b hab
          apply Subtype.ext
          change A.act a (m₁ + m₂) = A.act b (m₁ + m₂)
          have hmem : -a + b ∈ inertiaGroup A (m₁ + m₂) :=
            (QuotientAddGroup.leftRel_apply).mp hab
          have hfix : A.act (-a + b) (m₁ + m₂) = m₁ + m₂ := hmem
          have h1 : A.act a (A.act (-a + b) (m₁ + m₂)) = A.act a (m₁ + m₂) := by rw [hfix]
          rw [← A.add_act, show a + (-a + b) = b by abel] at h1
          exact h1.symm)
      have hbij : Function.Bijective g := by
        constructor
        · intro q₁ q₂ hq
          revert hq
          refine QuotientAddGroup.induction_on q₁ (fun a => ?_)
          refine QuotientAddGroup.induction_on q₂ (fun b => ?_)
          intro hq
          have hval : A.act a (m₁ + m₂) = A.act b (m₁ + m₂) := congrArg Subtype.val hq
          apply QuotientAddGroup.eq.mpr
          change A.act (-a + b) (m₁ + m₂) = m₁ + m₂
          rw [A.add_act, ← hval, ← A.add_act, neg_add_cancel, A.zero_act]
        · rintro ⟨x, s, rfl⟩
          exact ⟨QuotientAddGroup.mk s, rfl⟩
      exact Nat.card_congr (Equiv.ofBijective g hbij).symm
    rw [heq]
    let π : Q₁ →+ Q₂ := QuotientAddGroup.map _ _ (AddMonoidHom.id Theta) hle
    have hsurj : Function.Surjective π := by
      intro q
      refine QuotientAddGroup.induction_on q (fun s => ⟨QuotientAddGroup.mk s, rfl⟩)
    have hQ₂ : Nat.card (Q₁ ⧸ π.ker) = Nat.card Q₂ :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
    refine ⟨Nat.card π.ker, ?_⟩
    rw [← hQ₂]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  · let m : W5 := .d1 0
    refine ⟨W5, instAddCommMonoidW5, w5Action, m, m, ?_⟩
    refine lt_of_le_of_ne (inertia_sup_le w5Action m m) ?_
    intro heq
    have h1 : (1 : ZMod 2) ∈ inertiaGroup w5Action (m + m) := by
      show wAct 1 (m + m) = m + m
      have hm : m + m = W5.sink := by
        change wAdd (W5.d1 0) (W5.d1 0) = W5.sink
        decide
      rw [hm]
      rfl
    rw [← heq] at h1
    have hbot : inertiaGroup w5Action m = ⊥ := by
      ext s
      constructor
      · intro hs
        change wAct s (.d1 0) = .d1 0 at hs
        have : 0 + s = 0 := by simpa [wAct] using hs
        simpa using this
      · intro hs
        rw [AddSubgroup.mem_bot.mp hs]
        exact w5Action.zero_act m
    rw [hbot, sup_idem, AddSubgroup.mem_bot] at h1
    exact one_ne_zero h1
