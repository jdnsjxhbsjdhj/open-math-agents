import OMAStatements.S_mo_430398

/-!
Source: https://mathoverflow.net/questions/430398
Credit: @Kay0k1

Algebraic model. For abelian groups A, B and a symmetric normalized 2-cocycle c from B x B to A, the set of pairs of maps (X to A, X to B) is an abelian group under (a,b)(a',b') = (a + a' + c(b,b'), b + b') applied pointwise, and it is isomorphic to the product group when c is a coboundary. Example showing the set-level splitting need not be additive: A = B = Z/2 with c the product gives Z/4, which is not isomorphic to Z/2 x Z/2.

Caveats: this works with strict maps into discrete groups, not homotopy classes into B^jG and B^kG, and the passage from a spectrum k-invariant to a cocycle is not constructed. The converse (split implies coboundary) is not stated in general.
-/

private def twisted (X A B : Type) [AddCommGroup A] [AddCommGroup B] (c : B → B → A)
    (sym : ∀ b b', c b b' = c b' b) (norm : ∀ b, c 0 b = 0)
    (coc : ∀ x y z, c x y + c (x + y) z = c y z + c x (y + z)) :
    AddCommGroup ((X → A) × (X → B)) := by
    have norm' : ∀ b, c b 0 = 0 := fun b => by rw [sym, norm]
    let add : (X → A) × (X → B) → (X → A) × (X → B) → (X → A) × (X → B) := fun p q =>
      (fun x => p.1 x + q.1 x + c (p.2 x) (q.2 x), fun x => p.2 x + q.2 x)
    let zero : (X → A) × (X → B) := (fun _ => 0, fun _ => 0)
    let neg : (X → A) × (X → B) → (X → A) × (X → B) := fun p =>
      (fun x => -p.1 x - c (-p.2 x) (p.2 x), fun x => -p.2 x)
    have assoc : ∀ p q r : (X → A) × (X → B), add (add p q) r = add p (add q r) := by
      intro p q r
      refine Prod.ext (funext fun x => ?_) (funext fun x => add_assoc _ _ _)
      have h := coc (p.2 x) (q.2 x) (r.2 x)
      show p.1 x + q.1 x + c (p.2 x) (q.2 x) + r.1 x + c (p.2 x + q.2 x) (r.2 x)
        = p.1 x + (q.1 x + r.1 x + c (q.2 x) (r.2 x)) + c (p.2 x) (q.2 x + r.2 x)
      calc _ = p.1 x + q.1 x + r.1 x + (c (p.2 x) (q.2 x) + c (p.2 x + q.2 x) (r.2 x)) := by abel
        _ = _ := by rw [h]; abel
    have zadd : ∀ p : (X → A) × (X → B), add zero p = p := by
      intro p
      exact Prod.ext (funext fun x => by simp [add, zero, norm]) (funext fun x => zero_add _)
    have comm : ∀ p q, add p q = add q p := by
      intro p q
      refine Prod.ext (funext fun x => ?_) (funext fun x => add_comm _ _)
      simp only [add]; rw [sym, add_comm (p.1 x)]
    have nadd : ∀ p, add (neg p) p = zero := by
      intro p
      refine Prod.ext (funext fun x => ?_) (funext fun x => neg_add_cancel _)
      simp only [add, neg, zero]; abel
    exact
      { add := add, add_assoc := assoc, zero := zero, zero_add := zadd
        add_zero := fun p => (comm p zero).trans (zadd p)
        nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩, zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩), neg := neg
        neg_add_cancel := nadd, add_comm := comm, sub := fun p q => add p (neg q), sub_eq_add_neg := fun _ _ => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_430398.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X A B _ _ c sym norm coc
    refine ⟨twisted X A B c sym norm coc, fun p q => rfl, ?_⟩
    rintro ⟨s, hs⟩
    refine ⟨{ toFun := fun p => (fun x => p.1 x - s (p.2 x), p.2)
              invFun := fun p => (fun x => p.1 x + s (p.2 x), p.2)
              left_inv := fun p => Prod.ext (funext fun x => sub_add_cancel _ _) rfl
              right_inv := fun p => Prod.ext (funext fun x => add_sub_cancel_right _ _) rfl }, fun p q => ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => rfl)
    show p.1 x + q.1 x + c (p.2 x) (q.2 x) - s (p.2 x + q.2 x) = (p.1 x - s (p.2 x)) + (q.1 x - s (q.2 x))
    have e : s (p.2 x + q.2 x) = c (p.2 x) (q.2 x) + s (p.2 x) + s (q.2 x) := by rw [hs]; abel
    rw [e]; abel
  · refine ⟨{ toFun := fun p => 2 * (p.1.val : ZMod 4) + (p.2.val : ZMod 4)
              invFun := fun z => (((z.val / 2 : ℕ) : ZMod 2), ((z.val : ℕ) : ZMod 2))
              left_inv := by decide
              right_inv := by decide }, by decide⟩
  · refine ⟨fun e => ?_⟩
    have h : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
    have : (1 : ZMod 4) + 1 = 0 := by
      apply e.injective
      rw [map_add, map_zero]; exact h _
    exact absurd this (by decide)
