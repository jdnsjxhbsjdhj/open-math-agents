import OMAReductions.R_wp_finite_lattice_representation_problem_R1

-- Credit: @kumagi
/-!
# Distributive representations and direct products

Source: https://en.wikipedia.org/wiki/Finite_lattice_representation_problem

The congruence indexed by t identifies x and y when x ⊔ t = y ⊔ t.
Join translations and co-Heyting differences force every congruence
to have this form. For arbitrary unary algebras, coordinate resets
on a product rule out skew congruences.

Related work: @zxcipo753 in PR #286807 also uses co-Heyting
subtraction in the distributive case. Here the proof uses the largest
element of a congruence class. The reduction is by direct factors
and includes the converse via one-coordinate translations.
-/

namespace OMA.R_wp_finite_lattice_representation_problem_R1_H2_R2
open OMA.S_wp_finite_lattice_representation_problem

/-- Directly indecomposable modular lattices failing the distributive law. -/
def H1 : Prop := ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L],
    ¬ (∀ a b c : L, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)) →
    IsModularLattice L →
    (∀ (P Q : Type) [Lattice P] [Lattice Q] [Finite P] [Finite Q] [Nonempty P] [Nonempty Q],
      Nat.card P < Nat.card L → Nat.card Q < Nat.card L → ¬ Nonempty (L ≃o P × Q)) →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (L ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)})

/-- Directly indecomposable nonmodular lattices failing the distributive law. -/
def H2 : Prop := ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L],
    ¬ (∀ a b c : L, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)) →
    ¬ IsModularLattice L →
    (∀ (P Q : Type) [Lattice P] [Lattice Q] [Finite P] [Finite Q] [Nonempty P] [Nonempty Q],
      Nat.card P < Nat.card L → Nat.card Q < Nat.card L → ¬ Nonempty (L ≃o P × Q)) →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (L ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)})

theorem distributive (L : Type) [DistribLattice L] [Finite L] [Nonempty L] :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (L ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)}) := by
  classical
  let _ :=  Fintype.ofFinite L
  let _ :=  Fintype.toBoundedOrder L
  let _ :=  Fintype.toCompleteDistribLattice L
  let f : L ⊕ L → L → L := Sum.elim (fun c x => x ⊔ c) (fun c x => x \ c)
  let C := {r : Setoid L // ∀ i x y, r x y → r (f i x) (f i y)}
  let R (t : L) := Setoid.ker (fun x : L => x ⊔ t)
  have stable (t : L) : ∀ i x y, R t x y → R t (f i x) (f i y) := by
    intro i x y h
    change x ⊔ t = y ⊔ t at h
    cases i with
    | inl c =>
      change x ⊔ c ⊔ t = y ⊔ c ⊔ t
      rw [sup_right_comm x, sup_right_comm y, h]
    | inr c =>
      change (x \ c) ⊔ t = (y \ c) ⊔ t
      have e (a : L) : ((a ⊔ t) \ c) ⊔ t = (a \ c) ⊔ t := by
        rw [sup_sdiff_distrib, sup_assoc, sup_eq_right.mpr sdiff_le]
      rw [← e x, ← e y, h]
  let F (t : L) : C := ⟨R t, stable t⟩
  have ord (s t : L) : F s ≤ F t ↔ s ≤ t := by
    constructor
    · intro h
      have v : R t s ⊥ := h (show R s s ⊥ from
        (show s ⊔ s = ⊥ ⊔ s by simp))
      change s ⊔ t = ⊥ ⊔ t at v
      simpa using v
    · intro h x y e
      change x ⊔ s = y ⊔ s at e
      change x ⊔ t = y ⊔ t
      simpa only [sup_assoc, sup_eq_right.mpr h] using congrArg (fun z => z ⊔ t) e
  have onto : Function.Surjective F := by
    intro r
    let D : Set L := {x | r.val x ⊥}
    obtain ⟨t,ht,hm⟩ := (Set.toFinite D).exists_maximal ⟨⊥,r.val.iseqv.refl _⟩
    have join (x y a : L) (h : r.val x y) : r.val (x ⊔ a) (y ⊔ a) :=
      r.property (.inl a) x y h
    have collapse (z : L) (hz : r.val z ⊥) : z ≤ t := by
      have e := join z ⊥ t hz
      rw [bot_sup_eq] at e
      exact le_sup_left.trans (hm (show z ⊔ t ∈ D from r.val.iseqv.trans e ht) le_sup_right)
    have below (x y : L) (h : r.val x y) : x ≤ y ⊔ t := by
      have e : r.val (x \ y) (y \ y) := r.property (.inr y) x y h
      rw [sdiff_self] at e
      exact sdiff_le_iff.mp (collapse _ e)
    have shift (x : L) : r.val (x ⊔ t) x := by
      simpa [sup_comm] using join t ⊥ x ht
    refine ⟨t, Subtype.ext (Setoid.ext fun x y => ?_)⟩
    change x ⊔ t = y ⊔ t ↔ r.val x y
    constructor
    · intro h
      have e := shift x
      rw [h] at e
      exact r.val.iseqv.trans (r.val.iseqv.symm e) (shift y)
    · intro h
      exact le_antisymm (sup_le (below x y h) le_sup_right)
        (sup_le (below y x (r.val.iseqv.symm h)) le_sup_right)
  exact ⟨L, inferInstance, inferInstance, L ⊕ L, f,
    ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F ord) onto⟩⟩

/-- Constants acting in one coordinate and fixing the other make
compatibility equivalent to compatibility separately in both factors. -/
theorem product {P Q : Type} [Lattice P] [Lattice Q]
    (hp : ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (P ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)}))
    (hq : ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (Q ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)})) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (P × Q ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)}) := by
  classical
  obtain ⟨A,fa,na,I,f,⟨e⟩⟩ := hp
  obtain ⟨B,fb,nb,J,g,⟨d⟩⟩ := hq
  let a₀ : A := Classical.choice na
  let b₀ : B := Classical.choice nb
  let K := (I ⊕ A) ⊕ (J ⊕ B)
  let F : K → A × B → A × B := fun i z =>
    match i with
    | .inl (.inl j) => (f j z.1,z.2)
    | .inl (.inr a) => (a,z.2)
    | .inr (.inl j) => (z.1,g j z.2)
    | .inr (.inr b) => (z.1,b)
  let C := {r : Setoid (A × B) // ∀ i x y, r x y → r (F i x) (F i y)}
  have valid (p : P) (q : Q) : ∀ i x y,
      ((e p).val.prod (d q).val) x y → ((e p).val.prod (d q).val) (F i x) (F i y) := by
    rintro ((i|a)|(j|b)) x y ⟨u,v⟩
    · exact ⟨(e p).property i _ _ u,v⟩
    · exact ⟨(e p).val.iseqv.refl _,v⟩
    · exact ⟨u,(d q).property j _ _ v⟩
    · exact ⟨u,(d q).val.iseqv.refl _⟩
  let G (z : P × Q) : C := ⟨(e z.1).val.prod (d z.2).val, valid _ _⟩
  have ord (s t : P × Q) : G s ≤ G t ↔ s ≤ t := by
    change G s ≤ G t ↔ s.1 ≤ t.1 ∧ s.2 ≤ t.2
    rw [← e.le_iff_le, ← d.le_iff_le]
    constructor
    · intro h
      constructor
      · intro x y u
        exact (@h (x,b₀) (y,b₀) ⟨u,(d s.2).val.iseqv.refl _⟩).1
      · intro x y v
        exact (@h (a₀,x) (a₀,y) ⟨(e s.1).val.iseqv.refl _,v⟩).2
    · rintro ⟨h,k⟩ x y ⟨u,v⟩
      exact ⟨h u,k v⟩
  have onto : Function.Surjective G := by
    intro r
    let ra := Setoid.comap (fun a => (a,b₀)) r.val
    let rb := Setoid.comap (fun b => (a₀,b)) r.val
    have ca : ∀ i x y, ra x y → ra (f i x) (f i y) :=
      fun i x y h => r.property (.inl (.inl i)) (x,b₀) (y,b₀) h
    have cb : ∀ j x y, rb x y → rb (g j x) (g j y) :=
      fun j x y h => r.property (.inr (.inl j)) (a₀,x) (a₀,y) h
    obtain ⟨p,hp⟩ := e.surjective ⟨ra,ca⟩
    obtain ⟨q,hq⟩ := d.surjective ⟨rb,cb⟩
    refine ⟨(p,q), Subtype.ext ?_⟩
    change (e p).val.prod (d q).val = r.val
    rw [hp,hq]
    apply Setoid.ext
    rintro ⟨x,y⟩ ⟨u,v⟩
    change (r.val (x,b₀) (u,b₀) ∧ r.val (a₀,y) (a₀,v)) ↔ r.val (x,y) (u,v)
    constructor
    · rintro ⟨h,k⟩
      have h₁ : r.val (x,y) (u,y) := r.property (.inr (.inr y)) _ _ h
      have h₂ : r.val (u,y) (u,v) := r.property (.inl (.inr u)) _ _ k
      exact r.val.iseqv.trans h₁ h₂
    · intro h
      exact ⟨r.property (.inr (.inr b₀)) _ _ h,r.property (.inl (.inr a₀)) _ _ h⟩
  exact ⟨A × B, inferInstance, inferInstance, K, F,
    ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff G ord) onto⟩⟩

theorem assemble (hm : H1) (hn : H2) (m : ℕ) :
    ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L], Nat.card L = m →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (L ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)}) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L lat fin ne size
    by_cases hd : ∀ a b c : L, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)
    · let _ := DistribLattice.ofInfSupLe hd
      exact distributive L
    by_cases h : (∀ (P Q : Type) [Lattice P] [Lattice Q] [Finite P] [Finite Q] [Nonempty P] [Nonempty Q],
      Nat.card P < Nat.card L → Nat.card Q < Nat.card L → ¬ Nonempty (L ≃o P × Q))
    · by_cases mod : IsModularLattice L
      · exact hm L hd mod h
      · exact hn L hd mod h
    push Not at h
    obtain ⟨P,Q,p,q,fp,fq,np,nq,hp,hq,⟨e⟩⟩ := h
    have left := ih (Nat.card P) (hp.trans_eq size) P rfl
    have right := ih (Nat.card Q) (hq.trans_eq size) Q rfl
    obtain ⟨A,fa,na,I,f,⟨d⟩⟩ := product left right
    exact ⟨A,fa,na,I,f,⟨e.trans d⟩⟩

theorem main : H1 → H2 → OMA.R_wp_finite_lattice_representation_problem_R1.H2 := by
  intro hm hn L _ _ _ _
  obtain ⟨A,fa,_,I,f,⟨e⟩⟩ := assemble hm hn (Nat.card L) L rfl
  let ar : I → ℕ := fun _ => 1
  let op : ∀ i, (Fin (ar i) → A) → A := fun i x => f i (x 0)
  have eq : IsCongruence ar op = (fun r : Setoid A => ∀ i x y, r x y → r (f i x) (f i y)) := by
    funext r
    apply propext
    constructor
    · intro h i x y hxy
      exact h i (fun _ => x) (fun _ => y) (fun _ => hxy)
    · intro h i x y hxy
      exact h i (x 0) (y 0) (hxy 0)
  refine ⟨A,fa,I,ar,op,?_⟩
  rw [eq]
  exact ⟨e⟩

/-- Passing to all one-coordinate translations does not change any
congruence. This includes the nullary case, where there is no coordinate. -/
theorem translations {A I : Type} (ar : I → ℕ) (op : ∀ i, (Fin (ar i) → A) → A) :
    ∃ (J : Type) (f : J → A → A),
      IsCongruence ar op = (fun r : Setoid A => ∀ j x y, r x y → r (f j x) (f j y)) := by
  classical
  let J := Σ i : I, Fin (ar i) × (Fin (ar i) → A)
  let f : J → A → A := fun j a =>
    op j.1 (fun k => if k = j.2.1 then a else j.2.2 k)
  refine ⟨J,f,?_⟩
  funext r
  apply propext
  constructor
  · intro h j x y hxy
    unfold f
    apply h
    intro k
    split
    · exact hxy
    · exact r.iseqv.refl _
  · intro h i x y hxy
    let z (s : Finset (Fin (ar i))) (k : Fin (ar i)) := if k ∈ s then y k else x k
    have step (s : Finset (Fin (ar i))) : r (op i x) (op i (z s)) := by
      induction s using Finset.induction_on with
      | empty =>
        have e : z ∅ = x := by funext k; simp [z]
        rw [e]
      | @insert k s hs ih =>
        apply r.iseqv.trans ih
        let j : J := ⟨i,k,z s⟩
        have u : f j (x k) = op i (z s) := by
          change op i (fun l => if l = k then x k else z s l) = _
          congr 1
          funext l
          by_cases e : l = k <;> simp [e,z,hs]
        have v : f j (y k) = op i (z (insert k s)) := by
          change op i (fun l => if l = k then y k else z s l) = _
          congr 1
          funext l
          by_cases e : l = k <;> simp [e,z]
        rw [← u, ← v]
        exact h j _ _ (hxy k)
    have e : z Finset.univ = y := by funext k; simp [z]
    simpa only [e] using step Finset.univ

theorem necessary (orig : OMA.R_wp_finite_lattice_representation_problem_R1.H2)
    (L : Type) [Lattice L] [Finite L] [Nonempty L]
    (hd : ¬ (∀ a b c : L, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c))) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (ι : Type) (f : ι → A → A),
      Nonempty (L ≃o {r : Setoid A // ∀ i x y, r x y → r (f i x) (f i y)}) := by
  have nc : ¬ (∀ a b : L, a ≤ b ∨ b ≤ a) := by
    intro h
    apply hd
    intro a b c
    rcases h b c with e | e
    · rw [sup_eq_right.mpr e]
      exact le_sup_right
    · rw [sup_eq_left.mpr e]
      exact le_sup_left
  obtain ⟨A,fa,I,ar,op,⟨e⟩⟩ := orig L nc
  have na : Nonempty A := by
    by_contra h
    apply nc
    intro a b
    left
    apply e.le_iff_le.mp
    intro x
    exact (h ⟨x⟩).elim
  obtain ⟨J,f,h⟩ := translations ar op
  refine ⟨A,fa,na,J,f,?_⟩
  rw [← h]
  exact ⟨e⟩

theorem equivalent :
    OMA.R_wp_finite_lattice_representation_problem_R1.H2 ↔ H1 ∧ H2 := by
  exact ⟨fun h => ⟨fun L _ _ _ hd _ _ => necessary h L hd,
    fun L _ _ _ hd _ _ => necessary h L hd⟩, fun h => main h.1 h.2⟩


end OMA.R_wp_finite_lattice_representation_problem_R1_H2_R2
