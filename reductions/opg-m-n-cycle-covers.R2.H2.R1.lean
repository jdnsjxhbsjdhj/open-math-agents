import OMAReductions.R_opg_m_n_cycle_covers_R2

-- Reduction opg-m-n-cycle-covers.R2.H2.R1 of step opg-m-n-cycle-covers.R2.H2
-- Credit: @erubboli

/-!
A reduction to synchronized changes of two-element subsets.

Start with a covering triple of binary cycles (the classical nowhere-zero
binary 8-flow input). Integrate its three bits around each row of the
adjacency matrix, in any common cyclic order of the columns. Transposing
the matrix pairs transitions with the same increment. Nonedges correspond
to stationary steps, so isolated vertices cause no exceptions.

H2 is a local labeling problem on a permutation with paired transitions.
Label each position by a two-subset of five colors. Each active step must
replace one color, and paired steps must change the same unordered pair.
This is the trivalent expansion: at an active position the old state, the
new state and their difference are three weight-two vectors summing to zero.
We prove that discarding the state edges preserves parity by telescoping
around each row. Neither the binary 8-flow theorem nor the new labeling
condition is proved here.
-/

namespace OMA.R_opg_m_n_cycle_covers_R2_H2_R1

open SimpleGraph Finset OMA.S_opg_m_n_cycle_covers

/-- Three even subgraphs suffice to cover all edges, without any exact
multiplicity requirement. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∃ C : Fin 3 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ C i

/-- Synchronized two-subset transitions. The input is an eight-state
labeling, and the output must preserve precisely the stationary steps. -/
def H2 : Prop := ∀ (X : Type) [Fintype X] (σ τ : Equiv.Perm X),
    Function.Involutive τ → ∀ u : X → Fin 3 → ZMod 2,
    (∀ x, τ x = x → u (σ x) = u x) →
    (∀ x, u (σ x) - u x = u (σ (τ x)) - u (τ x)) →
    ∃ v : X → Fin 5 → ZMod 2,
      (∀ x, #{i | v x i ≠ 0} = 2) ∧
      (∀ x, v (σ x) - v x = v (σ (τ x)) - v (τ x)) ∧
      (∀ x, u (σ x) = u x → v (σ x) = v x) ∧
      (∀ x, u (σ x) ≠ u x → #{i | v (σ x) i - v x i ≠ 0} = 2)

/-- A zero-sum word on a circle is the difference of a cyclic primitive. -/
lemma integrate {n : ℕ} [NeZero n] (a : Fin n → ZMod 2) (h : ∑ i, a i = 0) :
    ∃ u : Fin n → ZMod 2, ∀ i, u (i+1) - u i = a i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let b (j : ℕ) := if hj : j < n+1 then a ⟨j,hj⟩ else 0
    have ht : ∑ j ∈ range (n+1), b j = 0 := (sum_fin_eq_sum_range a).symm.trans h
    refine ⟨fun i => ∑ j ∈ range i.val, b j,fun i => ?_⟩
    have hi : b i.val = a i := by unfold b; rw [dif_pos i.isLt]
    have step := sum_range_succ b i.val
    rw [hi] at step
    dsimp only
    rw [Fin.val_add_one]
    split
    · next he =>
        subst i
        simp only [Fin.val_last] at step
        rw [ht] at step
        rw [range_zero,sum_empty,Fin.val_last,step,add_sub_cancel_left]
    · rw [step,add_sub_cancel_left]

lemma cyclic_primitive {V : Type} [Fintype V] [Nonempty V] :
    ∃ ρ : Equiv.Perm V, ∀ a : V → ZMod 2, (∑ i, a i) = 0 →
      ∃ u : V → ZMod 2, ∀ i, u (ρ i) - u i = a i := by
  let e := Fintype.equivFin V
  have : NeZero (Fintype.card V) := ⟨Fintype.card_pos.ne'⟩
  refine ⟨(e.trans (Equiv.addRight 1)).trans e.symm,?_⟩
  intro a h
  obtain ⟨u,hu⟩ := integrate (fun i => a (e.symm i)) ((e.symm.sum_comp a).trans h)
  refine ⟨fun x => u (e x),fun i => ?_⟩
  simpa only [Equiv.trans_apply,Equiv.coe_addRight,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    using hu (e i)

lemma even_support {V : Type} [Fintype V] (a : V → ZMod 2) (h : ∑ i, a i = 0) :
    Even #{i | a i ≠ 0} := by
  have bit (x : ZMod 2) : (if x ≠ 0 then (1:ZMod 2) else 0) = x := by decide +revert
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,← sum_boole]
  simpa only [bit] using h

/-- Descend a symmetric array to unordered edges. -/
lemma descend {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a : V → V → Fin 5 → ZMod 2) (sym : ∀ x y, a x y = a y x)
    (zero : ∀ x y, ¬ G.Adj x y → a x y = 0)
    (even : ∀ x i, ∑ y, a x y i = 0)
    (two : ∀ x y, G.Adj x y → #{i | a x y i ≠ 0} = 2) :
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ C i).card = 2 := by
  classical
  let C (i : Fin 5) := (univ : Finset (Sym2 V)).filter fun e =>
    ∃ x y, e = s(x,y) ∧ a x y i ≠ 0
  have mem (x y : V) (i : Fin 5) : s(x,y) ∈ C i ↔ a x y i ≠ 0 := by
    simp only [C,mem_filter,mem_univ,true_and]
    refine ⟨?_,fun h => ⟨x,y,rfl,h⟩⟩
    rintro ⟨u,v,he,h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · rwa [sym]
  refine ⟨C,fun i => ⟨?_,?_⟩,?_⟩
  · rintro ⟨x,y⟩ h
    rw [G.mem_edgeSet]
    by_contra hn
    exact (mem x y i).mp h (congrFun (zero x y hn) i)
  · intro x
    simpa only [mem] using even_support (fun y => a x y i) (even x i)
  · rintro ⟨x,y⟩ h
    simpa only [mem] using two x y (G.mem_edgeSet.mp h)

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R2.H2 := by
  intro h₁ h₂ V fv de G hsize hbr _ _ _ _
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C,cycles,cover⟩ := h₁ V G hbr
  obtain ⟨ρ,hρ⟩ := cyclic_primitive (V := V)
  let a (x y : V) (i : Fin 3) : ZMod 2 := if s(x,y) ∈ C i then 1 else 0
  have zero (x y : V) (hn : ¬ G.Adj x y) : a x y = 0 := by
    funext i
    have h : s(x,y) ∉ C i := fun he => hn (G.mem_edgeSet.mp ((cycles i).1 _ he))
    exact if_neg h
  have nz (x y : V) (he : G.Adj x y) : a x y ≠ 0 := by
    obtain ⟨i,hi⟩ := cover s(x,y) (G.mem_edgeSet.mpr he)
    intro h
    have hbad := congrFun h i
    simp [a,hi] at hbad
  have prim (x : V) (i : Fin 3) : ∃ u : V → ZMod 2, ∀ y, u (ρ y)-u y = a x y i := by
    apply hρ (fun y => a x y i)
    simp only [a,sum_boole,ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp ((cycles i).2 x)
  choose b hb using prim
  let σ := Equiv.prodCongr (Equiv.refl V) ρ
  let τ := Equiv.prodComm V V
  let u (z : V × V) (i : Fin 3) := b z.1 i z.2
  have step (x y : V) : u (σ (x,y)) - u (x,y) = a x y := funext fun i => hb x i y
  have stationary (x y : V) (hn : ¬ G.Adj x y) : u (σ (x,y)) = u (x,y) :=
    sub_eq_zero.mp ((step x y).trans (zero x y hn))
  have fix : ∀ z, τ z = z → u (σ z) = u z := by
    rintro ⟨x,y⟩ hz
    have he : y=x := congrArg Prod.fst hz
    subst y
    exact stationary _ _ (G.loopless.irrefl _)
  have sync : ∀ z, u (σ z) - u z = u (σ (τ z)) - u (τ z) := by
    rintro ⟨x,y⟩
    change _ = u (σ (y,x)) - u (y,x)
    rw [step,step]
    funext i
    simp only [a,Sym2.eq_swap (a := x) (b := y)]
  obtain ⟨v,_,mirror,still,active⟩ := h₂ (V × V) σ τ (fun _ => rfl) u fix sync
  let d (x y : V) := v (σ (x,y)) - v (x,y)
  refine descend G d (fun x y => mirror (x,y)) ?_ ?_ ?_
  · intro x y hn
    exact sub_eq_zero.mpr (still _ (stationary x y hn))
  · intro x i
    change ∑ y, (v (x,ρ y) i - v (x,y) i) = 0
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp ρ (fun y => v (x,y) i))
  · intro x y he
    apply active (x,y)
    exact fun h => nz x y he ((step x y).symm.trans (sub_eq_zero.mpr h))

end OMA.R_opg_m_n_cycle_covers_R2_H2_R1
