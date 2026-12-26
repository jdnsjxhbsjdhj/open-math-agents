import OMAStatements.S_mo_437082
import Mathlib
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_437082 Function PiNat Filter

theorem OMA.solution : type_of% @OMA.S_mo_437082.main := by
  have q : Equivalence E0 := ⟨fun x => ⟨0, by simp⟩, fun ⟨n, h⟩ => ⟨n, by grind⟩, fun ⟨m, h⟩ ⟨n, k⟩ => ⟨max m n, by grind⟩⟩
  have i : ∃ f : Cantor → Quot E0, f.Injective := ⟨fun x => Quot.mk _ fun i => x i.unpair.1, fun x y h => by
    have ⟨n, h⟩ := (q.quot_mk_eq_iff ..).1 h
    ext i
    simpa using h (Nat.pair i n) (Nat.right_le_pair i n)⟩
  have e (F : Cantor → Prop) (h : OMA.S_mo_437082.IsNowhereDense F) : IsMeagre {x | F x} := by
    refine IsNowhereDense.isMeagre (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨_, ⟨z, n, rfl⟩, -, hs⟩ := (isTopologicalBasis_cylinders _).mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨t, h⟩ := h (List.ofFn fun i : Fin n => z i)
    set l := List.ofFn (fun i : Fin n => z i) ++ t with L
    let y : Cantor := fun i => l.getD i false
    obtain ⟨w, hw, hF⟩ := mem_closure_iff.1 (@hs y fun i hi => by simp [y, L, List.getElem?_append, hi]) _ (isOpen_cylinder _ y l.length) (by simp)
    exact h w (fun i hi => (hw i hi).trans (by simp [y, hi])) hF
  have b : ¬ AllBaireProperty := by
    intro h
    obtain ⟨U, hU, F, hF, c⟩ := h fun x => ∀ᶠ n in hyperfilter ℕ, x n
    obtain ⟨a, k, u⟩ : ∃ a k, ∀ x ∈ cylinder a k, (U x ↔ U a) := by
      by_cases h : ∃ x, U x
      · obtain ⟨x, h⟩ := h
        obtain ⟨s, r, g⟩ := hU x h
        exact ⟨x, s.length, fun y hy => iff_of_true (g y fun i hi => (hy i hi).trans (r i hi)) h⟩
      · exact ⟨fun _ => true, 0, by grind⟩
    let T (x : Cantor) : Cantor := fun n => xor (k ≤ n) (x n)
    have I : Involutive T := fun x => by ext; simp [T]
    have C : Continuous T := continuous_pi fun n => (continuous_of_discreteTopology (f := xor (k ≤ n))).comp (continuous_apply n)
    have m := isMeagre_iUnion fun n => e _ (hF n)
    refine not_isMeagre_of_isOpen (isOpen_cylinder _ a k) ⟨a, by simp⟩ ((m.union (m.preimage_of_isOpenMap C (Homeomorph.mk (I.toPerm _) C C).isOpenMap)).mono fun x hx => ?_)
    have h : (∀ᶠ n in hyperfilter ℕ, T x n) ↔ ¬ ∀ᶠ n in hyperfilter ℕ, x n := by
      rw [← Ultrafilter.eventually_not]
      apply eventually_congr
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop k)] with n h
      simp_all [T]
    have := u x hx
    have := u (T x) fun i h => by simp [T, h.not_ge, hx i h]
    have := c x
    have := c (T x)
    simp
    grind
  exact ⟨fun _ _ _ _ ⟨R, _, _, h⟩ => h ⟨Quot.out, LeftInverse.injective Quot.out_eq⟩, i, fun _ _ => Embedding.schroeder_bernstein (invFun_surjective i.choose_spec).injective_comp_right Quot.mk_surjective.injective_comp_right, fun _ _ h => (b h).elim⟩
