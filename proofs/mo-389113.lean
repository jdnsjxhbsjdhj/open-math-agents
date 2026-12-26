import OMAStatements.S_mo_389113
open List
open Finset

/-!
Refutation of the Realistic Tentative Lemma of MathOverflow question 389113 (and with it the Naive
one, which is the case γ = 0).

Counterexample: Louis D, https://mathoverflow.net/a/389155 : the complete bipartite graph with all
edges oriented from one side to the other. The quantitative form used here (|F| ≥ n/2 - 2, so every
γ < 1/2 fails once n is large) is the routine count behind that answer.

Vertices: Fin a × Bool, with an edge x → y exactly when x.2 = false and y.2 = true.
* A directed path has at most 2 vertices (a middle vertex would be on both sides).
* A vertex of U and a vertex of W are non-adjacent, hence on the same side; so if U, W are
  nonempty then U ∪ W lies on one side and |U ∪ W| ≤ a. If one is empty both are.
* So 2a ≤ |U ∪ W| + |F| + 2 ≤ a + |F| + 2, i.e. |F| ≥ a - 2 > γ · 2a when a (1 - 2γ) > 2.

AI-assisted (Claude).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389113.main) := by
  classical
  rintro ⟨γ, hγ, h⟩
  have hpos : (0 : ℝ) < 1 - 2 * γ := by linarith
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / (1 - 2 * γ))
  have ha' := (div_lt_iff₀ hpos).1 ha
  obtain ⟨U, W, F, hUW, -, -, hcard, hF, hno, l, -, hmem, hchain⟩ :=
    h (Fin a × Bool) ⟨fun x y => x.2 = false ∧ y.2 = true⟩
  have hlen : l.length ≤ 2 := by
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> try simp
    simp only [isChain_cons_cons] at hchain
    exact False.elim (Bool.noConfusion (hchain.1.2.symm.trans hchain.2.1.1))
  -- Every vertex lies in U ∪ W, F, or the path.
  have hcover : (univ : Finset (Fin a × Bool)) ⊆ ((U ∪ W) ∪ F) ∪ l.toFinset := by
    intro v _
    simp only [mem_union, mem_toFinset]
    specialize hmem v
    tauto
  have hcount : 2 * a ≤ (U ∪ W).card + F.card + 2 := by
    have h1 := card_le_card hcover
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    have := card_union_le ((U ∪ W) ∪ F) l.toFinset
    have := card_union_le (U ∪ W) F
    have := toFinset_card_le l
    omega
  have sameSide (u) (hu : u ∈ U) (w) (hw : w ∈ W) : u.2 = w.2 := by
    have hn : ¬ (u.2 = false ∧ w.2 = true) ∧ ¬ (w.2 = false ∧ u.2 = true) := hno u hu w hw
    revert hn
    cases u.2 <;> cases w.2 <;> decide
  have hUWcard : (U ∪ W).card ≤ a := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp only [empty_union, card_empty] at *
      omega
    obtain ⟨u, hu⟩ := hU
    obtain ⟨w, hw⟩ := card_pos.1 (hcard ▸ card_pos.2 ⟨u, hu⟩)
    have side (x) (hx : x ∈ U ∪ W) : x.2 = u.2 := (mem_union.1 hx).elim
      (fun hx => (sameSide x hx w hw).trans (sameSide u hu w hw).symm)
      (fun hx => (sameSide u hu x hx).symm)
    simpa using Finset.card_le_card_of_injOn (t := univ) Prod.fst
      (fun _ _ => mem_univ _)
      (fun x hx y hy e => Prod.ext e ((side x hx).trans (side y hy).symm))
  have hFreal : (a : ℝ) ≤ (F.card : ℝ) + 2 := by
    exact_mod_cast (show a ≤ F.card + 2 by omega)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hF
  nlinarith
