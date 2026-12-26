import OMAStatements.S_mo_257953

section

open OMA.S_mo_257953

private theorem degreeSum (G : NodalGraph) :
    (∑ v, deg G v) = 2 * G.edges.length := by
  unfold deg
  induction G.edges <;> simp_all [Finset.sum_add_distrib]
  omega

private theorem edgeBound (G : NodalGraph) (h : IsConnected G) :
    G.nV ≤ G.edges.length + 1 := by
  classical
  let g := SimpleGraph.fromRel fun a b => (a, b) ∈ G.edges
  have : Nonempty (Fin G.nV) := ⟨⟨0, h.1⟩⟩
  have hc : g.Connected := ⟨fun u v => by
    induction h.2 u v with
    | refl => rfl
    | @tail b c _ hb ih =>
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc, hb⟩)⟩
  have hb : G.nV ≤ g.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card, Fintype.card_fin] using
      hc.card_vert_le_card_edgeSet_add_one
  have he : g.edgeFinset ⊆ (G.edges.map fun e => s(e.1, e.2)).toFinset := by
    rintro ⟨u, v⟩ hm
    simp [g] at hm
    rcases hm.2 with h | h <;> exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, by simp⟩)
  have := (Finset.card_le_card he).trans (List.toFinset_card_le _)
  simp at this
  omega

private theorem omegaSum (G : NodalGraph) (h : IsConnected G) :
    (∑ v, omegaDeg G v) = 2 * (arithGenus G : ℤ) - 2 := by
  have := edgeBound G h
  simp only [omegaDeg, arithGenus, totalGen, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Nat.cast_sum, degreeSum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  omega

private theorem isolated (G : NodalGraph) (v : Fin G.nV) (hc : IsConnected G)
    (hd : deg G v = 0) : G.nV = 1 := by
  have h (u) : v = u := (hc.2 v u).cases_head.resolve_right fun ⟨c, h, _⟩ => by
    rcases h with h | h <;> simpa using List.sum_eq_zero_iff.1 hd _ (List.mem_map_of_mem h)
  have := hc.1
  have := Fin.mk.inj ((h ⟨0, this⟩).symm.trans (h ⟨G.nV - 1, by omega⟩))
  omega

private theorem single (G : NodalGraph) (v : Fin G.nV) (hn : G.nV = 1) :
    arithGenus G = G.gen v + G.edges.length ∧ deg G v = 2 * G.edges.length := by
  have : Subsingleton (Fin G.nV) := ⟨fun a b => Fin.ext (by omega)⟩
  have := degreeSum G
  simp only [arithGenus, totalGen, Fintype.sum_subsingleton _ v] at *
  omega

private theorem contraction (G : NodalGraph) (hc : IsConnected G)
    (hg : 2 ≤ arithGenus G) (hs : ¬ IsStable G) : ∃ G', CanContract G G' := by
  obtain ⟨v, hv⟩ := not_forall.1 (hs ⟨hc, ·⟩)
  unfold omegaDeg at hv
  have := single G v
  have := isolated G v hc
  have := edgeBound G hc
  have := hc.1
  obtain ⟨m, hm⟩ : ∃ m, G.nV = m + 2 := ⟨G.nV - 2, by omega⟩
  let G' : NodalGraph := ⟨m + 1, Pi.single 0 (totalGen G),
    (List.finRange m).map (fun i => (0, i.succ)) ++ List.replicate (G.edges.length - 1 - m) (0, 0)⟩
  have hr (i : Fin (m + 1)) :
      Relation.ReflTransGen (Adj G') 0 i ∧ Relation.ReflTransGen (Adj G') i 0 :=
    Fin.cases ⟨.refl, .refl⟩ (fun j => ⟨.single (.inl (by simp [G'])), .single (.inr (by simp [G']))⟩) i
  exact ⟨G', hc, ⟨m.succ_pos, fun a b => (hr a).2.trans (hr b).1⟩, hm.symm, by simp [G']; omega,
    by simp [G', totalGen], by simp [arithGenus, G', totalGen]; omega, v, ⟨by omega, by omega⟩,
    by omega⟩

private theorem stabilization (G : NodalGraph) (hc : IsConnected G)
    (hg : 2 ≤ arithGenus G) :
    ∃ G', CanStabilize G G' ∧ IsStable G' ∧ arithGenus G' = arithGenus G ∧ G'.nV ≤ G.nV := by
  by_cases hs : IsStable G
  · exact ⟨G, .refl, hs, rfl, le_rfl⟩
  obtain ⟨H, hh⟩ := contraction G hc hg hs
  have ⟨_, h1, h2, _, _, h3, _⟩ := hh
  obtain ⟨K, hK, hKs, hKg, hKn⟩ := stabilization H h1 (h3 ▸ hg)
  exact ⟨K, .head hh hK, hKs, hKg.trans h3, by omega⟩
termination_by G.nV

open Polynomial LaurentPolynomial in
private theorem vanish {k : Type} [Field k] {d : ℤ} {p q : k[X]} (h : (p, q) ∈ H0Line k d) :
    (∀ n : ℕ, d < n → p.coeff n = 0 ∧ q.coeff n = 0) ∧ (d = 0 → q.coeff 0 = p.coeff 0) := by
  have cN (p : k[X]) (n : ℕ) : p.toLaurent.coeff n = p.coeff n := by
    rw [coeff_toLaurent]
    exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _).trans (toFinsupp_apply p n)
  have cZ (p : k[X]) (n : ℤ) (hn : n < 0) : p.toLaurent.coeff n = 0 := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨m, hm⟩ => by simp at hm; omega
  have e : eval₂RingHom LaurentPolynomial.C (T (-1)) q = invert q.toLaurent := by
    change _ = (invert.toRingHom.comp toLaurent) q
    congr 1
    apply ringHom_ext <;> simp
  have hs (m : ℤ) : p.toLaurent.coeff m = q.toLaurent.coeff (d - m) := by
    rw [show toLaurent p = _ from h, e, T, AddMonoidAlgebra.coeff_single_mul_apply]
    simp [neg_add_eq_sub]
  refine ⟨fun n hn => ⟨?_, ?_⟩, fun hd => ?_⟩ <;> rw [← cN]
  · rw [hs, cZ _ _ (by omega)]
  · rw [← sub_sub_cancel d n, ← hs, cZ _ _ (by omega)]
  · rw [← cN, hs]
    simp [hd]

theorem OMA.solution : type_of% @OMA.S_mo_257953.main :=
  ⟨degreeSum, fun G h => ⟨edgeBound G h, omegaSum G h⟩, fun G v hc hg => by
    have := single G v
    have := isolated G v hc
    simp only [IsUnstable, omegaDeg]
    omega, contraction, stabilization, fun G hs hg => by
    have := omegaSum G hs.1
    have := edgeBound G hs.1
    have : (G.nV : ℤ) ≤ ∑ v, omegaDeg G v := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (omegaDeg G) 1 fun v _ => hs.2 v
    unfold arithGenus at *
    omega, fun k _ => ⟨by
    ext ⟨p, q⟩
    refine ⟨fun h => ⟨p.coeff 0, ?_⟩, ?_⟩
    · ext (_ | n) <;> simp (disch := omega) [(vanish h).1, (vanish h).2 rfl]
    · rintro ⟨c, ⟨⟩⟩
      simp [H0Line], fun r hr => by
    ext ⟨p, q⟩
    refine ⟨fun h => ?_, ?_⟩
    · ext n <;> simp (disch := omega) [(vanish h).1]
    · rintro ⟨⟩
      simp [H0Line]⟩⟩

end
