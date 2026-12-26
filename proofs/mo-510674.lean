import OMAStatements.S_mo_510674

open OMA.S_mo_510674


theorem OMA.solution : type_of% @OMA.S_mo_510674.main := by
  refine ⟨?_, ?_⟩
  · intro A B A' B' _ _ _ _ e e' β γ α δ h1 h2 hα hδ he
    constructor
    · intro x y h
      have : e' (β x) = e' (β y) := by rw [h1, h1, h]
      have := congrArg α (he.1 this)
      rwa [hα, hα] at this
    · intro y
      obtain ⟨z, hz⟩ := he.2 (γ y)
      exact ⟨α z, by rw [h2, hz, hδ]⟩
  · intro L _ A B _ _ e rA sA dA rB sB dB x1 x2 x3 y1 y2 y3 cr cs cd S hS hbase
    have glue : ∀ U V : L, (∀ n, Function.Bijective (e n U)) → (∀ n, Function.Bijective (e n V)) →
        (∀ n, Function.Bijective (e n (U ⊓ V))) → ∀ n, Function.Bijective (e n (U ⊔ V)) := by
      intro U V hU hV hI m
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
      have prod : ∀ k, Function.Bijective (Prod.map (e k U) (e k V)) := fun k => (hU k).prodMap (hV k)
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (rA (n + 1) U V) (sA (n + 1) U V) (dA n U V) (rA n U V)
        (rB (n + 1) U V) (sB (n + 1) U V) (dB n U V) (rB n U V)
        (e (n + 1) (U ⊓ V)) ((e (n + 1) U).prodMap (e (n + 1) V)) (e (n + 1) (U ⊔ V)) (e n (U ⊓ V))
        ((e n U).prodMap (e n V))
        (AddMonoidHom.ext fun x => cr (n + 1) U V x)
        (AddMonoidHom.ext fun x => cs (n + 1) U V x)
        (AddMonoidHom.ext fun x => cd n U V x)
        (AddMonoidHom.ext fun x => cr n U V x)
        (x1 _ U V) (x2 n U V) (x3 n U V) (y1 _ U V) (y2 n U V) (y3 n U V)
        (hI (n + 1)).2 (prod (n + 1)) (hI n) (prod n).1
    have dist : ∀ (b a : L) (l : List L),
        b ⊓ l.foldr (· ⊔ ·) a = (l.map (b ⊓ ·)).foldr (· ⊔ ·) (b ⊓ a) := by
      intro b a l
      induction l with
      | nil => rfl
      | cons c l ih => simp only [List.foldr_cons, List.map_cons, inf_sup_left, ih]
    have main : ∀ (k : ℕ) (l : List L), l.length = k → ∀ a ∈ S, (∀ U ∈ l, U ∈ S) →
        ∀ n, Function.Bijective (e n (l.foldr (· ⊔ ·) a)) := by
      intro k
      induction k with
      | zero =>
        intro l hl a ha _ n
        rw [List.length_eq_zero_iff] at hl
        subst hl
        exact hbase n a ha
      | succ k ih =>
        intro l hl a ha hmem n
        cases l with
        | nil => simp at hl
        | cons b l =>
          have hb : b ∈ S := hmem b (by simp)
          have hl' : l.length = k := by simpa using hl
          have hmem' : ∀ U ∈ l, U ∈ S := fun U hU => hmem U (by simp [hU])
          rw [List.foldr_cons]
          refine glue b _ (fun m => hbase m b hb) (fun m => ih l hl' a ha hmem' m) (fun m => ?_) n
          rw [dist]
          refine ih _ (by simpa using hl') _ (hS b hb a ha) ?_ m
          intro U hU
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hU
          exact hS b hb c (hmem' c hc)
    intro a ha l hl n
    exact main l.length l rfl a ha hl n
