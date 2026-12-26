import OMAStatements.S_mo_167754
import Mathlib

namespace OMA.P_mo_167754

open CategoryTheory OMA.S_mo_167754

private abbrev UpperIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_upperIdx (n : ℕ) : Fintype.card (UpperIdx n) = Nat.choose n 2 := by
  induction n with
  | zero =>
    have : IsEmpty (UpperIdx 0) := ⟨fun p => Fin.elim0 p.1.1⟩
    simp [Fintype.card_eq_zero]
  | succ m ih =>
    have hsplit : Fintype.card (UpperIdx (m + 1)) =
        Fintype.card (UpperIdx m ⊕ Fin m) := by
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if h : j.val < m then
              Sum.inl ⟨⟨⟨i.val, lt_trans hij h⟩, ⟨j.val, h⟩⟩, hij⟩
            else
              Sum.inr ⟨i.val, by
                have hj : j.val = m := by omega
                have : i.val < j.val := hij
                omega⟩
          invFun := fun s =>
            match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
            | Sum.inr i => ⟨⟨i.castSucc, Fin.last m⟩, i.isLt⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            by_cases h : j.val < m
            · simp [h]
            · simp [h]
              apply Fin.ext
              have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
              show m = j.val
              omega
          right_inv := by
            rintro (⟨⟨i, j⟩, hij⟩ | i)
            · simp [j.isLt]
            · simp }
    rw [hsplit, Fintype.card_sum, ih, Fintype.card_fin]
    have hch : Nat.choose (m + 1) 2 = Nat.choose m 1 + Nat.choose m 2 :=
      Nat.choose_succ_succ m 1
    rw [hch, Nat.choose_one_right, add_comm]

private lemma choose_two_lt_two_pow (n : ℕ) : Nat.choose n 2 < 2 ^ n := by
  have h1 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card = Nat.choose n 2 := by
    simp [Finset.card_powersetCard]
  have h2 : (Finset.powerset (Finset.univ : Finset (Fin n))).card = 2 ^ n := by simp
  rw [← h1, ← h2]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨fun s hs => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1, ?_⟩
  intro heq
  have hmem : (∅ : Finset (Fin n)) ∈ Finset.powerset (Finset.univ : Finset (Fin n)) := by simp
  rw [← heq, Finset.mem_powersetCard] at hmem
  simp at hmem

private lemma pair_eq_cons (u v : Fin n → ℝ) :
    (![u, v] : Fin 2 → Fin n → ℝ) = fun k => if k = 0 then u else v := by
  funext k; fin_cases k <;> rfl

private lemma update_fin2_0 (v : Fin 2 → Fin n → ℝ) (w : Fin n → ℝ) :
    Function.update v 0 w = ![w, v 1] := by
  funext k; fin_cases k <;> simp

private lemma update_fin2_1 (v : Fin 2 → Fin n → ℝ) (w : Fin n → ℝ) :
    Function.update v 1 w = ![v 0, w] := by
  funext k; fin_cases k <;> simp

private lemma alt_map_swap (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2))
    (u v : Fin n → ℝ) : ω ![v, u] = -ω ![u, v] := by
  have h := ω.map_swap (v := ![u, v]) (i := 0) (j := 1) (by decide)
  have hcomp : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
    funext k; fin_cases k <;> simp
  rwa [hcomp] at h

private lemma alt_map_sum_0 (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2))
    (s : Finset ι) (f : ι → Fin n → ℝ) (v : Fin n → ℝ) :
    ω ![∑ i ∈ s, f i, v] = ∑ i ∈ s, ω ![f i, v] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ω (Function.update ![0, v] 0 0) = 0 := ω.map_update_zero ![0, v] 0
    rwa [update_fin2_0] at h0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd := ω.map_update_add ![0, v] 0 (f a) (∑ i ∈ t, f i)
    simp only [update_fin2_0] at hadd
    have hv1 : (![0, v] : Fin 2 → Fin n → ℝ) 1 = v := rfl
    rw [hv1] at hadd
    rw [hadd, ih]

private lemma alt_map_sum_1 (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2))
    (u : Fin n → ℝ) (s : Finset ι) (f : ι → Fin n → ℝ) :
    ω ![u, ∑ i ∈ s, f i] = ∑ i ∈ s, ω ![u, f i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ω (Function.update ![u, 0] 1 0) = 0 := ω.map_update_zero ![u, 0] 1
    rwa [update_fin2_1] at h0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd := ω.map_update_add ![u, 0] 1 (f a) (∑ i ∈ t, f i)
    simp only [update_fin2_1] at hadd
    have hu0 : (![u, 0] : Fin 2 → Fin n → ℝ) 0 = u := rfl
    rw [hu0] at hadd
    rw [hadd, ih]

private lemma alt_map_smul_0 (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2))
    (c : ℝ) (u v : Fin n → ℝ) : ω ![c • u, v] = c * ω ![u, v] := by
  have h := ω.map_update_smul ![u, v] 0 c u
  simpa [update_fin2_0] using h

private lemma alt_map_smul_1 (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2))
    (c : ℝ) (u v : Fin n → ℝ) : ω ![u, c • v] = c * ω ![u, v] := by
  have h := ω.map_update_smul ![u, v] 1 c v
  simpa [update_fin2_1] using h

private lemma alt_map_self (ω : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) (u : Fin n → ℝ) :
    ω ![u, u] = 0 :=
  ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

private def toUpper (n : ℕ) :
    AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2) →ₗ[ℝ] (UpperIdx n → ℝ) where
  toFun ω p := ω ![Pi.single p.1.1 1, Pi.single p.1.2 1]
  map_add' ω₁ ω₂ := by funext p; rfl
  map_smul' c ω := by funext p; rfl

private def fromUpperFun (n : ℕ) (c : UpperIdx n → ℝ) :
    AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2) where
  toFun v := ∑ p : UpperIdx n, c p * (v 0 p.1.1 * v 1 p.1.2 - v 0 p.1.2 * v 1 p.1.1)
  map_update_add' v i x y := by
    fin_cases i
    · have hne : (1 : Fin 2) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
      change (∑ p : UpperIdx n, c p * ((Function.update v 0 (x + y)) 0 p.1.1 * (Function.update v 0 (x + y)) 1 p.1.2 -
          (Function.update v 0 (x + y)) 0 p.1.2 * (Function.update v 0 (x + y)) 1 p.1.1)) =
        (∑ p : UpperIdx n, c p * ((Function.update v 0 x) 0 p.1.1 * (Function.update v 0 x) 1 p.1.2 -
          (Function.update v 0 x) 0 p.1.2 * (Function.update v 0 x) 1 p.1.1)) +
        (∑ p : UpperIdx n, c p * ((Function.update v 0 y) 0 p.1.1 * (Function.update v 0 y) 1 p.1.2 -
          (Function.update v 0 y) 0 p.1.2 * (Function.update v 0 y) 1 p.1.1))
      simp only [Function.update_self, Function.update_of_ne hne, Pi.add_apply, ← Finset.sum_add_distrib]
      congr 1; funext p; ring
    · have hne : (0 : Fin 2) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
      change (∑ p : UpperIdx n, c p * ((Function.update v 1 (x + y)) 0 p.1.1 * (Function.update v 1 (x + y)) 1 p.1.2 -
          (Function.update v 1 (x + y)) 0 p.1.2 * (Function.update v 1 (x + y)) 1 p.1.1)) =
        (∑ p : UpperIdx n, c p * ((Function.update v 1 x) 0 p.1.1 * (Function.update v 1 x) 1 p.1.2 -
          (Function.update v 1 x) 0 p.1.2 * (Function.update v 1 x) 1 p.1.1)) +
        (∑ p : UpperIdx n, c p * ((Function.update v 1 y) 0 p.1.1 * (Function.update v 1 y) 1 p.1.2 -
          (Function.update v 1 y) 0 p.1.2 * (Function.update v 1 y) 1 p.1.1))
      simp only [Function.update_self, Function.update_of_ne hne, Pi.add_apply, ← Finset.sum_add_distrib]
      congr 1; funext p; ring
  map_update_smul' v i r x := by
    fin_cases i
    · have hne : (1 : Fin 2) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
      change (∑ p : UpperIdx n, c p * ((Function.update v 0 (r • x)) 0 p.1.1 * (Function.update v 0 (r • x)) 1 p.1.2 -
          (Function.update v 0 (r • x)) 0 p.1.2 * (Function.update v 0 (r • x)) 1 p.1.1)) =
        r * (∑ p : UpperIdx n, c p * ((Function.update v 0 x) 0 p.1.1 * (Function.update v 0 x) 1 p.1.2 -
          (Function.update v 0 x) 0 p.1.2 * (Function.update v 0 x) 1 p.1.1))
      simp only [Function.update_self, Function.update_of_ne hne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; funext p; ring
    · have hne : (0 : Fin 2) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
      change (∑ p : UpperIdx n, c p * ((Function.update v 1 (r • x)) 0 p.1.1 * (Function.update v 1 (r • x)) 1 p.1.2 -
          (Function.update v 1 (r • x)) 0 p.1.2 * (Function.update v 1 (r • x)) 1 p.1.1)) =
        r * (∑ p : UpperIdx n, c p * ((Function.update v 1 x) 0 p.1.1 * (Function.update v 1 x) 1 p.1.2 -
          (Function.update v 1 x) 0 p.1.2 * (Function.update v 1 x) 1 p.1.1))
      simp only [Function.update_self, Function.update_of_ne hne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; funext p; ring
  map_eq_zero_of_eq' v i j hv hij := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hv
      · exact hv.symm
      · exact absurd rfl hij
    apply Finset.sum_eq_zero
    intro p _
    rw [h01]
    ring

private def altEquivUpper (n : ℕ) :
    AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2) ≃ₗ[ℝ] (UpperIdx n → ℝ) where
  toLinearMap := toUpper n
  invFun := fromUpperFun n
  left_inv ω := by
    ext v
    have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
    have h0 : v 0 = ∑ i : Fin n, v 0 i • Pi.single i (1 : ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : v 1 = ∑ j : Fin n, v 1 j • Pi.single j (1 : ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hω : ω v = ∑ i : Fin n, ∑ j : Fin n,
        v 0 i * v 1 j * ω ![Pi.single i 1, Pi.single j 1] := by
      conv_lhs => rw [hv, h0, h1]
      rw [alt_map_sum_0]
      apply Finset.sum_congr rfl
      intro i _
      rw [alt_map_smul_0, alt_map_sum_1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [alt_map_smul_1]
      ring
    change ∑ p : UpperIdx n, ω ![Pi.single p.1.1 1, Pi.single p.1.2 1] *
        (v 0 p.1.1 * v 1 p.1.2 - v 0 p.1.2 * v 1 p.1.1) = ω v
    rw [hω]
    have hprod : (∑ i : Fin n, ∑ j : Fin n,
        v 0 i * v 1 j * ω ![Pi.single i 1, Pi.single j 1]) =
        ∑ q : Fin n × Fin n, v 0 q.1 * v 1 q.2 * ω ![Pi.single q.1 1, Pi.single q.2 1] := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    let g : Fin n × Fin n → ℝ := fun q =>
      v 0 q.1 * v 1 q.2 * ω ![Pi.single q.1 1, Pi.single q.2 1]
    change (∑ p : UpperIdx n, ω ![Pi.single p.1.1 1, Pi.single p.1.2 1] *
        (v 0 p.1.1 * v 1 p.1.2 - v 0 p.1.2 * v 1 p.1.1)) = ∑ q : Fin n × Fin n, g q
    have hsplit : ∑ q : Fin n × Fin n, g q =
        (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2), g q) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1), g q) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2), g q) := by
      have h12 : Disjoint (Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2))
          (Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1)) := by
        rw [Finset.disjoint_filter]; intro q _ h1 h2; exact lt_asymm h1 h2
      have h123 : Disjoint
          (Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2) ∪
           Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1))
          (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2)) := by
        rw [Finset.disjoint_left]
        intro q hq heq
        rw [Finset.mem_filter] at heq
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hq
        rcases hq with ⟨_, h⟩ | ⟨_, h⟩
        · exact (ne_of_lt h) heq.2
        · exact (ne_of_gt h) heq.2
      have huniv : Finset.univ =
          (Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2) ∪
           Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1)) ∪
          Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2) := by
        ext q
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy q.1 q.2 with h | h | h
        · left; left; exact h
        · right; exact h
        · left; right; exact h
      conv_lhs => rw [huniv]
      rw [Finset.sum_union h123, Finset.sum_union h12]
    rw [hsplit]
    have hdiag : ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2), g q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_filter] at hq
      dsimp [g]
      rw [hq.2, alt_map_self, mul_zero]
    rw [hdiag, add_zero]
    have hswap : ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1), g q =
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          -(v 0 q.2 * v 1 q.1 * ω ![Pi.single q.1 1, Pi.single q.2 1]) := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
      · intro q _
        dsimp [g]
        rw [alt_map_swap]
        ring
    rw [hswap, ← Finset.sum_add_distrib]
    have hsub : ∑ p : UpperIdx n, ω ![Pi.single p.1.1 1, Pi.single p.1.2 1] *
          (v 0 p.1.1 * v 1 p.1.2 - v 0 p.1.2 * v 1 p.1.1) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          ω ![Pi.single q.1 1, Pi.single q.2 1] * (v 0 q.1 * v 1 q.2 - v 0 q.2 * v 1 q.1) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨⟨q, hq.2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsub]
    apply Finset.sum_congr rfl
    intro q _
    dsimp [g]
    ring
  right_inv c := by
    funext p
    change ∑ q : UpperIdx n, c q *
        ((Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) q.1.1 *
          (Pi.single p.1.2 (1 : ℝ) : Fin n → ℝ) q.1.2 -
         (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) q.1.2 *
          (Pi.single p.1.2 (1 : ℝ) : Fin n → ℝ) q.1.1) = c p
    rw [Finset.sum_eq_single p]
    · have hne1 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hne2 : p.1.2 ≠ p.1.1 := ne_of_gt p.2
      simp [hne1, hne2]
    · intro q _ hqp
      have h1 : (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) q.1.2 *
          (Pi.single p.1.2 (1 : ℝ) : Fin n → ℝ) q.1.1 = 0 := by
        by_cases hA : q.1.2 = p.1.1
        · have hB : q.1.1 ≠ p.1.2 := by
            intro hB
            have h1lt : q.1.1 < q.1.2 := q.2
            have h2lt : p.1.1 < p.1.2 := p.2
            rw [hA, hB] at h1lt
            exact lt_asymm h1lt h2lt
          simp [Pi.single_apply, hB]
        · simp [Pi.single_apply, hA]
      have h2 : (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) q.1.1 *
          (Pi.single p.1.2 (1 : ℝ) : Fin n → ℝ) q.1.2 = 0 := by
        by_cases hA : q.1.1 = p.1.1
        · by_cases hB : q.1.2 = p.1.2
          · exfalso; apply hqp; apply Subtype.ext; exact Prod.ext hA hB
          · simp [Pi.single_apply, hB]
        · simp [Pi.single_apply, hA]
      rw [h1, h2, sub_self, mul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma finrank_alt2 (n : ℕ) :
    Module.finrank ℝ (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) = Nat.choose n 2 := by
  rw [(altEquivUpper n).finrank_eq, Module.finrank_pi, card_upperIdx]

private lemma not_equiv_discrete {M : Type u} (E : M → Type v) [∀ m, AddCommGroup (E m)]
    (m : M) [Nontrivial (E m)] : ¬ Nonempty (BSGrpd E ≌ Discrete M) := by
  rintro ⟨e⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E m)
  let x : BSGrpd E := ⟨m⟩
  let f : x ⟶ x := ⟨rfl, v⟩
  let g : x ⟶ x := 𝟙 x
  have hfg : e.functor.map f = e.functor.map g := Subsingleton.elim _ _
  have hfg' : f = g := e.functor.map_injective hfg
  have : v = 0 := congrArg BSHom.vec hfg'
  exact hv this

end OMA.P_mo_167754

theorem OMA.solution : type_of% @OMA.S_mo_167754.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M E _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      constructor
      · rintro ⟨f⟩; exact f.eq
      · intro h; exact ⟨⟨h, 0⟩⟩
    · intro x
      refine ⟨{
        toFun := fun a => Multiplicative.ofAdd a.hom.vec
        invFun := fun v =>
          { hom := ⟨rfl, Multiplicative.toAdd v⟩
            inv := ⟨rfl, -(Multiplicative.toAdd v)⟩
            hom_inv_id := by
              change OMA.S_mo_167754.bsComp ⟨rfl, Multiplicative.toAdd v⟩
                ⟨rfl, -(Multiplicative.toAdd v)⟩ = ⟨rfl, 0⟩
              dsimp [OMA.S_mo_167754.bsComp]
              congr 1; exact add_neg_cancel _
            inv_hom_id := by
              change OMA.S_mo_167754.bsComp ⟨rfl, -(Multiplicative.toAdd v)⟩
                ⟨rfl, Multiplicative.toAdd v⟩ = ⟨rfl, 0⟩
              dsimp [OMA.S_mo_167754.bsComp]
              congr 1; exact neg_add_cancel _ }
        left_inv := fun a => by
          apply CategoryTheory.Iso.ext
          cases a with
          | mk hom inv hi ih =>
            change OMA.S_mo_167754.BSHom x x at hom
            cases hom with
            | mk heq hv =>
              have h1 : heq = rfl := Subsingleton.elim _ _
              subst h1; rfl
        right_inv := fun _ => rfl
        map_mul' := fun a b => by
          change Multiplicative.ofAdd (OMA.S_mo_167754.bsComp b.hom a.hom).vec =
            Multiplicative.ofAdd a.hom.vec * Multiplicative.ofAdd b.hom.vec
          cases a with
          | mk ah ai ahi aih =>
            cases b with
            | mk bh bi bhi bih =>
              change OMA.S_mo_167754.BSHom x x at ah bh
              cases ah with
              | mk h1 v1 =>
                cases bh with
                | mk h2 v2 =>
                  have e1 : h1 = rfl := Subsingleton.elim _ _
                  have e2 : h2 = rfl := Subsingleton.elim _ _
                  subst e1; subst e2
                  change Multiplicative.ofAdd (v2 + v1) =
                    Multiplicative.ofAdd v1 * Multiplicative.ofAdd v2
                  rw [← ofAdd_add, add_comm] }⟩
    · intro x a b
      apply CategoryTheory.Iso.ext
      cases a with
      | mk ah ai ahi aih =>
        cases b with
        | mk bh bi bhi bih =>
          change OMA.S_mo_167754.BSHom x x at ah bh
          cases ah with
          | mk h1 v1 =>
            cases bh with
            | mk h2 v2 =>
              have e1 : h1 = rfl := Subsingleton.elim _ _
              have e2 : h2 = rfl := Subsingleton.elim _ _
              subst e1; subst e2
              change OMA.S_mo_167754.bsComp ⟨rfl, v2⟩ ⟨rfl, v1⟩ =
                OMA.S_mo_167754.bsComp ⟨rfl, v1⟩ ⟨rfl, v2⟩
              dsimp [OMA.S_mo_167754.bsComp]
              congr 1; exact add_comm v2 v1
    · rintro ⟨m, hnt⟩
      have : Nontrivial (E m) := hnt
      exact OMA.P_mo_167754.not_equiv_discrete E m
  · intro n
    refine ⟨OMA.P_mo_167754.finrank_alt2 n, OMA.P_mo_167754.choose_two_lt_two_pow n, ?_⟩
    intro hn
    have hch : 1 ≤ Nat.choose n 2 := Nat.choose_pos hn
    exact hch
  · intro M hne n hn
    obtain ⟨m⟩ := hne
    have hpos : 0 < Module.finrank ℝ (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) := by
      rw [OMA.P_mo_167754.finrank_alt2 n]
      exact Nat.choose_pos hn
    have : Nontrivial (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) :=
      Module.nontrivial_of_finrank_pos hpos
    exact OMA.P_mo_167754.not_equiv_discrete _ m
