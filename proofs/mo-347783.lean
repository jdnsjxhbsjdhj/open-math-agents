import OMAStatements.S_mo_347783
import Mathlib

open OMA.S_mo_347783

private lemma t3_sq (i : Fin 3) : t3 i * t3 i = 1 := by
  fin_cases i <;> simp [t3]

private lemma t3_sign (i : Fin 3) : Equiv.Perm.sign (t3 i) = -1 := by
  fin_cases i <;> simp [t3]

private lemma c3_apply0 : c3 0 = 1 := by
  change (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) = 1
  simp only [Equiv.swap_apply_def]; decide
private lemma c3_apply1 : c3 1 = 2 := by
  change (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 1) = 2
  simp only [Equiv.swap_apply_def]; decide
private lemma c3_apply2 : c3 2 = 0 := by simp [c3, Equiv.Perm.mul_apply]

private lemma c3_ne_one : c3 ≠ 1 := by
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  rw [c3_apply0] at this; exact absurd this (by decide)

private lemma listProd_sign {d m : ℕ} (f : Fin m → Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (listProd f) = ∏ i : Fin m, Equiv.Perm.sign (f i) := by
  induction m with
  | zero => simp [listProd]
  | succ m ih =>
    simp only [listProd, map_mul, Fin.prod_univ_succ]
    rw [ih]

private lemma listProd_mem_closure {d m : ℕ} (f : Fin m → Equiv.Perm (Fin d)) :
    listProd f ∈ Subgroup.closure (Set.range f) := by
  induction m with
  | zero => simp [listProd]
  | succ m ih =>
    simp only [listProd]
    apply Subgroup.mul_mem
    · exact Subgroup.subset_closure ⟨0, rfl⟩
    · have hsub : Subgroup.closure (Set.range (fun i : Fin m => f i.succ)) ≤
          Subgroup.closure (Set.range f) :=
        Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)
      exact hsub (ih (fun i => f i.succ))

private lemma c3_pow_trans (a b : Fin 3) : ∃ k : ℕ, (c3 ^ k) a = b := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [c3_apply0]⟩
  · exact ⟨2, by simp [pow_succ, c3_apply0, c3_apply1]⟩
  · exact ⟨2, by simp [pow_succ, c3_apply1, c3_apply2]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [c3_apply1]⟩
  · exact ⟨1, by simp [c3_apply2]⟩
  · exact ⟨2, by simp [pow_succ, c3_apply2, c3_apply0]⟩
  · exact ⟨0, by simp⟩

private lemma pair_t3_mul (a b : Fin 3) :
    t3 a * t3 b =
      if a = b then 1
      else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then c3
      else c3 * c3 := by
  fin_cases a <;> fin_cases b <;> ext x <;> fin_cases x <;>
    simp [t3, c3, Equiv.Perm.mul_apply] <;> decide

private lemma c3_cube : c3 * c3 * c3 = 1 := by
  ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, c3_apply0, c3_apply1, c3_apply2]

private lemma t3_count_all (n : ℕ) :
    ∀ g ∈ ({(1 : Equiv.Perm (Fin 3)), c3, c3 * c3} : Finset (Equiv.Perm (Fin 3))),
      (Finset.univ.filter (fun idx : Fin (2 * n + 2) → Fin 3 =>
        listProd (fun i => t3 (idx i)) = g)).card = 3 ^ (2 * n + 1) := by
  induction n with
  | zero =>
    intro g hg
    let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by rfl }
    have hcard : (Finset.univ.filter (fun idx : Fin 2 → Fin 3 =>
        listProd (fun i => t3 (idx i)) = g)).card =
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 => t3 p.1 * t3 p.2 = g)).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        change t3 (f 0) * t3 (f 1) = g
        simpa [listProd] using hf
      · intro f1 _ f2 _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change t3 (p.1) * t3 (p.2) * 1 = g
        simpa using hp
    rw [hcard]
    have hne1 : c3 ≠ 1 := c3_ne_one
    have hne2 : c3 * c3 ≠ 1 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
      simp [Equiv.Perm.mul_apply, c3_apply0, c3_apply1] at this
    have hne3 : c3 * c3 ≠ c3 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
      simp [Equiv.Perm.mul_apply, c3_apply0, c3_apply1] at this
    have hrow : ∀ a : Fin 3, (Finset.univ.filter (fun b : Fin 3 => t3 a * t3 b = g)).card = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · intro a
        have : Finset.univ.filter (fun b : Fin 3 => t3 a * t3 b = 1) = {a} := by
          ext b; fin_cases a <;> fin_cases b <;>
            simp [pair_t3_mul, hne1, hne2]
        simp [this]
      · intro a
        fin_cases a
        · have : Finset.univ.filter (fun b : Fin 3 => t3 0 * t3 b = c3) = {1} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne1.symm, hne3]
          simp [this]
        · have : Finset.univ.filter (fun b : Fin 3 => t3 1 * t3 b = c3) = {2} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne1.symm, hne3]
          simp [this]
        · have : Finset.univ.filter (fun b : Fin 3 => t3 2 * t3 b = c3) = {0} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne1.symm, hne3]
          simp [this]
      · intro a
        fin_cases a
        · have : Finset.univ.filter (fun b : Fin 3 => t3 0 * t3 b = c3 * c3) = {2} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne2.symm, hne3.symm]
          simp [this]
        · have : Finset.univ.filter (fun b : Fin 3 => t3 1 * t3 b = c3 * c3) = {0} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne2.symm, hne3.symm]
          simp [this]
        · have : Finset.univ.filter (fun b : Fin 3 => t3 2 * t3 b = c3 * c3) = {1} := by
            ext b; fin_cases b <;> simp [pair_t3_mul, hne2.symm, hne3.symm]
          simp [this]
    have hsplit : (Finset.univ.filter (fun p : Fin 3 × Fin 3 => t3 p.1 * t3 p.2 = g)).card =
        ∑ a : Fin 3, (Finset.univ.filter (fun b : Fin 3 => t3 a * t3 b = g)).card := by
      have : Finset.univ.filter (fun p : Fin 3 × Fin 3 => t3 p.1 * t3 p.2 = g) =
          Finset.univ.biUnion (fun a : Fin 3 =>
            (Finset.univ.filter (fun b : Fin 3 => t3 a * t3 b = g)).image (fun b => (a, b))) := by
        ext ⟨a, b⟩; simp
      rw [this, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro a _
        exact Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨b1, _, rfl⟩ := hp1
        obtain ⟨b2, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hsplit]
    simp [hrow]
  | succ n ih =>
    intro g hg
    have hstep : (Finset.univ.filter (fun idx : Fin (2 * (n + 1) + 2) → Fin 3 =>
        listProd (fun i => t3 (idx i)) = g)).card =
        ∑ p : Fin 3 × Fin 3, (Finset.univ.filter (fun tail : Fin (2 * n + 2) → Fin 3 =>
          listProd (fun i => t3 (tail i)) = (t3 p.1 * t3 p.2)⁻¹ * g)).card := by
      let S : Finset (Fin (2 * n + 4) → Fin 3) :=
        Finset.univ.filter (fun idx => listProd (fun i => t3 (idx i)) = g)
      have heq_len : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
      let eSplit : (Fin (2 * n + 4) → Fin 3) ≃ (Fin 3 × Fin 3) × (Fin (2 * n + 2) → Fin 3) :=
        { toFun := fun f => ((f 0, f 1), fun i => f i.succ.succ)
          invFun := fun ⟨⟨a, b⟩, tail⟩ i =>
            Fin.cases a (fun j => Fin.cases b tail j) i
          left_inv := fun f => by
            funext i
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
          right_inv := fun ⟨⟨a, b⟩, tail⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> rfl
            · funext i; rfl }
      have hprod_eq : ∀ f : Fin (2 * n + 4) → Fin 3,
          listProd (fun i => t3 (f i)) =
            t3 (f 0) * t3 (f 1) * listProd (fun i : Fin (2 * n + 2) => t3 (f i.succ.succ)) := by
        intro f
        change t3 (f 0) * (t3 (f 1) * listProd (fun i : Fin (2 * n + 2) => t3 (f i.succ.succ))) = _
        rw [mul_assoc]
      have hbij : S.card = (Finset.univ.filter (fun q : (Fin 3 × Fin 3) × (Fin (2 * n + 2) → Fin 3) =>
          listProd (fun i => t3 (q.2 i)) = (t3 q.1.1 * t3 q.1.2)⁻¹ * g)).card := by
        refine Finset.card_bij (fun f _ => eSplit f) ?_ ?_ ?_
        · intro f hf
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          rw [hprod_eq] at hf
          exact eq_inv_mul_of_mul_eq hf
        · intro f1 _ f2 _ h; exact eSplit.injective h
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨eSplit.symm q, ?_, eSplit.apply_symm_apply q⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hprod_eq]
          have h0 : eSplit.symm q 0 = q.1.1 := rfl
          have h1 : eSplit.symm q 1 = q.1.2 := rfl
          have h2 : ∀ i : Fin (2 * n + 2), eSplit.symm q i.succ.succ = q.2 i := fun _ => rfl
          simp_rw [h0, h1, h2]
          rw [hq, mul_inv_cancel_left]
      change S.card = _
      rw [hbij]
      have hunion : Finset.univ.filter (fun q : (Fin 3 × Fin 3) × (Fin (2 * n + 2) → Fin 3) =>
          listProd (fun i => t3 (q.2 i)) = (t3 q.1.1 * t3 q.1.2)⁻¹ * g) =
          Finset.univ.biUnion (fun p : Fin 3 × Fin 3 =>
            (Finset.univ.filter (fun tail : Fin (2 * n + 2) → Fin 3 =>
              listProd (fun i => t3 (tail i)) = (t3 p.1 * t3 p.2)⁻¹ * g)).image (fun tail => (p, tail))) := by
        ext ⟨p, tail⟩; simp
      rw [hunion, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro p _
        exact Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
      · intro p1 _ p2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_image] at hq1 hq2
        obtain ⟨t1, _, rfl⟩ := hq1
        obtain ⟨t2, _, heq⟩ := hq2
        exact hne (Prod.mk.inj heq).1.symm
    have hev : ∀ p : Fin 3 × Fin 3,
        (t3 p.1 * t3 p.2)⁻¹ * g ∈ ({(1 : Equiv.Perm (Fin 3)), c3, c3 * c3} : Finset (Equiv.Perm (Fin 3))) := by
      intro ⟨a, b⟩
      have hpair : t3 a * t3 b ∈ ({(1 : Equiv.Perm (Fin 3)), c3, c3 * c3} : Finset (Equiv.Perm (Fin 3))) := by
        rw [pair_t3_mul]
        split_ifs <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpair hg ⊢
      have hinv1 : (1 : Equiv.Perm (Fin 3))⁻¹ = 1 := inv_one
      have hc_mul_c2 : c3 * (c3 * c3) = 1 := by simpa [mul_assoc] using c3_cube
      have hc2_mul_c : (c3 * c3) * c3 = 1 := c3_cube
      have hinvc : c3⁻¹ = c3 * c3 := inv_eq_of_mul_eq_one_right hc_mul_c2
      have hinvc2 : (c3 * c3)⁻¹ = c3 := inv_eq_of_mul_eq_one_right hc2_mul_c
      have hc4 : c3 * c3 * (c3 * c3) = c3 := by
        calc c3 * c3 * (c3 * c3) = (c3 * c3 * c3) * c3 := by simp [mul_assoc]
          _ = 1 * c3 := by rw [c3_cube]
          _ = c3 := one_mul _
      rcases hpair with h | h | h <;> rw [h] <;> rcases hg with rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp [hinvc]
      · left; exact inv_mul_cancel c3
      · right; left; rw [hinvc, hc4]
      · simp [hinvc2]
      · right; right; rw [hinvc2]
      · left; rw [hinvc2]; exact hc_mul_c2
    have hlhs := hstep
    have hsum : ∑ p : Fin 3 × Fin 3, (Finset.univ.filter (fun tail : Fin (2 * n + 2) → Fin 3 =>
        listProd (fun i => t3 (tail i)) = (t3 p.1 * t3 p.2)⁻¹ * g)).card =
        ∑ _p : Fin 3 × Fin 3, 3 ^ (2 * n + 1) := by
      apply Finset.sum_congr rfl
      intro p _
      exact ih _ (hev p)
    have hfinal : ∑ _p : Fin 3 × Fin 3, 3 ^ (2 * n + 1) = 3 ^ (2 * (n + 1) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      change 9 * 3 ^ (2 * n + 1) = 3 ^ (2 * n + 3)
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    calc (Finset.univ.filter (fun idx : Fin (2 * (n + 1) + 2) → Fin 3 =>
            listProd (fun i => t3 (idx i)) = g)).card
        = ∑ p : Fin 3 × Fin 3, (Finset.univ.filter (fun tail : Fin (2 * n + 2) → Fin 3 =>
            listProd (fun i => t3 (tail i)) = (t3 p.1 * t3 p.2)⁻¹ * g)).card := hlhs
      _ = ∑ _p : Fin 3 × Fin 3, 3 ^ (2 * n + 1) := hsum
      _ = 3 ^ (2 * (n + 1) + 1) := hfinal

private lemma c4_pow_trans (a b : Fin 4) : ∃ k : ℕ, (c4 ^ k) a = b := by
  have h0 : c4 0 = 1 := by
    change (Equiv.swap (0 : Fin 4) 1) ((Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (2 : Fin 4) 3) 0)) = 1
    simp only [Equiv.swap_apply_def]; decide
  have h1 : c4 1 = 2 := by
    change (Equiv.swap (0 : Fin 4) 1) ((Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (2 : Fin 4) 3) 1)) = 2
    simp only [Equiv.swap_apply_def]; decide
  have h2 : c4 2 = 3 := by
    change (Equiv.swap (0 : Fin 4) 1) ((Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (2 : Fin 4) 3) 2)) = 3
    simp only [Equiv.swap_apply_def]; decide
  have h3 : c4 3 = 0 := by simp [c4, Equiv.Perm.mul_apply]
  fin_cases a <;> fin_cases b
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [h0]⟩
  · exact ⟨2, by simp [pow_succ, h0, h1]⟩
  · exact ⟨3, by simp [pow_succ, h0, h1, h2]⟩
  · exact ⟨3, by simp [pow_succ, h1, h2, h3]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [h1]⟩
  · exact ⟨2, by simp [pow_succ, h1, h2]⟩
  · exact ⟨2, by simp [pow_succ, h2, h3]⟩
  · exact ⟨3, by simp [pow_succ, h2, h3, h0]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [h2]⟩
  · exact ⟨1, by simp [h3]⟩
  · exact ⟨2, by simp [pow_succ, h3, h0]⟩
  · exact ⟨3, by simp [pow_succ, h3, h0, h1]⟩
  · exact ⟨0, by simp⟩

private def swap4 (i j x : Fin 4) : Fin 4 :=
  if x = i then j else if x = j then i else x

private def t4f : Fin 6 → Fin 4 → Fin 4
  | ⟨0, _⟩ => swap4 0 1
  | ⟨1, _⟩ => swap4 0 2
  | ⟨2, _⟩ => swap4 0 3
  | ⟨3, _⟩ => swap4 1 2
  | ⟨4, _⟩ => swap4 1 3
  | ⟨5, _⟩ => swap4 2 3

private def c4f : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0

private lemma t4_apply_eq (i : Fin 6) (x : Fin 4) : t4 i x = t4f i x := by
  fin_cases i <;> fin_cases x <;> rfl

private lemma c4_apply_eq (x : Fin 4) : c4 x = c4f x := by
  fin_cases x <;> rfl

private lemma s4_triple_count :
    (Finset.univ.filter (fun p : Fin 6 × Fin 6 × Fin 6 =>
      ∀ x : Fin 4, t4f p.1 (t4f p.2.1 (t4f p.2.2 x)) = c4f x)).card = 16 := by
  decide

private lemma hurwitz4_eq_16 : hurwitzCount (m := 3) t4 c4 = 16 := by
  unfold hurwitzCount
  let e3 : (Fin 3 → Fin 6) ≃ Fin 6 × Fin 6 × Fin 6 :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by rfl }
  have hcard : (Finset.univ.filter (fun idx : Fin 3 → Fin 6 =>
      listProd (fun i => t4 (idx i)) = c4)).card =
      (Finset.univ.filter (fun p : Fin 6 × Fin 6 × Fin 6 =>
        ∀ x : Fin 4, t4f p.1 (t4f p.2.1 (t4f p.2.2 x)) = c4f x)).card := by
    refine Finset.card_bij (fun f _ => e3 f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro x
      have h := congrArg (fun q : Equiv.Perm (Fin 4) => q x) hf
      have h1 : t4 (f 0) (t4 (f 1) (t4 (f 2) x)) = c4 x := by
        simpa [listProd, Equiv.Perm.mul_apply] using h
      change t4f (f 0) (t4f (f 1) (t4f (f 2) x)) = c4f x
      simpa [t4_apply_eq, c4_apply_eq] using h1
    · intro f1 _ f2 _ h; exact e3.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e3.symm p, ?_, e3.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      have h1 : t4 p.1 (t4 p.2.1 (t4 p.2.2 x)) = c4 x := by
        simpa [t4_apply_eq, c4_apply_eq] using hp x
      have h2 : (listProd (fun i : Fin 3 => t4 (e3.symm p i))) x =
          t4 p.1 (t4 p.2.1 (t4 p.2.2 x)) := by
        simp [listProd, Equiv.Perm.mul_apply]; rfl
      exact congrArg Fin.val (h2.trans h1)
  rw [hcard, s4_triple_count]

theorem OMA.solution : type_of% @OMA.S_mo_347783.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g d n m; omega
  · omega
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h;
                     have h1 := congrArg (fun p : Equiv.Perm (Fin 3) => p 1) h;
                     simp [t3, Equiv.swap_apply_def] at h0 h1)
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (have h0 := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h;
                     have h1 := congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h;
                     have h2 := congrArg (fun p : Equiv.Perm (Fin 4) => p 2) h;
                     simp [t4, Equiv.swap_apply_def] at h0 h1 h2)
  · intro g idx hprod a b
    have hmem : c3 ∈ Subgroup.closure (Set.range (fun i => t3 (idx i))) := by
      rw [← hprod]; exact listProd_mem_closure _
    obtain ⟨k, hk⟩ := c3_pow_trans a b
    exact ⟨c3 ^ k, Subgroup.pow_mem _ hmem k, hk⟩
  · intro g
    exact t3_count_all g c3 (by simp)
  · intro g
    unfold hurwitzCount
    rw [t3_count_all g c3 (by simp)]
    norm_cast
  · refine ⟨?_, ?_⟩
    · have h0 := t3_count_all 0 c3 (by simp)
      change (hurwitzCount (m := 2) t3 c3 : ℚ) / (Nat.factorial 2 : ℚ) = 3 / 2
      unfold hurwitzCount
      rw [h0]
      norm_num [Nat.factorial]
    · have h1 := t3_count_all 1 c3 (by simp)
      change (hurwitzCount (m := 4) t3 c3 : ℚ) / (Nat.factorial 4 : ℚ) = 9 / 8
      unfold hurwitzCount
      rw [h1]
      norm_num [Nat.factorial]
  · intro idx hprod a b
    have hmem : c4 ∈ Subgroup.closure (Set.range (fun i => t4 (idx i))) := by
      rw [← hprod]; exact listProd_mem_closure _
    obtain ⟨k, hk⟩ := c4_pow_trans a b
    exact ⟨c4 ^ k, Subgroup.pow_mem _ hmem k, hk⟩
  · exact hurwitz4_eq_16
  · rw [hurwitz4_eq_16]
    norm_num [Nat.factorial]
