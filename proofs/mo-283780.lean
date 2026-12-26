import OMAStatements.S_mo_283780

open OMA.S_mo_283780

private lemma part1a
    (T : Type) [Fintype T] (hM vM : T → T → Prop) :
    (∃ f : ℤ × ℤ → T, IsValidPlaneTiling hM vM f) ↔
    (∀ n : ℕ, ∃ f : ℤ × ℤ → T, IsValidBoxTiling hM vM n f) := by
  constructor
  · rintro ⟨f, hfH, hfV⟩ n
    exact ⟨f, fun x y _ _ _ _ => hfH x y, fun x y _ _ _ _ => hfV x y⟩
  · intro hbox
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    let S : ℕ → Set (ℤ × ℤ → T) := fun n => {f | IsValidBoxTiling hM vM n f}
    have hclosed_pair : ∀ (p q : ℤ × ℤ) (R : T → T → Prop),
        IsClosed {f : ℤ × ℤ → T | R (f p) (f q)} := by
      intro p q R
      have hcont : Continuous (fun f : ℤ × ℤ → T => (f p, f q)) :=
        (continuous_apply p).prodMk (continuous_apply q)
      exact (isClosed_discrete {x : T × T | R x.1 x.2}).preimage hcont
    have hclosed : ∀ n : ℕ, IsClosed (S n) := by
      intro n
      have heq : S n =
          (⋂ (x : ℤ) (y : ℤ) (_ : -(n : ℤ) ≤ x) (_ : x < (n : ℤ))
             (_ : -(n : ℤ) ≤ y) (_ : y ≤ (n : ℤ)),
            {f : ℤ × ℤ → T | hM (f (x, y)) (f (x + 1, y))}) ∩
          (⋂ (x : ℤ) (y : ℤ) (_ : -(n : ℤ) ≤ x) (_ : x ≤ (n : ℤ))
             (_ : -(n : ℤ) ≤ y) (_ : y < (n : ℤ)),
            {f : ℤ × ℤ → T | vM (f (x, y)) (f (x, y + 1))}) := by
        ext f
        simp [S, IsValidBoxTiling]
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => isClosed_iInter fun _ => hclosed_pair (x, y) (x + 1, y) hM
      · exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => isClosed_iInter fun _ => hclosed_pair (x, y) (x, y + 1) vM
    have hanti : Antitone S := by
      intro m n hmn f ⟨hfH, hfV⟩
      have hmnZ : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
      exact ⟨fun x y hx1 hx2 hy1 hy2 => hfH x y (by omega) (by omega) (by omega) (by omega),
             fun x y hx1 hx2 hy1 hy2 => hfV x y (by omega) (by omega) (by omega) (by omega)⟩
    have hne : ∀ n : ℕ, (S n).Nonempty := hbox
    have hcomp : ∀ n : ℕ, IsCompact (S n) := fun n => (hclosed n).isCompact
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S (fun i => hanti (Nat.le_succ i)) hne (hcomp 0) hclosed
    refine ⟨f, ?_, ?_⟩
    · intro x y
      let n : ℕ := max x.natAbs y.natAbs + 1
      have hfn : IsValidBoxTiling hM vM n f := Set.mem_iInter.mp hf n
      exact hfn.1 x y (by omega) (by omega) (by omega) (by omega)
    · intro x y
      let n : ℕ := max x.natAbs y.natAbs + 1
      have hfn : IsValidBoxTiling hM vM n f := Set.mem_iInter.mp hf n
      exact hfn.2 x y (by omega) (by omega) (by omega) (by omega)

private lemma periodic_shift {T : Type} {p q : ℕ} {f : ℤ × ℤ → T}
    (hper : IsPeriodicTiling p q f) :
    (∀ k x y : ℤ, f (x + k * (p : ℤ), y) = f (x, y)) ∧
    (∀ k x y : ℤ, f (x, y + k * (q : ℤ)) = f (x, y)) := by
  constructor
  · intro k
    induction k using Int.induction_on with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      have h1 : x + ((m : ℤ) + 1) * (p : ℤ) = (x + (m : ℤ) * (p : ℤ)) + (p : ℤ) := by ring
      rw [h1, (hper _ y).1, ih]
    | pred m ih =>
      intro x y
      have h1 : x + (-(m : ℤ) - 1) * (p : ℤ) + (p : ℤ) = x + (-(m : ℤ)) * (p : ℤ) := by ring
      rw [← (hper _ y).1, h1, ih]
  · intro k
    induction k using Int.induction_on with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      have h1 : y + ((m : ℤ) + 1) * (q : ℤ) = (y + (m : ℤ) * (q : ℤ)) + (q : ℤ) := by ring
      rw [h1, (hper x _).2, ih]
    | pred m ih =>
      intro x y
      have h1 : y + (-(m : ℤ) - 1) * (q : ℤ) + (q : ℤ) = y + (-(m : ℤ)) * (q : ℤ) := by ring
      rw [← (hper x _).2, h1, ih]

private lemma part1b
    (T : Type) (hM vM : T → T → Prop) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∃ f : ℤ × ℤ → T, IsValidPlaneTiling hM vM f ∧ IsPeriodicTiling p q f) ↔
    (∃ g : ZMod p × ZMod q → T, IsValidTorusTiling hM vM p q g) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  constructor
  · rintro ⟨f, ⟨hfH, hfV⟩, hper⟩
    have ⟨hshiftX, hshiftY⟩ := periodic_shift hper
    refine ⟨fun x => f ((x.1.val : ℤ), (x.2.val : ℤ)), ?_, ?_⟩
    · intro a b
      dsimp only
      have hmod : ((a + 1 : ZMod p).val : ℤ) = ((a.val : ℤ) + 1) % (p : ℤ) := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        have : (a.val + 1 % p) % p = (a.val + 1) % p := by simp [Nat.add_mod]
        rw [this]
        exact_mod_cast rfl
      have hdiv : ((a.val : ℤ) + 1) % (p : ℤ) + ((a.val : ℤ) + 1) / (p : ℤ) * (p : ℤ) =
          (a.val : ℤ) + 1 := by
        have := Int.emod_add_mul_ediv ((a.val : ℤ) + 1) (p : ℤ)
        linarith
      have heq : f (((a + 1 : ZMod p).val : ℤ), (b.val : ℤ)) =
          f ((a.val : ℤ) + 1, (b.val : ℤ)) := by
        rw [hmod, ← hshiftX (((a.val : ℤ) + 1) / (p : ℤ)), hdiv]
      rw [heq]
      exact hfH (a.val : ℤ) (b.val : ℤ)
    · intro a b
      dsimp only
      have hmod : ((b + 1 : ZMod q).val : ℤ) = ((b.val : ℤ) + 1) % (q : ℤ) := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        have : (b.val + 1 % q) % q = (b.val + 1) % q := by simp [Nat.add_mod]
        rw [this]
        exact_mod_cast rfl
      have hdiv : ((b.val : ℤ) + 1) % (q : ℤ) + ((b.val : ℤ) + 1) / (q : ℤ) * (q : ℤ) =
          (b.val : ℤ) + 1 := by
        have := Int.emod_add_mul_ediv ((b.val : ℤ) + 1) (q : ℤ)
        linarith
      have heq : f ((a.val : ℤ), ((b + 1 : ZMod q).val : ℤ)) =
          f ((a.val : ℤ), (b.val : ℤ) + 1) := by
        rw [hmod, ← hshiftY (((b.val : ℤ) + 1) / (q : ℤ)), hdiv]
      rw [heq]
      exact hfV (a.val : ℤ) (b.val : ℤ)
  · rintro ⟨g, hgH, hgV⟩
    refine ⟨fun x => g ((x.1 : ZMod p), (x.2 : ZMod q)), ⟨?_, ?_⟩, ?_⟩
    · intro x y
      simpa using hgH (x : ZMod p) (y : ZMod q)
    · intro x y
      simpa using hgV (x : ZMod p) (y : ZMod q)
    · intro x y
      constructor
      · simp
      · simp

private lemma evalClause_restrictClause {n : ℕ} (b : Bool) (a : Fin n → Bool)
    (c : Clause (Fin (n + 1))) :
    (match restrictClause b c with
      | none => true
      | some c' => evalClause a c') = evalClause (Fin.cons b a) c := by
  unfold restrictClause
  by_cases h : (c.any fun l => l.1 == 0 && l.2 == b) = true
  · rw [if_pos h]
    symm
    rw [List.any_eq_true] at h
    rw [evalClause, List.any_eq_true]
    obtain ⟨l, hl, hlb⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hlb
    refine ⟨l, hl, ?_⟩
    rw [evalLit, hlb.1, hlb.2]
    simp
  · rw [if_neg h]
    rw [Bool.eq_iff_iff]
    simp only [evalClause, List.any_eq_true, List.mem_filterMap]
    constructor
    · rintro ⟨l', ⟨l, hl, hmap⟩, heval⟩
      refine ⟨l, hl, ?_⟩
      cases hidx : l.1 using Fin.cases with
      | zero =>
        rw [hidx] at hmap
        simp at hmap
      | succ i =>
        rw [hidx] at hmap
        simp only [Fin.cases_succ, Option.some.injEq] at hmap
        subst hmap
        simpa [evalLit, hidx] using heval
    · rintro ⟨l, hl, heval⟩
      cases hidx : l.1 using Fin.cases with
      | zero =>
        exfalso
        have hfalse : c.any (fun l => l.1 == 0 && l.2 == b) = false :=
          Bool.eq_false_iff.mpr h
        have hmem := List.any_eq_false.mp hfalse l hl
        simp only [hidx, beq_self_eq_true, Bool.true_and] at hmem
        have hev : b = l.2 := by
          simpa [evalLit, hidx] using heval
        exact hmem (by rw [hev]; simp)
      | succ i =>
        refine ⟨(i, l.2), ⟨l, hl, by simp [hidx]⟩, ?_⟩
        simpa [evalLit, hidx] using heval

private lemma evalCNF_restrictCNF {n : ℕ} (b : Bool) (a : Fin n → Bool)
    (φ : CNF (Fin (n + 1))) :
    evalCNF a (restrictCNF b φ) = evalCNF (Fin.cons b a) φ := by
  induction φ with
  | nil => simp [restrictCNF, evalCNF]
  | cons c cs ih =>
    simp only [restrictCNF, List.filterMap_cons, evalCNF, List.all_cons]
    have hc := evalClause_restrictClause b a c
    cases hrc : restrictClause b c with
    | none =>
      rw [hrc] at hc
      simp only [← hc, Bool.true_and]
      exact ih
    | some c' =>
      rw [hrc] at hc
      simp only [List.all_cons, hc]
      congr 1

private lemma part2
    (oracle : ∀ m : ℕ, CNF (Fin m) → Bool)
    (horacle : ∀ m ψ, oracle m ψ = true ↔ IsSat ψ)
    (n : ℕ) (φ : CNF (Fin n)) :
    (satWitness n oracle φ).2 = n ∧
    (IsSat φ → evalCNF (satWitness n oracle φ).1 φ = true) := by
  induction n with
  | zero =>
    constructor
    · rfl
    · rintro ⟨a, ha⟩
      have hfun : Fin.elim0 = a := by
        ext i
        exact Fin.elim0 i
      simpa [satWitness, hfun] using ha
  | succ m ih =>
    unfold satWitness
    split
    · rename_i htrue
      have hrec := ih (restrictCNF true φ)
      refine ⟨by simp [hrec.1], ?_⟩
      intro _
      have hsatT : IsSat (restrictCNF true φ) := (horacle m (restrictCNF true φ)).mp htrue
      have hev := hrec.2 hsatT
      rwa [evalCNF_restrictCNF] at hev
    · rename_i hfalse
      have hrec := ih (restrictCNF false φ)
      refine ⟨by simp [hrec.1], ?_⟩
      rintro ⟨a, ha⟩
      have ha0 : a 0 = false := by
        cases h0 : a 0 with
        | false => rfl
        | true =>
          exfalso
          have hsatT : IsSat (restrictCNF true φ) := by
            refine ⟨fun i => a i.succ, ?_⟩
            rw [evalCNF_restrictCNF]
            have hcons : Fin.cons true (fun i => a i.succ) = a := by
              ext i
              cases i using Fin.cases with
              | zero => exact h0.symm
              | succ j => rfl
            rwa [hcons]
          exact hfalse ((horacle m (restrictCNF true φ)).mpr hsatT)
      have hsatF : IsSat (restrictCNF false φ) := by
        refine ⟨fun i => a i.succ, ?_⟩
        rw [evalCNF_restrictCNF]
        have hcons : Fin.cons false (fun i => a i.succ) = a := by
          ext i
          cases i using Fin.cases with
          | zero => exact ha0.symm
          | succ j => rfl
        rwa [hcons]
      have hev := hrec.2 hsatF
      rwa [evalCNF_restrictCNF] at hev

private lemma part3a
    (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nonempty (G.Coloring (Fin k)) ↔ IsSat (coloringCNF G k) := by
  constructor
  · rintro ⟨col⟩
    refine ⟨fun p => decide (col p.1 = p.2), ?_⟩
    rw [coloringCNF, evalCNF, List.all_append, Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro cl hcl
      simp only [List.mem_map, List.mem_finRange, true_and] at hcl
      obtain ⟨u, rfl⟩ := hcl
      rw [evalClause, List.any_eq_true]
      refine ⟨((u, col u), true), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨col u, List.mem_finRange _, rfl⟩
      · simp [evalLit]
    · rw [List.all_eq_true]
      intro cl hcl
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hcl
      obtain ⟨u, v, hcl⟩ := hcl
      split_ifs at hcl with hadj
      · simp only [List.mem_map, List.mem_finRange, true_and] at hcl
        obtain ⟨c, rfl⟩ := hcl
        rw [evalClause, List.any_eq_true]
        by_cases hu : col u = c
        · have hv : col v ≠ c := fun h => col.valid hadj (hu.trans h.symm)
          refine ⟨((v, c), false), by simp, ?_⟩
          simp [evalLit, hv]
        · refine ⟨((u, c), false), by simp, ?_⟩
          simp [evalLit, hu]
      · simp at hcl
  · rintro ⟨a, ha⟩
    rw [coloringCNF, evalCNF, List.all_append, Bool.and_eq_true] at ha
    have hexist : ∀ u : Fin n, ∃ c : Fin k, a (u, c) = true := by
      intro u
      have hcl : ((List.finRange k).map fun c => ((u, c), true)) ∈
          (List.finRange n).map fun u => (List.finRange k).map fun c => ((u, c), true) :=
        List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩
      have hev := List.all_eq_true.mp ha.1 _ hcl
      rw [evalClause, List.any_eq_true] at hev
      obtain ⟨l, hl, hevl⟩ := hev
      simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨c, rfl⟩ := hl
      exact ⟨c, by simpa [evalLit] using hevl⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u => (hexist u).choose) ?_⟩
    intro u v hadj heq
    let c := (hexist u).choose
    have hu : a (u, c) = true := (hexist u).choose_spec
    have hv : a (v, c) = true := by
      change a (v, (hexist u).choose) = true
      rw [heq]
      exact (hexist v).choose_spec
    have hcl : [((u, c), false), ((v, c), false)] ∈
        (List.finRange n).flatMap fun u =>
          (List.finRange n).flatMap fun v =>
            if G.Adj u v then
              (List.finRange k).map fun c => [((u, c), false), ((v, c), false)]
            else [] := by
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨u, v, by rw [if_pos hadj]; exact List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩⟩
    have hev := List.all_eq_true.mp ha.2 _ hcl
    simp [evalClause, evalLit, hu, hv] at hev

private lemma part3b
    (n m : ℕ) (φ : Fin m → Fin 3 → Lit (Fin n)) :
    IsSat3 φ ↔
    ∃ S : Finset (Fin m × Fin 3), S.card = m ∧ (cliqueGraph φ).IsClique (S : Set (Fin m × Fin 3)) := by
  constructor
  · rintro ⟨a, ha⟩
    let pick : Fin m → Fin m × Fin 3 := fun i => (i, (ha i).choose)
    have hpick_inj : Function.Injective pick := fun i j h => congrArg Prod.fst h
    let S : Finset (Fin m × Fin 3) := Finset.univ.image pick
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
    · intro p hp q hq hpq
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      have hij : i ≠ j := fun h => hpq (by rw [h])
      refine ⟨hij, ?_⟩
      rintro ⟨hvar, hpol⟩
      have hi : a (φ i (ha i).choose).1 = (φ i (ha i).choose).2 := by
        simpa [evalLit] using (ha i).choose_spec
      have hj : a (φ j (ha j).choose).1 = (φ j (ha j).choose).2 := by
        simpa [evalLit] using (ha j).choose_spec
      rw [hvar] at hi
      exact hpol (hi.symm.trans hj)
  · rintro ⟨S, hcard, hclique⟩
    have hfst_inj : Set.InjOn Prod.fst (S : Set (Fin m × Fin 3)) := by
      intro p hp q hq hfst
      by_contra hne
      exact (hclique hp hq hne).1 hfst
    have himg : S.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hfst_inj, hcard, Fintype.card_fin]
    let a : Fin n → Bool := fun v =>
      decide (∃ p ∈ S, (φ p.1 p.2).1 = v ∧ (φ p.1 p.2).2 = true)
    refine ⟨a, ?_⟩
    intro i
    have hi_mem : i ∈ S.image Prod.fst := by rw [himg]; exact Finset.mem_univ i
    obtain ⟨p, hpS, hp_fst⟩ := Finset.mem_image.mp hi_mem
    refine ⟨p.2, ?_⟩
    cases hp_pol : (φ p.1 p.2).2 with
    | true =>
      have ha_true : a (φ i p.2).1 = true := by
        simp only [a, decide_eq_true_eq]
        exact ⟨p, hpS, by rw [hp_fst], hp_pol⟩
      rw [evalLit, ha_true, ← hp_fst, hp_pol]
      rfl
    | false =>
      have ha_false : a (φ i p.2).1 = false := by
        simp only [a, decide_eq_false_iff_not, not_exists, not_and]
        intro q hqS hqvar hqpol
        have hne : p ≠ q := by
          intro heq
          subst heq
          rw [hp_pol] at hqpol
          exact Bool.false_ne_true hqpol
        have hadj := hclique hpS hqS hne
        exact hadj.2 ⟨by rw [hp_fst, hqvar], by rw [hp_pol, hqpol]; decide⟩
      rw [evalLit, ha_false, ← hp_fst, hp_pol]
      rfl

private lemma part4
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ χ : ℕ, χ ≤ n ∧
      (∀ k : ℕ, Nonempty (G.Coloring (Fin k)) ↔ χ ≤ k) ∧
      (∀ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) → S.card ≤ χ) := by
  have hex : ∃ k : ℕ, Nonempty (G.Coloring (Fin k)) :=
    ⟨n, ⟨SimpleGraph.Coloring.mk id (fun h => G.ne_of_adj h)⟩⟩
  classical
  let χ : ℕ := Nat.find hex
  have hχ_col : Nonempty (G.Coloring (Fin χ)) := Nat.find_spec hex
  have hχ_min : ∀ k : ℕ, Nonempty (G.Coloring (Fin k)) → χ ≤ k := fun k hk => Nat.find_min' hex hk
  have hχ_le : χ ≤ n := hχ_min n ⟨SimpleGraph.Coloring.mk id (fun h => G.ne_of_adj h)⟩
  have hiff : ∀ k : ℕ, Nonempty (G.Coloring (Fin k)) ↔ χ ≤ k := by
    intro k
    constructor
    · exact hχ_min k
    · intro hle
      obtain ⟨col⟩ := hχ_col
      exact ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hle (col v))
        (fun hadj heq => col.valid hadj (Fin.ext (congrArg (Fin.val (n := k)) heq)))⟩
  refine ⟨χ, hχ_le, hiff, ?_⟩
  intro S hS
  obtain ⟨col⟩ := hχ_col
  have hinj : Set.InjOn col (S : Set (Fin n)) := by
    intro u hu v hv heq
    by_contra hne
    exact col.valid (hS hu hv hne) heq
  have hle_card : (S.image col).card ≤ (Finset.univ : Finset (Fin χ)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injOn hinj, Finset.card_fin] at hle_card
  exact hle_card

theorem OMA.solution : type_of% @OMA.S_mo_283780.main :=
  ⟨part1a, part1b, part2, part3a, part3b, part4⟩
