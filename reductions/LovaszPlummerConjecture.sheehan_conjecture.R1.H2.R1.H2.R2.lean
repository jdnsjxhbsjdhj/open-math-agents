import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2
-- Credit: @ururk

/-
# Odd components of selected chords and the width of a Hamiltonian order

The parity argument works for every selection F of chords. Fix a first
directed edge. If the spanning cycle is unique, the terminal vertices
accessible by rotations using only the rim and F must include an entire
odd component of F. The original terminal is allowed. Every other
terminal counted in the obstruction must fail to close in the full graph.

The first open step concerns at most eight chords crossing each initial
segment. The second concerns a large cut in every order, subject to the
rotation obstruction. Both remain hypotheses of the reduction.

Why eight? A separate finite computation found a closed family of 35706
states for this bound. The computation is motivation only. A possible
route to the first step is to grow the prescribed path one vertex at a
time. A state records the ordered list of pending chord ends grouped by
vertex, with an auxiliary port at the first vertex and a continuation
port at the current last vertex. Record a subset of exterior matchings
of at most three pairs including the first port that permit completion
to a single cycle. A singleton pair from the first port to a chord end
that the next vertex consumes gives an alternative spanning path by
continuing along the rim. Otherwise subdivide each possible matched
wire at the next vertex, dropping matchings with over three pairs.
At fixed port grouping one may discard supersets of known states.
An invariant avoiding states with zero pending chords suffices.

For the second step, start with no selected chords. Once an entire odd
component is reachable, any larger selection that eliminates the
obstruction must include some chord crossing that component. Indeed,
reachable paths persist when edges are added. One can thus branch on
the crossing chords alone.

The path and rotation arguments adapt the first Sheehan reduction proof,
based on work by luciusacarr. Source links below identify the adapted parts.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2

open SimpleGraph Finset LovaszPlummerConjecture
open scoped Classical symmDiff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5a220595698e0bce2489eb9f3d404bb9d148ed4/proofs/LovaszPlummerConjecture.sheehan_conjecture.R1.H1.lean#L13-L197 (via LTS Wiki)
lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5a220595698e0bce2489eb9f3d404bb9d148ed4/proofs/LovaszPlummerConjecture.sheehan_conjecture.R1.H1.lean#L201-L478 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
lemma second_ordering (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (A K G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hGK : G ≤ K) (hKA : K ≤ A)
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (B : Set (Fin n → Fin n)) (hb : (fun i => i) ∈ B)
    (hrot : ∀ p ∈ B, ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 2 < n,
      K.Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) →
      (fun i : Fin n => p ⟨if i.val ≤ k then i.val else n + k - i.val, by split <;> omega⟩) ∈ B)
    (hends : ∀ z ∈ {z : Fin n | z = ⟨n - 1, by omega⟩ ∨
      (¬A.Adj z 0 ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = z)}, Odd (G.degree z)) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → A.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      A.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  classical
  -- Reversing the suffix is an involution, so every rotation has a reverse.
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j

  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
      rotIdx n k (rotIdx n k j) = j := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
      rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have := congrArg (rotIdx n k) h
      rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
    · rintro rfl; rfl

  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩

  have rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
      rotFin (rotFin P k hk) k hk = P := by
    ext ⟨j, hj⟩
    simp only [rotFin, rotIdx_invol hk hj]

  have rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
      {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 := hP h
    simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
    exact Fin.ext h1

  -- Intersect the closed family with paths in the smaller graph G.
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    P ∈ B
  let LVert := { P : Fin n → Fin n // IsGood P }
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have hL_symm : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, hk1, hadj, hQ_eq⟩
    dsimp only at hadj hQ_eq
    refine ⟨k, hk, hk1, ?_, ?_⟩
    · have hQ_n1 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [hidx]
      have hQ_k : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [hidx]
      change G.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [hQ_n1, hQ_k]
      exact (hP.2.2.2.1 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) hQ_eq.symm)
  have hL_irrefl : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, hP_eq⟩
    dsimp only at hP_eq
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) hP_eq
    have hidx : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have hrot : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [hidx]
    rw [hrot] at hv
    have hval := congrArg Fin.val (hP.1 hv)
    simp at hval
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => hL_symm _ _⟩, ⟨hL_irrefl⟩⟩
  have hrot_good : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk hk1 hadj
    dsimp only at hadj
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_, hrot _ hP.2.2.2.2 k hk1 hk (hGK hadj)⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, hk1]
      rw [hidx]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2.2.1 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact hadj.symm
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := (hP.2.2.2.1 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2; ext; dsimp; omega
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)], ?_, hb⟩
    intro i hi
    have hnext : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    exact hnext ▸ hc ⟨i, by omega⟩
  let P0 : LVert := ⟨fun i : Fin n => i, hP0_good⟩
  have hdeg_eq : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hmap :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have inj_lt : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (hb2 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) hb2) ≠
            rotFin P.1 b.val hb2 := by
        intro a b _ hlt hb2 heq
        have ha2 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) hb2
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) heq
        have hidx1 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt ha2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have hidx2 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt hb2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val ha2 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx1]
        have h2 : rotFin P.1 b.val hb2 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx2]
        rw [h1, h2] at hv
        have hval := congrArg Fin.val (P.2.1 hv)
        simp at hval; omega
      refine Finset.card_bij
        (fun k hk =>
          have hkm := (mem_filter.mp hk).2
          have hk2 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val hk2, hrot_good P k.val hk2 hkm.1 hkm.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have hkm := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, hkm.1, hkm.2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_mem := (mem_filter.mp hk₁).2
        have hk2_mem := (mem_filter.mp hk₂).2
        have hfun : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val heq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqv | hgt
        · exact absurd hfun (inj_lt k₁ k₂ hk1_mem.1 hlt (by omega))
        · exact Fin.ext heqv
        · exact absurd hfun.symm (inj_lt k₂ k₁ hk2_mem.1 hgt (by omega))
      · rintro ⟨Q, hQ⟩ hmem
        rw [Set.mem_toFinset, mem_neighborSet] at hmem
        rcases hmem with ⟨k, hk, hk1, hadj, hQ_eq⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk1, by simp; omega, hadj⟩, ?_⟩
        exact Subtype.ext hQ_eq.symm
    exact hmap.symm.trans (by simp)

  -- Exclude the penultimate vertex and, for a closing path, the start.
  have hdeg_char : ∀ P : LVert, Odd (G.degree (P.1 ⟨n - 1, by omega⟩)) →
      (Odd (L.degree P) ↔ G.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P ho
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
    have hzOdd : G.degree z % 2 = 1 := Nat.odd_iff.mp ho
    have hP_bij : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => G.Adj z (P.1 i))
    have hS_card : S_idx.card = G.degree z := by
      have : S_idx.card = (G.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := hP_bij.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      exact this
    let nm2 : Fin n := ⟨n - 2, by omega⟩
    have hnm2_mem : nm2 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnm1_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have hadj_nm2 := (P.2.2.2.2.1 (n - 2) (by omega)).symm
      rwa [hnm1_eq] at hadj_nm2
    have hS_sub : ∀ i ∈ S_idx, i = nm2 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = nm2
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have hne_last : i ≠ ⟨n - 1, by omega⟩ := by
            intro heq
            exact G.loopless.irrefl z (by simpa [z, heq] using (mem_filter.mp hi).2)
          have hiv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hiv2 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have hiv1 : i.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ G.Adj z (P.1 i)
    change Odd K_idx.card ↔ G.Adj z 0
    have hS_part : (S_idx.erase nm2).card = G.degree z - 1 := by
      rw [Finset.card_erase_of_mem hnm2_mem, hS_card]
    by_cases hadj0 : G.Adj z 0
    · have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase nm2 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [nm2] at hval
        omega
      have hK_eq_erase : K_idx = (S_idx.erase nm2).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hiH⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h0, h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, Finset.card_erase_of_mem h0_mem, hS_part]
      have hpos := Finset.card_pos.mpr ⟨_, h0_mem⟩
      rw [hS_part] at hpos
      simp only [hadj0, iff_true, Nat.odd_iff]
      omega
    · have hK_eq_erase : K_idx = S_idx.erase nm2 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, hiH⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at hiH
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, hS_part]
      simp only [hadj0, iff_false, Nat.odd_iff]
      omega
  have hP0_odd : Odd (L.degree P0) := by
    rw [hdeg_char P0 (hends _ (Or.inl rfl))]
    change G.Adj ⟨n - 1, by omega⟩ 0
    have wrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact wrap ▸ hc ⟨n - 1, by omega⟩
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 hP0_odd

  have hP1_closes : A.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := by
    by_contra h
    have hmem : P1.1 ⟨n - 1, by omega⟩ ∈ {z : Fin n | z = ⟨n - 1, by omega⟩ ∨
      (¬A.Adj z 0 ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = z)} :=
      Or.inr ⟨h, P1.1, P1.2.2.2.2.2, rfl⟩
    exact h (hKA (hGK ((hdeg_char P1 (hends _ hmem)).mp hP1_odd)))
  have hP1_ne_fun : P1.1 ≠ fun i : Fin n => i := by
    intro heq
    exact hP1_ne (Subtype.ext heq)
  have hdiff : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact hP1_ne_fun (funext h)
  rcases hdiff with ⟨i_diff, hi_diff⟩
  exact ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, fun i hi => hKA (hGK (P1.2.2.2.2.1 i hi)), hP1_closes,
    i_diff.val, i_diff.isLt, hi_diff⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5a220595698e0bce2489eb9f3d404bb9d148ed4/proofs/LovaszPlummerConjecture.sheehan_conjecture.R1.H1.lean#L532-L654 (via LTS Wiki)

lemma close_ordering {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (c : G.Walk v v)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Fin n ≃ V)
    (he_edges : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1)))
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp0 : p ⟨0, by omega⟩ = 0) (hp1 : p ⟨1, by omega⟩ = 1)
    (hp_adj : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (e (p ⟨i, by omega⟩)) (e (p ⟨i + 1, hi⟩)))
    (hp_last : G.Adj (e (p ⟨n - 1, by omega⟩)) (e 0))
    (i_diff : ℕ) (hi_diff_lt : i_diff < n) (hi_diff : p ⟨i_diff, hi_diff_lt⟩ ≠ ⟨i_diff, hi_diff_lt⟩) :
    ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have hl_ne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hl_len : l.length = n := by simp [l]
  have hl_nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn]
    exact hp_adj i hi
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  have hhead : l.head hl_ne = e ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn, hp0]
    rfl
  have hlast : l.getLast hl_ne = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, hl_len, List.getElem_ofFn]
  have hadj_close : G.Adj (l.head hl_ne) (l.getLast hl_ne) := by
    rw [hhead, hlast]
    exact hp_last.symm
  let c' : G.Walk (l.head hl_ne) (l.head hl_ne) := Walk.cons hadj_close q.reverse
  have hc'_edge_not : s(l.head hl_ne, l.getLast hl_ne) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, heq⟩
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn] at heq
    rw [hhead, hlast] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
  have hc'_cyc : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, hc'_edge_not⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr hl_nodup
  have hc'_ham : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have hp_bij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp hp_bij).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head hl_ne, c', ⟨hc'_cyc, hc'_ham⟩, ?_⟩
  intro hfin
  have hedge_sub : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    have hmem : s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) ∈ c'.edges.toFinset := by
      rw [List.mem_toFinset]
      simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
      right
      refine ⟨i, by rw [hl_len]; exact hi, ?_⟩
      simp [l]
    rw [hfin, List.mem_toFinset] at hmem
    exact (he_edges _ _).mp hmem
  have hp_eq_id : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hk0)) with rfl | hk1
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have hk_m1 : k - 1 < k := by omega
          have hk_m2 : k - 2 < k := by omega
          have hpm1 := ih (k - 1) hk_m1 (by omega)
          have hpm2 := ih (k - 2) hk_m2 (by omega)
          obtain ⟨j, hj⟩ := hedge_sub (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have hstep : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [hpm1] at hstep
          rcases hstep with hplus | hminus
          · have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [hplus, Fin.ext_iff, Fin.val_add, h1val]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have hkp : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) hminus
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this; omega)]
                simp; omega
              exact hv
            have heq := hp_inj (hkp.trans hpm2.symm)
            have hval := congrArg Fin.val heq
            simp at hval; omega
  exact hi_diff (hp_eq_id i_diff hi_diff_lt)

section Toggle
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma even_degree_symmDiff (J K : SimpleGraph V) (z : V) :
    Even ((J ∆ K).degree z) ↔ (Even (J.degree z) ↔ Even (K.degree z)) := by
  have aux (s t : Finset V) :
      Even ((s \ t) ∪ (t \ s)).card ↔ (Even s.card ↔ Even t.card) := by
    rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.even_add]
    have hs := Finset.card_sdiff_add_card_inter s t
    have ht := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at ht
    rw [← hs, ← ht, Nat.even_add, Nat.even_add]
    tauto
  have heq : (J ∆ K).neighborFinset z =
      (J.neighborFinset z \ K.neighborFinset z) ∪
      (K.neighborFinset z \ J.neighborFinset z) := by
    ext
    rw [mem_neighborFinset]
    simp [symmDiff_def]
  rw [← card_neighborFinset_eq_degree, heq]
  exact aux _ _

end Toggle

private lemma even_degree_edge {V : Type} [DecidableEq V] {a b : V} (hne : a ≠ b) (z : V)
    [Fintype ((edge a b).neighborSet z)] :
    Even ((edge a b).degree z) ↔ (z = a ↔ z = b) := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hza : z = a
  · have heq : (edge a b).neighborFinset z = {b} := by
      ext w
      simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]
      grind
    simp [heq, hza, hne]
  by_cases hzb : z = b
  · have heq : (edge a b).neighborFinset z = {a} := by
      ext w
      simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]
      grind
    simp [heq, hzb, hne.symm]
  have heq : (edge a b).neighborFinset z = ∅ := by
    ext w
    simp [edge_adj, hza, hzb]
  simp [heq, hza, hzb]

section Toggle
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Keep the edges traversed an odd number of times on the walk. -/
private lemma walk_toggle {F : SimpleGraph V} {x y : V} (p : F.Walk x y) :
    ∃ K : SimpleGraph V, K ≤ F ∧ ∀ z, Even (K.degree z) ↔ (z = x ↔ z = y) := by
  induction p with
  | nil =>
    refine ⟨⊥, bot_le, fun z => ?_⟩
    simp
  | @cons a b c hab _ ih =>
    obtain ⟨J, hJ, he⟩ := ih
    have hEdge : edge a b ≤ F := (F.edge_le_iff).2 (.inr hab)
    refine ⟨edge a b ∆ J, symmDiff_le_sup.trans (sup_le hEdge hJ), fun z => ?_⟩
    rw [even_degree_symmDiff, even_degree_edge hab.ne, he]
    tauto

/-- Apply the handshaking lemma just on the component containing `x`. -/
private lemma odd_component_of_unique_even {F J : SimpleGraph V} (hJ : J ≤ F) {x : V}
    (hx : Even (J.degree x))
    (ho : ∀ y, F.Reachable x y → y ≠ x → ¬Even (J.degree y)) :
    Odd {y | F.Reachable x y}.ncard := by
  let T : Set V := {y | F.Reachable x y}
  let u : T := ⟨x, Reachable.rfl⟩
  have hd (y : T) : (J.induce T).degree y = J.degree y.val := by
    apply degree_induce_of_neighborSet_subset
    intro z hz
    exact Reachable.trans y.property (Adj.reachable (hJ hz))
  have hodd := (J.induce T).even_card_odd_degree_vertices
  have heq : Finset.univ.filter (fun y : T => Odd ((J.induce T).degree y)) =
      Finset.univ.erase u := by
    ext y
    rw [Finset.mem_filter_univ, hd, ← Nat.not_even_iff_odd, Finset.mem_erase]
    by_cases hy : y = u
    · subst y
      simp [u, hx]
    · have hyx : y.val ≠ x := fun h => hy (Subtype.ext h)
      simp [hy, ho y.val y.property hyx]
  rw [heq] at hodd
  change Odd T.ncard
  rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ,
    ← Finset.card_erase_add_one (Finset.mem_univ u)]
  exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hodd)

/-- Any obstruction to odd degrees on the prescribed set contains an odd component. -/
theorem parity_obstruction (C F : SimpleGraph V) (hdis : Disjoint C F)
    (hC : ∀ u, Even (C.degree u)) (S : Set V)
    (h : ∀ H : SimpleGraph V, C ≤ H → H ≤ C ⊔ F → ∃ x ∈ S, Even (H.degree x)) :
    ∃ x : V, (∀ y, F.Reachable x y → y ∈ S) ∧ Odd {y | F.Reachable x y}.ncard := by
  -- A path toggle changes parity at its ends only. Minimize even vertices in S.
  let bad (J : SimpleGraph V) : Set V := {z | z ∈ S ∧ Even (J.degree z)}
  obtain ⟨J, hJ, hmin⟩ := Set.exists_min_image {J : SimpleGraph V | J ≤ F}
    (fun J => (bad J).ncard) (Set.toFinite _) ⟨⊥, show (⊥ : SimpleGraph V) ≤ F from bot_le⟩
  change J ≤ F at hJ
  obtain ⟨x, hxs, hx⟩ := h (C ⊔ J) le_sup_left (sup_le_sup_left hJ C)
  have hdeg (H : SimpleGraph V) (hH : H = C ⊔ J) :
      H.degree x = C.degree x + J.degree x := by
    have hun : H.neighborFinset x = C.neighborFinset x ∪ J.neighborFinset x := by
      ext w
      rw [mem_neighborFinset, Finset.mem_union, mem_neighborFinset, mem_neighborFinset, hH, sup_adj]
    rw [← card_neighborFinset_eq_degree, hun, Finset.card_union_of_disjoint
      (disjoint_neighborFinset_of_disjoint C J x (hdis.mono_right hJ))]
    rfl
  rw [hdeg _ rfl] at hx
  have hxe : Even (J.degree x) := (Nat.even_add.mp hx).mp (hC x)
  -- From the remaining even vertex, every other reachable vertex is odd and in S.
  have hrest (y : V) (hy : F.Reachable x y) (hne : y ≠ x) :
      y ∈ S ∧ ¬Even (J.degree y) := by
    obtain ⟨p⟩ := hy
    obtain ⟨K, hK, he⟩ := walk_toggle p
    have hx' : ¬Even ((J ∆ K).degree x) := by
      rw [even_degree_symmDiff, he]
      simp [hxe, hne.symm]
    have hJK : J ∆ K ≤ F := symmDiff_le_sup.trans (sup_le hJ hK)
    by_contra hn
    have hlt : bad (J ∆ K) ⊂ bad J := by
      constructor
      · intro z hz
        obtain ⟨hzs, hze⟩ := hz
        refine ⟨hzs, ?_⟩
        have hzx : z ≠ x := by
          intro heq
          subst z
          exact hx' hze
        rw [even_degree_symmDiff, he] at hze
        by_cases hzy : z = y
        · subst z
          exact Classical.byContradiction fun hny => hn ⟨hzs, hny⟩
        · exact hze.mpr (iff_of_false hzx hzy)
      · exact fun hsub => hx' (hsub (show x ∈ bad J from ⟨hxs, hxe⟩)).2
    exact (Set.ncard_lt_ncard hlt).not_ge (hmin (J ∆ K) hJK)
  refine ⟨x, ?_, odd_component_of_unique_even hJ hxe (fun y hy hyx => (hrest y hy hyx).2)⟩
  intro y hy
  by_cases hyx : y = x
  · exact hyx.symm ▸ hxs
  exact (hrest y hy hyx).1

end Toggle

lemma rim_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i+1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by omega : 1 < n)

lemma rim_even {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (inst : Fintype ((cycleGraph n).neighborSet i)) :
    Even (@SimpleGraph.degree _ (cycleGraph n) i inst) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  have swap (j : Fintype ((cycleGraph (m+3)).neighborSet i)) :
      @SimpleGraph.degree _ (cycleGraph (m+3)) i inst =
        @SimpleGraph.degree _ (cycleGraph (m+3)) i j := by
    rw [Subsingleton.elim inst j]
  have hdeg : @SimpleGraph.degree _ (cycleGraph (m+3)) i inst = 2 :=
    (swap _).trans (@cycleGraph_degree_three_le m i)
  rw [hdeg]
  exact even_two

/-- A unique spanning cycle forces an odd component of every selected chord
graph inside the set of possible last vertices. -/
theorem odd_component_of_unique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (c : G.Walk v v)
    (unique : ∀ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d →
      d.edges.toFinset = c.edges.toFinset)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Fin n ≃ V)
    (he : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1)))
    (F : SimpleGraph (Fin n)) (hdis : Disjoint (cycleGraph n) F)
    (hle : cycleGraph n ⊔ F ≤ SimpleGraph.comap e G)
    (B : Set (Fin n → Fin n)) (hb : (fun i => i) ∈ B)
    (hrot : ∀ p ∈ B, ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 2 < n,
      (cycleGraph n ⊔ F).Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) →
      (fun i : Fin n => p ⟨if i.val ≤ k then i.val else n + k - i.val, by split <;> omega⟩) ∈ B) :
    ∃ x : Fin n, (∀ y, F.Reachable x y →
      y ∈ {z : Fin n | z = ⟨n - 1, by omega⟩ ∨
      (¬(SimpleGraph.comap e G).Adj z 0 ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = z)}) ∧
      Odd {y | F.Reachable x y}.ncard := by
  refine parity_obstruction (cycleGraph n) F hdis (fun u => rim_even hn u _)
    ({z : Fin n | z = ⟨n - 1, by omega⟩ ∨
      (¬(SimpleGraph.comap e G).Adj z 0 ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = z)}) ?_
  intro H hCH hHK
  by_contra h
  have hodd : ∀ z ∈ {z : Fin n | z = ⟨n - 1, by omega⟩ ∨
      (¬(SimpleGraph.comap e G).Adj z 0 ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = z)},
      Odd (H.degree z) := by
    exact fun z hz => Nat.not_even_iff_odd.mp fun heven => h ⟨z, hz, heven⟩
  obtain ⟨p, hpi, h0, h1, hp, hl, i, hi, hdiff⟩ :=
    second_ordering n hn _ _ H hHK hle (fun i => hCH (rim_step hn i)) B hb hrot hodd
  obtain ⟨w, d, hd, hne⟩ := close_ordering G v c hn e he p hpi h0 h1 hp hl i hi hdiff
  exact hne (unique w d hd)

/-- Bounded width. The orientation in the filter counts each crossing chord once. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hreg : ∀ u, G.degree u = 4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ e : Fin n ≃ V,
      (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1))) →
      (∀ k : ℕ, ((univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1.val < k ∧ k ≤ p.2.val ∧ G.Adj (e p.1) (e p.2) ∧
        s(e p.1,e p.2) ∉ c.edges).card ≤ 8) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

/-- Residual case. Every order has a large cut and obeys the odd component
condition for all selections of chords and all rotation-closed families. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hreg : ∀ u, G.degree u = 4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    (∀ (n : ℕ) [NeZero n], ∀ _hn : 3 ≤ n, ∀ e : Fin n ≃ V,
      (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1))) →
      (¬ (∀ k : ℕ, ((univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1.val < k ∧ k ≤ p.2.val ∧ G.Adj (e p.1) (e p.2) ∧
        s(e p.1,e p.2) ∉ c.edges).card ≤ 8)) ∧
      ∀ F : SimpleGraph (Fin n), Disjoint (cycleGraph n) F →
        cycleGraph n ⊔ F ≤ SimpleGraph.comap e G →
        ∀ B : Set (Fin n → Fin n), (fun i => i) ∈ B →
        (∀ p ∈ B, ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 2 < n,
          (cycleGraph n ⊔ F).Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) →
          (fun i : Fin n => p ⟨if i.val ≤ k then i.val else n + k - i.val, by split <;> omega⟩) ∈ B) →
        ∃ x, (∀ y, F.Reachable x y →
          y = ⟨n - 1, by omega⟩ ∨ (¬G.Adj (e y) (e 0) ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = y)) ∧
          Odd {y | F.Reachable x y}.ncard) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1.H2 := by
  intro narrow residual V _ _ G _ hreg v c hc hm hi
  by_contra h
  have hu : ∀ w (d : G.Walk w w), IsHamiltonianCycle G d →
      d.edges.toFinset = c.edges.toFinset := by
    intro w d hd
    by_contra hne
    exact h ⟨w, d, hd, hne⟩
  apply h
  apply residual G hreg v c hc hm hi
  intro n _ hn e he
  constructor
  · exact fun hw => h (narrow G hreg v c hc n hn e he hw)
  · intro F hdis hle B hb hrot
    exact odd_component_of_unique G v c hu hn e he F hdis hle B hb hrot

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2
