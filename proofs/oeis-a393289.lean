import OMAStatements.S_oeis_a393289

-- Source: https://oeis.org/A393289 (path complement). Formal statement by @max-otc.
-- Credit: @DoyeonKim3604 with Codex, for the combined proof and new implementations below.
-- Credit: @L-sky, https://github.com/lefttosolve2/open-math-agents/pull/302905 (Apache-2.0).
-- R1 and its H1 at 76bb9c0daa62785fc810dbada536065a79b4b518 supply Euler, 10 and residues 0,9.
-- Their edge-deletion argument is also used for monotonicity in the last transfer.
-- Source: Alexander Metzger and Austin Ulrigg, The Genus of a Complete Graph Minus a
-- Hamiltonian Cycle, https://arxiv.org/abs/2612.38167. Credit for the mathematical
-- construction, current graphs and finite starting embeddings belongs to the authors.
-- Our proof checks numerical data derived from https://github.com/austinulrigg/kn-cn-genus
-- (0103f4b7a74fca0bb3c72246ebdb7246f6661ee7). The new Lean implementation is independent.
-- Credit to @perturbedmuffin for the earlier edge-retention suggestion on the board.
-- See notes 3172582 and 3172584 for the argument and finite certificate provenance.
-- Related work by @Deldor14, AlyciaBHZ, chronoai-shining and authors of PRs 372744 and 373026.
-- We construct oriented triangulations with at most five edges beyond a path complement.
-- Each residue family is verified for an arbitrary parameter. Direct finite rotation
-- certificates handle the remaining small orders, including the exceptional Euler gap at 10
-- dealt with separately in the first part.

section

-- Reduction oeis-a393289.R1 of A393289: Genus of the n-path complement graph.
-- Credit: @L-sky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main supplies the Euler lower bound for every n of at least 8, including the existence of a
-- rotation system with an integral genus. What remains is the exceptional order n = 10 together with the
-- matching upper bound for the residues 0 and 9 modulo 12 (H1); then the upper bound for the residues that
-- triangulations with a few missing edges reach (H2), for the residues 2, 7, 10 and 11 (H3), and for the
-- residues 3 and 6 and the rest of the residue 1 (H4).

namespace OMA.R_oeis_a393289_R1

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-- The exceptional order n = 10, and the upper bound for n congruent to 0 or 9 modulo 12. -/
def H1 : Prop := OMA.S_oeis_a393289.genus 10 = 3 ∧ ∀ n : ℕ, 8 ≤ n → (n % 12 = 0 ∨ n % 12 = 9) →
  (OMA.S_oeis_a393289.genus n : ℤ) ≤ ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-! ## Orbits of a permutation without fixed points -/

section Orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma quot_mk_eq_iff (f : Perm α) (r : α → α → Prop) (hr : ∀ p q, r p q ↔ q = f p) (x y : α) :
    Quot.mk r x = Quot.mk r y ↔ f.SameCycle x y := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      rw [hr] at hab
      subst hab
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    | refl a => exact SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    subst hk
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (Quot.sound ?_)
      rw [hr, pow_succ', Perm.mul_apply]

lemma card_cycleType_eq_card_quot (f : Perm α) (hf : ∀ x, f x ≠ x) (r : α → α → Prop)
    (hr : ∀ p q, r p q ↔ q = f p) :
    Multiset.card f.cycleType = Nat.card (Quot r) := by
  have hsupp : ∀ x, x ∈ f.support := fun x => mem_support.2 (hf x)
  have hmem : ∀ x, f.cycleOf x ∈ f.cycleFactorsFinset := fun x =>
    cycleOf_mem_cycleFactorsFinset_iff.2 (hsupp x)
  let g : Quot r → f.cycleFactorsFinset :=
    Quot.lift (fun x => ⟨f.cycleOf x, hmem x⟩) (fun a b hab => by
      have h := (quot_mk_eq_iff f r hr a b).1 (Quot.sound hab)
      exact Subtype.ext h.cycleOf_eq)
  have hg : Function.Bijective g := by
    constructor
    · intro a b
      induction a using Quot.ind with | mk x => ?_
      induction b using Quot.ind with | mk y => ?_
      intro h
      have h' : f.cycleOf x = f.cycleOf y := congrArg Subtype.val h
      rw [quot_mk_eq_iff f r hr]
      have : y ∈ (f.cycleOf x).support := by
        rw [h', mem_support_cycleOf_iff]
        exact ⟨SameCycle.refl _ _, hsupp y⟩
      exact (mem_support_cycleOf_iff.1 this).1
    · rintro ⟨c, hc⟩
      have hc' := mem_cycleFactorsFinset_iff.1 hc
      obtain ⟨x, hx, -⟩ := hc'.1
      have hxc : x ∈ c.support := mem_support.2 hx
      refine ⟨Quot.mk r x, Subtype.ext ?_⟩
      exact (cycle_is_cycleOf hxc hc).symm
  rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_coe,
    cycleType_def, Multiset.card_map]
  rfl

lemma sign_eq_of_fixedPointFree (f : Perm α) (hf : ∀ x, f x ≠ x) (r : α → α → Prop)
    (hr : ∀ p q, r p q ↔ q = f p) :
    sign f = (-1) ^ (Fintype.card α + Nat.card (Quot r)) := by
  have hs : f.support = Finset.univ := by
    ext x; simp [hf x]
  rw [sign_of_cycleType, sum_cycleType, hs, Finset.card_univ,
    card_cycleType_eq_card_quot f hf r hr]

lemma sign_involution (f : Perm α) (hf : ∀ x, f x ≠ x) (h2 : f ^ 2 = 1) :
    ∃ k, Fintype.card α = 2 * k ∧ sign f = (-1) ^ k := by
  have hs : f.support = Finset.univ := by
    ext x; simp [hf x]
  have hall : ∀ m ∈ f.cycleType, m = 2 := by
    intro m hm
    have h1 : m ∣ 2 := (dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one h2)
    have h3 := two_le_of_mem_cycleType hm
    have h4 := Nat.le_of_dvd (by norm_num) h1
    omega
  have hrep : f.cycleType = Multiset.replicate (Multiset.card f.cycleType) 2 :=
    Multiset.eq_replicate_card.2 hall
  have hsum : Fintype.card α = 2 * Multiset.card f.cycleType := by
    have := sum_cycleType f
    rw [hs, Finset.card_univ] at this
    rw [← this]
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  refine ⟨Multiset.card f.cycleType, hsum, ?_⟩
  rw [sign_of_cycleType, sum_cycleType, hs, Finset.card_univ, hsum, pow_add, pow_mul]
  simp

end Orbits

/-! ## Darts -/

variable {n : ℕ}

lemma adj_symm {i j : Fin n} (h : adj n i j) : adj n j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma card_dart (hn : 1 ≤ n) : Nat.card (Dart n) = (n - 1) * (n - 2) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let diag : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let up : Finset (Fin (m+1) × Fin (m+1)) :=
    Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let down : Finset (Fin (m+1) × Fin (m+1)) :=
    Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hbad : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2)
      = diag ∪ up ∪ down := by
    ext ⟨i, j⟩
    have hmemf : (i, j) ∈ Finset.univ.filter
        (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) ↔ ¬ adj (m+1) i j := by simp
    rw [hmemf]
    simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq,
      diag, up, down]
    unfold adj
    constructor
    · intro h
      by_cases h1 : i = j
      · exact Or.inl (Or.inl ⟨i, rfl, h1⟩)
      by_cases h2 : i.val + 1 = j.val
      · refine Or.inl (Or.inr ⟨⟨i.val, by omega⟩, ?_, ?_⟩)
        · exact Fin.ext rfl
        · exact Fin.ext (by simpa using h2)
      have h3 : j.val + 1 = i.val := by
        by_contra h3
        exact h ⟨h1, h2, h3⟩
      refine Or.inr ⟨⟨j.val, by omega⟩, ?_, ?_⟩
      · exact Fin.ext (by simpa using h3)
      · exact Fin.ext rfl
    · rintro ((⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) | ⟨a, rfl, rfl⟩) h
      · exact h.1 rfl
      · exact h.2.1 (by simp)
      · exact h.2.2 (by simp)
  have hd : diag.card = m + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact (Prod.mk.inj h).1
  have hu : up.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.castSucc_injective _ (Prod.mk.inj h).1
  have hw : down.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.succ_injective _ (Prod.mk.inj h).1
  have h1 : Disjoint diag up := by
    rw [Finset.disjoint_left]
    simp only [diag, up, Finset.mem_image, Finset.mem_univ, true_and]
    rintro p ⟨a, rfl⟩ ⟨b, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have := congrArg Fin.val (h1.trans h2.symm)
    simp at this
  have h2 : Disjoint (diag ∪ up) down := by
    rw [Finset.disjoint_left]
    simp only [diag, up, down, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro p (⟨a, rfl⟩ | ⟨a, rfl⟩) ⟨b, h⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := congrArg Fin.val (h1.trans h2.symm)
      simp at this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have e1 := congrArg Fin.val h1
      have e2 := congrArg Fin.val h2
      simp at e1 e2
      omega
  have hbadc : (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2)).card
      = 3 * m + 1 := by
    rw [hbad, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, hd, hu, hw]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hbadc, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)) (by simp)]
  rcases m with _ | k
  · simp at htot ⊢; omega
  · have e1 : k + 1 + 1 - 1 = k + 1 := by omega
    have e2 : k + 1 + 1 - 2 = k := by omega
    rw [e1, e2]
    nlinarith

/-! ## Face tracing and rotation -/

variable (σ : Fin n → Perm (Fin n))

lemma adj_apply (h : IsRot n σ) {u v : Fin n} (huv : adj n v u) : adj n v (σ v u) := by
  have hu : u ∈ (σ v).support := by rw [(h v).2]; simpa using huv
  have := apply_mem_support.2 hu
  rw [(h v).2] at this
  simpa using this

lemma apply_ne (h : IsRot n σ) {u v : Fin n} (huv : adj n v u) : σ v u ≠ u := by
  have hu : u ∈ (σ v).support := by rw [(h v).2]; simpa using huv
  exact mem_support.1 hu

lemma exists_rev : ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.2, p.1.1) :=
  ⟨Function.Involutive.toPerm (fun p => ⟨(p.1.2, p.1.1), adj_symm p.2⟩) (fun _ => rfl), fun _ => rfl⟩

lemma exists_rot (h : IsRot n σ) :
    ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.1, σ p.1.1 p.1.2) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨(p.1.1, σ p.1.1 p.1.2), adj_apply σ h p.2⟩) ?_, fun _ => rfl⟩
  apply Finite.injective_iff_bijective.1
  intro p q hpq
  have h' := Subtype.ext_iff.1 hpq
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  rw [← h1] at h2
  exact Subtype.ext (Prod.ext h1 ((σ p.1.1).injective h2))

lemma exists_face (h : IsRot n σ) :
    ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1) := by
  obtain ⟨a, ha⟩ := exists_rev (n := n)
  obtain ⟨b, hb⟩ := exists_rot σ h
  refine ⟨b * a, fun p => ?_⟩
  rw [Perm.mul_apply, hb, ha]

lemma face_ne (h : IsRot n σ) (f : Perm (Dart n))
    (hf : ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1)) (p : Dart n) : f p ≠ p := by
  intro e
  have := congrArg (fun d : Dart n => d.1.1) e
  simp only [hf] at this
  exact p.2.1 this.symm

lemma face_face_ne (h : IsRot n σ) (f : Perm (Dart n))
    (hf : ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1)) (p : Dart n) : f (f p) ≠ p := by
  intro e
  have e' := congrArg Subtype.val e
  rw [hf, hf] at e'
  exact apply_ne σ h (adj_symm p.2) (Prod.mk.inj e').1

/-- Every face has length at least three. -/
lemma three_mul_faces_le (h : IsRot n σ) : 3 * faces n σ ≤ Nat.card (Dart n) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_face σ h
  have hrel : ∀ p q : Dart n, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = f p := fun p q => by
    rw [Subtype.ext_iff, hf]
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  let g : Quot r × Fin 3 → Dart n := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot r) (i : ℕ), Quot.mk r ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f r hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    have hcd : c = d := by
      rw [← key c i.val, ← key d j.val]
      exact congrArg _ e
    subst hcd
    have : i = j := by
      have a := face_ne σ h f hf c.out
      have b := face_face_ne σ h f hf c.out
      have a' := face_ne σ h f hf (f c.out)
      revert e
      fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
        first
          | exact a e | exact a e.symm | exact b e | exact b e.symm
          | exact a' e | exact a' e.symm
    rw [this]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
  unfold faces
  change 3 * Nat.card (Quot r) ≤ _
  omega

/-- The Euler characteristic of any rotation system is even. -/
lemma parity (hn : 8 ≤ n) (h : IsRot n σ) :
    ∃ k, Nat.card (Dart n) = 2 * k ∧ Even (faces n σ + n + k) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨rot, hrotv⟩ := exists_rot σ h
  obtain ⟨rev, hrevv⟩ := exists_rev (n := n)
  obtain ⟨face, hfacev⟩ := exists_face σ h
  have hrel : ∀ p q : Dart n, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = face p := fun p q => by
    rw [Subtype.ext_iff, hfacev]
  -- the orbits of `rot` are the vertices
  let r : Dart n → Dart n → Prop := fun p q => q = rot p
  have hpow : ∀ (p : Dart n) (i : ℕ),
      ((rot ^ i) p).1 = (p.1.1, (σ p.1.1 ^ i) p.1.2) := by
    intro p i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      rw [hrotv, ih]
  have hrotne : ∀ p, rot p ≠ p := by
    intro p e
    have := congrArg (fun d : Dart n => d.1.2) e
    simp only [hrotv] at this
    exact apply_ne σ h p.2 this
  have hvert : Nat.card (Quot r) = n := by
    let g : Quot r → Fin n := Quot.lift (fun p => p.1.1) (fun a b hab => by
      subst hab; simp only [hrotv])
    have hg : Function.Bijective g := by
      constructor
      · intro a b
        induction a using Quot.ind with | mk p => ?_
        induction b using Quot.ind with | mk q => ?_
        intro e
        change p.1.1 = q.1.1 at e
        rw [quot_mk_eq_iff (rot) r (fun _ _ => Iff.rfl)]
        have hp : σ p.1.1 p.1.2 ≠ p.1.2 := apply_ne σ h p.2
        have hq : σ p.1.1 q.1.2 ≠ q.1.2 := by rw [e]; exact apply_ne σ h q.2
        obtain ⟨i, hi⟩ := ((h p.1.1).1.sameCycle hp hq).exists_nat_pow_eq
        have : (rot ^ i) p = q := by
          apply Subtype.ext
          rw [hpow, hi, e]
        rw [← this]
        exact sameCycle_pow_right.2 (SameCycle.refl _ _)
      · intro v
        obtain ⟨u, hu, -⟩ := (h v).1
        have : u ∈ (σ v).support := mem_support.2 hu
        rw [(h v).2] at this
        exact ⟨Quot.mk r ⟨(v, u), by simpa using this⟩, rfl⟩
    rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrot := sign_eq_of_fixedPointFree (rot) hrotne r (fun _ _ => Iff.rfl)
  have hface := sign_eq_of_fixedPointFree face (face_ne σ h face hfacev)
    (fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)) hrel
  have hrevne : ∀ p : Dart n, rev p ≠ p := by
    intro p e
    have := congrArg (fun d : Dart n => d.1.1) e
    simp only [hrevv] at this
    exact p.2.1 this.symm
  have hrev2 : (rev : Perm (Dart n)) ^ 2 = 1 := by
    ext1 p
    apply Subtype.ext
    rw [pow_two, Perm.mul_apply, hrevv, hrevv, Perm.one_apply]
  obtain ⟨k, hk, hsrev⟩ := sign_involution rev hrevne hrev2
  have hmul : face = rot * rev := by
    ext1 p
    apply Subtype.ext
    rw [Perm.mul_apply, hrotv, hrevv, hfacev]
  rw [hmul, Equiv.Perm.sign_mul, hrot, hsrev, hvert] at hface
  refine ⟨k, by rw [Nat.card_eq_fintype_card, hk], ?_⟩
  change (-1 : ℤˣ) ^ (Fintype.card (Dart n) + n) * (-1) ^ k
    = (-1) ^ (Fintype.card (Dart n) + faces n σ) at hface
  rw [← pow_add, pow_add, pow_add, pow_add, hk, pow_mul] at hface
  simp only [even_two, Even.neg_pow, one_pow, one_mul] at hface
  rw [← pow_add] at hface
  have : (-1 : ℤˣ) ^ (faces n σ + n + k) = 1 := by
    rw [add_assoc, pow_add, ← hface, ← pow_add, ← two_mul, pow_mul]
    simp
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 this

/-! ## Consequences for `genus` -/

/-- Euler lower bound for every rotation system realising genus `g`. -/
theorem bound_of_rotation (hn : 8 ≤ n) (h : IsRot n σ) (g : ℕ)
    (e : 2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)) :
    ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ ≤ (g : ℤ) := by
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have hDz : (Nat.card (Dart n) : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    rw [hD, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have h3z : 3 * (faces n σ : ℤ) ≤ (Nat.card (Dart n) : ℤ) := by exact_mod_cast h3
  have key : (n : ℤ) ^ 2 - 9 * n + 14 ≤ 12 * g := by nlinarith
  rw [Int.ceil_le, div_le_iff₀ (by norm_num)]
  have : (n : ℚ) ^ 2 - 9 * n + 14 ≤ 12 * g := by exact_mod_cast key
  push_cast
  linarith

lemma exists_isRot (hn : 8 ≤ n) : ∃ σ : Fin n → Perm (Fin n), IsRot n σ := by
  classical
  have : ∀ v : Fin n, ∃ τ : Perm (Fin n),
      τ.IsCycle ∧ τ.support = Finset.univ.filter (fun u => adj n v u) := by
    intro v
    set s := Finset.univ.filter (fun u => adj n v u) with hs
    have hcard : 2 ≤ s.card := by
      have : 1 < s.card := by
        rw [Finset.one_lt_card]
        have far : ∀ w : Fin n, v.val + 2 ≤ w.val ∨ w.val + 2 ≤ v.val → w ∈ s := by
          intro w hw
          rw [hs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, by omega, by omega⟩
          intro e; subst e; omega
        have hv := v.isLt
        by_cases hlo : v.val < 4
        · refine ⟨⟨6, by omega⟩, far _ (Or.inl (by simp; omega)),
            ⟨7, by omega⟩, far _ (Or.inl (by simp; omega)), by simp [Fin.ext_iff]⟩
        · refine ⟨⟨0, by omega⟩, far _ (Or.inr (by simp; omega)),
            ⟨1, by omega⟩, far _ (Or.inr (by simp; omega)), by simp [Fin.ext_iff]⟩
      omega
    have hlen : 2 ≤ s.toList.length := by rw [Finset.length_toList]; exact hcard
    refine ⟨s.toList.formPerm, List.isCycle_formPerm s.nodup_toList hlen, ?_⟩
    rw [List.support_formPerm_of_nodup _ s.nodup_toList, Finset.toList_toFinset]
    intro x e
    rw [e] at hlen
    simp at hlen
  choose τ hτ using this
  exact ⟨τ, hτ⟩

/-- The set whose infimum defines `genus` is nonempty. -/
lemma genus_set_nonempty (hn : 8 ≤ n) :
    {g : ℕ | ∃ σ : Fin n → Perm (Fin n), IsRot n σ ∧
      2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)}.Nonempty := by
  obtain ⟨σ, h⟩ := exists_isRot hn
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  refine ⟨(k + 2 - (n + faces n σ)) / 2, σ, h, ?_⟩
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [hk]
  omega

/-- Euler lower bound. -/
lemma genus_lower_bound (n : ℕ) (hn : 8 ≤ n) :
    ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ ≤ (OMA.S_oeis_a393289.genus n : ℤ) := by
  obtain ⟨σ, h, e⟩ := Nat.sInf_mem (genus_set_nonempty hn)
  exact bound_of_rotation σ hn h _ e

end OMA.R_oeis_a393289_R1
end

section

-- Step H1 of oeis-a393289.R1: the genus of the complement of the path on 10 vertices is 3, and the upper bound
-- for the orders congruent to 0 or 9 modulo 12.
-- Credit: @L-sky
-- n = 10: the upper bound is an explicit rotation system with 22 faces; for the lower bound, genus 2 would need a
-- triangulation, and an exhaustive search checked by the kernel shows there is none.
-- n = 12 s: a current graph with two circuits gives a triangulation of K_n - C_n and one handle adds the missing
-- edge of the path complement (figures of T. Sun, arXiv:1911.05214; n = 12 is an explicit rotation system).
-- n = 12 s + 9: one circuit (Gross and Alpert 1973); n = 9 is an explicit rotation system.

-- ===== n = 10

-- Step H1 of oeis-a393289.R1: the genus of the complement of the path on 10 vertices is 3.
-- Credit: @L-sky
-- The upper bound is an explicit rotation system with 22 faces. For the lower bound, genus 2 would
-- need a triangulation, and an exhaustive search checked by the kernel shows there is none.

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

def adjb {n : ℕ} (i j : Fin n) : Bool := decide (i.val + 1 < j.val) || decide (j.val + 1 < i.val)

lemma adj_iff {n : ℕ} (i j : Fin n) : adj n i j ↔ adjb i j = true := by
  unfold adj adjb
  simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff]
  omega

/-! ## Upper bounds from explicit rotation systems -/

lemma upper_of_certificate {n : ℕ} (hn : 8 ≤ n) (rot : Fin n → List (Fin n))
    (hnd : ∀ v, (rot v).Nodup) (hlen : ∀ v, 2 ≤ (rot v).length)
    (hmem : ∀ v u, u ∈ rot v ↔ adjb v u = true)
    (F : ℕ) (lab : Fin n → Fin n → Fin F)
    (hinv : ∀ u v, adjb u v = true → lab v ((rot v).formPerm u) = lab u v)
    (hsurj : ∀ i, ∃ u v, adjb u v = true ∧ lab u v = i)
    (g0 : ℕ) (e : 2 * (n : ℤ) - (((n - 1) * (n - 2) : ℕ) : ℤ) + 2 * (F : ℤ) = 4 - 4 * (g0 : ℤ)) :
    genus n ≤ g0 := by
  classical
  let σ : Fin n → Perm (Fin n) := fun v => (rot v).formPerm
  have h : IsRot n σ := by
    intro v
    refine ⟨List.isCycle_formPerm (hnd v) (hlen v), ?_⟩
    change (rot v).formPerm.support = _
    rw [List.support_formPerm_of_nodup _ (hnd v)]
    · ext u
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [adj_iff, hmem]
    · intro x ex
      have := hlen v
      rw [ex] at this
      simp at this
  have hF : F ≤ faces n σ := by
    let f : Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)) → Fin F :=
      Quot.lift (fun p => lab p.1.1 p.1.2) (fun p q hpq => by
        rw [hpq]
        exact (hinv _ _ ((adj_iff _ _).1 p.2)).symm)
    have hf : Function.Surjective f := by
      intro i
      obtain ⟨u, v, huv, hl⟩ := hsurj i
      exact ⟨Quot.mk _ ⟨(u, v), (adj_iff _ _).2 huv⟩, hl⟩
    have := Nat.card_le_card_of_surjective f hf
    simpa [faces] using this
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [← hD, hk] at e
  have hmemg : genus n ≤ (k + 2 - (n + faces n σ)) / 2 := by
    refine Nat.sInf_le ⟨σ, h, ?_⟩
    rw [hk]
    omega
  omega

/-! ## No triangular rotation system for n = 10 -/

/-- Bit `100 v + 10 a + b` of the state records the decision σ_v a = b. -/
def bit (s : ℕ) (v a b : Fin 10) : Bool := s.testBit (100 * v.val + 10 * a.val + b.val)

def nxt (s : ℕ) (v a : Fin 10) : Option (Fin 10) := (List.finRange 10).find? (fun b => bit s v a b)

def closes (s : ℕ) (v a : Fin 10) : ℕ → Fin 10 → Bool
  | 0, x => decide (x = a)
  | k + 1, x => decide (x = a) ||
      match nxt s v x with
      | some y => closes s v a k y
      | none => false

def deg (v : Fin 10) : ℕ := if v.val = 0 ∨ v.val = 9 then 8 else 7

def clash (s : ℕ) (v a b : Fin 10) : Bool :=
  (List.finRange 10).any (fun c => (bit s v a c && decide (c ≠ b)) || (bit s v c b && decide (c ≠ a)))
    || closes s v a (deg v - 2) b

def add (s : ℕ) (v a b : Fin 10) : Option ℕ :=
  if clash s v a b then none else some (s ||| 2 ^ (100 * v.val + 10 * a.val + b.val))

def search : List (Fin 10 × Fin 10) → ℕ → Bool
  | [], _ => true
  | (u, v) :: r, s =>
    if (nxt s v u).isSome || !(adjb u v) then search r s
    else (List.finRange 10).any (fun w => adjb w u && adjb v w &&
      match ((add s v u w).bind (fun s => add s w v u)).bind (fun s => add s u w v) with
      | some t => search r t
      | none => false)

def Agrees (σ : Fin 10 → Perm (Fin 10)) (s : ℕ) : Prop := ∀ v a b, bit s v a b = true → σ v a = b

variable {σ : Fin 10 → Perm (Fin 10)}

lemma nxt_sound {s : ℕ} (hs : Agrees σ s) {v a b : Fin 10} (h : nxt s v a = some b) : σ v a = b :=
  hs v a b (List.find?_some (p := fun b => bit s v a b) h)

lemma closes_sound {s : ℕ} (hs : Agrees σ s) (v a : Fin 10) :
    ∀ k x, closes s v a k x = true → ∃ j ≤ k, (σ v ^ j) x = a := by
  intro k
  induction k with
  | zero =>
    intro x h
    exact ⟨0, le_rfl, by simpa [closes] using h⟩
  | succ k ih =>
    intro x h
    simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · cases hn : nxt s v x with
      | none => simp [hn] at h
      | some y =>
        simp only [hn] at h
        obtain ⟨j, hj, e⟩ := ih y h
        refine ⟨j + 1, by omega, ?_⟩
        rw [pow_succ, Perm.mul_apply, nxt_sound hs hn, e]

lemma card_adjb :
    ∀ v : Fin 10, (Finset.univ.filter (fun u => adjb v u = true)).card = deg v := by
  decide +kernel

lemma card_support (h : IsRot 10 σ) (v : Fin 10) : (σ v).support.card = deg v := by
  classical
  have : (σ v).support = Finset.univ.filter (fun u => adjb v u = true) := by
    rw [(h v).2]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact adj_iff _ _
  rw [this]
  convert card_adjb v

lemma add_sound (h : IsRot 10 σ) {s : ℕ} (hs : Agrees σ s) {v a b : Fin 10}
    (ha : adj 10 v a) (e : σ v a = b) : ∃ t, add s v a b = some t ∧ Agrees σ t := by
  have hc : clash s v a b = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [clash, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨c, -, hc⟩ | hc
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 ((hs _ _ _ h1).symm.trans e)
      · exact h2 ((σ v).injective ((hs _ _ _ h1).trans e.symm))
    · obtain ⟨j, hj, ej⟩ := closes_sound hs v a _ _ hc
      have hsupp : a ∈ (σ v).support := by
        rw [(h v).2]
        simpa using ha
      have hpow : (σ v ^ (j + 1)) a = a := by
        rw [pow_succ, Perm.mul_apply, e, ej]
      have h1 : σ v ^ (j + 1) = 1 :=
        (h v).1.pow_eq_one_iff.2 ⟨a, mem_support.1 hsupp, hpow⟩
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [(h v).1.orderOf, card_support h] at h2
      have h3 := Nat.le_of_dvd (by omega) h2
      have h4 : 7 ≤ deg v := by unfold deg; split <;> omega
      omega
  refine ⟨s ||| 2 ^ (100 * v.val + 10 * a.val + b.val), by simp [add, hc], ?_⟩
  intro v' a' b' hb
  simp only [bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · exact hs _ _ _ hb
  · have hv := v.isLt
    have ha' := a.isLt
    have hb1 := b.isLt
    have hv' := v'.isLt
    have ha'' := a'.isLt
    have hb' := b'.isLt
    have e1 : v' = v := Fin.ext (by omega)
    have e2 : a' = a := Fin.ext (by omega)
    have e3 : b' = b := Fin.ext (by omega)
    rw [e1, e2, e3]
    exact e

lemma search_sound (h : IsRot 10 σ)
    (tri : ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) :
    ∀ l s, Agrees σ s → search l s = true := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p r ih =>
    obtain ⟨u, v⟩ := p
    intro s hs
    rw [search]
    split
    · exact ih s hs
    · rename_i hc
      have huv : adj 10 u v := by
        rw [adj_iff]
        simp at hc
        exact hc.2
      have hvu := adj_symm huv
      have hvw := adj_apply σ h hvu
      obtain ⟨t1, t2⟩ := tri u v huv
      have hwu : adj 10 (σ v u) u := by
        have := adj_apply σ h (adj_symm hvw)
        rwa [t1] at this
      rw [List.any_eq_true]
      refine ⟨σ v u, List.mem_finRange _, ?_⟩
      obtain ⟨s1, a1, g1⟩ := add_sound h hs hvu rfl
      obtain ⟨s2, a2, g2⟩ := add_sound h g1 (adj_symm hvw) t1
      obtain ⟨s3, a3, g3⟩ := add_sound h g2 (adj_symm hwu) t2
      simp only [a1, Option.bind_some, a2, a3, Bool.and_eq_true]
      exact ⟨⟨(adj_iff _ _).1 hwu, (adj_iff _ _).1 hvw⟩, ih s3 g3⟩

def order : List (Fin 10 × Fin 10) :=
  [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (8, 6), (9, 6), (0, 4), (1, 4), (2, 4), (6, 4), (7, 4), (8, 4), (9, 4), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (0, 5), (1, 5), (2, 5), (3, 5), (7, 5), (8, 5), (9, 5), (0, 3), (1, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (9, 7), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (0, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2)]

theorem search_fails : search order 0 = false := by decide +kernel

lemma no_triangulation (h : IsRot 10 σ)
    (tri : ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) : False := by
  have := search_sound h tri order 0 (fun v a b hb => by simp [bit] at hb)
  rw [search_fails] at this
  exact Bool.false_ne_true this

/-- If the faces fill the darts exactly three at a time, every face is a triangle. -/
lemma triangular_of_card (h : IsRot 10 σ) (hc : 3 * faces 10 σ = Nat.card (Dart 10)) :
    ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v := by
  classical
  have : Fintype (Dart 10) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_face σ h
  have hrel : ∀ p q : Dart 10, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = f p := fun p q => by
    rw [Subtype.ext_iff, hf]
  let r : Dart 10 → Dart 10 → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  let g : Quot r × Fin 3 → Dart 10 := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot r) (i : ℕ), Quot.mk r ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f r hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    have hcd : c = d := by
      rw [← key c i.val, ← key d j.val]
      exact congrArg _ e
    subst hcd
    have : i = j := by
      have a := face_ne σ h f hf c.out
      have b := face_face_ne σ h f hf c.out
      have a' := face_ne σ h f hf (f c.out)
      revert e
      fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
        first
          | exact a e | exact a e.symm | exact b e | exact b e.symm
          | exact a' e | exact a' e.symm
    rw [this]
  have hbij : Function.Bijective g := by
    refine (Nat.bijective_iff_injective_and_card g).2 ⟨hg, ?_⟩
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, ← hc, mul_comm]
    rfl
  have cube : ∀ c : Quot r, (f ^ 3) c.out = c.out := by
    intro c
    obtain ⟨⟨d, i⟩, e⟩ := hbij.2 ((f ^ 3) c.out)
    have hcd : d = c := by
      rw [← key d i.val, ← key c 3]
      exact congrArg _ e
    subst hcd
    have a := face_ne σ h f hf d.out
    have a' := face_ne σ h f hf (f d.out)
    fin_cases i
    · simpa [g] using e.symm
    · have : f d.out = f (f (f d.out)) := by simpa [g, pow_succ, Perm.mul_apply] using e
      exact absurd (f.injective this).symm (face_face_ne σ h f hf d.out)
    · have : f (f d.out) = f (f (f d.out)) := by simpa [g, pow_succ, Perm.mul_apply] using e
      exact absurd (f.injective (f.injective this)).symm a
  have all : ∀ q, f (f (f q)) = q := by
    intro q
    obtain ⟨⟨c, i⟩, e⟩ := hbij.2 q
    have h3 : ∀ x, (f ^ 3) x = f (f (f x)) := fun x => by simp [pow_succ, Perm.mul_apply]
    rw [← h3, ← e]
    change (f ^ 3) ((f ^ i.val) c.out) = (f ^ i.val) c.out
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, cube]
  intro u v huv
  have e := congrArg Subtype.val (all ⟨(u, v), huv⟩)
  rw [hf, hf, hf] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only at e1 e2
  rw [e1] at e2
  exact ⟨e1, e2⟩

def rot10 : Fin 10 → List (Fin 10) :=
  ![[2, 5, 8, 3, 7, 9, 4, 6],
   [3, 6, 5, 9, 7, 4, 8],
   [5, 0, 6, 8, 4, 9, 7],
   [9, 5, 7, 0, 1, 8, 6],
   [6, 0, 2, 8, 1, 7, 9],
   [9, 1, 8, 0, 2, 7, 3],
   [3, 8, 1, 2, 0, 4, 9],
   [4, 1, 9, 0, 3, 5, 2],
   [3, 1, 4, 2, 0, 5, 6],
   [4, 2, 0, 7, 1, 5, 3, 6]]

def lab10 : Fin 10 → Fin 10 → Fin 22 :=
  ![![0, 0, 0, 3, 6, 1, 7, 4, 2, 5],
   ![0, 0, 0, 8, 12, 9, 3, 11, 13, 10],
   ![1, 0, 0, 0, 15, 14, 0, 16, 3, 6],
   ![4, 3, 0, 0, 0, 18, 20, 19, 8, 17],
   ![7, 13, 6, 0, 0, 0, 21, 12, 15, 16],
   ![2, 10, 1, 19, 0, 0, 0, 14, 9, 18],
   ![0, 9, 3, 17, 7, 0, 0, 0, 20, 21],
   ![5, 12, 14, 4, 16, 19, 0, 0, 0, 11],
   ![3, 8, 15, 20, 13, 2, 9, 0, 0, 0],
   ![6, 11, 16, 18, 21, 10, 17, 5, 0, 0]]

theorem upper10 : genus 10 ≤ 3 := by
  refine upper_of_certificate (n := 10) (by norm_num) rot10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 22 lab10 (by decide +kernel) (by decide +kernel) 3 (by norm_num)

theorem genus_ten : genus 10 = 3 := by
  have hup := upper10
  have hge : 3 ≤ genus 10 := by
    by_contra hlt
    obtain ⟨σ, h, e⟩ := Nat.sInf_mem (genus_set_nonempty (n := 10) (by norm_num))
    change 2 * ((10 : ℕ) : ℤ) - (Nat.card (Dart 10) : ℤ) + 2 * (faces 10 σ : ℤ)
      = 4 - 4 * (genus 10 : ℤ) at e
    have hD : Nat.card (Dart 10) = 72 := card_dart (n := 10) (by norm_num)
    have h3 := three_mul_faces_le σ h
    rw [hD] at e h3
    exact no_triangulation h (triangular_of_card h (by omega))
  change genus 10 = 3
  omega

end A393289

-- ===== Faces

/-!
# Darts and faces of a rotation system of any graph on `Fin n`
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

variable {n : ℕ}

/-- Darts of a graph on `Fin n`. -/
abbrev Darts (E : Fin n → Fin n → Prop) := {p : Fin n × Fin n // E p.1 p.2}

/-- The face-tracing relation of the rotation system `σ`. -/
def frel (E : Fin n → Fin n → Prop) (σ : Fin n → Perm (Fin n)) (p q : Darts E) : Prop :=
  q.1 = (p.1.2, σ p.1.2 p.1.1)

/-- A rotation system of the graph `E`. -/
structure RotOn (E : Fin n → Fin n → Prop) (σ : Fin n → Perm (Fin n)) : Prop where
  symm : ∀ u v, E u v → E v u
  loopless : ∀ v, ¬ E v v
  cycle : ∀ v, (σ v).IsCycle
  mem : ∀ v u, u ∈ (σ v).support ↔ E v u

/-- The face permutation. -/
noncomputable def facePerm {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ) :
    Perm (Darts E) :=
  Equiv.ofBijective
    (fun p => ⟨(p.1.2, σ p.1.2 p.1.1),
      (h.mem _ _).1 (apply_mem_support.2 ((h.mem _ _).2 (h.symm _ _ p.2)))⟩) (by
    apply Finite.injective_iff_bijective.1
    intro p q hpq
    have h' : (p.1.2, σ p.1.2 p.1.1) = (q.1.2, σ q.1.2 q.1.1) := Subtype.ext_iff.1 hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    rw [← h1] at h2
    exact Subtype.ext (Prod.ext ((σ p.1.2).injective h2) h1))

lemma facePerm_val {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ)
    (p : Darts E) : (facePerm h p).1 = (p.1.2, σ p.1.2 p.1.1) := rfl

lemma frel_iff {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ)
    (p q : Darts E) : frel E σ p q ↔ q = facePerm h p := by
  rw [Subtype.ext_iff, facePerm_val]
  rfl

/-- Delete the edge `{a, b}`. -/
def del (E : Fin n → Fin n → Prop) (a b : Fin n) (u v : Fin n) : Prop :=
  E u v ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a)

lemma card_darts_del {E : Fin n → Fin n → Prop} (a b : Fin n) (hab : E a b) (hba : E b a)
    (ne : a ≠ b) : Nat.card (Darts E) = Nat.card (Darts (del E a b)) + 2 := by
  have n1 : ¬ del E a b a b := fun h => h.2.1 ⟨rfl, rfl⟩
  have n2 : ¬ del E a b b a := fun h => h.2.2 ⟨rfl, rfl⟩
  let e : Darts (del E a b) ⊕ Fin 2 → Darts E :=
    Sum.elim (fun p => ⟨p.1, p.2.1⟩) ![⟨(a, b), hab⟩, ⟨(b, a), hba⟩]
  have he : Function.Bijective e := by
    constructor
    · rintro (p | i) (q | j) h
      · have := Subtype.ext_iff.1 h
        exact congrArg Sum.inl (Subtype.ext this)
      · have h' := Subtype.ext_iff.1 h
        exfalso
        have hp := p.2
        fin_cases j
        · change p.1 = (a, b) at h'
          rw [h'] at hp; exact n1 hp
        · change p.1 = (b, a) at h'
          rw [h'] at hp; exact n2 hp
      · have h' := Subtype.ext_iff.1 h
        exfalso
        have hq := q.2
        fin_cases i
        · change (a, b) = q.1 at h'
          rw [← h'] at hq; exact n1 hq
        · change (b, a) = q.1 at h'
          rw [← h'] at hq; exact n2 hq
      · have h' := Subtype.ext_iff.1 h
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (Prod.mk.inj h').1 ne
        · exact absurd (Prod.mk.inj h').1 ne.symm
        · rfl
    · rintro ⟨⟨v, u⟩, h⟩
      by_cases h1 : v = a ∧ u = b
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨Sum.inr 0, rfl⟩
      by_cases h2 : v = b ∧ u = a
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨Sum.inr 1, rfl⟩
      exact ⟨Sum.inl ⟨(v, u), h, h1, h2⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective e he, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 2),
    Fintype.card_fin]

/-- A triangulated rotation system has exactly `|darts| / 3` faces. -/
lemma three_mul_faces_of_triangular {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)}
    (h : RotOn E σ) (tri : ∀ u v, E u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) :
    3 * Nat.card (Quot (frel E σ)) = Nat.card (Darts E) := by
  have : Fintype (Darts E) := Fintype.ofFinite _
  set f := facePerm h with hf
  have hrel := frel_iff h
  have f3 : ∀ p, f (f (f p)) = p := by
    intro p
    obtain ⟨t1, t2⟩ := tri _ _ p.2
    apply Subtype.ext
    rw [hf, facePerm_val, facePerm_val, facePerm_val, t1]
    exact Prod.ext rfl t2
  have h1 : f ^ 3 = 1 := by
    ext1 p
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply, f3]
  have fne : ∀ p, f p ≠ p := by
    intro p e
    have := congrArg (fun d : Darts E => d.1.1) e
    simp only [hf, facePerm_val] at this
    exact h.loopless p.1.1 (by have := p.2; rwa [‹p.1.2 = p.1.1›] at this)
  have ffne : ∀ p, f (f p) ≠ p := by
    intro p e
    have := congrArg (fun d : Darts E => d.1.1) e
    simp only [hf, facePerm_val] at this
    exact mem_support.1 ((h.mem _ _).2 (h.symm _ _ p.2)) this
  let g : Quot (frel E σ) × Fin 3 → Darts E := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot (frel E σ)) (i : ℕ), Quot.mk _ ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f _ hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ e
      have hcd : c = d := by
        rw [← key c i.val, ← key d j.val]
        exact congrArg _ e
      subst hcd
      have : i = j := by
        have a1 := fne c.out
        have a2 := ffne c.out
        have a3 := fne (f c.out)
        revert e
        fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
          first
            | exact a1 e | exact a1 e.symm | exact a2 e | exact a2 e.symm
            | exact a3 e | exact a3 e.symm
      rw [this]
    · intro q
      have hq : f.SameCycle (Quot.mk (frel E σ) q).out q :=
        (quot_mk_eq_iff f _ hrel _ _).1 (Quot.out_eq _)
      obtain ⟨k, hk⟩ := hq.exists_nat_pow_eq
      refine ⟨(Quot.mk _ q, ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
      change (f ^ (k % 3)) _ = q
      rw [← pow_eq_pow_mod k h1]
      exact hk
  have := Nat.card_eq_of_bijective g hg
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, mul_comm] at this

/-- The lower bound, in the form used by every construction. -/
lemma le_genus (hn : 8 ≤ n) (g t : ℕ) (ht : t ≤ 5)
    (hg : 12 * (g : ℤ) = (n : ℤ) ^ 2 - 9 * n + 14 + 2 * t) : g ≤ genus n := by
  have l := genus_lower_bound n hn
  have c : ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ = (g : ℤ) := by
    rw [Int.ceil_eq_iff]
    have e : 12 * (g : ℚ) = (n : ℚ) ^ 2 - 9 * n + 14 + 2 * t := by exact_mod_cast hg
    have t5 : (t : ℚ) ≤ 5 := by exact_mod_cast ht
    have t0 : (0 : ℚ) ≤ t := Nat.cast_nonneg t
    constructor
    · push_cast; rw [lt_div_iff₀ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
  rw [c] at l
  exact_mod_cast l

end A393289

-- ===== Handle

/-!
# The handle step and the circulant reduction

* `exact_of_cycle_triangulation`: a triangular rotation system of `K_n - C_n` gives
  `genus n = g0 + 1`, where `12 g0 = n² - 9n + 12`.
* `exact_of_orders`: so do `k` cyclic orders of the differences, `k ∣ n`, satisfying a local
  triangle condition.
* `exact_of_current_graph`: so does a current graph with `k` circuits.
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

variable {n : ℕ}

/-- Enough faces give an upper bound on the genus. -/
lemma upper_of_faces (hn : 8 ≤ n) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) (F g0 : ℕ)
    (hF : F ≤ faces n σ)
    (e : 2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (F : ℤ) = 4 - 4 * (g0 : ℤ)) :
    genus n ≤ g0 := by
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [hk] at e
  have hmemg : genus n ≤ (k + 2 - (n + faces n σ)) / 2 := by
    refine Nat.sInf_le ⟨σ, h, ?_⟩
    rw [hk]
    omega
  omega

/-! ## Inserting a new element into a cycle -/

lemma isCycle_insert {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (hf : f.IsCycle)
    {a x : α} (ha : a ∈ f.support) (hx : x ∉ f.support) :
    (f * swap a x).IsCycle ∧ (f * swap a x).support = insert x f.support := by
  have hfx : f x = x := notMem_support.1 hx
  have hax : a ≠ x := fun e => hx (e ▸ ha)
  have hgx : (f * swap a x) x = f a := by rw [Perm.mul_apply, swap_apply_right]
  have hga : (f * swap a x) a = x := by rw [Perm.mul_apply, swap_apply_left, hfx]
  have hgo : ∀ z, z ≠ a → z ≠ x → (f * swap a x) z = f z := fun z h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hfa : f a ∈ f.support := apply_mem_support.2 ha
  have hfax : f a ≠ x := fun e => hx (e ▸ hfa)
  have orbit : ∀ k : ℕ, (f * swap a x).SameCycle x ((f ^ k) (f a)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Perm.one_apply, ← hgx]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      set z := (f ^ k) (f a) with hz
      have hzs : z ∈ f.support := by rw [hz]; exact pow_apply_mem_support.2 hfa
      have hzx : z ≠ x := fun e => hx (e ▸ hzs)
      by_cases hza : z = a
      · rw [hza, ← hgx]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · rw [← hgo z hza hzx]
        exact sameCycle_apply_right.2 ih
  have all : ∀ z ∈ f.support, (f * swap a x).SameCycle x z := by
    intro z hz
    obtain ⟨k, hk⟩ := (hf.sameCycle (mem_support.1 hfa) (mem_support.1 hz)).exists_nat_pow_eq
    rw [← hk]
    exact orbit k
  have hsupp : (f * swap a x).support = insert x f.support := by
    ext z
    rw [mem_support, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hgx, hfax]
    by_cases hza : z = a
    · subst hza
      simp [hga, hax.symm, ha]
    rw [hgo z hza hzx, mem_support]
    simp [hzx]
  refine ⟨⟨x, ?_, fun z hz => ?_⟩, hsupp⟩
  · rw [hgx]; exact hfax
  · have : z ∈ insert x f.support := by rw [← hsupp]; exact mem_support.2 hz
    rcases Finset.mem_insert.1 this with rfl | h
    · exact SameCycle.refl _ _
    · exact all z h

/-! ## The handle step -/

/-- Adjacency in the complement of the Hamiltonian cycle 0, 1, …, n-1. -/
def adjc (n : ℕ) (u v : Fin n) : Prop :=
  adj n u v ∧ ¬ (u.val = 0 ∧ v.val = n - 1) ∧ ¬ (u.val = n - 1 ∧ v.val = 0)

lemma adjc_symm {u v : Fin n} (h : adjc n u v) : adjc n v u :=
  ⟨adj_symm h.1, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩

open Classical in
theorem exact_of_cycle_triangulation (hn : 8 ≤ n) (σ : Fin n → Perm (Fin n))
    (hc : ∀ v, (σ v).IsCycle)
    (hs : ∀ v u, u ∈ (σ v).support ↔ adjc n v u)
    (tri : ∀ u v, adjc n u v → σ (σ v u) v = u ∧ σ u (σ v u) = v)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  have : Fintype (Dart n) := Fintype.ofFinite _
  set z : Fin n := ⟨0, by omega⟩ with hz
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have hzl : z ≠ l := by simp [hz, hl, Fin.ext_iff]; omega
  have hadj : adj n z l := by
    refine ⟨hzl, ?_, ?_⟩ <;> simp [hz, hl] <;> omega
  have hnz : ¬ adjc n z l := fun h => h.2.1 ⟨rfl, rfl⟩
  have hnl : ¬ adjc n l z := fun h => hnz (adjc_symm h)
  obtain ⟨a, haz, -⟩ := hc z
  obtain ⟨b, hbl, -⟩ := hc l
  have ha : a ∈ (σ z).support := mem_support.2 haz
  have hb : b ∈ (σ l).support := mem_support.2 hbl
  have haz' : adjc n z a := (hs _ _).1 ha
  have hbl' : adjc n l b := (hs _ _).1 hb
  have hal : a ≠ l := fun e => hnz (e ▸ haz')
  have hbz : b ≠ z := fun e => hnl (e ▸ hbl')
  have hlz : l ∉ (σ z).support := fun h => hnz ((hs _ _).1 h)
  have hzl' : z ∉ (σ l).support := fun h => hnl ((hs _ _).1 h)
  set τ : Fin n → Perm (Fin n) :=
    Function.update (Function.update σ z (σ z * swap a l)) l (σ l * swap b z) with hτ
  have τz : τ z = σ z * swap a l := by
    rw [hτ, Function.update_of_ne hzl, Function.update_self]
  have τl : τ l = σ l * swap b z := by rw [hτ, Function.update_self]
  have τo : ∀ v, v ≠ z → v ≠ l → τ v = σ v := fun v h1 h2 => by
    rw [hτ, Function.update_of_ne h2, Function.update_of_ne h1]
  -- `τ` is a rotation system of the path complement
  have eqc : adjc n = del (adj n) z l := by
    funext u v
    simp [adjc, del, hz, hl, Fin.ext_iff]
  have adj_split : ∀ v u, adj n v u ↔ adjc n v u ∨ (v = z ∧ u = l) ∨ (v = l ∧ u = z) := by
    intro v u
    rw [eqc]
    unfold del
    constructor
    · intro e
      by_cases h1 : v = z ∧ u = l
      · exact .inr (.inl h1)
      by_cases h2 : v = l ∧ u = z
      · exact .inr (.inr h2)
      exact .inl ⟨e, h1, h2⟩
    · rintro (e | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact e.1
      · rw [e1, e2]; exact hadj
      · rw [e1, e2]; exact adj_symm hadj
  have hτrot : IsRot n τ := by
    intro v
    by_cases h1 : v = z
    · subst v
      obtain ⟨c, s⟩ := isCycle_insert (σ z) (hc z) ha hlz
      rw [τz]
      refine ⟨c, ?_⟩
      rw [s]
      ext u
      rw [Finset.mem_insert, Finset.mem_filter, hs, adj_split]
      simp [hzl, or_comm]
    by_cases h2 : v = l
    · subst v
      obtain ⟨c, s⟩ := isCycle_insert (σ l) (hc l) hb hzl'
      rw [τl]
      refine ⟨c, ?_⟩
      rw [s]
      ext u
      rw [Finset.mem_insert, Finset.mem_filter, hs, adj_split]
      simp [hzl.symm, or_comm]
    rw [τo v h1 h2]
    refine ⟨hc v, ?_⟩
    ext u
    rw [Finset.mem_filter, hs, adj_split]
    simp [h1, h2]
  -- old darts and old faces; `K_n - C_n` is `K_n - P_n` with one edge deleted
  have h : RotOn (adjc n) σ := ⟨fun _ _ => adjc_symm, fun _ e => e.1.1 rfl, hc, hs⟩
  set f := facePerm h with hf
  let D := Darts (adjc n)
  have : Fintype D := Fintype.ofFinite _
  let r : D → D → Prop := frel (adjc n) σ
  have hrel : ∀ p q : D, r p q ↔ q = f p := frel_iff h
  have fval : ∀ p : D, (f p).1 = (p.1.2, σ p.1.2 p.1.1) := fun _ => rfl
  have next_mem : ∀ p : D, adjc n p.1.2 (σ p.1.2 p.1.1) := fun p => (f p).2
  have hQ3 : 3 * Nat.card (Quot r) = Nat.card D := three_mul_faces_of_triangular h tri
  have hDcard : Nat.card (Dart n) = Nat.card D + 2 := by
    change _ = Nat.card (Darts (adjc n)) + 2
    rw [eqc]
    exact card_darts_del (E := adj n) z l hadj (adj_symm hadj) hzl
  -- the two faces that the handle joins
  let d1 : D := ⟨(a, z), adjc_symm haz'⟩
  let d2 : D := ⟨(b, l), adjc_symm hbl'⟩
  let T1 : Quot r := Quot.mk r d1
  let T2 : Quot r := Quot.mk r d2
  -- every new face maps to an old face, with `T2` merged into `T1`
  let m : Quot r → Quot r := fun c => if c = T2 then T1 else c
  let lab : Dart n → Quot r := fun p =>
    if h : adjc n p.1.1 p.1.2 then m (Quot.mk r ⟨p.1, h⟩) else T1
  have lab_old : ∀ (p : Dart n) (h : adjc n p.1.1 p.1.2), lab p = m (Quot.mk r ⟨p.1, h⟩) :=
    fun p h => dif_pos h
  have lab_new : ∀ p : Dart n, ¬ adjc n p.1.1 p.1.2 → lab p = T1 := fun p h => dif_neg h
  have m1 : m T1 = T1 := by
    unfold m
    split <;> rfl
  have m2 : m T2 = T1 := if_pos rfl
  have step : ∀ p : D, Quot.mk r p = Quot.mk r (f p) := fun p => Quot.sound ((hrel _ _).2 rfl)
  have inv : ∀ p q : Dart n, q.1 = (p.1.2, τ p.1.2 p.1.1) → lab q = lab p := by
    rintro ⟨⟨u, v⟩, hp⟩ ⟨q, hq⟩ e
    change q = (v, τ v u) at e
    subst e
    by_cases hpc : adjc n u v
    · have husupp : u ∈ (σ v).support := (hs _ _).2 (adjc_symm hpc)
      by_cases c1 : v = z ∧ u = a
      · obtain ⟨e1, e2⟩ := c1
        subst v u
        have t : τ z a = l := by rw [τz, Perm.mul_apply, swap_apply_left, notMem_support.1 hlz]
        rw [lab_new _ (by change ¬ adjc n z (τ z a); rw [t]; exact hnz), lab_old _ hpc]
        exact m1.symm
      by_cases c2 : v = l ∧ u = b
      · obtain ⟨e1, e2⟩ := c2
        subst v u
        have t : τ l b = z := by rw [τl, Perm.mul_apply, swap_apply_left, notMem_support.1 hzl']
        rw [lab_new _ (by change ¬ adjc n l (τ l b); rw [t]; exact hnl), lab_old _ hpc]
        exact m2.symm
      have t : τ v u = σ v u := by
        by_cases h1 : v = z
        · subst v
          have hua : u ≠ a := fun e => c1 ⟨rfl, e⟩
          have hul : u ≠ l := fun e => hlz (e ▸ husupp)
          rw [τz, Perm.mul_apply, swap_apply_of_ne_of_ne hua hul]
        by_cases h2 : v = l
        · subst v
          have hub : u ≠ b := fun e => c2 ⟨rfl, e⟩
          have huz : u ≠ z := fun e => hzl' (e ▸ husupp)
          rw [τl, Perm.mul_apply, swap_apply_of_ne_of_ne hub huz]
        rw [τo v h1 h2]
      have hq' : adjc n v (τ v u) := by rw [t]; exact next_mem ⟨(u, v), hpc⟩
      rw [lab_old _ hq', lab_old _ hpc]
      have : (⟨(v, τ v u), hq'⟩ : D) = f ⟨(u, v), hpc⟩ := by
        apply Subtype.ext
        rw [fval]
        exact Prod.ext rfl t
      exact congrArg m (this ▸ (step ⟨(u, v), hpc⟩).symm)
    · rcases (adj_split u v).1 hp with h' | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd h' hpc
      · subst u v
        have t : τ l z = σ l b := by rw [τl, Perm.mul_apply, swap_apply_right]
        have hq' : adjc n l (τ l z) := by rw [t]; exact (hs _ _).1 (apply_mem_support.2 hb)
        rw [lab_old _ hq', lab_new _ hpc]
        have : (⟨(l, τ l z), hq'⟩ : D) = f d2 := by
          apply Subtype.ext
          rw [fval]
          exact Prod.ext rfl t
        change m (Quot.mk r ⟨(l, τ l z), hq'⟩) = T1
        rw [this, ← step d2]
        exact m2
      · subst u v
        have t : τ z l = σ z a := by rw [τz, Perm.mul_apply, swap_apply_right]
        have hq' : adjc n z (τ z l) := by rw [t]; exact (hs _ _).1 (apply_mem_support.2 ha)
        rw [lab_old _ hq', lab_new _ hpc]
        have : (⟨(z, τ z l), hq'⟩ : D) = f d1 := by
          apply Subtype.ext
          rw [fval]
          exact Prod.ext rfl t
        change m (Quot.mk r ⟨(z, τ z l), hq'⟩) = T1
        rw [this, ← step d1]
        exact m1
  have hFnew : Nat.card (Quot r) ≤ faces n τ + 1 := by
    let L : Quot (fun p q : Dart n => q.1 = (p.1.2, τ p.1.2 p.1.1)) → Quot r :=
      Quot.lift lab (fun p q h => (inv p q h).symm)
    let g : Quot (fun p q : Dart n => q.1 = (p.1.2, τ p.1.2 p.1.1)) ⊕ Unit → Quot r :=
      Sum.elim L (fun _ => T2)
    have hg : Function.Surjective g := by
      intro c
      by_cases h : c = T2
      · exact ⟨Sum.inr (), h.symm⟩
      · induction c using Quot.ind with
        | mk p =>
          refine ⟨Sum.inl (Quot.mk _ ⟨p.1, p.2.1⟩), ?_⟩
          change lab ⟨p.1, p.2.1⟩ = Quot.mk r p
          rw [lab_old _ p.2]
          exact if_neg h
    have := Nat.card_le_card_of_surjective g hg
    rwa [Nat.card_sum, Nat.card_unique (α := Unit)] at this
  -- conclude
  have hDz : (Nat.card D : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
    have e : (Nat.card D : ℤ) + 2 = (((n - 1) * (n - 2) : ℕ) : ℤ) := by
      rw [← card_dart (n := n) (by omega), hDcard]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
    push_cast at e
    linear_combination e
  have hup : genus n ≤ g0 + 1 := by
    refine upper_of_faces hn τ hτrot (Nat.card (Quot r) - 1) (g0 + 1) (by omega) ?_
    have hpos : 1 ≤ Nat.card (Quot r) := Nat.card_pos_iff.2 ⟨⟨T1⟩, inferInstance⟩
    have hQ : 3 * (Nat.card (Quot r) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
      rw [← hDz]; exact_mod_cast hQ3
    have hDc : (Nat.card (Dart n) : ℤ) = (Nat.card D : ℤ) + 2 := by exact_mod_cast hDcard
    rw [Nat.cast_sub hpos, hDc, hDz]
    have h6 : 6 * (2 * (n : ℤ) - ((n : ℤ) * ((n : ℤ) - 3) + 2) + 2 * ((Nat.card (Quot r) : ℤ) - 1))
        = 6 * (4 - 4 * ((g0 : ℤ) + 1)) := by
      linear_combination 4 * hQ + 2 * hg
    push_cast
    omega
  have hlow : g0 + 1 ≤ genus n :=
    le_genus hn (g0 + 1) 5 le_rfl (by push_cast; linear_combination hg)
  omega

/-! ## Current graphs with `k` circuits -/

lemma ofNat_val_add {n k : ℕ} [NeZero n] [NeZero k] (hk : k ∣ n) (a b : ZMod n) :
    Fin.ofNat k (a + b).val = Fin.ofNat k a.val + Fin.ofNat k b.val := by
  apply Fin.ext
  rw [Fin.val_add]
  simp only [Fin.val_ofNat]
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hk, Nat.add_mod]

/-- One cyclic order `ρ r` of the differences for each residue `r` modulo `k`, satisfying the
triangle condition, gives a triangulation of `K_n - C_n` invariant under `Z_n`. -/
theorem exact_of_orders (n k : ℕ) [NeZero n] [NeZero k] (hn : 8 ≤ n) (hk : k ∣ n)
    (ρ : Fin k → Perm (ZMod n))
    (hc : ∀ r, (ρ r).IsCycle)
    (hsup : ∀ r d, d ∈ (ρ r).support ↔ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1)
    (tri : ∀ r, ∀ d ∈ (ρ r).support,
      ρ (r + Fin.ofNat k (ρ r d).val) (-(ρ r d)) = d - ρ r d ∧
      ρ (r + Fin.ofNat k d.val) (ρ r d - d) = -d)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  let c : ZMod n → Fin k := fun v => Fin.ofNat k v.val
  let σ : ZMod n → Perm (ZMod n) := fun v => Equiv.addLeft v * ρ (c v) * (Equiv.addLeft v)⁻¹
  have σap : ∀ v u, σ v u = v + ρ (c v) (u - v) := by
    intro v u
    have : (Equiv.addLeft v)⁻¹ u = u - v := by
      change (Equiv.addLeft v).symm u = u - v
      simp [Equiv.addLeft_symm, neg_add_eq_sub]
    simp only [σ, Perm.mul_apply, this, Equiv.coe_addLeft]
  have cadd : ∀ v x, c (v + x) = c v + c x := ofNat_val_add hk
  have msup : ∀ v u, u ∈ (σ v).support ↔ u - v ∈ (ρ (c v)).support := by
    intro v u
    rw [mem_support, mem_support, σap]
    constructor
    · intro h e
      apply h
      rw [e]; ring
    · intro h e
      apply h
      rw [eq_sub_iff_add_eq, add_comm]; exact e
  have scyc : ∀ v, (σ v).IsCycle := fun v => (hc (c v)).conj
  have stri : ∀ v u, u - v ∈ (ρ (c v)).support → σ (σ v u) v = u ∧ σ u (σ v u) = v := by
    intro v u h
    obtain ⟨t1, t2⟩ := tri _ _ h
    set d := u - v with hd
    set e := ρ (c v) d with he
    have hu : u = v + d := by rw [hd]; ring
    have hw : σ v u = v + e := by rw [σap, ← hd, ← he]
    rw [hw]
    constructor
    · rw [σap, cadd, show v - (v + e) = -e by ring, t1, hu]; ring
    · rw [σap, show v + e - u = e - d by rw [hu]; ring, show c u = c v + c d by rw [hu, cadd],
        t2, hu]; ring
  -- `Z_n` is `Fin n`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have one_val : (1 : Fin (m + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have good : ∀ v u : Fin (m + 1), (u - v ≠ 0 ∧ u - v ≠ 1 ∧ u - v ≠ -1) ↔ adjc (m + 1) v u := by
    intro v u
    have hu := u.isLt
    have hv := v.isLt
    have sv : (u - v).val = if v.val ≤ u.val then u.val - v.val else (m + 1) + u.val - v.val := by
      rw [Fin.val_sub]
      split
      · rw [show m + 1 - v.val + u.val = (u.val - v.val) + (m + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have hm : (-1 : Fin (m + 1)).val = m := by
      rw [Fin.val_neg', one_val, Nat.mod_eq_of_lt (by omega)]; omega
    unfold adjc adj
    simp only [Ne, Fin.ext_iff, Fin.val_zero, one_val, hm, sv]
    split <;> omega
  have key : ∀ v u : ZMod (m + 1), u - v ∈ (ρ (c v)).support ↔ adjc (m + 1) v u :=
    fun v u => (hsup _ _).trans (good v u)
  exact exact_of_cycle_triangulation (n := m + 1) hn σ scyc
    (fun v u => (msup v u).trans (key v u))
    (fun u v h => stri v u ((key v u).2 (adjc_symm h)))
    g0 hg

/-- A current graph with `k` circuits: darts `X`; `opp` crosses the edge (fixed points are pendant
edges of order two), `rot` turns at a vertex of degree three, `col` names the circuit. -/
theorem exact_of_current_graph (n k : ℕ) [NeZero n] [NeZero k] (hn : 8 ≤ n) (hk : k ∣ n)
    {X : Type} [Fintype X] [DecidableEq X] (opp rot : Perm X) (cur : X → ZMod n) (col : X → Fin k)
    (opp2 : ∀ x, opp (opp x) = x) (rot3 : ∀ x, rot (rot (rot x)) = x)
    (cur_opp : ∀ x, cur (opp x) = -cur x)
    (kirchhoff : ∀ x, cur x + cur (rot x) + cur (rot (rot x)) = 0)
    (col_next : ∀ x, col (rot (opp x)) = col x)
    (col_opp : ∀ x, col (opp x) = col x + Fin.ofNat k (cur x).val)
    (surj : ∀ r, ∀ d : ZMod n, d ≠ 0 → d ≠ 1 → d ≠ -1 → ∃ x, col x = r ∧ cur x = d)
    (card : Fintype.card X = k * (n - 3))
    (conn : ∀ x y, col x = col y → SameCycle (opp.trans rot : Perm X) x y)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  classical
  set π : Perm X := opp.trans rot with hπ
  have πap : ∀ x, π x = rot (opp x) := fun _ => rfl
  set S : Finset (ZMod n) := Finset.univ \ {0, 1, -1} with hS
  have memS : ∀ d : ZMod n, d ∈ S ↔ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1 := by
    intro d; simp [hS]
  have cardS : S.card = n - 3 := by
    have ne : ∀ w : ℤ, w ≠ 0 → -(n : ℤ) < w → w < n → (w : ZMod n) ≠ 0 := fun w w0 l u e =>
      w0 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
        (abs_lt.2 ⟨l, u⟩))
    have a : (0 : ZMod n) ≠ 1 := fun e =>
      ne 1 (by omega) (by omega) (by omega) (by rw [Int.cast_one, ← e])
    have b : (0 : ZMod n) ≠ -1 := fun e =>
      ne (-1) (by omega) (by omega) (by omega) (by rw [Int.cast_neg, Int.cast_one, ← e])
    have c : (1 : ZMod n) ≠ -1 := fun e =>
      ne 2 (by omega) (by omega) (by omega)
        (by rw [Int.cast_ofNat, ← one_add_one_eq_two]; nth_rewrite 2 [e]; exact add_neg_cancel 1)
    have c3 : ({0, 1, -1} : Finset (ZMod n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair c]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨a, b⟩
    rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card n, c3]
  -- each circuit carries every difference exactly once
  set F : Fin k → Finset X := fun r => Finset.univ.filter (col · = r) with hF
  have memF : ∀ r x, x ∈ F r ↔ col x = r := by intro r x; simp [hF]
  have sub : ∀ r, S ⊆ (F r).image cur := by
    intro r d hd
    rw [memS] at hd
    obtain ⟨x, c, e⟩ := surj r d hd.1 hd.2.1 hd.2.2
    exact Finset.mem_image.2 ⟨x, (memF r x).2 c, e⟩
  have ge : ∀ r, n - 3 ≤ (F r).card := fun r =>
    cardS ▸ (Finset.card_le_card (sub r)).trans Finset.card_image_le
  have size : ∀ r, (F r).card = n - 3 := by
    have total : ∑ _r : Fin k, (n - 3) = ∑ r, (F r).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← card,
        ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (col x))
    exact fun r => ((Finset.sum_eq_sum_iff_of_le fun r _ => ge r).1 total r (Finset.mem_univ r)).symm
  have img : ∀ r, (F r).image cur = S := fun r =>
    (Finset.eq_of_subset_of_card_le (sub r) (by
      rw [cardS, ← size r]; exact Finset.card_image_le)).symm
  have inj : ∀ r x y, col x = r → col y = r → cur x = cur y → x = y := by
    intro r x y cx cy e
    have : ((F r).image cur).card = (F r).card := by rw [img, cardS, size]
    exact Finset.card_image_iff.1 this ((memF r x).2 cx) ((memF r y).2 cy) e
  -- one cyclic order of the differences for each circuit
  have keep : ∀ r x, col x = r ↔ col (π x) = r := fun r x => by rw [πap, col_next]
  have build : ∀ r : Fin k, ∃ ρ : Perm (ZMod n), ρ.IsCycle ∧ (∀ d, d ∈ ρ.support ↔ d ∈ S) ∧
      ∀ x, col x = r → ρ (cur x) = cur (π x) := by
    intro r
    set πr : Perm {x // col x = r} := π.subtypePerm (fun x => (keep r x).symm) with hπr
    let f : {x // col x = r} → ZMod n := fun x => cur x.1
    have finj : Function.Injective f := fun x y e => Subtype.ext (inj r _ _ x.2 y.2 e)
    let e : {x // col x = r} ≃ {d // d ∈ Set.range f} := Equiv.ofInjective f finj
    set ρ : Perm (ZMod n) := πr.extendDomain e with hρ
    have app : ∀ x : {x // col x = r}, ρ (f x) = f (πr x) := fun x =>
      extendDomain_apply_image πr e x
    have rng : ∀ d, d ∈ S ↔ d ∈ Set.range f := by
      intro d
      rw [← img r, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, (memF r x).1 hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨x.1, (memF r _).2 x.2, rfl⟩
    have same : ∀ x y : {x // col x = r}, πr.SameCycle x y := fun x y =>
      sameCycle_subtypePerm.2 (conn _ _ (x.2.trans y.2.symm))
    have moved : ∀ x, πr x ≠ x := by
      intro x h
      -- the circuit has more than one dart
      have : (F r).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        have p := (same x ⟨a, (memF r a).1 ha⟩).eq_of_left h
        have q := (same x ⟨b, (memF r b).1 hb⟩).eq_of_left h
        exact congrArg Subtype.val (p.symm.trans q)
      rw [size] at this
      omega
    have cyc : πr.IsCycle := by
      obtain ⟨x, hx⟩ : (F r).Nonempty := Finset.card_pos.1 (by rw [size]; omega)
      exact ⟨⟨x, (memF r x).1 hx⟩, moved _, fun y _ => same _ y⟩
    refine ⟨ρ, cyc.extendDomain e, fun d => ?_, fun x cx => app ⟨x, cx⟩⟩
    rw [mem_support, rng]
    constructor
    · intro h
      by_contra c
      exact h (extendDomain_apply_not_subtype πr e c)
    · rintro ⟨x, rfl⟩
      rw [app]
      exact fun c => moved x (finj c)
  choose ρ ρc ρs ρa using build
  have at_dart : ∀ z, ρ (col z) (cur z) = cur (π z) := fun z => ρa _ z rfl
  refine exact_of_orders n k hn hk ρ ρc (fun r d => (ρs r d).trans (memS d)) (fun r d hd => ?_) g0 hg
  rw [ρs, ← img r, Finset.mem_image] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  rw [memF] at hx
  rw [ρa r x hx]
  set y := opp x with hy
  have xy : x = opp y := by rw [hy, opp2]
  have px : π x = rot y := rfl
  have cx : cur x = -cur y := by rw [xy, cur_opp]
  have h := kirchhoff y
  have cr : col (rot y) = r := by rw [← px]; exact (keep r x).1 hx
  constructor
  · -- the dart leaving along the other end of the next edge
    have c1 : col (opp (π x)) = r + Fin.ofNat k (cur (π x)).val := by rw [col_opp, px, cr]
    rw [← c1, ← cur_opp, at_dart, πap (opp (π x)), opp2, px, cx]
    linear_combination h
  · have eq1 : cur (π x) - cur x = cur (opp (rot (rot y))) := by
      rw [cur_opp, px, cx]
      linear_combination h
    have c2 : col (opp (rot (rot y))) = r + Fin.ofNat k (cur x).val := by
      have a : rot (rot y) = π (opp (rot y)) := by rw [πap, opp2]
      have b : col (rot (rot y)) = col (opp (rot y)) := by
        rw [a]; exact (keep _ (opp (rot y))).1 rfl
      have sum : cur x = cur (rot y) + cur (rot (rot y)) := by rw [cx]; linear_combination -h
      rw [col_opp, b, col_opp, cr, sum, ofNat_val_add hk, add_assoc]
    rw [eq1, ← c2, at_dart, πap, opp2, rot3, cx, neg_neg]

end A393289

-- ===== Small

/-! GENERATED by search/gen_small.py. The case n = 12. -/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

/-- Sun's triangulation of `K_12 - C_12` (arXiv:1911.05214, appendix). -/
def tab12 : Fin 12 → List (Fin 12) :=
  ![[8, 5, 9, 4, 2, 6, 3, 7, 10],
    [5, 8, 4, 9, 3, 10, 6, 11, 7],
    [6, 0, 4, 11, 8, 10, 5, 7, 9],
    [7, 0, 6, 8, 11, 5, 10, 1, 9],
    [0, 9, 1, 8, 6, 10, 7, 11, 2],
    [9, 0, 8, 1, 7, 2, 10, 3, 11],
    [10, 4, 8, 3, 0, 2, 9, 11, 1],
    [11, 4, 10, 0, 3, 9, 2, 5, 1],
    [4, 1, 5, 0, 10, 2, 11, 3, 6],
    [1, 4, 0, 5, 11, 6, 2, 7, 3],
    [2, 8, 0, 7, 4, 6, 1, 3, 5],
    [3, 8, 2, 4, 7, 1, 6, 9, 5]]

instance : DecidableRel (adjc 12) := fun u v => by unfold adjc adj; infer_instance

theorem small12 : genus 12 = 5 := by
  have nd : ∀ v, (tab12 v).Nodup ∧ 2 ≤ (tab12 v).length := by decide +kernel
  have sp : ∀ v, (tab12 v).formPerm.support = (tab12 v).toFinset := fun v => by
    refine List.support_formPerm_of_nodup _ (nd v).1 (fun x e => ?_)
    have := (nd v).2
    rw [e] at this
    simp at this
  have mem : ∀ v u, u ∈ tab12 v ↔ adjc 12 v u := by decide +kernel
  have tri : ∀ u v, adjc 12 u v →
      (tab12 ((tab12 v).formPerm u)).formPerm v = u ∧
      (tab12 u).formPerm ((tab12 v).formPerm u) = v := by decide +kernel
  exact exact_of_cycle_triangulation (n := 12) (by norm_num) (fun v => (tab12 v).formPerm)
    (fun v => List.isCycle_formPerm (nd v).1 (nd v).2)
    (fun v u => by rw [sp, List.mem_toFinset]; exact mem v u) tri 4 (by norm_num)

end A393289

-- ===== Ladders

/-!
# Current graphs with ladders

A current graph with two circuits made of finitely many *fixed* darts and any number of *ladders*
of any lengths (including zero). The columns of a ladder are alike up to orientation: all vertices
of a column turn the same way, and neighbouring columns opposite ways. A family supplies the finite
data on the fixed darts and the currents; the walk through the ladders, the circuits and the local
conditions are handled here for every modulus.
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-! ## Parity in `Z_n` -/

/-- The parity of an element of `Z_n`, meaningful for even `n`. -/
def par {n : ℕ} (v : ZMod n) : Fin 2 := Fin.ofNat 2 v.val

lemma par_add' {n : ℕ} [NeZero n] (two : 2 ∣ n) (a b : ZMod n) : par (a + b) = par a + par b :=
  ofNat_val_add two a b

lemma par_zero' {n : ℕ} : par (0 : ZMod n) = 0 := by
  unfold par; rw [ZMod.val_zero]; rfl

lemma par_neg' {n : ℕ} [NeZero n] (two : 2 ∣ n) (a : ZMod n) : par (-a) = par a := by
  have h := par_add' two a (-a)
  rw [add_neg_cancel, par_zero'] at h
  exact (show ∀ x y : Fin 2, 0 = x + y → y = x by decide) _ _ h

namespace Lad

/-! ## Flips -/

/-- Whether the number of backward columns up to `j` is odd. -/
def flipF (c j : ℕ) : Bool := decide ((j + 1 + c) / 2 % 2 = 1)

/-- Whether the number of forward columns from `j` to the end `L` is odd. -/
def flipB (L c j : ℕ) : Bool := decide (((L + 1 - c) / 2 - (j + 1 - c) / 2) % 2 = 1)

/-- The row change of a whole ladder of length `L`, entered from the left. -/
def overF (c L : ℕ) : Bool := decide ((L + c) / 2 % 2 = 1)

/-- The same for a ladder entered from the right. -/
def overB (c L : ℕ) : Bool := decide ((L + 1 - c) / 2 % 2 = 1)

lemma flipF_zero (c : Fin 2) : flipF c.val 0 = decide (0 % 2 ≠ c.val) := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipF_succ (c : Fin 2) (j : ℕ) :
    flipF c.val (j + 1) = xor (flipF c.val j) (decide ((j + 1) % 2 ≠ c.val)) := by
      have := Fin.isLt c
      simp only [flipF, flipB, overF, overB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipB_succ (c : Fin 2) (L j : ℕ) (h : j + 1 < L) :
    flipB L c.val j = xor (flipB L c.val (j + 1)) (decide (j % 2 = c.val)) := by
      have := Fin.isLt c
      simp only [flipF, flipB, overF, overB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipB_last (c : Fin 2) (L : ℕ) (h : 0 < L) :
    flipB L c.val (L - 1) = decide ((L - 1) % 2 = c.val) := by
      have := Fin.isLt c
      simp only [flipF, flipB, overF, overB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipF_last (c : Fin 2) (L : ℕ) (h : 0 < L) : flipF c.val (L - 1) = overF c.val L := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipB_zero (c : Fin 2) (L : ℕ) : flipB L c.val 0 = overB c.val L := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipB_end (c : Fin 2) (L : ℕ) : flipB L c.val L = false := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma overF_nil (c : Fin 2) : overF c.val 0 = false := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma overB_nil (c : Fin 2) : overB c.val 0 = false := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipF_mod (c j : ℕ) : flipF c j = flipF c (j % 4) := by
  simp only [flipF, decide_eq_decide]; omega

lemma overB_mod (c : Fin 2) (L : ℕ) : overB c.val L = overB c.val (L % 4) := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma overF_mod (c : Fin 2) (L : ℕ) : overF c.val L = overF c.val (L % 4) := by
  have := Fin.isLt c
  simp only [flipF, flipB, overF, overB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipB_mod (c : Fin 2) (L j : ℕ) (h : j ≤ L) :
    flipB L c.val j = xor (overB c.val (L % 4)) (overB c.val (j % 4)) := by
      have := Fin.isLt c
      simp only [flipF, flipB, overF, overB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

/-! ## The figure -/

/-- The finite data of a figure with fixed darts `D` and ladders `Λ`. The edge of a fixed dart
leads either to another fixed dart or into a ladder, at `(ladder, right end?, row)`. -/
structure Fig (D Λ : Type) where
  /-- columns `j` with `j % 2 = cp l` of ladder `l` turn forwards -/
  cp : Λ → Fin 2
  frot : Perm D
  fopp : D → D ⊕ (Λ × Bool × Bool)
  port : Λ × Bool × Bool → D
  /-- circuit of the pass that enters ladder `l` from the left in a row -/
  cf : Λ → Bool → Fin 2
  /-- the same for passes entering from the right -/
  cb : Λ → Bool → Fin 2
  fcol : D → Fin 2
  sp : D → Option (Fin 2)
  /-- row change of the ladder from the left, and from the right -/
  oF : Λ → Bool
  oB : Λ → Bool
  base : Fin 2 → D

variable {D Λ : Type} (G : Fig D Λ)

/-- The next fixed dart of the same circuit, jumping over a ladder if necessary. -/
def go (x : D) : D :=
  match G.fopp x with
  | .inl y => G.frot y
  | .inr (l, side, b) => G.frot (G.port (l, !side, xor b (if side then G.oB l else G.oF l)))

/-- The finitely many conditions on a figure. -/
structure Fig.Valid (N : ℕ) : Prop where
  back : ∀ x y, G.fopp x = .inl y → G.fopp y = .inl x
  into : ∀ x p, G.fopp x = .inr p → G.port p = x
  outof : ∀ p, G.fopp (G.port p) = .inr p
  next : ∀ x y, G.fopp x = .inl y → G.fcol (G.frot y) = G.fcol x
  left : ∀ l b, G.fcol (G.port (l, false, b)) = G.cf l b
  right : ∀ l b, G.fcol (G.port (l, true, b)) = G.cb l b
  exitf : ∀ l b, G.fcol (G.frot (G.port (l, true, xor b (G.oF l)))) = G.cf l b
  exitb : ∀ l b, G.fcol (G.frot (G.port (l, false, xor b (G.oB l)))) = G.cb l b
  walk : ∀ x, ∃ k < N, (go G)^[k] (G.base (G.fcol x)) = x

variable (len : Λ → ℕ)

/-- The row changes agree with the lengths. -/
structure Fits : Prop where
  oF : ∀ l, G.oF l = overF (G.cp l).val (len l)
  oB : ∀ l, G.oB l = overB (G.cp l).val (len l)

/-- All darts: of a ladder (ladder, column, row, position) or fixed. Position `0` points right,
`1` is the rung, `2` points left. -/
abbrev X (D : Type) (len : Λ → ℕ) := ((Σ l, Fin (len l)) × Bool × Fin 3) ⊕ D

def ld {len : Λ → ℕ} (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) (k : Fin 3) : X D len :=
  .inl (⟨l, ⟨j, h⟩⟩, b, k)

def turn (l : Λ) (j : ℕ) : Fin 3 := if j % 2 = (G.cp l).val then 1 else 2

def rot : Perm (X D len) where
  toFun x := match x with
    | .inl (⟨l, j⟩, b, k) => .inl (⟨l, j⟩, b, k + turn G l j.val)
    | .inr y => .inr (G.frot y)
  invFun x := match x with
    | .inl (⟨l, j⟩, b, k) => .inl (⟨l, j⟩, b, k - turn G l j.val)
    | .inr y => .inr (G.frot.symm y)
  left_inv x := by
    rcases x with ⟨⟨l, j⟩, b, k⟩ | y
    · exact congrArg (fun k => (Sum.inl (Sigma.mk l j, b, k) : X D len)) (add_sub_cancel_right _ _)
    · exact congrArg Sum.inr (G.frot.symm_apply_apply _)
  right_inv x := by
    rcases x with ⟨⟨l, j⟩, b, k⟩ | y
    · exact congrArg (fun k => (Sum.inl (Sigma.mk l j, b, k) : X D len)) (sub_add_cancel _ _)
    · exact congrArg Sum.inr (G.frot.apply_symm_apply _)

/-- The dart at the far side of the edge from a port into ladder `l`. -/
def inward (l : Λ) (side b : Bool) : X D len :=
  if h : len l = 0 then .inr (G.port (l, !side, b))
  else ld l (if side then len l - 1 else 0) (by split <;> omega) b (if side then 0 else 2)

def opp (x : X D len) : X D len :=
  match x with
  | .inl (⟨l, j⟩, b, k) =>
    if k = 1 then .inl (⟨l, j⟩, !b, 1)
    else if k = 0 then
      if h : j.val + 1 < len l then ld l (j.val + 1) h b 2 else .inr (G.port (l, true, b))
    else
      if h : 0 < j.val then ld l (j.val - 1) (by omega) b 0 else .inr (G.port (l, false, b))
  | .inr y =>
    match G.fopp y with
    | .inl z => .inr z
    | .inr (l, side, b) => inward G len l side b

lemma rot_ld (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) (k : Fin 3) :
    rot G len (ld l j h b k) = ld l j h b (k + turn G l j) := rfl

lemma rot_fix (y : D) : rot G len (.inr y) = .inr (G.frot y) := rfl

lemma turn_pos {l : Λ} {j : ℕ} (h : j % 2 = (G.cp l).val) : turn G l j = 1 := if_pos h
lemma turn_neg {l : Λ} {j : ℕ} (h : j % 2 ≠ (G.cp l).val) : turn G l j = 2 := if_neg h

lemma opp_rung (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) :
    opp G len (ld l j h b 1) = ld l j h (!b) 1 := rfl

lemma opp_right (l : Λ) (j : ℕ) (h : j + 1 < len l) (b : Bool) :
    opp G len (ld l j (by omega) b 0) = ld l (j + 1) h b 2 := dif_pos h

lemma opp_right_end (l : Λ) (j : ℕ) (h : j + 1 = len l) (b : Bool) :
    opp G len (ld l j (by omega) b 0) = .inr (G.port (l, true, b)) :=
  dif_neg (show ¬ j + 1 < len l by omega)

lemma opp_left (l : Λ) (j : ℕ) (h : j + 1 < len l) (b : Bool) :
    opp G len (ld l (j + 1) h b 2) = ld l j (by omega) b 0 := by
  simp [opp, ld, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]

lemma opp_left_end (l : Λ) (h : 0 < len l) (b : Bool) :
    opp G len (ld l 0 h b 2) = .inr (G.port (l, false, b)) := by
  simp [opp, ld, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]

lemma opp_fix {y z : D} (h : G.fopp y = .inl z) : opp G len (.inr y) = .inr z := by
  change (match G.fopp y with
    | .inl z => (.inr z : X D len)
    | .inr (l, side, b) => inward G len l side b) = _
  rw [h]

lemma opp_into {y : D} {l : Λ} {side b : Bool} (h : G.fopp y = .inr (l, side, b)) :
    opp G len (.inr y) = inward G len l side b := by
  change (match G.fopp y with
    | .inl z => (.inr z : X D len)
    | .inr (l, side, b) => inward G len l side b) = _
  rw [h]

lemma opp_nil {y : D} {l : Λ} {side b : Bool} (h : G.fopp y = .inr (l, side, b))
    (e : len l = 0) : opp G len (.inr y) = .inr (G.port (l, !side, b)) := by
  rw [opp_into G len h]; exact dif_pos e

lemma opp_into_left {y : D} {l : Λ} {b : Bool} (h : G.fopp y = .inr (l, false, b))
    (e : 0 < len l) : opp G len (.inr y) = ld l 0 e b 2 := by
  rw [opp_into G len h]; exact dif_neg (by omega)

lemma opp_into_right {y : D} {l : Λ} {b : Bool} (h : G.fopp y = .inr (l, true, b))
    (e : 0 < len l) : opp G len (.inr y) = ld l (len l - 1) (by omega) b 0 := by
  rw [opp_into G len h]; exact dif_neg (by omega)

/-- Every dart is a fixed dart or one of the ladder darts. -/
lemma cases_dart {P : X D len → Prop} (fix : ∀ y, P (.inr y))
    (lad : ∀ l j (h : j < len l) b k, P (ld l j h b k)) : ∀ x, P x := by
  rintro (⟨⟨l, ⟨j, h⟩⟩, b, k⟩ | y)
  · exact lad l j h b k
  · exact fix y

variable {N : ℕ} (v : G.Valid N)
include v

lemma opp_opp (x : X D len) : opp G len (opp G len x) = x := by
  revert x
  refine cases_dart len (fun y => ?_) (fun l j h b k => ?_)
  · rcases e : G.fopp y with z | ⟨l, side, b⟩
    · rw [opp_fix G len e, opp_fix G len (v.back _ _ e)]
    · have p := v.into _ _ e
      by_cases n : len l = 0
      · rw [opp_nil G len e n, opp_nil G len (v.outof _) n, Bool.not_not, p]
      · have n' : 0 < len l := Nat.pos_of_ne_zero n
        cases side
        · rw [opp_into_left G len e n', opp_left_end, p]
        · rw [opp_into_right G len e n', opp_right_end G len l _ (by omega), p]
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · by_cases c : j + 1 < len l
      · rw [opp_right G len l j c, opp_left]
      · rw [opp_right_end G len l j (by omega), opp_into_right G len (v.outof _) (by omega)]
        congr 2
        omega
    · rw [opp_rung, opp_rung, Bool.not_not]
    · cases j with
      | zero => rw [opp_left_end, opp_into_left G len (v.outof _)]
      | succ j => rw [opp_left, opp_right]

def oppP : Perm (X D len) := Function.Involutive.toPerm (opp G len) (opp_opp G len v)

def pi : Perm (X D len) := (oppP G len v).trans (rot G len)

lemma pi_apply (x : X D len) : pi G len v x = rot G len (opp G len x) := rfl

omit v

/-- The circuit of a ladder dart. -/
def lcol (L : ℕ) (l : Λ) (j : ℕ) (b : Bool) (k : Fin 3) : Fin 2 :=
  if k = 0 then G.cf l (xor b (flipF (G.cp l).val j))
  else if k = 2 then G.cb l (xor b (flipB L (G.cp l).val j))
  else if j % 2 = (G.cp l).val then G.cb l (xor (!b) (flipB L (G.cp l).val j))
  else G.cf l (xor (!b) (flipF (G.cp l).val j))

def col (x : X D len) : Fin 2 :=
  match x with
  | .inl (⟨l, j⟩, b, k) => lcol G (len l) l j.val b k
  | .inr y => G.fcol y

lemma col_ld (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) (k : Fin 3) :
    col G len (ld l j h b k) = lcol G (len l) l j b k := rfl

lemma lcol0 (L : ℕ) (l j b) : lcol G L l j b 0 = G.cf l (xor b (flipF (G.cp l).val j)) := rfl
lemma lcol2 (L : ℕ) (l j b) : lcol G L l j b 2 = G.cb l (xor b (flipB L (G.cp l).val j)) := rfl
lemma lcol1p (L : ℕ) (l j b) (c : j % 2 = (G.cp l).val) :
    lcol G L l j b 1 = G.cb l (xor (!b) (flipB L (G.cp l).val j)) := if_pos c
lemma lcol1n (L : ℕ) (l j b) (c : j % 2 ≠ (G.cp l).val) :
    lcol G L l j b 1 = G.cf l (xor (!b) (flipF (G.cp l).val j)) := if_neg c

/-- `lcol` in terms of the column and the length modulo four. -/
def lcolM (l : Λ) (L j : ℕ) (b : Bool) (k : Fin 3) : Fin 2 :=
  let f := flipF (G.cp l).val j
  let g := xor (overB (G.cp l).val L) (overB (G.cp l).val j)
  if k = 0 then G.cf l (xor b f) else if k = 2 then G.cb l (xor b g)
  else if j % 2 = (G.cp l).val then G.cb l (xor (!b) g) else G.cf l (xor (!b) f)

lemma lcol_mod (L : ℕ) (l : Λ) (j : ℕ) (hj : j ≤ L) (b : Bool) (k : Fin 3) :
    lcol G L l j b k = lcolM G l (L % 4) (j % 4) b k := by
  have e : j % 4 % 2 = j % 2 := Nat.mod_mod_of_dvd _ (by omega)
  unfold lcol lcolM
  rw [flipF_mod, flipB_mod _ _ _ hj, e]

lemma rot_pos {l : Λ} {j : ℕ} (h : j < len l) (b : Bool) (k : Fin 3)
    (c : j % 2 = (G.cp l).val) : rot G len (ld l j h b k) = ld l j h b (k + 1) := by
  rw [rot_ld, turn_pos G c]

lemma rot_neg {l : Λ} {j : ℕ} (h : j < len l) (b : Bool) (k : Fin 3)
    (c : j % 2 ≠ (G.cp l).val) : rot G len (ld l j h b k) = ld l j h b (k + 2) := by
  rw [rot_ld, turn_neg G c]

/-- The circuit after entering a column from the left. -/
lemma col_fwd (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) :
    col G len (rot G len (ld l j h b 2))
      = G.cf l (xor b (xor (flipF (G.cp l).val j) (decide (j % 2 ≠ (G.cp l).val)))) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [rot_pos G len h _ _ c, decide_eq_false (not_not_intro c), Bool.xor_false]
    rfl
  · rw [rot_neg G len h _ _ c, decide_eq_true c]
    change lcol G (len l) l j b 1 = _
    rw [lcol1n G _ _ _ _ c]
    cases b <;> cases flipF (G.cp l).val j <;> rfl

/-- The circuit after entering a column from the right. -/
lemma col_bwd (l : Λ) (j : ℕ) (h : j < len l) (b : Bool) :
    col G len (rot G len (ld l j h b 0))
      = G.cb l (xor b (xor (flipB (len l) (G.cp l).val j) (decide (j % 2 = (G.cp l).val)))) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [rot_pos G len h _ _ c, decide_eq_true c]
    change lcol G (len l) l j b 1 = _
    rw [lcol1p G _ _ _ _ c]
    cases b <;> cases flipB (len l) (G.cp l).val j <;> rfl
  · rw [rot_neg G len h _ _ c, decide_eq_false c, Bool.xor_false]
    rfl

variable (f : Fits G len)
include v f

/-- The circuit is preserved. -/
lemma col_next (x : X D len) : col G len (rot G len (opp G len x)) = col G len x := by
  have xx : ∀ b o : Bool, xor (xor b o) o = b := by decide
  revert x
  refine cases_dart len (fun y => ?_) (fun l j h b k => ?_)
  · rcases e : G.fopp y with z | ⟨l, side, b⟩
    · rw [opp_fix G len e, rot_fix]
      exact v.next _ _ e
    · have p := v.into _ _ e
      change _ = G.fcol y
      conv_rhs => rw [← p]
      by_cases n : len l = 0
      · rw [opp_nil G len e n, rot_fix]
        change G.fcol _ = _
        cases side
        · have := v.exitf l b
          rw [f.oF, n, overF_nil, Bool.xor_false] at this
          rw [v.left]; exact this
        · have := v.exitb l b
          rw [f.oB, n, overB_nil, Bool.xor_false] at this
          rw [v.right]; exact this
      · have n' : 0 < len l := Nat.pos_of_ne_zero n
        cases side
        · rw [opp_into_left G len e n', col_fwd, flipF_zero, Bool.xor_self, Bool.xor_false, v.left]
        · rw [opp_into_right G len e n', col_bwd, flipB_last _ _ n', Bool.xor_self,
            Bool.xor_false, v.right]
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [col_ld, lcol0]
      by_cases d : j + 1 < len l
      · rw [opp_right G len l j d, col_fwd, flipF_succ, xx]
      · rw [opp_right_end G len l j (by omega), rot_fix]
        change G.fcol _ = _
        rw [show j = len l - 1 by omega, flipF_last _ _ (by omega), ← f.oF]
        have := v.exitf l (xor b (G.oF l))
        rwa [xx] at this
    · rw [opp_rung, col_ld]
      by_cases c : j % 2 = (G.cp l).val
      · rw [rot_pos G len h _ _ c, lcol1p G _ _ _ _ c]
        rfl
      · rw [rot_neg G len h _ _ c, lcol1n G _ _ _ _ c]
        rfl
    · rw [col_ld, lcol2]
      cases j with
      | zero =>
        rw [opp_left_end, rot_fix]
        change G.fcol _ = _
        rw [flipB_zero, ← f.oB]
        have := v.exitb l (xor b (G.oB l))
        rwa [xx] at this
      | succ j => rw [opp_left, col_bwd, flipB_succ _ _ _ h, xx]

/-! ## Each circuit is connected -/

section
variable (z : X D len)

abbrev On (x : X D len) : Prop := (pi G len v).SameCycle z x

omit f

lemma by_rot {x y w : X D len} (h : On G len v z x) (e1 : opp G len x = y) (e2 : rot G len y = w) :
    On G len v z w := by
  have : pi G len v x = w := by rw [pi_apply, e1, e2]
  rw [← this]
  exact sameCycle_apply_right.2 h

/-- Walking into a column from the left. -/
lemma enter_fwd {x : X D len} {l : Λ} {j : ℕ} {h : j < len l} {b : Bool}
    (a : On G len v z x) (e : opp G len x = ld l j h b 2) :
    On G len v z (ld l j h (xor b (decide (j % 2 ≠ (G.cp l).val))) 0) ∧
      (j % 2 ≠ (G.cp l).val →
        On G len v z (ld l j h (!(xor b (decide (j % 2 ≠ (G.cp l).val)))) 1)) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [decide_eq_false (not_not_intro c), Bool.xor_false]
    exact ⟨by_rot G len v z a e (rot_pos G len h _ _ c), fun d => absurd c d⟩
  · rw [decide_eq_true c, Bool.xor_true, Bool.not_not]
    have r : On G len v z (ld l j h b 1) := by_rot G len v z a e (rot_neg G len h _ _ c)
    exact ⟨by_rot G len v z r (opp_rung G len _ _ _ _) (rot_neg G len h _ _ c), fun _ => r⟩

/-- Walking into a column from the right. -/
lemma enter_bwd {x : X D len} {l : Λ} {j : ℕ} {h : j < len l} {b : Bool}
    (a : On G len v z x) (e : opp G len x = ld l j h b 0) :
    On G len v z (ld l j h (xor b (decide (j % 2 = (G.cp l).val))) 2) ∧
      (j % 2 = (G.cp l).val →
        On G len v z (ld l j h (!(xor b (decide (j % 2 = (G.cp l).val)))) 1)) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [decide_eq_true c, Bool.xor_true, Bool.not_not]
    have r : On G len v z (ld l j h b 1) := by_rot G len v z a e (rot_pos G len h _ _ c)
    exact ⟨by_rot G len v z r (opp_rung G len _ _ _ _) (rot_pos G len h _ _ c), fun _ => r⟩
  · rw [decide_eq_false c, Bool.xor_false]
    exact ⟨by_rot G len v z a e (rot_neg G len h _ _ c), fun d => absurd d c⟩

/-- A pass from left to right. -/
lemma pass_right {y : D} {l : Λ} {b : Bool} (e : G.fopp y = .inr (l, false, b))
    (h : On G len v z (.inr y)) :
    ∀ j (hj : j < len l),
      On G len v z (ld l j hj (xor b (flipF (G.cp l).val j)) 0) ∧
      (j % 2 ≠ (G.cp l).val → On G len v z (ld l j hj (!(xor b (flipF (G.cp l).val j))) 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [flipF_zero]
    exact enter_fwd G len v z h (opp_into_left G len e hj)
  | succ j ih =>
    intro hj
    rw [flipF_succ, ← Bool.xor_assoc]
    exact enter_fwd G len v z (ih (by omega)).1 (opp_right G len l j hj _)

/-- A pass from right to left. -/
lemma pass_left {y : D} {l : Λ} {b : Bool} (e : G.fopp y = .inr (l, true, b))
    (h : On G len v z (.inr y)) :
    ∀ d j (hj : j < len l), j + d = len l - 1 →
      On G len v z (ld l j hj (xor b (flipB (len l) (G.cp l).val j)) 2) ∧
      (j % 2 = (G.cp l).val →
        On G len v z (ld l j hj (!(xor b (flipB (len l) (G.cp l).val j))) 1)) := by
  intro d
  induction d with
  | zero =>
    intro j hj ej
    obtain rfl : j = len l - 1 := by omega
    rw [flipB_last _ _ (by omega)]
    exact enter_bwd G len v z h (opp_into_right G len e (by omega))
  | succ d ih =>
    intro j hj ej
    have hj1 : j + 1 < len l := by omega
    rw [flipB_succ _ _ _ hj1, ← Bool.xor_assoc]
    exact enter_bwd G len v z (ih (j + 1) hj1 (by omega)).1 (opp_left G len l j hj1 _)

include f

lemma step {y : D} (h : On G len v z (.inr y)) : On G len v z (.inr (go G y)) := by
  unfold go
  rcases e : G.fopp y with w | ⟨l, side, b⟩
  · exact by_rot G len v z h (opp_fix G len e) (rot_fix _ _ _)
  · by_cases n : len l = 0
    · have o : (if side then G.oB l else G.oF l) = false := by
        cases side
        · rw [if_neg Bool.false_ne_true, f.oF, n, overF_nil]
        · rw [if_pos rfl, f.oB, n, overB_nil]
      dsimp only
      rw [o, Bool.xor_false]
      exact by_rot G len v z h (opp_nil G len e n) (rot_fix _ _ _)
    · have n' : 0 < len l := Nat.pos_of_ne_zero n
      have last : len l - 1 < len l := by omega
      cases side
      · have a := (pass_right G len v z e h _ last).1
        rw [flipF_last _ _ n', ← f.oF] at a
        exact by_rot G len v z a (opp_right_end G len l _ (by omega) _) (rot_fix _ _ _)
      · have a := (pass_left G len v z e h (len l - 1) 0 n' (by omega)).1
        rw [flipB_zero, ← f.oB] at a
        exact by_rot G len v z a (opp_left_end G len l _ _) (rot_fix _ _ _)

end

lemma connected (x : X D len) : (pi G len v).SameCycle (.inr (G.base (col G len x))) x := by
  have fix : ∀ y, On G len v (.inr (G.base (G.fcol y))) (.inr y) := by
    intro y
    obtain ⟨k, -, e⟩ := v.walk y
    have : ∀ k, On G len v (.inr (G.base (G.fcol y))) (.inr ((go G)^[k] (G.base (G.fcol y)))) := by
      intro k
      induction k with
      | zero => exact SameCycle.refl _ _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact step G len v f _ ih
    have := this k
    rwa [e] at this
  have xx : ∀ b o : Bool, xor (xor b o) o = b := by decide
  revert x
  refine cases_dart len fix (fun l j h b k => ?_)
  rw [col_ld]
  -- the passes through this dart are entered from fixed darts of the same circuit
  have fwd : ∀ b0, On G len v (.inr (G.base (G.cf l b0))) (ld l j h (xor b0 (flipF (G.cp l).val j)) 0)
      ∧ (j % 2 ≠ (G.cp l).val →
        On G len v (.inr (G.base (G.cf l b0))) (ld l j h (!(xor b0 (flipF (G.cp l).val j))) 1)) := by
    intro b0
    have g := fix (G.port (l, false, b0))
    rw [v.left] at g
    exact pass_right G len v _ (v.outof _) g j h
  have bwd : ∀ b0, On G len v (.inr (G.base (G.cb l b0)))
        (ld l j h (xor b0 (flipB (len l) (G.cp l).val j)) 2)
      ∧ (j % 2 = (G.cp l).val → On G len v (.inr (G.base (G.cb l b0)))
        (ld l j h (!(xor b0 (flipB (len l) (G.cp l).val j))) 1)) := by
    intro b0
    have g := fix (G.port (l, true, b0))
    rw [v.right] at g
    exact pass_left G len v _ (v.outof _) g (len l - 1 - j) j h (by omega)
  have nx : ∀ b o : Bool, (!(xor (xor (!b) o) o)) = b := by decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [lcol0]
    have := (fwd (xor b (flipF (G.cp l).val j))).1
    rwa [xx] at this
  · by_cases c : j % 2 = (G.cp l).val
    · rw [lcol1p G _ _ _ _ c]
      have := (bwd (xor (!b) (flipB (len l) (G.cp l).val j))).2 c
      rwa [nx] at this
    · rw [lcol1n G _ _ _ _ c]
      have := (fwd (xor (!b) (flipF (G.cp l).val j))).2 c
      rwa [nx] at this
  · rw [lcol2]
    have := (bwd (xor b (flipB (len l) (G.cp l).val j))).1
    rwa [xx] at this

omit v f

/-! ## Currents -/

variable {n : ℕ}

/-- The current of the rail pointing right: `a` on the top row, `κ - a` on the bottom one. -/
def row (κ : ZMod n) (b : Bool) (a : ZMod n) : ZMod n := if b then κ - a else a

/-- The current of a ladder dart; `u j` is the current on the top rail entering column `j`. -/
def lcur (u : ℕ → ZMod n) (κ : ZMod n) (j : ℕ) (b : Bool) (k : Fin 3) : ZMod n :=
  if k = 0 then row κ b (u (j + 1))
  else if k = 2 then -row κ b (u j)
  else row κ b (u j) - row κ b (u (j + 1))

def cur (u : Λ → ℕ → ZMod n) (κ : Λ → ZMod n) (c : D → ZMod n) (x : X D len) :
    ZMod n :=
  match x with
  | .inl (⟨l, j⟩, b, k) => lcur (u l) (κ l) j.val b k
  | .inr y => c y

lemma cur_ld (u : Λ → ℕ → ZMod n) (κ : Λ → ZMod n) (c : D → ZMod n) (l : Λ) (j : ℕ) (h : j < len l) (b : Bool)
    (k : Fin 3) : cur len u κ c (ld l j h b k) = lcur (u l) (κ l) j b k := rfl

/-- The conditions on the currents. -/
structure Currents (u : Λ → ℕ → ZMod n) (κ : Λ → ZMod n) (c : D → ZMod n) : Prop where
  join : ∀ x y, G.fopp x = .inl y → c y = -c x
  portl : ∀ l b, c (G.port (l, false, b)) = row (κ l) b (u l 0)
  portr : ∀ l b, c (G.port (l, true, b)) = -row (κ l) b (u l (len l))
  parity : ∀ x y, G.fopp x = .inl y → G.fcol y = G.fcol x + par (c x)
  portparity : ∀ l b, G.cb l (xor b (G.oB l)) = G.cf l b + par (c (G.port (l, false, b)))
  rail : ∀ l b j, j < len l → G.cb l (xor b (flipB (len l) (G.cp l).val (j + 1)))
    = lcol G (len l) l j b 0 + par (lcur (u l) (κ l) j b 0)
  rung : ∀ l b j, j < len l →
    lcol G (len l) l j (!b) 1 = lcol G (len l) l j b 1 + par (lcur (u l) (κ l) j b 1)

section
variable {u : Λ → ℕ → ZMod n} {κ : Λ → ZMod n} {c : D → ZMod n}
variable (v : G.Valid N) (f : Fits G len) (C : Currents G len u κ c)
include v C

/-- Crossing an edge negates the current. -/
lemma cur_opp : ∀ x, cur len u κ c (opp G len x) = -cur len u κ c x := by
    refine cases_dart len (fun y => ?_) (fun l j h b k => ?_)
    · rcases e : G.fopp y with z | ⟨l, side, b⟩
      · rw [opp_fix G len e]; exact C.join _ _ e
      · have p := v.into _ _ e
        change _ = -c y
        rw [show -c y = -c (G.port (l, side, b)) by rw [p]]
        by_cases n : len l = 0
        · rw [opp_nil G len e n]
          change c _ = _
          cases side
          · rw [Bool.not_false, C.portr, C.portl, n]
          · rw [Bool.not_true, C.portr, C.portl, n, neg_neg]
        · have n' : 0 < len l := Nat.pos_of_ne_zero n
          cases side
          · rw [opp_into_left G len e n', cur_ld, C.portl]
            rfl
          · rw [opp_into_right G len e n', cur_ld, C.portr, neg_neg,
              show len l = len l - 1 + 1 by omega]
            rfl
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · by_cases d : j + 1 < len l
        · rw [opp_right G len l j d]
          rfl
        · rw [opp_right_end G len l j (by omega)]
          change c _ = _
          rw [C.portr, cur_ld, show len l = j + 1 by omega]
          rfl
      · rw [opp_rung, cur_ld, cur_ld]
        change row (κ l) (!b) (u l j) - row (κ l) (!b) (u l (j + 1))
          = -(row (κ l) b (u l j) - row (κ l) b (u l (j + 1)))
        cases b <;> simp only [row, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
          if_false] <;> ring
      · cases j with
        | zero =>
          rw [opp_left_end]
          change c _ = -(-row (κ l) b (u l 0))
          rw [C.portl, neg_neg]
        | succ j =>
          rw [opp_left]
          change row (κ l) b (u l (j + 1)) = -(-row (κ l) b (u l (j + 1)))
          rw [neg_neg]

include f

/-- Crossing an edge changes the circuit by the parity of the current. -/
lemma col_opp [NeZero n] (two : 2 ∣ n) :
    ∀ x, col G len (opp G len x) = col G len x + par (cur len u κ c x) := by
  have add2 : ∀ a b : Fin 2, a + b + b = a := by decide
  have neg_row := cur_opp G len v C
  have sym : ∀ x y, opp G len x = y → col G len y = col G len x + par (cur len u κ c x) →
      col G len x = col G len y + par (cur len u κ c y) := by
    intro x y e h
    rw [h, ← e, neg_row, par_neg' two, add2]
  have right : ∀ l j (h : j < len l) b, col G len (opp G len (ld l j h b 0))
      = col G len (ld l j h b 0) + par (cur len u κ c (ld l j h b 0)) := by
    intro l j h b
    by_cases d : j + 1 < len l
    · rw [opp_right G len l j d, col_ld, lcol2]
      exact C.rail l b j h
    · rw [opp_right_end G len l j (by omega)]
      change G.fcol _ = _
      have q := C.rail l b j h
      rw [show j + 1 = len l by omega, flipB_end, Bool.xor_false] at q
      rw [v.right]
      exact q
  have pleft : ∀ l b, col G len (opp G len (.inr (G.port (l, false, b))))
      = col G len (.inr (G.port (l, false, b)))
        + par (cur len u κ c (.inr (G.port (l, false, b)))) := by
    intro l b
    change _ = G.fcol _ + par (c _)
    rw [v.left, ← C.portparity]
    by_cases n : len l = 0
    · rw [opp_nil G len (v.outof _) n, f.oB, n, overB_nil, Bool.xor_false]
      exact v.right _ _
    · rw [opp_into_left G len (v.outof _) (Nat.pos_of_ne_zero n), col_ld, lcol2, flipB_zero,
        f.oB]
  refine cases_dart len (fun y => ?_) (fun l j h b k => ?_)
  · rcases e : G.fopp y with z | ⟨l, side, b⟩
    · rw [opp_fix G len e]; exact C.parity _ _ e
    · have p := v.into _ _ e
      rw [← p]
      cases side
      · exact pleft l b
      · by_cases n : len l = 0
        · have back : opp G len (.inr (G.port (l, false, b))) = .inr (G.port (l, true, b)) :=
            opp_nil G len (v.outof _) n
          have := sym _ _ back (by rw [← back]; exact pleft l b)
          have o : opp G len (.inr (G.port (l, true, b))) = .inr (G.port (l, false, b)) :=
            opp_nil G len (v.outof (l, true, b)) n
          rwa [← o] at this
        · have n' : 0 < len l := Nat.pos_of_ne_zero n
          have last : len l - 1 < len l := by omega
          have back : opp G len (ld l (len l - 1) last b 0) = .inr (G.port (l, true, b)) :=
            opp_right_end G len l _ (by omega) _
          have := sym _ _ back (by rw [← back]; exact right l _ last b)
          rwa [← opp_into_right G len (v.outof (l, true, b)) n'] at this
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact right l j h b
    · rw [opp_rung]
      exact C.rung l b j h
    · cases j with
      | zero =>
        have back : opp G len (.inr (G.port (l, false, b))) = ld l 0 h b 2 :=
          opp_into_left G len (v.outof _) h
        have := sym _ _ back (by rw [← back]; exact pleft l b)
        rwa [← opp_left_end G len l h b] at this
      | succ j =>
        have back : opp G len (ld l j (by omega) b 0) = ld l (j + 1) h b 2 := opp_right G len l j h b
        have := sym _ _ back (by rw [← back]; exact right l j (by omega) b)
        rwa [← opp_left G len l j h b] at this

omit v f C

/-- A ladder vertex has degree three and satisfies Kirchhoff's law. -/
lemma ladder_vertex (u : Λ → ℕ → ZMod n) (κ : Λ → ZMod n) (c : D → ZMod n) (l : Λ) (j : ℕ)
    (h : j < len l) (b : Bool) (k : Fin 3) :
    rot G len (rot G len (rot G len (ld l j h b k))) = ld l j h b k ∧
      cur len u κ c (ld l j h b k) + cur len u κ c (rot G len (ld l j h b k))
        + cur len u κ c (rot G len (rot G len (ld l j h b k))) = 0 := by
  have a : ∀ k t : Fin 3, k + t + t + t = k := by decide
  refine ⟨congrArg (ld l j h b) (a k _), ?_⟩
  rw [rot_ld, rot_ld]
  change lcur (u l) (κ l) j b k + lcur (u l) (κ l) j b (k + turn G l j)
    + lcur (u l) (κ l) j b (k + turn G l j + turn G l j) = 0
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have ht : turn G l j = 1 ∨ turn G l j = 2 := by unfold turn; split <;> simp
  rcases hk with rfl | rfl | rfl <;> rcases ht with t | t <;> rw [t] <;>
    simp only [lcur, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (1 : Fin 3) + 1 + 1 = 0 from rfl,
      show (2 : Fin 3) + 1 + 1 = 1 from rfl, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 2 by decide, if_true, if_false] <;> ring

lemma card_X [Fintype D] [Fintype Λ] : Fintype.card (X D len) = Fintype.card D + 6 * ∑ l, len l := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_bool]
  omega

/-! ## Without special vertices -/

include v f C

/-- It is enough to find the differences up to half of the modulus. -/
lemma surj_of_half [NeZero n] (two : 2 ∣ n)
    (half : ∀ r : Fin 2, ∀ e : ℕ, 2 ≤ e → 2 * e ≤ n → ∃ x, col G len x = r ∧ cur len u κ c x = e) :
    ∀ r : Fin 2, ∀ d : ZMod n, d ≠ 0 → d ≠ 1 → d ≠ -1 → ∃ x, col G len x = r ∧ cur len u κ c x = d := by
  intro r d d0 d1 dm
  have hv : ((d.val : ℕ) : ZMod n) = d := ZMod.natCast_zmod_val d
  have hlt : d.val < n := ZMod.val_lt d
  have v0 : d.val ≠ 0 := fun e => d0 (by rw [← hv, e, Nat.cast_zero])
  have v1 : d.val ≠ 1 := fun e => d1 (by rw [← hv, e, Nat.cast_one])
  have vm : d.val ≠ n - 1 := fun e => dm (by
    rw [← hv, e, Nat.cast_sub (by omega), ZMod.natCast_self]; simp)
  by_cases h : 2 * d.val ≤ n
  · obtain ⟨x, p, q⟩ := half r d.val (by omega) h
    exact ⟨x, p, q.trans hv⟩
  · set e : ℕ := n - d.val with he
    have de : -((e : ℕ) : ZMod n) = d := by
      rw [he, Nat.cast_sub hlt.le, ZMod.natCast_self, hv]; ring
    obtain ⟨x, p, q⟩ := half (r + par (e : ZMod n)) e (by omega) (by omega)
    refine ⟨opp G len x, ?_, by rw [cur_opp G len v C, q, de]⟩
    rw [col_opp G len v f C two, p, q]
    exact (show ∀ a b : Fin 2, a + b + b = a by decide) _ _

/-- A current graph whose fixed vertices all have degree three gives the genus. -/
theorem exact_plain [Fintype D] [DecidableEq D] [Fintype Λ] [DecidableEq Λ] [NeZero n] (hn : 8 ≤ n)
    (two : 2 ∣ n) (rot3 : ∀ y, G.frot (G.frot (G.frot y)) = y)
    (sum : ∀ y, c y + c (G.frot y) + c (G.frot (G.frot y)) = 0)
    (surj : ∀ r : Fin 2, ∀ d : ZMod n, d ≠ 0 → d ≠ 1 → d ≠ -1 →
      ∃ x, col G len x = r ∧ cur len u κ c x = d)
    (card : Fintype.card D + 6 * ∑ l, len l = 2 * (n - 3))
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) : genus n = g0 + 1 := by
  have vertex : ∀ x, rot G len (rot G len (rot G len x)) = x ∧ cur len u κ c x
      + cur len u κ c (rot G len x) + cur len u κ c (rot G len (rot G len x)) = 0 :=
    cases_dart len (fun y => ⟨congrArg Sum.inr (rot3 y), sum y⟩)
      (ladder_vertex G len u κ c)
  exact exact_of_current_graph n 2 hn two (oppP G len v) (rot G len) (cur len u κ c) (col G len)
    (opp_opp G len v) (fun x => (vertex x).1) (cur_opp G len v C) (fun x => (vertex x).2)
    (col_next G len v f) (col_opp G len v f C two) surj ((card_X len).trans card)
    (fun x y e => by
      have a := connected G len v f x
      have b := connected G len v f y
      rw [e] at a
      exact a.symm.trans b)
    g0 hg

end

/-! ## Helpers for the families -/

/-- Every `x` in `[a, e)` congruent to `a` modulo `g` satisfies `P`. -/
def Cover (g : ℤ) (P : ℤ → Prop) (a e : ℤ) : Prop := ∀ x, a ≤ x → x < e → g ∣ x - a → P x

lemma cover_done {g : ℤ} {P : ℤ → Prop} {a e : ℤ} (h : a = e) : Cover g P a e :=
  fun x p q _ => by omega

/-- A progression of `K` members starting at `a`, followed by the cover of the rest. -/
lemma cover_step {g : ℤ} {P : ℤ → Prop} {a e : ℤ} (g0 : 0 < g) (a' K : ℤ) (h : a' = a + g * K)
    (p : ∀ k : ℤ, 0 ≤ k → k < K → P (a + g * k)) (rest : Cover g P a' e) : Cover g P a e := by
  intro x lo hi d
  by_cases c : x < a'
  · obtain ⟨k, hk⟩ := d
    have e : x = a + g * k := by omega
    have k0 : 0 ≤ k := by
      by_contra n
      have := Int.mul_neg_of_pos_of_neg g0 (by omega : k < 0)
      omega
    have kK : k < K := by
      by_contra n
      have := Int.mul_le_mul_of_nonneg_left (by omega : K ≤ k) g0.le
      omega
    rw [e]; exact p k k0 kK
  · refine rest x (by omega) hi ?_
    rw [h, show x - (a + g * K) = x - a - g * K by ring]
    exact dvd_sub d (dvd_mul_right _ _)

variable {n : ℕ}

/-- Two integers that differ by a multiple of the modulus. -/
lemma same {x y : ℤ} (k : ℤ) (h : x = y + k * (n : ℤ)) : (x : ZMod n) = (y : ZMod n) := by
  rw [h, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]

def pz (z : ℤ) : Fin 2 := if z % 2 = 0 then 0 else 1

lemma par_intCast [NeZero n] (two : 2 ∣ n) (z : ℤ) : par (z : ZMod n) = pz z := by
  have a : ((par (z : ZMod n)).val : ℤ) = z % 2 := by
    change (((z : ZMod n).val % 2 : ℕ) : ℤ) = z % 2
    rw [Int.natCast_mod, ZMod.val_intCast, Nat.cast_ofNat]
    exact Int.emod_emod_of_dvd _ (by exact_mod_cast two)
  apply Fin.ext
  unfold pz
  split <;> rename_i h <;> simp only [Fin.val_zero, Fin.val_one] <;> omega

lemma pz_add {a : ℤ} (h : 2 ∣ a) (b : ℤ) : pz (a + b) = pz b := by
  unfold pz; rw [show (a + b) % 2 = b % 2 by omega]

/-- `row` and `lcur` over the integers. -/
def rz (κ : ℤ) (b : Bool) (a : ℤ) : ℤ := if b then κ - a else a

def lz (U0 U1 κ : ℤ) (b : Bool) (k : Fin 3) : ℤ :=
  if k = 0 then rz κ b U1 else if k = 2 then -rz κ b U0 else rz κ b U0 - rz κ b U1

lemma row_cast (κ : ℤ) (b : Bool) (a : ℤ) :
    row (n := n) (κ : ZMod n) b (a : ZMod n) = ((rz κ b a : ℤ) : ZMod n) := by
  cases b <;> simp [row, rz]

lemma lcur_cast {u : ℕ → ZMod n} {κ : ZMod n} {j : ℕ} {U0 U1 K : ℤ} (h0 : u j = U0)
    (h1 : u (j + 1) = U1) (hk : κ = K) (b : Bool) (k : Fin 3) :
    lcur u κ j b k = ((lz U0 U1 K b k : ℤ) : ZMod n) := by
  unfold lcur lz
  rw [h0, h1, hk, row_cast, row_cast]
  split_ifs <;> simp

end Lad

end A393289

-- ===== CurrentGraph

/-!
# Current graphs with two ladders and fourteen vertices (Sun, arXiv:1911.05214, Section 6.1)

Both figures for `K_{12s} - C_{12s}` consist of two ladders with `2 s - 4` columns and fourteen
further vertices of degree three. This is `Ladders.lean` for that shape, with the currents given as
integers: a figure supplies the finite data on the fourteen vertices and the currents.
-/

namespace A393289.Two

open Equiv Equiv.Perm OMA.S_oeis_a393289 A393289.Lad

/-- A fixed dart: a vertex and a position at it. -/
abbrev D := Fin 14 × Fin 3

/-- The lengths of the two ladders. -/
abbrev len (s : ℕ) : Fin 2 → ℕ := fun _ => 2 * s - 4

/-- The finite data of a figure; see `Lad.Fig`. -/
structure Figure where
  cp : Fin 2 → Fin 2
  fopp : D → D ⊕ (Fin 2 × Bool × Bool)
  port : Fin 2 × Bool × Bool → D
  cf : Fin 2 → Bool → Fin 2
  cb : Fin 2 → Bool → Fin 2
  fcol : D → Fin 2
  /-- the current of a fixed dart is `fa x * s + fb x` -/
  fa : D → ℤ
  fb : D → ℤ
  /-- whether `s` is odd -/
  odd : Bool
  base : Fin 2 → D

variable (F : Figure)

def Figure.fig : Fig D (Fin 2) where
  cp := F.cp
  frot := prodCongr (Equiv.refl _) (Equiv.addRight 1)
  fopp := F.fopp
  port := F.port
  cf := F.cf
  cb := F.cb
  fcol := F.fcol
  sp _ := none
  oF _ := F.odd
  oB _ := F.odd
  base := F.base

/-- The finitely many conditions on a figure. -/
structure Figure.Valid : Prop where
  graph : F.fig.Valid 42
  join : ∀ x y, F.fopp x = .inl y → F.fb x + F.fb y = 0 ∧ 12 ∣ F.fa x + F.fa y
  vertex : ∀ v : Fin 14, F.fb (v, 0) + F.fb (v, 1) + F.fb (v, 2) = 0 ∧
    12 ∣ F.fa (v, 0) + F.fa (v, 1) + F.fa (v, 2)
  parity : ∀ x y, F.fopp x = .inl y → ((F.fcol y).val : ℤ)
    = ((F.fcol x).val + F.fa x * (if F.odd then 1 else 0) + F.fb x) % 2
  portparity : ∀ l b, ((F.cb l (xor b F.odd)).val : ℤ)
    = ((F.cf l b).val + F.fa (F.port (l, false, b)) * (if F.odd then 1 else 0)
        + F.fb (F.port (l, false, b))) % 2

/-- The conditions on the currents of the two ladders: `u l j` is the current on the top rail of
ladder `l` entering column `j`, the bottom rail carries `κ - u l j`. -/
structure Currents (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) : Prop where
  portl : ∀ l b, (12 * s : ℤ) ∣ F.fa (F.port (l, false, b)) * s + F.fb (F.port (l, false, b))
    - rz κ b (u l 0)
  portr : ∀ l b, (12 * s : ℤ) ∣ F.fa (F.port (l, true, b)) * s + F.fb (F.port (l, true, b))
    + rz κ b (u l (2 * s - 4))
  rail : ∀ l b j, j < 2 * s - 4 →
    ((F.cb l (xor b (xor (overB (F.cp l).val ((2 * s - 4) % 4))
        (overB (F.cp l).val ((j + 1) % 4))))).val : ℤ)
      = ((lcolM F.fig l ((2 * s - 4) % 4) (j % 4) b 0).val + lz (u l j) (u l (j + 1)) κ b 0) % 2
  rung : ∀ l b j, j < 2 * s - 4 →
    ((lcolM F.fig l ((2 * s - 4) % 4) (j % 4) (!b) 1).val : ℤ)
      = ((lcolM F.fig l ((2 * s - 4) % 4) (j % 4) b 1).val + lz (u l j) (u l (j + 1)) κ b 1) % 2

/-- The current of a dart, as an integer. -/
def cur (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (x : X D (len s)) : ℤ :=
  match x with
  | .inl (⟨l, j⟩, b, k) => lz (u l j.val) (u l (j.val + 1)) κ b k
  | .inr y => F.fa y * s + F.fb y

lemma fin2 {a b : Fin 2} {z : ℤ} (h : (a.val : ℤ) = (b.val + z) % 2) : a = b + pz z := by
  unfold pz
  split <;> apply Fin.ext <;> simp only [Fin.val_add, Fin.val_zero, Fin.val_one] <;>
    have := a.isLt <;> have := b.isLt <;> omega

theorem exact (s : ℕ) (hs : 2 ≤ s) (v : F.Valid) (ho : F.odd = decide (s % 2 = 1))
    (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (c : Currents F s u κ)
    (surj : ∀ r : Fin 2, ∀ e : ℤ, 2 ≤ e → e ≤ 6 * s →
      ∃ x : X D (len s), col F.fig (len s) x = r ∧ (12 * s : ℤ) ∣ cur F s u κ x - e) :
    genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  have : NeZero (12 * s) := ⟨by omega⟩
  have two : 2 ∣ 12 * s := ⟨6 * s, by ring⟩
  have zeq : ∀ a b : ℤ, (12 * s : ℤ) ∣ a - b → (a : ZMod (12 * s)) = b := by
    intro a b h
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  have sdvd : ∀ a b : ℤ, b = 0 → 12 ∣ a → (12 * s : ℤ) ∣ a * s + b - 0 := by
    intro a b hb ha
    rw [hb, add_zero, sub_zero]
    exact mul_dvd_mul_right ha _
  have odd1 : (s : ℤ) % 2 = (if F.odd then 1 else 0) := by
    rw [ho]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h] <;> omega
  have fx : ∀ y, (F.fa y * s + F.fb y) % 2 = (F.fa y * (if F.odd then 1 else 0) + F.fb y) % 2 := by
    intro y
    rw [Int.add_emod, Int.mul_emod, odd1]
    conv_rhs => rw [Int.add_emod, Int.mul_emod]
    cases F.odd <;> simp
  set cz : D → ZMod (12 * s) := fun y => ((F.fa y * s + F.fb y : ℤ) : ZMod (12 * s)) with hcz
  set uz : Fin 2 → ℕ → ZMod (12 * s) := fun l j => (u l j : ZMod (12 * s)) with huz
  set kz : Fin 2 → ZMod (12 * s) := fun _ => (κ : ZMod (12 * s)) with hkz
  have lc : ∀ l j b k, lcur (uz l) (kz l) j b k = ((lz (u l j) (u l (j + 1)) κ b k : ℤ) : ZMod (12 * s)) :=
    fun l j b k => lcur_cast rfl rfl rfl b k
  have cur_eq : ∀ x, Lad.cur (len s) uz kz cz x = (cur F s u κ x : ZMod (12 * s)) := by
    rintro (⟨⟨l, j⟩, b, k⟩ | y)
    · exact lc l j b k
    · rfl
  have fits : Fits F.fig (len s) := by
    constructor <;> intro l <;> have := (F.cp l).isLt <;>
      change F.odd = decide (_ % 2 = 1) <;> rw [ho, decide_eq_decide] <;>
      change _ ↔ _ % 2 = 1 <;> change s % 2 = 1 ↔ _ <;> simp only [Figure.fig, len] <;> omega
  have C : Lad.Currents F.fig (len s) uz kz cz := by
    refine ⟨fun x y h => ?_, fun l b => ?_, fun l b => ?_, fun x y h => ?_, fun l b => ?_,
      fun l b j h => ?_, fun l b j h => ?_⟩
    · obtain ⟨p, q⟩ := v.join _ _ h
      have := zeq _ _ (sdvd _ _ p q)
      rw [show (F.fa x + F.fa y) * (s : ℤ) + (F.fb x + F.fb y)
        = (F.fa x * s + F.fb x) + (F.fa y * s + F.fb y) by ring, Int.cast_add, Int.cast_zero] at this
      exact eq_neg_of_add_eq_zero_right this
    · change cz _ = row (κ : ZMod (12 * s)) b (u l 0 : ZMod (12 * s))
      rw [row_cast]
      exact zeq _ _ (c.portl l b)
    · change cz _ = -row (κ : ZMod (12 * s)) b (u l (2 * s - 4) : ZMod (12 * s))
      rw [row_cast, ← Int.cast_neg]
      exact zeq _ _ (by rw [sub_neg_eq_add]; exact c.portr l b)
    · rw [hcz]; simp only
      rw [par_intCast two]
      refine fin2 ?_
      have := v.parity _ _ h
      have := fx x
      change ((F.fcol y).val : ℤ) = ((F.fcol x).val + (F.fa x * s + F.fb x)) % 2
      omega
    · rw [hcz]; simp only
      rw [par_intCast two]
      refine fin2 ?_
      have := v.portparity l b
      have := fx (F.port (l, false, b))
      change ((F.cb l (xor b F.odd)).val : ℤ)
        = ((F.cf l b).val + (F.fa (F.port (l, false, b)) * s + F.fb (F.port (l, false, b)))) % 2
      omega
    · change j < 2 * s - 4 at h
      rw [flipB_mod _ _ _ (show j + 1 ≤ len s l from h), lcol_mod _ _ _ _ (show j ≤ len s l from h.le),
        lc, par_intCast two]
      exact fin2 (c.rail l b j h)
    · change j < 2 * s - 4 at h
      rw [lcol_mod _ _ _ _ (show j ≤ len s l from h.le), lcol_mod _ _ _ _ (show j ≤ len s l from h.le),
        lc, par_intCast two]
      exact fin2 (c.rung l b j h)
  have rot3 : ∀ y, F.fig.frot (F.fig.frot (F.fig.frot y)) = y := by
    intro y
    exact congrArg (fun k => (y.1, k)) ((show ∀ k : Fin 3, k + 1 + 1 + 1 = k by decide) y.2)
  have sum : ∀ y, cz y + cz (F.fig.frot y) + cz (F.fig.frot (F.fig.frot y)) = 0 := by
    rintro ⟨w, k⟩
    obtain ⟨p, q⟩ := v.vertex w
    have h := zeq _ _ (sdvd _ _ p q)
    have e : ∀ k : Fin 3, cz (w, k) + cz (w, k + 1) + cz (w, k + 1 + 1)
        = cz (w, 0) + cz (w, 1) + cz (w, 2) := by
      intro k
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl] <;> ring
    change cz (w, k) + cz (w, k + 1) + cz (w, k + 1 + 1) = 0
    rw [e, hcz]; simp only
    rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_zero, ← h]
    congr 1; ring
  have half : ∀ r : Fin 2, ∀ e : ℕ, 2 ≤ e → 2 * e ≤ 12 * s →
      ∃ x, col F.fig (len s) x = r ∧ Lad.cur (len s) uz kz cz x = e := by
    intro r e a b
    obtain ⟨x, p, q⟩ := surj r e (by omega) (by omega)
    exact ⟨x, p, by rw [cur_eq, zeq _ _ q, Int.cast_natCast]⟩
  have sq : 9 * s ≤ 12 * s ^ 2 := by nlinarith
  have := exact_plain F.fig (len s) v.graph fits C (by omega) two rot3 sum
    (surj_of_half F.fig (len s) v.graph fits C two half)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_two, len]; omega)
    (12 * s ^ 2 - 9 * s + 1) (by push_cast [Nat.cast_sub sq]; ring)
  omega

end A393289.Two

-- ===== Sun

/-!
# Sun's current graphs for `K_{12s} - C_{12s}` (arXiv:1911.05214, Figures 15 and 16)

For each parity of `s`: the finite data on the fourteen vertices outside the ladders, the currents
on the ladders, and for every difference `2 ≤ e ≤ 6 s` two darts of different circuits carrying it.
The figures are for `s ≥ 3`; the even one also works for `s = 2`, where the ladders are empty.
-/

namespace A393289.Sun

open Equiv OMA.S_oeis_a393289 A393289.Lad A393289.Two

abbrev fx (v : Fin 14) (k : Fin 3) : (Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool) := .inl (v, k)
abbrev ln (l : Fin 2) (side b : Bool) : (Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool) := .inr (l, side, b)

/-- Where the edge of a dart leads, its circuit, and its current `a s + b` as `a`, `b`. -/
abbrev Entry := ((Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool)) × Fin 2 × ℤ × ℤ

/-- Two darts of different circuits with current `e` serve both circuits. -/
lemma of_pair (F : Figure) (s n : ℕ) (u : Fin 2 → ℕ → ℤ) (κ e : ℤ) (x y : X D (len s))
    (hx : (n : ℤ) ∣ cur F s u κ x - e) (hy : (n : ℤ) ∣ cur F s u κ y - e)
    (ne : col F.fig (len s) x ≠ col F.fig (len s) y) :
    ∀ r : Fin 2, ∃ z : X D (len s), col F.fig (len s) z = r ∧ (n : ℤ) ∣ cur F s u κ z - e := by
  intro r
  have : col F.fig (len s) x = r ∨ col F.fig (len s) y = r := by omega
  rcases this with h | h
  exacts [⟨x, h, hx⟩, ⟨y, h, hy⟩]

/-- A column that exists. -/
lemma lt {s j : ℕ} {l : Fin 2} (h : j < 2 * s - 4) : j < len s l := h

lemma cur_fix (F : Figure) (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (v : Fin 14) (k : Fin 3) :
    cur F s u κ (.inr (v, k)) = F.fa (v, k) * s + F.fb (v, k) := rfl

lemma cur_lad (F : Figure) (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (l : Fin 2) (j : ℕ)
    (h : j < len s l) (b : Bool) (k : Fin 3) :
    cur F s u κ (ld l j h b k) = lz (u l j) (u l (j + 1)) κ b k := rfl

lemma col_fix (F : Figure) (s : ℕ) (y : D) : col F.fig (len s) (.inr y) = F.fcol y := rfl

lemma col_lad (F : Figure) {s m : ℕ} (e : (2 * s - 4) % 4 = m) (l : Fin 2) (j : ℕ) (h : j < len s l)
    (b : Bool) (k : Fin 3) : col F.fig (len s) (ld l j h b k) = lcolM F.fig l m (j % 4) b k := by
  rw [col_ld, lcol_mod _ _ _ _ h.le]
  exact congrArg (fun m => lcolM F.fig l m (j % 4) b k) e

/-! ## The two figures -/

/-! `s` even -/

/-- Figure 15. One row for each vertex: `(other end, circuit, a, b)` for each of its three
darts. The comments give the vertex names used in `search/sun.py`. -/
def tab0 : Fin 14 → Fin 3 → Entry :=
  ![![(ln 0 false false, 0, -3, 2), (fx 0 1, 0, -6, 0), (fx 1 0, 0, -3, -2)],  -- T0
    ![(fx 0 2, 0, 3, 2), (fx 6 1, 0, 6, -1), (ln 0 false true, 1, 3, -1)],  -- B0
    ![(fx 12 0, 0, -6, 2), (ln 0 true false, 0, 0, 4), (fx 4 0, 0, 6, -6)],  -- J
    ![(fx 4 1, 1, 0, 3), (fx 5 2, 0, 0, 2), (ln 0 true true, 0, 0, -5)],  -- S1
    ![(fx 2 2, 0, -6, 6), (fx 3 0, 0, 0, -3), (fx 5 0, 1, 6, -3)],  -- M
    ![(fx 4 2, 0, -6, 3), (fx 9 0, 1, 6, -1), (fx 3 1, 0, 0, -2)],  -- S2
    ![(fx 8 1, 1, 0, 2), (fx 1 1, 1, -6, 1), (fx 7 2, 0, 6, -3)],  -- L1a
    ![(fx 8 2, 0, 0, 3), (fx 10 0, 1, 6, -6), (fx 6 2, 1, -6, 3)],  -- N
    ![(ln 1 false false, 0, 0, 5), (fx 6 0, 1, 0, -2), (fx 7 0, 1, 0, -3)],  -- L2a
    ![(fx 5 1, 0, -6, 1), (fx 11 0, 1, -3, -2), (ln 1 true false, 1, -3, 1)],  -- R1
    ![(fx 7 1, 1, -6, 6), (ln 1 false true, 1, 0, -4), (fx 13 1, 1, 6, -2)],  -- Qa
    ![(fx 9 1, 1, 3, 2), (fx 11 1, 1, -6, 0), (ln 1 true true, 1, 3, -2)],  -- R0
    ![(fx 2 0, 0, 6, -2), (fx 13 2, 0, 3, 1), (fx 13 0, 1, 3, 1)],  -- U
    ![(fx 12 2, 0, -3, -1), (fx 10 2, 1, -6, 2), (fx 12 1, 1, -3, -1)]]  -- D

def fopp0 (v : Fin 14) (k : Fin 3) := (tab0 v k).1
def fcol0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.1
def fa0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.2.1
def fb0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.2.2

def port0 : Fin 2 → Fin 2 → Fin 2 → Fin 14 × Fin 3 :=
  ![![![(0, 0), (1, 2)], ![(2, 1), (3, 2)]], ![![(8, 0), (10, 1)], ![(9, 2), (11, 2)]]]

def G0 : Figure where
  cp := ![0, 1]
  fopp x := fopp0 x.1 x.2
  port p := port0 p.1 (cond p.2.1 1 0) (cond p.2.2 1 0)
  cf l b := cond b 1 0
  cb l b := l
  fcol x := fcol0 x.1 x.2
  fa x := fa0 x.1 x.2
  fb x := fb0 x.1 x.2
  odd := false
  base := ![(0, 0), (1, 2)]

lemma valid0 : G0.Valid := by
          refine ⟨by constructor <;> decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def u0 (s : ℕ) (l : Fin 2) (j : ℕ) : ℤ :=
  if l = 0 then
    if j % 2 = 0 then -(3 * (s : ℤ) - 2 - 3 * ((j / 2 : ℕ) : ℤ)) else -(3 * (s : ℤ) + 4 + 3 * ((j / 2 : ℕ) : ℤ))
  else
    if j % 2 = 0 then 5 + 3 * ((j / 2 : ℕ) : ℤ) else 6 * (s : ℤ) - 4 - 3 * ((j / 2 : ℕ) : ℤ)

abbrev κ0 (s : ℕ) : ℤ := 1

/-! `s` odd -/

/-- Figure 16. One row for each vertex: `(other end, circuit, a, b)` for each of its three
darts. The comments give the vertex names used in `search/sun.py`. -/
def tab1 : Fin 14 → Fin 3 → Entry :=
  ![![(ln 0 false false, 0, -6, 2), (fx 1 0, 0, 0, -2), (fx 0 2, 0, -6, 0)],  -- A0
    ![(fx 0 1, 0, 0, 2), (ln 0 false true, 0, 0, -5), (fx 8 0, 1, 0, 3)],  -- C0
    ![(ln 1 false false, 1, -3, -4), (fx 10 0, 0, 3, -2), (fx 3 0, 1, 0, 6)],  -- H0
    ![(fx 2 2, 1, 0, -6), (ln 1 false true, 1, -3, 1), (fx 10 2, 1, 3, 5)],  -- I0
    ![(fx 11 0, 0, -3, 2), (ln 0 true false, 1, 3, 4), (fx 5 0, 0, 0, -6)],  -- Ae
    ![(fx 4 2, 0, 0, 6), (fx 8 2, 0, -3, -5), (ln 0 true true, 0, 3, -1)],  -- Ce
    ![(fx 6 0, 1, -6, 0), (fx 7 0, 1, 0, 2), (ln 1 true false, 1, 6, -2)],  -- He
    ![(fx 6 1, 1, 0, -2), (fx 11 1, 1, 0, -3), (ln 1 true true, 0, 0, 5)],  -- Ie
    ![(fx 1 2, 0, 0, -3), (fx 9 0, 1, -3, -2), (fx 5 1, 0, 3, 5)],  -- E1
    ![(fx 8 1, 0, 3, 2), (fx 10 1, 1, 6, -3), (fx 12 2, 0, 3, 1)],  -- E2
    ![(fx 2 1, 1, -3, 2), (fx 9 1, 0, -6, 3), (fx 3 2, 1, -3, -5)],  -- F
    ![(fx 4 0, 1, 3, -2), (fx 7 1, 0, 0, 3), (fx 13 0, 1, -3, -1)],  -- W
    ![(fx 13 1, 0, -3, -2), (fx 13 2, 1, -6, 3), (fx 9 2, 0, -3, -1)],  -- G
    ![(fx 11 2, 1, 3, 1), (fx 12 0, 1, 3, 2), (fx 12 1, 0, 6, -3)]]  -- G2

def fopp1 (v : Fin 14) (k : Fin 3) := (tab1 v k).1
def fcol1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.1
def fa1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.2.1
def fb1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.2.2

def port1 : Fin 2 → Fin 2 → Fin 2 → Fin 14 × Fin 3 :=
  ![![![(0, 0), (1, 1)], ![(4, 1), (5, 2)]], ![![(2, 0), (3, 1)], ![(6, 2), (7, 2)]]]

def G1 : Figure where
  cp := ![1, 0]
  fopp x := fopp1 x.1 x.2
  port p := port1 p.1 (cond p.2.1 1 0) (cond p.2.2 1 0)
  cf l b := l
  cb l b := cond b 0 1
  fcol x := fcol1 x.1 x.2
  fa x := fa1 x.1 x.2
  fb x := fb1 x.1 x.2
  odd := true
  base := ![(0, 0), (1, 2)]

lemma valid1 : G1.Valid := by
          refine ⟨by constructor <;> decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def u1 (s : ℕ) (l : Fin 2) (j : ℕ) : ℤ :=
  if l = 0 then
    if j % 2 = 0 then -(6 * (s : ℤ) - 2 - 3 * ((j / 2 : ℕ) : ℤ)) else -(4 + 3 * ((j / 2 : ℕ) : ℤ))
  else
    if j % 2 = 0 then -(3 * (s : ℤ) + 4 + 3 * ((j / 2 : ℕ) : ℤ)) else -(3 * (s : ℤ) - 5 - 3 * ((j / 2 : ℕ) : ℤ))

abbrev κ1 (s : ℕ) : ℤ := (-6 * (s : ℤ) - 3)

/-! ## Tactics shared by the two figures -/

/-! ## `s` even -/

lemma currents0 (s : ℕ) (hs : 2 ≤ s) (ev : s % 2 = 0) : Currents G0 s (u0 s) (κ0 s) := by
  have e4 : (2 * s - 4) % 4 = 0 := by omega
  constructor
  case portl =>
    intro l b
    fin_cases l <;> cases b <;> (simp [rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case portr =>
    intro l b
    have a : (2 * s - 4) % 2 = 0 := by omega
    fin_cases l <;> cases b <;> (simp [rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, a]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case rail =>
    intro l b j hj
    rw [e4]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have h' : (j + 1) % 4 = 1 := by omega); (have h' : (j + 1) % 4 = 2 := by omega);
       (have h' : (j + 1) % 4 = 3 := by omega); (have h' : (j + 1) % 4 = 0 := by omega)] <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h, h'] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, flipF, overB, Figure.fig, lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega
  case rung =>
    intro l b j hj
    rw [e4]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, flipF, overB, Figure.fig, lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega

set_option maxHeartbeats 3000000 in
theorem exact0 (s : ℕ) (hs : 2 ≤ s) (ev : s % 2 = 0) :
    genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  have o : G0.odd = decide (s % 2 = 1) := by rw [ev]; rfl
  have e4 : (2 * s - 4) % 4 = 0 := by omega
  refine Two.exact G0 s hs valid0 o (u0 s) (κ0 s) (currents0 s hs ev) ?_
  intro r e lo hi
  by_cases two : s = 2
  · -- the ladders are empty: all differences are found outside them
    subst two
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = n := ⟨e.toNat, by omega⟩
    have outside : ∀ r : Fin 2, ∀ n : Fin 13, 2 ≤ n.val → ∃ y : D, G0.fcol y = r ∧
        (G0.fa y * 2 + G0.fb y - (n.val : ℤ)) % 24 = 0 := by decide +kernel
    obtain ⟨y, p, q⟩ := outside r ⟨n, by omega⟩ (show 2 ≤ n by omega)
    exact ⟨.inr y, p, Int.dvd_of_emod_eq_zero q⟩
  have h3 : 3 ≤ s := by omega
  revert r
  by_cases c0 : (e - (6)) % 3 = 0 ∧ 6 ≤ e ∧ e ≤ 6 * (s : ℤ) - 9
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 6 + 3 * (i : ℤ) :=
      ⟨((e - (6)) / 3).toNat, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i with ip | ip
    · refine of_pair _ _ _ _ _ _ (ld 0 i (lt (by omega)) false 1) (ld 1 (2 * s - 5 - i) (lt (by omega)) false 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
    · refine of_pair _ _ _ _ _ _ (ld 0 i (lt (by omega)) true 1) (ld 1 (2 * s - 5 - i) (lt (by omega)) true 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
  by_cases c1 : (e - (4)) % 3 = 0 ∧ 7 ≤ e ∧ e ≤ 3 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 4 + 3 * (i : ℤ) :=
      ⟨((e - (4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * (s - 2 - i)) (lt (by omega)) false 2) (ld 1 (2 * i) (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * (s - 2 - i)) % 4 = 0 ∨ (2 * (s - 2 - i)) % 4 = 1 ∨ (2 * (s - 2 - i)) % 4 = 2 ∨ (2 * (s - 2 - i)) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c2 : (e - (3 * (s : ℤ) + 4)) % 3 = 0 ∧ 3 * (s : ℤ) + 4 ≤ e ∧ e ≤ 6 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 4 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i + 1) (lt (by omega)) false 2) (ld 1 (2 * s - 5 - 2 * i) (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c3 : (e - (5)) % 3 = 0 ∧ 8 ≤ e ∧ e ≤ 3 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 5 + 3 * (i : ℤ) :=
      ⟨((e - (5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * s - 5 - 2 * i) (lt (by omega)) true 0) (ld 1 (2 * i - 1) (lt (by omega)) false 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i - 1) % 4 = 0 ∨ (2 * i - 1) % 4 = 1 ∨ (2 * i - 1) % 4 = 2 ∨ (2 * i - 1) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c4 : (e - (3 * (s : ℤ) + 5)) % 3 = 0 ∧ 3 * (s : ℤ) + 5 ≤ e ∧ e ≤ 6 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 5 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i) (lt (by omega)) true 0) (ld 1 (2 * s - 6 - 2 * i) (lt (by omega)) false 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 6 - 2 * i) % 4 = 0 ∨ (2 * s - 6 - 2 * i) % 4 = 1 ∨ (2 * s - 6 - 2 * i) % 4 = 2 ∨ (2 * s - 6 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  have special : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 3 * (s : ℤ) - 2 ∨ e = 3 * (s : ℤ) - 1 ∨ e = 3 * (s : ℤ) + 1 ∨ e = 3 * (s : ℤ) + 2 ∨ e = 6 * (s : ℤ) - 6 ∨ e = 6 * (s : ℤ) - 3 ∨ e = 6 * (s : ℤ) - 2 ∨ e = 6 * (s : ℤ) - 1 ∨ e = 6 * (s : ℤ) := by
    omega
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine of_pair _ _ _ _ _ _ (.inr (3, 1)) (.inr (6, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (7, 0)) (.inr (3, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 1)) (ld 1 0 (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (8, 0)) (ld 0 (2 * s - 5) (lt (by omega)) true 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show (2 * s - 5) % 4 = 0 ∨ (2 * s - 5) % 4 = 1 ∨ (2 * s - 5) % 4 = 2 ∨ (2 * s - 5) % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (ld 0 0 (lt (by omega)) false 2) (.inr (11, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (ld 1 (2 * s - 5) (lt (by omega)) false 0) (.inr (1, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show (2 * s - 5) % 4 = 0 ∨ (2 * s - 5) % 4 = 1 ∨ (2 * s - 5) % 4 = 2 ∨ (2 * s - 5) % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (12, 1)) (.inr (12, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (1, 0)) (.inr (11, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 2)) (.inr (7, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (6, 2)) (.inr (4, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (12, 0)) (.inr (10, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (1, 1)) (.inr (5, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (0, 1)) (.inr (11, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide

/-! ## `s` odd -/

lemma currents1 (s : ℕ) (hs : 3 ≤ s) (od : s % 2 = 1) : Currents G1 s (u1 s) (κ1 s) := by
  have e4 : (2 * s - 4) % 4 = 2 := by omega
  constructor
  case portl =>
    intro l b
    fin_cases l <;> cases b <;> (simp [rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case portr =>
    intro l b
    have a : (2 * s - 4) % 2 = 0 := by omega
    fin_cases l <;> cases b <;> (simp [rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, a]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case rail =>
    intro l b j hj
    rw [e4]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have h' : (j + 1) % 4 = 1 := by omega); (have h' : (j + 1) % 4 = 2 := by omega);
       (have h' : (j + 1) % 4 = 3 := by omega); (have h' : (j + 1) % 4 = 0 := by omega)] <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h, h'] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, flipF, overB, Figure.fig, lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega
  case rung =>
    intro l b j hj
    rw [e4]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, flipF, overB, Figure.fig, lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega

set_option maxHeartbeats 3000000 in
theorem exact1 (s : ℕ) (hs : 3 ≤ s) (od : s % 2 = 1) :
    genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  have o : G1.odd = decide (s % 2 = 1) := by rw [od]; rfl
  have e4 : (2 * s - 4) % 4 = 2 := by omega
  refine Two.exact G1 s (by omega) valid1 o (u1 s) (κ1 s) (currents1 s hs od) ?_
  intro r e lo hi
  revert r
  by_cases c0 : (e - (9)) % 3 = 0 ∧ 9 ≤ e ∧ e ≤ 6 * (s : ℤ) - 6
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 9 + 3 * (i : ℤ) :=
      ⟨((e - (9)) / 3).toNat, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i with ip | ip
    · refine of_pair _ _ _ _ _ _ (ld 1 i (lt (by omega)) true 1) (ld 0 (2 * s - 5 - i) (lt (by omega)) false 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
    · refine of_pair _ _ _ _ _ _ (ld 1 i (lt (by omega)) false 1) (ld 0 (2 * s - 5 - i) (lt (by omega)) true 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
  by_cases c1 : (e - (4)) % 3 = 0 ∧ 4 ≤ e ∧ e ≤ 3 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 4 + 3 * (i : ℤ) :=
      ⟨((e - (4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i + 1) (lt (by omega)) false 2) (ld 1 (2 * s - 5 - 2 * i) (lt (by omega)) false 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c2 : (e - (3 * (s : ℤ) + 4)) % 3 = 0 ∧ 3 * (s : ℤ) + 7 ≤ e ∧ e ≤ 6 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 4 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * (s - 2 - i)) (lt (by omega)) false 2) (ld 1 (2 * i) (lt (by omega)) false 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * (s - 2 - i)) % 4 = 0 ∨ (2 * (s - 2 - i)) % 4 = 1 ∨ (2 * (s - 2 - i)) % 4 = 2 ∨ (2 * (s - 2 - i)) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c3 : (e - (5)) % 3 = 0 ∧ 8 ≤ e ∧ e ≤ 3 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 5 + 3 * (i : ℤ) :=
      ⟨((e - (5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i) (lt (by omega)) true 2) (ld 1 (2 * s - 4 - 2 * i) (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 4 - 2 * i) % 4 = 0 ∨ (2 * s - 4 - 2 * i) % 4 = 1 ∨ (2 * s - 4 - 2 * i) % 4 = 2 ∨ (2 * s - 4 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c4 : (e - (3 * (s : ℤ) + 8)) % 3 = 0 ∧ 3 * (s : ℤ) + 8 ≤ e ∧ e ≤ 6 * (s : ℤ) - 1
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 8 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 8)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * s - 5 - 2 * i) (lt (by omega)) true 2) (ld 1 (2 * i + 1) (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_lad _ (by assumption), col_lad _ (by assumption)]
      rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  have special : e = 2 ∨ e = 3 ∨ e = 5 ∨ e = 6 ∨ e = 3 * (s : ℤ) - 2 ∨ e = 3 * (s : ℤ) - 1 ∨ e = 3 * (s : ℤ) + 1 ∨ e = 3 * (s : ℤ) + 2 ∨ e = 3 * (s : ℤ) + 4 ∨ e = 3 * (s : ℤ) + 5 ∨ e = 6 * (s : ℤ) - 3 ∨ e = 6 * (s : ℤ) - 2 ∨ e = 6 * (s : ℤ) := by
    omega
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine of_pair _ _ _ _ _ _ (.inr (1, 0)) (.inr (6, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (11, 1)) (.inr (1, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (7, 2)) (ld 0 0 (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (5, 0)) (.inr (2, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 1)) (.inr (11, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (5, 2)) (ld 1 0 (lt (by omega)) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (9, 2)) (.inr (13, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (9, 0)) (.inr (13, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (ld 1 0 (lt (by omega)) false 2) (.inr (4, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (8, 2)) (.inr (3, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (9, 1)) (.inr (13, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (ld 0 0 (lt (by omega)) false 2) (.inr (6, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_lad _ (by assumption)]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (0, 2)) (.inr (6, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lz, rz, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide

/-- Both parities, `s ≥ 2`. -/
theorem exact (s : ℕ) (hs : 2 ≤ s) : genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  exacts [exact0 s hs h, exact1 s (by omega) h]

end A393289.Sun

-- ===== All

/-! The genus of the complement of the path P_n for n ≡ 0, 9 (mod 12). -/

namespace A393289

open OMA.S_oeis_a393289

theorem genus_twelve_mul (s : ℕ) (hs : 1 ≤ s) : genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  by_cases a : s = 1
  · subst a
    simpa using small12
  exact Sun.exact s (by omega)

/-- The same statement in the form used by the conjecture. -/
theorem conjecture_of_twelve_dvd (n : ℕ) (hn : 12 ≤ n) (d : 12 ∣ n) :
    (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  obtain ⟨s, rfl⟩ := d
  have hs : 1 ≤ s := by omega
  have a : 9 * s ≤ 12 * s ^ 2 := by nlinarith
  rw [if_neg (by omega), genus_twelve_mul s hs]
  symm
  rw [Int.ceil_eq_iff]
  push_cast [Nat.cast_sub a]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; ring_nf; linarith
  · rw [div_le_iff₀ (by norm_num)]; ring_nf; linarith

end A393289

-- ===== Nine

/-!
# The path complement for n = 12 s + 9

An index-one current graph (Gross–Alpert 1973 describe the method): a ladder with `2 s + 1` rungs
carrying multiples of three, all currents satisfying Kirchhoff's law in `ℤ`. The explicit currents
below give a triangular embedding of `K_n - C_n`, and the handle step finishes.
-/

namespace A393289.Nine

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-! ## The abstract ladder -/

/-- A dart: column, side (`false` = top, `true` = bottom), position in the vertex. -/
abbrev D (s : ℕ) := Fin (2 * s + 1) × Bool × Fin 3

/-- The ladder closes with a twist when `s` is even. -/
def tw (s : ℕ) : Bool := decide (s % 2 = 0)

def d (s i : ℕ) (b : Bool) (k : Fin 3) : D s := (⟨i % (2 * s + 1), Nat.mod_lt _ (by omega)⟩, b, k)

/-- The other end of the edge. -/
def opp (s : ℕ) (x : D s) : D s :=
  if x.2.2 = 2 then (x.1, !x.2.1, 2)
  else if x.2.2 = 0 then
    if x.1.val = 0 then d s (2 * s) (xor x.2.1 (tw s)) 1 else d s (x.1.val - 1) x.2.1 1
  else
    if x.1.val = 2 * s then d s 0 (xor x.2.1 (tw s)) 0 else d s (x.1.val + 1) x.2.1 0

/-- Vertices rotated backwards: the last top vertex and the odd bottom vertices. -/
def flip (s i : ℕ) (b : Bool) : Bool := if b then decide (i % 2 = 1) else decide (i = 2 * s)

def turn (s : ℕ) (x : D s) : Fin 3 := if flip s x.1.val x.2.1 then 2 else 1

def rot (s : ℕ) : Perm (D s) where
  toFun x := (x.1, x.2.1, x.2.2 + turn s x)
  invFun x := (x.1, x.2.1, x.2.2 - turn s x)
  left_inv x := by
    obtain ⟨i, b, k⟩ := x
    exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv x := by
    obtain ⟨i, b, k⟩ := x
    exact Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))

lemma d_val (s i : ℕ) (b : Bool) (k : Fin 3) (h : i < 2 * s + 1) : (d s i b k).1.val = i :=
  Nat.mod_eq_of_lt h

lemma d_self (s : ℕ) (x : D s) : d s x.1.val x.2.1 x.2.2 = x := by
  obtain ⟨i, b, k⟩ := x
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.isLt)) rfl

lemma opp_two (s i : ℕ) (b : Bool) : opp s (d s i b 2) = d s i (!b) 2 := by
  unfold opp; rw [if_pos (show (d s i b 2).2.2 = 2 from rfl)]; rfl

lemma opp_zero_zero (s : ℕ) (b : Bool) : opp s (d s 0 b 0) = d s (2 * s) (xor b (tw s)) 1 := by
  unfold opp
  rw [if_neg (show (d s 0 b 0).2.2 ≠ 2 from (by decide : (0 : Fin 3) ≠ 2)),
    if_pos (show (d s 0 b 0).2.2 = 0 from rfl), if_pos (d_val s 0 b 0 (by omega))]
  rfl

lemma opp_zero (s i : ℕ) (b : Bool) (h0 : 0 < i) (h : i < 2 * s + 1) :
    opp s (d s i b 0) = d s (i - 1) b 1 := by
  unfold opp
  rw [if_neg (show (d s i b 0).2.2 ≠ 2 from (by decide : (0 : Fin 3) ≠ 2)),
    if_pos (show (d s i b 0).2.2 = 0 from rfl), if_neg (by rw [d_val s i b 0 h]; omega),
    d_val s i b 0 h]
  rfl

lemma opp_one_last (s : ℕ) (b : Bool) : opp s (d s (2 * s) b 1) = d s 0 (xor b (tw s)) 0 := by
  unfold opp
  rw [if_neg (show (d s (2 * s) b 1).2.2 ≠ 2 from (by decide : (1 : Fin 3) ≠ 2)),
    if_neg (show (d s (2 * s) b 1).2.2 ≠ 0 from (by decide : (1 : Fin 3) ≠ 0)),
    if_pos (d_val s (2 * s) b 1 (by omega))]
  rfl

lemma opp_one (s i : ℕ) (b : Bool) (h : i < 2 * s) : opp s (d s i b 1) = d s (i + 1) b 0 := by
  unfold opp
  rw [if_neg (show (d s i b 1).2.2 ≠ 2 from (by decide : (1 : Fin 3) ≠ 2)),
    if_neg (show (d s i b 1).2.2 ≠ 0 from (by decide : (1 : Fin 3) ≠ 0)),
    if_neg (by rw [d_val s i b 1 (by omega)]; omega), d_val s i b 1 (by omega)]
  rfl

lemma opp_opp (s : ℕ) (x : D s) : opp s (opp s x) = x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change opp s (opp s (d s i b k)) = d s i b k
  have xx : xor (xor b (tw s)) (tw s) = b := by cases b <;> cases tw s <;> rfl
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · by_cases h : i = 0
    · subst h
      rw [opp_zero_zero, opp_one_last, xx]
    · rw [opp_zero s i b (by omega) hi, opp_one s (i - 1) b (by omega)]
      congr 1; omega
  · by_cases h : i = 2 * s
    · subst h
      rw [opp_one_last, opp_zero_zero, xx]
    · rw [opp_one s i b (by omega), opp_zero s (i + 1) b (by omega) (by omega)]
      congr 1
  · rw [opp_two, opp_two, Bool.not_not]

def oppP (s : ℕ) : Perm (D s) := Function.Involutive.toPerm (opp s) (opp_opp s)

/-- The circuit: cross the edge, then turn at the vertex. -/
def pi (s : ℕ) : Perm (D s) := (oppP s).trans (rot s)

lemma pi_apply (s : ℕ) (x : D s) : pi s x = rot s (opp s x) := rfl

lemma rot_d (s i : ℕ) (b : Bool) (k : Fin 3) (h : i < 2 * s + 1) :
    rot s (d s i b k) = d s i b (k + if flip s i b then 2 else 1) := by
  have : turn s (d s i b k) = if flip s i b then 2 else 1 := by
    unfold turn; rw [d_val s i b k h]; rfl
  change ((d s i b k).1, (d s i b k).2.1, (d s i b k).2.2 + turn s (d s i b k)) = _
  rw [this]
  rfl

/-! ## One single circuit -/

lemma flip_top (s i : ℕ) (h : i < 2 * s) : flip s i false = false := by
  simp [flip]; omega
lemma flip_top_last (s : ℕ) : flip s (2 * s) false = true := by simp [flip]
lemma flip_even (s i : ℕ) (h : i % 2 = 0) : flip s i true = false := by simp [flip, h]
lemma flip_odd (s i : ℕ) (h : i % 2 = 1) : flip s i true = true := by simp [flip, h]

section
variable (s : ℕ) (hs : 1 ≤ s)
include hs

/-- Darts known to lie on the circuit through the first one. -/
abbrev On (x : D s) : Prop := (pi s).SameCycle (d s 0 false 0) x

omit hs in
/-- One step of the walk: cross the edge to the dart `d s i b k`, then turn. The new dart is in
column `j`, which is `i` possibly written differently. -/
lemma step {x : D s} (h : On s x) {i : ℕ} {b : Bool} {k : Fin 3} (o : opp s x = d s i b k)
    (j : ℕ) {f : Bool} (hf : flip s j b = f) (e : i = j := by omega)
    (hi : i < 2 * s + 1 := by omega) : On s (d s j b (k + if f then 2 else 1)) := by
  have p : pi s x = d s j b (k + if f then 2 else 1) := by
    rw [pi_apply, o, rot_d s i b k hi, e, hf]
  rw [← p]
  exact sameCycle_apply_right.2 h

/-- The ten darts passed while walking down two columns on the bottom side. -/
lemma block (i : ℕ) (odd : i % 2 = 1) (h3 : 3 ≤ i) (hi : i + 2 ≤ 2 * s + 1)
    (h : On s (d s i true 0)) :
    On s (d s (i - 1) true 2) ∧ On s (d s (i - 1) false 0) ∧ On s (d s (i - 2) false 2) ∧
    On s (d s (i - 2) true 1) ∧ On s (d s (i - 1) true 1) ∧ On s (d s i true 2) ∧
    On s (d s i false 0) ∧ On s (d s (i - 1) false 2) ∧ On s (d s (i - 1) true 0) ∧
    On s (d s (i - 2) true 0) := by
  have e1 : (i - 1) % 2 = 0 := by omega
  have e2 : (i - 2) % 2 = 1 := by omega
  have a1 := step s h (opp_zero s i true (by omega) (by omega)) (i - 1) (flip_even s _ e1)
  have a2 := step s a1 (opp_two s _ _) (i - 1) (flip_top s (i - 1) (by omega))
  have a3 := step s a2 (opp_zero s (i - 1) false (by omega) (by omega))
    (i - 2) (flip_top s (i - 2) (by omega))
  have a4 := step s a3 (opp_two s _ _) (i - 2) (flip_odd s _ e2)
  have a5 := step s a4 (opp_one s (i - 2) true (by omega)) (i - 1) (flip_even s (i - 1) e1)
  have a6 := step s a5 (opp_one s (i - 1) true (by omega)) i (flip_odd s i odd)
  have a7 := step s a6 (opp_two s _ _) i (flip_top s i (by omega))
  have a8 := step s a7 (opp_zero s i false (by omega) (by omega))
    (i - 1) (flip_top s (i - 1) (by omega))
  have a9 := step s a8 (opp_two s _ _) (i - 1) (flip_even s _ e1)
  have a10 := step s a9 (opp_zero s (i - 1) true (by omega) (by omega))
    (i - 2) (flip_odd s (i - 2) e2)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

/-- The opening stretch, which differs between the twisted and untwisted ladders. -/
lemma head :
    On s (d s (2 * s) true 2) ∧ On s (d s (2 * s) false 1) ∧ On s (d s 0 true 1) ∧
    On s (d s 1 true 2) ∧ On s (d s 1 false 0) ∧ On s (d s 0 false 2) ∧ On s (d s 0 true 0) ∧
    On s (d s (2 * s) false 0) ∧ On s (d s (2 * s - 1) false 2) ∧ On s (d s (2 * s - 1) true 1) ∧
    On s (d s (2 * s) true 1) ∧ On s (d s 0 false 1) := by
  have x0 : On s (d s 0 false 0) := SameCycle.refl _ _
  have o1 : (2 * s - 1) % 2 = 1 := by omega
  have e0 : (2 * s) % 2 = 0 := by omega
  -- the steps shared by both parities, as functions of their starting point
  have run1 : On s (d s 0 true 1) → On s (d s 1 true 2) ∧ On s (d s 1 false 0) ∧
      On s (d s 0 false 2) ∧ On s (d s 0 true 0) := by
    intro h
    have a1 := step s h (opp_one s 0 true (by omega)) 1 (flip_odd s 1 rfl)
    have a2 := step s a1 (opp_two s _ _) 1 (flip_top s 1 (by omega))
    have a3 := step s a2 (opp_zero s 1 false (by omega) (by omega)) 0 (flip_top s 0 (by omega))
    have a4 := step s a3 (opp_two s _ _) 0 (flip_even s 0 rfl)
    exact ⟨a1, a2, a3, a4⟩
  have run2 : On s (d s (2 * s) false 0) → On s (d s (2 * s - 1) false 2) ∧
      On s (d s (2 * s - 1) true 1) ∧ On s (d s (2 * s) true 1) := by
    intro h
    have a1 := step s h (opp_zero s (2 * s) false (by omega) (by omega))
      (2 * s - 1) (flip_top s (2 * s - 1) (by omega))
    have a2 := step s a1 (opp_two s _ _) (2 * s - 1) (flip_odd s _ o1)
    have a3 := step s a2 (opp_one s (2 * s - 1) true (by omega)) (2 * s) (flip_even s _ (by omega))
    exact ⟨a1, a2, a3⟩
  -- the four edges through the closing end of the ladder, for a given twist
  have across : ∀ t, tw s = t →
      (∀ b, opp s (d s 0 b 0) = d s (2 * s) (xor b t) 1) ∧
      (∀ b, opp s (d s (2 * s) b 1) = d s 0 (xor b t) 0) :=
    fun t e => ⟨fun b => e ▸ opp_zero_zero s b, fun b => e ▸ opp_one_last s b⟩
  by_cases par : s % 2 = 0
  · obtain ⟨z, l⟩ := across true (by simp [tw, par])
    have b1 := step s x0 (z false) (2 * s) (flip_even s _ e0)
    have b2 := step s b1 (opp_two s _ _) (2 * s) (flip_top_last s)
    have b3 := step s b2 (l false) 0 (flip_even s 0 rfl)
    obtain ⟨a1, a2, a3, a4⟩ := run1 b3
    have b4 := step s a4 (z true) (2 * s) (flip_top_last s)
    obtain ⟨c1, c2, c3⟩ := run2 b4
    have b5 := step s c3 (l true) 0 (flip_top s 0 (by omega))
    exact ⟨b1, b2, b3, a1, a2, a3, a4, b4, c1, c2, c3, b5⟩
  · obtain ⟨z, l⟩ := across false (by simp [tw, par])
    have b4 := step s x0 (z false) (2 * s) (flip_top_last s)
    obtain ⟨c1, c2, c3⟩ := run2 b4
    have b3 := step s c3 (l true) 0 (flip_even s 0 rfl)
    obtain ⟨a1, a2, a3, a4⟩ := run1 b3
    have b1 := step s a4 (z true) (2 * s) (flip_even s _ e0)
    have b2 := step s b1 (opp_two s _ _) (2 * s) (flip_top_last s)
    have b5 := step s b2 (l false) 0 (flip_top s 0 (by omega))
    exact ⟨b1, b2, b3, a1, a2, a3, a4, b4, c1, c2, c3, b5⟩

/-- The straight run along the top rail. -/
lemma rail (i : ℕ) (hi : i < 2 * s) : On s (d s i false 1) := by
  induction i with
  | zero => exact (head s hs).2.2.2.2.2.2.2.2.2.2.2
  | succ i ih =>
    exact step s (ih (by omega)) (opp_one s i false (by omega)) (i + 1) (flip_top s _ hi)

lemma turnaround : On s (d s (2 * s) false 2) ∧ On s (d s (2 * s) true 0) ∧
    On s (d s (2 * s - 1) true 0) := by
  have a1 := step s (rail s hs (2 * s - 1) (by omega)) (opp_one s (2 * s - 1) false (by omega))
    (2 * s) (flip_top_last s)
  have a2 := step s a1 (opp_two s _ _) (2 * s) (flip_even s _ (by omega))
  have a3 := step s a2 (opp_zero s (2 * s) true (by omega) (by omega))
    (2 * s - 1) (flip_odd s (2 * s - 1) (by omega))
  exact ⟨a1, a2, a3⟩

/-- Every odd column of the bottom side is reached on the way down. -/
lemma down (m : ℕ) (hm : m < s) : On s (d s (2 * s - 1 - 2 * m) true 0) := by
  induction m with
  | zero => exact (turnaround s hs).2.2
  | succ m ih =>
    have := (block s hs (2 * s - 1 - 2 * m) (by omega) (by omega) (by omega)
      (ih (by omega))).2.2.2.2.2.2.2.2.2
    rwa [show 2 * s - 1 - 2 * m - 2 = 2 * s - 1 - 2 * (m + 1) by omega] at this

lemma odd_bottom (i : ℕ) (odd : i % 2 = 1) (hi : i < 2 * s) : On s (d s i true 0) := by
  have := down s hs ((2 * s - 1 - i) / 2) (by omega)
  rwa [show 2 * s - 1 - 2 * ((2 * s - 1 - i) / 2) = i by omega] at this

lemma last_two : On s (d s 0 true 2) :=
  step s (odd_bottom s hs 1 rfl (by omega)) (opp_zero s 1 true (by omega) (by omega))
    0 (flip_even s 0 rfl)

lemma all_on (x : D s) : On s x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change On s (d s i b k)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := head s hs
  obtain ⟨t1, t2, t3⟩ := turnaround s hs
  have blk : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → _ := fun j a b c =>
    block s hs j a b c (odd_bottom s hs j a (by omega))
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  -- the block based at an odd column `j`, applied to column `i`
  have same : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j →
      On s (d s i true 2) ∧ On s (d s i false 0) := by
    intro j a b c e
    subst e
    have q := blk i a b c
    exact ⟨q.2.2.2.2.2.1, q.2.2.2.2.2.2.1⟩
  have prev : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j - 1 →
      On s (d s i true 2) ∧ On s (d s i false 0) ∧ On s (d s i true 1) ∧
      On s (d s i false 2) ∧ On s (d s i true 0) := by
    intro j a b c e
    subst e
    have q := blk j a b c
    exact ⟨q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1⟩
  have prev2 : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j - 2 →
      On s (d s i false 2) ∧ On s (d s i true 1) := by
    intro j a b c e
    subst e
    have q := blk j a b c
    exact ⟨q.2.2.1, q.2.2.2.1⟩
  by_cases c0 : i = 0
  · subst c0
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [SameCycle.refl _ _, h7, h12, h3, h6, last_two s hs]
  by_cases cl : i = 2 * s
  · subst cl
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [h8, t2, h2, h11, t1, h1]
  by_cases odd : i % 2 = 1
  · rcases hk with rfl | rfl | rfl <;> cases b
    · by_cases c1 : i = 1
      · subst c1; exact h5
      exact (same i odd (by omega) (by omega) rfl).2
    · exact odd_bottom s hs i odd (by omega)
    · exact rail s hs i (by omega)
    · by_cases c1 : i = 2 * s - 1
      · subst c1; exact h10
      exact (prev2 (i + 2) (by omega) (by omega) (by omega) (by omega)).2
    · by_cases c1 : i = 2 * s - 1
      · subst c1; exact h9
      exact (prev2 (i + 2) (by omega) (by omega) (by omega) (by omega)).1
    · by_cases c1 : i = 1
      · subst c1; exact h4
      exact (same i odd (by omega) (by omega) rfl).1
  · have q := prev (i + 1) (by omega) (by omega) (by omega) (by omega)
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [q.2.1, q.2.2.2.2, rail s hs i (by omega), q.2.2.1, q.2.2.2.1, q.1]

end

/-! ## The currents -/

/-- The two nested zigzags. -/
def j (s i : ℕ) : ℤ :=
  if i < 2 * (s / 2) then
    if i % 2 = 0 then ((i / 2 : ℕ) : ℤ) else 2 * s - ((i / 2 : ℕ) : ℤ)
  else if i = 2 * (s / 2) then ((s / 2 : ℕ) : ℤ)
  else if (i - (2 * (s / 2) + 1)) % 2 = 0 then
    -(2 * s - ((s / 2 : ℕ) : ℤ) - (((i - (2 * (s / 2) + 1)) / 2 : ℕ) : ℤ) + 1)
  else -(((s / 2 : ℕ) : ℤ) + 2 + (((i - (2 * (s / 2) + 1)) / 2 : ℕ) : ℤ))

/-- Rail currents; column `2 s + 1` is column `0` again, with the sides exchanged if twisted. -/
def a (s i : ℕ) : ℤ :=
  if i < 2 * s + 1 then 3 * j s i + 1
  else if s % 2 = 0 then -1 - (3 * j s 0 + 1) else 3 * j s 0 + 1

/-- The current leaving the vertex along a dart. -/
def cur (s : ℕ) (x : D s) : ℤ :=
  if x.2.1 then
    if x.2.2 = 0 then a s x.1.val + 1
    else if x.2.2 = 1 then -a s (x.1.val + 1) - 1
    else a s (x.1.val + 1) - a s x.1.val
  else
    if x.2.2 = 0 then -a s x.1.val
    else if x.2.2 = 1 then a s (x.1.val + 1)
    else a s x.1.val - a s (x.1.val + 1)

lemma cur_d (s i : ℕ) (h : i < 2 * s + 1) :
    cur s (d s i false 0) = -a s i ∧ cur s (d s i false 1) = a s (i + 1) ∧
    cur s (d s i false 2) = a s i - a s (i + 1) ∧ cur s (d s i true 0) = a s i + 1 ∧
    cur s (d s i true 1) = -a s (i + 1) - 1 ∧ cur s (d s i true 2) = a s (i + 1) - a s i := by
  have v : ∀ b k, (d s i b k).1.val = i := fun b k => d_val s i b k h
  have e1 : ∀ b k, (d s i b k).2.1 = b := fun _ _ => rfl
  have e2 : ∀ b k, (d s i b k).2.2 = k := fun _ _ => rfl
  unfold cur
  simp only [v, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

lemma j_zero (s : ℕ) : j s 0 = 0 := by
  unfold j; split_ifs <;> omega

lemma a_zero (s : ℕ) : a s 0 = 1 := by
  rw [a, if_pos (by omega), j_zero]; rfl

lemma a_last (s : ℕ) : a s (2 * s + 1) = if s % 2 = 0 then -2 else 1 := by
  rw [a, if_neg (by omega), j_zero]; rfl

/-- Opposite darts carry opposite currents. -/
lemma cur_opp (s : ℕ) (x : D s) : cur s (opp s x) = -cur s x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change cur s (opp s (d s i b k)) = -cur s (d s i b k)
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have main : ∀ b, cur s (d s 0 (xor b (tw s)) 0) = -cur s (d s (2 * s) b 1) := by
    intro b
    have c0 := cur_d s 0 (by omega)
    have cl := cur_d s (2 * s) (by omega)
    have z := a_zero s
    have l := a_last s
    by_cases par : s % 2 = 0
    · have t : tw s = true := by simp [tw, par]
      rw [if_pos par] at l
      cases b <;> simp only [t, Bool.false_xor, Bool.true_xor, Bool.not_true] <;> omega
    · have t : tw s = false := by simp [tw, par]
      rw [if_neg par] at l
      cases b <;> simp only [t, Bool.xor_false] <;> omega
  rcases hk with rfl | rfl | rfl
  · by_cases h : i = 0
    · subst h
      rw [opp_zero_zero]
      have := main (xor b (tw s))
      have xx : xor (xor b (tw s)) (tw s) = b := by cases b <;> cases tw s <;> rfl
      rw [xx] at this
      omega
    · rw [opp_zero s i b (by omega) hi]
      have c1 := cur_d s i hi
      have c2 := cur_d s (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at c2
      cases b <;> omega
  · by_cases h : i = 2 * s
    · subst h
      rw [opp_one_last]
      exact main b
    · rw [opp_one s i b (by omega)]
      have c1 := cur_d s i hi
      have c2 := cur_d s (i + 1) (by omega)
      cases b <;> omega
  · rw [opp_two]
    have c1 := cur_d s i hi
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- Kirchhoff's law. -/
lemma cur_sum (s : ℕ) (x : D s) : cur s x + cur s (rot s x) + cur s (rot s (rot s x)) = 0 := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change cur s (d s i b k) + cur s (rot s (d s i b k)) + cur s (rot s (rot s (d s i b k))) = 0
  rw [rot_d _ _ _ _ hi, rot_d _ _ _ _ hi]
  have c := cur_d s i hi
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> cases b <;> cases flip s i _ <;>
    simp only [Bool.false_eq_true, if_false, if_true, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 + 1 = 1 from rfl] <;> omega

lemma rot_three (s : ℕ) (x : D s) : rot s (rot s (rot s x)) = x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change rot s (rot s (rot s (d s i b k))) = d s i b k
  rw [rot_d _ _ _ _ hi, rot_d _ _ _ _ hi, rot_d _ _ _ _ hi]
  congr 1
  have : ∀ k t : Fin 3, k + t + t + t = k := by decide
  exact this _ _

/-- Every rung difference occurs. -/
lemma rung (s k : ℕ) (hs : 1 ≤ s) (h1 : 1 ≤ k) (h2 : k ≤ 2 * s + 1) :
    ∃ i < 2 * s + 1, a s (i + 1) - a s i = 3 * k ∨ a s (i + 1) - a s i = -(3 * k) := by
  by_cases c1 : k = 2 * s + 1
  · refine ⟨2 * (s / 2), by omega, Or.inr ?_⟩
    rw [a, a, if_pos (by omega), if_pos (by omega)]
    unfold j
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
    omega
  by_cases c2 : k = 2 * s - 2 * (s / 2)
  · refine ⟨2 * s, by omega, ?_⟩
    have v : j s (2 * s) = -(s + 1) := by
      unfold j
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    have w : a s (2 * s) = 3 * j s (2 * s) + 1 := by rw [a, if_pos (by omega)]
    rw [a_last, w, v]
    split <;> omega
  refine ⟨2 * s - k, by omega, ?_⟩
  rw [a, a, if_pos (by omega), if_pos (by omega)]
  unfold j
  split_ifs <;> omega

/-- Every pair `{r, -1 - r}` is met by the rails. -/
lemma rails (s r : ℕ) (h : r ≤ 2 * s) :
    ∃ i < 2 * s + 1, j s i = r ∨ j s i = -1 - r := by
  by_cases c1 : r < s / 2
  · refine ⟨2 * r, by omega, Or.inl ?_⟩
    unfold j; rw [if_pos (by omega), if_pos (by omega)]; omega
  by_cases c2 : r = s / 2
  · refine ⟨2 * (s / 2), by omega, Or.inl ?_⟩
    unfold j; rw [if_neg (by omega), if_pos rfl]; omega
  by_cases c3 : 2 * s - s / 2 < r
  · refine ⟨2 * (2 * s - r) + 1, by omega, Or.inl ?_⟩
    unfold j; rw [if_pos (by omega), if_neg (by omega)]; omega
  by_cases c4 : s < r
  · refine ⟨2 * (s / 2) + 1 + 2 * (2 * s - s / 2 - r), by omega, Or.inr ?_⟩
    unfold j; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · refine ⟨2 * (s / 2) + 2 + 2 * (r - s / 2 - 1), by omega, Or.inr ?_⟩
    unfold j; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-- Every nonzero integer of absolute value at most `6 s + 3` is a current. -/
lemma cur_surj (s : ℕ) (hs : 1 ≤ s) (z : ℤ) (h0 : z ≠ 0) (h1 : -(6 * s + 3) ≤ z)
    (h2 : z ≤ 6 * s + 3) : ∃ x : D s, cur s x = z := by
  have neg : ∀ w : ℤ, (∃ x : D s, cur s x = w) → ∃ x : D s, cur s x = -w := by
    rintro w ⟨x, rfl⟩
    exact ⟨opp s x, cur_opp s x⟩
  have one : ∀ w : ℤ, w % 3 = 1 → -(6 * s + 2) ≤ w → w ≤ 6 * s + 1 → ∃ x : D s, cur s x = w := by
    intro w m l u
    set t := w / 3 with ht
    obtain ⟨r, hr, e⟩ : ∃ r : ℕ, r ≤ 2 * s ∧ (t = r ∨ t = -1 - r) := by
      by_cases c : 0 ≤ t
      · exact ⟨t.toNat, by omega, Or.inl (by omega)⟩
      · exact ⟨(-1 - t).toNat, by omega, Or.inr (by omega)⟩
    obtain ⟨i, hi, q⟩ := rails s r hr
    have c := cur_d s i hi
    have ai : a s i = 3 * j s i + 1 := by rw [a, if_pos hi]
    by_cases same : j s i = t
    · have := neg _ ⟨d s i false 0, c.1⟩
      rw [neg_neg, ai, same] at this
      rwa [show w = 3 * t + 1 by omega]
    · have := neg _ ⟨d s i true 0, c.2.2.2.1⟩
      rw [ai] at this
      rwa [show w = -(3 * j s i + 1 + 1) by omega]
  have m : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases m with m | m | m
  · obtain ⟨k, k1, k2, e⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * s + 1 ∧ (z = 3 * k ∨ z = -(3 * k)) := by
      by_cases c : 0 ≤ z
      · exact ⟨(z / 3).toNat, by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨(-z / 3).toNat, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨i, hi, q⟩ := rung s k hs k1 k2
    have c := cur_d s i hi
    have base : ∃ x : D s, cur s x = a s (i + 1) - a s i := ⟨_, c.2.2.2.2.2⟩
    by_cases same : a s (i + 1) - a s i = z
    · rwa [same] at base
    · have := neg _ base
      rwa [show -(a s (i + 1) - a s i) = z by omega] at this
  · exact one z m (by omega) (by omega)
  · have := neg _ (one (-z) (by omega) (by omega) (by omega))
    rwa [neg_neg] at this

/-! ## The embedding -/

theorem exact_nine (s : ℕ) (hs : 1 ≤ s) : genus (12 * s + 9) = 12 * s ^ 2 + 9 * s + 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = 12 * s + 9 := ⟨_, rfl⟩
  rw [← hn]
  have : NeZero n := ⟨by omega⟩
  -- the current of a dart is read in `Z_n`, multiplied by `-2`
  let f : D s → ZMod n := fun x => ((-2 * cur s x : ℤ) : ZMod n)
  have fopp : ∀ x, f (opp s x) = -f x := fun x => by
    simp only [f, cur_opp]; push_cast; ring
  have fsum : ∀ x, f x + f (rot s x) + f (rot s (rot s x)) = 0 := fun x => by
    have h := congrArg (fun w : ℤ => ((-2 * w : ℤ) : ZMod n)) (cur_sum s x)
    simp only [mul_add, mul_zero, Int.cast_add, Int.cast_zero] at h
    exact h
  have fsurj : ∀ z : ZMod n, z ≠ 0 → z ≠ 1 → z ≠ -1 → ∃ x, f x = z := by
    intro z z0 z1 zm
    have hv : ((z.val : ℕ) : ZMod n) = z := ZMod.natCast_zmod_val z
    have hlt : z.val < n := ZMod.val_lt z
    have v0 : z.val ≠ 0 := fun e => z0 (by rw [← hv, e, Nat.cast_zero])
    have v1 : z.val ≠ 1 := fun e => z1 (by rw [← hv, e, Nat.cast_one])
    have vm : z.val ≠ n - 1 := fun e => zm (by
      rw [← hv, e, Nat.cast_sub (by omega), ZMod.natCast_self]; simp)
    obtain ⟨w, w0, l, u, e⟩ : ∃ w : ℤ, w ≠ 0 ∧ -(6 * s + 3 : ℤ) ≤ w ∧ w ≤ 6 * s + 3 ∧
        (-2 * w = z.val ∨ -2 * w = z.val - n) := by
      rcases Nat.even_or_odd' z.val with ⟨t, h | h⟩
      · exact ⟨-t, by omega, by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨(6 * s + 4 : ℤ) - t, by omega, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨x, hx⟩ := cur_surj s hs w w0 l u
    refine ⟨x, ?_⟩
    simp only [f, hx]
    rcases e with e | e <;> rw [e] <;> simp [hv]
  have card : Fintype.card (D s) = 1 * (n - 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have := exact_of_current_graph n 1 (by omega) (one_dvd _) (oppP s) (rot s) f (fun _ => 0)
    (opp_opp s) (rot_three s) fopp fsum (fun _ => rfl) (fun _ => Subsingleton.elim _ _)
    (fun _ z a b c => (fsurj z a b c).imp fun _ h => ⟨Subsingleton.elim _ _, h⟩) card
    (fun x y _ => (all_on s hs x).symm.trans (all_on s hs y))
    (12 * s ^ 2 + 9 * s + 1)
    (by rw [show (n : ℤ) = 12 * s + 9 by exact_mod_cast hn]; push_cast; ring)
  omega

end A393289.Nine

-- ===== NineAll

/-! All `n ≡ 9 (mod 12)`: the general ladder plus the case `n = 9`. -/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

def tab9 : Fin 9 → List (Fin 9) :=
  ![[6, 4, 7, 3, 5, 2],
    [7, 5, 8, 4, 6, 3],
    [8, 6, 0, 5, 7, 4],
    [0, 7, 1, 6, 8, 5],
    [1, 8, 2, 7, 0, 6],
    [2, 0, 3, 8, 1, 7],
    [3, 1, 4, 0, 2, 8],
    [4, 2, 5, 1, 3, 0],
    [5, 3, 6, 2, 4, 1]]

instance : DecidableRel (adjc 9) := fun u v => by unfold adjc adj; infer_instance

theorem small9 : genus 9 = 2 := by
  have nd : ∀ v, (tab9 v).Nodup ∧ 2 ≤ (tab9 v).length := by decide +kernel
  have sp : ∀ v, (tab9 v).formPerm.support = (tab9 v).toFinset := fun v => by
    refine List.support_formPerm_of_nodup _ (nd v).1 (fun x e => ?_)
    have := (nd v).2
    rw [e] at this
    simp at this
  have mem : ∀ v u, u ∈ tab9 v ↔ adjc 9 v u := by decide +kernel
  have tri : ∀ u v, adjc 9 u v →
      (tab9 ((tab9 v).formPerm u)).formPerm v = u ∧
      (tab9 u).formPerm ((tab9 v).formPerm u) = v := by decide +kernel
  exact exact_of_cycle_triangulation (n := 9) (by norm_num) (fun v => (tab9 v).formPerm)
    (fun v => List.isCycle_formPerm (nd v).1 (nd v).2)
    (fun v u => by rw [sp, List.mem_toFinset]; exact mem v u) tri 1 (by norm_num)

theorem genus_nine_mod (s : ℕ) : genus (12 * s + 9) = 12 * s ^ 2 + 9 * s + 2 := by
  by_cases h : s = 0
  · subst h
    simpa using small9
  exact Nine.exact_nine s (by omega)

theorem conjecture_of_mod_nine (n : ℕ) (h : n % 12 = 9) :
    (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 12 * s + 9 := ⟨n / 12, by omega⟩
  rw [if_neg (by omega), genus_nine_mod]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; ring_nf; linarith
  · rw [div_le_iff₀ (by norm_num)]; ring_nf; linarith

end A393289

theorem OMA.previous_bound : OMA.R_oeis_a393289_R1.H1 := by
  refine ⟨A393289.genus_ten, ?_⟩
  intro n hn h
  rcases h with h | h
  · have e := A393289.conjecture_of_twelve_dvd n (by omega) (Nat.dvd_of_mod_eq_zero h)
    rw [if_neg (by omega)] at e
    exact e.le
  · have e := A393289.conjecture_of_mod_nine n h
    rw [if_neg (by omega)] at e
    exact e.le
end

section

/-! Finite certificates for the path complements in OEIS A393289.
We check an inverse for each row of the rotation and a decreasing rank away
from a designated neighbor. Each candidate face is witnessed by a dart with
uniquely minimal source vertex on a closed walk of length three or four.
Sorting these representatives proves they belong to distinct face orbits.

The face files are derived from the cycle-complement embeddings published
with arXiv:2612.38167v1. See the accompanying transformation log and replay
script. We use the quotient, counting, and parity lemmas of @L-sky's R1.
-/

open OMA.R_oeis_a393289_R1
open OMA.S_oeis_a393289
namespace PathFinite

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allB n p

theorem allB_get {n : ℕ} {p : ℕ → Bool} (H : allB n p = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at H
    by_cases e : i = n
    · exact e.symm ▸ H.1
    · exact ih H.2 (by omega)

structure Data where
  nxt : ℕ → ℕ → ℕ
  pre : ℕ → ℕ → ℕ
  start : ℕ → ℕ
  rank : ℕ → ℕ → ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ

def edge (i j : ℕ) : Prop := i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i
instance (i j : ℕ) : Decidable (edge i j) := by unfold edge; infer_instance

theorem adj_iff {n : ℕ} (i j : Fin n) : adj n i j ↔ edge i j := by
  simp [adj,edge,Fin.ext_iff]

def rowCheck (d : Data) (n i j : ℕ) : Prop :=
  d.nxt i j < n ∧ d.pre i (d.nxt i j) = j ∧
  (if edge i j then d.nxt i j ≠ j ∧ edge i (d.nxt i j) ∧
    (j = d.start i ∨ d.rank i (d.nxt i j) < d.rank i j)
   else d.nxt i j = j)

instance (d : Data) (n i j : ℕ) : Decidable (rowCheck d n i j) := by
  unfold rowCheck; infer_instance

def key (d : Data) (n l : ℕ) : ℕ := n * d.src l + d.dst l

def closed (d : Data) (i j : ℕ) : Prop :=
  let k := d.nxt j i
  let u := d.nxt k j
  i < j ∧ i < k ∧
  ((u = i ∧ d.nxt u k = j) ∨ (i < u ∧ d.nxt u k = i ∧ d.nxt (d.nxt u k) u = j))

instance (d : Data) (i j : ℕ) : Decidable (closed d i j) := by
  unfold closed; dsimp; infer_instance

def faceCheck (d : Data) (n l : ℕ) : Prop :=
  (l = 0 ∨ key d n (l-1) < key d n l) ∧
  d.src l < n ∧ d.dst l < n ∧ edge (d.src l) (d.dst l) ∧ closed d (d.src l) (d.dst l)

instance (d : Data) (n l : ℕ) : Decidable (faceCheck d n l) := by
  unfold faceCheck; infer_instance

def accept (d : Data) (n f : ℕ) : Bool :=
  (allB n fun i => (decide (d.start i < n ∧ edge i (d.start i))) &&
                    allB n fun j => decide (rowCheck d n i j)) &&
  (allB f fun l => decide (faceCheck d n l))

variable {d : Data} {n f : ℕ}

structure Valid (d : Data) (n f : ℕ) : Prop where
  root (i : Fin n) : d.start i < n ∧ edge i (d.start i)
  row (i j : Fin n) : rowCheck d n i j
  face (l : Fin f) : faceCheck d n l

theorem accept_valid (h : accept d n f = true) : Valid d n f := by
  rw [accept, Bool.and_eq_true] at h
  constructor
  · intro i
    have A := allB_get h.1 i i.isLt
    rw [Bool.and_eq_true] at A
    exact of_decide_eq_true A.1
  · intro i j
    have A := allB_get h.1 i i.isLt
    rw [Bool.and_eq_true] at A
    exact of_decide_eq_true (allB_get A.2 j j.isLt)
  · intro l
    exact of_decide_eq_true (allB_get h.2 l l.isLt)

namespace Valid
variable (h : Valid d n f)

def go (i j : Fin n) : Fin n := ⟨d.nxt i j, (h.row i j).1⟩

theorem inj (i : Fin n) : Function.Injective (h.go i) := by
  intro j k eq
  have e : d.nxt i j = d.nxt i k := congrArg Fin.val eq
  apply Fin.ext
  exact (h.row i j).2.1.symm.trans ((congrArg (d.pre i) e).trans (h.row i k).2.1)

noncomputable def σ (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (h.go i) (Finite.injective_iff_bijective.mp (h.inj i))

theorem moved (i j : Fin n) : h.σ i j ≠ j ↔ edge i j := by
  have H := (h.row i j).2.2
  change h.go i j ≠ j ↔ _
  by_cases e : edge i j
  · rw [if_pos e] at H
    exact iff_of_true (fun a => H.1 (congrArg Fin.val a)) e
  · rw [if_neg e] at H
    exact iff_of_false (fun a => a (Fin.ext H)) e

theorem reach (i j : Fin n) (ej : edge i j) :
    Equiv.Perm.SameCycle (h.σ i) ⟨d.start i,(h.root i).1⟩ j := by
  suffices ∀ b : ℕ, ∀ j : Fin n, d.rank i j < b → edge i j →
      Equiv.Perm.SameCycle (h.σ i) ⟨d.start i,(h.root i).1⟩ j from
    this (d.rank i j + 1) j (Nat.lt_succ_self _) ej
  intro b
  induction b with
  | zero => intros; omega
  | succ b ih =>
    intro v hv ev
    have A := (h.row i v).2.2
    rw [if_pos ev] at A
    rcases A.2.2 with r | r
    · have vv : v = ⟨d.start i,(h.root i).1⟩ := Fin.ext r
      rw [vv]
    · apply Equiv.Perm.sameCycle_apply_right.mp
      exact ih (h.σ i v) (show d.rank i (d.nxt i v) < b by omega) A.2.1

theorem rotation : IsRot n h.σ := by
  intro i
  constructor
  · refine ⟨⟨d.start i,(h.root i).1⟩, (h.moved i _).2 (h.root i).2, ?_⟩
    intro j ej
    exact h.reach i j ((h.moved i j).1 ej)
  · ext j
    simp only [Equiv.Perm.mem_support,Finset.mem_filter,Finset.mem_univ,true_and,
      h.moved,adj_iff]

def dart (l : Fin f) : Dart n :=
  ⟨(⟨d.src l,(h.face l).2.1⟩, ⟨d.dst l,(h.face l).2.2.1⟩),
    (adj_iff _ _).2 (h.face l).2.2.2.1⟩

theorem uniq : Function.Injective h.dart := by
  have H : StrictMono (fun l : Fin f => key d n l) := by
    cases f
    · intro i; exact Fin.elim0 i
    apply Fin.strictMono_iff_lt_succ.mpr
    intro l
    have A := (h.face l.succ).1
    simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, false_or] at A
    exact A
  intro a b e
  apply H.injective
  have I : d.src a = d.src b := congrArg (fun p : Dart n => p.val.1.val) e
  have J : d.dst a = d.dst b := congrArg (fun p : Dart n => p.val.2.val) e
  simp only [key, I, J]

theorem sigma_nat (i j : Fin n) : (h.σ i j).val = d.nxt i j := rfl

theorem short_orbit {α : Type} (F : Equiv.Perm α) (p : α) (L : ℕ)
    (hp : (F ^ L) p = p) (m : ℕ) : (F ^ m) p = (F ^ (m % L)) p := by
  have A (u : ℕ) : (F ^ (L*u)) p = p := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp, ih]
  calc
    _ = (F ^ (m%L + L*(m/L))) p := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, Equiv.Perm.mul_apply, A]

theorem unique_min (F : Equiv.Perm (Dart n))
    (hF : ∀ p, (F p).1 = (p.1.2, h.σ p.1.2 p.1.1))
    (p q : Dart n) (hp : closed d p.1.1 p.1.2) (hcycle : F.SameCycle p q) :
    p = q ∨ p.1.1.val < q.1.1.val := by
  have S (x : Dart n) : (F x).1.1.val = x.1.2.val := by rw [hF]
  have T (x : Dart n) : (F x).1.2.val = d.nxt x.1.2 x.1.1 := by rw [hF]; rfl
  obtain ⟨m,rfl⟩ := hcycle.exists_nat_pow_eq
  unfold closed at hp
  obtain ⟨A,B,C⟩ := hp
  rcases C with C | C
  · have e : (F ^ 3) p = p := by
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, S, T]
      · exact C.1
      · exact C.2
    rw [short_orbit F p 3 e]
    have H : m%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases m%3
    · left; simp
    · right; simpa only [pow_one, S] using A
    · right; simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, S, T] using B
  · have e : (F ^ 4) p = p := by
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, S, T]
      · exact C.2.1
      · exact C.2.2
    rw [short_orbit F p 4 e]
    have H : m%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases m%4
    · left; simp
    · right; simpa only [pow_one, S] using A
    · right; simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, S, T] using B
    · right; simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, S, T] using C.1

theorem lower : f ≤ faces n h.σ := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨F,hF⟩ := exists_face h.σ h.rotation
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, h.σ p.1.2 p.1.1)
  have hr : ∀ p q, r p q ↔ q = F p := by
    intro p q
    rw [Subtype.ext_iff, hF]
  have injQ : Function.Injective (fun l : Fin f => Quot.mk r (h.dart l)) := by
    intro a b e
    have ab := (quot_mk_eq_iff F r hr (h.dart a) (h.dart b)).1 e
    apply h.uniq
    rcases h.unique_min F hF _ _ (h.face a).2.2.2.2 ab with H | H
    · exact H
    rcases h.unique_min F hF _ _ (h.face b).2.2.2.2 ab.symm with J | J
    · exact J.symm
    · omega
  simpa only [Nat.card_fin, faces, r] using Nat.card_le_card_of_injective _ injQ

include h in
theorem upper (hn : 8 ≤ n) {g : ℤ}
    (hg : 4 - 4*g ≤ 2*(n:ℤ) - (((n-1)*(n-2):ℕ):ℤ) + 2*f) : (genus n : ℤ) ≤ g := by
  obtain ⟨k,hk,t,ht⟩ := parity h.σ hn h.rotation
  have h3 := three_mul_faces_le h.σ h.rotation
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n h.σ ≤ k + 2 := by omega
  let G := (k + 2 - (n + faces n h.σ)) / 2
  have hev : 2 * G + (n + faces n h.σ) = k + 2 := by unfold G; omega
  have hg0 : genus n ≤ G := by
    apply Nat.sInf_le
    exact ⟨h.σ,h.rotation,by omega⟩
  have := h.lower
  omega

end Valid
end PathFinite
end

section

open OMA.S_oeis_a393289
namespace PathFinite

def inverseRow (w n r i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let t := (r >>> (w*(n*i+j))) % (2^w)
    let rest := inverseRow w n r i j
    if t = n-1 then rest else rest + (j <<< (w*t))

def inverseTable (w n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => inverseTable w n r i + (inverseRow w n r i n <<< (w*n*i))

def repRow (n w mask h : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | j+1, v =>
    let rest := repRow n w mask h j v
    let k := n*h+j
    if (mask >>> k) % 2 = 1 then (rest <<< (2*w)) + k else rest

def repTable (n w mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => repRow n w mask i n (repTable n w mask i)

def lite (n f w r mask : ℕ) : Data :=
  let rank := fun i j => (r >>> (w*(n*i+j))) % (2^w)
  let read := fun i j => (inverseTable w n r n >>> (w*(n*i+j))) % (2^w)
  let deg := fun i => if i = 0 ∨ i+1 = n then n-2 else n-3
  let rep := fun l => (repTable n w mask n >>> (2*w*(f-1-l))) % (2^(2*w))
  { start i := read i 0
    rank := rank
    nxt i j := if rank i j = n-1 then j else
               read i (if rank i j = 0 then deg i - 1 else rank i j - 1)
    pre i j := if rank i j = n-1 then j else read i ((rank i j+1)%deg i)
    src l := rep l / n
    dst l := rep l % n }

def cert8 : Data := lite 8 13 3
  0xfd52e0ffb8885ff6602fff1085ffd06a1ff84e11ff88d63f
  0x2090b8fc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid8 : accept cert8 8 13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case8 : (genus 8 : ℤ) ≤ ⌈(((8 : ℚ)^2-9*8+14)/12)⌉ :=
  (accept_valid valid8).upper (by decide) (by norm_num)

def cert11 : Data := lite 11 30 4
  0xaa752841360aaa631752404aaa136275046aaa257130537aaa164201725aaa364031527aaa460725164aaa303517462aaa051462730aaa358174620aa
  0x2002803c1dc3fc7fc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid11 : accept cert11 11 30 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case11 : (genus 11 : ℤ) ≤ ⌈(((11 : ℚ)^2-9*11+14)/12)⌉ :=
  (accept_valid valid11).upper (by decide) (by norm_num)

def cert13 : Data := lite 13 43 4
  0xcc32a19468570ccc75392614809ccc57381426016ccc28473950174ccc29658309248ccc36715041683ccc95720364815ccc92707392451ccc86079524361ccc80583179264ccc01748536920ccc269a3174850cc
  0x1000402900a403f07dc3ff1ffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid13 : accept cert13 13 43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case13 : (genus 13 : ℤ) ≤ ⌈(((13 : ℚ)^2-9*13+14)/12)⌉ :=
  (accept_valid valid13).upper (by decide) (by norm_num)

def cert14 : Data := lite 14 52 4
  0xdd92618b53a470ddda74162835903ddd16497a258071ddd85936a42063addd84729150a429ddd81753605a428ddd917360196384ddd52a7052974a3ddd1680851963a2ddd74039415862addd708246a35179ddd028573a14690ddda526194b8370dd
  0x40020006006a03c40fd03df0ffe3ffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid14 : accept cert14 14 52 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case14 : (genus 14 : ℤ) ≤ ⌈(((14 : ℚ)^2-9*14+14)/12)⌉ :=
  (accept_valid valid14).upper (by decide) (by norm_num)

def cert15 : Data := lite 15 60 4
  0xeec396b74185a20eee627a53b914801eee482a759b6302aeee47b1695830692eeeb4817a53048a6eee3b2951706a581eee39b274092714aeeeb86350a42b518eee69370b6485271eee93a0628a59174eeeb307b15a69284eee3047925b368a1eee0a73928415b60eee6973a1b425c80ee
  0x1000900188018c057c0bec1f7c3ffc7ffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid15 : accept cert15 15 60 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case15 : (genus 15 : ℤ) ≤ ⌈(((15 : ℚ)^2-9*15+14)/12)⌉ :=
  (accept_valid valid15).upper (by decide) (by norm_num)

def cert16 : Data := lite 16 69 4
  0xffc37586d4b192a0fff459c271b368a07fff25a36c8b194037fffc1a5268b490486fff351b927ca0a641fff93b8c2750619c7fff4b285a30a3869bfff4c251701725c39fff4b86a04c15836bfff2a790574a9261bfffc380c938514a62fffb707ac3b284951fff60a749163c825bfff0c46825b7a1390fffb648d971c52a30ff
  0x8000a800a00095003b007e40dfa0fef0fff8fffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid16 : accept cert16 16 69 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case16 : (genus 16 : ℤ) ≤ ⌈(((16 : ℚ)^2-9*16+14)/12)⌉ :=
  (accept_valid valid16).upper (by decide) (by norm_num)

def cert17 : Data := lite 17 79 5
  0x108152e1186d22d01530e08420b48588195a2328e403210804eb1a1a6508a92018a8420248504334eb194012aa1082cc260ce9235002b523842044314132c470248a2b61081983588e1401644346c8420a3092129c034158232e108052d510e0114274b1438420b235060202a231223361080d67280485848d514e98420660c0d3244a6110138e1081560195043094d584ec84209021661848d51c492b2108018609148688e51ad208420d488ce404ab1a8ec20210
  0x6000230005400a800260016b00ebc0def07efc3fff1fffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid17 : accept cert17 17 79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case17 : (genus 17 : ℤ) ≤ ⌈(((17 : ℚ)^2-9*17+14)/12)⌉ :=
  (accept_valid valid17).upper (by decide) (by norm_num)

def cert18 : Data := lite 18 90 5
  0x8c5447258233c2b3b468282318aca1231c249d481b4c02c6310984a1ad046a5cc381478c62c199a51110e585203b1d18c5aa098891a0455814e496318888d19c2c32d005988d2c6311a5cc128e140047521a48c6291b8ab099803848a72cb18c583325a2400292184a6163189dcb40da0719022302d5c63129d434816462446505a88c6233b8a0491033396d504b18c4ec101472852d5904c322318b8606a02c1acee224aa1463130123539883104b684a78c6205144b30dc74b424620118c4a9605681b94623ce268231
  0x800028001000030003840007802cd00d1a03edc0fed83b7f0fffe3fffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid18 : accept cert18 18 90 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case18 : (genus 18 : ℤ) ≤ ⌈(((18 : ℚ)^2-9*18+14)/12)⌉ :=
  (accept_valid valid18).upper (by decide) (by norm_num)

def cert19 : Data := lite 19 102 5
  0x129412f3344b41027515c3602529182a6392369de542c4400652909633b5ea619c54910028e529394149982411677b40478e529092d3a8cb404ae600c372e52920897b4a13894c02d233125291da8705e5509806a0cf50e529092e3ac816140b3346928a52905c461de8501a70b0692aa52911c27ad06021a232c2e63e52928871a4a07b10d2a46e39252909660a80608d2c3bc482b6529114e5812b3a8af0910668a529386c02cc36bd4e4942c38a52911002194d19caf0b9226225292c0c22025125a61adea71e5290189099c5589aa391e818252908e3819697b48c0a14570252
  0x40000000010000000000c00050002780073c019b802ef006bf40defc1ffdc3fffc7fffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid19 : accept cert19 19 102 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case19 : (genus 19 : ℤ) ≤ ⌈(((19 : ℚ)^2-9*19+14)/12)⌉ :=
  (accept_valid valid19).upper (by decide) (by norm_num)

def cert20 : Data := lite 20 113 5
  0x9cc504b144799a82c4e11adc09ce6b13d100b94538dac498805ce732bc2e4088d49e0c50cc050e739850d5c08e2a4c27b0e07a8739cdc65a0900a5a561c403b5709ce6c4b8c22854f2206050a075ce736bcae199840a5007846538a739a984725a8819603c166790539cda153069715007b501331249ce6a815cb11c60221e77158254e7332c2d4c0601158a09deb83a739a06d490c01352581d83504d39cc8b439e00a0c24c06b2a88f9ce6c734e04ac2d2888f1aa0874e7331d80829eb230c3434ae38a739852013c686160169dc9229739ccc04b0462214538c2d5bdd09ce6068ca93050f641c23914b04e7312de5411cc51a2938e0168273
  0x80000440001800024000980001b400b2600daf00b7d807f7c0f9fa0fdfe0ffff8ffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid20 : accept cert20 20 113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case20 : (genus 20 : ℤ) ≤ ⌈(((20 : ℚ)^2-9*20+14)/12)⌉ :=
  (accept_valid valid20).upper (by decide) (by norm_num)

def cert22 : Data := lite 22 140 5
  0xad5710bd456912234e0764903702b5aa14e3c8a36984c8a60478560356b5584e9130917a9b228d107014ead6a67c487605025b6492c06091855ad489605f170d476a20b280af936b5aa62c8202b2284770cc0831eb3d6b50922d120692c9ca300c18b469ad6a77a8b0121849396060caa71a55ad4e2885106912f580668a24978ab5ab4ea805c5591802bc4b3b8916d6b54418a08cd24816f4c98671603ad6b10a0476a88032da984867229f5ad4458a02c7002e5c1474b2466c6b5aa08228de05c06a730af41132356b5884ed1014509890745923896fad6a34b5008222173082796466a8f5ad52b181251a9b00b08613d6893ab5a9e203b44f2b861828c492e28656b5481d280ce9208cd0be2b4154cad6a04308a69dd04c8511aca179815ad54134525689889c08b79e4e182b5
  0x30000000000200000c40000680030c000926000edc00bbe003fc300beda03eef40fff682ffff0ffffe3ffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid22 : accept cert22 22 140 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case22 : (genus 22 : ℤ) ≤ ⌈(((22 : ℚ)^2-9*22+14)/12)⌉ :=
  (accept_valid valid22).upper (by decide) (by norm_num)

def cert23 : Data := lite 23 154 5
  0x16b126aa20c1889c782e491958f682d6b30d09a5a351c4e8a1727942402ad6b1e4e0962860e6680969691e070ed6b35721291009a6f230a74c40460ad6b44d24856e50e653bdb04002e90ad6b24f32b1116c1637a8860302f1a6d6b20933362592c47829c022e6788ad6b3d4e1a4cc940a16a0132b0cf442d6b486722dc15444d48088144c1832d6b352578dcb9aa4703d7234c81642d6b25a8129d1394604b64b7104781ad6b3c6c2cc314280f3a6648ba1232ed6b304a08ca8681a8099622452c82ad6b0e6f395d2021aa0a5d012e26796d6b49833cc80415470bda4125868bad6b4a131ac0b2a08a8b13379a070bad6b0e4d1006a121c74bd90206655cad6b44cd038ef48cd26c4309910c2aad6b0960419cb2c9b380d4f2312188ad6b1c0c9c4e448dd0321b2585e2516d6b02614c466540a23c96f621c4682d6b3028991a23adc3849342aa2f302d6
  0x200000000000000000900000180007000004040010f8001a3c007f0c00db7401f2f403fccc07fd780beffc17fffc3ffffc7ffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid23 : accept cert23 23 154 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case23 : (genus 23 : ℤ) ≤ ⌈(((23 : ℚ)^2-9*23+14)/12)⌉ :=
  (accept_valid valid23).upper (by decide) (by norm_num)

def cert25 : Data := lite 25 183 5
  0x18c517582465135e85498724c31b38c0c631123c2a9392caa26b19db011a8501318c0e8d5be293cc5592a05621c130173c631179245ab86c3a9a9151018180681f18c48941352144dd1532ab28de03a9b0c63027ae48751851d42934e2401aa37b318c442a81cab935132504e481467b071c630b385b59960993902250087aa0d89718c04d2138954cd835d0e07484c4c6adc630451e0128e6f3510b02e700b52595718c1e8463c6e1450a3022d119502d488c630b9b8e963c3490c070bd757194da4b18c12082b12388a60930d12ba6152164c6315834744bce2055218ac4c9a86d3bf18c15d4240c8901e4a41ab4153570e61c6311389523300f2cd2488e413d10e53318c55a658a0060d463860d5a66888a45c6314712af049b150ea5a2182725f330718c1167802a97a02a740543ae2d9b246c6303290014518b1264434eae2b4678ab18c3e000b6351224384d2451cab3328fc630e020b55c94c8ba69392868342f10f18c00c14b844930ef8a20b68cb355680c630e5060caa4b24448b308f3b51a378318
  0x10000000000000000000000000a0000015000000800001a00000f800098b0003740003a8e0007eb000aedf0071fd401fdff01ffcfc0affff06ffff43fffff1fffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid25 : accept cert25 25 183 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case25 : (genus 25 : ℤ) ≤ ⌈(((25 : ℚ)^2-9*25+14)/12)⌉ :=
  (accept_valid valid25).upper (by decide) (by norm_num)

def cert26 : Data := lite 26 200 5
  0xce5732ba4fab6e9a3223458c4140e150339cd2ca4102d7b22670e70a952259e406e73954c2540936932a622e9178e0770069ce7262364fa1c537155042c358d98018599ce6479c5a8354aeb2c44825f45014678b39ca48b6861440e71730f62caa01b6c2a67399d50b324813c55063cae9004a61603ce72e9be3522db63a641a20c09d986721f9ce562a16291c941254ed801a68124c8a339c9ece28923aae6f0d14008e468d50d9e73959c9048a967158a781890d4d699dc8ce731141a4a3e4550d602b1e64ba4820699ce5568b45038e755824e9918a154b119f39ca1740bcd0b352021ea98ac6a720d4867390b6d261453782051d554b12685b82dce72793e2648980a29c908ccd930b338ad9ce6088bea4582711a48f3068a93602aaf39c9ecc438a08485388ead2ac9455826467393a5ec7026e416425bec30d4ed8d0cace72c4c0806123678cb443a66a9c4b48559ce60d902a7648618590d9912ea196553f39cc4404324fa34a27586b204d53c1319e739502c4404cd1c8f45bd458258e9c6a2ce720a9e836bd625165644131330249b819ce42585cd27d08c145aa438f548ed358339
  0x10000020000000800000980000280000065000085800024980005378000f610001bf4003d7b000feba00370ff0047ffe03e3ffc0ffbfd81fffff0fffffe3fffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid26 : accept cert26 26 200 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case26 : (genus 26 : ℤ) ≤ ⌈(((26 : ℚ)^2-9*26+14)/12)⌉ :=
  (accept_valid valid26).upper (by decide) (by norm_num)

def cert27 : Data := lite 27 216 5
  0x1ad30d1a34f7a91d62c9e11ab0884d691035ad38b642e2a9c02365c9413d323d5a601b5ad5d255d8928291574d836d04f38620b4f5ad2cf50c5851ddaa341122244fa38159075ad1d62ba1af250d32a603b298e8829043b5ad5c73690e993cc15d845ac58a01e08b4f5ad2d32309c1a5d556bc9161460ab4b64075ad3a2b33d9351202a0d27bc8055c2ef6d35ad49864c503a848e55a67101e5624305935ad49c38d2ca6a0c2bcea7052c48222933b5ad0a6f60ea70aeea6c8a061115789b31c75ad2a4ba1ae5b053071c14bb05169973abf5ad1c8e45a0148d522804bb04d54360e1cb5ad4545624ef9dc940091380d974c97155b5ad12a5351c169de028643b0aae4298681f5ad5e936922b4bc1792451604953286b9c35ad3e88695c7b01ab8a4573c8c863e83a875ad42d32a88e04d0b692ae35d450a4f07c75ad0983952c00c5d2aa4a814ef0b118d1bf5ad1d465d00f232c7496081cab732e2d5535ad4c2e100e25a4d66cc650de247a2b25535ad418e0592d812a81c42763d7770a45a1b5ad4d401cc556c8ee42d2c7862a2d086bc35ad580c1dc53554317a6924120e3acadb1b5ad01934869021dd6428b1119ab7d6e39035ad228178ae6c386a64e05a9ecd4c9648835a
  0x4000000800000010000020c00000c000008480001430000254000068fc000c614000f474001aba4002db7000f99fc01ffaec0377b7805ffedc0effff41bffffc3fffffc7fffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid27 : accept cert27 27 216 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case27 : (genus 27 : ℤ) ≤ ⌈(((27 : ℚ)^2-9*27+14)/12)⌉ :=
  (accept_valid valid27).upper (by decide) (by norm_num)

def cert28 : Data := lite 28 233 5
  0xdece194e2ccd1b5511d612de9b8cb834100def63790cb8b2019a8e9a95b4149c8bdb0016f7b6cdf58a8d66168972cf045e5819020c237bd9e85659439384fbb4244c2b35c4c0a313bdeeb228d62558d04622eb9da19bc802a5aadef62b1207955987a2971cdd1305608a5a386f7bb1a75c3d01728acbac443ca80611f73cb7bd8d6ea960a0b5188a68234ec00caaf65d3bdee6a361651b8964468281da0696b15b866def6c0a676850887e24715d4068cf72522e16f7b2a18faa8cbc2433b4a004e052596a3a2b7bdb668811f1b84ec33ac06bd7354426ae13bdec762310e140f2bd0a07262bb0ae809613def6ac3066abdb43c880959306aae870a6f36f7b286343b075c1160aa66780705748966a37bdade2a1aea644603486723058b21747861bdeeb3495b7545c0a42c50c5f335db2a9309def6c1386a42ce0b1c788352f920942b2f19ef7b138ca0d56039582ba9a15c683342692577bdbb127d90058da244ad3bc424aa68c81ddbdecca7e0a08a6e399da5505f844284938ccdef7658aa078eca15566ba70d2c10ca448196f7b71e60a3426c20b19c1373d9cc92c8fa8b7bda860521347344f98eac24025b1b11bc97bdece074e44461b7119901c6a7a29e9096cbdef60b62eb1aa4c1127169534704d5821e706f7b8a130584759170724da2a31f6c9aea7037b
  0x4000000080000000000000000000c000000c080000a0c0000082000009a0000e990000906c000b22c000f75c000e9e780075bf800ff6bc00ff2df00fecff00f7dff80bfff9e0fbffff0dfffff8ffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid28 : accept cert28 28 233 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case28 : (genus 28 : ℤ) ≤ ⌈(((28 : ℚ)^2-9*28+14)/12)⌉ :=
  (accept_valid valid28).upper (by decide) (by norm_num)

def cert30 : Data := lite 30 270 5
  0xef51a1af02353306de6a245923bca14eeaeb03bdeca130aea823b46c9cb17dd34c0ecd53040377bdc2ac38365573342487343c5772bc93401d7ef7b68850c7c97928e78a9e1a1248d3514099d3def7347544b1be259191865f4a68490b00c3513bded5997a03069d772cdc24ea36c5240b698e477bd80aad55cd32c42978ceb96284c81319e90fef7a709ab75d07868ac4ca98e940a0890c9159fdef5b8a06abbbb4a8164819f33601e5522ed963bdee52b818239d491a304776ac053889b1d7a8f7bda9b016c0594168f9dd8390071cddcbc22a7ef7b30b2c2869a453cb2a192028696469ec1d53def44d960d05e54e8cce4b80c96d3312db4c90fbdea155786f372e04160e05cc25bc2a78a9ba977bdb644c7a68833898180aa91a84b45a9d0e0bef7b3cb8583bee8a85804122d4c1757e8aec0d5def6760d0e2cdccc901f7d5b0255168640b58e7bdeb8e49b5230c8c0241c6797550e5111dda95f7bd9ab12b504760268161845c2e68855a959f4ef7ad3d52ec8ca082df3156478b28341ac4d371def5390dd457028620587b38b71cd02c45e982fbdee64ad55a0a112f0a85099b2bc206eac4e5bf7bdd36d2603504c9015666279d63c308e334b7ef7b4b562055d69c9227c4c4ea9510a48d6d3c3def58d1802a70b543d5a3ca5e8c1213b46f22b3bdeacc0b98946e5658615174aac4e9f3385021f7bdb0226536e879e6158a58b69d562730a1065ef7a0d28888d16fbcace3e438198532c1a9ab01def690412d278dbb12a2c4874772f25bcf15303bd
  0x1000000000000000200000000000000200000090000000490000028400000390000004c800011560000dc9600036e54000ec6a00020eee000fff40001dff2c00ffcf3800fdfff00dfdff602dffff40fffdbe83fffbff0ffffffe3ffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid30 : accept cert30 30 270 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case30 : (genus 30 : ℤ) ≤ ⌈(((30 : ℚ)^2-9*30+14)/12)⌉ :=
  (accept_valid valid30).upper (by decide) (by norm_num)

def cert31 : Data := lite 31 290 5
  0x1ef23423c76c76399240c998d6155cadb3e92a83def2b6463cf3cddd2c54dab21714868568e02023def3d32d06658bad8d9d945e5a351af58088033bdef284585d93392a895b2b6e9fba0c31c240e0c7def27643a8b2c6ae61368faa1931da0bc81023e3def388cae952b262d85e8f59a6128f7902754c3fdef0a6ea9caa1c5a126ed092ef9321802a6c60b7def616451c55d3a92bb203dc5f3464032eeeaac7def312e466060c8877e1a25d2da9831a2362f2a7def069b9ae4e1d94781b22bd588069c592e0cc57def644f3a5a39c6fba12c80a8c009b0d7a6e286fdef44b2710eb9da8366ab942816caeaa98f0d2dfdef1a8fd9c28649c98688288142d622575e8164fdef48c85bea33a499db6d005e3aa21f638d9092fdef366a7642435778289209903064b22d21ca8afdef5c784ecd42d5b63bc0c9b527d5df230915c97def6c915e2cea0d418030fa19c488f658202a3dbdef55935a74d15f3203cf32405b4ea8d35dd8407def586b8b2b251720209d1349781da08daa6ca37def142f3e6b7d241b1407a285f571187a45b6523def2f064cb33b82992264b7b0476c078d86a554fdef22ee8db4600b51cb1cb261a133d379a915d9fdef5065b4a0096d4172c9638d1534ef12d1a9c8bdef41987e80a40e55c402b49276cc4e261697d1bdef3b6d782da1113b2d10d3bb030c32a64d66ac7def3e5703322dc8bab19b0a602b8bee372a75223def24e049dc479b352df6dc6a4b1aa9680a710b3def2013620990d1a92e855728db90ecf59f11bc3def0361bd1f349586b4b30754886c467c095a583def159753783758f13511ac06a2993325bf69803de
  0x80000000000000080000000000000008000000040000008a00000132400000054000023940000361c000111ac00017588000705ec00056a74000f7fa0002fe34c002f7b6400b3fdf401ffff7401efbff8077bfff80bfdfffc1fffeffc3ffffffc7ffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid31 : accept cert31 31 290 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case31 : (genus 31 : ℤ) ≤ ⌈(((31 : ℚ)^2-9*31+14)/12)⌉ :=
  (accept_valid valid31).upper (by decide) (by norm_num)

def cert32 : Data := lite 32 309 5
  0xffec7093ad5307c70a6543efac557b8a68696600ffffb1407a7c499915d3362876d5176592b0f1403ffffb86d11178fc9255740cb9a37468d584b34075bfffcf570ee03a451869582590c93aa4fe5720e105fffc72544f5bef345bb58999b643d812a6008eb94ffff8de6419b9901993729c9642aab13da00a1574ffff258e2e328bac5da36db31c0b993f005c04fdb3ffff1115602eb8d2dd1696248f999aa07ce3cc489fffc553a686b85bb5e9c82c0765658041b7011e21ffff82f1969575422d2e9ab2d7dc602d426d12d097fff1d17c54de9bec4ecb227c3500699197f185b4bfff8af049d5a0e28e59235dcc604c8987642a84f5fffcf1e216da0b6fa9ac565c60d2459db647a854fffff342f8485e3628f06a31c03e77024ddcc559757fff6a465d582f8acd440a4023efa596db89c2a857fffa1dc60a7893523a1b2034547c0db3cb1e90c9dfffd10b7054596fa257606147495a02e27646e9c8fffeabd6660c4f87e560cc35714cab3ed9550471b7fffc3ccda4b8e491002d0ee50e227e6cd5ed21ae3fffc264d711261ae081052ae59649d7c36c747623ffff412cdb753d00cc70cb288833ead1edd40ae45ffffc4c353b9c401ddb3aa4cf2099a59f91550b847fff906d986dc03b36e2a6181caa6209fabae88e07fffb5538db2079152666dbaa1b711a344f3071ea7fffc2572e002e4775cda826de988a1533281b6b98ffff23b9405c5c899ed9b8b03da584a142daaa46e7fff7ea0089f70e61c4559ebd16f248a8d1cd95367fff85003f321dc88f58933ab0cd896d4569c34431fffee060542466453de161ea9876e6b69aaf4c49cfffe066ed12a614111e7ba152cb42e1e2b359b9a07fff1f59b12c93d51aa2d64e366cf49e28c42e1e03ff
  0x480000001000000024000000550000004400000003000000d4000000d040000020900000d21c0000ca560000a13d0000e91c80005913c000a82f6000763b5000d6ece800b89ff4001fdfbe00fde77d00deffff00b5ffffc0bfffdfe0ffffffe0fffffff8fffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid32 : accept cert32 32 309 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case32 : (genus 32 : ℤ) ≤ ⌈(((32 : ℚ)^2-9*32+14)/12)⌉ :=
  (accept_valid valid32).upper (by decide) (by norm_num)

def cert34 : Data := lite 34 352 6
  0x8617446d83972905085491cf35319a08544c5830527997cb70086185821235009a45d10c1c304f28554e65719b5897142de4c05e186169214a3c26d318b4037141cc45911d54835e58938160031d86184221849a3d33854462436441cb71e6cd55058a05750050f2e186111905b28349d40944571520c5c278d60e6865874c065370986185a19051b7910c13485ce74b58f10754c0982854805ce11952186109b3150cf45661329d68d14124640871e1cb4801c261c2c68618510454973d42436cd10e79a21631329941d5402174d17867218612906c949660135a2cf09d0c538454c5076402883114c254586185d1015cb79949c58e24340761b50f18d68065d1971dc51e3a186160f44815a2413530923046d62c34152806156c945c41d28686185764f15a10778b09231338158d0d42006cd25d1012962d77218611ce15020c09219869e4d545464f0c05d32c911d48c59e55886184868f14a09b04e0cd44664751070034759818949d5d46cc3e186114b38255e41a2014d92847034402db2450de31770a08d6868618500521142153d33987474595805de65548c5877416824454e18610cb3c441821b24d19438a70020c45a09b0cb7851d25574cf86185928d75841c1895013961001cc1113d769255074a14e19e2618610486136c350d0962d970064230e6116ca1077860cd51648f8618497500552c871a5d314045320c3872c254a58119824d6837a186165c5d04847546cf1405083d53852426d729a75104c4874c386184b64d70479619840028c4cd1844813cb5886de6947100d77618613911496151c26403c234171678575529b5192c839811748986185a0cc4464d01c031d19505b44b4d611834270828741e0d952186125215739a3c00d138269750961230604879c2d63dd11b54786185940d4c528079c14220a3c764d2d55d039448c68675825b4e18610561110c070d04439548841815e24b0c751b31769674244f86184a4c664025729d4854131d131609510650364f68139b2d87a186121c3400c831974404b1973954d16d069e1421d83ca58d51286185c24005411e61d3500cf49621345a2db55929c5c91ce14c0a186118060179515a45465d40234b1ce24c48811c4d76c328f58686184044c40248d6081567034ce64919774450f68a7870556cb02186139f05058749a55d64321c28679415810b6d15c93423133c0861
  0x1000000000000000000000000640000000d8000000a320000029a800000289000003c9a000003ac800000e4c00000386e80001f070000037db000032c5b8000e2eaa8000f3e7d000fd96ea003f8775c006febff803f61fff00ff5ffec02fff6ffc0efffffd837ffffff0fffffffe3fffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid34 : accept cert34 34 352 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case34 : (genus 34 : ℤ) ≤ ⌈(((34 : ℚ)^2-9*34+14)/12)⌉ :=
  (accept_valid valid34).upper (by decide) (by norm_num)

def cert35 : Data := lite 35 374 6
  0x2288160b80a6dd38c0c91821147d540571749959120f68735e4c08a289d2913025480ce7d64c524b40171e6d46981cf35919711201f8a289571a58a50b14d09e20349910f04639074745825b5d33002178a288a7104db7cd4417992d414361624f1ce48268c5467440134048a28940c11527d81ce2113db58b69e5cd64930274a19c54004d69d8a28841960d22d17c87023893c77901594d82956d45cc01974c1188a289315251a3c918178d55b40a1c27ce59c44b2035c04997487978a288c6011cf0cb6ca09a35118958e5047d315c55000254a71f1088a28891cf5181906d95ce0da58545d35e2d23014c031b3ca3912478a28856024c869d0df1940447957192d25cd41600e5c604f6486078a288a4c275068b5037916cc5447d225c35614020f0d505215f19a8a289324728d78465c09b75444e4163182d701004758524f5cd49c8a289464c7db78e09818b11544a75368320009629f51c3195c645b8a289324f1500cb1dd39a35e48805511800748878c04355769d18f8a28852d661c64244d24e50a6d011f4c070a55a5c634f78e21d0d88a28904c56c710c7d25816542422d10032545c861f49c2873dd5508a28824c530635e6c12da59944e1003da4556ce64b58535304370a8a28827875cc11819275f5084090130d739d09620668b24c6c74548a288178564a49511841f35c3c031f71858e69e50115b2064cf7478a28924150842d93490d12970145dc59078c08e0c710d4c855929f8a289875b0463cb2511526802907d150874b2561823de5c711a4d88a28830556c535c49938c00b59a29c24714e7d36c47880d434f0958a289731941274605160078b19120451029a3991c33155cf6c91588a28927c270135359d0195d36910c610231c78839004735d2d47d68a288f48960a6c554011851b29505e40835c2dd4c644214e7c90da8a28964973d930700228e60c51d15725155971a35f21e0d21cf05b8a289618b4c440019664d6d22c874405714e25f0d854c70250f6918a28901de4ca01219e5024070434d714f58a54c25d44869870e2c48a288d7d96c069c20d4455991c454c50f0c938129309741f6dd61e8a288648b01e2990c861a71240c14f7ce2d710150709b3554c97568a28864403490902d718354c39a48a15311c45e65d7c73c86140568a289b01e49c08968315f6d33952c144f74a1cc59840450665720d8a288050a34418b1d869c38131925e4df0c549741545d3c85826c08a289e29d5c27d11012180cb5a069031425370739b48f6453551808a2
  0x400000002000000000000000002800000070c000000020000000240000001004000004018000008a5000000f160000017884000043f1000002736c00012eda000031bbc80001b5fec0006ffcdc0014de7e4002efd99c005f77b2c007b7cfec01bffef3c03cfff7bc07fd5fffc0ffeffdfc1fefffffc3fffffffc7fffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid35 : accept cert35 35 374 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case35 : (genus 35 : ℤ) ≤ ⌈(((35 : ℚ)^2-9*35+14)/12)⌉ :=
  (accept_valid valid35).upper (by decide) (by norm_num)

def cert38 : Data := lite 38 444 6
  0x9653155d46c404818f29e6896223598450c77d374281159c4908cb38096595b10f0cb88706054c4de09715d7da18951648841c60d44e29984062596570e85078810908d2925115cc3c75604dd2c588169619b7d90c08599659625c76c87533834842d00457da35c3167944588093d508a1802e17259658950df3da58735e2928141192414db21738631015d6024400962819659534474a120b7106463df25b15880368c54452239774d78074260e0659653064cb6d67a20ca1486941d954f25f5cd49c8511108005c66d42df9659538042853e175a44c71660e6422220d27813491d054088139264a5a59652571901cb8142056130d170f6e179510c75f35a08061230858f50996594b38315719055a80d4d974405170a88709e6df84072259a3067851e59652603c484a21441d39b4816553517cb0984c35c069c30a4067d478d9659532d74a01017518581cf0c954e0858995886c00a144e21b64959c16596554350419769d3cc8a04c72d27d834a7814007055c27966863d12479659412203185222ce6d075565f2844a10cd4c064620a30261c3d284942596545e39a80389d1531d72d63557d405b10059f4e160a04525718d5629659542e07900cc49d6c470f4480993876802c439031e0d785a1477066e596554a60835f3d47602525990620914c06c239f45560f2142d730684d9659447095a240365378704a80569d48015d1a278c81949f44841b4cb56596509770a39624f0d850734185a10038a48810650381c6a27d13493d796594155d1584d940b85e0966cc1c01e045775251078469f4c26e13c62659652d536260121958e70a3050c03488077112ce19f31b7814146855a29659582974836554c48427493c06d11581e13da55009f5d305d1a048e32596564a21c0e250478d2c958070e31e8912c37db75316009440155a28796594858f1982591123615c03426d95533d784b21204e0dc6967d419062596589e30974580a1d11008096d571f50469889d2995c23c838704d48c9659460de2c58564534001e07961517190a25ce4c67ca49b35d55010c0659652543c88586832c010859d4203011495de46134218a49889b0c74d996594e51a55c3df2c048c06078d0972947562037d91614044467074d86a596539b2c95623c06d38946425465857848583094171d27c804e74380b96594d69c2913c02a17cb2447456417173db2141a21d831568d4ce5920e596545e4200802101167012624d774229139461e0cb65f14c6a11e018d96594f4956c048979850e11b2c740164658389735c55d09a31121f29382596584f1404962da29534508f1d311d60905e89f85c81441919b0d131796594e2000451cb4e13442196d744a89638231a75278671f0d46154093e596580085e8142d918f2845db88d4164c23910dd20c70725a0527d56059659403cd2606a25df31320e29574609942151e2c470115844349b58702596575b89321425670468e04b7ca40648d60c8070990d78e11553d1780965
  0x4000000000800000000000000000000000000040000000005000000008200000000c000000011400000002290000002472000000c26600000081e400000c8e9000002443c000006db8c000024beb00000635af000024bcf60000ff1cd20001bb19f40003e06ff8003ffb6cc000fb37bfc0015ff1fbc00ddb7bff803fbe3fdf00f9ff7ffc03f77f7ffc0fffdffbf83ffdfffff0ffffffffe3ffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid38 : accept cert38 38 444 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case38 : (genus 38 : ℤ) ≤ ⌈(((38 : ℚ)^2-9*38+14)/12)⌉ :=
  (accept_valid valid38).upper (by decide) (by norm_num)

def cert39 : Data := lite 39 468 6
  0x269a329c5860953d83837d950d6e16898a02d71d215341e3014641087409a69976d685a24c19d0de70b0883904df46028d1d588f0521546636040189a699229025650f85e0870c66a381d6444c870556204b3917d731b3406229a69a369525370e74d48509f20464741704f3117a05062966c384b01d2d89a699132254541468a34279b4e13c75d27d61883848d92418037004022819a698b46265d20d1da14e84650c7123d84c36e02558d779611f00a3c67439a69956c710c6a089360121e5944022612ce7e35c565c48d4408054581109a698e5947c704389329a8cf35549e6dd20c64985718b70200570858c1129a69826542a019075778d4530db39a2418e12d56077e23c08433c868b7569a69a26de24404631f4555d04c264e4a01cd2a371815400759a2c24197a09a698a4863d43496048dc7c84550614c36d774c3a21408046025074ce75f9a698315184f29941520d8c171a5e22db49e19624c0024db2d01d80e23cc9a69887d480d45c16325611d64a78656168e0574806e00a255e48e2911219a698119d5105df6876458cb3437095933d820c0204146517828cb6213dd9a69956d67c73497131016860ca15748e30888071889411e2456d77cd0a39a69813d538b8516472907432133126a058601254d21b6467828cf45484c9a698b61d04580988e2974164df11c1da0c04d630f48764554a7c48887239a69940cd05b1915dd40e25a85881e2c200a7412046e36076a152014d40e9a699124b4a27963c271364c19f5d50c07ca49b5a10c774c11154d81a89e9a699824f5c21908cb20115339c6540095dc21f64705e35445b84b40248f9a698438575a8cc19562258380a4c074e71f65085189205824f5868db7839a698d10a1d431a22014b55709301621c4903838027c63415cb7448d52599a69984db44f84a1d415a78c88069325b28c48f3483905825dd0d819f1d49a69a32de56115911c82205101931d8d569670d41804815e2e26d75034c49a698e8510a02527ca1873c06886220cd6d158932340b7942841dc5cf8419a699215f4dd80e18265501665c08d2e248539a18906385b6104ca81d3049a699521f1d45de3d10c07182608976d520a8cc6877cf45e40d04584e4949a69834cb09911d5860107dc1cc3a06235227486563c219b05528d2531519a69835d22c47a168030f8c319171404d85f2226c780440e7454d679a2589a698a64b5d50920148db4097013cb44859d4cc0a249738778d6050df1219a69991a068a5404482d604651f09d29b3c38574137a31d52523a269c8199a699834510c02358c60b04d89909539a2833e16c45094058111932121df9a699c79d5c025854e76118f0c140258570c48711465f44d6e021778a68b9a69a28d30014825e321844365625a40a12255b3e12e038571f31d35e1949a69931c088130855029919c7c38d315e2606875047574966e109835138f9a698b0141161492de34761c41f89264a5cf6936d18e054e31d1888420439a69801518cf1a005958c6c348969855d1d370b78235738a21f1224148409a698851014a19274e8e00d669c66261131e85704409b7cd3d32c79095409a6
  0x40000000000000000000c000000000800000000000000000010000000002400000012080000001014000000602c0000002cc00000000034000000326000000046500000086db40000027324000039e5180000716c100000e7ee280001de43fc00036bb2b800037d6e6c0003e9ff34001fad2f7800369fffb0001bffff2c00dffaeffc007fff7ffc03effdfffc05bffffff40fdf7fffe41fffffdffc3ffffffffc7ffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid39 : accept cert39 39 468 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case39 : (genus 39 : ℤ) ≤ ⌈(((39 : ℚ)^2-9*39+14)/12)⌉ :=
  (accept_valid valid39).upper (by decide) (by norm_num)

def cert40 : Data := lite 40 493 6
  0x9e730928b6419510906839121186c58dc4cf74689e5173878557d68083409e79c68856cb40458c05254235845c20f1da29485f0c95d97533a08de9000a79e76c315a78c26139c1a449942350f6158045df2164d18872dd28d0400449e79c590f4538dd55a25f1972d46220de85639928870d1cc8126c240091f5e79e74582221dd4160cc10f64e5022d235a8014c62558456ca79c8c00df09e9e79c98a01d068b15375690f31446364119c54e6122978486cd1005102014a79e781d0844d91ca85518f88e6d15c971e31f60d5a36852e40c091d8548089e79db8dc4812c65a27d014e69179954428d0d81cf3095c24c00548222d13a79e730959c09a3644dd1d515060865f5cf29e1844a10db8c03e075831f1519e79d088a1ce6e30d704848951a18485509635379991c2c04dc11988c6148679e725275681508a21a3c642435e1636ce04744b0df5c075a49f14239b85c9e79c930a6478c341505e4e220b91881745458d1063c066484c6d16867dd3a79e726311c60d3e00c748b55778129309650842214071208f0d97e489574b9e79ca6c64e160d2161573101c98046917813a35003a15930c75d134581e7279e709a60a3c42c906219f4946e465541d32320039e05531b61184f1077c89e79c54c249a3562d98867498dc42450a5e00c031808f1507497a17d954d1a79e76cb7135921e22918da0433845e42205007588c939172204c8443536a09e79cf21690650a0df49e6576d01d52c50803552de8812235901603941d86a79e764c4829210cf7db44a19d5c911c4c065345f34550a8a07447a321068c9e79d51c93986c25c692148b05c0d63c049e88e09620c66419b15744b24f2a79e77e15184cd0dd8c168742011570041548e2828195083574dc2431a245f9e79c73c474b05a3219185a36de14061d09e6a310c24b8641d64d91814147279e780d0ce5d546220a15b49f3c030658a11315a52108b6607098cf49b5e29e79df4640d534778139821074028320c5de8024c538775b9188da05644b3e79e74895047dc8463598905404188dc12488e1d40467495e14db15122034a9e79cc48278f2d90d56967c04d68db55e85a4207472c67cf6480984858834679e736439c50a3170442401d125f90366129a4d571e5160976c582334120e9e79d888b3dd1901123007d47436a35c54537014a11151e208966481b4083679e73162de38660a3c02160a27ce15b11479290b84a44740d5da30355d0469e79d38e070964f6003538dd6850d76e151c4024479128018957cc10f2162679e72862d97983800c85528ce2c569c41e82204d50959b90a3c784445931d9e79d37d718260074b3546d781841a90e4968995618cc3c14457c47032532279e71c278a18058f61e6c384630a8c84906417047c58872e424e4d15da09d9e79d536050089381a09e58575f6113d719b5087241d25496433a33442902e79e78413004088e17045438a01566245ce04c50668b6d935f1c908f7532919e79de4807ce8493d35db14189050a1987028d154b1d974391258c21a7848279e734029a5498c50504966225113135e10dd19e2201cd7d97043cb6c290e9e79c08a48db3ce11c69014375134679948709f4cc2206142418552d72960279e721d7a48d294725840c70655f10a4c25ce2e15116a235b0d63e00456409e7
  0x30000000000000000000080000000000000000000400000000828000000041400000008200000000a00000000020a0000000c010000000da800000000369000000c806000000d0b9400000160ba00000a4ea300000c443c800003f5d3400008938f40000ba97ee00000ff7be8000b277af8000dcfeebc00062e7f7f0006aff7ff000eeedd7fc007fdffaf600ff7fdedf00dfffefff00fffbfffd80ffffffdbe0ffffffffd0dffffffff8fffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid40 : accept cert40 40 493 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case40 : (genus 40 : ℤ) ≤ ⌈(((40 : ℚ)^2-9*40+14)/12)⌉ :=
  (accept_valid valid40).upper (by decide) (by norm_num)

def cert42 : Data := lite 42 546 6
  0xa696576012a778b58231d7cd2433a680f54441c8512054a589b5241931e3680a69a4f9201557c264b1d050a84460e5a36de31119a0d25dc88d7480539499800a9a690d77939212911da25638441b61d9a01a23e371521f16548c64d2d4040508a69a6198c4a455e4073580595c90e345b5852cf7447252a018e0a27da4c0545529a697db95c48f0d78882d384230668a78746061d6643630493a611058098f70ba69a5741526515e09d39f6016cd8928534642236941cc1a010a0d95802d60c11a9a6934a6d99a27dc3174c94843a01e454595e2024184543e376168004c10e819a69a5f4561e53536d56022c884991e3e328675089715c49498368040625c6057a9a690a66913e37d631396274706410a0d28595483542d780e6c04c532526350aa69a6048284f1db7955e640d58b0c11086a475939819f71188078319d8599136e9a690551e35e01263487cb71188268a3d43163894981509408dc2945e47e1044a69a4f0dd3222d20884266c73a555935a1a02516054d67807c572424f0525a09a9a6931e35460a1d18c37591a50936d788b38441a22154069c0dd2a04e464f1cda69a6155f58246230195b3902581485c67a61128d42c039c89a2160db3cb84c1a9a691522573605029187e64c48de04795945d55028030594a7e46d1854704363a69a492cf0a24d93a07475a66085c155e4906860c02d26a65d328e2647028448a9a690df5941981d065e32305545d80d95b2053c03885035621d049a58f7e3284a69a4c05d5cd99895c2606c54c69212d16427800903047234e45c73cb7c96c32a9a6950155915e35d9a14602255926063a26808931125a63e174e05b54594c607a69a5f2863642590de4234545dc20b6a008081a5d51d80db8cb16279284e2260a9a690503247d371464918f10a5917653409588825ca8454816d519071125f98da69a449167608ce4c864b51a1c33cc7808c80576ce55a59288460579342194b9a9a693e03097cd70764290350a7511808d45dc28778e4d68413267da26412544fa69a462023626d881254b15065d0c07c556435a31d99194651c2936018d2420669a6909e84e2c758425b0e25c83c06168d43457a52e420f81708c45b84328e706a69a627559844194c11df68948076031b94f85a4129147d36233482c579710e1e9a694435597022621812a65806c84cb5a25dd4a62612a50443d954e9181e0714a69a6368379008c4463457c02d61a291b44e6576a142551d2950473454cf112629a698e67027897c332020021109371680e91d2863657c178c1235225c96d2615a69a459993cb1d08436807056513c758231f2656a161399e11518b3925c191d429a6952028389b3488c085569c3de6c439d0ca3421929113208e559925f15304ba69a505229876085c05cc1d989e81324490f54299c3480da8cb52518e6127416e9a697ca8501564401d78844c340e8df70f55d5266d135694286460629a309792a69a6064b14120058d6859a28194cb79b8c440a9035257dc54c44608f25874e869a692170521c045386458365c24e18b50195774468a3c73150a66237856d020da69a608927c01a68632442ce4e53c80e068d9194988823115905d47077c1295769a6915b7803cc7180594c40a16a04542c56c38865571d68d298890d40a7e539da69a497803ca89d2d11415598de30248659a91f3434c75db96038450861c9a1429a6924040e89909f5e31d374349618d55a8246e551825c04c12178a46620f14ba69a4092694511175019271e1c34df3c851b80909584e2966a22c15e3359318029a6984d39b9607224c779475614269125f4083d54989c628364b1019173268c0a69
  0x20000000000000000000000000000000000000000004000000002200000000010000000002000000000080000000001020000000091600000002185000000042880000002f84000000084378000000c528000000e81220000022d9600000013f060000020f03400000d26dba00001b33d300000e56daf80003aaf0ff00006bfacfe0003732f7f4000fa127ff8001dff7e7b000f925fffe001befbfd7c0077ffff3f8017ffffedf00bbfdffffc03ffffff3f80fffffffed83fffffffef0dffffffffe3fffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid42 : accept cert42 42 546 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case42 : (genus 42 : ℤ) ≤ ⌈(((42 : ℚ)^2-9*42+14)/12)⌉ :=
  (accept_valid valid42).upper (by decide) (by norm_num)

def cert43 : Data := lite 43 574 6
  0x2aa9b2a649f04481d6a72c215188d1d43d891626579070c5e3a03193388855640aaaa822d139e35f9993d469c91054195b1e21239c86055e159d29324348c806015aaaa8368b95976259f7043264c144f2478d78053675024902889188466ce78045daaaa8119a8a73848d02a635495e60f1c53127e42e14d62605d521c0db09900685eaaaaa725098360591d5e539b4963024cf5472998df2c406269421c80d4405c9827aaaa928518814cd15c60a8c250e19d64b90354f1de68c94459021f99b0035a31c1aaaa9708f31575088a4e061234621a84b11e46539c9266d41499df6409de0d221caaaa9d3166cb98e0a19608993c66950479105235df2843496111530263151cf50baaaa9374670396249e2a04497d08d885b2055e40a765605a344380407601489448aaaaa37992c24e47da30352581b34456685c3855a788a74f19701c7e608e612199aaaa8b1d158369732004f96229e6e37644cd2152459e14141008197d56e712320daaaa8961c3cc1e64c31947a41426a548a88b5d139059d06101f5d30e0958984211aaaa956c65874243a376748a09a7052e17a20593093cd5007da4e01623652d290aaaaa811086510a15e76154073067893a399b3c375459c0123c56c658a4de88b425aaaa8d9146613956209c409a24321c7d15c18c731d98068d1d09432166cf4a4867aaaa9444a98e5422c97868a060570c4d95dd0637c401a41c5c365f7520961a2125aaaaa130f90151845e4db2a39c938b34716098854034385254271e988949123159aaaa9f7676075013e45e04e230a6916c62ce59002562755f4853cb6d331c64e51daaaa8120d29a1115908668971c380991e0868c07273661d32572a33d4424161796aaaa9a2c682295211504c3987dd6436d108802466254935f74245810e1d221a7a7aaaa8f0d329004c8057216d62e51979a350035e2a65e464409c9da5657dd801206aaaa900cf4db3238584492d21ce1545a201d6d830840d8a09874d60d18e79127d5aaaa822946a584f78125714b39918470010860e50a36645e64f70158b91f495406aaaa870e589d68915b0974e03219e30219543c535808421154129b74e18979a0cbaaaaa39d090780c71f5d39925a26404597508a620e5c57cd79404762724685b91aaaaa8b0cc3c45a52a08dc4954c200905d4083259d984291b49e1a654d4625e3284aaaa8e0df6a03cb6131dc5855001167cd8900e399b15d3875209463119dc5e4049aaaa884e12da28f5426127990037c18dd68a44c1a17982e45c221095b1075624cfaaaaa04a738571998d5895003cb4055c87021213938d67646517d26c90e2314355aaaa9e6866209879c194a0101ce78d4c28256c55e444a66374f9d689411c7c92c6aaaa880c161a5523268407856e12832159921d891940c05a39c5897447d394b50faaaa978229e344218d01f29260f95b8841d08ce6970d580b4537677a6148301509aaaa8d7190a11969000511989e415054a89d0a351281c20f7c79834e564b69711eaaaaa13966cd24c00239e1cd5266016d21205c344b42428675f5898d589c327221aaaa8f64595368031689212572160120f9d590d2930cb19a7e37476661423916c9aaaa905de81401e9434d67e234228e2614673088d869d6545c45509a018b0526e4aaaa857073c015d09e2a46899e305445688c56118f5c46607032db3a5612366213aaaa9f40700b55c2225a53937c41de6219e442330535b98329d69205780f446502aaaa896404895e52980662137203966e16910cd10f7637d540c8a72d950609e164aaaa8702336521425109a38b9d615b81d4d06245440621a19927d931c3ca0de5c7aaaa8069c4219979209d12593c439628652589e6cb8cd1c231d7d56014852130c0aaaa9f70b0e10a27981160469d298f50a6c954ea074dd20c91a40d8191515e58c0aaa
  0xc0000000030c000000000200000000020000000001a800000000201c000000071000000000a050000000058c0000000111a000000022758000000166040000008aca8000001591d0000000ab19c000003ed018000005b9b5800001db666400007f284d00000ffe0e5000017cef45400039ff16fc0005e3576f4000af7c777c001dbde7b4c003ddfd7f9c005f67effec00bfe7bd7fc01ffbbfef7403bdff3fffc077fd7ffffc0fffffffbbc1ffdffffffc3fffffffffc7fffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid43 : accept cert43 43 574 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case43 : (genus 43 : ℤ) ≤ ⌈(((43 : ℚ)^2-9*43+14)/12)⌉ :=
  (accept_valid valid43).upper (by decide) (by norm_num)

def cert44 : Data := lite 44 601 6
  0xaeb4a905c45b09d40379a11f3c58191a13878982233499172a53162e65674e8500aebad99ca71419720b95a805091a1e8dd7c958f88432404d0ce6d38551e649060096baeb30999460f4c63a20e17a74158c569c2d204d7d7a1d58246029910791b20005baebae70cf28422261a1e17a092855f48c25339459942394d2e619d5c5442700a231ebaeb4999c52d32847dd60d89e30f5422263864178166c986545c0e40546801163e7aebac57c39152526dd3548266860976518e52c12a11cc62839389e7084003523089abaeb5873a57dd3ca84b0975118a405a1150db19e4234d89d916880970039258694daebae05c250f21b9907d5a0c69d8e71e27891587042936510c184b90029b3e32c59ebaeb1c985e09c4d112681621890c52835074165f89754e6869434807e674742021baebae47911428ce70a6128449cd58fa132573016620cb50669594080b99d5c87e50ebaeb60578d85389a5a808a72724755b06452348640e3043d16401dd35091e94b213aebae719151f8845ce2666456c1702a0f61580385a28c5a34801551d735b8d008632baeb28425364f0e54a77667c88566a478e051a2061489c2c025f4a06c298855a397aebad340788a459a188c318b7615a511478d90170f14c9c096109f64974f4867a632baeb36411a29788752742358e6137036d58280452112c01c46e094b8920d89df21aaebae11a425d4c139640535508f45951c5e6a0a32378069f4828c972258c64b98596baeb6071016e83e156746481378a50d2033867505c031371f2857479cf08488835eaebad72e08e569024e9286d10580d95865614949803411200a22068c562574a58e66baeb6cc49426744f1cb7217d70d0993795a2468015b48194225329f387504926616aebadc69d88684340d8284558c85de3192e73c016754a1dd30188e2138567205c66abaeb904782a0b26664f4a33509580df5116c03131a78d651774f0450d085ba26352aebad12c291988e80454a21c7891e57d868049c1a011840c9579a45416cb45421d3abaeb89f25a4d99c3a0f2963478de84508048f94c54e29f8584096885e805d1064c7aebadb4427a39e480b3626455035a67008099148d9a1e4c854b3661063c29db62146baeb71f1d604532268394a41748e7406c29ca3e158639e9999206141dd49a1652e3aebac935521c7c3a104d710c441880542a264186a51225dc79292015120c04f1d62ebaeb6d43617e71890dd64e4e32801db8448960890635e881495a7e46550d299e205aebae718e70b41830f35d29344050b99889f3901c168c1569039d23dc6634d108836baeb80a6de5658465c91287401560d486869e0903655537dc80148e5d19e331b1a6aebae210a7646083cb1c964086599e68359f3952cc10d6cf92715419c290a234e20abaeb2606480475d27516008125c868630fa234092cd9e559e1c188a6d899f9044d9aebad15613831547427008989047d14c91dd9ce31b50a6681653d204835c2d79a30abaeb54385e1966908005197a04098969686c73e676720d70e9128e14587c528255aaebacc1135c11832c048f0a61243989cc594a1085a7550e23496e58c170745915e82baeb4c829f2d71807643829c11a32e060889940d7d25876cc84a4665573c911c0d3aebac57a895a5002614e399494f7c370705188455719635e3824858199cca1029a22baeb62475b2c02e47485a70e57985228280551e66d918d71a8c284f7d21505cc384aebaca4d12405839c82db6501210911caa0151f1a336648c4ce69d26261c14f9557abaeb9205c02833520a340f89384e1205247c555e94675699c1d76e721a62864144baebac9300204256a2584e4cf68b89e9a480505229856750274d8dc5c67cc40365b46baeb1c062771778558c86439f1098950a68141cb75b0e88ca0516931903483d2959aebac0a1f6de21a1095a04214434a255750f4e30982992e43859811cd94c19d9dc02baeb40c2d13e41c85285d60df75b66235225881a181295a631538670a511e726380aeb
  0x2000000000004000000000800000000009000000000003000000000c80000000008060000000041400000000822000000008094000000001320000000a3110000000e46000000003b060000000a80f4000000d450500000042d3c000000c416140000098c4280000011be5d0000089a24f80000becff9800007bd06fa0000d3fee6d0000bcdff2780007f5bede4000f7bd17fc000febffbe30007fd7fbec80037fbfffd800efdfbffd200effbfffaf007ffdaffff80fefffffdb80f7fffffefe0ffffffbfff0ffffffffff8ffffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid44 : accept cert44 44 601 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case44 : (genus 44 : ℤ) ≤ ⌈(((44 : ℚ)^2-9*44+14)/12)⌉ :=
  (accept_valid valid44).upper (by decide) (by norm_num)

def cert47 : Data := lite 47 690 6
  0x2eba824448f0c8a6b0aa40d45b767b1c3815ca95e88558c1d57c66669202e3521613680baeb920a78183130e885935410e89a3d51698db4161aa91c4415c7ae57482a67cb789023baeb9c05076988c55b1e14863e47c858381916b2e6a2a26550262744e5ca4da78d100404baeb9332644352a7812189df92038a1d53c648959b8da1657028a96612e85cdadd0025c4baeb990e36d6705328ada38b8485609292a52411dd45f61e8939d498d3d2406a80761ac6baeb9f1091602db29e4d73834949d605a1d8910651a65aa35662280a234f70c00a1d57cdbaeba866298625174c5a96812c290f8dba847054e7398421503ae09487925c09088928e6baebab62528752744455a80e19f42a0597967453132573433e92db0a1a1c02585791308fbaeb81a1f2a020470e0ea65d48d56379a6169902c750c1916c9ae98859c06606a159c901baeb956136df5ce523783ad22421e814a346a6796298874b40444c3ea01d2d3a4caa556bbaeb9e0c520a051722358a2190750f8da8097e75a63976d064609210075a54435b91c80ebaeb872e9ad83c22947994a74c85c63108d69aa245051a257e20e1006a5054f5ea8991c5baeb9804852848d2e09db09e6a44eb2a512331f24376171198e5809422eb45f9833d36d7baeba430648129d1141606568d8a4da0e22a8891d54219dc79a0284d83645900945c9a95baeb9e4819ab9ce66319f31b2e91620c745d96111a80870f2804a67170518902a7148ad3baeb83915a257ce66a19a5237a010d2c7a5d58c25b6213c200e8a858930a5da2230479d1baeb9d6cd2e1ad8a50a948049a471e09219f4e55431593c08a47072d36e8383ad521e959baeb868d73547c185258912760546682974f30a42a09a0038c2709320aa11d71a422ba1abaeb919ce9622957d3a5d1416d99843d441878d2d648006a6849c990f2250927ab8541c5baeba0a193298d055d2cd6067265e24c328e7db45600b24f85d36b8d415f0a840110c298baebaa92094872679b39259aa434466474d58a75c06a57e34d76552854a0a4d6e66089dcbaeb8240686424b06a1c3ae859151e88474e30f02b38365c9884df046aa249854f8286c9baeb9168c78d41651d2c42a39c79611699170804d52e09186de96a85646928505740c747baeb9c8c27d420334688f64e9a825aad21270073a621aae87d058a1624db91e48f309614baeb848c354d2dca419d15e01aa86509d6409cd8507981546931899172e582b74e0d23c4baeb9f08764c46929b9a88d521605caa200d101652622ada96921081da1e3968c51cb4c9baeb8a8429833149cf91744672a6d57c02962184138069a91dd95e6633948454579cd90fbaeb9a48ca2a5437016df2622eb10202a3666ab2de7060942689128c42208971ce6d060fbaeb9d0672a932555f1530d945684085f74f6519e47025ea32922614b94d61b1200d6a07baeb908933a37ab18154a51268901b99181850211221d64139a90a1dfa16ae3aa74d0543baeb8f19736194c72978b26214060f24d88b7665ea1136c64641e750229a95f0d0a60accbaeb8566855c3922018637960034ea49c7a52a464d9a85a238c3eb20541b1e14546a9095baeb9d0491a37cb1179e06008eb1cfa84a4e75b80685e34b45341258994aa0291a15851fbaeba670388c9c85d90550031d09d346519892234568b5dc25da5504f86b320204a14092baeba365b59e38aa9f9807565248584a9823a0c16544d2d01e21060c84df39b5ea98fac2baeb899d505929e69c0100436d722a2a59e952115e49d8cf3132601e446254409a38b9a8baeb9672b1987d9340a0520386524f5dd6822d580730e8df51b9127277ab64118a4e6591baeba2a4440d62a00f9a4a1c14969510bad1897a608c7a836ca5194867887cd9d642131dbaeb8260e0654c05062107e706432a49684361a38b751709a0456380236b4d79996c73debaeba22a994500c24e0d6a024987a26935e46505619c61149696c53637263d1aa0ac12c7baeb9d21f28010840a94766904d5587dc8912e64ea08e59a81d8d232752b0cf5c66c985ebaeba4168016426a532cf70709e22539fa1984a9068c9067add56a11850d1606926d7883baeb913002297a194489fa1540c28f6634d115d80e5c96c69c16835242c2707612ad6aa6baeb8d00782204c21a591a2308d25b5d2a640ce29c613aa510f2dd654ae615e42156719fbaeb804d8764a6298b09f3c18d03a84a71c522b79aa9c45518d2838099541166d95cc840baeba90a4b1c8ca9989d745eac8752587a898284e256539b31f6860611433502c46543c0bae
  0x280000000000200000000003000000000002a00000000004d000000000190400000000300000000000226400000000c50000000000b098000000014800000000031aa00000000d28080000001c00780000003988e0000000214b08000000781668000001b009d00000010932fc000006f09820000005fb995c00001a102be4000010fb5bfc0000374d31fc000065d51fe40000e5d38ffc00027edbd6e40007ea5c3bfc0005bfffeed4001cbf3dfdfc00199fdffbfc006ff6ffdefc00fef7f8fbfc017f7ffff7d801ffffff6bfc05dffffdfffc0ffeffffffdc1ffffffff7fc3ffffffffffc7ffffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid47 : accept cert47 47 690 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case47 : (genus 47 : ℤ) ≤ ⌈(((47 : ℚ)^2-9*47+14)/12)⌉ :=
  (accept_valid valid47).upper (by decide) (by norm_num)

def cert56 : Data := lite 56 989 6
  0xdf7547b71d0509f5264dd9e2a9840e6736e93112e85c37303d228d7865abc9ad6c961b81223824244bc0df7ddd3c94e18f066f6ca6981a8a88b1f382973992b875f211e05c827ae958388bb74505415331911340537df792709b317563c9e1eab443d180ec6eacdcd9c25bf499d0e821a4d07d8196b018a92c9712845280716df7de46a9b72b9e0d0c4651988d9b3244321293a3449f2d5c1715db0e9d10653e3a876c222062bbc01549b7df7c526437272ab7c2460608b6f5646e2a4ec251c1cb42cd5ec42eaa87468c910c4d66b385e3c02a4846df7df074dcc2323419a167e5cacb9b118a57212acb89cc609f4aad25a5450c73de053bd1526380c878db7f7df72d9152c2142709c24f333b5dbc438880db0a7918b45180eea26c41ae41966aa4d5a579401cc150ac3df7deda5538a4c1b22497bf3959716d2745d6c9c5809f34651a8322e38663e4aae130a08780a6585a3ebc77df76674448ed742414c06d2e320ccb2286321ec7ef4c36cd48999515706a89e39c9162809d7b726df884df7dd8819cdc14e507d31bd34693c694848a301570a2336a26c76e08b6ab84399691078076170ab859142f7df7792822b320d6190cd1be535f6823089aa5e80441ceaf0b5b9e98f14cf63455924098fb44b285737cedf7dcd9700aa622be41e14728db41e2432d6697205d1c4eb80c9f1b8aa4150675948032e8318d91e71182f7df7bd694214e41b8702117cacec05aa4d8ada1e7340d21ab52498f5f2549a93740b18306299851215c56df7ddbbdd4cfaa71327f4926881b5268d81eac93822c54171e3528c3395cb83a405d431fcd0a256de5584f7df71729a9759b522a33960a1bc4ba782c2c8930a8636b88744970304f6b4c403cc10686fb745e02d1aa5df7dc2a0949e9d60f0501c9c362998cda1f1763b2e7d36d0285a4eae4559200c67cc629f3096c84d9ac35f7df7b813e9472b4e7877668d8bc59228102f051648dd2caa809a85c11594051c2eab11a587a10a6171b4fdf7df34c906839681054818dbda3308dd89b1254976647c39f41f2acab8070c39a8ea589883c288542117b7df760f4847db9572b1b157470a992f2cd07382d1594eb426d32ba71805222cd7a166da240dbaf0610d09df7dc5c9c3ae6a54a37d64ec095a41c4c5c7be719d3eacc898a12044018e5d98d17f180141c9eb09b947bb7df72952e612fa5ed094f34a1aa43e260521a36d7680f2330594b004c874f0844b2ad05b09e2be580d72ddf7dd569ec6304e168a89d111d9983533918b0b7e16d7a4ab8c18024f9833851d8062cf194b81ea74753bb7df7b5109b9d522f7d6921c2a506b0aa23ad771948d13268c400cd4c57b12a1026f12560364aca9ba4305df7ddf8b472bc1b9d154859d04f19398eb636a1a827872cd8009e93700cb6126940ac5e5cce88f86f15d1b7df7a1bb514d0c5f926c9e2591c180a323bb4708116a95ac066881bcc6be5856ba6281c4530e6a42df453df7dc73c8769b588ac5c4c15ac98cdca778340251cd2a48079c6554211415ea343688be58abcc448258a777df78c63985317edd1b80c3d1c26a09b0b4f21ee9299c008a39a83226d7981281550f46732171d4ac1771df7df06e5323a6140d467bcf4e24aeaa4726586b0b7c0a5212dcefcac1d93115715e2728ac97f40e44276f7df716520e8417a3a94b8608b4f03e099661d68d28099d2812d21a09db5683f4c6f78351c1c2b4c858159df7de226cc8e5a4bb36978d0c2a22b351113a657c06d220593074c58a568d1a3918339a306f7092eb5041f7df73c27e1a6dc4d4c6625797aa70d0cac662b809ca04cd261070eca4d9463f339c16e6245e06c90917dadf7de276f594ab2b706554eb8527908cbc48a007ac60bc17c6e84f0aa2164d570575f9e25322833258194b7df7a0426439bd2dce90506ab3518ef1e61805c4285052b544748ec589b901b2bd57039538187a83a66ccdf7deb6612318aa7e9ce436769d2c21cfc00c348692d18926046c9323a13ae015c401373917bc8527b1f3f7df7c9dba618258eb651d5799683c4aa804a72a620b059b4378da141608d5311b0212e4d7c07d2989058edf7ddccab60fcc67ddc49a9b92f96168070b14f0e484a59bd2a25d18e8ef09578cad01da0717f3a6c219477df7c265f29ed4eea146048a04a534089a9215811a36050a0717b6a5190f454f4e83ab6e5a4879198dcefdf7dca3312504ae2eccb09df1077406976de1e214276954124f0cb1a860e58a374c848e664c854a9092e9f7df7b30b71953bd2af381c45f200448184c2eb0eaa792105931e4891c5c6fb4fae896209a35f4ca6f25d5df7df45900dc526ce3a5d8182c06e581e89c4ea18ebd61e12d4b88d0c7daa199ec8d074f90d070ceb1710f7df708aa51c891265584ad5c0855c1e9176536f1ce5adfa18a663c5892816d2c8ef72d74850a449b83301df7dcb1a73720843901ea6800572742ed0985a03150d922136c11aae239415b1e33e9bea4c67109a84674b7df793095dc73c9eb8a7c04177a53e6d3051d7d92d8b63cf13559087129f28ab80a3866aa6ec147a11ba9df7dc40af0c95813138401a40a1b443d47d1cc59e0bf1053add95e5ac0eea4b8f0398d1237269732255c2b7df72592109876e8a80141d2fa2ecd17c95039ec5c4999c29c614aa942ad0b4d78a2139156962e33d875bdf7dcc7071a23a0c80750b0279b443d1f4ab120693173854a86899547ca35a9218a17931266c2796f28d2f7df730fb8eb41700d2d2472f235fce58ef4ea088b22c544ab7a80449d845ac17b9940a5437268643e059bdf7dc518e74ca400a05838741225458f31a45079722264c99f12a848ba7032a44daef3ac42e3ed65b75a737df761e05f5c0b291e02554d0c916747e476dcc13023d82a59e335b796b9cbcec4520499aa038574b0aa2df7deb50b180c6369e41c21b472b89327d0b1aa0653977543d3a26ce9ad8599bc51d5b122828243700df877df712d880c497879cf62970a043b214226e035faa5093b4646b68e148a262d264476350c5b4c24cd7bf2df7dee540cd62040a6a1c5ce6ec4a360b88341a25978a54131d36b92e4e1c85c4f82da6f951c2a1dfd271b7df750070e1330a97db212c2256606d5c58ea2c694a4594cdbddada32e86ca1eca76160c9507d203e4c50df7dc0b1f8a94ee5e556fab345a0cc9c218b64e79cd1d2142a63eb045a24350484c96c091d8b5b863831037df79166266ac44b09c3867e8d4abc4cee7540c88a93094e7799c5b55236d1e0ca1950c17063ac5d0fa80df7
  0x30000000000000084000000000000060000000000040400000000000c048000000000000600000000000014000000000000a000000000000008a00000000000402000000000082610000000000120220000000000828200000000032acb00000000020293800000000a1293c00000000755016800000008662fdc00000000b1462e0000000fbc03460000000a06557b8000000369da6ec000000bea7b28a000000d79f17020000002f6fc975800000f6dc7e93800000f15fbbe6c00000fdf5cbb8600000c7fffe7f080000fffffe86000000bfee9daf780000fdbf0f7fb80000cbffffeddf8000fdf7eaf7ff40007df7f7de77e0005f7ff3fbfde000db7fffffffe00075fffebffdfc00dbfffffffff600fdeffdffefd900fffdfffffdfd00ffffff7fff6fc0ffffffff7fff60fffffffffffdf0fffffffffffff8fffffffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid56 : accept cert56 56 989 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case56 : (genus 56 : ℤ) ≤ ⌈(((56 : ℚ)^2-9*56+14)/12)⌉ :=
  (accept_valid valid56).upper (by decide) (by norm_num)

def cert68 : Data := lite 68 1473 7
  0x870c5a8444968958c5d3664c1c8d3861986228413c4094f970210b0806d498f763a0a97cdd1ae0ee0d8a48bd3aa186a0107e98a1d6855e8532acf00870e18504fdb166629313323c0a15c9d809245c69864b460634d0a2310412b876c5eb73ee94910eacd833af9628787902a44be01c482c7042ad5c80190e1c330744bc64dd8917c9411b10e0c943ce4fa22e389906ab923f54cdd8150f49272a816ba421948d1e1db4016bd32b686820a380d8052cb118040e61c3861ca3d303078d540dab7389d890042c7363c4d9b80a5ce9b48c202c2a9941f444852d7e4408410650ab7cc831678bd1ae76684ba68a52801a40fc3870de95084dbbf76688c0248cf2d68383304005b3316c9f0236a443862f0c9d4ea861c0aa018f5e517074c5dc965695aba129108a308960052d958c870e1ad8074ab822c131b3ef0e1954d113f4668b86769c9251051424120d99330402817259f3216dc20e7a8069e5e3daa1581c10a74c570072118163d0e1c37449308229150662649a366b1437805c094641ceb4303851b2a7d0836cb9db840f52891ef138b7e354b57c40e2f348810c5a15580303ca8a6c721c3860889e646982110f1c3e0a3890144f5d2d4cadc990900b270c511aa62309ae520cf974adddac12bc3b516cd03f3a3522820d0d804c8061e70052c3870c6b0786d10f08ec71506b9f8242ad9a9267cb92302cc8774a08af627120a6ef5cb534756882d01a14121883258d82aa469df000c79594180823d870e1930a1cda51aa819f105483e748c4b24c6913b423dc201c64b9c72cd7276af1230502d63f14b60012c48c3652758af6e45a0056943963cf45980d0e1c336c56036a902956cb4b947448f9a40fc4c070f931d54451275ccc98464f063b1c705211a094306e05ca368bc41032a47801cb8a3b5829b9f34f21c386443ab50058125ef9d324cd149520e16a1043ce250a5899b3234c35129cf36482d88806fdca32ef598c4100e84441950044c01290841226308ddc3870d70b726508612d4fb17eb0b3c5e207812451a3d700df0d4e44f0e145cd0718e8e282a6cec064950056c4d5b36ea96803891b992c254b20a6c6ab870e1b922f5daa34885ad0f01d0f5879c332a8ca024c48baf3e11abf18854180c7483c06f9b0e1481a014e4d2b05c218801d012977e855b8327c6b3530e1c37c9d1bc0431e9634b58105081d220a745265c7189e6e24336243ca01362dab20ee56032a4c411769178430d150070b128902cc92f627de822aa61c3865d91a3a6d38a5cd14083c4553b0c3db1c30dd18c6a2d0bc2ce900428342bf72f968e5699807488a010324c180749571066556873ec9099602da43870df89409da925098c1d580c79126d8b8262282c036340845669db778bc63e0c50416709153944f4f1c52391803c25d985e45f216cf05406a1c9b8870e1a918e8b261e8019f2494d2c7e082946e64b8d56c4da8729da32025510820196b3541120b7ab87233ac0e002868e333a3862e20348862a85f0f3f0e1c30e6008a72c510b70a96bf48d14b6586419e74dd812762021704bc2a050c9389786cb2b26f5ac04a8d3007c218982abc22d421cc82560d2b522e61c386d121a3ab990d787c728123c60652400a7608e03a7a5cf2a6e70a3b40cc922704c5ac4c1453f6c6cb00645580d56c51397e2de941031a247c409c3870d7c0089c52c4625ba1740cf2570a4d0f326db160e4873540603285c70fb37899511025c13b5a74280746d09272a0b9c0c441311a281ae7889baf870e19a76f4a3e547a034322472d66d948502989a0462c4383e103951ec123f20c93b518752ab2cb0c006aec42b28c57291c0952c4e582bd08e2006130e1c36081e0c6c8888b680cc1f3449ba5201d4192a6cf247ee579314356b32ef93324671d1d42047804e65695520c54004fd23a3038b1438459a3026a1c386d57b21e4981d367958c50202a0164d2895c4023c54d9dbe6e7dc342e1dca17ac53061a8960014cc32b0af00a66468b3a48bd8a7100ce363e25ec3870c5983a3161980816bb1ed12aa36490b828e5a9560ddf220439423524cb907e342110eb8f0028f0b0f80d473754185833204fb476e04b624e98a4870e1b94c6c3bf1a857323c3162866405023ab42972a8de914e21025384c22252bcd2b60f8c005279e39628600e069582b466df1c585cd3b4c4ce90510e1c35e9c78716616b35c21e8c40d8a372289a8a681869248e81090a599042a7df81706550024ec53c7080e190e0da896835fbd0a44e946e3d49e56421c386e49aa5c88ab3362182d4a090987500bb2160461a4ca120e2cc563e467c2066cbd38080a46a278b4a9f0848d3254c55932cb1b9828f9fb06c08dc3870da0514cc41e38e4eba16e1d912ebd423409c61902910831c252871e1933d5c41a800c7dc2120981b540a1d8230b93847e7122b2e4c61b2ac4b0f870e1ba0ef12c022a44365a69cbe1ccd61924bc4b454dc0a26028ea316519051a79e8054712173c18fae7aec59d0e8dc2230cd7a86205aac2ce96a94d0e1c3789ca8960d0a056c4d90820688bf1f0050e7ce4902420d00d6eac60436652805265fb31cb9ca86c80097809d69e641961474491b1423c4a26a0a1c386c062f2621b950ef019d547c68476292be486c2b8347131130d1eab2c4058078d1fa05028c0756b511618a4230385c7b30c79e9d026499170ed643870d52e1269d126e341a76a220146c958a42a6d33e46e50af042d9051c40f805060ab068807812cf0fa76e6510674357a45a69d91580c62a4c79292870e1937a8c4a114cd59738d4db91cf84326c4020728c5f8252e1705802ce802a1c701125858d5e9430436c542340f4c136c6882d70ccf927e5dcab610e1c33c89d0548a5d8f04d150c5c9ce8a32f1aa122f8a4010c819c4cdd6004a2e03276711286845e1e5639fb704f8b926ce04053a1d02c520581b206a1c3869950c0c581b15c504ad3ef57b31a55d2432d508f464cc2708e45003ee493c3a91eaa2029022180c28e163d695565d39e5e19a3e66716164a25ac3870d91380e8ca80e988943621b3f70c14bb34600ae04dc2231a8588034cde2f7449cbd18a0b8a760831b06b9a0454d56226458f0b1e9d69f2a14e19870e18e4041f2170fd8c00e908ab4c51b9d128d4b64a0499810358000211f306ed0c8f1431d3f22d9e170cc50c04ecd91f2075eae26ad28958a5212290e1c350991873471035440d53b0a6c1081ab45b92c6071e70bca805685bac065910c784dcbb0a64a3f029011c4af5a095a798321e2cb9b6255d206c421c387007041a1d3350cf97aa3e29c285c9d9883a4919834454801669d212cf19844eb5fa806d82af28255bb2300f3258c1e9846dce88483d731021c843870d4865455c0d4a491022e6ccb414d502638f86137238f80586cb2a4ccd7a44074a2d6485d8210186181ef4b836aa5c1e16108bf629dd0d3428801870e1b72aadc85807c4a844389194ad1e2e268df36601ce00105d6b51271e207a0dc0e4491814809dd0152d10b732e599b14b142b62682bf207c30b1b0e1c31878aaa0eece985e111961e45292644db027cb93000eb4d0f29004365e75db224d063c500dd02586cc090acd1b73ca48bd2ab8c902e2939316921c38611c31381868142d4b2660f900e72adfa5447d50022b9b8378c8c0e7a9dcb33ce929d28705123e6ddb64621aaf26c15905aa41210e64b8d16e0643870d52258190340858d051290aa680f808f62fd4000645c05522db23109062c12fc12656bc98628f90305a6c50162ed9a544a0d1e4238e1654107ae870e18d2edc83a4e74c926b00c157a7de3964d038018901400acdb16084da971cdde12163d81c7eb90b23a504ba4a6d58602b43a006798be34208b9590e1c314997a8683551076f4aa370a4c22329cf80625d80e3045a3276541b54a3e02d7088d267e654ab08bd0071a90ebd3ee59864e04828268df360a0a1c3867160a3c31e216e20d8b54e8a1612497007065b086625f0660910902abd6961901daa0699e325cdc7350a9cf0238fd88f50b1d143605ca53a4c6c3870da1f446021152f491a462c38a565d0002ecd2bd56c93aa7cb11314658588488149a7628fae32bc9c03a540926c106210a3da0974fd4180c98e02870e1b75ae1a8728401b01cf0f391a6c88014a030964ace3a3014e9406bd2915ce4ab3425cd93349ddb00e2cf3f2035b9f6cb063c10b552440a4b12630e1c3801010e7ad1f2332d47b802991005e9c08b2c78a101281eba18a5d8456a153f32dcba14a69c0f7c459820e70a8a1c61e301a6d34072496b5641a1c38614fa410751b444b01936cb988052e15346060db5208cb0c4af04286c64f9108741a134fd22e80487821a98f3d724dbbe5eec486669cb8e2a880c3870d03238c43ab28e960b0a29680368598c3ab9c11025de88324c83c5e5068a48241360c3858356d07bf60dcaa60ac54354094b12529cd2c44e8c3b870e19e80f952d3e1d939388c20050b0c84280dea26e04bbf3869e2b42d06a00e41f0b54edc2e0b018b54ae841546493985ac0da422259360c98e82190e1c3527c5135ecc7b93c5870040d93ac48fcca56100a06024cf0b7ce5a2f3e454b304c9d9262ac81a5029ea15af0d9730b9b9c1ad5c3a0a304831c8e1c3863c22a445441d0e98b00160db3360b9f3240ed1924cb54043a34b0e48f16271260daa6a6428244dd5b8204dd0818c489f2efd49e1e683a17a04543870c31c6855ca529017806e74d8d4e28b95764e0122c0831a3ccce2a7244ca210e1a2e62d923e603193a208578406247bd0e042ad308148b4cfd5a5870e18e6aa1e235850f801c046225c095b566c503836982b42a28d105e0ce393edd69e2425527425c7ac80c191d461128728edb19786143e0c4dd3d530e1c37e3488b2c21200144508656691281ce5b245501dbd16d4b2968b8cb128986bc045cf2f7c9c0bf2ab5bb21e8c20774cc91c209441d406d61818161c3860cf9370c048030247050e35a0c54d898b787170f24d4cad80f512050ad296068d78a4e5c4333ae482c605131a02f8da16ee949f70c4ab20890f43870df8676088806ca1c1f18c8c065aa528160fdc9a2235d174214a3406f53b33a11a9e62bdf161300caa4c1cda258547ae24805101008724762db9c870e19378ad18030cc61b543d71d24545be50c980126b10b84615a19569d7946c985037289fa06238f2d2e10d108095e9638d5d02103433b3e45b89490e1c378a438076d8cb566b0b0420e03ae3c2513d246c0ba40c548d4c3e01164f058242f8e855a1870a2695ca406614375650e175e55fa33e30d2768aa1c386c0400686c293647dd1a22bcc8a563492906d5ba82eed10e088ca183c84e0b700570f549988c0ce481540743bd4eb603c2ccdf894af81305890443870db004e71d8a0e4cdbd4cfda32125189a081872b2ede02c2abc78c40741ae1a40b3666945a42215d1f440949232a98287261abc02f8f2d428c438870e180546d89f122d10c0c647a848351a76e060085a842b25c954bc5e59834405d99c7479c920868115301cea620d56117aedf9314d81ab7051f0e010e1c336a5d891cf82957edd9a46a3140f3e8c11d26b40940c3423034e57340e5853a5698e205884f3d22c442744bcc3c3301c3682c950b24948032e021c3
  0x2000000000000000000000000000000000080000000000000010000000000000000804000000000000000040000000000000008200000000000000080000000000000000a40000000000000060080000000000000a6c10000000000000105400000000000002474a000000000000686100000000000003122800000000000050c918000000000000d828400000000000070194000000000000075328000000000052186c40000000000426f4b80000000000469209b00000000005d1511f00000000002b66a1980000000008a90d9060000000006034b3ae00000000085a004b48000000000d4b48c5c000000009f43d92f400000000ea1df2f6d00000000311e46ad300000000d4f2e02df8000000025ed31cb760000000a8c92b48af00000008b2247ff748000000fb79bb627f8000000ee2d7739abe0000009ddae7f1ecd0000006be9b987fbf800000fb3cdccdbf6c00000b2cea5fdf7fe00000ffbfe78759f6000007f75e7fe9eff80000fbfe7efc3ee8c0000d5ffd7f7f3cfe000075dfff6efbf6700007fffdfcbebf9d8000fe8ffdffeeefe4000ebfff7ddebfbfe000e71f7edffffffd000dfff2ffff76fef800fffbfff4fdfddfc00effff7fffdf3bfe00fffffffffaef7f700fff7fffffff7fcf80ffdfffdffffff7fc0ffffbfffffffdffe0fffffdffffffffff0ffffffffffffffff8ffffffffffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid68 : accept cert68 68 1473 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case68 : (genus 68 : ℤ) ≤ ⌈(((68 : ℚ)^2-9*68+14)/12)⌉ :=
  (accept_valid valid68).upper (by decide) (by norm_num)

def cert80 : Data := lite 80 2053 7
  0x9f3e5875c5c4cd5b300b040f0ebe6810937666a2a68108a98729c83f58c48c337046c44ad9c062c4cc8c94bdd2452855c910d45053cf630e387d1aa44eca3290a2382160c7809f3e7bc96447218ace63268a87951ac0f9c6c0589018f81415610c8941293830a91ea6168e3af70b0c3b86dc92e886dc9d90b43462900bba6a585497e949a88420d223ca4380073e7cf94983c46c089291c24c14991591e2c918225ad1085202ca91030172886ac53b54ddd202724ebc0831fc1671cfb97d2e31c7a5c42758d529a626dc06906610d5e3d18072167cf9ed44a62118c9696c492c411c4034ada62b80f25276124e172808f8e5a0421882689ba5f11b867c28f24523510b701ceb4843de8c54c9fc590a0abb46cd711426e18008d95cf9f3d7b40a6da8942e922e62f9433465063b1e21cc33280f485add14a20c2582803a11898b091d880e2878e18e0134a8aa5651a0937a5c5a7927c53c7ee0b11523530056c9d8a9f3e7c26e660c510be1cb6c9d71052242338879eaa4c89c0e48b6003306c7b40e4c294580469c40fd8b58ee650c8c69f0b4b311ba2b21e110c08fc92c84917607540040cc33f4b3e7cf324822a5edd926682e0398e6099d603c53628c5d111312508209062b512d4c2389d61b3cf91837721e3542e0f817a542ae445a6028c5e28786360ad1c6a480023250464c27cf9e098992f017a26f25eb30ad61928efca038aa1f091a8dd2b96b50cc5c99c2c6d049914a413c2907c53b48787290ee4c1a406d51d2a20e167819a0b883e3002a7e4be28c41cf9f3d418787530a64342a5681048b8889681966d8102c3d1925870436192124042e53cc0eb88c3404e12a826631e56fe3c50d29c2f76399b56ea4d3d2e09d000c783b75e555059f3e79f3a6e42602d8545860d4b57f1d684772a02b1035e9c2c48c0b4318b8e4111f396409a11502570f6051e199842123964dd3844ce0a53431649629138098056910411483733e7cf7ced38b8c2623d191cac366c4bbf1a8872e36202c57929a92424248a58d9d3234589aa5e983308265b983a8144090d211e289559f46e0e4b481c7808a6872a580dd3382667cf9f2183d92983a43a14d8b08b540c948daa92b1048f869c9b91ab9d9c30590257919b2271308bf05018902e19a326e05f0842495943cbe3cb847c500864dc83903cbbe765054f9f3d62854d030b62381242d142093f24d4c608639538ad48d20b590194304054104c9d6b0a31e4e1c8b36e95e98251204b78b933f5e6d1ba6ce1100146da992ab990f429024b9f3e7c194dd7c761015945240b33349a2be85200a30689a43723099188382aa1aedc3f3c09e1d3ec43205825b3a8c624970e2d43d4a4a6275a7040042f42b88a4df144ee9703133e7cf86a4e288d045bc24ecd9966fe436808cc4b1e2989a2a21bc756c13492e3409622bd92a8478144401969044d0e9f58326250e112396a3a5006119d113ac8e49269c1ab967e7cf9e2c7a40480a120e15e3f1c05caf3d211c0206650c7cdcb04766db425828d35530d9bd98b46b48ec4b95311550670844a8110512588b930007200965c863ab413050e603e04f9f3e20c0824e8892f5b331a152ba36f8b8b22bd8a67051543589cd136f2da2224f25468208f3f5a8dac23914829301cfa872652322a19d804c490c462e1e221b14a04481d70a9f3e7af3cf88c6827deab72a63813054d35360dd891cfe49380b08051e2c34246a0e2d68a902594584196530bb38631d486009b4b3a9db80187c8b84225bb28e98e2374215997f3e7cf0f2169d831564c34d58963c2869b300e5257ab9a40022c23b89247a9209ca8550e61829690a3c8cf95222418bb06639b1341097800c5942d26acd9208205c814bc1ba4a0a7cf9ed0fb520c9e464924d313ab9da61861644701c2a17c254c73279fcc945d3954071b4328cd1cb60f472a82de14503008b91e886801a621a96121fa81e484ad04d978a1895bcf9f3e2b440920c7102e24b06598a37a1159f36880ae7644f32725d0aa78f8e8634d42b395089cc3250e0780e080e589e3154cea4800b31d07222219d84fd12713195c5472a0a59f3e7a4502e5be3ed4c8c5839c0d085180a2d25e0338d833237017c730547b454b484840980924269cb35d118826ea4f132ef5d802a158017a7c7324e3d704046cc2624185ac813e7cf46e46361b1a0cb8489da054654165228f03692039c98b443320263a157148c93490a252675f435e5e53a7111fb762f1a80121490d741221f170519034ec30c570112962aa7cf9e1c98f6e21f9c42766270251b0314d5e158b20f20860a13868f64c65ac14327c6532f1d2d21694b0bb94ab8db3311c8808cbd53192d90b94a08b354461bbc5c9c98f84d1fcf9f3cf8688800c723014a391166436128d1450341973c6e0a670216cb38b028716f8224565593d1828c8976cc71d2049d003501e849289b2e671934876b62ab1e5c99d307c3449f3e78b130d79e04399196a6e0a0031e5ac68c5ca529094ca7c41d271820b1148701b024f1c2a7f310850e286a86e8ca8022684a15f08eb97c09e0640b8b0f4a70ab26e6ca08473e7cf26895853c359997e1e21790aa58a2125d1f48f542c949c08e68320bb30d93048ec61ad711492980c01cc8cd45802831ec77e55a4899248a424cd5a284a00bb2d2a225127a7cf9e0d01c0eb96215ed992a46e6005349c9ba7c1a08f626cc353aa45080435b904cb4cb0711823c167cbc31d2e2808c3dd112a78c8c921542c84425835a7412e5280d374a24dcf9f3d3b96acde017e91c2644ca396243a04882f62b60e5e64328282443e617b4632832a608ce3e26210ab1aec5801efc9b03e3569766893473c9164c94e9ac69615c105c457889f3e7c156055407cc8a0a4f11b293a114423648c488aedb8616e4196127063d4208cbc628039a4a39a238724a801241298051161c8b2c5c07d202261c7cead48a91a0986dbbc193e7cf44cc43b624838d68e0a8593088835c51fb6570d7b550e4bb242c209a8ea4b464e0651e26f47ba0c645003d29b2266e4dc12c69aa3031159f2731f8c4c29e983a2d22f6e227cf9e5c8093845c215a0d5477611d077814ac368c20315ca240e4ea47a51a1a4826509f45292ccc6588090080b66088c8592c7f2c7480910d456ae97170664f2f7a8d895706cfcf9f3ce330c0934348304a8151db301e588b74f2a090166159440051396849d9d26a43c90a946aa7cf21008e1cd140c9183f5211a4872487c018cd193885cea73834fca79305289f3e79892540b712f55834a8932e750cd994208b1e7c8168b82ca13b212c8886ca97c6621474558d5c002cd8ec158c114978417a45b302468068ac55631a013cf6203649cb884d3e7cf321cc375285da83ef87aa0ac6120252d74886e88b8272849b1c085a57ee43351a5238a38cd18077107aa1298337584e50e2450c1f92ce5c87b0529c22f22a0990d0c20b027cf9e5443a06f91b650c013172696bf2cae3a468b8d8d8ca4e9008bdc0c149cb876a79922022cc8048d07103a6d00d2e6a108050db918eac9418a95f4c3c84b065ed5d1f281d64f9f3d68c7e10ca6449d74a512e4818d1150a7ac5e3930ed9b6462e40552c89b02a0c79c12e20008314d4c2a34b1c0f2142026189182885aa47a9889e8500fac86219af7d2d8059f3e782371949d70a9a0c46e4bc9089652d1639e3620fd5b7331c0bb131188f6488527740d700362948b76357b89260abe6ca89b76ac038c4aca410022602b1ea110e5b310bc413e7cf8e44c9e7450f9c94219a6592c9020b181970d0821a725a0c33afd8bd48ba2b4471138036605ba10165012689ccb84b54b588d91959104d068f0142a8c9a2bb5cc0b9c04f67cf9e4460f590e48a3a1dc0498c90094aada164e91b903c0df0d6265f94248599f1cf17804d055bf3e686a94870a2c322942e428c402871daa581307ad084d84596c5e1168a9b4f9f3c63d3a3893b44e05a77320b2f88dcc067c54f09201e132360cbba41282818d25980570813a711830c06a5da7203889f36c9eaa14cdf176ea171d96656a391283894b04b139f3e7c5628901c1b1058830fcab692b183442d421499002a43c3c0af249a3c334e5e007724d930ec81977a3178296aca09303dbbc99199aa8694f8674da095248df1d1ab859a093e7cf22b543903082a640a5a9c90fd3ca1c5840a60d2019629221070b109e45163804ebdb267e20f1b08ed6ca98aa42c86ba102929259982ada8b7c4639664f081c46689c51e267cf9e8892170286b066f5bba0618aa81c15cc40f0101828c46253aa4f978c05a005c598ba02b60270c8d92436d5eb04c4a60b10a073f22157c97271a2a88b081e0860136444e2cf9f3d5c1525c50f0f20abe86dca4b4a75099063251a787d9c67081dc28e246804b087bc1d315b37c88a0c40d0b2c3cbd321464634804154b08648c091a9c2396c68a9f5428db79f3e7b86a216b2505e3ae95049c5161cc8662e9fbb072d21d20700c08925e807ea4e3d149061f92b2404831e5142ec931b1cf98a05640f4068e14232c856ba6a9db0d724e2b7453e7cf673181503107a5790a31d24095095c1889a06661cb0e6178b76144006849f911cbd699031de1e2ae86094474a1f4d25c9876f4b2004d86b72f2d3c336c19c050841c559127cf9e68e2a46207c162426257c192130ee23486416529082a12b6ab85808a7a20f845dfb614be44b44d0d4a4e95e945a100c052f144346e49828e84c8d645448c4cd661106cd24f9f3e09b3a209466f25f2b38e0820161470762b8c3a3e5832a60b1d80208d90b221461650e150f94ecc1b7269b2c48dd5938ad14ae06ce3c05a942072885a923cc232f45040959f3e7be3b25d0a887c3431b0933c12fe5a79864e0290f4731405c40040123ca36147425679a9024f260c70f522688ccb9d8ac0ab943048ac131a4aa7e35936770dd024e2cc3e393e7cf465970a90a65a20269b931e2202f687c1945a94cb10ca038080e8609548a313387e29896d9f33426a10110d492f36a6403605e4b7623480e98783a37e3d439225192d7a967cf9eaceca86ed3b478802822a920c732e222e14985ac08583006ca4c04951038d50be40217187ba4830c914c257141c5cf347048449648163f4b01981784ceb14e7e62354f4d4f9f3c3478a8569b572d110070dcb52c15f3b84dce15150580078e200708252970a746817aa061446c8e374cd64c3408a59156c45103cb54864ed973a692222c242e2955efa5039f3e78f36620a184aa6082d1cd30763a31f7e65c8226cd2002219c159509e2e1b2d0bf47101418c5d8394c24e1a8e926280275aaf202913a302c1ac6610f370e6d2c96d1498c7b3e7cf1d2044076d1885547d39232f994328ad4ad2c807808ac8c8298316c76a91ca81eedf935d005333c70b3d42e0a2c1c6c887865641760ad04b2488c257d045ca880e11074227cf9e9cf8d688d30108bd49d0c24d058cda4b762f15006f08ab878a1b1d8cec429049858115002c8683248e46c09317a655b240789bf94b8b9a667e1c74241cad3890a044e1a2cf9f3e5a52c6cc096aa83c1583c1cc7c357a274462003a60f8e410c2b94d125a71819dc93cd06840e09b0822bd6335cd4d9506adf4681092324671e93626458f948a39754e08289f3e7cc2c514892515e3a02fc54160dd29a4321680091a131329c2895851e2e1add796210c3a394688a4571142a2af993414089a5412e4171c75cb538f5c010c9983a2504dc93f3e7cf80863ad18fd9cc6c8879e52ecc0b062228074f82b72eda6147eb41497900c4732ec88943145a050981a96854da454683ca38417086111eb924302223d099c6649e43582067cf9f0d18f4abc9cb561850e58e189f1a74b0018a4e49641493f5e047b540886a866b0cb18e0d1887a78a98085c3c60c9e0945c90d1694dd6cb68d9c1d864664484249b0371454f9f3d33a042dc8e78f9525770082b427e400063533f2205ab97c599471211282288a3494f20e8a3d2940c6d097bb988dc405d2d0456261d3d826c7ab866891520dd81788f16999f3e79c54d109f1cb0433481c98616a4280767042d80c0491327c510241c5be06191153d31e4534b810c28c47a55f252446a359858261fab8438da7592023850050aa64a5a26953e7cf7a74bc726d904b8d0dd237259b80543a44b4f252428ad0ac34628d2d26e061802997078cc4196747190272edbc7367d59116416123cc140d782511733287cc281a2207cbe7cf9f05f9d6b002a17a202256ccd4801c8a11b64f8f92502029d46b86c48ec54ad421a31a82aa59904257ac9031e491f0c8a6940423f2061d944ed4f17384dcb4410122b0e562cf9f3c5b00629bb37ae1d259859b001c1459e8cbd62914921cc1a7c4067c05f9b0725b158830e1312465382e48a22789613b8099ac5348593790e4c3a609da3d968c8411eb422a9f3e7a02cad42e62763820eccc805688598922809b21109c05cd144166194bd40324122eec49e86c12a30ad469a653044b42093463a3dd4532b58aa8454fbf289d21c721c1b86d3e7cf58de52f225a38e7811f005111c9780d4e8c925843e5c685240d19fb62451d8e4694daa22c642d790de9f560908484b028f5e61b95672931c52c93938a2c09e128a5b08e667cf9ee068798e9a100682080070a3bc129480d568e4bf54b5bb428f63121f2e41d2f0c73650ed98a3618a883ee980548d532f705a031400653e8810f0b653171a31054a24e7014f9f3c88c324dcc5421d6002c296a596ce2be0860f2226543c36e14d8e35104368005026192a63d740d5b2522d0891a5013b62d17913218bbc487519c6aa87ac7e41447931a42e9f3e7c124c21393ee138043165901c28cb848a968f61080854a789974670ab6822d0483f255942268402241ce8c4f320475889d9b121232e06e944a5ef131688c54bd66e46b7313e7cf0cc9f436afda007e81ca42f15c137a7a435250d79d942c6bb7c99118648c23a584064269010b756a5b3c360c525132d71a1eb429938ce21502a8107511d3862d188c928c67cf9f31841107c70082d0d4494545bf0ab95a774b4420912df4c50609834249bb51eb0ec77228b8d7079486921de8c20651bc66723434a6e2c01c45b2f62241322c9020160ecfcf9f3e11454991005cd518714c24452830aa550112387cce1408c7109a3aac4aa58bd4b4942e1b94eca48d96981857609eb762620975a7c7133680b068845d191e20f227ef08019f3e7928f31b008041ebb1820ec9409c2825405a3124b0f4a3320d2996d93188e7c8a80cd582d78e110e8c1e19c7530aae140ca3e883cbaf6e846c5084e0a52c2cd8972c92337f3e7cf848d5806ab14a678f9d2d4e91b1650892ca847c54b3ae200d21140c12e8c21a64704037ade1af98ac1192419d931eaa2141855746221588e41204b9607839816cd09b7f1e7cf9ed2480484221f1cc4d42292421368c9cbb407479738da1ad2c6412b82883b82a9a2cc242c3096e853887b025a3903182a6af0f1194352bf66b14c602e8c0a8e0d73e0a6d44f9f3d7800a4cf1834892444a558343e4a13a101234b7c9cd908e846a63a24bb990bce2d82dd5b8046544c7a3d9a37f0de0a6c0d8911cee2c0403251616ca4ac5c1d4946a055069f3e7802221924829db1644707b4548029d70a06bd4cc64b32a28cc82f0c8395aada847cea22c7e3981a948c986160e64536dd73b5e604c24a7e312052de40431c08c281d49e013e7cf18299983ec0a8d46d458604b5c4a68110a83824cab8d0e0227d26283652163d545e38e84e8d8140bc8243445ba91e1df9e964d2946cc441d7614b262511ccc4f3574178027cf
  0x800000000000000000081000000000000000000490000000000000000000040000000000000000040000000000000000000000000000000000000004400000000000000000002000000000000000000029000000000000000003000000000000000000002040000000000000000010a40000000000000000126800000000000000014a12000000000000000521100000000000000004c8174000000000000000610840000000000000000164100000000000000400c6700000000000000957400000000000000004234e200000000000000820a99a000000000000027604a40000000000000b07004c000000000000041c72e200000000000008904f181000000000000a8a0b830800000000000c079b6d5c00000000000db6150b1400000000000889e8be15000000000007e0d924d280000000000976786ea200000000000319a43968c0000000000325870c256000000000097da111c87000000000015776bea2c8000000000ad4dc1eae88000000000cb78f421af800000000093e437bfcfd80000000034be7bbeb24c000000002a1dd27bebce00000000f8f07ffdaf3900000000c9b5db9676e580000000252ecfecf6fa8000000063a8fae79bfd000000008ecf3f5f5ef4300000006b6fd74fe617d0000000536b63ffd7afb8000000dfc7b2f5f0d1ba000000f69dfc1ed5ebde000000bf7fdf19322fef800000cdffeffa65723fc00000be95f73ffbfddfc00000bfdbfe5f3dfadff00000bfb5c8fff7f7eff00000fdbffed9fffd7ee40000f7ffffd1dfffbdda0000f7eabedffffdd3fa00007777efbfdbeffbfd0000d6ff7fffebed7ffdc000fd7fefffbff776b7e000ffdf7f6dfffcfffff000fffaffffffbffffa7800ffbddfffbffbffeffc007fffed7ffdfff7fffe00bffff7ffff7ffffbff00fff7fffffdfbfffdff80ffffffffff7ffffbfbc0ffffffffeffffffffde0ffffffffffeffffffff0fffffffffffffffffff8fffffffffffffffffffc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem valid80 : accept cert80 80 2053 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem case80 : (genus 80 : ℤ) ≤ ⌈(((80 : ℚ)^2-9*80+14)/12)⌉ :=
  (accept_valid valid80).upper (by decide) (by norm_num)

end PathFinite

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem small_path (n : ℕ) (h : n = 8 ∨ n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 34 ∨ n = 35 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 47 ∨ n = 56 ∨ n = 68 ∨ n = 80) :
    (OMA.S_oeis_a393289.genus n : ℤ) ≤ ⌈(((n : ℚ)^2-9*n+14)/12)⌉ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PathFinite.case8
  · exact PathFinite.case11
  · exact PathFinite.case13
  · exact PathFinite.case14
  · exact PathFinite.case15
  · exact PathFinite.case16
  · exact PathFinite.case17
  · exact PathFinite.case18
  · exact PathFinite.case19
  · exact PathFinite.case20
  · exact PathFinite.case22
  · exact PathFinite.case23
  · exact PathFinite.case25
  · exact PathFinite.case26
  · exact PathFinite.case27
  · exact PathFinite.case28
  · exact PathFinite.case30
  · exact PathFinite.case31
  · exact PathFinite.case32
  · exact PathFinite.case34
  · exact PathFinite.case35
  · exact PathFinite.case38
  · exact PathFinite.case39
  · exact PathFinite.case40
  · exact PathFinite.case42
  · exact PathFinite.case43
  · exact PathFinite.case44
  · exact PathFinite.case47
  · exact PathFinite.case56
  · exact PathFinite.case68
  · exact PathFinite.case80
end

section

/-! Local description of an oriented triangulation by its directed facial triples.
The last condition says each link has no proper nonempty successor-closed subset. -/
namespace PathMap
abbrev Edges := ℕ → ℕ → Prop
abbrev Cells := ℕ → ℕ → ℕ → Prop
def link (a b x y : ℕ) := x = a ∧ y = b ∨ x = b ∧ y = a
def corner (a b c x y z : ℕ) := x = a ∧ y = b ∧ z = c ∨ x = b ∧ y = c ∧ z = a ∨ x = c ∧ y = a ∧ z = b

structure MapOK (G : Edges) (F : Cells) : Prop where
  rev : ∀ {x y}, G x y → G y x
  ir : ∀ x, ¬ G x x
  rot : ∀ {x y z}, F x y z → F y z x
  incident : ∀ {x y}, G x y ↔ ∃ z, F x y z
  uniq : ∀ {x y z w}, F x y z → F x y w → z = w
  around : ∀ (v : ℕ) (P : ℕ → Prop), (∀ x y, F x v y → P x → P y) →
    ∀ i j, G v i → G v j → P i → P j

def CoversPath (n : ℕ) : Prop :=
  ∃ (G : Edges) (F : Cells) (p : ℕ → ℕ) (extra : List (ℕ × ℕ)),
    MapOK G F ∧ (∀ ⦃x y⦄, G x y → x < n) ∧
    (∀ i, i < n → p i < n) ∧ Set.InjOn p (Set.Iio n) ∧ extra.length ≤ 5 ∧
    (∀ i j, i < n → j < n → i+1 < j → G (p i) (p j)) ∧
    (∀ i, i+1 < n → G (p i) (p (i+1)) → ∃ e ∈ extra, link e.1 e.2 (p i) (p (i+1)))

def flipE (G : Edges) (a b c d : ℕ) : Edges := fun x y =>
  link c d x y ∨ G x y ∧ ¬link a b x y

def zig (F : Cells) (p : ℕ → ℕ) (s : Bool) (i : ℕ) : Prop :=
  if (i%2 == 0) == s then F (p i) (p (i+1)) (p (i+2))
  else F (p i) (p (i+2)) (p (i+1))

def seam (p : ℕ → ℕ) (m : ℕ) : Edges := fun a b =>
  ∃ i, 0 < i ∧ i + 2 < m ∧ link (p i) (p (i+1)) a b

def fanE (G : Edges) (p : ℕ → ℕ) (m v : ℕ) : Edges := fun a b =>
  (∃ i, i < m ∧ link v (p i) a b) ∨ G a b ∧ ¬seam p m a b

def used (p : ℕ → ℕ) (m : ℕ) (s : Bool) (a b c : ℕ) :=
  ∃ i, i+2 < m ∧ zig (fun x y z => corner x y z a b c) p s i

def stepAt (m i j : ℕ) := if m ≤ j then j else if j < i then m + j - i else j - i
def core (m y q : ℕ) : Edges := fun a b =>
  (a < m ∧ b < m ∧ a ≠ b ∧ stepAt m a b ≠ q ∧ stepAt m b a ≠ q) ∨
  (a < m ∧ m ≤ b ∧ b < m+y) ∨ (b < m ∧ m ≤ a ∧ a < m+y)
def Turns (m d : ℕ) (F : Cells) (L : List (ℕ × ℕ × ℕ)) :=
  ∀ a b c, b < m → (b%d, stepAt m b a, stepAt m b c) ∈ L → F a b c
end PathMap
end

section
namespace PathMap
/-! Numerical rotation constraints read off the triangular strips and flips in
Sections 4-7 of arXiv:2612.38167. Each triple specifies the residue of the
center and the successive incoming and outgoing offsets. -/
def needs (r s : ℕ) : List (ℕ × ℕ × ℕ) :=
  let m := 12*s
  let belt := [(0,m+1,m), (0,m,2), (2,1,3), (2,3,2), (1,m-2,m), (1,m,m+2)]
  match r with
  | 1 => [(1,6*s-1,6*s+1),(3,m-2,6*s-1),(3,6*s-1,6*s+1),(1,m-2,6*s-1)]
  | 2 => [(0,4*s+3,m),(1,8*s-1,m),(1,8*s-3,m+1),(0,4*s+1,m+1)]
  | 3 => [(1,8*s-1,2),(2,4*s-1,4*s+1),(2,4*s+1,2),(1,8*s-3,8*s-1),
          (3,2,m),(1,m-2,m+1)]
  | 4 => belt
  | 5 => [(1,m+3,1),(1,m+2,m+3)]
  | 6 => (2,m+3,m+2) :: belt
  | 7 => [(0,m+4,5),(1,m+4,5),(0,m+5,m-2),(2,m+4,m-4),(2,m+3,m+2)] ++ belt
  | 8 => [(0,m-1,10),(0,13,23),(0,23,18),(0,m+6,m-7),(0,m-7,6),
          (0,m,m+6),(0,m-13,m-22),(0,21,m-1)]
  | 10 => [(0,4*s+3,m+8),(1,4*s+3,m+8),(1,8*s+5,m+9),(0,8*s+5,m+9)]
  | _ => [(2,m+1,m+9),(1,7,m+9),(1,m+4,m+10),(0,4,m+10),(0,2,7),(2,m+7,6)]

def Start (r s m y q d : ℕ) : Prop :=
  ∃ F, MapOK (core m y q) F ∧ Turns m d F (needs r s)
end PathMap
end

section
/-! Lifting offset rows to all directed faces.  Letters are vertices fixed by translations. -/
namespace PathMap

def offset (m y q x : ℕ) := 0 < x ∧ x < m + y ∧ (x < m → x ≠ q ∧ x+q ≠ m)
def addV (m a b : ℕ) := if m ≤ b then b else if a+b < m then a+b else a+b-m
def back (m a b : ℕ) := if m ≤ a then a else if b < a then a-b else m+a-b

variable {m d y q i j a b c x z : ℕ} {R : Cells}

lemma okoff (hi : i < m) : core m y q i j ↔ offset m y q (stepAt m i j) := by
  unfold core offset stepAt
  split_ifs <;> omega

lemma unstep (hi : i < m) : addV m i (stepAt m i j) = j := by
  unfold addV stepAt
  split_ifs <;> omega

lemma tostep (hi : i < m) : stepAt m i (addV m i x) = x := by
  unfold addV stepAt
  split_ifs <;> omega

lemma add_lt (hi : i < m) (hx : x < m) : addV m i x < m := by
  unfold addV
  split_ifs <;> omega

lemma mod_addV (hi : i < m) (hx : x < m) : addV m i x = (i+x)%m := by
  unfold addV
  split_ifs
  · omega
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i+x), Nat.mod_eq_of_lt (by omega)]

lemma row_add (dv : d ∣ m) (hi : i < m) (hx : x < m) :
    addV m i x % d = (i % d + x) % d := by
  rw [mod_addV hi hx,Nat.mod_mod_of_dvd _ dv,Nat.mod_add_mod]

lemma step_rev (hi : i < m) (hj : j < m) (ne : i ≠ j) :
    stepAt m j i = m - stepAt m i j := by
  unfold stepAt
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
lemma step_turn (hi : i < m) (hj : j < m) (ne : a ≠ j) :
    stepAt m j a = back m (stepAt m i a) (stepAt m i j) := by
  unfold stepAt back
  split_ifs <;> omega

def triRows (m d : ℕ) (R : Cells) : Cells := fun i j k =>
  if j < m then R (j%d) (stepAt m j i) (stepAt m j k)
  else i < m ∧ R (i%d) (stepAt m i k) j

structure Book (m d y q : ℕ) (R : Cells) : Prop where
  dm : d ∣ m
  pos : 0 < d
  col : ∀ {p x z}, p < d → R p x z →
    offset m y q x ∧ offset m y q z ∧ x ≠ z ∧ (x < m ∨ z < m)
  next : ∀ {p x}, p < d → offset m y q x → ∃ z, R p x z
  single : ∀ {p x z w}, p < d → R p x z → R p x w → z = w
  special : ∀ {p z}, p < d → m ≤ z → offset m y q z → ∃! x, R p x z
  exchange : ∀ {p x z}, p < d → R p x z → z < m →
    R ((p+z)%d) (m-z) (back m x z)
  letter : ∀ {p x z}, p < d → R p x z → m ≤ z →
    R ((p+x)%d) z (m-x)
  connected : ∀ p, p < d → ∀ Q : ℕ → Prop, (∀ x z, R p x z → (Q x ↔ Q z)) →
    ∀ x z, offset m y q x → offset m y q z → Q x → Q z
  winding : ∀ a, m ≤ a → a < m+y → ∀ Q : ℕ → Prop,
    (∀ i x, i < m → R (i%d) a x → (Q i ↔ Q (addV m i x))) →
    ∀ i j, i < m → j < m → Q i → Q j

namespace Book
variable (B : Book m d y q R)
include B

lemma turn {i j k : ℕ} (h : triRows m d R i j k) : triRows m d R j k i := by
  unfold triRows at *
  by_cases hj : j < m
  · rw [if_pos hj] at h
    by_cases hk : k < m
    · rw [if_pos hk]
      have hp := Nat.mod_lt j B.pos
      have ⟨_,o,ne,_⟩ := B.col hp h
      have hk' : stepAt m j k < m := by unfold stepAt; split_ifs <;> omega
      have nk : j ≠ k := by have := o.1; unfold stepAt at this; split_ifs at this <;> omega
      have r := B.exchange hp h hk'
      rw [← row_add B.dm hj hk',unstep hj] at r
      rw [step_rev hj hk nk,step_turn hj hk (fun e => ne (by rw [e]))]
      exact r
    · rw [if_neg hk]
      exact ⟨hj, by simpa [stepAt, show m ≤ k by omega] using h⟩
  · rw [if_neg hj] at h
    obtain ⟨hi,h⟩ := h
    have hp := Nat.mod_lt i B.pos
    obtain ⟨o,_,_,ho⟩ := B.col hp h
    have hx : stepAt m i k < m := ho.resolve_right hj
    have hk : k < m := by unfold stepAt at hx; split_ifs at hx <;> omega
    have nk : i ≠ k := by have := o.1; unfold stepAt at this; split_ifs at this <;> omega
    have r := B.letter hp h (by omega)
    rw [← row_add B.dm hi hx,unstep hi] at r
    rw [if_pos hk,step_rev hi hk nk,show stepAt m k j = j by simp [stepAt,show m ≤ j by omega]]
    exact r

lemma inc (i j : ℕ) : core m y q j i ↔ ∃ k, triRows m d R i j k := by
  by_cases hj : j < m
  · rw [okoff hj]
    simp only [triRows,if_pos hj]
    constructor
    · intro h
      obtain ⟨z,hz⟩ := B.next (Nat.mod_lt _ B.pos) h
      exact ⟨addV m j z, by rwa [tostep hj]⟩
    · rintro ⟨k,h⟩
      exact (B.col (Nat.mod_lt _ B.pos) h).1
  constructor
  · intro h
    obtain ⟨hi,h1,h2⟩ : i < m ∧ m ≤ j ∧ j < m+y := by unfold core at h; omega
    have hj' : offset m y q j := ⟨by omega,h2,by omega⟩
    obtain ⟨x,hx,_⟩ := B.special (Nat.mod_lt i B.pos) h1 hj'
    exact ⟨addV m i x, by rw [triRows,if_neg hj,tostep hi]; exact ⟨hi,hx⟩⟩
  · rintro ⟨k,h⟩
    rw [triRows,if_neg hj] at h
    have h1 := (B.col (Nat.mod_lt _ B.pos) h.2).2.1.2.1
    exact Or.inr (Or.inr ⟨h.1,by omega,h1⟩)

lemma unique {i j k l : ℕ} (h : triRows m d R i j k) (g : triRows m d R i j l) : k = l := by
  by_cases hj : j < m
  · simp only [triRows,if_pos hj] at h g
    have e := B.single (Nat.mod_lt _ B.pos) h g
    simpa only [unstep hj] using congrArg (addV m j) e
  simp only [triRows,if_neg hj] at h g
  have hp := Nat.mod_lt i B.pos
  have e := (B.special hp (le_of_not_gt hj) (B.col hp h.2).2.1).unique h.2 g.2
  simpa only [unstep h.1] using congrArg (addV m i) e

omit B in
lemma swapCore (h : core m y q i j) : core m y q j i := by unfold core at *; tauto

lemma surface : MapOK (core m y q) (triRows m d R) := by
  refine ⟨fun h => swapCore h,fun x => ?_,fun h => B.turn h,?_,fun h k => B.unique h k,?_⟩
  · unfold core; omega
  · exact ⟨fun h => (B.inc _ _).mp (swapCore h),fun h => swapCore ((B.inc _ _).mpr h)⟩
  intro v P step i j hi hj pi
  have closed (a b : ℕ) (h : triRows m d R a v b) : P a ↔ P b := by
    refine ⟨step _ _ h,?_⟩
    intro pb
    let S := {x : ℕ // core m y q v x ∧ P x}
    have fin : {x | core m y q v x ∧ P x}.Finite :=
      (Set.finite_Iio (m+y)).subset (by
        intro x hx
        have := hx.1
        unfold core at this
        exact Set.mem_Iio.mpr (by omega))
    let : Finite S := fin.to_subtype
    have hx (x : S) : ∃ z : S, triRows m d R x v z := by
      obtain ⟨z,hz⟩ := (B.inc _ _).mp x.2.1
      exact ⟨⟨z,swapCore ((B.inc _ _).mpr ⟨_,B.turn hz⟩),step _ _ hz x.2.2⟩,hz⟩
    choose f hf using hx
    have inj : Function.Injective f := by
      intro x y e
      have g := hf x
      rw [e] at g
      exact Subtype.ext (B.unique (B.turn g) (B.turn (hf y)))
    have b' : core m y q v b := swapCore ((B.inc _ _).mpr ⟨_,B.turn h⟩)
    obtain ⟨w,hw⟩ := (Finite.injective_iff_surjective.mp inj) ⟨b,b',pb⟩
    have u := hf w
    rw [hw] at u
    have e : w.val = a := B.unique (B.turn u) (B.turn h)
    exact e ▸ w.2.2
  by_cases hv : v < m
  · let Q (u : ℕ) := P (addV m v u)
    have acts (x z : ℕ) (h : R (v%d) x z) : Q x ↔ Q z :=
      closed _ _ (by rw [triRows,if_pos hv,tostep hv,tostep hv]; exact h)
    have hh := B.connected _ (Nat.mod_lt v B.pos) Q acts _ _ ((okoff hv).mp hi) ((okoff hv).mp hj)
    simp only [Q,unstep hv] at hh
    exact hh pi
  · unfold core at hi hj
    apply B.winding v (by omega) (by omega) P _ i j (by omega) (by omega) pi
    intro k x hk h
    have tt : triRows m d R v k (addV m k x) := by
      rw [triRows,if_pos hk,tostep hk,show stepAt m k v = v by simp [stepAt,show m ≤ v by omega]]
      exact h
    exact (closed _ _ (B.turn (B.turn tt))).symm

end Book
end PathMap
end

section
namespace PathMap

/-- Change of labels by a unit modulo m, with letters unchanged. Mode 1 also
translates each numerical vertex by one. Mode 0 is the original labeling. -/
def Image (mode m x u : ℕ) : Prop :=
  if mode = 0 ∨ m ≤ x then x = u
  else u < m ∧ (if mode = 2 then ∃ k, 6*x + u = k*m else ∃ k, 4*x = k*m + u)

def Given (mode m d : ℕ) (R : Cells) (L : List (ℕ × ℕ × ℕ)) :=
  ∀ p a b, (p,a,b) ∈ L → ∃ x z,
    R (if mode=1 then (p+2)%3 else p) x z ∧ Image mode m x a ∧ Image mode m z b

def Source (r s mode m y q d : ℕ) :=
  ∃ R, Book m d y q R ∧ Given mode m d R (needs r s)

theorem sameStart {r s m y q d : ℕ} (A : Source r s 0 m y q d) :
    Start r s m y q d := by
  obtain ⟨R,h,w⟩ := A
  refine ⟨_,h.surface,?_⟩
  intro i j k hj h
  obtain ⟨x,z,v,e,g⟩ := w _ _ _ h
  simp [Image] at e g
  rw [triRows,if_pos hj,← e,← g]
  exact v
end PathMap
end

section
/-! The common part of the current rows. Each column contributes two orbits
of three corners, one orbit for each trivalent vertex. -/
namespace PathMap
abbrev Domino := ℕ × ℕ
abbrev Row := List Domino
structure Rail where
  m : ℕ
  h : ℕ
  c : ℕ
  u : ℕ
  l : ℕ

def orbit3 (m x y z : ℕ) : Row := [(x,y),(m-y,z),(m-z,m-x)]
def Regular3 (m x y z : ℕ) :=
  0 < x ∧ x < m ∧ 0 < z ∧ z < m ∧ 0 < y ∧ y < m ∧ (x = z+y ∨ x+m = z+y)
theorem spin3 {m x y z a b : ℕ} (ok : Regular3 m x y z) (e : (a,b) ∈ orbit3 m x y z) :
    0 < a ∧ a < m ∧ 0 < b ∧ b < m ∧ a ≠ b ∧ (m-b,back m a b) ∈ orbit3 m x y z := by
  unfold Regular3 at ok
  simp [orbit3] at e ⊢
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold back <;> split_ifs <;> omega

namespace Rail
variable (D : Rail)
def U (j : ℕ) := if j%2=0 then D.u+j/2 else D.u+D.c-1-j/2
def V (j : ℕ) := if j%2=0 then D.l-j/2 else D.l+1+j/2-D.c
def W (j : ℕ) := if j%2=0 then D.m-(D.c-1-j) else D.c-1-j
def col (j : ℕ) : Row :=
  orbit3 D.m (D.U j) (D.W j) (D.U (j+1)) ++
  orbit3 D.m (D.V j) (D.m-D.W j) (D.V (j+1))
def cells := (List.range D.h).flatMap D.col

def healthy := D.h < D.c ∧ 0 < D.u ∧ D.u + D.c ≤ D.m ∧ D.c ≤ D.l ∧ D.l < D.m
lemma valid (ok : D.healthy) {j : ℕ} (hj : j < D.h) :
    Regular3 D.m (D.U j) (D.W j) (D.U (j+1)) ∧
    Regular3 D.m (D.V j) (D.m-D.W j) (D.V (j+1)) := by
  unfold healthy at ok
  unfold Regular3 U V W
  split_ifs <;> omega

lemma size : D.cells.length = 6*D.h := by
  suffices ∀ t : List ℕ, (t.flatMap D.col).length = 6*t.length from
    by simpa [cells] using this (List.range D.h)
  intro t
  induction t with
  | nil => simp
  | cons a l ih => simp [ih,col,orbit3]; omega

lemma mem (a b : ℕ) : (a,b) ∈ D.cells ↔ ∃ j, j < D.h ∧ (a,b) ∈ D.col j := by
  simp [cells]
lemma closed (ok : D.healthy) {a b : ℕ} (h : (a,b) ∈ D.cells) :
    0 < a ∧ a < D.m ∧ 0 < b ∧ b < D.m ∧ a ≠ b ∧ (D.m-b,back D.m a b) ∈ D.cells := by
  obtain ⟨j,hj,h⟩ := (D.mem a b).mp h
  rw [D.mem]
  rcases List.mem_append.mp h with e | e
  · obtain ⟨p,q,r,s,t,u⟩ := spin3 (D.valid ok hj).1 e
    exact ⟨p,q,r,s,t,j,hj,List.mem_append_left _ u⟩
  · obtain ⟨p,q,r,s,t,u⟩ := spin3 (D.valid ok hj).2 e
    exact ⟨p,q,r,s,t,j,hj,List.mem_append_right _ u⟩

def ends : Row :=
  [(D.u,if D.h%2=0 then D.U D.h else D.V D.h),
   (D.l,if D.h%2=0 then D.V D.h else D.U D.h),
   (D.m-D.U D.h,D.m-D.u),(D.m-D.V D.h,D.m-D.l)]

lemma walk (ok : D.healthy) (P : ℕ → Prop)
    (step : ∀ x z, (x,z) ∈ D.cells → (P x ↔ P z)) :
    (∀ a b, (a,b) ∈ D.ends → (P a ↔ P b)) ∧
    ((∀ a b, (a,b) ∈ D.ends → P a) → ∀ x z, (x,z) ∈ D.cells → P x) := by
  have H (j : ℕ) (hj : j < D.h) :
      (P (D.U j) ↔ P (D.W j)) ∧ (P (D.W j) ↔ P (D.V (j+1))) ∧
      (P (D.V j) ↔ P (D.m-D.W j)) ∧ (P (D.m-D.W j) ↔ P (D.U (j+1))) ∧
      (P (D.m-D.U (j+1)) ↔ P (D.m-D.U j)) ∧
      (P (D.m-D.V (j+1)) ↔ P (D.m-D.V j)) := by
    have hc (x z : ℕ) (h : (x,z) ∈ D.col j) := step x z ((D.mem x z).mpr ⟨j,hj,h⟩)
    have hw := (D.valid ok hj).1.2.2.2.2.2.1
    refine ⟨hc _ _ ?_,hc _ _ ?_,hc _ _ ?_,hc _ _ ?_,hc _ _ ?_,hc _ _ ?_⟩ <;>
      simp [col,orbit3,Nat.sub_sub_self hw.le]
  have reach (j : ℕ) (hj : j ≤ D.h) :
      (P (D.U j) ↔ P (if j%2=0 then D.u else D.l)) ∧
      (P (D.V j) ↔ P (if j%2=0 then D.l else D.u)) ∧
      (P (D.m-D.U j) ↔ P (D.m-D.u)) ∧ (P (D.m-D.V j) ↔ P (D.m-D.l)) := by
    induction j with
    | zero => simp [U,V]
    | succ j ih =>
      obtain ⟨a,b,c,d,e,f⟩ := H j hj
      obtain ⟨g,h,i,k⟩ := ih (by omega)
      refine ⟨(d.symm.trans c.symm).trans (h.trans ?_), (b.symm.trans a.symm).trans (g.trans ?_),e.trans i,f.trans k⟩ <;>
        split_ifs <;> first | rfl | omega
  obtain ⟨hu,hv,nu,nv⟩ := reach D.h le_rfl
  constructor
  · intro a b e
    simp [ends] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · split_ifs with q <;> simp [q] at hu hv <;> tauto
    · split_ifs with q <;> simp [q] at hu hv <;> tauto
    · exact nu
    · exact nv
  · intro head x z h
    have p := head D.u _ (List.mem_cons_self ..)
    have q : P D.l := head _ (if D.h%2=0 then D.V D.h else D.U D.h) (by simp [ends])
    have r := nu.mp (head _ (D.m-D.u) (by simp [ends]))
    have s := nv.mp (head _ (D.m-D.l) (by simp [ends]))
    have all (i : ℕ) (hi : i ≤ D.h) :
        P (D.U i) ∧ P (D.V i) ∧ P (D.m-D.U i) ∧ P (D.m-D.V i) := by
      obtain ⟨g,h,i',k⟩ := reach i hi
      exact ⟨g.mpr (by split <;> assumption),h.mpr (by split <;> assumption),i'.mpr r,k.mpr s⟩
    obtain ⟨j,hj,e⟩ := (D.mem x z).mp h
    obtain ⟨a,b,c,d⟩ := all j hj.le
    obtain ⟨_,_,e1,e2⟩ := all (j+1) hj
    have hc := (H j hj).2.2.1.mp b
    have hd := (H j hj).1.mp a
    have hw := (D.valid ok hj).1.2.2.2.2.2.1
    simp [col,orbit3,Nat.sub_sub_self hw.le] at e
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
end Rail
end PathMap
end

section
namespace PathMap

def inside (a : Domino) (x : ℕ) := a.1 ≤ x ∧ x < a.2
def marks (m q : ℕ) := if q=0 then [] else [q,m-q]
def revI (m : ℕ) (a : Domino) : Domino := (m+1-a.2,m+1-a.1)
def mark (x : ℕ) : Domino := (x,x+1)
namespace Rail
variable (D : Rail)

def posPieces : Row :=
  [(D.c-D.h,D.c), (D.u,D.u + D.h/2+1), (D.u + D.c - (D.h+1)/2,D.u + D.c),
   (D.l+1-D.c,D.l+1-D.c+(D.h+1)/2), (D.l-D.h/2,D.l+1)]

def pieces := D.posPieces ++ D.posPieces.map (revI D.m)
def hit (x : ℕ) := (∃ z, (x,z) ∈ D.cells) ∨ ∃ a, (a,x) ∈ D.ends

lemma rails (ok : D.healthy) (i : ℕ) (hi : i ≤ D.h) :
    D.hit (D.U i) ∧ D.hit (D.V i) ∧ D.hit (D.m-D.U i) ∧ D.hit (D.m-D.V i) := by
  have n (x : ℕ) (j : ℕ) (hj : j < D.h) (z : ℕ) (hz : (x,z) ∈ D.col j) :
      D.hit x := Or.inl ⟨z,(D.mem _ _).mpr ⟨j,hj,hz⟩⟩
  have pos : D.hit (D.U i) ∧ D.hit (D.V i) := by
    rcases hi.eq_or_lt with e|e
    · subst i
      by_cases p : D.h%2=0
      · exact ⟨.inr ⟨D.u,by simp [ends,p]⟩,.inr ⟨D.l,by simp [ends,p]⟩⟩
      · exact ⟨.inr ⟨D.l,by simp [ends,p]⟩,.inr ⟨D.u,by simp [ends,p]⟩⟩
    exact ⟨n _ i e (D.W i) (by simp [col,orbit3]),n _ i e (D.m-D.W i) (by simp [col,orbit3])⟩
  refine ⟨pos.1,pos.2,?_⟩
  cases i with
  | zero =>
    exact ⟨.inr ⟨D.m-D.U D.h,by simp [ends,U]⟩,.inr ⟨D.m-D.V D.h,by simp [ends,V]⟩⟩
  | succ j =>
    exact ⟨n _ j hi (D.m-D.U j) (by simp [col,orbit3]),n _ j hi (D.m-D.V j) (by simp [col,orbit3])⟩

lemma takes (ok : D.healthy) {x : ℕ} (h : ∃ p ∈ D.posPieces, inside p x) :
    0 < x ∧ x < D.m ∧ D.hit x ∧ D.hit (D.m-x) := by
  have bd := ok
  unfold healthy at bd
  simp [posPieces,inside] at h
  refine ⟨by omega,by omega,?_⟩
  have u (i : ℕ) (a : i ≤ D.h) (b : D.U i = x) : D.hit x ∧ D.hit (D.m-x) :=
    b ▸ And.intro (D.rails ok i a).1 (D.rails ok i a).2.2.1
  have v (i : ℕ) (a : i ≤ D.h) (b : D.V i = x) : D.hit x ∧ D.hit (D.m-x) :=
    b ▸ And.intro (D.rails ok i a).2.1 (D.rails ok i a).2.2.2
  rcases h with h|h|h|h|h
  · let i := D.c-1-x
    have hi : i < D.h := by unfold i; omega
    have hw : D.hit (D.W i) := .inl ⟨D.V (i+1),(D.mem _ _).mpr
      ⟨i,hi,by simp [col,orbit3,Nat.sub_sub_self (D.valid ok hi).1.2.2.2.2.2.1.le]⟩⟩
    have hz : D.hit (D.m-D.W i) := .inl ⟨D.U (i+1),(D.mem _ _).mpr
      ⟨i,hi,by simp [col,orbit3]⟩⟩
    have hh : D.W i = x ∨ D.W i = D.m-x := by unfold W i; split <;> omega
    rcases hh with e|e
    · rw [← e]; exact ⟨hw,hz⟩
    · rw [e,Nat.sub_sub_self (show x ≤ D.m by omega)] at hz
      exact ⟨hz,e ▸ hw⟩
  · exact u (2*(x-D.u)) (by omega) (by unfold U; split <;> omega)
  · exact u (2*(D.u+D.c-1-x)+1) (by omega) (by unfold U; split <;> omega)
  · exact v (2*(x+D.c-D.l-1)+1) (by omega) (by unfold V; split <;> omega)
  · exact v (2*(D.l-x)) (by omega) (by unfold V; split <;> omega)

lemma cover (ok : D.healthy) {x : ℕ} (hx : 0 < x) (h : ∃ p ∈ D.pieces, inside p x) :
    D.hit x := by
  obtain ⟨p,hp,he⟩ := h
  rcases List.mem_append.mp hp with a|a
  · exact (D.takes ok ⟨p,a,he⟩).2.2.1
  obtain ⟨⟨i,j⟩,b,rfl⟩ := List.mem_map.mp a
  simp [revI,inside] at he
  have z : inside (i,j) (D.m-x) := by simp [inside]; omega
  have g := (D.takes ok ⟨(i,j),b,z⟩).2.2.2
  rwa [Nat.sub_sub_self (show x ≤ D.m by omega)] at g
end Rail

lemma partitioned (v x : ℕ) (l : Row) (lo : 0 < x) (hi : x < v)
    (eq : (v :: l.map Prod.fst).Perm (1 :: l.map Prod.snd)) :
    ∃ p ∈ l, inside p x := by
  by_contra! h
  let f (a : ℕ) := decide (a ≤ x)
  have s := eq.countP_eq f
  simp [f,not_le.mpr hi,lo,List.countP_map,show 1 ≤ x by omega] at s
  have h' : ∀ r : Row, (∀ a ∈ r, ¬inside a x) →
      r.countP (f ∘ Prod.fst) ≤ r.countP (f ∘ Prod.snd) := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      intro e
      have t := ih (fun b p => e b (by simp [p]))
      have u := e a (by simp)
      unfold inside at u
      simp only [List.countP_cons]
      unfold f at *
      simp only [Function.comp_apply,decide_eq_true_eq]
      split_ifs <;> omega
  have h0 := h' l h
  unfold f at h0
  omega
end PathMap
end

section
namespace PathMap

def blocked (m _y q : ℕ) (E : Row) (D : Rail) : Row :=
  D.pieces ++ ((E.map Prod.fst ++ marks m q).map mark) ++ D.ends.map (fun e => (e.2+1,e.2))
def checkWord (w : List ℕ) : Row := w.zip (w.drop 1 ++ w.take 1)

theorem propWord {w : List ℕ} {H : ℕ → Prop}
    (e : ∀ a b, (a,b) ∈ checkWord w → (H a ↔ H b)) :
    ∀ a ∈ w, ∀ b ∈ w, H a ↔ H b := by
  have l (x : ℕ) (u v : List ℕ) (h : ∀ a b, (a,b) ∈ ((x::u).zip (u++v)) → (H a ↔ H b)) :
      ∀ z ∈ x::u, H x ↔ H z := by
    induction u generalizing x with
    | nil => simp
    | cons y u ih =>
      intro z hz
      simp only [List.cons_append,List.zip_cons_cons,List.mem_cons] at h hz
      rcases hz with rfl|h'
      · rfl
      exact (h _ _ (.inl rfl)).trans (ih y (fun a b k => h a b (.inr k)) _ (List.mem_cons.mpr h'))
  cases w with
  | nil => simp
  | cons x t =>
    have hh := l x t [x] (by simpa [checkWord] using e)
    exact fun a ha b hb => (hh _ ha).symm.trans (hh _ hb)

structure Joined (D : Rail) (y q : ℕ) (E : Row) : Prop where
  fit : D.healthy
  gap : q < D.m
  circuit : ∃ w, (E ++ D.ends).Perm (checkWord w)
  exits : ∀ x z, (x,z) ∈ D.ends → z ∈ E.map Prod.fst
  tally : 6*D.h + E.length + (marks D.m q).length + 1 = D.m+y
  cut : let t := blocked D.m y q E D
        ((D.m+y) :: t.map Prod.fst).Perm (1 :: t.map Prod.snd)
  good : ∀ a b, (a,b) ∈ E → offset D.m y q b ∧ a ≠ b ∧ (a < D.m ∨ b < D.m)
  spec : ∀ b, D.m ≤ b → b < D.m+y → ∃! a, (a,b) ∈ E

namespace Joined
variable {D : Rail} {y q : ℕ} {E : Row}
def whole (D : Rail) (E : Row) := D.cells ++ E
def keys (D : Rail) (E : Row) (q : ℕ) := (whole D E).map Prod.fst ++ marks D.m q
variable (H : Joined D y q E)
include H

lemma complete : (keys D E q).Nodup ∧ (keys D E q).toFinset = Finset.Ico 1 (D.m+y) := by
  have sub : Finset.Ico 1 (D.m+y) ⊆ (keys D E q).toFinset := by
    intro x hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
    obtain ⟨p,hp,h⟩ := partitioned _ x _ lo hi H.cut
    rw [List.mem_toFinset,keys,whole,List.map_append,List.mem_append,List.mem_append]
    rcases List.mem_append.mp hp with hp|bad
    case inr =>
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp bad
      simp [inside] at h
      omega
    rcases List.mem_append.mp hp with a|a
    · rcases D.cover H.fit lo ⟨p,a,h⟩ with ⟨z,b⟩|⟨z,b⟩
      · exact .inl (.inl (List.mem_map.mpr ⟨_,b,rfl⟩))
      exact .inl (.inr (H.exits _ _ b))
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    have e : i = x := by simp [inside,mark] at h; omega
    subst i
    exact (or_assoc).mpr (Or.inr (List.mem_append.mp hi))
  have n : (keys D E q).length = (Finset.Ico 1 (D.m+y)).card := by
    simp only [keys,whole,List.length_append,List.length_map,D.size,Nat.card_Ico]
    have := H.tally
    omega
  have le := List.toFinset_card_le (l := keys D E q)
  rw [n] at le
  have eq := (Finset.eq_of_subset_of_card_le sub le).symm
  have aux (l : List ℕ) (h : l.toFinset.card = l.length) : l.Nodup := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.toFinset_cons,List.length_cons] at h
      have e : a ∉ t.toFinset := by
        intro e
        rw [Finset.insert_eq_of_mem e] at h
        have := List.toFinset_card_le (l:=t)
        omega
      rw [Finset.card_insert_of_notMem e] at h
      exact List.nodup_cons.mpr ⟨by simpa using e,ih (by omega)⟩
  exact ⟨aux _ (by rw [eq,n]),eq⟩

lemma first {x z : ℕ} (e : (x,z) ∈ whole D E) : offset D.m y q x := by
  obtain ⟨h1,h2⟩ := H.complete
  have hx : x ∈ (whole D E).map Prod.fst := List.mem_map.mpr ⟨_,e,rfl⟩
  have b : x ∈ Finset.Ico 1 (D.m+y) := by
    rw [← h2,List.mem_toFinset]
    exact List.mem_append_left _ hx
  have a := Finset.mem_Ico.mp b
  have k : x ∉ marks D.m q := fun e => (List.nodup_append.mp h1).2.2 x hx x e rfl
  unfold marks at k
  refine ⟨a.1,a.2,?_⟩
  intro h
  split_ifs at k <;> simp at k <;> omega

lemma someNext {x : ℕ} (h : offset D.m y q x) : ∃ z, (x,z) ∈ whole D E := by
  have e : x ∈ (keys D E q).toFinset := by
    rw [H.complete.2]
    exact Finset.mem_Ico.mpr ⟨h.1,h.2.1⟩
  rw [List.mem_toFinset,keys,List.mem_append] at e
  rcases e with e|e
  · obtain ⟨⟨i,j⟩,a,rfl⟩ := List.mem_map.mp e
    exact ⟨_,a⟩
  unfold marks at e
  split_ifs at e <;> simp at e
  have := H.gap
  unfold offset at h
  by_cases hh : x < D.m
  · have := h.2.2 hh
    omega
  omega

lemma unique {x a b : ℕ} (e : (x,a) ∈ whole D E) (g : (x,b) ∈ whole D E) : a = b := by
  have inj : Set.InjOn Prod.fst {z | z ∈ whole D E} :=
    List.inj_on_of_nodup_map (List.nodup_append.mp H.complete.1).1
  exact congrArg Prod.snd (inj e g rfl)

lemma valid {x z : ℕ} (e : (x,z) ∈ whole D E) :
    offset D.m y q x ∧ offset D.m y q z ∧ x ≠ z ∧ (x < D.m ∨ z < D.m) := by
  refine ⟨H.first e,?_⟩
  rcases List.mem_append.mp e with a|a
  · obtain ⟨p,r,t,u,v,k⟩ := D.closed H.fit a
    have b := H.first (List.mem_append_left E k)
    have := b.2.2 (by omega)
    exact ⟨⟨t,by omega,by omega⟩,v,.inl r⟩
  exact H.good _ _ a

lemma special {z : ℕ} (lo : D.m ≤ z) (hi : z < D.m+y) : ∃! a, (a,z) ∈ whole D E := by
  obtain ⟨a,h,u⟩ := H.spec z lo hi
  refine ⟨a,List.mem_append_right _ h,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (lo.not_gt (D.closed H.fit h).2.2.2.1).elim
  exact u i h

lemma connected (P : ℕ → Prop) (step : ∀ x z, (x,z) ∈ whole D E → (P x ↔ P z)) :
    ∀ x z, offset D.m y q x → offset D.m y q z → P x → P z := by
  obtain ⟨a,b⟩ := D.walk H.fit P (fun i j e => step i j (List.mem_append_left _ e))
  obtain ⟨w,hw⟩ := H.circuit
  have eq (i j : ℕ) (e : (i,j) ∈ checkWord w) : P i ↔ P j := by
    rcases List.mem_append.mp (hw.mem_iff.mpr e) with h|h
    · exact step _ _ (List.mem_append_right _ h)
    exact a _ _ h
  have ew (x z : ℕ) (e : (x,z) ∈ E ++ D.ends) : x ∈ w :=
    List.of_mem_zip (hw.mem_iff.mp e) |>.1
  have f : ∀ Q : ℕ → Prop, (∀ i j, (i,j) ∈ whole D E → (Q i ↔ Q j)) →
      (∀ i ∈ w,Q i) → ∀ x, offset D.m y q x → Q x := by
    intro Q r all x hx
    obtain ⟨z,hz⟩ := H.someNext hx
    rcases List.mem_append.mp hz with hh|hh
    · exact (D.walk H.fit Q (fun i j e => r i j (List.mem_append_left _ e))).2
        (fun i j e => all _ (ew _ _ (List.mem_append_right _ e))) _ _ hh
    exact all _ (ew _ _ (List.mem_append_left _ hh))
  intro x z hx hz px
  apply f P step _ z hz
  intro i hi
  by_contra h
  have he := f (fun k => ¬P k) (fun i j g => not_congr (step i j g))
    (fun u hu t => h ((propWord eq _ hu _ hi).mp t)) _ hx
  exact he px
end Joined
end PathMap
end

section
namespace PathMap
variable {m d z : ℕ} {R : Cells}

/-- Traverse in the reverse sense around a fixed letter. -/
def follow (R : Cells) (m d z : ℕ) (a : ℕ) : Row → Prop
  | [] => True
  | (p,x)::t => p = a%d ∧ x < m ∧ R p z x ∧ follow R m d z (a+x) t

def winds (R : Cells) (m d z : ℕ) :=
  ∃ L : Row, follow R m d z 0 L ∧ (∀ p, p < d → p ∈ L.map Prod.fst) ∧
    let total := (L.map Prod.snd).sum
    total%d = 0 ∧ ∃ k j, k*total = j*m+d ∨ k*total+d = j*m

lemma winding_ok (pos : 0 < d) (dv : d ∣ m) (h : winds R m d z)
    (P : ℕ → Prop) (step : ∀ i x, i < m → R (i%d) z x → (P i ↔ P (addV m i x))) :
    ∀ i j, i < m → j < m → P i → P j := by
  intro i j hi hj
  let Q (x : ℕ) := P (x%m)
  let good (x : ℕ) := ∀ u, u%d = 0 → (Q u ↔ Q (u+x))
  have zero : good 0 := fun _ _ => by simp
  have inc (a x : ℕ) (ha : good a) (hx : x < m) (r : R (a%d) z x) : good (a+x) := by
    intro u hu
    refine (ha u hu).trans ?_
    have e : (u+a)%m%d = a%d := by
      rw [Nat.mod_mod_of_dvd _ dv,← Nat.mod_add_mod u,hu,zero_add]
    rw [← e] at r
    have t := step _ _ (Nat.mod_lt _ (by omega)) r
    rw [mod_addV (Nat.mod_lt _ (by omega)) hx,Nat.mod_add_mod,add_assoc] at t
    exact t
  have path (L : Row) (s : ℕ) (hs : good s) (l : follow R m d z s L) :
      good (s+(L.map Prod.snd).sum) ∧ ∀ p ∈ L.map Prod.fst, ∃ a, a%d = p ∧ good a := by
    induction L generalizing s with
    | nil => simpa using hs
    | cons e t ih =>
      rcases e with ⟨p,x⟩
      rw [follow] at l
      obtain ⟨rfl,hx,r,h⟩ := l
      obtain ⟨a,b⟩ := ih _ (inc s x hs hx r) h
      refine ⟨by simpa [add_assoc] using a,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|g
      · exact ⟨s,rfl,hs⟩
      exact b p g
  obtain ⟨L,hl,all,ht,⟨k,v,hv⟩⟩ := h
  let t := (L.map Prod.snd).sum
  obtain ⟨g,seen⟩ := path L 0 zero hl
  rw [zero_add] at g
  have times (n : ℕ) : good (n*t) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      intro u hu
      rw [Nat.succ_mul,← add_assoc]
      apply (ih u hu).trans
      apply g
      rw [Nat.add_mod,hu,Nat.mul_mod,show t%d = 0 from ht]
      simp
  have per (x b : ℕ) : Q (x+b*m) ↔ Q x := by simp [Q]
  have unit : good d := by
    intro u hu
    rcases hv with e|e
    · change k*t = _ at e
      have r := times k u hu
      rw [e,add_comm (v*m),← add_assoc] at r
      exact r.trans (per _ _)
    · change k*t + d = _ at e
      have r := times k (u+d) (by rw [Nat.add_mod,hu]; simp)
      rw [add_assoc,add_comm d,e] at r
      exact (r.trans (per _ _)).symm
  have mult (v : ℕ) (hv : v%d = 0) : Q 0 ↔ Q v := by
    obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero hv
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (ih (by simp)).trans (unit _ (by simp))
  have reach (x : ℕ) (hx : x < m) : P 0 ↔ P x := by
    obtain ⟨a,e,ha⟩ := seen _ (all _ (Nat.mod_lt x pos))
    let u := x+(a+1)*m-a
    have add : u+a = x+(a+1)*m := Nat.sub_add_cancel (by
      have := Nat.mul_le_mul_left (a+1) (show 1 ≤ m by omega)
      omega)
    have divisible : u%d = 0 := by
      have hh : (u+a)%d = a%d := by
        rw [add,e,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dv]
        simp
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mod_eq_zero (by
        have r := Nat.ModEq.add_right_cancel' a
          (show u+a ≡ 0+a [MOD d] by simpa [Nat.ModEq] using hh)
        simpa [Nat.ModEq] using r))
    have t0 := (mult _ divisible).trans (ha _ divisible)
    rw [add] at t0
    have t1 := t0.trans (per _ _)
    simpa [Q,Nat.mod_eq_of_lt hx] using t1
  exact (reach _ hj).mp ∘ (reach _ hi).mpr

end PathMap
end

section
namespace PathMap
namespace Test
abbrev A := ℕ × ℕ
abbrev Link := A × A
abbrev Links := List Link

def atN (t : ℕ) (a : A) := a.1+a.2*t
def expr (t : ℕ) (X : Links) : Row := X.map (Prod.map (atN t) (atN t))
def plus (a b : A) : A := (a.1+b.1,a.2+b.2)
def val (n : ℕ) : A := (n,0)
def lt (a b : A) := decide (a.1 < b.1 ∧ a.2 ≤ b.2)
def apart (a b : A) := lt a b || lt b a
def letter (m a : A) := decide (m.1 ≤ a.1 ∧ m.2 ≤ a.2)

variable {t d y p : ℕ} {x z m q : A}

@[simp] theorem valE (n t : ℕ) : atN t (val n) = n := by simp [atN,val]
@[simp] theorem plusE (a b : A) (t : ℕ) :
    atN t (plus a b) = atN t a + atN t b := by simp [plus,atN,add_mul]; omega
theorem ltE (h : lt x z) (t : ℕ) : atN t x < atN t z := by
  simp [lt] at h
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)
theorem letterE (h : letter x z) (t : ℕ) : atN t x ≤ atN t z := by
  simp [letter] at h
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)
theorem apartE (h : apart x z) (t : ℕ) : atN t x ≠ atN t z := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · exact (ltE a t).ne
  exact (ltE a t).ne'

def sound (m q : A) (y : ℕ) (x z : A) :=
  lt (val 0) z && lt z (plus m (val y)) &&
  (letter m z || (apart z q && apart (plus z q) m)) &&
  apart x z && (lt x m || lt z m)

lemma soundE (h : sound m q y x z) (t : ℕ) :
    offset (atN t m) y (atN t q) (atN t z) ∧
    atN t x ≠ atN t z ∧ (atN t x < atN t m ∨ atN t z < atN t m) := by
  simp only [sound,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ := h
  refine ⟨⟨by simpa using ltE a t,by simpa using ltE b t,?_⟩,apartE e t,
    f.imp (fun u => ltE u t) (fun u => ltE u t)⟩
  intro l
  rcases c with c|⟨r,s⟩
  · exact (l.not_ge (letterE c t)).elim
  exact ⟨apartE r t,by simpa using apartE s t⟩

def residues (d p : ℕ) (x : A) := (p+x.1)%d
def triple (m : A) (d : ℕ) (E : ℕ → Links) (p : ℕ) (x z : A) :=
  if lt z m then
    decide (z.2%d = 0) && (E (residues d p z)).any (fun (a,b) =>
      plus a z == m && ((letter m x && b == x) ||
      (lt x m && ((lt z x && plus b z == x) || (lt x z && plus b z == plus m x)))))
  else
    letter m z && lt x m && decide (x.2%d = 0) &&
    (E (residues d p x)).any (fun (a,b) => a == z && plus b x == m)

lemma modE (p t : ℕ) (h : x.2%d = 0) :
    residues d p x = (p+atN t x)%d := by
  rw [atN,← add_assoc,Nat.add_mod (p+x.1),Nat.mul_mod,h]
  simp [residues]

variable {E : ℕ → Links}
lemma turnE (h : triple m d E p x z) (t : ℕ) :
    if atN t z < atN t m then
      (atN t m - atN t z,back (atN t m) (atN t x) (atN t z)) ∈ expr t (E ((p+atN t z)%d))
    else (atN t z,atN t m-atN t x) ∈ expr t (E ((p+atN t x)%d)) := by
  unfold triple at h
  split at h
  next u =>
    rw [if_pos (ltE u t)]
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
      Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨g,⟨a,b⟩,r,h1,h2⟩ := h
    rw [← modE p t g]
    apply List.mem_map.mpr
    refine ⟨(a,b),r,Prod.ext ?_ ?_⟩
    · have h' := congrArg (atN t) h1
      simp only [plusE] at h'
      dsimp; exact (Nat.eq_sub_of_add_eq h')
    · change atN t b = back _ _ _
      rcases h2 with ⟨e,rfl⟩|⟨e,⟨l,f⟩|⟨l,f⟩⟩
      · simp [back,letterE e t]
      · have := congrArg (atN t) f
        simp only [plusE] at this
        simp [back,(ltE e t).not_ge,ltE l t]; omega
      · have := congrArg (atN t) f
        simp only [plusE] at this
        simp [back,(ltE e t).not_ge,(ltE l t).not_gt]; omega
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨e,le⟩,u⟩,⟨a,b⟩,r,rfl,f⟩ := h
    rw [if_neg (letterE e t).not_gt,← modE p t u]
    have := congrArg (atN t) f
    simp only [plusE] at this
    exact List.mem_map.mpr ⟨(_,b),r,Prod.ext rfl (by dsimp; omega)⟩
end Test
end PathMap
end

section
namespace PathMap.Test

structure Input where
  m : A
  q : A
  d : ℕ
  y : ℕ
  ends : Links
  pieces : Links
  gaps : List A

structure Compatible (C : Input) (D : Rail) (t : ℕ) : Prop where
  health : D.healthy
  width : atN t C.m = D.m
  period : C.d ∣ D.m
  large : atN t C.q < D.m
  endpoints : expr t C.ends = D.ends
  ranges : expr t C.pieces = D.pieces
  omitEq : C.gaps.map (atN t) = marks D.m (atN t C.q)

def clean (m : A) (E : Links) (j : ℕ) : Bool :=
  let z := plus m (val j)
  E.any fun (a,b) => b == z && E.all fun (x,y) => apart y z || x == a

theorem cleanE {m : A} {j t : ℕ} {E : Links} (h : clean m E j) :
    ∃! a, (a,atN t m+j) ∈ expr t E := by
  simp only [clean,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨a,b⟩,r,rfl,k⟩ := h
  refine ⟨atN t a,List.mem_map.mpr ⟨_,r,by simp⟩,?_⟩
  intro i hi
  obtain ⟨⟨x,y⟩,hy,eq⟩ := List.mem_map.mp hi
  simp at eq
  rcases k (x,y) hy with l|l
  · exact (apartE l t (by simpa using eq.2)).elim
  · exact eq.1.symm.trans (congrArg _ l)

def arcs (w : List A) := w.zip (w.drop 1 ++ w.take 1)
def spanTests (C : Input) (E : Links) :=
  let blocks := C.pieces ++ ((E.map Prod.fst ++ C.gaps).map fun a => (a,plus a (val 1)))
  let blocks := blocks ++ C.ends.map (fun e => (plus e.2 (val 1),e.2))
  (plus C.m (val C.y) :: blocks.map Prod.fst).isPerm (val 1 :: blocks.map Prod.snd)

theorem spanE {C : Input} {D : Rail} {t : ℕ} {E : Links} (c : Compatible C D t)
    (h : spanTests C E) :
    let l := blocked D.m C.y (atN t C.q) (expr t E) D
    ((D.m + C.y) :: l.map Prod.fst).Perm (1 :: l.map Prod.snd) := by
  have eq := (List.isPerm_iff.mp h).map (atN t)
  dsimp [blocked]
  rw [← c.ranges, ← c.omitEq, ← c.endpoints, ← c.width]
  simpa [List.map_map,Function.comp_def,expr,mark,Prod.map] using eq

structure Record where
  inp : Input
  width0 : ℕ
  data : List (List A)

namespace Record
variable (B : Record)
def word (p : ℕ) := B.data[p]?.getD []
def ext (p : ℕ) := (arcs (B.word p)).diff B.inp.ends
def rel (D : Rail) (t p a b : ℕ) := (a,b) ∈ Joined.whole D (expr t (B.ext p))
def rowTest (p : ℕ) :=
  let C := B.inp
  let E := B.ext p
  ((E ++ C.ends).isPerm (arcs (B.word p))) &&
    (C.ends.all fun e => (E.map Prod.fst).contains e.2) &&
    decide (E.length = B.width0) && spanTests C E &&
    ((List.range C.y).all (clean C.m E)) &&
    (E.all fun (a,b) => sound C.m C.q C.y a b && triple C.m C.d B.ext p a b)
def test := decide (0 < B.inp.d) && (List.range B.inp.d).all B.rowTest

variable {B} {D : Rail} {t p : ℕ}
structure Fits (B : Record) (D : Rail) (t : ℕ) extends Compatible B.inp D t where
  tally : 6*D.h + B.width0 + B.inp.gaps.length + 1 = D.m+B.inp.y

lemma join (c : Fits B D t) (h : B.test) (hp : p < B.inp.d) :
    Joined D B.inp.y (atN t B.inp.q) (expr t (B.ext p)) := by
  have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p (List.mem_range.mpr hp)
  simp only [rowTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    List.contains_iff_mem] at e
  obtain ⟨⟨⟨⟨⟨circuit,exit⟩,len⟩,cut⟩,letter⟩,good⟩ := e
  refine ⟨c.health,c.large,?_,?_,?_,spanE c.toCompatible cut,?_,?_⟩
  · refine ⟨(B.word p).map (atN t),?_⟩
    rw [← c.endpoints]
    have perm := (List.isPerm_iff.mp circuit).map (Prod.map (atN t) (atN t))
    have L (a b : List A) : (a.zip b).map (Prod.map (atN t) (atN t)) =
        (a.map (atN t)).zip (b.map (atN t)) := by
      induction a generalizing b with
      | nil => simp
      | cons x xs ih => cases b <;> simp [ih]
    simpa only [expr,arcs,checkWord,L,List.map_append,List.map_drop,List.map_take] using perm
  · intro a b g
    rw [← c.endpoints] at g
    obtain ⟨⟨u,v⟩,r,he⟩ := List.mem_map.mp g
    simp at he
    obtain ⟨w,hw,ev⟩ := List.mem_map.mp (exit (u,v) r)
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hw,rfl⟩,by simpa [ev] using he.2⟩
  · rw [← c.omitEq,expr,List.length_map,List.length_map,len]
    exact c.tally
  · intro a b g
    obtain ⟨⟨u,v⟩,r,he⟩ := List.mem_map.mp g
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    rw [← c.width]
    exact soundE (good (u,v) r).1 _
  · intro b lo hi
    have e := cleanE (t:=t) (letter (b-D.m) (by omega))
    rwa [c.width,Nat.add_sub_of_le lo] at e

lemma edge (c : Fits B D t) (h : B.test) (hp : p < B.inp.d) {x z : ℕ}
    (e : B.rel D t p x z) :
    if z < D.m then B.rel D t ((p+z)%B.inp.d) (D.m-z) (back D.m x z)
    else B.rel D t ((p+x)%B.inp.d) z (D.m-x) := by
  rcases List.mem_append.mp e with g|g
  · have v := D.closed c.health g
    rw [if_pos v.2.2.2.1]
    exact List.mem_append_left _ v.2.2.2.2.2
  obtain ⟨⟨u,v⟩,r,l⟩ := List.mem_map.mp g
  simp at l
  obtain ⟨rfl,rfl⟩ := l
  have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p (List.mem_range.mpr hp)
  have j := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2 (u,v) r
  have a := turnE (Bool.and_eq_true_iff.mp j).2 t
  rw [c.width] at a
  split_ifs at a ⊢ <;> exact List.mem_append_right _ a

lemma result (c : Fits B D t) (h : B.test)
    (letters : ∀ j, j < B.inp.y → winds (B.rel D t) D.m B.inp.d (D.m+j)) :
    Book D.m B.inp.d B.inp.y (atN t B.inp.q) (B.rel D t) := by
  have pos : 0 < B.inp.d := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  refine ⟨c.period,pos,fun hp e => (join c h hp).valid e,
    fun hp e => (join c h hp).someNext e,fun hp a b => (join c h hp).unique a b,
    fun hp k ho => (join c h hp).special k ho.2.1,?_,?_,
    fun p hp => (join c h hp).connected,?_⟩
  · intro p x z hp e hz
    simpa only [if_pos hz] using edge c h hp e
  · intro p x z hp e hz
    simpa only [if_neg hz.not_gt] using edge c h hp e
  · intro a lo hi
    have l := letters (a-D.m) (by omega)
    rw [Nat.add_sub_of_le lo] at l
    exact winding_ok pos c.period l

end Record
end PathMap.Test
end

section
namespace PathMap.Test

def lin (a b : ℕ) : A := (a,b-a)
def linList (a b : Row) : Links := a.zipWith (fun x y => (lin x.1 y.1,lin x.2 y.2)) b
def board (b c : Rail) (q q' d y : ℕ) : Input :=
  ⟨lin b.m c.m,lin q q',d,y,linList b.ends c.ends,linList b.pieces c.pieces,
    (marks b.m q).zipWith lin (marks c.m q')⟩

def readRow (e n : ℕ) : List A :=
  (List.range (e+4)).map fun i => ((n >>> (13*i)) % 128,(n >>> (13*i+7)) % 64)
def sheet (b c : Rail) (q q' d y e : ℕ) (w : List ℕ) : Record :=
  ⟨board b c q q' d y,e,w.map (readRow e)⟩

abbrev Route := List (ℕ × A)
def stepCheck (B : Record) (z : A) (a : A) : Route → Bool
  | [] => true
  | (p,x)::w =>
    decide (p = a.1%B.inp.d ∧ a.2%B.inp.d=0) && lt x B.inp.m &&
    (B.ext p).contains (z,x) && stepCheck B z (plus a x) w
def itinerary (t : ℕ) (w : Route) := w.map (Prod.map id (atN t))
def cost : Route → A
  | [] => (0,0)
  | (_,x)::w => plus x (cost w)
def mult (k : ℕ) (a : A) : A := (k*a.1,k*a.2)
def touring (B : Record) (j : ℕ) (w : Route) (k v : ℕ) :=
  let C := B.inp
  let x := cost w
  let z := mult v C.m
  stepCheck B (plus C.m (val j)) (val 0) w &&
  ((List.range C.d).all fun p => (w.map Prod.fst).contains p) &&
  decide (x.1%C.d = 0 ∧ x.2%C.d = 0) &&
  (mult k x == plus z (val C.d) || plus (mult k x) (val C.d) == z)
variable {B : Record} {D : Rail} {t j k v : ℕ} {w : Route}

theorem runCheck (c : B.Fits D t) (z a : A) (h : stepCheck B z a w) :
    follow (B.rel D t) D.m B.inp.d (atN t z) (atN t a) (itinerary t w) := by
  induction w generalizing a with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨p,x⟩ := e
    simp only [stepCheck,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨rfl,m⟩,lx⟩,mem⟩,next⟩ := h
    have f := ltE lx t
    rw [c.width] at f
    refine ⟨?_,f,List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩),?_⟩
    · simp [atN,Nat.add_mod,Nat.mul_mod,m]
    · simpa only [plusE,itinerary] using ih _ next

theorem wind (c : B.Fits D t) (h : touring B j w k v) :
    winds (B.rel D t) D.m B.inp.d (D.m+j) := by
  simp only [touring,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.mem_range,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,p,q⟩,e⟩ := h
  refine ⟨itinerary t w,by simpa [c.width] using runCheck c _ _ a,?_,?_⟩
  · simpa [itinerary,List.map_map,Function.comp_def] using b
  have s (u : Route) : ((itinerary t u).map Prod.snd).sum = atN t (cost u) := by
    induction u with
    | nil => simp [itinerary,cost,atN]
    | cons x l ih =>
      obtain ⟨k,z⟩ := x
      simp only [itinerary,List.map_cons,List.sum_cons,cost,plusE,Prod.map] at ih ⊢
      exact congrArg (atN t z + ·) ih
  dsimp only
  rw [s]
  refine ⟨by simp [atN,Nat.add_mod,Nat.mul_mod,p,q],k,v,?_⟩
  have mm (k : ℕ) (a : A) : atN t (mult k a) = k*atN t a := by
    simp [atN,mult,mul_add,mul_assoc]
  rcases e with e|e
  · left; simpa only [plusE,mm,c.width,valE] using congrArg (atN t) e
  · right; simpa only [plusE,mm,c.width,valE] using congrArg (atN t) e

end PathMap.Test
end

section
namespace PathMap.Test
abbrev Targets := List (ℕ × A × A)
def project (t : ℕ) (w : Targets) :=
  w.map fun e => (e.1,atN t e.2.1,atN t e.2.2)
def expected (r b d : ℕ) : Targets :=
  (needs r b).zipWith (fun x y => (x.1,lin x.2.1 y.2.1,lin x.2.2 y.2.2)) (needs r (b+d))
def hitCheck (m : A) (mode : ℕ) (x a : A) :=
  if mode = 0 ∨ m.1 ≤ x.1 then (decide (mode=0) || letter m x) && x == a
  else lt x m && lt a m && (List.range 7).any fun k =>
    if mode=2 then plus (mult 6 x) a == mult k m else mult 4 x == plus (mult k m) a
def demand (B : Record) (mode : ℕ) (L : Targets) :=
  L.all fun e =>
    (B.ext (if mode=1 then (e.1+2)%3 else e.1)).any fun w =>
      hitCheck B.inp.m mode w.1 e.2.1 && hitCheck B.inp.m mode w.2 e.2.2

theorem hit {m x a : A} {mode : ℕ} (t : ℕ) (h : hitCheck m mode x a) :
    Image mode (atN t m) (atN t x) (atN t a) := by
  unfold Image
  unfold hitCheck at h
  split at h
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rw [if_pos (h.1.imp id (fun k => letterE k t)), h.2]
  next nh =>
    simp only [Bool.and_eq_true,List.any_eq_true] at h
    obtain ⟨⟨x0,a0⟩,k,_,e⟩ := h
    rw [if_neg (not_or.mpr ⟨(not_or.mp nh).1,(ltE x0 t).not_ge⟩)]
    have mm (k : ℕ) (u : A) : atN t (mult k u) = k*atN t u := by
      simp [atN,mult,mul_add,mul_assoc]
    refine ⟨ltE a0 t,?_⟩
    split_ifs at e ⊢ <;> exact ⟨k,by simpa only [plusE,mm] using congrArg (atN t) (eq_of_beq e)⟩

theorem supply {B : Record} {t r s mode : ℕ} {D : Rail} {L : Targets}
    (c : B.Fits D t) (h : B.test)
    (w : ∀ j, j < B.inp.y → winds (B.rel D t) D.m B.inp.d (D.m+j))
    (a : demand B mode L) (g : project t L = needs r s) :
    Source r s mode D.m B.inp.y (atN t B.inp.q) B.inp.d := by
  refine ⟨_,Record.result c h w,?_⟩
  intro p x y e
  rw [← g] at e
  obtain ⟨⟨i,u,v⟩,ha,eq⟩ := List.mem_map.mp e
  dsimp at eq
  cases eq
  obtain ⟨⟨z,b⟩,he,s⟩ := List.any_eq_true.mp (List.all_eq_true.mp a _ ha)
  have h1 := hit t (Bool.and_eq_true_iff.mp s).1
  have h2 := hit t (Bool.and_eq_true_iff.mp s).2
  rw [c.width] at h1 h2
  exact ⟨_,_,List.mem_append_right _ (List.mem_map.mpr ⟨_,he,rfl⟩),h1,h2⟩

end PathMap.Test
end

section
namespace PathMap

variable {G : Edges} {F : Cells} {a b c d m v : ℕ} {s : Bool} {p : ℕ → ℕ}

private lemma side (H : MapOK G F) (h : F a b c) : G a b :=
  H.incident.mpr ⟨_, h⟩

private lemma apart (H : MapOK G F) (h : G a b) : a ≠ b :=
  fun e => H.ir _ (e ▸ h)

private lemma turn {x y z : ℕ} (h : corner a b c x y z) : corner a b c y z x := by
  grind only [corner]

private lemma intact {x y z : ℕ} (H : MapOK G F) (h : F a b c) (k : F b a d)
    (f : F x y z) (u : ¬corner a b c x y z) (w : ¬corner b a d x y z) :
    ¬link a b x y := by
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact u (.inl ⟨rfl, rfl, H.uniq f h⟩)
  · exact w (.inl ⟨rfl, rfl, H.uniq f k⟩)

set_option maxHeartbeats 900000 in
theorem MapOK.replace (H : MapOK G F) (h : F a b c) (k : F b a d)
    (ne : c ≠ d) (miss : ¬G c d) :
    ∃ U, MapOK (flipE G a b c d) U ∧ U b c d ∧ U a d c ∧
      ∀ ⦃x y z⦄, F x y z → ¬corner a b c x y z → ¬corner b a d x y z → U x y z := by
  have bc := side H (H.rot h)
  have ca := side H (H.rot (H.rot h))
  have ad := side H (H.rot k)
  have db := side H (H.rot (H.rot k))
  have ab' := apart H (side H h)
  have bc' := apart H bc
  have ca' := apart H ca
  have ad' := apart H ad
  have db' := apart H db
  let R : Cells := fun x y z => F x y z ∧ ¬corner a b c x y z ∧ ¬corner b a d x y z
  let T : Cells := fun x y z => corner b c d x y z ∨ corner a d c x y z
  let U : Cells := fun x y z => R x y z ∨ T x y z
  have bcd : U b c d := .inr (.inl (.inl ⟨rfl,rfl,rfl⟩))
  have adc : U a d c := .inr (.inr (.inl ⟨rfl,rfl,rfl⟩))
  have rot {x y z} : U x y z → U y z x := by
    rintro (⟨f,u,w⟩|g|g)
    · exact .inl ⟨H.rot f, fun e => u (turn (turn e)), fun e => w (turn (turn e))⟩
    · exact .inr (.inl (turn g))
    · exact .inr (.inr (turn g))
  have cdb := rot bcd
  have dbc := rot cdb
  have dca := rot adc
  have cad := rot dca
  have disj {x y z w} (r : R x y z) (t : T x y w) : False := by
    obtain ⟨f,i,j⟩ := r
    rcases t with ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|
      (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩))
    · exact i (.inr (.inl ⟨rfl,rfl,H.uniq f (H.rot h)⟩))
    · exact miss (side H f)
    · exact j (.inr (.inr ⟨rfl,rfl,H.uniq f (H.rot (H.rot k))⟩))
    · exact j (.inr (.inl ⟨rfl,rfl,H.uniq f (H.rot k)⟩))
    · exact miss (H.rev (side H f))
    · exact i (.inr (.inr ⟨rfl,rfl,H.uniq f (H.rot (H.rot h))⟩))
  refine ⟨U, ⟨?_, ?_, @rot, ?_, ?_, ?_⟩, bcd, adc, fun _ _ _ f i j => .inl ⟨f,i,j⟩⟩
  · rintro x y (e|⟨e,n⟩)
    · left; grind only [link]
    exact .inr ⟨H.rev e, by grind only [link]⟩
  · intro x
    have := H.ir x
    grind only [flipE, link]
  · intro x y
    constructor
    · rintro (e|⟨e,n⟩)
      · grind only [link]
      obtain ⟨z,f⟩ := H.incident.mp e
      by_cases r : R x y z
      · exact ⟨_,.inl r⟩
      unfold R at r; grind only [corner, link]
    · rintro ⟨z,r|t⟩
      · exact .inr ⟨side H r.1, intact H h k r.1 r.2.1 r.2.2⟩
      unfold T at t; grind only [corner, flipE, link]
  · rintro x y z w (r|t) (r'|t')
    · exact H.uniq r.1 r'.1
    · exact (disj r t').elim
    · exact (disj r' t).elim
    unfold T at t t'; grind only [corner]
  · intro u P step i j gi gj pi
    classical
    let Q := fun x => if link a b u x then (if u = a then P c else P d) else P x
    have go {x y z} (f : U x y z) (e : y = u) : P x → P z := step x z (e ▸ f)
    have pass (x y) (f : F x u y) : Q x → Q y := by
      by_cases r : R x u y
      · have fx := intact H h k f r.2.1 r.2.2
        have ry : R u y x :=
          ⟨H.rot f, fun e => r.2.1 (turn (turn e)), fun e => r.2.2 (turn (turn e))⟩
        have fy := intact H h k ry.1 ry.2.1 ry.2.2
        have fx' : ¬link a b u x := by grind only [link]
        simpa only [Q, if_neg fx', if_neg fy] using step x y (.inl r)
      have h1 := go bcd
      have h2 := go cdb
      have h3 := go dbc
      have h4 := go adc
      have h5 := go dca
      have h6 := go cad
      simp only [Q]
      unfold R at r; grind only [link, corner]
    have allQ (x) (g : G u x) : Q x := by
      rcases gi with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨e,n⟩
      · refine H.around _ Q pass a x ca g ?_
        have := step _ _ dca pi
        simp only [Q]; grind only [link]
      · refine H.around _ Q pass b x db g ?_
        have := step _ _ cdb pi
        simp only [Q]; grind only [link]
      exact H.around u Q pass i x e g (by simpa only [Q, if_neg n] using pi)
    rcases gj with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨e,n⟩
    · apply step _ _ bcd
      have := allQ b (H.rev bc)
      simp only [Q] at this; grind only [link]
    · apply step _ _ adc
      have := allQ a (H.rev ad)
      simp only [Q] at this; grind only [link]
    simpa only [Q, if_neg n] using allQ j e


private def insE (G : Edges) (a b c v : ℕ) : Edges := fun x y =>
  G x y ∨ link v a x y ∨ link v b x y ∨ link v c x y

set_option maxHeartbeats 1100000 in
private lemma insertTri (H : MapOK G F) (h : F a b c) (empty : ∀ y, ¬G v y) :
    ∃ U, MapOK (insE G a b c v) U ∧
      (∀ ⦃x y z⦄, F x y z → ¬corner a b c x y z → U x y z) ∧
      (∀ ⦃x y z⦄, corner a b c x y z → U x y v) := by
  have ab := side H h
  have bc := side H (H.rot h)
  have ca := side H (H.rot (H.rot h))
  have ab' := apart H ab
  have bc' := apart H bc
  have ca' := apart H ca
  have va : v ≠ a := fun e => empty _ (e.symm ▸ ab)
  have vb : v ≠ b := fun e => empty _ (e.symm ▸ bc)
  have vc : v ≠ c := fun e => empty _ (e.symm ▸ ca)
  let R : Cells := fun x y z => F x y z ∧ ¬corner a b c x y z
  let T : Cells := fun x y z =>
    corner a b v x y z ∨ corner b c v x y z ∨ corner c a v x y z
  let U : Cells := fun x y z => R x y z ∨ T x y z
  have rot {x y z} : U x y z → U y z x := by
    rintro (⟨f,n⟩|g|g|g)
    · exact .inl ⟨H.rot f, fun e => n (turn (turn e))⟩
    · exact .inr (.inl (turn g))
    · exact .inr (.inr (.inl (turn g)))
    · exact .inr (.inr (.inr (turn g)))
  have abv : U a b v := .inr (.inl (.inl ⟨rfl,rfl,rfl⟩))
  have bcv : U b c v := .inr (.inr (.inl (.inl ⟨rfl,rfl,rfl⟩)))
  have cav : U c a v := .inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
  have bva := rot abv
  have cvb := rot bcv
  have avc := rot cav
  have vab := rot bva
  have vbc := rot cvb
  have vca := rot avc
  have disj {x y z w} (r : R x y z) (t : T x y w) : False := by
    have nx : v ≠ x := fun e => empty y (e.symm ▸ side H r.1)
    have ny : v ≠ y := fun e => empty x (e.symm ▸ H.rev (side H r.1))
    have j : corner a b c x y c ∨ corner a b c x y a ∨ corner a b c x y b := by
      unfold T at t; grind only [corner]
    have old {q} (u : corner a b c x y q) : False := by
      have g : F x y q := by
        have h' := H.rot h
        have h'' := H.rot h'
        grind only [corner]
      exact r.2 (H.uniq g r.1 ▸ u)
    exact j.elim old (fun z => z.elim old old)
  refine ⟨U, ⟨?_, ?_, @rot, ?_, ?_, ?_⟩, fun _ _ _ f k => .inl ⟨f,k⟩, ?_⟩
  · rintro x y (e|e)
    · exact .inl (H.rev e)
    clear rot disj abv bcv cav bva cvb avc vab vbc vca
    right; grind only [link]
  · intro x
    clear rot disj abv bcv cav bva cvb avc vab vbc vca
    have := H.ir x
    grind only [insE, link]
  · intro x y
    constructor
    · rintro (e|e)
      · obtain ⟨z,f⟩ := H.incident.mp e
        by_cases r : corner a b c x y z
        · rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
          · exact ⟨_,abv⟩
          · exact ⟨_,bcv⟩
          · exact ⟨_,cav⟩
        exact ⟨_,.inl ⟨f,r⟩⟩
      rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨_,vab⟩
      · exact ⟨_,avc⟩
      · exact ⟨_,vbc⟩
      · exact ⟨_,bva⟩
      · exact ⟨_,vca⟩
      · exact ⟨_,cvb⟩
    · rintro ⟨z,r|t⟩
      · exact .inl (side H r.1)
      unfold T at t; grind only [corner, insE, link]
  · rintro x y z w (r|t) (r'|t')
    · exact H.uniq r.1 r'.1
    · exact (disj r t').elim
    · exact (disj r' t).elim
    unfold T at t t'; grind only [corner]
  · intro u P step i j gi gj pi
    by_cases uv : u = v
    · subst u
      have one := step b a bva
      have two := step c b cvb
      have three := step a c avc
      have ei := empty i
      have ej := empty j
      clear rot disj abv bcv cav bva cvb avc vab vbc vca step
      grind only [insE, link]
    have pass (x y) (f : F x u y) : P x → P y := by
      by_cases w : corner a b c x u y
      · rcases w with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
        · exact (step _ _ vbc) ∘ (step _ _ abv)
        · exact (step _ _ vca) ∘ (step _ _ bcv)
        · exact (step _ _ vab) ∘ (step _ _ cav)
      exact step x y (.inl ⟨f,w⟩)
    have allP (x) (g : G u x) : P x := by
      rcases gi with e | e
      · exact H.around u P pass i x e g pi
      have t : i = v ∧ (u = a ∨ u = b ∨ u = c) := by grind only [link]
      rcases t with ⟨rfl,rfl|rfl|rfl⟩
      · exact H.around _ P pass _ x ab g (step _ _ vab pi)
      · exact H.around _ P pass _ x bc g (step _ _ vbc pi)
      · exact H.around _ P pass _ x ca g (step _ _ vca pi)
    rcases gj with e|e
    · exact allP _ e
    have t : j = v ∧ (u = a ∨ u = b ∨ u = c) := by grind only [link]
    rcases t with ⟨rfl,rfl|rfl|rfl⟩
    · exact step _ _ cav (allP _ (H.rev ca))
    · exact step _ _ abv (allP _ (H.rev ab))
    · exact step _ _ bcv (allP _ (H.rev bc))
  · intro x y z e
    grind only [corner]


private def Patch (G : Edges) (F : Cells) (p : ℕ → ℕ) (m v : ℕ) (s : Bool) :=
  ∃ U, MapOK (fanE G p m v) U ∧
    (∀ ⦃x y z⦄, F x y z → ¬used p m s x y z → U x y z) ∧
    (∀ ⦃x y z⦄, used p m s x y z → ¬seam p m x y → U x y v)

private lemma oldFace {x y : ℕ} (hp : Set.InjOn p (Set.Iio (m+1))) :
    ¬used p m s x y (p m) := by
  rintro ⟨i,hi,t⟩
  have less {j} (h : j < m) : p m ≠ p j :=
    fun e => (Nat.ne_of_gt h) (hp (show m < m+1 by omega) (show j < m+1 by omega) e)
  have h₀ := less (j:=i) (by omega)
  have h₁ := less (j:=i+1) (by omega)
  have h₂ := less (j:=i+2) hi
  unfold zig at t
  split at t <;> grind only [corner]

private lemma moreSeam (hm : 3 ≤ m) (xy : link (p (m-2)) (p (m-1)) a b)
    (x y : ℕ) : seam p (m+1) x y ↔ link a b x y ∨ seam p m x y := by
  constructor
  · rintro ⟨i,hi,hi',u⟩
    by_cases eq : i = m-2
    · subst i
      rw [show m-2+1=m-1 by omega] at u
      left; grind only [link]
    exact .inr ⟨i,hi,by omega,u⟩
  · rintro (e|⟨i,hi,hi',u⟩)
    · refine ⟨m-2,by omega,by omega,?_⟩
      rw [show m-2+1=m-1 by omega]
      grind only [link]
    exact ⟨i,hi,by omega,u⟩

private lemma newGraph (hm : 3 ≤ m) (xy : link (p (m-2)) (p (m-1)) a b)
    (av : a ≠ v) (bv : b ≠ v) :
    flipE (fanE G p m v) a b (p m) v = fanE G p (m+1) v := by
  funext x y
  have more : (∃ i, i < m+1 ∧ link v (p i) x y) ↔
      link (p m) v x y ∨ (∃ i, i < m ∧ link v (p i) x y) := by
    constructor
    · rintro ⟨i,hi,l⟩
      by_cases e : i = m
      · subst i; left; grind only [link]
      exact .inr ⟨_,by omega,l⟩
    · rintro (l|⟨i,hi,l⟩)
      · exact ⟨m,by omega,by grind only [link]⟩
      exact ⟨i,by omega,l⟩
  have keep (h : ∃ i, i < m ∧ link v (p i) x y) : ¬link a b x y := by
    obtain ⟨i,_,e⟩ := h
    grind only [link]
  apply propext
  unfold flipE fanE
  rw [more, moreSeam hm xy]
  grind only

private lemma grow (H : MapOK G F) (hm : 3 ≤ m) (hp : Set.InjOn p (Set.Iio (m+1)))
    (empty : ∀ y, ¬G v y) (ih : Patch G F p m v s)
    (xy : link (p (m-2)) (p (m-1)) a b) (f : F a b (p m))
    (before : ∃ z, used p m s b a z)
    (next : ∀ x y z, used p (m+1) s x y z ↔ used p m s x y z ∨ corner a b (p m) x y z) :
    Patch G F p (m+1) v s := by
  have nv {x y} (e : G x y) : x ≠ v := fun w => empty y (w ▸ e)
  have av := nv (side H f)
  have bv := nv (side H (H.rot f))
  have cv := nv (side H (H.rot (H.rot f)))
  obtain ⟨U,K,old,bd⟩ := ih
  obtain ⟨w,r⟩ := before
  have border : ¬seam p m b a := by
    rintro ⟨i,hi,hi',l⟩
    have left : p i ≠ p (m-1) := fun e =>
      (show i ≠ m-1 by omega) (hp (show i < m+1 by omega) (show m-1 < m+1 by omega) e)
    have right : p (i+1) ≠ p (m-1) := fun e =>
      (show i+1 ≠ m-1 by omega) (hp (show i+1 < m+1 by omega) (show m-1 < m+1 by omega) e)
    grind only [link]
  have miss : ¬fanE G p m v (p m) v := by
    rintro (⟨i,hi,l⟩|⟨e,_⟩)
    · have ni : p m ≠ p i := fun e =>
        (Nat.ne_of_gt hi) (hp (show m < m+1 by omega) (show i < m+1 by omega) e)
      grind only [link]
    exact empty _ (H.rev e)
  obtain ⟨V,L,n₁,n₂,save⟩ :=
    K.replace (old f (oldFace hp)) (bd r border) cv miss
  rw [newGraph hm xy av bv] at L
  refine ⟨V,L,?_,?_⟩
  · intro x y z e u
    rw [next, not_or] at u
    have nx := nv (side H e)
    have ny := nv (side H (H.rot e))
    have nz := nv (side H (H.rot (H.rot e)))
    exact save (old e u.1) u.2 (by grind only [corner])
  · intro x y z e u
    rw [moreSeam hm xy, not_or] at u
    rcases (next x y z).mp e with r' | t
    · exact save (bd r' u.2) (by grind only [corner]) (by grind only [corner, link])
    have n₃ := L.rot (L.rot n₂)
    grind only [corner, link]


private lemma lastTri (hm : 3 ≤ m) (x y z : ℕ) :
    used p (m+1) s x y z ↔ used p m s x y z ∨
      zig (fun a b c => corner a b c x y z) p s (m-2) := by
  constructor
  · rintro ⟨i,hi,e⟩
    by_cases q : i = m-2
    · exact .inr (q ▸ e)
    exact .inl ⟨i,by omega,e⟩
  rintro (⟨i,hi,e⟩|e)
  · exact ⟨i,by omega,e⟩
  exact ⟨m-2,by omega,e⟩

private lemma firstGraph (s : Bool) :
    fanE G p 3 v = insE G (p 0) (p (if s then 1 else 2)) (p (if s then 2 else 1)) v := by
  funext x y
  have none : ¬seam p 3 x y := by rintro ⟨i,h,k,_⟩; omega
  have spoke : (∃ i, i < 3 ∧ link v (p i) x y) ↔
      link v (p 0) x y ∨ link v (p 1) x y ∨ link v (p 2) x y := by
    constructor
    · rintro ⟨i,hi,l⟩
      interval_cases i <;> exact (by grind only)
    rintro (l|l|l)
    · exact ⟨0, by decide,l⟩
    · exact ⟨1, by decide,l⟩
    exact ⟨2, by decide,l⟩
  apply propext
  unfold fanE insE
  rw [spoke]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind only

theorem MapOK.fan (H : MapOK G F) (hm : 3 ≤ m) (hp : Set.InjOn p (Set.Iio m))
    (hz : ∀ i, i+2 < m → zig F p s i) (empty : ∀ y, ¬G v y) :
    ∃ U, MapOK (fanE G p m v) U ∧
      (∀ ⦃x y z⦄, F x y z → ¬used p m s x y z → U x y z) ∧
      (∀ ⦃x y z⦄, used p m s x y z → ¬seam p m x y → U x y v) := by
  change Patch G F p m v s
  induction m, hm using Nat.le_induction with
  | base =>
    have first (x y z) : used p 3 s x y z ↔ zig (fun a b c => corner a b c x y z) p s 0 := by
      constructor
      · rintro ⟨i,hi,h⟩
        obtain rfl : i = 0 := by omega
        exact h
      exact fun h => ⟨0,by decide,h⟩
    have q := hz 0 (by decide)
    have e := firstGraph (G:=G) (p:=p) (v:=v) s
    cases s <;> simp [zig] at first q e <;>
      obtain ⟨U,K,o,b⟩ := insertTri H q empty <;>
      exact ⟨U,e.symm ▸ K,fun _ _ _ h n => o h (mt (first _ _ _).mpr n),
        fun _ _ _ h _ => b ((first _ _ _).mp h)⟩
  | succ m hm ih =>
    have short : Set.InjOn p (Set.Iio m) :=
      hp.mono (Set.Iio_subset_Iio (Nat.le_succ _))
    have patched := ih short (fun i hi => hz i (by omega))
    have q := hz (m-2) (by omega)
    have next := lastTri (p:=p) (s:=s) hm
    have odd : (((m-3)%2 == 0) == s) = !(((m-2)%2 == 0) == s) := by
      cases s <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    have t₁ : m-2+1 = m-1 := by omega
    have t₂ : m-2+2 = m := by omega
    have t₃ : m-3+1 = m-2 := by omega
    have t₄ : m-3+2 = m-1 := by omega
    cases t : (((m-2)%2 == 0) == s) <;> simp [zig,t,t₁,t₂] at q next
    · refine grow H hm hp empty patched (.inr ⟨rfl,rfl⟩) (H.rot (H.rot q)) ?_ ?_
      · refine ⟨p (m-3), m-3, by omega, ?_⟩
        simp [zig, odd, t, t₃, t₄, corner]
      intro x y z
      rw [next]
      grind only [corner]
    · refine grow H hm hp empty patched (.inl ⟨rfl,rfl⟩) q ?_ next
      refine ⟨p (m-3), m-3, by omega, ?_⟩
      simp [zig, odd, t, t₃, t₄, corner]

end PathMap
end

section

namespace PathMap
open A393289 Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

variable {n : ℕ}

-- Deletion lemmas from @L-sky, OMA PR #302905 (Apache-2.0), namespace changed.
/-- Deleting one edge loses at most one face, provided both ends keep a cycle of length ≥ 2. -/
lemma delete_edge {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ)
    (a b : Fin n) (hab : E a b) (da : σ a (σ a b) ≠ b) (db : σ b (σ b a) ≠ a) :
    ∃ τ, RotOn (del E a b) τ ∧
      Nat.card (Quot (frel E σ)) ≤ Nat.card (Quot (frel (del E a b) τ)) + 1 := by
  classical
  have hba := h.symm _ _ hab
  have ne : a ≠ b := fun e => h.loopless a (by rwa [← e] at hab)
  have fa : σ a b ≠ b := mem_support.1 ((h.mem _ _).2 hab)
  have fb : σ b a ≠ a := mem_support.1 ((h.mem _ _).2 hba)
  set τ : Fin n → Perm (Fin n) :=
    Function.update (Function.update σ a (swap b (σ a b) * σ a)) b (swap a (σ b a) * σ b) with hτ
  have τa : τ a = swap b (σ a b) * σ a := by
    rw [hτ, Function.update_of_ne ne, Function.update_self]
  have τb : τ b = swap a (σ b a) * σ b := by rw [hτ, Function.update_self]
  have τo : ∀ v, v ≠ a → v ≠ b → τ v = σ v := fun v h1 h2 => by
    rw [hτ, Function.update_of_ne h2, Function.update_of_ne h1]
  have h' : RotOn (del E a b) τ := by
    refine ⟨fun u v e => ⟨h.symm _ _ e.1, fun c => e.2.2 ⟨c.2, c.1⟩, fun c => e.2.1 ⟨c.2, c.1⟩⟩,
      fun v e => h.loopless v e.1, fun v => ?_, fun v u => ?_⟩
    · by_cases h1 : v = a
      · subst v; rw [τa]; exact (h.cycle a).swap_mul fa da
      by_cases h2 : v = b
      · subst v; rw [τb]; exact (h.cycle b).swap_mul fb db
      rw [τo v h1 h2]; exact h.cycle v
    · unfold del
      by_cases h1 : v = a
      · subst v
        rw [τa, support_swap_mul_eq _ _ da, Finset.mem_sdiff, Finset.mem_singleton, h.mem]
        simp [ne]
      by_cases h2 : v = b
      · subst v
        rw [τb, support_swap_mul_eq _ _ db, Finset.mem_sdiff, Finset.mem_singleton, h.mem]
        simp [ne.symm]
      rw [τo v h1 h2, h.mem]
      simp [h1, h2]
  refine ⟨τ, h', ?_⟩
  set f := facePerm h with hf
  let d1 : Darts E := ⟨(a, b), hab⟩
  let d2 : Darts E := ⟨(b, a), hba⟩
  let T1 : Quot (frel E σ) := Quot.mk _ d1
  let T2 : Quot (frel E σ) := Quot.mk _ d2
  -- merge the face of `(b, a)` into the face of `(a, b)`
  let m : Quot (frel E σ) → Quot (frel E σ) := fun c => if c = T2 then T1 else c
  have m2 : m T2 = T1 := if_pos rfl
  have m1 : m T1 = T1 := by
    unfold m
    split <;> rfl
  have step : ∀ p : Darts E, Quot.mk (frel E σ) (f p) = Quot.mk (frel E σ) p := fun p =>
    (Quot.sound ((frel_iff h _ _).2 rfl)).symm
  let lab : Darts (del E a b) → Quot (frel E σ) := fun p => m (Quot.mk _ ⟨p.1, p.2.1⟩)
  have inv : ∀ p q, frel (del E a b) τ p q → lab p = lab q := by
    rintro ⟨⟨u, v⟩, hp⟩ ⟨q, hq⟩ e
    change q = (v, τ v u) at e
    subst e
    have hvu : E v u := h.symm _ _ hp.1
    have husupp : u ∈ (σ v).support := (h.mem _ _).2 hvu
    change m (Quot.mk _ ⟨(u, v), hp.1⟩) = m (Quot.mk _ ⟨(v, τ v u), hq.1⟩)
    have plain : τ v u = σ v u → m (Quot.mk _ ⟨(u, v), hp.1⟩) = m (Quot.mk _ ⟨(v, τ v u), hq.1⟩) := by
      intro t
      have : (⟨(v, τ v u), hq.1⟩ : Darts E) = f ⟨(u, v), hp.1⟩ :=
        Subtype.ext (Prod.ext rfl t)
      rw [this, step]
    by_cases h1 : v = a
    · subst v
      have hub : u ≠ b := fun c => hp.2.2 ⟨c, rfl⟩
      by_cases c : σ a u = b
      · have t : τ a u = σ a b := by rw [τa, Perm.mul_apply, c, swap_apply_left]
        have x : (⟨(a, τ a u), hq.1⟩ : Darts E) = f d2 := Subtype.ext (Prod.ext rfl t)
        have y : f ⟨(u, a), hp.1⟩ = d1 := Subtype.ext (Prod.ext rfl c)
        rw [x, step, ← step ⟨(u, a), hp.1⟩, y]
        exact m1.trans m2.symm
      · refine plain ?_
        rw [τa, Perm.mul_apply, swap_apply_of_ne_of_ne c (fun e => hub ((σ a).injective e))]
    by_cases h2 : v = b
    · subst v
      have hua : u ≠ a := fun c => hp.2.1 ⟨c, rfl⟩
      by_cases c : σ b u = a
      · have t : τ b u = σ b a := by rw [τb, Perm.mul_apply, c, swap_apply_left]
        have x : (⟨(b, τ b u), hq.1⟩ : Darts E) = f d1 := Subtype.ext (Prod.ext rfl t)
        have y : f ⟨(u, b), hp.1⟩ = d2 := Subtype.ext (Prod.ext rfl c)
        rw [x, step, ← step ⟨(u, b), hp.1⟩, y]
        exact m2.trans m1.symm
      · refine plain ?_
        rw [τb, Perm.mul_apply, swap_apply_of_ne_of_ne c (fun e => hua ((σ b).injective e))]
    exact plain (by rw [τo v h1 h2])
  let g : Quot (frel (del E a b) τ) ⊕ Unit → Quot (frel E σ) :=
    Sum.elim (Quot.lift lab inv) (fun _ => T2)
  have hg : Function.Surjective g := by
    intro c
    by_cases hc : c = T2
    · exact ⟨Sum.inr (), hc.symm⟩
    -- a surviving dart of each other face
    have key : ∀ p : Darts E, del E a b p.1.1 p.1.2 → Quot.mk _ p = c → ∃ x, g x = c := by
      intro p hp e
      refine ⟨Sum.inl (Quot.mk _ ⟨p.1, hp⟩), ?_⟩
      change m (Quot.mk _ p) = c
      rw [e]
      exact if_neg hc
    induction c using Quot.ind with
    | mk p =>
      by_cases c1 : p.1 = (a, b)
      · have e1 : p = d1 := Subtype.ext c1
        refine key (f d1) ?_ (by rw [step, e1])
        change del E a b b (σ b a)
        exact ⟨(h.mem _ _).1 (apply_mem_support.2 ((h.mem _ _).2 hba)),
          fun x => ne x.1.symm, fun x => fb x.2⟩
      by_cases c2 : p.1 = (b, a)
      · exact absurd (congrArg (Quot.mk (frel E σ)) (Subtype.ext c2 : p = d2)) hc
      exact key p ⟨p.2, fun x => c1 (Prod.ext x.1 x.2), fun x => c2 (Prod.ext x.1 x.2)⟩ rfl
  have := Nat.card_le_card_of_surjective g hg
  rwa [Nat.card_sum, Nat.card_unique (α := Unit)] at this

/-- In `K_n - P_n` plus anything, every rotation is a cycle of length at least three. -/
lemma long_cycle (hn : 8 ≤ n) {σ : Fin n → Perm (Fin n)} {v x : Fin n} (c : (σ v).IsCycle)
    (hx : σ v x ≠ x) (sub : ∀ u, adj n v u → u ≠ x → u ∈ (σ v).support) : σ v (σ v x) ≠ x := by
  classical
  intro e
  have hs : (σ v).support = {x, σ v x} := by
    conv_lhs => rw [c.eq_swap_of_apply_apply_eq_self hx e]
    exact support_swap hx.symm
  -- three neighbours of `v` besides `x`
  have cnt : 5 ≤ (Finset.univ.filter (adj n v ·)).card := by
    have sup : Finset.univ ⊆ (Finset.univ.filter (adj n v ·)) ∪
        (Finset.univ.filter (fun u : Fin n => u.val = v.val ∨ u.val = v.val + 1
          ∨ u.val + 1 = v.val)) := by
      intro u _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      unfold adj
      simp only [Finset.mem_univ, true_and, Ne, Fin.ext_iff]
      omega
    have small : (Finset.univ.filter (fun u : Fin n => u.val = v.val ∨ u.val = v.val + 1
        ∨ u.val + 1 = v.val)).card ≤ 3 := by
      have : (Finset.univ.filter (fun u : Fin n => u.val = v.val ∨ u.val = v.val + 1
          ∨ u.val + 1 = v.val)).card ≤ ({v.val, v.val + 1, v.val - 1} : Finset ℕ).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun u hu => ?_) Fin.val_injective.injOn
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        omega
      exact this.trans Finset.card_le_three
    have := Finset.card_le_card sup
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans (Finset.card_union_le _ _)
    omega
  have : (Finset.univ.filter (adj n v ·)) ⊆ {x, σ v x} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    by_cases h : u = x
    · simp [h]
    rw [← hs]
    exact sub u hu.2 h
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

open Classical in
/-- Deleting all extra edges. -/
lemma delete_all (hn : 8 ≤ n) (E : Fin n → Fin n → Prop) (σ : Fin n → Perm (Fin n))
    (h : RotOn E σ) (sup : ∀ u v, adj n u v → E u v) :
    ∃ τ k, IsRot n τ ∧ Nat.card (Darts E) = Nat.card (Dart n) + 2 * k ∧
      Nat.card (Quot (frel E σ)) ≤ faces n τ + k := by
  induction hd : Nat.card (Darts E) using Nat.strong_induction_on generalizing E σ with
  | _ d ih =>
    by_cases ex : ∃ a b, E a b ∧ ¬ adj n a b
    · obtain ⟨a, b, hab, nab⟩ := ex
      have nba : ¬ adj n b a := fun x => nab (adj_symm x)
      have ne : a ≠ b := fun e => h.loopless a (by rwa [← e] at hab)
      have da : σ a (σ a b) ≠ b :=
        long_cycle hn (h.cycle a) (mem_support.1 ((h.mem _ _).2 hab))
          (fun u hu _ => (h.mem _ _).2 (sup _ _ hu))
      have db : σ b (σ b a) ≠ a :=
        long_cycle hn (h.cycle b) (mem_support.1 ((h.mem _ _).2 (h.symm _ _ hab)))
          (fun u hu _ => (h.mem _ _).2 (sup _ _ hu))
      obtain ⟨σ', h', le⟩ := delete_edge h a b hab da db
      have cd := card_darts_del (E := E) a b hab (h.symm _ _ hab) ne
      have sup' : ∀ u v, adj n u v → del E a b u v := by
        intro u v x
        refine ⟨sup _ _ x, fun c => ?_, fun c => ?_⟩
        · exact nab (c.1 ▸ c.2 ▸ x)
        · exact nba (c.1 ▸ c.2 ▸ x)
      obtain ⟨τ, k, r, c, f⟩ := ih _ (by omega) (del E a b) σ' h' sup' rfl
      exact ⟨τ, k + 1, r, by omega, by omega⟩
    · have : E = adj n := by
        funext u v
        apply propext
        exact ⟨fun x => Classical.byContradiction fun y => ex ⟨u, v, x, y⟩, sup u v⟩
      subst this
      refine ⟨σ, 0, fun v => ⟨h.cycle v, ?_⟩, hd.symm, le_rfl⟩
      ext u
      rw [Finset.mem_filter, h.mem]
      simp

/- A map with bounded vertices can be read in the order p. At v send
   the incoming vertex u to the outgoing vertex of the unique incident
   face. Outside the link the permutation fixes the vertex. -/
private lemma rotations_of_map {G : Edges} {F : Cells} (M : MapOK G F)
    (b : ∀ ⦃x y⦄, G x y → x < n) (p : Fin n → ℕ) (inj : Function.Injective p)
    (full : ∀ x, x < n → ∃ y, p y = x)
    (live : ∀ v, ∃ u, G (p v) (p u)) :
    ∃ σ : Fin n → Perm (Fin n), RotOn (fun i j => G (p i) (p j)) σ ∧
      ∀ u v, G (p u) (p v) → σ (σ v u) v = u ∧ σ u (σ v u) = v := by
  classical
  have steps (v u : Fin n) : ∃ w : Fin n,
      (G (p v) (p u) → F (p u) (p v) (p w)) ∧ (¬G (p v) (p u) → w = u) := by
    by_cases h : G (p v) (p u)
    · obtain ⟨z, hz⟩ := M.incident.mp (M.rev h)
      obtain ⟨w, rfl⟩ := full z (b (M.incident.mpr ⟨_, M.rot (M.rot hz)⟩))
      exact ⟨w, fun _ => hz, fun hn => (hn h).elim⟩
    exact ⟨u, fun e => (h e).elim, fun _ => rfl⟩
  choose s hs using steps
  have preserved (v u : Fin n) (h : G (p v) (p u)) : G (p v) (p (s v u)) :=
    M.incident.mpr ⟨_, M.rot ((hs v u).1 h)⟩
  have isinj (v : Fin n) : Function.Injective (s v) := by
    intro u w he
    by_cases hu : G (p v) (p u) <;> by_cases hw : G (p v) (p w)
    · have t := M.rot ((hs v u).1 hu)
      rw [he] at t
      exact inj (M.uniq t (M.rot ((hs v w).1 hw)))
    · exact (hw ((he.trans ((hs v w).2 hw)) ▸ preserved v u hu)).elim
    · exact (hu ((he.symm.trans ((hs v u).2 hu)) ▸ preserved v w hw)).elim
    exact ((hs v u).2 hu).symm.trans (he.trans ((hs v w).2 hw))
  let σ (v : Fin n) : Perm (Fin n) :=
    Equiv.ofBijective (s v) (Finite.injective_iff_bijective.mp (isinj v))
  have face {u v : Fin n} (h : G (p u) (p v)) : F (p u) (p v) (p (σ v u)) :=
    (hs v u).1 (M.rev h)
  have read {u v w : Fin n} (h : F (p u) (p v) (p w)) : σ v u = w :=
    inj (M.uniq (face (M.incident.mpr ⟨_, h⟩)) h)
  have moves (v u : Fin n) : σ v u ≠ u ↔ G (p v) (p u) := by
    refine ⟨fun h => by_contra fun e => h ((hs v u).2 e), fun h e => ?_⟩
    have T := M.rot (M.rot (face (M.rev h)))
    rw [e] at T
    exact M.ir _ (M.incident.mpr ⟨_, T⟩)
  refine ⟨σ, ⟨fun _ _ e => M.rev e, fun v => M.ir _, ?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨i, hi⟩ := live v
    refine ⟨i, (moves _ _).mpr hi, ?_⟩
    intro j hj
    let P := fun x => ∃ a, p a = x ∧ (σ v).SameCycle i a
    have closed : ∀ x y, F x (p v) y → P x → P y := by
      rintro _ y h ⟨a,rfl,ha⟩
      refine ⟨σ v a, M.uniq (face (M.incident.mpr ⟨_, h⟩)) h, ?_⟩
      exact sameCycle_apply_right.mpr ha
    obtain ⟨a,ha,hcycle⟩ := M.around _ P closed _ _ hi ((moves _ _).mp hj)
      ⟨i,rfl,SameCycle.refl _ _⟩
    exact inj ha ▸ hcycle
  · intro v u
    rw [mem_support]
    exact moves v u
  · intro u v e
    exact ⟨read (M.rot (face e)), read (M.rot (M.rot (face e)))⟩

private lemma count_arcs {G : Edges} {F : Cells} (M : MapOK G F)
    (p : ℕ → ℕ) (inj : Set.InjOn p (Set.Iio n)) (extra : List (ℕ × ℕ))
    (he : extra.length ≤ 5)
    (ht : ∀ i, i+1 < n → G (p i) (p (i+1)) → ∃ e ∈ extra, link e.1 e.2 (p i) (p (i+1))) :
    Nat.card (Darts (fun i j : Fin n => G (p i) (p j))) ≤ Nat.card (Dart n) + 10 := by
  classical
  let E := fun i j : Fin n => G (p i) (p j)
  let A : Finset (ℕ × ℕ) :=
    Finset.univ.image (fun d : Dart n => (p d.1.1, p d.1.2))
  let B := extra.toFinset ∪ extra.toFinset.image Prod.swap
  have ha : A.card ≤ Nat.card (Dart n) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_image_le
  have hb : B.card ≤ 10 := by
    have e := List.toFinset_card_le extra
    have i := Finset.card_image_le (s := extra.toFinset) (f := Prod.swap)
    unfold B
    apply (Finset.card_union_le _ _).trans
    omega
  have both (i : ℕ) (h : i+1 < n) (g : G (p i) (p (i+1))) :
      (p i, p (i+1)) ∈ B ∧ (p (i+1), p i) ∈ B := by
    obtain ⟨⟨x,y⟩,he', H⟩ := ht i h g
    have H₁ := List.mem_toFinset.mpr he'
    have H₂ := Finset.mem_image_of_mem Prod.swap H₁
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Finset.mem_union_left _ H₁, Finset.mem_union_right _ H₂⟩
    · exact ⟨Finset.mem_union_right _ H₂, Finset.mem_union_left _ H₁⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine le_trans ?_ ((Finset.card_union_le A B).trans (Nat.add_le_add ha hb))
  apply Finset.card_le_card_of_injOn (fun d : Darts E => (p d.1.1, p d.1.2))
  · rintro ⟨⟨i,j⟩,h⟩ _
    change (p i, p j) ∈ A ∪ B
    change G (p i) (p j) at h
    by_cases a : i.val + 1 = j.val
    · rw [← a] at h ⊢
      exact Finset.mem_union_right _ (both i (by omega) h).1
    by_cases c : j.val + 1 = i.val
    · rw [← c] at h ⊢
      exact Finset.mem_union_right _ (both j (by omega) (M.rev h)).2
    have ij : i ≠ j := by rintro rfl; exact M.ir _ h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨(i,j),ij,a,c⟩, Finset.mem_univ _, rfl⟩)
  · intro d _ d' _ eq
    exact Subtype.ext (Prod.ext
      (Fin.ext (inj d.1.1.isLt d'.1.1.isLt (congrArg Prod.fst eq)))
      (Fin.ext (inj d.1.2.isLt d'.1.2.isLt (congrArg Prod.snd eq))))

theorem cover_upper (hn : 8 ≤ n) (H : CoversPath n) :
    (genus n : ℤ) ≤ ⌈(((n : ℚ)^2-9*n+14)/12)⌉ := by
  obtain ⟨G,F,p,extra,M,bd,pbd,pinj,he,hall,hrest⟩ := H
  let q : Fin n → Fin n := fun i => ⟨p i, pbd _ i.isLt⟩
  have inj : Function.Injective (fun i : Fin n => p i) :=
    fun i j h => Fin.ext (pinj i.isLt j.isLt h)
  have full (x : ℕ) (h : x < n) : ∃ y : Fin n, p y = x := by
    have iq : Function.Injective q := fun _ _ e => inj (congrArg Fin.val e)
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp iq) ⟨x,h⟩
    exact ⟨y, congrArg Fin.val hy⟩
  let E := fun i j : Fin n => G (p i) (p j)
  have sup (i j : Fin n) (e : adj n i j) : E i j := by
    by_cases c : i.val + 1 < j.val
    · exact hall _ _ i.isLt j.isLt c
    unfold adj at e
    exact M.rev (hall _ _ j.isLt i.isLt (by omega))
  have live (i : Fin n) : ∃ j, E i j := by
    by_cases c : i.val < 2
    · exact ⟨⟨4,by omega⟩, hall _ _ i.isLt (by change 4 < n; omega)
        (by change i.val + 1 < 4; omega)⟩
    exact ⟨⟨0,by omega⟩, M.rev (hall _ _ (by change 0 < n; omega)
      i.isLt (by change 0 + 1 < i.val; omega))⟩
  obtain ⟨σ,h,tri⟩ := rotations_of_map M bd (fun i : Fin n => p i) inj full live
  have size := count_arcs M p pinj extra he hrest
  have F3 := three_mul_faces_of_triangular h tri
  obtain ⟨τ,t,hτ,D₀,F₀⟩ := delete_all hn E σ h sup
  change Nat.card (Darts E) ≤ _ at size
  change 3 * Nat.card (Quot (frel E σ)) = Nat.card (Darts E) at F3
  have d : Nat.card (Dart n) ≤ 3 * faces n τ + 5 := by omega
  obtain ⟨k,hk,r,hr⟩ := parity τ hn hτ
  have h3 := three_mul_faces_le τ hτ
  have hD := card_dart (n:=n) (by omega)
  have h42 : 6*(n-2) ≤ (n-1)*(n-2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n+faces n τ ≤ k+2 := by omega
  let g := (k + 2 - (n + faces n τ))/2
  have heq : 2*g+(n+faces n τ)=k+2 := by unfold g; omega
  have hmemg : genus n ≤ g := Nat.sInf_le ⟨τ,hτ,by omega⟩
  have hd : (Nat.card (Dart n) : ℤ) = ((n:ℤ)-1)*((n:ℤ)-2) := by
    rw [hD,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    norm_num
  have hm : 12*(genus n:ℤ) ≤ (Nat.card (Dart n):ℤ) - 6*n + 22 := by omega
  have hz : 12*(genus n:ℤ) ≤ (n:ℤ)^2-9*n+24 := by nlinarith only [hd,hm]
  have hq : 12*(genus n:ℚ) ≤ (n:ℚ)^2-9*n+24 := by exact_mod_cast hz
  have hlt : (genus n : ℤ) < ⌈(((n : ℚ)^2-9*n+14)/12)⌉ + 1 := by
    rw [← Int.cast_lt (R:=ℚ)]
    push_cast
    linarith only [hq,Int.le_ceil (((n:ℚ)^2-9*n+14)/12)]
  omega

end PathMap
end

section

/-! The short strips of Metzger and Ulrigg, arXiv:2612.38167 §7.
We specify positions along the path, then invert this bijection to get
the numbering used by CoversPath. -/
namespace PathMap
namespace Short


def nextTo (x y : ℕ) := x + 1 = y ∨ y + 1 = x

set_option maxHeartbeats 2000000 in
theorem covers {n : ℕ} {G : Edges} {F : Cells} (H : MapOK G F)
    (bd : ∀ ⦃x y⦄, G x y → x < n) (r : ℕ → ℕ)
    (below : ∀ x, x < n → r x < n)
    (inj : ∀ x y, x < y → y < n → r x ≠ r y)
    (adj : ∀ x y, x < y → y < n → (G x y ↔ ¬nextTo (r x) (r y))) :
    CoversPath n := by
  let q : Fin n → Fin n := fun x => ⟨r x, below x x.isLt⟩
  have qi : Function.Injective q := by
    intro x y h
    have eq : r x = r y := congrArg Fin.val h
    rcases lt_trichotomy x.val y.val with e|e|e
    · exact (inj x y e y.isLt eq).elim
    · exact Fin.ext e
    · exact (inj y x e x.isLt eq.symm).elim
  let e := Equiv.ofBijective q (Finite.injective_iff_bijective.mp qi)
  let p (i : ℕ) := if h : i < n then (e.symm ⟨i,h⟩).val else 0
  have bp (i : ℕ) (hi : i < n) : p i < n := by
    rw [show p i = _ from dif_pos hi]
    exact Fin.isLt _
  have rp (i : ℕ) (hi : i < n) : r (p i) = i := by
    unfold p
    rw [dif_pos hi]
    exact congrArg Fin.val (e.apply_symm_apply ⟨i,hi⟩)
  have pi : Set.InjOn p (Set.Iio n) :=
    fun i hi j hj he => (rp i hi).symm.trans ((congrArg r he).trans (rp j hj))
  have iff (i j : ℕ) (hi : i < n) (hj : j < n) (ij : i < j) :
      G (p i) (p j) ↔ i+1 < j := by
    have ne : p i ≠ p j := fun eq => ij.ne (pi hi hj eq)
    rcases lt_or_gt_of_ne ne with h|h
    · rw [adj _ _ h (bp j hj), rp i hi, rp j hj]
      unfold nextTo
      omega
    · rw [show G (p i) (p j) ↔ G (p j) (p i) from ⟨H.rev,H.rev⟩,
        adj _ _ h (bp i hi), rp i hi, rp j hj]
      unfold nextTo
      omega
  refine ⟨G,F,p,[],H,bd,bp,pi,by decide,?_,?_⟩
  · exact fun i j hi hj h => (iff i j hi hj (by omega)).mpr h
  · intro i hi g
    have := (iff i (i+1) (by omega) hi (by omega)).mp g
    omega

def joined (m q a b c : ℕ) :=
  flipE (flipE (core m 2 q) 0 m b a) a (m+1) c 0

set_option maxHeartbeats 2000000 in
theorem joined_bd {m q a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    ∀ ⦃x y⦄, joined m q a b c x y → x < m+2 := by
  unfold joined flipE core link
  intros
  omega

-- The two missing cycles have step -2. Travel through the even vertices
-- ending at 0, then the two special vertices, then the odd vertices from a.
def pos (m a x : ℕ) : ℕ :=
  if x < m then
    if x%2 = 0 then (m-2-x)/2
    else if x ≤ a then (m+4+a-x)/2 else (2*m+4+a-x)/2
  else m/2+ (x-m)

set_option maxHeartbeats 2000000 in
theorem pos_bd {m a : ℕ} (me : m%2 = 0) (ha : a < m) (ao : a%2 = 1)
    (x : ℕ) (hx : x < m+2) : pos m a x < m+2 := by
  unfold pos
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem pos_inj {m a : ℕ} (me : m%2 = 0) (_ha : a < m) (ao : a%2 = 1)
    (x y : ℕ) (xy : x < y) (hy : y < m+2) : pos m a x ≠ pos m a y := by
  unfold pos
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem pos_adj {m a b : ℕ} (hm : 8 ≤ m) (me : m%2 = 0)
    (ha : a < m) (ao : a%2 = 1) (hb : b < m) (ba : b = a+2 ∨ b+m = a+2)
    (x y : ℕ) (xy : x < y) (hy : y < m+2) :
    joined m 2 a b (m-2) x y ↔ ¬nextTo (pos m a x) (pos m a y) := by
  have calcPos (z : ℕ) (hz : z < m+2) :
      (z < m ∧ z%2=0 ∧ 2*pos m a z + z + 2 = m) ∨
      (z < m ∧ z%2=1 ∧ z ≤ a ∧ 2*pos m a z + z = m + 4 + a) ∨
      (z < m ∧ z%2=1 ∧ a < z ∧ 2*pos m a z + z = 2*m + 4 + a) ∨
      (z = m ∧ 2*pos m a z = m) ∨ (z = m+1 ∧ 2*pos m a z = m+2) := by
    unfold pos
    split_ifs <;> omega
  have hx := calcPos x (by omega)
  have hz := calcPos y hy
  unfold joined flipE core link stepAt nextTo
  grind (splits := 40) only

def three (m x : ℕ) : ℕ :=
  if m ≤ x then x else if 3*x < m then 3*x else if 3*x < 2*m then 3*x-m else 3*x-2*m

set_option maxHeartbeats 2000000 in
theorem three_lt {m x : ℕ} (hx : x < m) : three m x < m := by
  unfold three
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem three_inj {m x y : ℕ} (hm : m%3 = 2) (e : three m x = three m y) : x = y := by
  unfold three at e
  split_ifs at e <;> omega

set_option maxHeartbeats 2000000 in
theorem shift {m q x y : ℕ} (hx : x < m) (hy : y < m) (hq : q < m) :
    stepAt m x y = q ↔ x+q=y ∨ x+q=y+m := by
  unfold stepAt
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem three_core {m q : ℕ} (hm : m = 3*q+2) (x y : ℕ) :
    core m 2 q x y ↔ core m 2 2 (three m x) (three m y) := by
  by_cases hp : q = 0
  · have h2 : m = 2 := by omega
    have id (i : ℕ) : three m i = i := by unfold three; split_ifs <;> omega
    rw [id x, id y]
    unfold core stepAt
    split_ifs <;> omega
  have hs (i j : ℕ) (hi : i < m) (hj : j < m) :
      stepAt m i j = q ↔ stepAt m (three m j) (three m i) = 2 := by
    rw [shift hi hj (by omega), shift (three_lt hj) (three_lt hi) (by omega)]
    unfold three
    split_ifs <;> omega
  have ht (i : ℕ) : (i < m ↔ three m i < m) ∧ (i < m+2 ↔ three m i < m+2) := by
    unfold three
    split_ifs <;> omega
  have ne : x ≠ y ↔ three m x ≠ three m y :=
    not_congr ⟨congrArg (three m), three_inj (by omega)⟩
  have hx := ht x
  have hy := ht y
  unfold core
  by_cases h : x < m ∧ y < m
  · rw [← ne]
    simp only [Ne, ← hs x y h.1 h.2, ← hs y x h.2 h.1]
    omega
  omega

set_option maxHeartbeats 2000000 in
theorem three_joined {m q : ℕ} (hm : m = 3*q+2) (hq : 3 ≤ q) (x y : ℕ) :
    joined m q (2*q+1) (q+1) q x y ↔
      joined m 2 (m-1) 1 (m-2) (three m x) (three m y) := by
  have iff (a b : ℕ) : link a b x y ↔ link (three m a) (three m b) (three m x) (three m y) := by
    have ti (i j : ℕ) : three m i = three m j ↔ i = j :=
      ⟨three_inj (by omega), congrArg (three m)⟩
    simp only [link, ti]
  have ta : three m (2*q+1) = m-1 := by unfold three; split_ifs <;> omega
  have tb : three m (q+1) = 1 := by unfold three; split_ifs <;> omega
  have tq : three m q = m-2 := by unfold three; split_ifs <;> omega
  have t0 : three m 0 = 0 := by unfold three; split_ifs <;> omega
  have tm : three m m = m := by unfold three; split_ifs <;> omega
  have tn : three m (m+1) = m+1 := by unfold three; split_ifs <;> omega
  unfold joined flipE
  rw [iff q 0, iff (q+1) (2*q+1), iff 0 m, iff (2*q+1) (m+1), three_core hm,
    ta, tb, tq, t0, tm, tn]

set_option maxHeartbeats 2000000 in
theorem joined_ten {m q : ℕ} {F : Cells} (hm : m = 3*q+2) (hq : 3 ≤ q) (hqe : q%2 = 0)
    (M : MapOK (joined m q (2*q+1) (q+1) q) F) : CoversPath (m+2) := by
  have me : m%2 = 0 := by omega
  have ma : m-1 < m := by omega
  have odd : (m-1)%2 = 1 := by omega
  have ti {x y : ℕ} := @three_inj m x y (by omega)
  have tb (x : ℕ) (h : x < m+2) : three m x < m+2 := by
    unfold three
    split_ifs <;> omega
  refine covers M (joined_bd (by omega) (by omega) (by omega))
    (fun x => pos m (m-1) (three m x)) (fun x h => pos_bd me ma odd _ (tb x h)) ?_ ?_
  · intro x y xy hy
    have e : three m x ≠ three m y := fun h => xy.ne (ti h)
    rcases lt_or_gt_of_ne e with h|h
    · exact pos_inj me ma odd _ _ h (tb y hy)
    · exact (pos_inj me ma odd _ _ h (tb x (by omega))).symm
  · intro x y xy hy
    have P := pos_adj (m:=m) (b:=1) (by omega) me ma odd (by omega) (by omega)
    have e : three m x ≠ three m y := fun h => xy.ne (ti h)
    rcases lt_or_gt_of_ne e with h|h
    · exact (three_joined hm hq x y).trans (P _ _ h (tb y hy))
    · have C : joined m q (2*q+1) (q+1) q x y ↔ joined m q (2*q+1) (q+1) q y x :=
        ⟨M.rev, M.rev⟩
      rw [C, three_joined hm hq, P _ _ h (tb x (by omega))]
      simp only [nextTo, or_comm]

def third (m : ℕ) :=
  flipE (flipE (flipE (core m 2 1) 8 m 0 1) 7 (m+1) 2 3) 2 0 7 8

def lastPos (m x : ℕ) : ℕ :=
  if x = 0 then 2 else if x < 3 then x-1 else if x < 8 then m+4-x
  else if x < m then m+2-x else x-5

set_option maxHeartbeats 2000000 in
theorem joined_eleven {m : ℕ} (hm : 12 ≤ m) {F : Cells} (M : MapOK (third m) F) :
    CoversPath (m+2) := by
  refine covers M ?_ (lastPos m) ?_ ?_ ?_
  · unfold third flipE core link
    intros
    omega
  · intro x hx
    unfold lastPos
    split_ifs <;> omega
  · intro x y hxy hy
    unfold lastPos
    split_ifs <;> omega
  · intro x y hxy hy
    unfold third flipE core link stepAt nextTo lastPos
    grind (splits := 40) only

set_option maxHeartbeats 2000000 in
theorem pair {m q a b c : ℕ} {F : Cells} (H : MapOK (core m 2 q) F)
    (ha : 0 < a) (am : a < m) (hb : b < m) (hc : 0 < c) (_cm : c < m)
    (ba : a ≠ b) (ex : ¬core m 2 q b a) (ey : ¬core m 2 q c 0)
    (t1 : F b 0 m) (t2 : F 0 a m) (t3 : F c a (m+1)) (t4 : F a 0 (m+1)) :
    ∃ U, MapOK (joined m q a b c) U := by
  obtain ⟨T,J,_,_,keep⟩ := H.replace (H.rot t1) (H.rot (H.rot t2)) ba.symm ex
  have f := keep (H.rot t3) (by unfold corner; omega) (by unfold corner; omega)
  have g := keep (H.rot (H.rot t4)) (by unfold corner; omega) (by unfold corner; omega)
  have miss : ¬flipE (core m 2 q) 0 m b a c 0 := by
    rintro (h|h)
    · have bp : b ≠ 0 := by
        rintro rfl
        exact H.ir _ (H.incident.mpr ⟨_,t1⟩)
      unfold link at h
      omega
    exact ey h.1
  obtain ⟨U,K,_⟩ := J.replace f g (by omega) miss
  exact ⟨U,K⟩

end Short
open Short


set_option maxHeartbeats 1400000 in
theorem finish2 {s : ℕ} (hs : 4 ≤ s) (h : Start 2 s (12*s) 2 2 4) :
    CoversPath (12*s+2) := by
  obtain ⟨F,H,T⟩ := h
  have t1 : F (4*s+3) 0 (12*s) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
  have t2 : F 0 (4*s+1) (12*s) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t3 : F (12*s-2) (4*s+1) (12*s+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t4 : F (4*s+1) 0 (12*s+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
  obtain ⟨U,M⟩ := Short.pair H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold core stepAt; split_ifs <;> omega)
    (by unfold core stepAt; split_ifs <;> omega) t1 t2 t3 t4
  exact covers M (joined_bd (by omega) (by omega) (by omega)) (pos (12*s) (4*s+1))
    (pos_bd (by omega) (by omega) (by omega)) (pos_inj (by omega) (by omega) (by omega))
    (pos_adj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

set_option maxHeartbeats 1400000 in
theorem finish10 {s : ℕ} (hs : 3 ≤ s) (h : Start 10 s (12*s+8) 2 (4*s+2) 4) :
    CoversPath (12*s+10) := by
  obtain ⟨F,H,T⟩ := h
  have t1 : F (4*s+2+1) 0 (12*s+8) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
  have t2 : F 0 (2*(4*s+2)+1) (12*s+8) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    omega
  have t3 : F (4*s+2) (2*(4*s+2)+1) (12*s+8+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t4 : F (2*(4*s+2)+1) 0 (12*s+8+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    omega
  obtain ⟨U,M⟩ := Short.pair H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold core stepAt; split_ifs <;> omega)
    (by unfold core stepAt; split_ifs <;> omega) t1 t2 t3 t4
  exact joined_ten (by omega) (by omega) (by omega) M

set_option maxHeartbeats 1400000 in
theorem finish11 {s : ℕ} (hs : 4 ≤ s) (h : Start 11 s (12*s+9) 2 1 3) :
    CoversPath (12*s+11) := by
  obtain ⟨F,H,T⟩ := h
  let m := 12*s+9
  have hm : 12 ≤ m := by unfold m; omega
  have t1 : F 0 8 m := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t2 : F 8 1 m := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t3 : F 2 7 (m+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t4 : F 7 3 (m+1) := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  have t5 : F 2 0 7 := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
  have t6 : F 0 2 8 := by
    apply T _ _ _ (by omega)
    norm_num [needs, stepAt]
    split_ifs <;> omega
  obtain ⟨_,J,_,_,k⟩ := H.replace (H.rot t1) (H.rot (H.rot t2)) (by decide)
    (by unfold core stepAt; split_ifs <;> omega)
  have f := k (H.rot t3) (by unfold corner; omega) (by unfold corner; omega)
  have g := k (H.rot (H.rot t4)) (by unfold corner; omega) (by unfold corner; omega)
  have f' := k t5 (by unfold corner; omega) (by unfold corner; omega)
  have g' := k t6 (by unfold corner; omega) (by unfold corner; omega)
  obtain ⟨_,K,_,_,l⟩ := J.replace f g (by decide)
    (by unfold flipE core stepAt link; split_ifs <;> omega)
  have f'' := l f' (by unfold corner; omega) (by unfold corner; omega)
  have g'' := l g' (by unfold corner; omega) (by unfold corner; omega)
  obtain ⟨_,L,_⟩ := K.replace f'' g'' (by decide)
    (by unfold flipE core stepAt link; split_ifs <;> omega)
  exact joined_eleven hm L

end PathMap
end

section

/-! Full strips in complete graphs, following arXiv:2612.38167 §4.
The missing edges are internal seams and the two non-neighbours of the
new vertex. We leave both incident missing edges in the path. -/
namespace PathMap
namespace Long

set_option maxHeartbeats 900000 in
theorem complete {m t x y : ℕ} (hx : x < m) (hy : y < m) (ne : x ≠ y) :
    core m t 0 x y := by
  unfold core stepAt
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
theorem full {m : ℕ} {F : Cells} {p : ℕ → ℕ} (hm : 8 ≤ m)
    (H : MapOK (core m 0 0) F) (bp : ∀ i, i < m → p i < m)
    (inj : Set.InjOn p (Set.Iio m)) (hz : ∀ i, i+2 < m-2 → zig F p true i) :
    CoversPath (m+1) := by
  have eq (i j : ℕ) (hi : i < m) (hj : j < m) : p i = p j ↔ i = j :=
    ⟨fun e => inj hi hj e, congrArg p⟩
  obtain ⟨U,M,_⟩ := H.fan (v:=m) (by omega)
    (inj.mono (Set.Iio_subset_Iio (by omega))) hz (by unfold core; intros; omega)
  let r (i : ℕ) := if i+1 < m then p i else if i < m then m else p (m-1)
  let X := [(p 0,p 1),(p (m-4),p (m-3)),(p (m-3),p (m-2))]
  have edge (i j : ℕ) (ij : i < j) (hj : j < m) (safe : i+1 < j ∨ m-2 ≤ i) :
      fanE (core m 0 0) p (m-2) m (p i) (p j) := by
    refine .inr ⟨complete (bp i (by omega)) (bp j hj)
      (fun h => (show i ≠ j by omega) ((eq i j (by omega) hj).mp h)), ?_⟩
    rintro ⟨k,hk,ku,h⟩
    unfold link at h
    rw [eq i k (by omega) (by omega),eq j (k+1) hj (by omega),
      eq i (k+1) (by omega) (by omega),eq j k hj (by omega)] at h
    omega
  have no (i : ℕ) (hi : i < m) (hl : m-2 ≤ i) :
      ¬fanE (core m 0 0) p (m-2) m (p i) m := by
    have bi := bp i hi
    rintro (⟨j,hj,h⟩|⟨h,_⟩)
    · unfold link at h
      rw [eq i j hi (by omega)] at h
      omega
    unfold core at h
    omega
  refine ⟨_,U,r,X,M,?_,?_,?_,by simp [X],?_,?_⟩
  · rintro x y (⟨i,hi,h⟩ | ⟨h,_⟩)
    · have := bp i (by omega)
      unfold link at h
      omega
    unfold core at h
    omega
  · intro i hi
    unfold r
    have := bp (m-1) (by omega)
    split_ifs <;> first | omega | exact Nat.lt_succ_of_lt (bp i (by omega))
  · intro i hi j hj h
    change i < m+1 at hi
    change j < m+1 at hj
    have bm := bp (m-1) (by omega)
    unfold r at h
    split_ifs at h
    all_goals
      first
      | omega
      | exact inj (by show i < m; omega) (by show j < m; omega) h
      | have bi := bp i (by omega); have e := eq i (m-1) (by omega) (by omega); omega
      | have bj := bp j (by omega); have e := eq j (m-1) (by omega) (by omega); omega
  · intro i j hi hj ij
    have bi : i+1 < m := by omega
    unfold r
    rw [if_pos bi]
    split_ifs
    · exact edge i j (by omega) (by omega) (by omega)
    · exact .inl ⟨i,by omega,.inr ⟨rfl,rfl⟩⟩
    · exact edge i (m-1) (by omega) (by omega) (by omega)
  · intro i hi g
    by_cases small : i+2 < m
    · have a : r i = p i := if_pos (by omega)
      have b : r (i+1) = p (i+1) := if_pos (by omega)
      rw [a,b] at g ⊢
      by_cases inner : 0 < i ∧ i+2 < m-2
      · rcases g with ⟨j,hj,h⟩ | ⟨_,hs⟩
        · have ai := bp i (by omega)
          have aj := bp (i+1) (by omega)
          unfold link at h
          omega
        · exact (hs ⟨i,inner.1,inner.2,.inl ⟨rfl,rfl⟩⟩).elim
      simp only [X,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
      rcases (show i=0 ∨ i=m-4 ∨ i=m-3 by omega) with rfl|rfl|rfl
      · exact .inl (.inl ⟨rfl,rfl⟩)
      · exact .inr (.inl (.inl ⟨rfl,congrArg p (by omega)⟩))
      · exact .inr (.inr (.inl ⟨rfl,congrArg p (by omega)⟩))
    by_cases e : i+1 < m
    · have a : r i = p i := if_pos e
      have b : r (i+1) = m := by unfold r; split_ifs <;> omega
      rw [a,b] at g
      exact (no i (by omega) (by omega) g).elim
    have a : r i = m := by unfold r; split_ifs <;> omega
    have b : r (i+1) = p (m-1) := by unfold r; split_ifs <;> omega
    rw [a,b] at g
    exact (no (m-1) (by omega) (by omega) (M.rev g)).elim

def stride (s i : ℕ) : ℕ :=
  if i%2 = 0 then i else if i < 6*s then i+6*s else i-6*s

end Long

open Long

set_option maxHeartbeats 900000 in
theorem finish5 {s : ℕ} (hs : 2 ≤ s) (h : Start 5 s (12*s+4) 0 0 2) :
    CoversPath (12*s+5) := by
  obtain ⟨F,H,T⟩ := h
  refine full (p:=id) (by omega) H (fun _ hi => hi) (fun _ _ _ _ e => e) ?_
  intro i hi
  simp only [zig,id_eq,beq_iff_eq]
  split
  all_goals
    apply T _ _ _ (by omega)
    norm_num [needs,stepAt]
    split_ifs <;> omega

set_option maxHeartbeats 900000 in
theorem finish1 {s : ℕ} (hs : 3 ≤ s) (h : Start 1 s (12*s) 0 0 4) :
    CoversPath (12*s+1) := by
  obtain ⟨F,H,T⟩ := h
  have bd (i : ℕ) (hi : i < 12*s) : stride s i < 12*s := by
    unfold stride
    split_ifs <;> omega
  refine full (by omega) H bd ?_ ?_
  · intro i hi j hj e
    change i < 12*s at hi
    change j < 12*s at hj
    unfold stride at e
    split_ifs at e <;> omega
  intro i hi
  simp only [zig,beq_iff_eq]
  split
  all_goals
    apply T _ _ _ (bd _ (by omega))
    simp only [needs,List.mem_cons,Prod.mk.injEq,stepAt,stride]
    grind (splits := 40) only

namespace Long

/-- In residue 8, column j starts at W[j] and descends by 12 each row.
The entries below are W[j]+j+4. Two final slots are used for 24 and 12. -/
def bias : ℕ → ℕ
  | 0 => 4 | 1 => 13 | 2 => 24 | 3 => 2 | 4 => 21 | 5 => 12
  | 6 => 0 | 7 => 15 | 8 => 22 | 9 => 24 | 10 => 11 | _ => 32

def stripRaw (m i : ℕ) : ℕ :=
  if i+2 < m then m+bias (i%12)-i-4 else if i+1 < m then 24 else 12

def wrap (m x : ℕ) : ℕ := if x < m then x else x-m

set_option maxHeartbeats 900000 in
theorem column (i : ℕ) :
    (i%12=0 ∧ bias (i%12)=4) ∨ (i%12=1 ∧ bias (i%12)=13) ∨
    (i%12=2 ∧ bias (i%12)=24) ∨ (i%12=3 ∧ bias (i%12)=2) ∨
    (i%12=4 ∧ bias (i%12)=21) ∨ (i%12=5 ∧ bias (i%12)=12) ∨
    (i%12=6 ∧ bias (i%12)=0) ∨ (i%12=7 ∧ bias (i%12)=15) ∨
    (i%12=8 ∧ bias (i%12)=22) ∨ (i%12=9 ∧ bias (i%12)=24) ∨
    (i%12=10 ∧ bias (i%12)=11) ∨ (i%12=11 ∧ bias (i%12)=32) := by
  have h := Nat.mod_lt i (by decide : 0 < 12)
  interval_cases i%12 <;> decide

set_option maxHeartbeats 900000 in
theorem raw_eq {m i : ℕ} (hm : m%12 = 7) (hi : i+2 < m) :
    stripRaw m i + i + 4 = m + bias (i%12) := by
  rw [stripRaw, if_pos hi]
  have h := column i
  omega

set_option maxHeartbeats 900000 in
theorem raw_below {m : ℕ} (hm : 50 ≤ m) (i : ℕ) : stripRaw m i < 2*m := by
  have h := column i
  unfold stripRaw
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
theorem strip_inj {m : ℕ} (hm : 50 ≤ m) (h7 : m%12=7) :
    Set.InjOn (fun i => wrap m (stripRaw m i)) (Set.Iio m) := by
  intro i hi j hj h
  change i < m at hi
  change j < m at hj
  have ri : i+2 < m → stripRaw m i + i + 4 = m + bias (i%12) := raw_eq h7
  have rj : j+2 < m → stripRaw m j + j + 4 = m + bias (j%12) := raw_eq h7
  have ei : ¬i+2 < m → stripRaw m i = if i+1 < m then 24 else 12 := by
    intro e
    rw [stripRaw, if_neg e]
  have ej : ¬j+2 < m → stripRaw m j = if j+1 < m then 24 else 12 := by
    intro e
    rw [stripRaw, if_neg e]
  have ci := column i
  have cj := column j
  simp only [wrap] at h
  grind (splits := 80) only

set_option maxHeartbeats 900000 in
theorem wrap_shift {m x y u : ℕ} (x0 : x < 2*m) (y0 : y < 2*m) (hu : u < m)
    (h : y+u=x ∨ y+u=x+m) : stepAt m (wrap m y) (wrap m x) = u := by
  unfold stepAt wrap
  grind only

set_option maxHeartbeats 900000 in
theorem strip_turn {s : ℕ} (_hs : 7 ≤ s) {F : Cells}
    (T : Turns (12*s+7) 1 F (needs 8 s)) (x y z u v : ℕ)
    (hx : x < 2*(12*s+7)) (hy : y < 2*(12*s+7)) (hz : z < 2*(12*s+7))
    (hu : u < 12*s+7) (hv : v < 12*s+7)
    (du : y+u=x ∨ y+u=x+(12*s+7)) (dv : y+v=z ∨ y+v=z+(12*s+7))
    (req : (0,u,v) ∈ needs 8 s) :
    F (wrap (12*s+7) x) (wrap (12*s+7) y) (wrap (12*s+7) z) := by
  refine T _ _ _ (by unfold wrap; split_ifs <;> omega) ?_
  rw [Nat.mod_one,wrap_shift hx hy hu du,wrap_shift hz hy hv dv]
  exact req

end Long

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 900000 in
theorem finish8 {s : ℕ} (hs : 7 ≤ s) (h : Start 8 s (12*s+7) 0 0 1) :
    CoversPath (12*s+8) := by
  obtain ⟨F,H,T⟩ := h
  have hm : 50 ≤ 12*s+7 := by omega
  have h7 : (12*s+7)%12 = 7 := by omega
  refine full (by omega) H ?_ (strip_inj hm h7) ?_
  · intro i _
    have h := raw_below hm i
    unfold wrap
    split_ifs <;> omega
  intro i hi
  have t := strip_turn hs T
  have A := raw_eq (i:=i) h7 (by omega)
  have B := raw_eq (i:=i+1) h7 (by omega)
  have C := raw_eq (i:=i+2) h7 (by omega)
  have a := raw_below hm i
  have b := raw_below hm (i+1)
  have c := raw_below hm (i+2)
  rw [show (i+1)%12=(i%12+1)%12 by omega] at B
  rw [show (i+2)%12=(i%12+2)%12 by omega] at C
  simp only [zig,beq_iff_eq]
  have hr := Nat.mod_lt i (by decide : 0 < 12)
  interval_cases r : i%12
  all_goals
    norm_num [bias] at A B C
    first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  · apply t _ _ _ (12*s-1) 10 <;> first | omega | norm_num [needs]
  · apply t _ _ _ 13 23 <;> first | omega | norm_num [needs]
  · apply t _ _ _ 23 18 <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s-1) 10 <;> first | omega | norm_num [needs]
  · apply H.rot
    apply H.rot
    apply t _ _ _ 13 23 <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s+6) (12*s-7) <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s-7) 6 <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s) (12*s+6) <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s+6) (12*s-7) <;> first | omega | norm_num [needs]
  · apply H.rot
    apply t _ _ _ (12*s-7) 6 <;> first | omega | norm_num [needs]
  · apply t _ _ _ (12*s-13) (12*s-22) <;> first | omega | norm_num [needs]
  · apply t _ _ _ 21 (12*s-1) <;> first | omega | norm_num [needs]

end PathMap
end

section

/-! In residue 3 we move the missing edge to the endpoints of the long
strip before introducing the new vertex (arXiv:2612.38167 §6). -/
namespace PathMap
namespace Extra

def after (m a : ℕ) :=
  flipE (flipE (core m 2 0) a (a-2) m (m+1)) (m-2) 0 (a-2) a

set_option maxHeartbeats 1000000 in
theorem edges {m a : ℕ} (ha : 2 < a) (am : a+2 < m) (x y : ℕ) :
    after m a x y ↔ x < m+2 ∧ y < m+2 ∧ x ≠ y ∧ ¬link (m-2) 0 x y := by
  unfold after flipE core stepAt link
  grind (splits := 40) only

set_option maxHeartbeats 1000000 in
theorem prepare {m a : ℕ} {F : Cells} (ha : 2 < a) (am : a+2 < m)
    (H : MapOK (core m 2 0) F)
    (t1 : F a (a-2) m) (t2 : F (a-2) a (m+1))
    (t3 : F (a-2) (m-2) 0) (t4 : F (m-2) a 0)
    {p : ℕ → ℕ} (bp : ∀ i, i < m → p i < m) (inj : Set.InjOn p (Set.Iio m))
    (head : p 0 = 0) (tail : p (m-1) = m-2)
    (z : ∀ i, i+2 < m → zig F p true i) :
    ∃ V, MapOK (after m a) V ∧ ∀ i, i+2 < m → zig V p true i := by
  obtain ⟨_,J,_,_,k⟩ := H.replace t1 t2 (by omega) (by unfold core; omega)
  have f := k (H.rot t3) (by unfold corner; omega) (by unfold corner; omega)
  have g := k (H.rot (H.rot t4)) (by unfold corner; omega) (by unfold corner; omega)
  obtain ⟨V,K,_,_,l⟩ := J.replace f g (by omega) (by unfold flipE link; omega)
  refine ⟨V,K,?_⟩
  have avoid (i j : ℕ) (hi : i+2 < m) (lo : i ≤ j) (up : j ≤ i+2) :
      p j < m ∧ (i = 0 → p j ≠ m-2) ∧ (i ≠ 0 → p j ≠ 0) := by
    have hj : j < m := by omega
    refine ⟨bp j hj,?_,?_⟩
    · intro h e
      have eq : j = m-1 := inj hj (show m-1 < m by omega) (e.trans tail.symm)
      omega
    · intro h e
      have eq : j = 0 := inj hj (show 0 < m by omega) (e.trans head.symm)
      omega
  intro i hi
  have A := avoid i i hi (by omega) (by omega)
  have B := avoid i (i+1) hi (by omega) (by omega)
  have C := avoid i (i+2) hi (by omega) (by omega)
  have zi := z i hi
  unfold zig at zi ⊢
  split_ifs at zi ⊢
  all_goals
    exact l (k zi (by unfold corner; omega) (by unfold corner; omega))
      (by unfold corner; omega) (by unfold corner; omega)

def idx (m i : ℕ) := if i+1 < m then i+1 else 0

set_option maxHeartbeats 1000000 in
theorem final {m a : ℕ} {F : Cells} (ha : 2 < a) (am : a+2 < m)
    (H : MapOK (after m a) F) {p : ℕ → ℕ}
    (bp : ∀ i, i < m → p i < m) (inj : Set.InjOn p (Set.Iio m))
    (head : p 0 = 0) (tail : p (m-1) = m-2)
    (z : ∀ i, i+2 < m → zig F p true i) : CoversPath (m+3) := by
  obtain ⟨U,M,_⟩ := H.fan (v:=m+2) (by omega) inj z
    (by intro y e; rw [edges ha am] at e; omega)
  let r (i : ℕ) := if i < m then p (idx m i) else if i = m then m
    else if i = m+1 then m+2 else m+1
  let X := [(p (m-2),p (m-1)),(0,m)]
  have b (i : ℕ) : idx m i < m := by unfold idx; split_ifs <;> omega
  have br (i : ℕ) := bp _ (b i)
  have eq (i j : ℕ) (hi : i < m) (hj : j < m) : p i = p j ↔ i = j :=
    ⟨fun e => inj hi hj e, congrArg p⟩
  have far (x y : ℕ) (hx : x < m+2) (hy : m ≤ y) (hu : y < m+2) (ne : x ≠ y) :
      fanE (after m a) p m (m+2) x y := by
    refine .inr ⟨(edges ha am _ _).mpr ⟨hx,hu,ne,by unfold link; omega⟩,?_⟩
    rintro ⟨i,_,hi,h⟩
    have := bp i (by omega)
    have := bp (i+1) (by omega)
    unfold link at h
    omega
  have old (i j : ℕ) (ij : i+1 < j) (hj : j < m) :
      fanE (after m a) p m (m+2) (p (idx m i)) (p (idx m j)) := by
    refine .inr ⟨(edges ha am _ _).mpr ⟨by have := br i; omega,by have := br j; omega,?_,?_⟩,?_⟩
    · intro e
      rw [eq _ _ (b i) (b j)] at e
      unfold idx at e
      split_ifs at e <;> omega
    · have ei : idx m i = i+1 := if_pos (by omega)
      rintro (⟨h,_⟩|⟨h,_⟩)
      · have := (eq _ (m-1) (b i) (by omega)).mp (h.trans tail.symm)
        omega
      have := (eq _ 0 (b i) (by omega)).mp (h.trans head.symm)
      omega
    · have ei : idx m i = i+1 := if_pos (by omega)
      have ej : idx m j = j+1 ∨ idx m j = 0 := by unfold idx; split <;> simp
      rintro ⟨k,hk,ku,(⟨u,v⟩|⟨u,v⟩)⟩
      · have ui := (eq _ k (b i) (by omega)).mp u
        have vj := (eq _ (k+1) (b j) (by omega)).mp v
        omega
      have ui := (eq _ (k+1) (b i) (by omega)).mp u
      have vj := (eq _ k (b j) (by omega)).mp v
      omega
  have absent (x : ℕ) (hx : m ≤ x) :
      ¬fanE (after m a) p m (m+2) x (m+2) := by
    rintro (⟨i,hi,h⟩ | ⟨h,_⟩)
    · have := bp i hi
      unfold link at h
      omega
    rw [edges ha am] at h
    omega
  refine ⟨_,U,r,X,M,?_,?_,?_,by simp [X],?_,?_⟩
  · rintro x y (⟨i,hi,h⟩ | ⟨h,_⟩)
    · have := bp i hi
      unfold link at h
      omega
    rw [edges ha am] at h
    omega
  · intro i hi
    have := br i
    unfold r
    split_ifs <;> omega
  · intro i hi j hj e
    change i < m+3 at hi
    change j < m+3 at hj
    have bi := br i
    have bj := br j
    have hne : p (idx m i) = p (idx m j) ↔ idx m i = idx m j := eq _ _ (b i) (b j)
    unfold r at e
    unfold idx at hne bi bj e
    grind (splits := 30) only
  · intro i j hi hj ij
    have := br i
    unfold r
    split_ifs
    all_goals first | omega | exact old i j ij (by omega) |
      exact .inl ⟨idx m i,b i,.inr ⟨rfl,rfl⟩⟩ | exact far _ _ (by omega) (by omega) (by omega) (by omega)
  · intro i hi g
    by_cases sm : i+2 < m
    · have e : r i = p (i+1) := by simp [r,idx,show i < m by omega,show i+1 < m by omega]
      have f : r (i+1) = p (i+2) := by simp [r,idx,show i+1 < m by omega,sm]
      rw [e,f] at g ⊢
      by_cases cut : i+3 < m
      · rcases g with ⟨j,_,t⟩ | ⟨_,t⟩
        · have := bp (i+1) (by omega)
          have := bp (i+2) sm
          unfold link at t
          omega
        exact (t ⟨i+1,by omega,cut,.inl ⟨rfl,rfl⟩⟩).elim
      exact ⟨_,List.mem_cons_self,.inl ⟨congrArg p (by omega),congrArg p (by omega)⟩⟩
    rcases (show i=m-2 ∨ i=m-1 ∨ i=m ∨ i=m+1 by omega) with e|e|e|e
    · have f : r i = m-2 := by
        rw [← tail]
        unfold r idx
        split_ifs <;> first | omega | exact congrArg p (by omega)
      have g' : r (i+1) = 0 := by
        unfold r idx
        split_ifs <;> omega
      rw [f,g'] at g
      rcases g with ⟨j,_,t⟩ | ⟨t,_⟩
      · unfold link at t; omega
      exact ((edges ha am _ _).mp t).2.2.2 (.inl ⟨rfl,rfl⟩) |>.elim
    · refine ⟨(0,m),by simp [X],.inl ⟨?_,?_⟩⟩
      · unfold r idx
        split_ifs <;> omega
      unfold r
      split_ifs <;> omega
    · subst i
      have t : r m = m := by unfold r; split_ifs <;> omega
      have w : r (m+1) = m+2 := by unfold r; split_ifs <;> omega
      rw [t,w] at g
      exact (absent m (by omega) g).elim
    · subst i
      have t : r (m+1) = m+2 := by unfold r; split_ifs <;> omega
      have w : r (m+2) = m+1 := by unfold r; split_ifs <;> omega
      rw [t,w] at g
      exact (absent (m+1) (by omega) (M.rev g)).elim

def path (s i : ℕ) :=
  if i%4=0 then i else if i%4=3 then i-1 else
  let j := if i%4=1 then i+4*s else i+4*s+1
  if j < 12*s then j else j-12*s

set_option maxHeartbeats 1000000 in
theorem bound {s : ℕ} (_hs : 4 ≤ s) (i : ℕ) (hi : i < 12*s) :
    path s i < 12*s := by
  unfold path
  grind (splits := 20) only

set_option maxHeartbeats 1000000 in
theorem inject {s : ℕ} (_hs : 4 ≤ s) : Set.InjOn (path s) (Set.Iio (12*s)) := by
  intro i hi j hj h
  change i < 12*s at hi
  change j < 12*s at hj
  unfold path at h
  grind (splits := 30) only

set_option maxHeartbeats 1000000 in
theorem strip {s : ℕ} (hs : 4 ≤ s) {F : Cells} (T : Turns (12*s) 4 F (needs 3 s)) :
    ∀ i, i+2 < 12*s → zig F (path s) true i := by
  intro i hi
  simp only [zig,beq_iff_eq]
  split
  all_goals
    apply T _ _ _ (bound hs _ (by omega))
    simp only [needs,List.mem_cons,Prod.mk.injEq,stepAt,path]
    grind (splits := 60) only

end Extra

set_option maxHeartbeats 900000 in
set_option maxHeartbeats 1000000 in
theorem finish3 {s : ℕ} (hs : 4 ≤ s) (h : Start 3 s (12*s) 2 0 4) :
    CoversPath (12*s+3) := by
  obtain ⟨F,H,T⟩ := h
  let a := 4*s+1
  have ha : 2 < a := by unfold a; omega
  have am : a+2 < 12*s := by unfold a; omega
  have t1 : F a (a-2) (12*s) := by
    apply T _ _ _ (by omega)
    simp only [needs,List.mem_cons]
    right; right; right; right; left
    simp only [Prod.mk.injEq,stepAt,a]
    split_ifs <;> omega
  have t2 : F (a-2) a (12*s+1) := by
    apply T _ _ _ (by omega)
    simp only [needs,List.mem_cons]
    right; right; right; right; right; left
    simp only [Prod.mk.injEq,stepAt,a]
    split_ifs <;> omega
  have t3 : F (a-2) (12*s-2) 0 := by
    apply T _ _ _ (by omega)
    simp only [needs,List.mem_cons]
    right; right; left
    simp only [Prod.mk.injEq,stepAt,a]
    split_ifs <;> omega
  have t4 : F (12*s-2) a 0 := by
    apply T _ _ _ (by omega)
    simp only [needs,List.mem_cons]
    right; right; right; left
    simp only [Prod.mk.injEq,stepAt,a]
    split_ifs <;> omega
  have h0 : Extra.path s 0 = 0 := by simp [Extra.path]
  have h1 : Extra.path s (12*s-1) = 12*s-2 := by
    unfold Extra.path
    grind only
  obtain ⟨V,K,z⟩ := Extra.prepare ha am H t1 t2 t3 t4 (Extra.bound hs) (Extra.inject hs)
    h0 h1 (Extra.strip hs T)
  exact Extra.final ha am K (Extra.bound hs) (Extra.inject hs) h0 h1 z

end PathMap
end

section
namespace PathMap
namespace Belt

variable {N r s : ℕ} {G : Edges} {F : Cells}

-- Coordinates 0 through N+1 follow the strip. The remaining coordinates
-- are fixed so the omitted old vertex and all added vertices come last.
def w (i : ℕ) : ℕ :=
  let b := i/6*6
  match i%6 with
  | 0 => b+1
  | 1 => b
  | 2 => b+3
  | 3 => b+5
  | 4 => b+2
  | _ => b+4

def pt (N i : ℕ) := if i < N+2 then w i else i

lemma wlt (e : N = 12*s) {i : ℕ} (hi : i < N+2) : w i < N+2 := by
  have lt : i%6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases k : i%6 <;> simp [w,k] <;> omega

lemma winj : Function.Injective w := by
  intro i j eq
  have lt : i%6 < 6 := Nat.mod_lt _ (by decide)
  have rt : j%6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases a : i%6 <;> interval_cases b : j%6 <;> simp [w,a,b] at eq <;> omega

lemma pinj (e : N = 12*s) : Function.Injective (pt N) := by
  intro i j eq
  unfold pt at eq
  split at eq <;> split at eq
  · exact winj eq
  · have := wlt e (i:=i) (by assumption); omega
  · have := wlt e (i:=j) (by assumption); omega
  exact eq

lemma plt (e : N = 12*s) (hr : 4 ≤ r) {i : ℕ} (h : i < N+r) : pt N i < N+r := by
  unfold pt
  split
  · have := wlt e (i:=i) (by assumption); omega
  exact h

def req (N : ℕ) :=
  [(0,N+1,N), (0,N,2), (2,1,3), (2,3,2), (1,N-2,N), (1,N,N+2)]

lemma strip (e : N = 12*s) (hs : 4 ≤ s)
    (T : Turns (N+3) 3 F (req N)) :
    ∀ i, i+2 < N+2 → zig F w false i := by
  intro i hi
  have tr (a b c : ℕ) (lt : b < N+3) (q : ℕ × ℕ × ℕ) (hq : q ∈ req N)
      (r : (b%3,stepAt (N+3) b a,stepAt (N+3) b c) = q) : F a b c :=
    T a b c lt (r.symm ▸ hq)
  have le : i % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases k : i % 6
  all_goals
    have m : (i+1)%6 = ((i%6)+1)%6 := by omega
    have n : (i+2)%6 = ((i%6)+2)%6 := by omega
    have odd : (i%2) = (i%6)%2 := by omega
    simp [zig,w,m,n,odd,k]
  · apply tr _ _ _ (by omega) (0,N+1,N) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · apply tr _ _ _ (by omega) (0,N,2) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · apply tr _ _ _ (by omega) (2,1,3) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · apply tr _ _ _ (by omega) (2,3,2) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · apply tr _ _ _ (by omega) (1,N-2,N) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · apply tr _ _ _ (by omega) (1,N,N+2) (by simp [req])
    simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega


def row (N i j : ℕ) :=
  (1 ≤ i ∧ i < N ∧ j = i+1) ∨ (1 ≤ j ∧ j < N ∧ i = j+1)

def base (N r : ℕ) : Edges := fun i j =>
  row N i j ∨ link (N+2) (N+r-1) i j ∨ (N+3 ≤ i ∧ N+3 ≤ j)

def swap (B : Edges) (a b c d : ℕ) : Edges := fun i j =>
  ¬link c d i j ∧ (B i j ∨ link a b i j)

structure Model (N r : ℕ) (G B : Edges) : Prop where
  bd : ∀ ⦃x y⦄, G x y → x < N+r
  gap : ∀ i j, i < N+r → j < N+r → i ≠ j → (¬G (pt N i) (pt N j) ↔ B i j)

lemma ptLink (e : N = 12*s) (a b i j : ℕ) :
    link (pt N a) (pt N b) (pt N i) (pt N j) ↔ link a b i j := by
  simp only [link,(pinj e).eq_iff]

lemma Model.flip {B : Edges} (M : Model N r G B) (e : N = 12*s) (hr : 4 ≤ r)
    (a b c d : ℕ) (hc : c < N+r) (hd : d < N+r) :
    Model N r (flipE G (pt N a) (pt N b) (pt N c) (pt N d)) (swap B a b c d) := by
  constructor
  · rintro x y ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨h,_⟩)
    · exact plt e hr hc
    · exact plt e hr hd
    exact M.bd h
  · intro i j hi hj ne
    unfold flipE swap
    rw [ptLink e,ptLink e]
    have := M.gap i j hi hj ne
    grind only

lemma cut (e : N = 12*s) (i j : ℕ) :
    seam w (N+2) (pt N i) (pt N j) ↔ row N i j := by
  constructor
  · rintro ⟨k,hk,lt,l⟩
    have t : link k (k+1) i j := by
      apply (ptLink e _ _ _ _).mp
      rw [show pt N k = w k by simp [pt,show k < N+2 by omega],
          show pt N (k+1) = w (k+1) by simp [pt,show k+1 < N+2 by omega]]
      exact l
    unfold row; rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rintro (⟨hi,hk,rfl⟩|⟨hj,hk,rfl⟩)
  · exact ⟨i,hi,by omega,.inl ⟨if_pos (by omega),if_pos (by omega)⟩⟩
  exact ⟨j,hj,by omega,.inr ⟨if_pos (by omega),if_pos (by omega)⟩⟩

lemma initial (e : N = 12*s) (hr : 4 ≤ r) :
    Model N r (fanE (core (N+3) (r-4) 0) w (N+2) (N+r-1)) (base N r) := by
  constructor
  · rintro a b (⟨i,hi,l⟩|⟨g,_⟩)
    · have := wlt e hi
      rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    unfold core at g; omega
  intro i j hi hj ne
  have ci : pt N i ≠ pt N j := (pinj e).ne ne
  have bound (k : ℕ) : (pt N k < N+3 ↔ k < N+3) ∧
      (pt N k < N+3+(r-4) ↔ k < N+r-1) ∧ (pt N k = N+r-1 ↔ k = N+r-1) := by
    unfold pt; split
    · have := wlt e (i:=k) (by assumption); omega
    omega
  have bi := bound i
  have bj := bound j
  have co : core (N+3) (r-4) 0 (pt N i) (pt N j) ↔
      (i < N+3 ∧ j < N+r-1) ∨ (j < N+3 ∧ i < N+r-1) := by
    unfold core stepAt
    split_ifs <;> omega
  have spoke : (∃ k, k < N+2 ∧ link (N+r-1) (w k) (pt N i) (pt N j)) ↔
      (i=N+r-1 ∧ j<N+2) ∨ (j=N+r-1 ∧ i<N+2) := by
    constructor
    · rintro ⟨k,hk,l⟩
      have z : w k = pt N k := (if_pos hk).symm
      rw [z] at l
      simp only [link, (pinj e).eq_iff,bi.2.2,bj.2.2] at l
      omega
    rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨j,h,.inl ⟨bi.2.2.mpr rfl,if_pos h⟩⟩
    exact ⟨i,h,.inr ⟨if_pos h,bj.2.2.mpr rfl⟩⟩
  unfold fanE base
  rw [co,spoke,cut e]
  unfold row link
  omega


abbrev face (N : ℕ) (F : Cells) (a b c : ℕ) := F (pt N a) (pt N b) (pt N c)

structure State (N r : ℕ) (G : Edges) (F : Cells) (B : Edges) : Prop where
  ok : MapOK G F
  model : Model N r G B

lemma State.change {B : Edges} (S : State N r G F B) (e : N = 12*s) (hr : 4 ≤ r)
    {a b c d : ℕ} (h : face N F a b c) (k : face N F b a d)
    (hc : c < N+r) (hd : d < N+r) (ne : c ≠ d) (miss : B c d) :
    ∃ G' F', State N r G' F' (swap B a b c d) ∧ face N F' b c d ∧ face N F' a d c ∧
      ∀ ⦃x y z⦄, face N F x y z → ¬corner a b c x y z → ¬corner b a d x y z → face N F' x y z := by
  obtain ⟨U,K,f,g,o⟩ := S.ok.replace h k ((pinj e).ne ne) ((S.model.gap _ _ hc hd ne).mpr miss)
  refine ⟨_,U,⟨K,S.model.flip e hr a b c d hc hd⟩,f,g,?_⟩
  intro x y z t i j
  exact o t (by simpa only [corner,(pinj e).eq_iff] using i)
    (by simpa only [corner,(pinj e).eq_iff] using j)

lemma nearby (e : N = 12*s) {i j k}
    (u : used w (N+2) false (pt N i) (pt N j) (pt N k)) :
    i < N+2 ∧ j < N+2 ∧ k < N+2 ∧ i ≤ j+2 ∧ j ≤ i+2 ∧ i ≤ k+2 ∧ k ≤ i+2 ∧
      j ≤ k+2 ∧ k ≤ j+2 := by
  obtain ⟨x,hx,t⟩ := u
  have p0 : w x = pt N x := (if_pos (by omega : x < N+2)).symm
  have p1 : w (x+1) = pt N (x+1) := (if_pos (by omega : x+1 < N+2)).symm
  have p2 : w (x+2) = pt N (x+2) := (if_pos hx).symm
  unfold zig at t
  split at t <;> simp only [corner,p0,p1,p2,(pinj e).eq_iff] at t <;> omega

def more (N r : ℕ) :=
  if r=4 then [] else if r=6 then [(2,N+3,N+2)] else
    [(0,N+4,5),(1,N+4,5),(0,N+5,N-2),(2,N+4,N-4),(2,N+3,N+2)]

def pent (N r : ℕ) (F : Cells) :=
  face N F (N-3) (N-1) (N+3) ∧ face N F (N-1) (N-3) (N+r-1) ∧
  face N F (N+1) (N+2) (N-4) ∧ face N F (N+2) (N+1) (N-3) ∧
  face N F (N+1) (N-4) (N-1)

def extra (N : ℕ) (F : Cells) :=
  face N F 1 3 (N+4) ∧ face N F 3 1 (N+6) ∧
  face N F N 2 (N+4) ∧ face N F 2 N (N+5) ∧
  face N F 7 10 2 ∧ face N F 10 7 3 ∧
  face N F 0 (N+4) 10 ∧ face N F (N+4) 0 7

set_option maxHeartbeats 1800000 in
lemma beginFan (e : N = 12*s) (hs : 4 ≤ s) (hr : 4 ≤ r)
    (H : MapOK (core (N+3) (r-4) 0) F) (T : Turns (N+3) 3 F (more N r ++ req N)) :
    ∃ G' F', State N r G' F' (base N r) ∧
      (6 ≤ r → pent N r F') ∧ (r=7 → extra N F') := by
  have a : Turns (N+3) 3 F (req N) := fun x y z h t => T x y z h (List.mem_append_right _ t)
  have emp : ∀ y, ¬core (N+3) (r-4) 0 (N+r-1) y := by
    intro y; unfold core; omega
  obtain ⟨U,K,o,b⟩ := H.fan (show 3 ≤ N+2 by omega) winj.injOn (strip e hs a) emp
  have tr (x y z : ℕ) (lt : y < N+3) (q : ℕ × ℕ × ℕ) (hq : q ∈ more N r ++ req N)
      (u : (y%3,stepAt (N+3) y x,stepAt (N+3) y z) = q) : F x y z :=
    T x y z lt (u.symm ▸ hq)
  have t1 : pt N (N-1) = N-2 := by
    simp [pt,w, show (N-1)%6=5 by omega, show N-1 < N+2 by omega]; omega
  have t2 : pt N (N-3) = N-1 := by
    simp [pt,w, show (N-3)%6=3 by omega, show N-3 < N+2 by omega]; omega
  have t3 : pt N (N-4) = N-3 := by
    simp [pt,w, show (N-4)%6=2 by omega, show N-4 < N+2 by omega]; omega
  have t4 : pt N (N+1) = N := by
    simp [pt,w, show (N+1)%6=1 by omega]; omega
  have t5 : pt N N = N+1 := by
    simp [pt,w,show N%6=0 by omega]; omega
  have t6 : pt N (N+2) = N+2 := by simp [pt]
  have t7 : pt N (N+3) = N+3 := by simp [pt]
  have t8 : pt N (N+4) = N+4 := by simp [pt]
  have t9 : pt N (N+5) = N+5 := by simp [pt]
  have tx : pt N (N+r-1) = N+r-1 := by simp [pt, show ¬N+r-1<N+2 by omega]
  have fc {i j k} (far : (i < N+2 ∧ j < N+2 ∧ k < N+2 ∧ i ≤ j+2 ∧ j ≤ i+2 ∧
       i ≤ k+2 ∧ k ≤ i+2 ∧ j ≤ k+2 ∧ k ≤ j+2) → False)
      (f : face N F i j k) : face N U i j k := o f (fun u => far (nearby e u))
  refine ⟨_,U,⟨K,initial e hr⟩,?_,?_⟩
  · intro r6
    have z : r ≠ 4 := by omega
    refine ⟨fc (by omega) ?_, ?_, fc (by omega) ?_, fc (by omega) ?_, fc (by omega) ?_⟩
    · unfold face; rw [t2,t1,t7]
      apply H.rot
      apply tr _ _ _ (by omega) (2,N+3,N+2) (by by_cases w : r=6 <;> simp [more,z,w])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
    · unfold face; rw [tx]
      apply b (z := w (N-2))
      · refine ⟨N-3,by omega,?_⟩
        have f1 : pt N (N-1) = w (N-1) := if_pos (by omega)
        have f2 : pt N (N-3) = w (N-3) := if_pos (by omega)
        simp [zig,show (N-3)%2=1 by omega,show N-3+1=N-2 by omega,
          show N-3+2=N-1 by omega, f1,f2,corner]
      rw [cut e]; unfold row; omega
    · unfold face; rw [t4,t6,t3]
      apply H.rot
      apply tr _ _ _ (by omega) (0,N,2) (by simp [req])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
    · unfold face; rw [t6,t4,t2]
      apply H.rot
      apply H.rot
      apply tr _ _ _ (by omega) (2,1,3) (by simp [req])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
    · unfold face; rw [t4,t3,t1]
      apply H.rot
      apply tr _ _ _ (by omega) (0,N+1,N) (by simp [req])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
  · intro r7
    subst r
    have p0 : pt N 0 = 1 := by simp [pt,w]
    have p1 : pt N 1 = 0 := by simp [pt,w]
    have p2 : pt N 2 = 3 := by simp [pt,w,show 2<N+2 by omega]
    have p3 : pt N 3 = 5 := by simp [pt,w,show 3<N+2 by omega]
    have p7 : pt N 7 = 6 := by simp [pt,w,show 7<N+2 by omega]
    have p10 : pt N 10 = 8 := by simp [pt,w,show 10<N+2 by omega]
    have t10 : pt N (N+6) = N+7-1 := by simp [pt]
    refine ⟨fc (by omega) ?_, ?_, fc (by omega) ?_, fc (by omega) ?_,
      fc (by omega) ?_, fc (by omega) ?_, fc (by omega) ?_, fc (by omega) ?_⟩
    · unfold face; rw [p1,p3,t8]
      apply H.rot
      apply tr _ _ _ (by omega) (0,N+4,5) (by simp [more])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | norm_num
    · unfold face; rw [t10]
      apply b (z := w 2)
      · refine ⟨1,by omega,?_⟩
        simp [zig,p3,p1,w,corner]
      rw [cut e]; unfold row; omega
    · unfold face; rw [t5,p2,t8]
      apply H.rot
      apply tr _ _ _ (by omega) (1,N+4,5) (by simp [more])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> omega
    · unfold face; rw [p2,t5,t9]
      apply H.rot
      apply tr _ _ _ (by omega) (0,N+5,N-2) (by simp [more])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | (norm_num; omega)
    · unfold face; rw [p7,p10,p2]
      apply H.rot
      apply tr _ _ _ (by omega) (0,N,2) (by simp [req])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | (norm_num; omega)
    · unfold face; rw [p10,p7,p3]
      apply H.rot
      apply H.rot
      apply tr _ _ _ (by omega) (2,1,3) (by simp [req])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | norm_num
    · unfold face; rw [p0,t8,p10]
      apply H.rot
      apply H.rot
      apply tr _ _ _ (by omega) (2,N+4,N-4) (by simp [more])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | (norm_num; omega)
    · unfold face; rw [t8,p0,p7]
      apply tr _ _ _ (by omega) (1,N+4,5) (by simp [more])
      simp only [Prod.mk.injEq,stepAt]; split_ifs <;> first | omega | norm_num


def mid (N r : ℕ) : Edges :=
  swap (swap (swap (base N r) (N-3) (N-1) (N+3) (N+r-1))
      (N+1) (N+2) (N-4) (N-3)) (N+1) (N-4) (N-1) (N-3)

def last (N : ℕ) : Edges :=
  swap (swap (swap (swap (mid N 7) 1 3 (N+4) (N+6))
      N 2 (N+4) (N+5)) 7 10 2 3) 0 (N+4) 10 7

lemma carry {U : Cells} (u : extra N F)
    (go : ∀ ⦃i j k⦄, face N F i j k → i ≤ 10 ∨ j ≤ 10 → face N U i j k) :
    extra N U := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := u
  exact ⟨go a (by omega), go b (by omega), go c (by omega), go d (by omega),
    go e (by omega), go f (by omega), go g (by omega), go h (by omega)⟩

set_option maxHeartbeats 1200000 in
lemma middle (e : N = 12*s) (hs : 4 ≤ s) (hr : 6 ≤ r)
    (S : State N r G F (base N r)) (h : pent N r F) (ex : r=7 → extra N F) :
    ∃ G' F', State N r G' F' (mid N r) ∧ (r=7 → extra N F') := by
  have hr' : 4 ≤ r := by omega
  obtain ⟨a,b,c,d,f⟩ := h
  obtain ⟨_,_,S₁,_,_,o₁⟩ := S.change e hr' a b (by omega) (by omega) (by omega)
    (by unfold base; omega)
  have c' := o₁ c (by unfold corner; omega) (by unfold corner; omega)
  have d' := o₁ d (by unfold corner; omega) (by unfold corner; omega)
  have f' := o₁ f (by unfold corner; omega) (by unfold corner; omega)
  obtain ⟨_,_,S₂,_,g,o₂⟩ := S₁.change e hr' c' d' (by omega) (by omega) (by omega)
    (by unfold swap base row link; omega)
  have f'' := o₂ f' (by unfold corner; omega) (by unfold corner; omega)
  obtain ⟨_,_,S₃,_,_,o₃⟩ := S₂.change e hr' f'' (S₂.ok.rot (S₂.ok.rot g))
    (by omega) (by omega) (by omega) (by unfold swap base row link; omega)
  refine ⟨_,_,S₃,?_⟩
  intro h7
  have e₁ := carry (ex h7) (fun _ _ _ t l => o₁ t (by unfold corner;omega) (by unfold corner;omega))
  have e₂ := carry e₁ (fun _ _ _ t l => o₂ t (by unfold corner;omega) (by unfold corner;omega))
  exact carry e₂ (fun _ _ _ t l => o₃ t (by unfold corner;omega) (by unfold corner;omega))

set_option maxHeartbeats 1800000 in
lemma endSeven (e : N = 12*s) (hs : 4 ≤ s) (S : State N 7 G F (mid N 7)) (ex : extra N F) :
    ∃ G' F', State N 7 G' F' (last N) := by
  obtain ⟨a,b,c,d,f,g,h,k⟩ := ex
  obtain ⟨_,_,S₁,_,_,o₁⟩ := S.change e (by decide) a b (by omega) (by omega) (by omega)
    (by unfold mid swap base row link; omega)
  have c' := o₁ c (by unfold corner;omega) (by unfold corner;omega)
  have d' := o₁ d (by unfold corner;omega) (by unfold corner;omega)
  have f' := o₁ f (by unfold corner;omega) (by unfold corner;omega)
  have g' := o₁ g (by unfold corner;omega) (by unfold corner;omega)
  have h' := o₁ h (by unfold corner;omega) (by unfold corner;omega)
  have k' := o₁ k (by unfold corner;omega) (by unfold corner;omega)
  obtain ⟨_,_,S₂,_,_,o₂⟩ := S₁.change e (by decide) c' d' (by omega) (by omega) (by omega)
    (by unfold mid swap base row link; omega)
  have f'' := o₂ f' (by unfold corner;omega) (by unfold corner;omega)
  have g'' := o₂ g' (by unfold corner;omega) (by unfold corner;omega)
  have h'' := o₂ h' (by unfold corner;omega) (by unfold corner;omega)
  have k'' := o₂ k' (by unfold corner;omega) (by unfold corner;omega)
  obtain ⟨_,_,S₃,_,_,o₃⟩ := S₂.change e (by decide) f'' g'' (by omega) (by omega) (by omega)
    (by unfold mid swap base row link; omega)
  have h₃ := o₃ h'' (by unfold corner;omega) (by unfold corner;omega)
  have k₃ := o₃ k'' (by unfold corner;omega) (by unfold corner;omega)
  obtain ⟨_,_,S₄,_,_,_⟩ := S₃.change e (by decide) h₃ k₃ (by omega) (by omega) (by omega)
    (by unfold mid swap base row link; omega)
  exact ⟨_,_,S₄⟩


lemma close {B : Edges} (S : State N r G F B) (e : N = 12*s) (hr : 4 ≤ r)
    (q rev : ℕ → ℕ) (L : List ℕ) (len : L.length ≤ 5)
    (valid : ∀ i, i < N+r → q i < N+r ∧ rev (q i) = i)
    (adj : ∀ i j, i < N+r → j < N+r → i ≠ j → B i j → rev j ≤ rev i + 1)
    (bord : ∀ i, i+1 < N+r → ¬B (q i) (q (i+1)) → i ∈ L) :
    CoversPath (N+r) := by
  let f := pt N ∘ q
  have inj : Set.InjOn q (Set.Iio (N+r)) := by
    intro i hi j hj t
    rw [←(valid i hi).2,←(valid j hj).2,t]
  refine ⟨G,F,f,L.map (fun i => (f i,f (i+1))),S.ok,S.model.bd,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact plt e hr (valid i hi).1
  · exact (pinj e).comp_injOn inj
  · simpa only [List.length_map] using len
  · intro i j hi hj h
    have neq : q i ≠ q j := fun z => (show i ≠ j by omega) (inj hi hj z)
    by_contra no
    have b := (S.model.gap _ _ (valid i hi).1 (valid j hj).1 neq).mp no
    have t := adj _ _ (valid i hi).1 (valid j hj).1 neq b
    rw [(valid j hj).2,(valid i hi).2] at t
    omega
  · intro i hi gi
    have lt : i < N+r := by omega
    have neq : q i ≠ q (i+1) := fun z => (show i ≠ i+1 by omega) (inj lt hi z)
    have no : ¬B (q i) (q (i+1)) := fun b =>
      (S.model.gap _ _ (valid i lt).1 (valid _ hi).1 neq).mpr b gi
    exact ⟨(f i,f (i+1)),List.mem_map.mpr ⟨i,bord i hi no,rfl⟩,.inl ⟨rfl,rfl⟩⟩

def q6 (N i : ℕ) :=
  if i+4 ≤ N then i else if i+2 ≤ N then i+4 else if i ≤ N+1 then 2*N+4-i else i-5

def rev6 (N i : ℕ) :=
  if i+4 ≤ N then i else if i ≤ N then i+5 else if i ≤ N+2 then i-4 else 2*N+4-i

def q7 (N i : ℕ) :=
  if i < 4 then N+i-3 else if i < 6 then 6-i else if i < N then i-3 else
  if i < N+2 then i+1 else if i < N+4 then 2*N+8-i else if i < N+6 then i-1 else 0

def rev7 (N i : ℕ) :=
  if i = 0 then N+6 else if i < 3 then 6-i else if i+4 ≤ N then i+3 else
  if i ≤ N then i+3-N else if i ≤ N+2 then i-1 else if i ≤ N+4 then i+1 else 2*N+8-i

lemma done4 (e : N = 12*s) (hs : 4 ≤ s) (S : State N 4 G F (base N 4)) : CoversPath (N+4) := by
  refine close S e (by decide) id id [0,N,N+1] (by simp) (fun i h => ⟨h,rfl⟩) ?_ ?_
  · intro i j hi hj ne g
    unfold base row link at g; simp only [id]; omega
  · intro i hi no
    unfold base row link at no
    simp only [id] at no
    simp only [List.mem_cons,List.not_mem_nil,or_false]; grind only


set_option maxHeartbeats 2000000 in
lemma done6 (e : N = 12*s) (hs : 4 ≤ s) (S : State N 6 G F (mid N 6)) : CoversPath (N+6) := by
  refine close S e (by decide) (q6 N) (rev6 N) [0,N+1] (by simp) ?_ ?_ ?_
  · intro i hi
    unfold q6; split_ifs <;> unfold rev6 <;> split_ifs <;> omega
  · intro i j hi hj ne g
    unfold mid swap base row link at g
    unfold rev6; grind only
  · intro i hi no
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold mid swap base row link q6 at no
    split_ifs at no <;> grind (splits := 24) only

set_option maxHeartbeats 5000000 in
lemma done7 (e : N = 12*s) (hs : 4 ≤ s) (S : State N 7 G F (last N)) : CoversPath (N+7) := by
  refine close S e (by decide) (q7 N) (rev7 N) [] (by decide) ?_ ?_ ?_
  · intro i hi
    unfold q7; split_ifs <;> unfold rev7 <;> split_ifs <;> grind only
  · intro i j hi hj ne g
    unfold last mid swap base row link at g
    unfold rev7; grind (splits := 28) only
  · intro i hi no
    exfalso
    unfold last mid swap base row link q7 at no
    split_ifs at no <;> grind (splits := 24) only

end Belt
open Belt

theorem finish4 {s : ℕ} (hs : 4 ≤ s) (h : Start 4 s (12*s+3) 0 0 3) : CoversPath (12*s+4) := by
  obtain ⟨_,H,T⟩ := h
  obtain ⟨_,_,S,_⟩ := beginFan rfl hs (r:=4) (by decide) H T
  exact done4 rfl hs S

theorem finish6 {s : ℕ} (hs : 4 ≤ s) (h : Start 6 s (12*s+3) 2 0 3) : CoversPath (12*s+6) := by
  obtain ⟨_,H,T⟩ := h
  obtain ⟨_,_,S,u,k⟩ := beginFan rfl hs (r:=6) (by decide) H T
  obtain ⟨_,_,S',_⟩ := middle rfl hs (by decide) S (u (by decide)) k
  exact done6 rfl hs S'

theorem finish7 {s : ℕ} (hs : 4 ≤ s) (h : Start 7 s (12*s+3) 3 0 3) : CoversPath (12*s+7) := by
  obtain ⟨F,H,T⟩ := h
  obtain ⟨_,_,S,u,k⟩ := beginFan rfl hs (r:=7) (by decide) H T
  obtain ⟨_,_,S',k'⟩ := middle rfl hs (by decide) S (u (by decide)) k
  obtain ⟨_,_,S''⟩ := endSeven rfl hs S' (k' rfl)
  exact done7 rfl hs S''

end PathMap
end

section

namespace PathMap
namespace Relabel

variable {m y d q q' mode : ℕ} [NeZero m] {g u t : ZMod m} {i j : ℕ}

def f (g t : ZMod m) (i : ℕ) := if i < m then (g*i+t).val else i

lemma val_lt (x : ZMod m) : x.val < m := ZMod.val_lt x
lemma less : f g t i < m ↔ i < m := by
  unfold f; split
  · exact iff_of_true (val_lt _) (by assumption)
  rfl

lemma num (hi : i < m) : (f g t i : ZMod m) = g*i+t := by
  simp [f,hi]

omit [NeZero m] in
lemma uniq (hi : i < m) (hj : j < m) (h : (i : ZMod m) = j) : i = j := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

lemma bij (unit : u*g=1) : Function.Bijective (f g t) := by
  have left {x y z : ZMod m} (h : x*y=1) (i : ℕ) :
      f x (-(x*z)) (f y z i) = i := by
    by_cases hi : i < m
    · apply uniq (less.mpr (less.mpr hi)) hi
      rw [num (less.mpr hi),num hi,mul_add,← mul_assoc,h]
      ring
    simp [f,hi]
  refine ⟨Function.LeftInverse.injective (g:=f u (-(u*t))) (left unit),
    fun i => ⟨f u (-(u*t)) i,?_⟩⟩
  have a := left (x:=g) (y:=u) (z:=-(u*t)) (by rw [mul_comm,unit]) i
  rwa [show -(g * -(u*t)) = t by rw [mul_neg,neg_neg,←mul_assoc,mul_comm g,unit,one_mul]] at a

omit [NeZero m] in
lemma stepcast (hi : i < m) (hj : j < m) :
    (stepAt m i j : ZMod m) = j-i := by
  unfold stepAt
  rw [if_neg (by omega)]
  split
  · rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,zero_add]
  rw [Nat.cast_sub (by omega)]

omit [NeZero m] in
lemma stepless (hi : i < m) (hj : j < m) : stepAt m i j < m := by
  unfold stepAt; split_ifs <;> omega

lemma move (hi : i < m) (j : ℕ) :
    stepAt m (f g t i) (f g t j) = f g 0 (stepAt m i j) := by
  by_cases hj : j < m
  · apply uniq (stepless (less.mpr hi) (less.mpr hj)) (less.mpr (stepless hi hj))
    rw [stepcast (less.mpr hi) (less.mpr hj),num hi,num hj,
      num (stepless hi hj),stepcast hi hj]
    ring
  have fj : f g t j = j := if_neg hj
  rw [fj]
  simp [stepAt, f, hj, Nat.le_of_not_lt hj]

lemma gap (unit : u*g=1) (hq : q < m) (hq' : q' < m) (pq : g*q = -(q' : ZMod m))
    (hi : i < m) (hj : j < m) :
    stepAt m (f g t i) (f g t j) = q' ↔ stepAt m j i = q := by
  have e : (stepAt m (f g t i) (f g t j) : ZMod m) = -(g * stepAt m j i) := by
    rw [stepcast (less.mpr hi) (less.mpr hj),num hi,num hj,stepcast hj hi]
    ring
  constructor
  · intro h
    rw [h] at e
    have l : g * stepAt m j i = g*q := by rw [pq,e,neg_neg]
    apply uniq (stepless hj hi) hq
    have := congrArg (u * ·) l
    rwa [←mul_assoc,←mul_assoc,unit,one_mul,one_mul] at this
  intro h
  apply uniq (stepless (less.mpr hi) (less.mpr hj)) hq'
  rw [e,h,pq,neg_neg]

lemma changeCore (unit : u*g=1) (hq : q < m) (hq' : q' < m) (pq : g*q = -(q' : ZMod m))
    (i j : ℕ) : core m y q' (f g t i) (f g t j) ↔ core m y q i j := by
  have lim (k) : f g t k < m+y ↔ k < m+y := by
    by_cases k' : k < m
    · have a : f g t k < m := less.mpr k'
      omega
    rw [show f g t k = k from if_neg k']
  have inj := (bij (t:=t) unit).1
  simp only [core,less,← not_lt,lim,ne_eq,inj.eq_iff]
  by_cases hi : i < m
  · by_cases hj : j < m
    · rw [gap unit hq hq' pq hi hj,gap unit hq hq' pq hj hi]
      tauto
    simp [hj]
  simp [hi]


lemma relay {G K : Edges} {F : Cells} (H : MapOK G F) {p : ℕ → ℕ}
    (hp : Function.Bijective p) (E : ∀ i j, K (p i) (p j) ↔ G i j) :
    ∃ V, MapOK K V ∧ ∀ i j k, F i j k → V (p i) (p j) (p k) := by
  let e := Equiv.ofBijective p hp
  let V : Cells := fun i j k => F (e.symm i) (e.symm j) (e.symm k)
  have act (x y) : K x y ↔ G (e.symm x) (e.symm y) := by
    have a := E (e.symm x) (e.symm y)
    change K (e _) (e _) ↔ _ at a
    simpa using a
  refine ⟨V,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x y h
    exact (act y x).mpr (H.rev ((act x y).mp h))
  · intro x h
    exact H.ir _ ((act x x).mp h)
  · intro x y z h
    exact H.rot h
  · intro x y
    rw [act,H.incident]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨e z,by simpa only [V,e.symm_apply_apply] using hz⟩
    rintro ⟨z,hz⟩
    exact ⟨_,hz⟩
  · intro x y z w f g
    exact e.symm.injective (H.uniq f g)
  · intro v P step i j hi hj a
    have st (x y) (h : F x (e.symm v) y) : P (e x) → P (e y) :=
      step _ _ (by simpa only [V,e.symm_apply_apply] using h)
    have b := H.around (e.symm v) (fun x => P (e x)) st _ _
      ((act _ _).mp hi) ((act _ _).mp hj)
    simpa using b (by simpa using a)
  intro i j k h
  change V (e i) (e j) (e k)
  simpa only [V,e.symm_apply_apply] using h

lemma shift {r s : ℕ} (A : Source r s mode m y q d)
    (unit : u*g=1) (hq : q < m) (hq' : q' < m) (pq : g*q = -(q' : ZMod m))
    (im : ∀ x a, Image mode m x a → f g 0 x = a)
    (row : ∀ i, i < m → (if mode=1 then (f g t i % d + 2)%3 else f g t i % d) = i % d) :
    Start r s m y q' d := by
  obtain ⟨R,h,w⟩ := A
  have b := bij (t:=t) unit
  obtain ⟨V,v,ok⟩ := relay h.surface b (changeCore unit hq hq' pq)
  refine ⟨V,v,?_⟩
  intro a i c hi mem
  obtain ⟨x,rfl⟩ := b.2 a
  obtain ⟨k,rfl⟩ := b.2 i
  obtain ⟨z,rfl⟩ := b.2 c
  obtain ⟨x',z',r,u',v'⟩ := w _ _ _ mem
  have hk := less.mp hi
  rw [row _ hk] at r
  have inj := (bij (t:=0) unit).1
  have xeq := inj ((im _ _ u').trans (move hk x))
  have zeq := inj ((im _ _ v').trans (move hk z))
  apply ok
  rw [triRows,if_pos hk,←xeq,←zeq]
  exact r

lemma image4 (h1 : mode ≠ 0) (h2 : mode ≠ 2) (x a : ℕ) (h : Image mode m x a) :
    f (4 : ZMod m) 0 x = a := by
  by_cases hx : x < m
  · simp [Image,h1,h2,show ¬m ≤ x by omega] at h
    obtain ⟨ha,k,hk⟩ := h
    apply uniq (less.mpr hx) ha
    rw [num hx]
    have u := congrArg (fun i : ℕ => (i : ZMod m)) hk
    simpa using u
  rw [show f (4 : ZMod m) 0 x = x from if_neg hx]
  simpa [Image,Nat.le_of_not_lt hx] using h

omit [NeZero m] in
lemma row4 (dv : 3 ∣ m) (t : ℕ) (hi : i < m) :
    f (4 : ZMod m) t i % 3 = (4*i+t)%3 := by
  unfold f; rw [if_pos hi]
  have a : (4 : ZMod m)*i+t = ((4*i+t : ℕ) : ZMod m) := by simp
  rw [a,ZMod.val_natCast,Nat.mod_mod_of_dvd _ dv]

end Relabel
open Relabel


theorem jointStart {r s y : ℕ} (h : Source r s 1 (12*s+3) y 0 3) :
    Start r s (12*s+3) y 0 3 := by
  have e := ZMod.natCast_self (12*s+3)
  push_cast at e
  refine shift (g:=4) (u:=3*(s : ZMod (12*s+3))+1) (t:=1) h ?_ (by omega) (by omega)
    (by simp) (image4 (by decide) (by decide)) ?_
  · linear_combination e
  intro i hi
  have a := row4 (by omega : 3 ∣ 12*s+3) 1 hi
  rw [Nat.cast_one] at a
  rw [a,if_pos rfl]
  omega

theorem eightStart {s : ℕ} (h : Source 8 s 2 (12*s+7) 0 0 1) :
    Start 8 s (12*s+7) 0 0 1 := by
  have e := ZMod.natCast_self (12*s+7)
  push_cast at e
  refine shift (g:=-6) (u:=2*(s : ZMod (12*s+7))+1) (t:=0) h ?_ (by omega) (by omega)
    (by simp) ?_ (by intro i hi; simp; omega)
  · linear_combination -e
  intro x a z
  by_cases hx : x < 12*s+7
  · simp [Image,show ¬12*s+7 ≤ x by omega] at z
    obtain ⟨ha,k,hk⟩ := z
    apply uniq (less.mpr hx) ha
    rw [num hx]
    have y := congrArg (fun i : ℕ => (i : ZMod (12*s+7))) hk
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at y
    linear_combination -y - (k : ZMod (12*s+7)) * e
  rw [show f (-6 : ZMod (12*s+7)) 0 x = x from if_neg hx]
  simpa [Image,Nat.le_of_not_lt hx] using z

theorem elevenStart {s : ℕ} (h : Source 11 s 3 (12*s+9) 2 (3*s+2) 3) :
    Start 11 s (12*s+9) 2 1 3 := by
  have e := ZMod.natCast_self (12*s+9)
  push_cast at e
  refine shift (g:=4) (u:=9*(s : ZMod (12*s+9))+7) (t:=0) h ?_ (by omega) (by omega)
    ?_ (image4 (by decide) (by decide)) ?_
  · linear_combination 3*e
  · push_cast
    linear_combination e
  intro i hi
  have a := row4 (by omega : 3 ∣ 12*s+9) 0 hi
  rw [Nat.cast_zero] at a
  rw [a,if_neg (by decide)]
  omega

end PathMap
end

section
namespace PathMap.Test
def b1_3 := sheet ⟨36,0,3,8,16⟩ ⟨84,8,11,16,40⟩ 0 0 4 0 35 [0x5081c2c406a0eb85683e80b80c507243840780cd08501a00190d901480782390d1011019017a0f2841821822608b04c004c1260a385141c60a304a83cc10408,0x202d82440590d608d019019a105084004c13608e08a83ee16203486c002404a0eb85683ca10608100e83921c203a03603101760a385141c609305283cc10408,0x5081c2c406a0eb85683e80d80cd08400321b202900f04721a202203203141c90e101d017017a0f2841821822608b04c004c1260a385141c60a304a83cc10408,0x202e03080c80bb04a83ae15a0f284182040590d608e841421001304d823822a0fb85880d21b000901080741c90e101d01b01960a385141c609305283cc10408]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_3c : b1_3.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b1_3f (t : ℕ) : b1_3.Fits ⟨36+48*t,0+8*t,3+8*t,8+8*t,16+24*t⟩ t := by
  unfold b1_3
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 36+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_3s (t : ℕ) : Source 1 (3+4*t) 0 (12*(3+4*t)) 0 0 4 := by
  have c := b1_3f t
  have a : demand b1_3 0 (expected 1 3 4) := by decide +kernel
  have e : project t (expected 1 3 4) = needs 1 (3+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b1_3.inp.y → winds (b1_3.rel ⟨36+48*t,0+8*t,3+8*t,8+8*t,16+24*t⟩ t) (36+48*t) 4 (36+48*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b1_3c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b1_4 := sheet ⟨48,2,5,10,22⟩ ⟨96,10,13,18,46⟩ 0 0 4 0 35 [0x50a9c3a408a13b87285280f810509a44a409810d0ad022001912101c80b82f911901902101fa14285582d82e60bb064004c1860d386d42660c306a850c1640a,0x203d83142770e50a142ac16203c88f05e810810d0aa85600260cb05f05d42970e9022448001203101684d225204a04604101f60d386d42660d3062850c1640a,0x50a9c3a408a13b872852811810d0ac003224203901705f2232032042041426912902501f01fa14285582d82e60bb064004c1860d386d42660c306a850c1640a,0x203e04081080fb06080f223c17d0aa85600260cb05f05d42970e9022448001203509dc3942850ab05880b426912902502302160d386d42660d3062850c1640a]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_4c : b1_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b1_4f (t : ℕ) : b1_4.Fits ⟨48+48*t,2+8*t,5+8*t,10+8*t,22+24*t⟩ t := by
  unfold b1_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 48+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_4s (t : ℕ) : Source 1 (4+4*t) 0 (12*(4+4*t)) 0 0 4 := by
  have c := b1_4f t
  have a : demand b1_4 0 (expected 1 4 4) := by decide +kernel
  have e : project t (expected 1 4 4) = needs 1 (4+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b1_4.inp.y → winds (b1_4.rel ⟨48+48*t,2+8*t,5+8*t,10+8*t,22+24*t⟩ t) (48+48*t) 4 (48+48*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b1_4c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b1_5 := sheet ⟨60,4,7,12,28⟩ ⟨108,12,15,20,52⟩ 0 0 4 0 35 [0x50d1c4840aa18b88e86681381450c245c40b814d0d502a001916902480f83b9161021029027a19286983983a60eb07c004c1e6103889430610307a864c1c40c,0x204d83c40991660ed029029a1a50d4004c1f60ee0ea866e2420548b4002408a18b88e864a1a60e101e86122e205a056051027610388943060f3082864c1c40c,0x50d1c4840aa18b88e866815814d0d400322d204901f07722c2042052051430917102d027027a19286983983a60eb07c004c1e6103889430610307a864c1c40c,0x204e050814813b07a862e23a19286983840991660ee869435001307d83b83aa19b89081522d000902080f430917102d02b029610388943060f3082864c1c40c]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_5c : b1_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b1_5f (t : ℕ) : b1_5.Fits ⟨60+48*t,4+8*t,7+8*t,12+8*t,28+24*t⟩ t := by
  unfold b1_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 60+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_5s (t : ℕ) : Source 1 (5+4*t) 0 (12*(5+4*t)) 0 0 4 := by
  have c := b1_5f t
  have a : demand b1_5 0 (expected 1 5 4) := by decide +kernel
  have e : project t (expected 1 5 4) = needs 1 (5+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b1_5.inp.y → winds (b1_5.rel ⟨60+48*t,4+8*t,7+8*t,12+8*t,28+24*t⟩ t) (60+48*t) 4 (60+48*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b1_5c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b1_6 := sheet ⟨72,6,9,14,34⟩ ⟨120,14,17,22,58⟩ 0 0 4 0 35 [0x50f9c5640ca1db8aa87a81781850ea46e40d818d0fd03200191b102c81384791a902903102fa1e287d845846611b094004c2461338a543a612309a878c2240e,0x205d84943b71550f143ec22205c8d708e818818d0fa87e002612b08f08d43d715903246c0012051026875237206a06606102f61338a543a6133092878c2240e,0x50f9c5640ca1db8aa87a819818d0fc003236205902708f235205206206143a91b903502f02fa1e287d845846611b094004c2461338a543a612309a878c2240e,0x205e060818817b090817235c23d0fa87e002612b08f08d43d715903246c00120550edc5543c50fb08881343a91b903503303161338a543a6133092878c2240e]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_6c : b1_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b1_6f (t : ℕ) : b1_6.Fits ⟨72+48*t,6+8*t,9+8*t,14+8*t,34+24*t⟩ t := by
  unfold b1_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 72+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b1_6s (t : ℕ) : Source 1 (6+4*t) 0 (12*(6+4*t)) 0 0 4 := by
  have c := b1_6f t
  have a : demand b1_6 0 (expected 1 6 4) := by decide +kernel
  have e : project t (expected 1 6 4) = needs 1 (6+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b1_6.inp.y → winds (b1_6.rel ⟨72+48*t,6+8*t,9+8*t,14+8*t,34+24*t⟩ t) (72+48*t) 4 (72+48*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b1_6c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b2_4 := sheet ⟨48,0,4,9,23⟩ ⟨96,8,12,17,47⟩ 2 2 4 2 47 [0x203604081080eb06080ae1a20350a2853022a15285244c001204203880f01fc18a047060813810a03f05f225306000d024e1c50b386c809427913c891832e1950ad0ae04742c50bb05cc1660a80f60b4c12409,0x203481142a50a489800281270e2859c36404a13c89e448c1970ca856856813811d0b142ec17305982a03c80f81150a080ae1a2032039022c18a14901f05f225306000e04383080fe0c603b02040860b4c12409,0x203706080f409387142ce1b202509e44f22460cb86542b42b811d0b142ec17305982a03d021408408102382f9129830006813c18c07583040570d101a85142981150a9429226000902101c40780fe0b4c12409,0x203481142a50a48980028108104085024e1c50b386c809427913c891832e1950ad0ad027831408b062852407c17c894c1800381150a080ae1a203203a03b830811d0b142ec17305982a03d01f407e0b4c12409]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_4c : b2_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b2_4f (t : ℕ) : b2_4.Fits ⟨48+48*t,0+8*t,4+8*t,9+8*t,23+24*t⟩ t := by
  unfold b2_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 48+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_4t0 : touring b2_4 0 [(0,17,16),(1,33,32),(2,13,16),(3,29,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_4t1 : touring b2_4 1 [(0,31,32),(3,19,16),(2,19,16),(1,31,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_4s (t : ℕ) : Source 2 (4+4*t) 0 (12*(4+4*t)) 2 2 4 := by
  have c := b2_4f t
  have a : demand b2_4 0 (expected 2 4 4) := by decide +kernel
  have e : project t (expected 2 4 4) = needs 2 (4+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b2_4.inp.y → winds (b2_4.rel ⟨48+48*t,0+8*t,4+8*t,9+8*t,23+24*t⟩ t) (48+48*t) 4 (48+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b2_4t0
    · exact wind c b2_4t1
  have y := supply c b2_4c w a e
  change Source _ _ _ _ 2 (atN t (lin 2 2)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b2_5 := sheet ⟨60,2,6,11,29⟩ ⟨108,10,14,19,53⟩ 2 2 4 2 47 [0x2046050814812b07880ee2120450ca86702aa1a286645e0012052048813027c1ea057078817814a04f07722e307800d02ce2350db88880d43191848b583ee2050d50d605743650e3074c1c60d81360e4c1840b,0x204481543450cc8bc002816711a86dc44406a18c8c245ac1f710286a86a817815d0d9438c1d307183604c81381550c880ee21204204902ac1ea19902707722e307800e05383c813e0f604b02840a60e4c1840b,0x204707881340b388d436e2220350c646122d60fb881435435815d0d9438c1d307183604d02940a40a102b83b917183c006817c1ec09583c407710902286543381550d143322f0009029024409813e0e4c1840b,0x204481543450cc8bc00281481440a502ce2350db88880d43191848b583ee2050d50d502f83d40ab07a866409c1dc8b8c1e00381550c880ee21204204a04b83c815d0d9438c1d307183604d027409e0e4c1840b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_5c : b2_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b2_5f (t : ℕ) : b2_5.Fits ⟨60+48*t,2+8*t,6+8*t,11+8*t,29+24*t⟩ t := by
  unfold b2_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 60+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_5t0 : touring b2_5 0 [(0,21,16),(1,41,32),(2,17,16),(3,37,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_5t1 : touring b2_5 1 [(0,39,32),(3,23,16),(2,23,16),(1,39,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_5s (t : ℕ) : Source 2 (5+4*t) 0 (12*(5+4*t)) 2 2 4 := by
  have c := b2_5f t
  have a : demand b2_5 0 (expected 2 5 4) := by decide +kernel
  have e : project t (expected 2 5 4) = needs 2 (5+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b2_5.inp.y → winds (b2_5.rel ⟨60+48*t,2+8*t,6+8*t,11+8*t,29+24*t⟩ t) (60+48*t) 4 (60+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b2_5t0
    · exact wind c b2_5t1
  have y := supply c b2_5c w a e
  change Source _ _ _ _ 2 (atN t (lin 2 2)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b2_6 := sheet ⟨72,4,8,13,35⟩ ⟨120,12,16,21,59⟩ 2 2 4 2 47 [0x2056060818816b090812e2820550f287b032a1f287a470001206205881702fc24a06709081b818a05f08f237309000d034e2a51038a481143b91cc8d984ae2750fd0fe067440510b08cc226108176114c1e40d,0x205481943e50f48e000281a7152881c52408a1dc8e646cc25713a87e87e81b819d101442c23308984205c81781950f0812e282052059032c24a1e902f08f237309000e063848817e12605b03040c6114c1e40d,0x205709081740d38a9440e2920450ee473236612b89d43f43f819d101442c23308984205d03140c40c103384791b984800681bc24c0b5848409714102a87943d81950f943d238000903102c40b817e114c1e40d,0x205481943e50f48e000281881840c5034e2a51038a481143b91cc8d984ae2750fd0fd03784940cb09287a40bc23c8dcc2400381950f0812e28205205a05b848819d101442c23308984205d02f40be114c1e40d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_6c : b2_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b2_6f (t : ℕ) : b2_6.Fits ⟨72+48*t,4+8*t,8+8*t,13+8*t,35+24*t⟩ t := by
  unfold b2_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 72+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_6t0 : touring b2_6 0 [(0,25,16),(1,49,32),(2,21,16),(3,45,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_6t1 : touring b2_6 1 [(0,47,32),(3,27,16),(2,27,16),(1,47,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_6s (t : ℕ) : Source 2 (6+4*t) 0 (12*(6+4*t)) 2 2 4 := by
  have c := b2_6f t
  have a : demand b2_6 0 (expected 2 6 4) := by decide +kernel
  have e : project t (expected 2 6 4) = needs 2 (6+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b2_6.inp.y → winds (b2_6.rel ⟨72+48*t,4+8*t,8+8*t,13+8*t,35+24*t⟩ t) (72+48*t) 4 (72+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b2_6t0
    · exact wind c b2_6t1
  have y := supply c b2_6c w a e
  change Source _ _ _ _ 2 (atN t (lin 2 2)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b2_7 := sheet ⟨84,6,10,15,41⟩ ⟨132,14,18,23,65⟩ 2 2 4 2 47 [0x206607081c81ab0a8816e2f206511a88f03aa24288e482001207206881b037c2aa0770a881f81ca06f0a724030a800d03ce31512b8c081544592148fd856e2e512512607744a51330a4c2861381b6144c2440f,0x206481d448511c90400281e718a895c6040aa22c90a47ec2b717289289281f81dd12944cc2930a184e06c81b81d5118816e2f206206903ac2aa2390370a724030a800e07385481be15606b03840e6144c2440f,0x20670a881b40f38c544ae30205511648523f615b8b944944981dd12944cc2930a184e06d03940e40e103b853920185400681fc2ac0d585440b717903288d44781d5121447241000903903440d81be144c2440f,0x206481d448511c90400281c81c40e503ce31512b8c081544592148fd856e2e512512503f85540eb0aa88e40dc29c900c2a00381d5118816e2f206206a06b85481dd12944cc2930a184e06d03740de144c2440f]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_7c : b2_7.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b2_7f (t : ℕ) : b2_7.Fits ⟨84+48*t,6+8*t,10+8*t,15+8*t,41+24*t⟩ t := by
  unfold b2_7
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 84+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_7t0 : touring b2_7 0 [(0,29,16),(1,57,32),(2,25,16),(3,53,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_7t1 : touring b2_7 1 [(0,55,32),(3,31,16),(2,31,16),(1,55,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b2_7s (t : ℕ) : Source 2 (7+4*t) 0 (12*(7+4*t)) 2 2 4 := by
  have c := b2_7f t
  have a : demand b2_7 0 (expected 2 7 4) := by decide +kernel
  have e : project t (expected 2 7 4) = needs 2 (7+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b2_7.inp.y → winds (b2_7.rel ⟨84+48*t,6+8*t,10+8*t,15+8*t,41+24*t⟩ t) (84+48*t) 4 (84+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b2_7t0
    · exact wind c b2_7t1
  have y := supply c b2_7c w a e
  change Source _ _ _ _ 2 (atN t (lin 2 2)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b3_4 := sheet ⟨48,0,4,9,23⟩ ⟨96,8,12,17,47⟩ 0 0 4 2 49 [0x1429203c07d01b020204203b05f225306000f062002810a03f05c811409c08a854a14913000480ae1a20350a183081080ee0c1024e1c50b386c809427913c891832e1950ad0ae04742c50bb05cc1660a80f60b4c12409,0x80d20450a9429226000e0c705d830409c08d024e1c50b386c80982f9129830007021001407e03b020a13c89e448c1970ca85685742c50bb05cc1660a80f203d022c18a14c08a85040570d101901c40740860b4c12409,0x1429203c07f05d831c17c894c18003409800902280f409387142ce1b202509e44f22460cb86542b42b811d0b142ec17305982a03d830406c076040408407408604542a50a489800240570d101a850c1840860b4c12409,0x80d20450a9429226000a03e03b82e80fc085024e1c50b386c80982f9129830006813810509e44f22460cb86542b42ba16285d82e60b3054079022c18a14c08a85040570d101901c407408408f060002c18e0b4c12409]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_4c : b3_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b3_4f (t : ℕ) : b3_4.Fits ⟨48+48*t,0+8*t,4+8*t,9+8*t,23+24*t⟩ t := by
  unfold b3_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 48+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_4t0 : touring b3_4 0 [(0,29,32),(1,46,48),(3,35,32),(2,30,32)] 1 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_4t1 : touring b3_4 1 [(0,3,0),(3,2,0),(1,1,0),(2,46,48)] 1 1 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_4s (t : ℕ) : Source 3 (4+4*t) 0 (12*(4+4*t)) 2 0 4 := by
  have c := b3_4f t
  have a : demand b3_4 0 (expected 3 4 4) := by decide +kernel
  have e : project t (expected 3 4 4) = needs 3 (4+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b3_4.inp.y → winds (b3_4.rel ⟨48+48*t,0+8*t,4+8*t,9+8*t,23+24*t⟩ t) (48+48*t) 4 (48+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b3_4t0
    · exact wind c b3_4t1
  have y := supply c b3_4c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b3_5 := sheet ⟨60,2,6,11,29⟩ ⟨108,10,14,19,53⟩ 0 0 4 2 49 [0x1433204c09d023028205204b07722e307800f07a002814a04f07481540bc0aa868a19917800480ee2120450c983c814812e0f102ce2350db88880d43191848b583ee2050d50d605743650e3074c1c60d81360e4c1840b,0x81120550d143322f000e0f707583c40bc0ad02ce2350db88880d83b917183c007029001409e04b028a18c8c245ac1f710286a86b43650e3074c1c60d813204d02ac1ea19c0aa864407710902102440940a60e4c1840b,0x1433204c09f07583dc1dc8b8c1e00340b800902a81340b388d436e2220350c646122d60fb881435435815d0d9438c1d307183604d83c408c09605040a40940a605543450cc8bc0024077109022864c1e40a60e4c1840b,0x81120550d143322f000a04e04b83a813c0a502ce2350db88880d83b917183c00681781450c646122d60fb881435435a1b287183a60e306c09902ac1ea19c0aa864407710902102440940a40af078002c1ee0e4c1840b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_5c : b3_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b3_5f (t : ℕ) : b3_5.Fits ⟨60+48*t,2+8*t,6+8*t,11+8*t,29+24*t⟩ t := by
  unfold b3_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 60+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_5t0 : touring b3_5 0 [(0,37,32),(1,58,48),(3,43,32),(2,38,32)] 1 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_5t1 : touring b3_5 1 [(0,3,0),(3,2,0),(1,1,0),(2,58,48)] 1 1 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_5s (t : ℕ) : Source 3 (5+4*t) 0 (12*(5+4*t)) 2 0 4 := by
  have c := b3_5f t
  have a : demand b3_5 0 (expected 3 5 4) := by decide +kernel
  have e : project t (expected 3 5 4) = needs 3 (5+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b3_5.inp.y → winds (b3_5.rel ⟨60+48*t,2+8*t,6+8*t,11+8*t,29+24*t⟩ t) (60+48*t) 4 (60+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b3_5t0
    · exact wind c b3_5t1
  have y := supply c b3_5c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b3_6 := sheet ⟨72,4,8,13,35⟩ ⟨120,12,16,21,59⟩ 0 0 4 2 49 [0x143d205c0bd02b030206205b08f237309000f092002818a05f08c81940dc0ca87ca1e91c0004812e2820550f1848818816e121034e2a51038a481143b91cc8d984ae2750fd0fe067440510b08cc226108176114c1e40d,0x81520650f943d238000e12708d84840dc0cd034e2a51038a481184791b984800703100140be05b030a1dc8e646cc25713a87e87f440510b08cc22610817205d032c24a1ec0ca878409714102902c40b40c6114c1e40d,0x143d205c0bf08d849c23c8dcc2400340d800903281740d38a9440e2920450ee473236612b89d43f43f819d101442c23308984205d84840ac0b606040c40b40c606543e50f48e0002409714102a878c2440c6114c1e40d,0x81520650f943d238000a05e05b846817c0c5034e2a51038a481184791b984800681b81850ee473236612b89d43f43fa20288584661130840b9032c24a1ec0ca878409714102902c40b40c40cf090002c24e114c1e40d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_6c : b3_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b3_6f (t : ℕ) : b3_6.Fits ⟨72+48*t,4+8*t,8+8*t,13+8*t,35+24*t⟩ t := by
  unfold b3_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 72+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_6t0 : touring b3_6 0 [(0,45,32),(1,70,48),(3,51,32),(2,46,32)] 1 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_6t1 : touring b3_6 1 [(0,3,0),(3,2,0),(1,1,0),(2,70,48)] 1 1 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_6s (t : ℕ) : Source 3 (6+4*t) 0 (12*(6+4*t)) 2 0 4 := by
  have c := b3_6f t
  have a : demand b3_6 0 (expected 3 6 4) := by decide +kernel
  have e : project t (expected 3 6 4) = needs 3 (6+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b3_6.inp.y → winds (b3_6.rel ⟨72+48*t,4+8*t,8+8*t,13+8*t,35+24*t⟩ t) (72+48*t) 4 (72+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b3_6t0
    · exact wind c b3_6t1
  have y := supply c b3_6c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b3_7 := sheet ⟨84,6,10,15,41⟩ ⟨132,14,18,23,65⟩ 0 0 4 2 49 [0x1447206c0dd033038207206b0a724030a800f0aa00281ca06f0a481d40fc0ea890a239208004816e2f206511985481c81ae15103ce31512b8c081544592148fd856e2e512512607744a51330a4c2861381b6144c2440f,0x8192075121447241000e1570a585440fc0ed03ce31512b8c0815853920185400703900140de06b038a22c90a47ec2b717289289344a51330a4c2861381b206d03ac2aa23c0ea88c40b717903103440d40e6144c2440f,0x1447206c0df0a5855c29c900c2a00340f800903a81b40f38c544ae30205511648523f615b8b944944981dd12944cc2930a184e06d85440cc0d607040e40d40e6075448511c90400240b717903288cc2a40e6144c2440f,0x8192075121447241000a06e06b85281bc0e503ce31512b8c0815853920185400681f81c511648523f615b8b9449449a252899852614309c0d903ac2aa23c0ea88c40b717903103440d40e40ef0a8002c2ae144c2440f]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_7c : b3_7.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b3_7f (t : ℕ) : b3_7.Fits ⟨84+48*t,6+8*t,10+8*t,15+8*t,41+24*t⟩ t := by
  unfold b3_7
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 84+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_7t0 : touring b3_7 0 [(0,53,32),(1,82,48),(3,59,32),(2,54,32)] 1 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_7t1 : touring b3_7 1 [(0,3,0),(3,2,0),(1,1,0),(2,82,48)] 1 1 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b3_7s (t : ℕ) : Source 3 (7+4*t) 0 (12*(7+4*t)) 2 0 4 := by
  have c := b3_7f t
  have a : demand b3_7 0 (expected 3 7 4) := by decide +kernel
  have e : project t (expected 3 7 4) = needs 3 (7+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b3_7.inp.y → winds (b3_7.rel ⟨84+48*t,6+8*t,10+8*t,15+8*t,41+24*t⟩ t) (84+48*t) 4 (84+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b3_7t0
    · exact wind c b3_7t1
  have y := supply c b3_7c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b4_4 := sheet ⟨51,0,8,9,24⟩ ⟨87,6,14,15,42⟩ 0 0 3 0 50 [0x1538da4917c8b645ca9d3ca800c00eaa2002924091c48a9191e4de54daa6d1b6a40092303c91e500020060012a8553c3083cbaa8153f231245923de567963c89e6123048d48cb69d234da62463695b5091b54dc8b0912309,0x1538da448daa6e45922f6d2a464918da6245c8c0f24794000801892048a916c8b953a7950019239234da72468009542a9e1841e5d540a9f918b68db50da9002001d5440059191e4de54daa247bcacf2c7913cc2460912309,0x1538da448daa6e4592303c91e5000248b9172a74f2a003917b694004aa154f0c20f2eaa054fc8c4008da86d32468918919246b69c91c48a916b68db52006248001d5440059191e4de54daa247bcacf2c7913cc2460912309]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_4c : b4_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b4_4f (t : ℕ) : b4_4.Fits ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t := by
  unfold b4_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 51+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_4s (t : ℕ) : Source 4 (4+3*t) 1 (12*(4+3*t)+3) 0 0 3 := by
  have c := b4_4f t
  have a : demand b4_4 1 (expected 4 4 3) := by decide +kernel
  have e : project t (expected 4 4 3) = needs 4 (4+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b4_4.inp.y → winds (b4_4.rel ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t) (51+36*t) 3 (51+36*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b4_4c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b4_5 := sheet ⟨63,2,10,11,30⟩ ⟨99,8,16,17,48⟩ 0 0 3 0 50 [0x1546dad91dc8e6474aa43cd000c00eaa9002924c92248d91f1e61e68db36d636c800923c3cb9e640020060012aa154a30a3ce2a9d54d23d2471249e6a79b3cb1e7523c49048fb6c1240daf247b6b9b6292155148e091830b,0x1546dad490aa8a47123b6d7247c91edaf24748f0f2e799000801892648d91cc8e954879a0019245240db02480009550aa51851e7154eaa691eb6b1b62db2002001d55200591f1e61e68db32493cd4f367963cea47891830b,0x1546dad490aa8a47123c3cb9e6400248e91d2a90f3400391db6b8004aa85528c28f38aa755348f4008db16d7a48091e91f24836c092248d91cb6b1b64006249801d55200591f1e61e68db32493cd4f367963cea47891830b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_5c : b4_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b4_5f (t : ℕ) : b4_5.Fits ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t := by
  unfold b4_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 63+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_5s (t : ℕ) : Source 4 (5+3*t) 1 (12*(5+3*t)+3) 0 0 3 := by
  have c := b4_5f t
  have a : demand b4_5 1 (expected 4 5 3) := by decide +kernel
  have e : project t (expected 4 5 3) = needs 4 (5+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b4_5.inp.y → winds (b4_5.rel ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t) (63+36*t) 3 (63+36*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b4_5c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b4_6 := sheet ⟨75,4,12,13,36⟩ ⟨111,10,18,19,54⟩ 0 0 3 0 50 [0x1554db6923c91648caab3cf800c00eab000292589284909251e75e7cdbc6dab6ec0092483ce1e780020060012abd55830c3d0aab955b2492489255e7e7a03cd9e89248493492b6e524cdb824936ddb74927554c91091e30d,0x1554db6493aaa64892476dba494924db8248c920f3879e000801892c490922c91955679f001925124cdb9249800955eaac1861e8555caad924b6d5b74dbb002001d5600059251e75e7cdbc24abcfcf4079b3d1249091e30d,0x1554db6493aaa64892483ce1e780024919232aacf3e003923b6dc004aaf5560c30f42aae556c924008dba6dc2498924925249b6e4928490922b6d5b7600624b001d5600059251e75e7cdbc24abcfcf4079b3d1249091e30d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_6c : b4_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b4_6f (t : ℕ) : b4_6.Fits ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t := by
  unfold b4_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 75+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b4_6s (t : ℕ) : Source 4 (6+3*t) 1 (12*(6+3*t)+3) 0 0 3 := by
  have c := b4_6f t
  have a : demand b4_6 1 (expected 4 6 3) := by decide +kernel
  have e : project t (expected 4 6 3) = needs 4 (6+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b4_6.inp.y → winds (b4_6.rel ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t) (75+36*t) 3 (75+36*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b4_6c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b5_2 := sheet ⟨28,0,3,6,13⟩ ⟨52,4,7,10,25⟩ 0 0 2 0 27 [0x286060e710204a454a188132869835834c1b0008008c1e70f101942c40840a102a85d024a1648b1838610a19388a45060c206,0x8002c1b60d0810c1c81250b8814814a1850b2458812915388a45040650b1842864a188131839c40a1a60d3079c3c60c206]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b5_2c : b5_2.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b5_2f (t : ℕ) : b5_2.Fits ⟨28+24*t,0+4*t,3+4*t,6+4*t,13+12*t⟩ t := by
  unfold b5_2
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 2 ∣ 28+24*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b5_2s (t : ℕ) : Source 5 (2+2*t) 0 (12*(2+2*t)+4) 0 0 2 := by
  have c := b5_2f t
  have a : demand b5_2 0 (expected 5 2 2) := by decide +kernel
  have e : project t (expected 5 2 2) = needs 5 (2+2*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b5_2.inp.y → winds (b5_2.rel ⟨28+24*t,0+4*t,3+4*t,6+4*t,13+12*t⟩ t) (28+24*t) 2 (28+24*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b5_2c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 2 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b5_3 := sheet ⟨40,2,5,8,19⟩ ⟨64,6,9,12,31⟩ 0 0 2 0 27 [0x2888614717206a478e3091d102944040c40e103a885034a2048f9850616a23288a06ca24613613309c00200230a9c58612208,0x8002c276130818c2881a510881c81ca22510247c81a91e288a06c614717289184cc2a7161029440616a2338c2474612208]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b5_3c : b5_3.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b5_3f (t : ℕ) : b5_3.Fits ⟨40+24*t,2+4*t,5+4*t,8+4*t,19+12*t⟩ t := by
  unfold b5_3
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 2 ∣ 40+24*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b5_3s (t : ℕ) : Source 5 (3+2*t) 0 (12*(3+2*t)+4) 0 0 2 := by
  have c := b5_3f t
  have a : demand b5_3 0 (expected 5 3 2) := by decide +kernel
  have e : project t (expected 5 3 2) = needs 5 (3+2*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b5_3.inp.y → winds (b5_3.rel ⟨40+24*t,2+4*t,5+4*t,8+4*t,19+12*t⟩ t) (40+24*t) 2 (40+24*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b5_3c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 2 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b6_4 := sheet ⟨51,0,8,9,24⟩ ⟨87,6,14,15,42⟩ 0 0 3 2 52 [0x54e3691236a9b91648be46648d48cb69d234da62463695b512340012a8553c3083cbaa8153f231245b68db520049181e48f28001003124091c48a916c8b953a795001801d5440059191e4de54daa247bcacf2c7913cc2460912309,0x54e3691236a9b91648bdb4a919246369a46648a916c8b953a7950019239234da72468009542a9e1841e5d540a9f918b68db520046d448d09172303c91e50002006248001d5440059191e4de54daa247bcacf2c7913cc2460912309,0x54e369245eda50012a8553c3083cbaa8153f23191a122c91ef2b3cb1e44f309186d4369923448c48c9235b4e48e24548b645ca9d3ca800c00eaa2002c8c8f26f2a6d5368db5323300248c0f24794000801892091b54dc8b0912309]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_4c : b6_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b6_4f (t : ℕ) : b6_4.Fits ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t := by
  unfold b6_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 51+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_4t0 : touring b6_4 0 [(0,47,36),(2,41,27),(1,38,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_4t1 : touring b6_4 1 [(0,40,27),(1,40,27),(2,49,36)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_4s (t : ℕ) : Source 6 (4+3*t) 1 (12*(4+3*t)+3) 2 0 3 := by
  have c := b6_4f t
  have a : demand b6_4 1 (expected 6 4 3) := by decide +kernel
  have e : project t (expected 6 4 3) = needs 6 (4+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b6_4.inp.y → winds (b6_4.rel ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t) (51+36*t) 3 (51+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b6_4t0
    · exact wind c b6_4t1
  have y := supply c b6_4c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b6_5 := sheet ⟨63,2,10,11,30⟩ ⟨99,8,16,17,48⟩ 0 0 3 2 52 [0x551b6b5242aa291c48ee47e49048fb6c1240daf247b6b9b632400012aa154a30a3ce2a9d54d23d24736b1b6400491e1e5cf32001003124c92248d91cc8e954879a001801d55200591f1e61e68db32493cd4f367963cea47891830b,0x551b6b5242aa291c48edb5c91f247b6be47e48d91cc8e954879a0019245240db02480009550aa51851e7154eaa691eb6b1b640046d8c90091d23c3cb9e64002006249801d55200591f1e61e68db32493cd4f367963cea47891830b,0x551b6b6476dae0012aa154a30a3ce2a9d54d23d9201238924f353cd9e58f3a91e6d8b6bd24048f48f9241b60491246c8e6474aa43cd000c00eaa9002c8f8f30f346d9b6b1b6523f00248f0f2e799000801892692155148e091830b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_5c : b6_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b6_5f (t : ℕ) : b6_5.Fits ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t := by
  unfold b6_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 63+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_5t0 : touring b6_5 0 [(0,59,36),(2,50,27),(1,47,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_5t1 : touring b6_5 1 [(0,49,27),(1,49,27),(2,61,36)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_5s (t : ℕ) : Source 6 (5+3*t) 1 (12*(5+3*t)+3) 2 0 3 := by
  have c := b6_5f t
  have a : demand b6_5 1 (expected 6 5 3) := by decide +kernel
  have e : project t (expected 6 5 3) = needs 6 (5+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b6_5.inp.y → winds (b6_5.rel ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t) (63+36*t) 3 (63+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b6_5t0
    · exact wind c b6_5t1
  have y := supply c b6_5c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b6_6 := sheet ⟨75,4,12,13,36⟩ ⟨111,10,18,19,54⟩ 0 0 3 2 52 [0x55536d924eaa9922491e496493492b6e524cdb824936ddb7524c0012abd55830c3d0aab955b249248b6d5b760049241e70f3c0010031258928490922c91955679f001801d5600059251e75e7cdbc24abcfcf4079b3d1249091e30d,0x55536d924eaa9922491db6e92524936e2496490922c91955679f001925124cdb9249800955eaac1861e8555caad924b6d5b760046dd49309232483ce1e7800200624b001d5600059251e75e7cdbc24abcfcf4079b3d1249091e30d,0x55536da48edb70012abd55830c3d0aab955b249926124492af3f3d01e6cf449246dd36e124c492492924db72494248491648caab3cf800c00eab0002c928f3af3e6de36d5b7724b0024920f3879e000801892c927554c91091e30d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_6c : b6_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b6_6f (t : ℕ) : b6_6.Fits ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t := by
  unfold b6_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 75+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_6t0 : touring b6_6 0 [(0,71,36),(2,59,27),(1,56,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_6t1 : touring b6_6 1 [(0,58,27),(1,58,27),(2,73,36)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b6_6s (t : ℕ) : Source 6 (6+3*t) 1 (12*(6+3*t)+3) 2 0 3 := by
  have c := b6_6f t
  have a : demand b6_6 1 (expected 6 6 3) := by decide +kernel
  have e : project t (expected 6 6 3) = needs 6 (6+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b6_6.inp.y → winds (b6_6.rel ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t) (75+36*t) 3 (75+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b6_6t0
    · exact wind c b6_6t1
  have y := supply c b6_6c w a e
  change Source _ _ _ _ 2 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b7_4 := sheet ⟨51,0,8,9,24⟩ ⟨87,6,14,15,42⟩ 0 0 3 3 53 [0xa9c6d2246d53722c917c8cc91a9196d3a469b4c48c6d2c8d491d2346d40009542a9e1841e5d540a9f918c8b5b46da900300124607923ca000491722e54e9e54006007551001492048a9191e4de54daa247bcacf2c7913cc2460912309,0xa9c6d2246d53722c9178009542a9e1841e5d540a9f918c8b5b46da86d480180092303c91e5000322e54e9e5400600755100149212352472469b4e48d245c8d1b4a919246369a46648a9191e4de54daa247bcacf2c7913cc2460912309,0xa9c6d2246d53722c9178009542a9e1841e5d540a9f918b69923448c48c9235b4e48e91a369646ada36d436a64660049181e48f28001245c8b953a795001801d544005003124091522d9191e4de54daa247bcacf2c7913cc2460912309]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_4c : b7_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b7_4f (t : ℕ) : b7_4.Fits ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t := by
  unfold b7_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 51+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_4t0 : touring b7_4 0 [(0,47,36),(2,41,27),(1,38,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_4t1 : touring b7_4 1 [(0,14,9),(2,14,9),(1,11,9)] 4 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_4t2 : touring b7_4 2 [(0,37,27),(1,16,9),(2,37,27)] 4 7 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_4s (t : ℕ) : Source 7 (4+3*t) 1 (12*(4+3*t)+3) 3 0 3 := by
  have c := b7_4f t
  have a : demand b7_4 1 (expected 7 4 3) := by decide +kernel
  have e : project t (expected 7 4 3) = needs 7 (4+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b7_4.inp.y → winds (b7_4.rel ⟨51+36*t,0+6*t,8+6*t,9+6*t,24+18*t⟩ t) (51+36*t) 3 (51+36*t+j) := by
    intro j hj
    change j < 3 at hj
    interval_cases j
    · exact wind c b7_4t0
    · exact wind c b7_4t1
    · exact wind c b7_4t2
  have y := supply c b7_4c w a e
  change Source _ _ _ _ 3 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b7_5 := sheet ⟨63,2,10,11,30⟩ ⟨99,8,16,17,48⟩ 0 0 3 3 53 [0xaa36d6a48554523891dc8fc92091f6d82481b5e48f6d749049232406d88009550aa51851e7154eaa691ec8e5b58db200300124787973cc800491d23a5521e68006007554801492648d91f1e61e68db32493cd4f367963cea47891830b,0xaa36d6a48554523891d8009550aa51851e7154eaa691ec8e5b58db16d9001800923c3cb9e6400323a5521e680060075548014927241248a481b604902474901b5c91f247b6be47e48d91f1e61e68db32493cd4f367963cea47891830b,0xaa36d6a48554523891d8009550aa51851e7154eaa691eb6bd24048f48f9241b6049192036ba482dac6d8b6ca47e00491e1e5cf3200124748e954879a001801d552005003124c91b23991f1e61e68db32493cd4f367963cea47891830b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_5c : b7_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b7_5f (t : ℕ) : b7_5.Fits ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t := by
  unfold b7_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 63+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_5t0 : touring b7_5 0 [(0,59,36),(2,50,27),(1,47,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_5t1 : touring b7_5 1 [(0,17,9),(2,17,9),(1,14,9)] 4 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_5t2 : touring b7_5 2 [(0,46,27),(1,19,9),(2,46,27)] 4 7 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_5s (t : ℕ) : Source 7 (5+3*t) 1 (12*(5+3*t)+3) 3 0 3 := by
  have c := b7_5f t
  have a : demand b7_5 1 (expected 7 5 3) := by decide +kernel
  have e : project t (expected 7 5 3) = needs 7 (5+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b7_5.inp.y → winds (b7_5.rel ⟨63+36*t,2+6*t,10+6*t,11+6*t,30+18*t⟩ t) (63+36*t) 3 (63+36*t+j) := by
    intro j hj
    change j < 3 at hj
    interval_cases j
    · exact wind c b7_5t0
    · exact wind c b7_5t1
    · exact wind c b7_5t2
  have y := supply c b7_5c w a e
  change Source _ _ _ _ 3 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b7_6 := sheet ⟨75,4,12,13,36⟩ ⟨111,10,18,19,54⟩ 0 0 3 3 53 [0xaaa6db249d553244923c92c9269256dca499b704926dbc93492924c6dd000955eaac1861e8555caad924c915b6adbb003001249079c3cf00049232465559e7c006007558001492c4909251e75e7cdbc24abcfcf4079b3d1249091e30d,0xaaa6db249d553244923800955eaac1861e8555caad924c915b6adba6dd80180092483ce1e780032465559e7c006007558001492d24d24a2499b72493248c931b6e92524936e24964909251e75e7cdbc24abcfcf4079b3d1249091e30d,0xaaa6db249d553244923800955eaac1861e8555caad924b6e124c492492924db7249492636de49adb56dd36ee4960049241e70f3c001248c91955679f001801d56000500312589212459251e75e7cdbc24abcfcf4079b3d1249091e30d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_6c : b7_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b7_6f (t : ℕ) : b7_6.Fits ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t := by
  unfold b7_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 75+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_6t0 : touring b7_6 0 [(0,71,36),(2,59,27),(1,56,27)] 2 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_6t1 : touring b7_6 1 [(0,20,9),(2,20,9),(1,17,9)] 4 3 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_6t2 : touring b7_6 2 [(0,55,27),(1,22,9),(2,55,27)] 4 7 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b7_6s (t : ℕ) : Source 7 (6+3*t) 1 (12*(6+3*t)+3) 3 0 3 := by
  have c := b7_6f t
  have a : demand b7_6 1 (expected 7 6 3) := by decide +kernel
  have e : project t (expected 7 6 3) = needs 7 (6+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b7_6.inp.y → winds (b7_6.rel ⟨75+36*t,4+6*t,12+6*t,13+6*t,36+18*t⟩ t) (75+36*t) 3 (75+36*t+j) := by
    intro j hj
    change j < 3 at hj
    interval_cases j
    · exact wind c b7_6t0
    · exact wind c b7_6t1
    · exact wind c b7_6t2
  have y := supply c b7_6c w a e
  change Source _ _ _ _ 3 (atN t (lin 0 0)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b8_7 := sheet ⟨91,0,5,21,40⟩ ⟨103,2,7,23,46⟩ 0 0 1 0 90 [0xa9e2a8194086821210532c841865221f1db84484465552a9888865a19821e04286564c410f0ed02182212a88cc887054a2208438cb443f2a615346663b3153931433233021d151898c32e2a81550aac00408590e4662114220000421e54e21d90f8654108001041ccae552088952454a3b50cb930865854710e9960a9010d10e086c65e19621e8a98a96003110044c2203b6152130c32a115]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b8_7c : b8_7.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b8_7f (t : ℕ) : b8_7.Fits ⟨91+12*t,0+2*t,5+2*t,21+2*t,40+6*t⟩ t := by
  unfold b8_7
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 1 ∣ 91+12*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b8_7s (t : ℕ) : Source 8 (7+1*t) 2 (12*(7+1*t)+7) 0 0 1 := by
  have c := b8_7f t
  have a : demand b8_7 2 (expected 8 7 1) := by decide +kernel
  have e : project t (expected 8 7 1) = needs 8 (7+1*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b8_7.inp.y → winds (b8_7.rel ⟨91+12*t,0+2*t,5+2*t,21+2*t,40+6*t⟩ t) (91+12*t) 1 (91+12*t+j) := by
    intro j hj
    change j < 0 at hj
    omega
  have y := supply c b8_7c w a e
  change Source _ _ _ _ 0 (atN t (lin 0 0)) 1 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b10_3 := sheet ⟨44,1,4,9,27⟩ ⟨92,9,12,17,59⟩ 14 30 4 2 37 [0x1222306406c80982ba13d0a182e407509509800501fc16c07705880f406e0aa848e19a11c88182c60a509982e84a00180e101582a810408a851c352212041019c30409,0x1222306406f05742470cd08e440c16305284cc17425408509d82f01c60aa045428e1a910902080ea12a1360a901b82c407e0b603b01f00150a00024052021019c30409,0x1222306406c80982ba13d0a182e407509509800480fc16a03705901f80ee0aa848e19a11c88182c60a509982e84a00180e101582a810408a851c352212041019c30409,0x1222306406f05742470cd08e440c16305284cc17425408509d82f01c60aa045428e1a910902080ea12a1360aa03b82c80fe0b501a80f00150a00024052021019c30409]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_3c : b10_3.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b10_3f (t : ℕ) : b10_3.Fits ⟨44+48*t,1+8*t,4+8*t,9+8*t,27+32*t⟩ t := by
  unfold b10_3
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 44+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_3t0 : touring b10_3 0 [(0,29,32),(1,13,16),(2,13,16),(3,29,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_3t1 : touring b10_3 1 [(0,31,32),(3,31,32),(2,15,16),(1,15,16)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_3s (t : ℕ) : Source 10 (3+4*t) 0 (12*(3+4*t)+8) 2 (4*(3+4*t)+2) 4 := by
  have c := b10_3f t
  have a : demand b10_3 0 (expected 10 3 4) := by decide +kernel
  have e : project t (expected 10 3 4) = needs 10 (3+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b10_3.inp.y → winds (b10_3.rel ⟨44+48*t,1+8*t,4+8*t,9+8*t,27+32*t⟩ t) (44+48*t) 4 (44+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b10_3t0
    · exact wind c b10_3t1
  have y := supply c b10_3c w a e
  change Source _ _ _ _ 2 (atN t (lin 14 30)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b10_4 := sheet ⟨56,3,6,11,35⟩ ⟨104,11,14,19,67⟩ 18 34 4 2 37 [0x122b307c08c80d837a18d0c983a40950bd0c0005027c1cc097070813408e0da85ce20a16c8a583860d50c183a85e001812101d83681440aa865c4322a2051021c3e40b,0x122b307c08f06f42e71050b6452c1c306a860c1d42f40a50c583b02460da055432e219151028812a17a1860d9023838409e0e604b02700150c80024072031021c3e40b,0x122b307c08c80d837a18d0c983a40950bd0c0004813c1ca047071027812e0da85ce20a16c8a583860d50c183a85e001812101d83681440aa865c4322a2051021c3e40b,0x122b307c08f06f42e71050b6452c1c306a860c1d42f40a50c583b02460da055432e219151028812a17a1860da04b838813e0e502281300150c80024072031021c3e40b]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_4c : b10_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b10_4f (t : ℕ) : b10_4.Fits ⟨56+48*t,3+8*t,6+8*t,11+8*t,35+32*t⟩ t := by
  unfold b10_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 56+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_4t0 : touring b10_4 0 [(0,37,32),(1,17,16),(2,17,16),(3,37,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_4t1 : touring b10_4 1 [(0,39,32),(3,39,32),(2,19,16),(1,19,16)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_4s (t : ℕ) : Source 10 (4+4*t) 0 (12*(4+4*t)+8) 2 (4*(4+4*t)+2) 4 := by
  have c := b10_4f t
  have a : demand b10_4 0 (expected 10 4 4) := by decide +kernel
  have e : project t (expected 10 4 4) = needs 10 (4+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b10_4.inp.y → winds (b10_4.rel ⟨56+48*t,3+8*t,6+8*t,11+8*t,35+32*t⟩ t) (56+48*t) 4 (56+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b10_4t0
    · exact wind c b10_4t1
  have y := supply c b10_4c w a e
  change Source _ _ _ _ 2 (atN t (lin 18 34)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b10_5 := sheet ⟨68,5,8,13,43⟩ ⟨116,13,16,21,75⟩ 22 38 4 2 37 [0x123430940ac811843a1dd0f184640b50e50e800502fc22c0b708881740ae10a870e27a1bc8c984461050e9846872001816102584281840ca879c512332061029c4c40d,0x123430940af087438713d0de464c223082874c2343940c50ed84702c610a06543ce289199030816a1ca1d610902b84440be11605b02f00150f00024092041029c4c40d,0x123430940ac811843a1dd0f184640b50e50e8004817c22a05708902f816e10a870e27a1bc8c984461050e9846872001816102584281840ca879c512332061029c4c40d,0x123430940af087438713d0de464c223082874c2343940c50ed84702c610a06543ce289199030816a1ca1d610a05b844817e11502a81700150f00024092041029c4c40d]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_5c : b10_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b10_5f (t : ℕ) : b10_5.Fits ⟨68+48*t,5+8*t,8+8*t,13+8*t,43+32*t⟩ t := by
  unfold b10_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 68+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_5t0 : touring b10_5 0 [(0,45,32),(1,21,16),(2,21,16),(3,45,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_5t1 : touring b10_5 1 [(0,47,32),(3,47,32),(2,23,16),(1,23,16)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_5s (t : ℕ) : Source 10 (5+4*t) 0 (12*(5+4*t)+8) 2 (4*(5+4*t)+2) 4 := by
  have c := b10_5f t
  have a : demand b10_5 0 (expected 10 5 4) := by decide +kernel
  have e : project t (expected 10 5 4) = needs 10 (5+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b10_5.inp.y → winds (b10_5.rel ⟨68+48*t,5+8*t,8+8*t,13+8*t,43+32*t⟩ t) (68+48*t) 4 (68+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b10_5t0
    · exact wind c b10_5t1
  have y := supply c b10_5c w a e
  change Source _ _ _ _ 2 (atN t (lin 22 38)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b10_6 := sheet ⟨80,7,10,15,51⟩ ⟨128,15,18,23,83⟩ 26 42 4 2 37 [0x123d30ac0cc81584fa22d11985240d510d110005037c28c0d70a081b40ce13a884e2ea20c8ed850613511185288600181a102d84e81c40ea88dc5f23c2071031c5a40f,0x123d30ac0cf09f4427175106476c28309a888c2944340e5115853034613a075446e2f91e103881aa21a22613903385040de14606b037001511800240b2051031c5a40f,0x123d30ac0cc81584fa22d11985240d510d11000481bc28a0670a103781ae13a884e2ea20c8ed850613511185288600181a102d84e81c40ea88dc5f23c2071031c5a40f,0x123d30ac0cf09f4427175106476c28309a888c2944340e5115853034613a075446e2f91e103881aa21a22613a06b85081be14503281b001511800240b2051031c5a40f]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_6c : b10_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b10_6f (t : ℕ) : b10_6.Fits ⟨80+48*t,7+8*t,10+8*t,15+8*t,51+32*t⟩ t := by
  unfold b10_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 4 ∣ 80+48*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_6t0 : touring b10_6 0 [(0,53,32),(1,25,16),(2,25,16),(3,53,32)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_6t1 : touring b10_6 1 [(0,55,32),(3,55,32),(2,27,16),(1,27,16)] 1 2 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b10_6s (t : ℕ) : Source 10 (6+4*t) 0 (12*(6+4*t)+8) 2 (4*(6+4*t)+2) 4 := by
  have c := b10_6f t
  have a : demand b10_6 0 (expected 10 6 4) := by decide +kernel
  have e : project t (expected 10 6 4) = needs 10 (6+4*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b10_6.inp.y → winds (b10_6.rel ⟨80+48*t,7+8*t,10+8*t,15+8*t,51+32*t⟩ t) (80+48*t) 4 (80+48*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b10_6t0
    · exact wind c b10_6t1
  have y := supply c b10_6c w a e
  change Source _ _ _ _ 2 (atN t (lin 26 42)) 4 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b11_4 := sheet ⟨57,1,6,12,26⟩ ⟨93,7,12,18,44⟩ 14 23 3 2 50 [0x1e62613612bcb5b50da991b3cc0f2ef2f799800db5891b184185184ef325518c2cc24c2648f12452352376d50c1de5c7985511e6400830a5509e5891e48d248247400523948e48e247400148faa9154030918348d4f2a30c,0x1e62613612bcb5b51237000924523491b184185184ef325518c2cc24c2648f48e247448d6d4c8d9e60797797bccc006dac001247123b23924836a860ef2e3cc2a88f320041852a84f2c48f48faa9154030918348d4f2a30c,0x1e62613612bcb5b5048d24848e246cf303cbbcbde6600300136a860ef2e3cc2a88f320041852a84f2c48f248a469b5323991ba46c610614613bcc954630b309309923c91c6d648e800291d48faa9154030918348d4f2a30c]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_4c : b11_4.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b11_4f (t : ℕ) : b11_4.Fits ⟨57+36*t,1+6*t,6+6*t,12+6*t,26+18*t⟩ t := by
  unfold b11_4
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 57+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_4t0 : touring b11_4 0 [(0,2,0),(2,41,27),(1,29,18)] 4 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_4t1 : touring b11_4 1 [(0,56,36),(2,44,27),(1,56,36)] 4 11 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_4s (t : ℕ) : Source 11 (4+3*t) 3 (12*(4+3*t)+9) 2 (3*(4+3*t)+2) 3 := by
  have c := b11_4f t
  have a : demand b11_4 3 (expected 11 4 3) := by decide +kernel
  have e : project t (expected 11 4 3) = needs 11 (4+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b11_4.inp.y → winds (b11_4.rel ⟨57+36*t,1+6*t,6+6*t,12+6*t,26+18*t⟩ t) (57+36*t) 3 (57+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b11_4t0
    · exact wind c b11_4t1
  have y := supply c b11_4c w a e
  change Source _ _ _ _ 2 (atN t (lin 14 23)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b11_5 := sheet ⟨69,3,8,14,32⟩ ⟨105,9,14,20,50⟩ 17 26 3 2 50 [0x1e76617616bcddb62db29213ce8f38f3979e800db6a921185186185ef3c5550c34c2cc2e49212512412436d98c25e7079d5549e7800830c5541e6c924490249a48c005245491491248c001492aaad54e30b1844904f3430e,0x1e76617616bcddb632430009251240921185186185ef3c5550c34c2cc2e492491248c4906d94909e7479c79cbcf4006db50012489247245249b6cc612f383ceaaa4f3c0041862aa0f36492492aaad54e30b1844904f3430e,0x1e76617616bcddb62490249c912484f3a3ce3ce5e7a00300136cc612f383ceaaa4f3c0041862aa0f3649224a2481b65245921a484614618617bcf155430d30b30b92489226dac918002923492aaad54e30b1844904f3430e]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_5c : b11_5.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b11_5f (t : ℕ) : b11_5.Fits ⟨69+36*t,3+6*t,8+6*t,14+6*t,32+18*t⟩ t := by
  unfold b11_5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 69+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_5t0 : touring b11_5 0 [(0,2,0),(2,50,27),(1,35,18)] 4 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_5t1 : touring b11_5 1 [(0,68,36),(2,53,27),(1,68,36)] 4 11 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_5s (t : ℕ) : Source 11 (5+3*t) 3 (12*(5+3*t)+9) 2 (3*(5+3*t)+2) 3 := by
  have c := b11_5f t
  have a : demand b11_5 3 (expected 11 5 3) := by decide +kernel
  have e : project t (expected 11 5 3) = needs 11 (5+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b11_5.inp.y → winds (b11_5.rel ⟨69+36*t,3+6*t,8+6*t,14+6*t,32+18*t⟩ t) (69+36*t) 3 (69+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b11_5t0
    · exact wind c b11_5t1
  have y := supply c b11_5c w a e
  change Source _ _ _ _ 2 (atN t (lin 17 26)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
def b11_6 := sheet ⟨81,5,10,16,38⟩ ⟨117,11,16,22,56⟩ 20 29 3 2 50 [0x1e8a61b61abd05b74dbb9273d10f42f437a3800db7c927186187186ef465588c3cc34c36495125d24d24f6de0c2de847a25581e8c00830e5579e8092a49324b24a400525149449424a4001495aac955c30d1854934f3e310,0x1e8a61b61abd05b7524f000925d24c927186187186ef465588c3cc34c3649549424a44936ddc939e887a17a1bd1c006dbe00124a125325124b36f0616f423d12ac0f460041872abcf40495495aac955c30d1854934f3e310,0x1e8a61b61abd05b7449324b494249cf443d0bd0de8e00300136f0616f423d12ac0f460041872abcf4049524ba499b77251927a49c61861c61bbd1956230f30d30d92549286df4948002929495aac955c30d1854934f3e310]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_6c : b11_6.test := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem b11_6f (t : ℕ) : b11_6.Fits ⟨81+36*t,5+6*t,10+6*t,16+6*t,38+18*t⟩ t := by
  unfold b11_6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Rail.healthy] <;> omega
  · simp [sheet,board,atN,lin]
  · change 3 ∣ 81+36*t
    omega
  · simp [sheet,board,atN,lin] <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.ends,Rail.U,Rail.V,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,expr,linList,lin,Rail.pieces,Rail.posPieces,revI,atN] <;> omega
  · simp [sheet,board,marks,lin,atN] <;> (try split_ifs) <;> omega
  · simp [sheet,board,marks,lin,atN] <;> omega
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_6t0 : touring b11_6 0 [(0,2,0),(2,59,27),(1,41,18)] 4 5 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_6t1 : touring b11_6 1 [(0,80,36),(2,62,27),(1,80,36)] 4 11 := by decide +kernel
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
theorem b11_6s (t : ℕ) : Source 11 (6+3*t) 3 (12*(6+3*t)+9) 2 (3*(6+3*t)+2) 3 := by
  have c := b11_6f t
  have a : demand b11_6 3 (expected 11 6 3) := by decide +kernel
  have e : project t (expected 11 6 3) = needs 11 (6+3*t) := by
    simp [project,expected,needs,lin,atN]
    <;> omega
  have w : ∀ j, j < b11_6.inp.y → winds (b11_6.rel ⟨81+36*t,5+6*t,10+6*t,16+6*t,38+18*t⟩ t) (81+36*t) 3 (81+36*t+j) := by
    intro j hj
    change j < 2 at hj
    interval_cases j
    · exact wind c b11_6t0
    · exact wind c b11_6t1
  have y := supply c b11_6c w a e
  change Source _ _ _ _ 2 (atN t (lin 20 29)) 3 at y
  convert y using 1 <;> simp [atN,lin] <;> omega
end PathMap.Test
end

namespace PathMap
open Test
theorem cover1 (s : ℕ) (hs : 3 ≤ s) : CoversPath (12*s+1) := by
  apply finish1 hs
  apply sameStart
  let t := (s-3)/4
  have h : s = 3+4*t ∨ s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t := by unfold t; omega
  rcases h with h | h | h | h <;> rw [h]
  · exact b1_3s t
  · exact b1_4s t
  · exact b1_5s t
  · exact b1_6s t
theorem cover2 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+2) := by
  apply finish2 hs
  apply sameStart
  let t := (s-4)/4
  have h : s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t ∨ s = 7+4*t := by unfold t; omega
  rcases h with h | h | h | h <;> rw [h]
  · exact b2_4s t
  · exact b2_5s t
  · exact b2_6s t
  · exact b2_7s t
theorem cover3 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+3) := by
  apply finish3 hs
  apply sameStart
  let t := (s-4)/4
  have h : s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t ∨ s = 7+4*t := by unfold t; omega
  rcases h with h | h | h | h <;> rw [h]
  · exact b3_4s t
  · exact b3_5s t
  · exact b3_6s t
  · exact b3_7s t
theorem cover4 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+4) := by
  apply finish4 hs
  apply jointStart
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h | h | h <;> rw [h]
  · exact b4_4s t
  · exact b4_5s t
  · exact b4_6s t
theorem cover5 (s : ℕ) (hs : 2 ≤ s) : CoversPath (12*s+5) := by
  apply finish5 hs
  apply sameStart
  let t := (s-2)/2
  have h : s = 2+2*t ∨ s = 3+2*t := by unfold t; omega
  rcases h with h | h <;> rw [h]
  · exact b5_2s t
  · exact b5_3s t
theorem cover6 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+6) := by
  apply finish6 hs
  apply jointStart
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h | h | h <;> rw [h]
  · exact b6_4s t
  · exact b6_5s t
  · exact b6_6s t
theorem cover7 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+7) := by
  apply finish7 hs
  apply jointStart
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h | h | h <;> rw [h]
  · exact b7_4s t
  · exact b7_5s t
  · exact b7_6s t
theorem cover8 (s : ℕ) (hs : 7 ≤ s) : CoversPath (12*s+8) := by
  apply finish8 hs
  apply eightStart
  let t := (s-7)/1
  have h : s = 7+1*t := by unfold t; omega
  rw [h]; exact b8_7s t
theorem cover10 (s : ℕ) (hs : 3 ≤ s) : CoversPath (12*s+10) := by
  apply finish10 hs
  apply sameStart
  let t := (s-3)/4
  have h : s = 3+4*t ∨ s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t := by unfold t; omega
  rcases h with h | h | h | h <;> rw [h]
  · exact b10_3s t
  · exact b10_4s t
  · exact b10_5s t
  · exact b10_6s t
theorem cover11 (s : ℕ) (hs : 4 ≤ s) : CoversPath (12*s+11) := by
  apply finish11 hs
  apply elevenStart
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h | h | h <;> rw [h]
  · exact b11_4s t
  · exact b11_5s t
  · exact b11_6s t

end PathMap
open OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1 PathMap
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a393289.main := by
  intro n hn
  have h : H1 := OMA.previous_bound
  split_ifs with he
  · subst n
    rw [h.1]; norm_num
  apply le_antisymm _ (genus_lower_bound n hn)
  by_cases sp : n % 12 = 0 ∨ n % 12 = 9
  · exact h.2 _ hn sp
  obtain ⟨s,r,hr,rfl⟩ : ∃ s r, r < 12 ∧ n = 12*s+r := ⟨n/12,n%12,by omega,by omega⟩
  interval_cases r
  · omega
  · by_cases hs : 3 ≤ s
    · exact cover_upper hn (cover1 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover2 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover3 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover4 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 2 ≤ s
    · exact cover_upper hn (cover5 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover6 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover7 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 7 ≤ s
    · exact cover_upper hn (cover8 s hs)
    · exact small_path _ (by omega)
  · omega
  · by_cases hs : 3 ≤ s
    · exact cover_upper hn (cover10 s hs)
    · exact small_path _ (by omega)
  · by_cases hs : 4 ≤ s
    · exact cover_upper hn (cover11 s hs)
    · exact small_path _ (by omega)
