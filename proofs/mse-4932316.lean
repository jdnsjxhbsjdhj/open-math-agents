import OMAStatements.S_mse_4932316
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Problem: The n-th number open problems
-- Upstream: formal-conjectures statements/mse-4932316.lean:0 (declaration OMA.S_mse_4932316.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/4932316
-- Crux: an integral diagonal can be cropped to its support. Thus taking
-- the first occupied position of a row in the same extremal array
-- recovers the shortest length in a sum-of-like-powers problem.
-- Numerical witnesses: Halcke, Frye, Lander and Parkin (statement references).
-- The prefix excludes two-term sums using Mathlib's proofs of FLT3 and FLT4.
-- The frontier at exponent five separates FLT5 from the open three-term case.

open Finset OMA.S_mse_4932316
namespace BoxRows

variable {p d : ℕ}

theorem memD {x : Fin d → ℕ} {s : Finset (Fin d)} :
    s ∈ diagonals p x ↔ 2 ≤ s.card ∧ ∃ c : ℕ, 0 < c ∧ ∑ i ∈ s, x i ^ p = c ^ p := by
  classical
  simp [diagonals]

theorem greatest (p d : ℕ) : IsGreatest (counts p d) (D p d) := by
  have hn : (counts p d).Nonempty := ⟨_, fun _ => 1, fun _ => Nat.zero_lt_one, rfl⟩
  have hb : BddAbove (counts p d) := by
    refine ⟨Fintype.card (Finset (Fin d)), ?_⟩
    rintro m ⟨x, _, rfl⟩
    exact card_le_univ _
  exact ⟨Nat.sSup_mem hn hb, fun _ hm => le_csSup hb hm⟩

theorem reach (h : PowerSum p d) : 0 < D p d := by
  obtain ⟨hd, x, hx, c, hc, he⟩ := h
  have hfull : univ ∈ diagonals p x :=
    memD.mpr ⟨by simpa using hd, c, hc, he⟩
  exact lt_of_lt_of_le (card_pos.mpr ⟨_, hfull⟩) ((greatest p d).2 ⟨x, hx, rfl⟩)

theorem crop (h : 0 < D p d) : ∃ m ≤ d, PowerSum p m := by
  obtain ⟨x, hx, he⟩ := (greatest p d).1
  obtain ⟨s, hs⟩ := card_pos.mp (he.symm ▸ h : 0 < (diagonals p x).card)
  obtain ⟨hs', c, hc, hsum⟩ := memD.mp hs
  let e := (equivFin s).symm
  refine ⟨s.card, by simpa using card_le_univ s, hs', fun i => x (e i),
    fun i => hx (e i), c, hc, ?_⟩
  exact (Fintype.sum_equiv e (fun i => x (e i) ^ p) (fun j => x j ^ p)
    (fun _ => rfl)).trans ((s.sum_attach (fun j => x j ^ p)).trans hsum)

theorem first (hp : 1 ≤ p) : IsLeast {d | 0 < D p d} (B p) := by
  have hw : PowerSum p (2 ^ p) :=
    ⟨Nat.one_lt_pow (by omega) (by decide), fun _ => 1, fun _ => Nat.zero_lt_one,
      2, by decide, by simp⟩
  exact ⟨Nat.sInf_mem ⟨_, reach hw⟩, fun _ hm => Nat.sInf_le hm⟩

theorem shortest (hp : 1 ≤ p) : IsLeast {d | PowerSum p d} (B p) := by
  have lo : ∀ {d}, PowerSum p d → B p ≤ d := fun h => (first hp).2 (reach h)
  obtain ⟨m, hm, hs⟩ := crop (first hp).1
  exact ⟨(le_antisymm hm (lo hs)) ▸ hs, fun _ h => lo h⟩

def room (d : ℕ) : Finset (Finset (Fin d)) := univ.filter fun s => 2 ≤ s.card

theorem sub (x : Fin d → ℕ) : diagonals p x ⊆ room d :=
  fun _ hs => mem_filter.mpr ⟨mem_univ _, (memD.mp hs).1⟩

theorem cap (d : ℕ) : A d ≤ (room d).card := by
  obtain ⟨x, _, hx⟩ := (greatest 2 d).1
  exact hx.ge.trans (card_le_card (sub (p := 2) x))

theorem c1 : (room 1).card = 0 := by decide
theorem c2 : (room 2).card = 1 := by decide
theorem c3 : (room 3).card = 4 := by decide

theorem pairSq {x : Fin 3 → ℕ} (hx : ∀ i, 0 < x i) {i j : Fin 3} (hne : i ≠ j) :
    {i,j} ∈ diagonals 2 x ↔ IsSquare (x i ^ 2 + x j ^ 2) := by
  rw [memD]
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset (Fin 3)) by simp [hne]),
    card_singleton, sum_insert (show i ∉ ({j} : Finset (Fin 3)) by simp [hne]), sum_singleton]
  constructor
  · rintro ⟨_, c, _, he⟩
    exact ⟨c, by simpa [pow_two] using he⟩
  · rintro ⟨c, he⟩
    refine ⟨by decide, c, ?_, by simpa [pow_two] using he⟩
    have := pow_pos (hx i) 2
    by_contra! h
    rw [show c = 0 by omega, zero_mul] at he
    omega

theorem topSq {x : Fin 3 → ℕ} (hx : ∀ i, 0 < x i) :
    univ ∈ diagonals 2 x ↔ IsSquare (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [memD]
  simp [Fin.sum_univ_succ, ← add_assoc]
  constructor
  · rintro ⟨c, _, he⟩
    exact ⟨c, by simpa [pow_two] using he⟩
  · rintro ⟨c, he⟩
    refine ⟨c, ?_, by simpa [pow_two] using he⟩
    have := pow_pos (hx 0) 2
    by_contra! h
    rw [show c = 0 by omega, zero_mul] at he
    omega

def faces : Finset (Finset (Fin 3)) := {{0,1},{0,2},{1,2}}

theorem faceBound {x : Fin 3 → ℕ} (hx : ∀ i, 0 < x i)
    (h01 : IsSquare (x 0 ^ 2 + x 1 ^ 2)) (h02 : IsSquare (x 0 ^ 2 + x 2 ^ 2))
    (h12 : IsSquare (x 1 ^ 2 + x 2 ^ 2)) :
    faces ⊆ diagonals 2 x := by
  intro s hs
  simp only [faces, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact (pairSq hx (by decide)).mpr h01
  · exact (pairSq hx (by decide)).mpr h02
  · exact (pairSq hx (by decide)).mpr h12

theorem atLeastThree : 3 ≤ A 3 := by
  let x : Fin 3 → ℕ := ![44,117,240]
  have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> decide
  have hf := faceBound hx ⟨125, by decide⟩ ⟨244, by decide⟩ ⟨267, by decide⟩
  exact (show 3 ≤ faces.card by decide).trans
    ((card_le_card hf).trans ((greatest 2 3).2 ⟨x, hx, rfl⟩))

theorem cuboid : A 3 = 4 ↔ PerfectCuboid := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := (greatest 2 3).1
    have han : diagonals 2 x = room 3 :=
      eq_of_subset_of_card_le (sub x) (c3.trans (h.symm.trans he.symm)).le
    refine ⟨x 0, x 1, x 2, hx 0, hx 1, hx 2, ?_, ?_, ?_, ?_⟩
    · exact (pairSq hx (by decide)).mp (by rw [han]; decide)
    · exact (pairSq hx (by decide)).mp (by rw [han]; decide)
    · exact (pairSq hx (by decide)).mp (by rw [han]; decide)
    · exact (topSq hx).mp (by rw [han]; decide)
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,ht⟩
    let x : Fin 3 → ℕ := ![a,b,c]
    have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> simp [x, ha, hb, hc]
    have hf := faceBound hx hab hac hbc
    have ha' : insert univ faces ⊆ diagonals 2 x :=
      insert_subset ((topSq hx).mpr ht) hf
    exact le_antisymm ((cap 3).trans c3.le)
      ((show 4 ≤ (insert univ faces).card by decide).trans
        ((card_le_card ha').trans ((greatest 2 3).2 ⟨x,hx,rfl⟩)))

theorem powerPair {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a ^ p + b ^ p = c ^ p) : PowerSum p 2 := by
  refine ⟨le_rfl, ![a,b], ?_, c, hc, ?_⟩
  · intro i
    fin_cases i <;> simp [ha, hb]
  · simpa [Fin.sum_univ_succ] using he

theorem powerTriple {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (he : a ^ p + b ^ p + c ^ p = t ^ p) : PowerSum p 3 := by
  refine ⟨by decide, ![a,b,c], ?_, t, ht, ?_⟩
  · intro i
    fin_cases i <;> simp [ha, hb, hc]
  · simpa [Fin.sum_univ_succ, ← add_assoc] using he

theorem p1 : PowerSum 1 2 :=
  powerPair (a := 1) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide)

theorem p2 : PowerSum 2 2 :=
  powerPair (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)

theorem p3 : PowerSum 3 3 :=
  powerTriple (a := 3) (b := 4) (c := 5) (t := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem p4 : PowerSum 4 3 :=
  powerTriple (a := 95800) (b := 217519) (c := 414560) (t := 422481)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem p5 : PowerSum 5 4 := by
  refine ⟨by decide, ![27,84,110,133], ?_, 144, by decide, ?_⟩
  · intro i
    fin_cases i <;> decide
  · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    decide

theorem two (hp : 1 ≤ p) : B p = 2 ↔ PowerSum p 2 := by
  obtain ⟨(hm : PowerSum p (B p)), hlo⟩ := shortest hp
  exact ⟨fun h => h ▸ hm, fun h => le_antisymm (hlo h) hm.1⟩

theorem fermat (hp : 1 ≤ p) : B p = 2 ↔ ¬ FermatLastTheoremFor p := by
  rw [two hp]
  constructor
  · rintro ⟨_,x,hx,c,hc,he⟩ h
    apply h (x 0) (x 1) c (hx 0).ne' (hx 1).ne' hc.ne'
    simpa [Fin.sum_univ_succ] using he
  · intro hn
    by_contra h
    exact hn fun a b c ha hb hc he =>
      h (powerPair (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) he)

theorem three (hp : 1 ≤ p) (h : PowerSum p 3) (hf : FermatLastTheoremFor p) :
    B p = 3 := by
  have hlo : 2 ≤ B p := (shortest hp).1.1
  have hhi : B p ≤ 3 := (shortest hp).2 h
  have hne : B p ≠ 2 := fun he => (fermat hp).mp he hf
  omega

theorem threeFive : PowerSum 5 3 ↔ ThreeFifths := by
  constructor
  · rintro ⟨_, x, hx, t, ht, he⟩
    exact ⟨x 0, x 1, x 2, t, hx 0, hx 1, hx 2, ht,
      by simpa [Fin.sum_univ_succ, ← add_assoc] using he⟩
  · rintro ⟨a,b,c,t,ha,hb,hc,ht,he⟩
    exact powerTriple ha hb hc ht he

theorem few : B 5 ≤ 3 ↔ ¬ FermatLastTheoremFor 5 ∨ ThreeFifths := by
  have hp : 1 ≤ (5 : ℕ) := by decide
  rw [← fermat hp, ← threeFive]
  constructor
  · intro h
    have hm : PowerSum 5 (B 5) := (shortest hp).1
    have : 2 ≤ B 5 := hm.1
    rcases (show B 5 = 2 ∨ B 5 = 3 by omega) with he|he
    · exact Or.inl he
    · exact Or.inr (he ▸ hm)
  · rintro (he|h)
    · omega
    · exact (shortest hp).2 h

end BoxRows

open BoxRows

theorem OMA.solution : type_of% @OMA.S_mse_4932316.main := by
  have ha1 := (cap 1).trans c1.le
  have ha2 := (cap 2).trans c2.le
  have ha3 := (cap 3).trans c3.le
  have ha2' : 0 < A 2 := reach p2
  have ha3' := atLeastThree
  refine ⟨fun p hp => ⟨greatest p, first hp, shortest hp⟩,
    by omega, by omega, by omega, cuboid,
    (two (by decide : 1 ≤ (1 : ℕ))).mpr p1, (two (by decide : 1 ≤ (2 : ℕ))).mpr p2,
    three (by decide) p3 fermatLastTheoremThree, three (by decide) p4 fermatLastTheoremFour,
    fermat (by decide), few, ?_⟩
  intro hf
  have hp : 1 ≤ (5 : ℕ) := by decide
  have hne : B 5 ≠ 2 := fun he => (fermat hp).mp he hf
  have hlo : 2 ≤ B 5 := (shortest hp).1.1
  have hhi : B 5 ≤ 4 := (shortest hp).2 p5
  exact ⟨by omega, fun h => (few.mp h.le).resolve_left (not_not.mpr hf),
    fun h => three hp (threeFive.mpr h) hf⟩
