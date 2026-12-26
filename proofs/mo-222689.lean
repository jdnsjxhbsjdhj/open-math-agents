import OMAStatements.S_mo_222689
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann

noncomputable section
namespace OMA.P_mo_222689
open OMA.S_mo_222689
open ZFSet (pair pair_inj mem_sep mem_insert_iff mem_prod pair_mem_prod mem_union mem_singleton)
open ZFSet (mem_pair notMem_empty sep_subset range mem_range sUnion mem_sUnion powerset)
open ZFSet (mem_powerset IsFunc IsOrdinal rank_lt_of_mem pair_eq_singleton subset_def vonNeumann)
open ZFSet (mem_vonNeumann isOrdinal_iff_forall_mem_isTransitive mk rank)
open Classical (choose choose_spec)
open Fin (snoc last snoc_last snoc_castSucc lastCases)
open Nat (find find_spec find_min find_min' le_of_not_lt lt_succ_iff_lt_or_eq)
open Nat (mod_eq_of_lt)
open Ordinal (rank_toZFSet toZFSet_mem_toZFSet_iff)
open Or (inl inr)
open False (elim)
open List (nil_prefix mem_map mem_finRange finRange getElem_append_left getElem_append_right)
open List (getElem?_eq_getElem ext_getElem length_append get_eq_getElem getElem_drop prefix_rfl)
open List (eq_nil_or_concat concat_eq_append prefix_or_prefix_of_prefix cons_prefix_cons)
open List (eq_nil_of_length_eq_zero)
open Set (Finite mem_insert_of_mem finite_empty finite_singleton countable_range countable_iUnion)
open Set (mem_iUnion)
open Order (add_one_le_of_lt lt_add_one_iff)
private abbrev zZ := ZFSet.{0}
private abbrev lB := List Bool
private abbrev fV (n : ℕ) := Fin n → zZ
private abbrev sZ := Set zZ
private abbrev pN := ℕ → ℕ → ℕ
private abbrev eZ := ℕ → zZ
private abbrev bN := ℕ → Bool
private theorem z6 (ρ : eZ) (x : ℕ) (a : zZ) :
    updateEnv ρ x a x = a := by
  simp [updateEnv]
private theorem jP (ρ : eZ) {x y : ℕ} (a : zZ) (h : y ≠ x) :
    updateEnv ρ x a y = ρ y := by
  simp [updateEnv, h]
private theorem kN (ρ : eZ) {x y : ℕ} (h : x ≠ y) (a b : zZ) :
    updateEnv (updateEnv ρ x a) y b = updateEnv (updateEnv ρ y b) x a := by
  funext z
  by_cases hzy : z = y
  · subst hzy; simp [updateEnv, h.symm]
  · by_cases hzx : z = x
    · subst hzx; simp [updateEnv, hzy]
    · simp [updateEnv, hzy, hzx]
private theorem ft (ρ : eZ) (x : ℕ) (a b : zZ) :
    updateEnv (updateEnv ρ x a) x b = updateEnv ρ x b := by
  funext z
  by_cases hzx : z = x <;> simp [updateEnv, hzx]
private theorem fJ {M : sZ} {φ : Formula} {ρ : eZ} :
    Satisfies M φ.neg ρ ↔ ¬ Satisfies M φ ρ :=
  Iff.rfl
private theorem jd {M : sZ} {φ ψ : Formula} {ρ : eZ} :
    Satisfies M (φ.conj ψ) ρ ↔ Satisfies M φ ρ ∧ Satisfies M ψ ρ := by
  simp only [Formula.conj, Formula.neg, Satisfies]
  exact ⟨fun h => Classical.byContradiction fun hn => h fun hp hq => hn ⟨hp, hq⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩
private theorem qy {M : sZ} {φ ψ : Formula} {ρ : eZ} :
    Satisfies M (φ.disj ψ) ρ ↔ Satisfies M φ ρ ∨ Satisfies M ψ ρ := by
  simp only [Formula.disj, Formula.neg, Satisfies]
  exact ⟨fun h => Classical.byCases inl (fun hn => inr (h hn)),
    fun h hn => h.elim (fun hp => elim (hn hp)) id⟩
private theorem q3 {M : sZ} {φ ψ : Formula} {ρ : eZ} :
    Satisfies M (φ.iff ψ) ρ ↔ (Satisfies M φ ρ ↔ Satisfies M ψ ρ) := by
  rw [Formula.iff, jd]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.1, h.2⟩⟩
private theorem jt {M : sZ} {x : ℕ} {φ : Formula} {ρ : eZ} :
    Satisfies M (.ex x φ) ρ ↔ ∃ a ∈ M, Satisfies M φ (updateEnv ρ x a) := by
  simp only [Formula.ex, Formula.neg, Satisfies]
  exact ⟨fun h => Classical.byContradiction fun hn => h fun a ha hp => hn ⟨a, ha, hp⟩,
    fun ⟨a, ha, hp⟩ h => h a ha hp⟩
private theorem qQ {M : sZ} :
    ∀ (φ : Formula) {ρ₁ ρ₂ : eZ},
      (∀ v ≤ φ.maxVar, ρ₁ v = ρ₂ v) → (Satisfies M φ ρ₁ ↔ Satisfies M φ ρ₂)
  | .eq x y, _, _, h => by
    simp only [Satisfies, Formula.maxVar] at h ⊢
    rw [h x (le_max_left x y), h y (le_max_right x y)]
  | .mem x y, _, _, h => by
    simp only [Satisfies, Formula.maxVar] at h ⊢
    rw [h x (le_max_left x y), h y (le_max_right x y)]
  | .falsum, _, _, _ => Iff.rfl
  | .imp φ ψ, _, _, h => by
    simp only [Satisfies, Formula.maxVar] at h ⊢
    rw [qQ φ (fun v hv => h v (le_trans hv (le_max_left _ _))),
      qQ ψ (fun v hv => h v (le_trans hv (le_max_right _ _)))]
  | .all x φ, ρ₁, ρ₂, h => by
    simp only [Satisfies, Formula.maxVar] at h ⊢
    refine forall₂_congr fun a _ => qQ φ fun v hv => ?_
    by_cases hvx : v = x
    · simp [updateEnv, hvx]
    · simp [updateEnv, hvx, h v (le_trans hv (le_max_right _ _))]
private theorem xO {M : sZ} (φ : Formula) (ρ : eZ)
    {x : ℕ} (hx : φ.maxVar < x) (a : zZ) :
    Satisfies M φ (updateEnv ρ x a) ↔ Satisfies M φ ρ :=
  qQ φ fun _ hv => jP ρ a (ne_of_lt (Nat.lt_of_le_of_lt hv hx))
private theorem yS {M : sZ} (φ : Formula) (x : ℕ) :
    Models M (separationAxiom φ x) ↔ ∀ ρ : eZ, (∀ n, ρ n ∈ M) → ∀ va ∈ M, ∃ vb ∈ M, ∀ vx ∈ M,
        vx ∈ vb ↔ vx ∈ va ∧ Satisfies M φ (updateEnv ρ x vx) := by
  dsimp only [Models, separationAxiom]
  set m := max x φ.maxVar
  have hxa : x ≠ m + 1 := ne_of_lt (Nat.lt_succ_of_le (le_max_left _ _))
  have hxb : x ≠ m + 2 := ne_of_lt (Nat.lt_succ_of_le (Nat.le_succ_of_le (le_max_left _ _)))
  have hab : m + 2 ≠ m + 1 := by omega
  have hfa : φ.maxVar < m + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have hfb : φ.maxVar < m + 2 := Nat.lt_succ_of_le (Nat.le_succ_of_le (le_max_right _ _))
  constructor
  · intro h ρ hρ va hva
    rcases jt.1 (h ρ hρ va hva) with ⟨vb, hvb, qg⟩
    refine ⟨vb, hvb, fun vx hvx => ?_⟩
    have kv := (q3.1 (qg vx hvx)).trans jd
    simp only [Satisfies, z6, jP _ _ hxb.symm, jP _ _ hxa.symm, jP _ _ hab.symm] at kv
    refine kv.trans (and_congr_right fun _ => ?_)
    rw [kN _ hxb.symm, xO φ _ hfb, kN _ hxa.symm, xO φ _ hfa]
  · intro h ρ hρ va hva
    rcases h ρ hρ va hva with ⟨vb, hvb, qg⟩
    refine jt.2 ⟨vb, hvb, fun vx hvx => q3.2 ?_⟩
    rw [jd]; simp only [Satisfies, z6, jP _ _ hxb.symm, jP _ _ hxa.symm, jP _ _ hab.symm]
    refine (qg vx hvx).trans (and_congr_right fun _ => ?_)
    rw [kN _ hxb.symm, xO φ _ hfb, kN _ hxa.symm, xO φ _ hfa]
private theorem yN {M : sZ} (φ : Formula) {x y : ℕ} (hxy : x ≠ y) :
    Models M (replacementAxiom φ x y) ↔ ∀ ρ : eZ, (∀ n, ρ n ∈ M) → ∀ va ∈ M,
        (∀ vx ∈ M, vx ∈ va → ∀ vy₁ ∈ M, Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy₁) →
          ∀ vy₂ ∈ M, Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy₂) → vy₂ = vy₁) →
        ∃ vb ∈ M, ∀ vy ∈ M,
          vy ∈ vb ↔ ∃ vx ∈ M, vx ∈ va ∧ Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy) := by
  dsimp only [Models, replacementAxiom]
  set m := max (max x y) φ.maxVar
  have hxm : x ≤ m := le_trans (le_max_left x y) (le_max_left _ _)
  have hym : y ≤ m := le_trans (le_max_right x y) (le_max_left _ _)
  have hfm : φ.maxVar ≤ m := le_max_right _ _
  have uB : ∀ (ρ : eZ) va vx vy' vy,
      Satisfies M φ (updateEnv (updateEnv (updateEnv (updateEnv ρ (m + 1) va) x vx)
        (m + 3) vy') y vy) ↔ Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy) := by
    intro ρ va vx vy' vy
    refine qQ φ fun v hv => ?_
    have hvm : v ≤ m := le_trans hv hfm
    by_cases hvy : v = y
    · simp [updateEnv, hvy]
    · by_cases hvx : v = x
      · rw [hvx]; simp [updateEnv, show x ≠ y from hvx ▸ hvy, show x ≠ m + 3 by omega]
      · simp [updateEnv, hvy, hvx, show v ≠ m + 3 by omega, show v ≠ m + 1 by omega]
  have ug : ∀ (ρ : eZ) va vb vy vx,
      Satisfies M φ (updateEnv (updateEnv (updateEnv (updateEnv ρ (m + 1) va) (m + 2) vb)
        y vy) x vx) ↔ Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy) := by
    intro ρ va vb vy vx
    refine qQ φ fun v hv => ?_
    have hvm : v ≤ m := le_trans hv hfm
    by_cases hvx : v = x
    · subst hvx; simp [updateEnv, hxy]
    · by_cases hvy : v = y
      · subst hvy; simp [updateEnv, hvx]
      · simp [updateEnv, hvx, hvy, show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
  have hxa : m + 1 ≠ x := by omega
  have hya : m + 1 ≠ y := by omega
  have hyb : m + 2 ≠ y := by omega
  have hxb : m + 2 ≠ x := by omega
  have hab : m + 1 ≠ m + 2 := by omega
  have q0t : m + 3 ≠ y := by omega
  constructor
  · intro h ρ hρ va hva vA
    have ga : Satisfies M
        (.all x (.imp (.mem x (m + 1)) (.all (m + 3)
          (.imp (.ex y (.conj (.eq y (m + 3)) φ)) (.all y (.imp φ (.eq y (m + 3))))))))
        (updateEnv ρ (m + 1) va) := by
      intro vx hvx qg vy' hvy' hex vy₂ hvy₂ hφ₂; simp only [Satisfies, z6, jP _ _ hxa] at qg
      rcases jt.1 hex with ⟨vy₁, hvy₁, q1H⟩; rcases jd.1 q1H with ⟨heq, hφ₁⟩
      simp only [Satisfies, z6, jP _ _ q0t] at heq ⊢; rw [uB] at hφ₁ hφ₂; rw [← heq]
      exact vA vx hvx qg vy₁ hvy₁ hφ₁ vy₂ hvy₂ hφ₂
    rcases jt.1 (h ρ hρ va hva ga) with ⟨vb, hvb, kM⟩
    refine ⟨vb, hvb, fun vy hvy => ?_⟩
    have kv := (q3.1 (kM vy hvy)).trans jt; simp only [Satisfies, z6, jP _ _ hyb] at kv
    refine kv.trans ⟨?_, ?_⟩
    · rintro ⟨vx, hvx, hc⟩
      rcases jd.1 hc with ⟨hm, hφ⟩
      simp only [Satisfies, z6, jP _ _ hxa, jP _ _ hya, jP _ _ hab] at hm
      exact ⟨vx, hvx, hm, (ug ρ va vb vy vx).1 hφ⟩
    · rintro ⟨vx, hvx, hm, hφ⟩
      refine ⟨vx, hvx, jd.2 ⟨?_, (ug ρ va vb vy vx).2 hφ⟩⟩
      simp only [Satisfies, z6, jP _ _ hxa, jP _ _ hya, jP _ _ hab]; exact hm
  · intro h ρ hρ va hva ga
    have vA : ∀ vx ∈ M, vx ∈ va → ∀ vy₁ ∈ M, Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy₁) →
        ∀ vy₂ ∈ M, Satisfies M φ (updateEnv (updateEnv ρ x vx) y vy₂) → vy₂ = vy₁ := by
      intro vx hvx qg vy₁ hvy₁ hφ₁ vy₂ hvy₂ hφ₂
      have hm : Satisfies M (.mem x (m + 1)) (updateEnv (updateEnv ρ (m + 1) va) x vx) := by
        simp only [Satisfies, z6, jP _ _ hxa]; exact qg
      have hex : Satisfies M (.ex y (.conj (.eq y (m + 3)) φ))
          (updateEnv (updateEnv (updateEnv ρ (m + 1) va) x vx) (m + 3) vy₁) := by
        refine jt.2 ⟨vy₁, hvy₁, jd.2 ⟨?_, (uB ρ va vx vy₁ vy₁).2 hφ₁⟩⟩
        simp [Satisfies, updateEnv, q0t]
      have q0n := ga vx hvx hm vy₁ hvy₁ hex vy₂ hvy₂ ((uB ρ va vx vy₁ vy₂).2 hφ₂)
      simpa [Satisfies, updateEnv, q0t] using q0n
    rcases h ρ hρ va hva vA with ⟨vb, hvb, qg⟩
    refine jt.2 ⟨vb, hvb, fun vy hvy => q3.2 ?_⟩
    rw [jt]; simp only [Satisfies, z6, jP _ _ hyb]
    refine (qg vy hvy).trans ⟨?_, ?_⟩
    · rintro ⟨vx, hvx, hm, hφ⟩
      refine ⟨vx, hvx, jd.2 ⟨?_, (ug ρ va vb vy vx).2 hφ⟩⟩
      simp only [Satisfies, z6, jP _ _ hxa, jP _ _ hya, jP _ _ hab]; exact hm
    · rintro ⟨vx, hvx, hc⟩
      rcases jd.1 hc with ⟨hm, hφ⟩
      simp only [Satisfies, z6, jP _ _ hxa, jP _ _ hya, jP _ _ hab] at hm
      exact ⟨vx, hvx, hm, (ug ρ va vb vy vx).1 hφ⟩
private theorem wH : IsTransitiveZFModel (Set.univ : sZ) := by
  refine ⟨⟨∅, trivial⟩, fun _ _ _ _ => trivial, fun φ hφ => ?_⟩
  rcases hφ with (h7 | ⟨ψ, x, rfl⟩) | ⟨ψ, x, y, hxy, rfl⟩
  · rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro ρ _ a _ b _ h
      refine ZFSet.ext fun z => ?_
      have hz := q3.1 (h z trivial); simpa [Satisfies, updateEnv] using hz
    · intro ρ _
      refine jt.2 ⟨∅, trivial, fun z _ hz => ?_⟩
      simp [Satisfies, updateEnv] at hz
    · intro ρ _ a _ b _
      refine jt.2 ⟨{a, b}, trivial, fun z _ => q3.2 ?_⟩
      rw [qy]; simp [Satisfies, updateEnv]
    · intro ρ _ a _
      refine jt.2 ⟨sUnion a, trivial, fun z _ => q3.2 ?_⟩
      rw [jt]
      have hl : Satisfies Set.univ (.mem 2 1)
          (updateEnv (updateEnv (updateEnv ρ 0 a) 1 (sUnion a)) 2 z) ↔
          ∃ y ∈ a, z ∈ y := by
        simp [Satisfies, updateEnv, mem_sUnion]
      rw [hl]
      exact ⟨fun ⟨y, hy, hzy⟩ => ⟨y, trivial, jd.2
          ⟨by simpa [Satisfies, updateEnv] using hy,
            by simpa [Satisfies, updateEnv] using hzy⟩⟩,
        fun ⟨y, _, hc⟩ => ⟨y,
          by simpa [Satisfies, updateEnv] using (jd.1 hc).1,
          by simpa [Satisfies, updateEnv] using (jd.1 hc).2⟩⟩
    · intro ρ _ a _
      refine jt.2 ⟨powerset a, trivial, fun z _ => q3.2 ?_⟩
      simp [Satisfies, updateEnv, mem_powerset, subset_def]
    · intro ρ _
      refine jt.2 ⟨ZFSet.omega, trivial, jd.2 ⟨?_, ?_⟩⟩
      · refine jt.2 ⟨∅, trivial, jd.2 ⟨?_, fun z _ hz => ?_⟩⟩
        · simp [Satisfies, updateEnv, ZFSet.omega_zero]
        · simp [Satisfies, updateEnv] at hz
      · intro x _ hx
        have hxw : x ∈ ZFSet.omega := by simpa [Satisfies, updateEnv] using hx
        refine jt.2 ⟨insert x x, trivial, jd.2 ⟨?_, fun z _ => ?_⟩⟩
        · simp [Satisfies, updateEnv, ZFSet.omega_succ hxw]
        · refine q3.2 ?_
          rw [qy]; simp [Satisfies, updateEnv, or_comm]
    · intro ρ _ a _ hex
      rcases jt.1 hex with ⟨y₀, _, hy₀⟩
      have hy₀a : y₀ ∈ a := by simpa [Satisfies, updateEnv] using hy₀
      rcases ZFSet.mem_wf.has_min {y : zZ | y ∈ a} ⟨y₀, hy₀a⟩ with ⟨y, hya, uf⟩
      refine jt.2 ⟨y, trivial, jd.2 ⟨?_, fun z _ hc => ?_⟩⟩
      · simpa [Satisfies, updateEnv] using hya
      · rcases jd.1 hc with ⟨hzy, hza⟩
        have q3y : z ∈ y := by simpa [Satisfies, updateEnv] using hzy
        have q3t : z ∈ a := by simpa [Satisfies, updateEnv] using hza
        exact uf z q3t q3y
  · refine (yS ψ x).2 fun ρ _ va _ => ?_
    refine ⟨va.sep (fun vx => Satisfies Set.univ ψ (updateEnv ρ x vx)), trivial,
      fun vx _ => mem_sep⟩
  · refine (yN ψ hxy).2 fun ρ _ va _ vA => ?_
    let P : zZ → zZ → Prop :=
      fun vx vy => Satisfies Set.univ ψ (updateEnv (updateEnv ρ x vx) y vy)
    let Dom : Type := {i : va.out.Type // ∃ vy : zZ, P (mk (va.out.Func i)) vy}
    refine ⟨range (fun d : Dom => choose d.2), trivial, fun vy _ => ?_⟩
    rw [mem_range]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have qg : mk (va.out.Func i) ∈ va := by
        have : mk (va.out.Func i) ∈ mk va.out := ZFSet.mk_mem_iff.2 ⟨i, PSet.Equiv.refl _⟩
        rwa [ZFSet.mk_out] at this
      exact ⟨mk (va.out.Func i), trivial, qg, choose_spec hi⟩
    · rintro ⟨vx, _, hvx, hP⟩
      have q3p : vx ∈ mk va.out := by rwa [ZFSet.mk_out]
      induction vx using Quotient.ind with
      | _ px =>
        rcases ZFSet.mk_mem_iff.1 q3p with ⟨i, heq⟩
        have vu : (Quotient.mk PSet.setoid px : zZ) = mk (va.out.Func i) := Quotient.sound heq
        have hP' : P (mk (va.out.Func i)) vy := vu ▸ hP
        have hi : ∃ vy', P (mk (va.out.Func i)) vy' := ⟨vy, hP'⟩
        have qg : mk (va.out.Func i) ∈ va := vu ▸ hvx
        refine ⟨⟨i, hi⟩, ?_⟩
        exact vA _ trivial qg vy trivial hP' _ trivial (choose_spec hi)
private def xK : Formula → ℕ
  | .eq x y => Nat.pair 0 (Nat.pair x y)
  | .mem x y => Nat.pair 1 (Nat.pair x y)
  | .falsum => Nat.pair 2 0
  | .imp φ ψ => Nat.pair 3 (Nat.pair (xK φ) (xK ψ))
  | .all x φ => Nat.pair 4 (Nat.pair x (xK φ))
private theorem wL : Function.Injective xK := by
  intro φ
  induction φ with
  | eq x y =>
    intro ψ h; cases ψ <;> simp [xK] at h; simp [h]
  | mem x y =>
    intro ψ h; cases ψ <;> simp [xK] at h; simp [h]
  | falsum =>
    intro ψ h; cases ψ <;> simp [xK] at h; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp [xK] at h
    rw [ih₁ h.1, ih₂ h.2]
  | all x φ ih =>
    intro ψ h; cases ψ <;> simp [xK] at h
    rw [h.1, ih h.2]
private def vH (l : List zZ) (n : ℕ) : zZ := l.getD n ∅
private def kq (φ : Formula) (x : ℕ) (l : List zZ) : zZ := open Classical in
  if h : ∃ a : zZ, ¬ Satisfies Set.univ φ (updateEnv (vH l) x a) then
    choose h
  else ∅
private def uF (T : sZ) : sZ := T ∪ {w | ∃ (φ : Formula) (x : ℕ) (l : List zZ),
    (∀ z ∈ l, z ∈ T) ∧ w = kq φ x l}
private theorem vv {T : sZ} (hT : T.Countable) :
    {l : List zZ | ∀ z ∈ l, z ∈ T}.Countable := by
  let _ : Countable T := hT.to_subtype
  have qt : {l : List zZ | ∀ z ∈ l, z ∈ T} ⊆
      Set.range (fun l : List T => l.map Subtype.val) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a as ih =>
      rcases ih (fun z hz => hl z (List.mem_cons_of_mem a hz)) with ⟨l', rfl⟩
      exact ⟨⟨a, hl a List.mem_cons_self⟩ :: l', rfl⟩
  exact (countable_range _).mono qt
private theorem wJ {T : sZ} (hT : T.Countable) :
    (uF T).Countable := by
  refine hT.union ?_
  have hF : (Set.univ : Set Formula).Countable := Set.countable_iff_exists_injOn.2 ⟨xK, wL.injOn⟩
  have hL := vv hT
  have qt : {w | ∃ (φ : Formula) (x : ℕ) (l : List zZ), (∀ z ∈ l, z ∈ T) ∧ w = kq φ x l} =
      ⋃ φ ∈ (Set.univ : Set Formula), ⋃ x : ℕ,
        ⋃ l ∈ {l : List zZ | ∀ z ∈ l, z ∈ T}, {kq φ x l} := by
    ext w; simp
  rw [qt]
  exact hF.biUnion fun φ _ => countable_iUnion fun x =>
    hL.biUnion fun l _ => Set.countable_singleton _
private def yk : ℕ → sZ
  | 0 => {∅}
  | k + 1 => uF (yk k)
private theorem wi : Monotone yk := monotone_nat_of_le_succ fun _ _ hx => inl hx
private def qa : sZ := ⋃ k : ℕ, yk k
private theorem yj : qa.Countable := by
  refine countable_iUnion fun k => ?_
  induction k with
  | zero => exact Set.countable_singleton _
  | succ k ih => exact wJ ih
private theorem yg : (∅ : zZ) ∈ qa := mem_iUnion.2 ⟨0, rfl⟩
private theorem xy :
    ∀ (φ : Formula) (ρ : eZ), (∀ n, ρ n ∈ qa) → (Satisfies qa φ ρ ↔ Satisfies Set.univ φ ρ)
  | .eq _ _, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .falsum, _, _ => Iff.rfl
  | .imp φ ψ, ρ, hρ => by
    simp only [Satisfies, xy φ ρ hρ, xy ψ ρ hρ]
  | .all x φ, ρ, hρ => by
    simp only [Satisfies]
    constructor
    · intro h a _
      let l : List zZ := List.ofFn (fun i : Fin (φ.maxVar + 1) => ρ i.1)
      have w5 : ∃ k : ℕ, ∀ z ∈ l, z ∈ yk k := by
        have : ∀ z : List zZ, (∀ u ∈ z, u ∈ qa) → ∃ k : ℕ, ∀ u ∈ z, u ∈ yk k := by
          intro z hz
          induction z with
          | nil => exact ⟨0, fun _ h => elim (List.not_mem_nil h)⟩
          | cons u us ih =>
            rcases mem_iUnion.1 (hz u List.mem_cons_self) with ⟨k₁, hk₁⟩
            rcases ih (fun v hv => hz v (List.mem_cons_of_mem u hv)) with ⟨k₂, hk₂⟩
            refine ⟨max k₁ k₂, fun v hv => ?_⟩
            rcases List.mem_cons.1 hv with rfl | hv
            · exact wi (le_max_left _ _) hk₁
            · exact wi (le_max_right _ _) (hk₂ v hv)
        refine this l fun u hu => ?_
        rcases List.mem_ofFn.1 hu with ⟨i, rfl⟩; exact hρ i.1
      rcases w5 with ⟨k, hk⟩
      have q0a : ∀ b : zZ, Satisfies Set.univ φ (updateEnv (vH l) x b) ↔
          Satisfies Set.univ φ (updateEnv ρ x b) := by
        intro b
        refine qQ φ fun v hv => ?_
        by_cases hvx : v = x
        · simp [updateEnv, hvx]
        · have hlt : v < φ.maxVar + 1 := Nat.lt_succ_of_le hv
          have w6 : v < l.length := by simpa [l] using hlt
          rw [jP _ _ hvx, jP _ _ hvx, vH,
            List.getD_eq_getElem?_getD, getElem?_eq_getElem w6, Option.getD_some,
            List.getElem_ofFn]
      by_contra hna
      have hex : ∃ b : zZ, ¬ Satisfies Set.univ φ (updateEnv (vH l) x b) :=
        ⟨a, fun hb => hna ((q0a a).1 hb)⟩
      let w := kq φ x l
      have fm : w ∈ qa := mem_iUnion.2 ⟨k + 1, inr ⟨φ, x, l, hk, rfl⟩⟩
      have fX : ¬ Satisfies Set.univ φ (updateEnv (vH l) x w) := by
        dsimp only [w, kq]; rw [dif_pos hex]; exact choose_spec hex
      have hρw : ∀ n, updateEnv ρ x w n ∈ qa := by
        intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, fm, hρ n]
      exact fX ((q0a w).2 ((xy φ _ hρw).1 (h w fm)))
    · intro h a ha
      have hρa : ∀ n, updateEnv ρ x a n ∈ qa := by
        intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, ha, hρ n]
      exact (xy φ _ hρa).2 (h a trivial)
private theorem kT (x : zZ) :
    Small.{0} {y : zZ // y ∈ qa ∧ y ∈ x} := by
  have hc : {y : zZ | y ∈ qa ∧ y ∈ x}.Countable := yj.mono fun _ h => h.1
  rcases Set.countable_iff_exists_injOn.1 hc with ⟨f, hf⟩
  exact small_of_injective (f := fun y : {y // y ∈ qa ∧ y ∈ x} => f y.1)
    fun a b hab => Subtype.ext (hf a.2 b.2 hab)
private def qH : zZ → zZ := ZFSet.mem_wf.fix fun x ih =>
    let _ : Small.{0} {y : zZ // y ∈ qa ∧ y ∈ x} := kT x
    range fun s : Shrink.{0} {y : zZ // y ∈ qa ∧ y ∈ x} =>
      let y := (equivShrink {y : zZ // y ∈ qa ∧ y ∈ x}).symm s
      ih y.1 y.2.2
private theorem k0 {x z : zZ} :
    z ∈ qH x ↔ ∃ y ∈ qa, y ∈ x ∧ qH y = z := by
  conv_lhs => unfold qH; rw [ZFSet.mem_wf.fix_eq]
  let _ : Small.{0} {y : zZ // y ∈ qa ∧ y ∈ x} := kT x
  rw [mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    let y := (equivShrink {y : zZ // y ∈ qa ∧ y ∈ x}).symm s
    exact ⟨y.1, y.2.1, y.2.2, rfl⟩
  · rintro ⟨y, hyS, hyx, rfl⟩
    refine ⟨equivShrink {y : zZ // y ∈ qa ∧ y ∈ x} ⟨y, hyS, hyx⟩, ?_⟩
    let Sub := {u : zZ // u ∈ qa ∧ u ∈ x}
    change qH ((equivShrink Sub).symm (equivShrink Sub ⟨y, hyS, hyx⟩)).1 = qH y
    rw [Equiv.symm_apply_apply]
private theorem wu : Set.InjOn qH qa := by
  intro x hx
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro y hy hxy
    have q40 : ∀ z ∈ qa, z ∈ x ↔ z ∈ y := by
      intro z hz
      constructor
      · intro hzx
        have hm : qH z ∈ qH y := hxy ▸ k0.2 ⟨z, hz, hzx, rfl⟩
        rcases k0.1 hm with ⟨w, hwS, hwy, hwz⟩; rwa [ih z hzx hz hwS hwz.symm]
      · intro hzy
        have hm : qH z ∈ qH x := hxy.symm ▸ k0.2 ⟨z, hz, hzy, rfl⟩
        rcases k0.1 hm with ⟨w, hwS, hwx, hwz⟩; rwa [← ih w hwx hwS hz hwz]
    let ρ : eZ := fun _ => ∅
    have hρ : ∀ n, ρ n ∈ qa := fun _ => yg
    have hE : Models qa extAxiom := fun σ hσ => (xy extAxiom σ hσ).2
        (wH.2.2 extAxiom (inl (inl (inl rfl))) σ fun _ => trivial)
    refine hE ρ hρ x hx y hy fun z hz => q3.2 ?_
    simpa [Satisfies, updateEnv] using q40 z hz
private theorem vL {x y : zZ} (hx : x ∈ qa) (_ : y ∈ qa) :
    qH x ∈ qH y ↔ x ∈ y := by
  rw [k0]; exact ⟨fun ⟨w, hwS, hwy, hwx⟩ => wu hwS hx hwx ▸ hwy, fun hxy => ⟨x, hx, hxy, rfl⟩⟩
private def v0 : sZ := qH '' qa
private theorem vI : v0.Countable := yj.image qH
private theorem x8 :
    ∀ (φ : Formula) (ρ : eZ), (∀ n, ρ n ∈ qa) → (Satisfies v0 φ (qH ∘ ρ) ↔ Satisfies qa φ ρ)
  | .eq x y, ρ, hρ => by
    simp only [Satisfies, Function.comp_apply]; exact ⟨fun h => wu (hρ x) (hρ y) h, congrArg qH⟩
  | .mem x y, ρ, hρ => by
    simp only [Satisfies, Function.comp_apply]; exact vL (hρ x) (hρ y)
  | .falsum, _, _ => Iff.rfl
  | .imp φ ψ, ρ, hρ => by
    simp only [Satisfies, x8 φ ρ hρ, x8 ψ ρ hρ]
  | .all x φ, ρ, hρ => by
    dsimp only [Satisfies]
    constructor
    · intro h a ha
      have heq : updateEnv (qH ∘ ρ) x (qH a) = qH ∘ updateEnv ρ x a := by
        funext n; by_cases hnx : n = x <;> simp [updateEnv, hnx]
      have hρa : ∀ n, updateEnv ρ x a n ∈ qa := by
        intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, ha, hρ n]
      exact (x8 φ _ hρa).1 (heq ▸ h (qH a) ⟨a, ha, rfl⟩)
    · rintro h _ ⟨a, ha, rfl⟩
      have heq : updateEnv (qH ∘ ρ) x (qH a) = qH ∘ updateEnv ρ x a := by
        funext n; by_cases hnx : n = x <;> simp [updateEnv, hnx]
      have hρa : ∀ n, updateEnv ρ x a n ∈ qa := by
        intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, ha, hρ n]
      rw [heq]; exact (x8 φ _ hρa).2 (h a ha)
private theorem jo : IsTransitiveZFModel v0 := by
  refine ⟨⟨qH ∅, ∅, yg, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ z hz
    rcases k0.1 hz with ⟨y, hyS, _, rfl⟩; exact ⟨y, hyS, rfl⟩
  · intro φ hφ ρ' hρ'
    have fc : ∀ n, ∃ y ∈ qa, qH y = ρ' n := hρ'
    let ρ : eZ := fun n => choose (fc n)
    have hρS : ∀ n, ρ n ∈ qa := fun n => (choose_spec (fc n)).1
    have hρeq : qH ∘ ρ = ρ' := funext fun n => (choose_spec (fc n)).2
    rw [← hρeq, x8 φ ρ hρS, xy φ ρ hρS]; exact wH.2.2 φ hφ ρ fun _ => trivial
private def y6 (f : ℕ → ℕ) : Formula → Formula
  | .eq x y => .eq (f x) (f y)
  | .mem x y => .mem (f x) (f y)
  | .falsum => .falsum
  | .imp φ ψ => .imp (y6 f φ) (y6 f ψ)
  | .all x φ => .all (f x) (y6 f φ)
private theorem zA {M : sZ} {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ (φ : Formula) (ρ : eZ), Satisfies M (y6 f φ) ρ ↔ Satisfies M φ (ρ ∘ f)
  | .eq _ _, _ => Iff.rfl
  | .mem _ _, _ => Iff.rfl
  | .falsum, _ => Iff.rfl
  | .imp φ ψ, ρ => by
    simp only [y6, Satisfies, zA hf φ ρ, zA hf ψ ρ]
  | .all x φ, ρ => by
    simp only [y6, Satisfies]
    refine forall₂_congr fun a _ => ?_
    have heq : updateEnv ρ (f x) a ∘ f = updateEnv (ρ ∘ f) x a := by
      funext y
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, hf.ne hyx]
    rw [zA hf φ, heq]
private def zV {k : ℕ} (v : fV k) (ρ : eZ) (n : ℕ) : zZ :=
  if h : n < k then v ⟨n, h⟩ else ρ (n - k)
private def jc (N : sZ) {k : ℕ} (Q : (fV k) → Prop) : Prop :=
  ∃ (φ : Formula) (ρ : eZ), (∀ n, ρ n ∈ N) ∧
    ∀ v : fV k, (∀ i, v i ∈ N) → (Q v ↔ Satisfies N φ (zV v ρ))
private theorem j8 {N : sZ} {k : ℕ}
    {Q₁ Q₂ : (fV k) → Prop} (h₁ : jc N Q₁)
    (h : ∀ v : fV k, (∀ i, v i ∈ N) → (Q₁ v ↔ Q₂ v)) : jc N Q₂ := by
  rcases h₁ with ⟨φ, ρ, hρ, hφ⟩; exact ⟨φ, ρ, hρ, fun v hv => (h v hv).symm.trans (hφ v hv)⟩
private theorem qO {N : sZ} (hN : N.Nonempty) {k : ℕ} (i j : Fin k) :
    jc N (fun v : fV k => v i = v j) := by
  rcases hN with ⟨e, he⟩
  exact ⟨.eq i.1 j.1, fun _ => e, fun _ => he, fun v _ => by simp [Satisfies, zV, i.2, j.2]⟩
private theorem ju {N : sZ} (hN : N.Nonempty) {k : ℕ} (i j : Fin k) :
    jc N (fun v : fV k => v i ∈ v j) := by
  rcases hN with ⟨e, he⟩
  exact ⟨.mem i.1 j.1, fun _ => e, fun _ => he, fun v _ => by simp [Satisfies, zV, i.2, j.2]⟩
private theorem jn {N : sZ} {k : ℕ} {c : zZ} (hc : c ∈ N)
    (i : Fin k) : jc N (fun v : fV k => v i = c) :=
  ⟨.eq i.1 k, fun _ => c, fun _ => hc, fun v _ => by simp [Satisfies, zV, i.2]⟩
private theorem jx {N : sZ} {k : ℕ} {c : zZ} (hc : c ∈ N)
    (i : Fin k) : jc N (fun v : fV k => v i ∈ c) :=
  ⟨.mem i.1 k, fun _ => c, fun _ => hc, fun v _ => by simp [Satisfies, zV, i.2]⟩
private theorem kj {N : sZ} {k : ℕ} {c : zZ} (hc : c ∈ N)
    (i : Fin k) : jc N (fun v : fV k => c ∈ v i) :=
  ⟨.mem k i.1, fun _ => c, fun _ => hc, fun v _ => by simp [Satisfies, zV, i.2]⟩
private theorem vO {N : sZ} (hN : N.Nonempty) {k : ℕ} :
    jc N (fun _ : fV k => False) := by
  rcases hN with ⟨e, he⟩; exact ⟨.falsum, fun _ => e, fun _ => he, fun _ _ => Iff.rfl⟩
private theorem q5 {N : sZ} {k : ℕ} {Q : (fV k) → Prop}
    (hQ : jc N Q) : jc N (fun v => ¬ Q v) := by
  rcases hQ with ⟨φ, ρ, hρ, hφ⟩; exact ⟨φ.neg, ρ, hρ, fun v hv => not_congr (hφ v hv)⟩
private theorem xA {N : sZ} (hN : N.Nonempty) {k : ℕ} :
    jc N (fun _ : fV k => True) :=
  j8 (q5 (vO hN)) fun _ _ => ⟨fun _ => trivial, fun _ => id⟩
private theorem jp {N : sZ} {k : ℕ} {Q₁ Q₂ : (fV k) → Prop}
    (h₁ : jc N Q₁) (h₂ : jc N Q₂) : jc N (fun v => Q₁ v → Q₂ v) := by
  rcases h₁ with ⟨φ₁, ρ₁, hρ₁, hφ₁⟩; rcases h₂ with ⟨φ₂, ρ₂, hρ₂, hφ₂⟩
  let f₁ : ℕ → ℕ := fun n => if n < k then n else k + 2 * (n - k)
  let f₂ : ℕ → ℕ := fun n => if n < k then n else k + 2 * (n - k) + 1
  have hf₁ : Function.Injective f₁ := by
    intro a b h; dsimp only [f₁] at h
    split_ifs at h <;> omega
  have hf₂ : Function.Injective f₂ := by
    intro a b h; dsimp only [f₂] at h
    split_ifs at h <;> omega
  let ρ : eZ := fun m => if m % 2 = 0 then ρ₁ (m / 2) else ρ₂ (m / 2)
  have hρ : ∀ m, ρ m ∈ N := by
    intro m; dsimp only [ρ]; split_ifs <;> [exact hρ₁ _; exact hρ₂ _]
  refine ⟨.imp (y6 f₁ φ₁) (y6 f₂ φ₂), ρ, hρ, fun v hv => ?_⟩
  simp only [Satisfies, zA hf₁, zA hf₂]
  have he₁ : zV v ρ ∘ f₁ = zV v ρ₁ := by
    funext n; dsimp only [Function.comp_apply, zV, f₁, ρ]
    by_cases h : n < k
    · simp [h]
    · have hnk : ¬ (k + 2 * (n - k) < k) := by omega
      have qt : k + 2 * (n - k) - k = 2 * (n - k) := by omega
      have q1j : 2 * (n - k) % 2 = 0 := by omega
      have fe : 2 * (n - k) / 2 = n - k := by omega
      simp [h, hnk, qt, q1j, fe]
  have he₂ : zV v ρ ∘ f₂ = zV v ρ₂ := by
    funext n; dsimp only [Function.comp_apply, zV, f₂, ρ]
    by_cases h : n < k
    · simp [h]
    · have hnk : ¬ (k + 2 * (n - k) + 1 < k) := by omega
      have qt : k + 2 * (n - k) + 1 - k = 2 * (n - k) + 1 := by omega
      have q1j : (2 * (n - k) + 1) % 2 = 1 := by omega
      have fe : (2 * (n - k) + 1) / 2 = n - k := by omega
      simp [h, hnk, qt, q1j, fe]
  rw [he₁, he₂, ← hφ₁ v hv, ← hφ₂ v hv]
private theorem j1 {N : sZ} {k : ℕ} {Q₁ Q₂ : (fV k) → Prop}
    (h₁ : jc N Q₁) (h₂ : jc N Q₂) : jc N (fun v => Q₁ v ∧ Q₂ v) :=
  j8 (q5 (jp h₁ (q5 h₂))) fun _ _ =>
    ⟨fun h => Classical.byContradiction fun hn => h fun p q => hn ⟨p, q⟩, fun ⟨p, q⟩ h => h p q⟩
private theorem qJ {N : sZ} {k : ℕ} {Q₁ Q₂ : (fV k) → Prop}
    (h₁ : jc N Q₁) (h₂ : jc N Q₂) : jc N (fun v => Q₁ v ∨ Q₂ v) :=
  j8 (jp (q5 h₁) h₂) fun _ _ => ⟨fun h => Classical.byCases inl fun hn => inr (h hn),
      fun h hn => h.elim (fun p => elim (hn p)) id⟩
private theorem z8 {N : sZ} {k : ℕ} {Q₁ Q₂ : (fV k) → Prop}
    (h₁ : jc N Q₁) (h₂ : jc N Q₂) : jc N (fun v => Q₁ v ↔ Q₂ v) :=
  j8 (j1 (jp h₁ h₂) (jp h₂ h₁)) fun _ _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩
private theorem jG {N : sZ} {k : ℕ} {Q : (fV (k + 1)) → Prop}
    (hQ : jc N Q) :
    jc N (fun v : fV k => ∀ a ∈ N, Q (snoc v a)) := by
  rcases hQ with ⟨φ, ρ, hρ, hφ⟩
  let g : ℕ → ℕ := fun n => if n < k + 1 then n else n + 1
  have hg : Function.Injective g := by
    intro a b h; dsimp only [g] at h; split_ifs at h <;> omega
  refine ⟨.all k (y6 g φ), fun m => ρ (m - 2), fun _ => hρ _, fun v hv => ?_⟩
  simp only [Satisfies]
  refine forall₂_congr fun a ha => ?_
  have hv' : ∀ i : Fin (k + 1), @snoc k (fun _ => zZ) v a i ∈ N :=
    lastCases (by simp [ha]) (fun j => by simp [hv j])
  rw [hφ (snoc v a) hv', zA hg]
  have heq : updateEnv (zV v (fun m => ρ (m - 2))) k a ∘ g = zV (snoc v a) ρ := by
    funext n; dsimp only [Function.comp_apply, updateEnv, zV, g]
    by_cases hnk : n < k
    · have h1 : n < k + 1 := by omega
      have h2 : n ≠ k := by omega
      simp [h1, h2, hnk, snoc]
    · by_cases hek : n = k
      · subst hek; simp [snoc]
      · have h1 : ¬ (n < k + 1) := by omega
        have h2 : n + 1 ≠ k := by omega
        have h3 : ¬ (n + 1 < k) := by omega
        have h4 : n + 1 - k - 2 = n - (k + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, h4]
  rw [heq]
private theorem j6 {N : sZ} {k : ℕ} {Q : (fV (k + 1)) → Prop}
    (hQ : jc N Q) :
    jc N (fun v : fV k => ∃ a ∈ N, Q (snoc v a)) :=
  j8 (q5 (jG (q5 hQ))) fun _ _ =>
    ⟨fun h => Classical.byContradiction fun hn => h fun a ha hq => hn ⟨a, ha, hq⟩,
      fun ⟨a, ha, hq⟩ h => h a ha hq⟩
private theorem jr {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i : Fin k) {Q : (fV (k + 1)) → Prop} (hQ : jc N Q) :
    jc N (fun v : fV k => ∀ a ∈ v i, Q (snoc v a)) := by
  have hm : jc N (fun w : fV (k + 1) => w (last k) ∈ w i.castSucc) := ju hN.1 (last k) i.castSucc
  refine j8 (jG (jp hm hQ)) fun v hv => ?_
  simp only [snoc_last, snoc_castSucc]
  exact ⟨fun h a ha => h a (hN.2.1 (v i) (hv i) a ha) ha, fun h a _ ha => h a ha⟩
private theorem jX {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i : Fin k) {Q : (fV (k + 1)) → Prop} (hQ : jc N Q) :
    jc N (fun v : fV k => ∃ a ∈ v i, Q (snoc v a)) := by
  have hm : jc N (fun w : fV (k + 1) => w (last k) ∈ w i.castSucc) := ju hN.1 (last k) i.castSucc
  refine j8 (j6 (j1 hm hQ)) fun v hv => ?_
  simp only [snoc_last, snoc_castSucc]
  exact ⟨fun ⟨a, _, ha, hq⟩ => ⟨a, ha, hq⟩,
    fun ⟨a, ha, hq⟩ => ⟨a, hN.2.1 (v i) (hv i) a ha, ha, hq⟩⟩
private theorem j9 {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    {c : zZ} (hc : c ∈ N) {Q : (fV (k + 1)) → Prop} (hQ : jc N Q) :
    jc N (fun v : fV k => ∀ a ∈ c, Q (snoc v a)) :=
  j8 (jG (jp (jx hc (last k)) hQ)) fun v _ => by
    simp only [snoc_last]; exact ⟨fun h a ha => h a (hN.2.1 c hc a ha) ha, fun h a _ ha => h a ha⟩
private theorem j4 {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    {c : zZ} (hc : c ∈ N) {Q : (fV (k + 1)) → Prop} (hQ : jc N Q) :
    jc N (fun v : fV k => ∃ a ∈ c, Q (snoc v a)) :=
  j8 (j6 (j1 (jx hc (last k)) hQ)) fun v _ => by
    simp only [snoc_last]
    exact ⟨fun ⟨a, _, ha, hq⟩ => ⟨a, ha, hq⟩, fun ⟨a, ha, hq⟩ => ⟨a, hN.2.1 c hc a ha, ha, hq⟩⟩
private theorem j3 {N : sZ} {k l : ℕ} (g : Fin k → Fin l)
    {Q : (fV k) → Prop} (hQ : jc N Q) :
    jc N (fun v : fV l => Q (fun i => v (g i))) := by
  rcases hQ with ⟨ψ, σ, hσ, hψ⟩
  let emb : ℕ → ℕ := fun n => if n < k then l + n else l + k + (n - k)
  have q3M : Function.Injective emb := by
    intro a b h; dsimp only [emb] at h; split_ifs at h <;> omega
  have q1a : jc N (fun w : fV (l + k) => Q (fun i : Fin k => w ⟨l + i.1, by omega⟩)) := by
    refine ⟨y6 emb ψ, σ, hσ, fun w hw => ?_⟩
    dsimp only; rw [hψ (fun i => w ⟨l + i.1, by omega⟩) (fun _ => hw _), zA q3M]
    have heq : zV w σ ∘ emb = zV (fun i : Fin k => w ⟨l + i.1, by omega⟩) σ := by
      funext n; dsimp only [Function.comp_apply, zV, emb]
      by_cases hn : n < k
      · have hlt : l + n < l + k := by omega
        simp [hn, hlt]
      · have hlt : ¬ (l + k + (n - k) < l + k) := by omega
        have qt : l + k + (n - k) - (l + k) = n - k := by omega
        simp [hn, hlt, qt]
    rw [heq]
  have ul : ∀ d : ℕ, ∀ m : ℕ, m + d = k → jc N (fun w : fV (l + m) => Q (fun i : Fin k =>
          if hi : i.1 < m then w ⟨l + i.1, by omega⟩ else w ⟨(g i).1, by omega⟩)) := by
    intro d
    induction d with
    | zero =>
      intro m hm; subst hm
      refine j8 q1a fun w _ => ?_
      have : (fun i : Fin m => w ⟨l + i.1, by omega⟩) =
          (fun i : Fin m => if hi : i.1 < m then w ⟨l + i.1, by omega⟩
            else w ⟨(g i).1, by omega⟩) := by funext i; simp [i.2]
      exact iff_of_eq (congrArg Q this)
    | succ d ihd =>
      intro m hm
      have ub : m < k := by omega
      have u1 : jc N (fun w : Fin ((l + m) + 1) → zZ => Q (fun i : Fin k =>
            if hi : i.1 < m + 1 then w ⟨l + i.1, by omega⟩
            else w ⟨(g i).1, by have := (g i).2; omega⟩)) := by
        rcases ihd (m + 1) (by omega) with ⟨θ, τ, hτ, hθ⟩
        refine ⟨θ, τ, hτ, fun w hw => (hθ (fun j => w ⟨j.1, by omega⟩) (fun _ => hw _)).trans ?_⟩
        refine qQ θ fun n _ => ?_
        dsimp only [zV]
        by_cases h1 : n < l + (m + 1)
        · have h2 : n < l + m + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ n < l + m + 1 := by omega
          have h3 : n - (l + (m + 1)) = n - (l + m + 1) := by omega
          simp [h1, h2, h3]
      have q2N := qO ⟨σ 0, hσ 0⟩ (last (l + m))
        ⟨(g ⟨m, ub⟩).1, by have := (g ⟨m, ub⟩).2; omega⟩
      refine j8 (j6 (j1 q2N u1)) fun w hw => ?_
      have q1G : ∀ (a : zZ), a = w ⟨(g ⟨m, ub⟩).1, by have := (g ⟨m, ub⟩).2; omega⟩ →
          (fun i : Fin k => if hi : i.1 < m + 1 then
              @snoc (l + m) (fun _ => zZ) w a ⟨l + i.1, by omega⟩
            else @snoc (l + m) (fun _ => zZ) w a ⟨(g i).1, by have := (g i).2; omega⟩) =
          (fun i : Fin k => if hi : i.1 < m then w ⟨l + i.1, by omega⟩
            else w ⟨(g i).1, by omega⟩) := by
        intro a ha; funext i
        by_cases him : i.1 < m
        · have h1 : i.1 < m + 1 := by omega
          have h2 : l + i.1 < l + m := by omega
          simp [him, h1, snoc, h2]
        · by_cases hie : i.1 = m
          · have h1 : i.1 < m + 1 := by omega
            have hgi : g i = g ⟨m, ub⟩ := congrArg g (Fin.ext hie)
            have hsn : @snoc (l + m) (fun _ => zZ) w a ⟨l + i.1, by omega⟩ = a := by
              have : (⟨l + i.1, by omega⟩ : Fin ((l + m) + 1)) = last (l + m) :=
                Fin.ext (by dsimp; omega)
              rw [this, snoc_last]
            rw [dif_pos h1, dif_neg him, hsn, ha]; exact congrArg w (Fin.ext (show (g ⟨m, ub⟩).1 =
              (g i).1 from congrArg Fin.val hgi.symm))
          · have h1 : ¬ (i.1 < m + 1) := by omega
            have h2 : (g i).1 < l + m := by have := (g i).2; omega
            simp [him, h1, snoc, h2]
      constructor
      · rintro ⟨a, _, ha, hq⟩
        have hlt : (g ⟨m, ub⟩).1 < l + m := by have := (g ⟨m, ub⟩).2; omega
        have ha' : a = w ⟨(g ⟨m, ub⟩).1, hlt⟩ := by simpa [snoc, hlt] using ha
        rwa [q1G a ha'] at hq
      · intro hq
        have hlt : (g ⟨m, ub⟩).1 < l + m := by have := (g ⟨m, ub⟩).2; omega
        refine ⟨w ⟨(g ⟨m, ub⟩).1, hlt⟩, hw _, by simp [snoc, hlt], ?_⟩
        rwa [q1G _ rfl]
  exact j8 (ul k 0 (Nat.zero_add k)) fun _ _ => Iff.rfl
private theorem ja {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) {Q : (fV 1) → Prop} (hQ : jc N Q) :
    a.sep (fun x => Q ![x]) ∈ N := by
  rcases hQ with ⟨φ, ρ, hρ, hφ⟩
  have q0y := (yS φ 0).1
    (hN.2.2 (separationAxiom φ 0) (inl (inr ⟨φ, 0, rfl⟩)))
    (fun n => ρ (n - 1)) (fun n => hρ _) a ha
  rcases q0y with ⟨vb, hvb, qg⟩
  have heq : vb = a.sep (fun x => Q ![x]) := by
    refine ZFSet.ext fun x => ?_
    rw [mem_sep]
    constructor
    · intro hxb
      have hxN : x ∈ N := hN.2.1 vb hvb x hxb; rcases (qg x hxN).1 hxb with ⟨hxa, ws⟩
      refine ⟨hxa, (hφ ![x] fun i => by cases i using Fin.cases with | zero => exact hxN | succ i
        => exact Fin.elim0 i).2 ?_⟩
      convert ws using 1; funext n; cases n <;> simp [zV, updateEnv]
    · rintro ⟨hxa, hqx⟩
      have hxN : x ∈ N := hN.2.1 a ha x hxa
      refine (qg x hxN).2 ⟨hxa, ?_⟩
      have ws := (hφ ![x] fun i => by cases i using Fin.cases with | zero => exact hxN | succ i =>
        exact Fin.elim0 i).1 hqx
      convert ws using 1; funext n; cases n <;> simp [zV, updateEnv]
  exact heq ▸ hvb
private theorem jH {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) {R : (fV 2) → Prop} (hR : jc N R)
    (vA : ∀ x ∈ a, ∀ y₁ ∈ N, ∀ y₂ ∈ N, R ![x, y₁] → R ![x, y₂] → y₁ = y₂) :
    ∃ b ∈ N, ∀ y : zZ, y ∈ b ↔ ∃ x ∈ a, y ∈ N ∧ R ![x, y] := by
  rcases hR with ⟨φ, ρ, hρ, hφ⟩
  have uJ : ∀ vx vy, updateEnv (updateEnv (fun n => ρ (n - 2)) 0 vx) 1 vy = zV ![vx, vy] ρ := by
    intro vx vy; funext n
    match n with
    | 0 => simp [updateEnv, zV]
    | 1 => simp [updateEnv, zV]
    | n + 2 => simp [updateEnv, zV]
  have kv : ∀ vx ∈ N, ∀ vy ∈ N,
      Satisfies N φ (updateEnv (updateEnv (fun n => ρ (n - 2)) 0 vx) 1 vy) ↔ R ![vx, vy] := by
    intro vx hvx vy hvy; rw [uJ]
    exact (hφ ![vx, vy] fun i => by cases i using Fin.cases with | zero => exact hvx | succ i =>
      cases i using Fin.cases with | zero => exact hvy | succ j => exact Fin.elim0 j).symm
  have q3n := (yN φ (show (0 : ℕ) ≠ 1 by omega)).1
    (hN.2.2 (replacementAxiom φ 0 1) (inr ⟨φ, 0, 1, by omega, rfl⟩))
    (fun n => ρ (n - 2)) (fun n => hρ _) a ha
    (fun vx hvx hxa vy₁ hvy₁ h₁ vy₂ hvy₂ h₂ =>
      vA vx hxa vy₂ hvy₂ vy₁ hvy₁ ((kv vx hvx vy₂ hvy₂).1 h₂)
        ((kv vx hvx vy₁ hvy₁).1 h₁))
  rcases q3n with ⟨vb, hvb, qg⟩
  refine ⟨vb, hvb, fun vy => ?_⟩
  constructor
  · intro q1U
    have hvy : vy ∈ N := hN.2.1 vb hvb vy q1U; rcases (qg vy hvy).1 q1U with ⟨vx, hvx, hxa, ws⟩
    exact ⟨vx, hxa, hvy, (kv vx hvx vy hvy).1 ws⟩
  · rintro ⟨vx, hxa, hvy, hr⟩
    have hvx : vx ∈ N := hN.2.1 a ha vx hxa
    exact (qg vy hvy).2 ⟨vx, hvx, hxa, (kv vx hvx vy hvy).2 hr⟩
private theorem jJ {N : sZ} (hN : IsTransitiveZFModel N) :
    (∅ : zZ) ∈ N := by
  rcases hN.1 with ⟨e, he⟩
  rcases jt.1
    (hN.2.2 emptyAxiom (inl (inl (inr (inl rfl)))) (fun _ => e) fun _ => he)
    with ⟨z, hz, h⟩
  have : z = ∅ := by
    refine ZFSet.ext fun w => ⟨fun hw => ?_, fun hw => elim (notMem_empty w hw)⟩
    have hwN := hN.2.1 z hz w hw; exact elim (h w hwN (by simpa [Satisfies, updateEnv] using hw))
  exact this ▸ hz
private theorem k2 {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (ha : a ∈ N) (hb : b ∈ N) : ({a, b} : zZ) ∈ N := by
  have hp := hN.2.2 pairAxiom (inl (inl (inr (inr (inl rfl)))))
    (fun _ => a) (fun _ => ha) a ha b hb
  rcases jt.1 hp with ⟨p, hpN, h⟩
  have : p = {a, b} := by
    refine ZFSet.ext fun z => ?_
    rw [mem_pair]
    constructor
    · intro hzp
      have hzN := hN.2.1 p hpN z hzp
      have hd := qy.1 ((q3.1 (h z hzN)).1
        (by simpa [Satisfies, updateEnv] using hzp))
      simpa [Satisfies, updateEnv] using hd
    · intro q1u
      have hzN : z ∈ N := by rcases q1u with rfl | rfl <;> assumption
      have := (q3.1 (h z hzN)).2 (qy.2
        (by simpa [Satisfies, updateEnv] using q1u))
      simpa [Satisfies, updateEnv] using this
  exact this ▸ hpN
private theorem q0 {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) : ({a} : zZ) ∈ N := by
  rw [← pair_eq_singleton]; exact k2 hN ha ha
private theorem jD {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (ha : a ∈ N) (hb : b ∈ N) : pair a b ∈ N :=
  k2 hN (q0 hN ha) (k2 hN ha hb)
private theorem jh {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (h : pair a b ∈ N) : a ∈ N ∧ b ∈ N := by
  have h1 : ({a, b} : zZ) ∈ N := hN.2.1 _ h _ (mem_pair.2 (inr rfl))
  exact ⟨hN.2.1 _ h1 _ (mem_pair.2 (inl rfl)), hN.2.1 _ h1 _ (mem_pair.2 (inr rfl))⟩
private theorem zz {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) : sUnion a ∈ N := by
  have hu := hN.2.2 unionAxiom (inl (inl (inr (inr (inr (inl rfl))))))
    (fun _ => a) (fun _ => ha) a ha
  rcases jt.1 hu with ⟨u, huN, h⟩
  have : u = sUnion a := by
    refine ZFSet.ext fun z => ?_
    rw [mem_sUnion]
    constructor
    · intro hzu
      have hzN := hN.2.1 u huN z hzu
      rcases jt.1 ((q3.1 (h z hzN)).1
        (by simpa [Satisfies, updateEnv] using hzu)) with ⟨y, _, hc⟩
      rcases jd.1 hc with ⟨hya, hzy⟩
      exact ⟨y, by simpa [Satisfies, updateEnv] using hya,
        by simpa [Satisfies, updateEnv] using hzy⟩
    · rintro ⟨y, hya, hzy⟩
      have hyN := hN.2.1 a ha y hya; have hzN := hN.2.1 y hyN z hzy
      have hex : Satisfies N (.ex 3 (.conj (.mem 3 0) (.mem 2 3)))
          (updateEnv (updateEnv (updateEnv (fun _ => a) 0 a) 1 u) 2 z) :=
        jt.2 ⟨y, hyN, jd.2
          ⟨by simpa [Satisfies, updateEnv] using hya,
            by simpa [Satisfies, updateEnv] using hzy⟩⟩
      simpa [Satisfies, updateEnv] using (q3.1 (h z hzN)).2 hex
  exact this ▸ huN
private theorem kG {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (ha : a ∈ N) (hb : b ∈ N) : a ∪ b ∈ N := by
  have : a ∪ b = sUnion {a, b} := by
    refine ZFSet.ext fun z => by simp
  rw [this]; exact zz hN (k2 hN ha hb)
private theorem kd {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (ha : a ∈ N) (hb : b ∈ N) : insert a b ∈ N := by
  have : insert a b = ({a} : zZ) ∪ b := by
    refine ZFSet.ext fun z => by simp
  rw [this]; exact kG hN (q0 hN ha) hb
private def xc (N : sZ) (a : zZ) : zZ := (powerset a).sep (· ∈ N)
private theorem jq {N : sZ} {a z : zZ} :
    z ∈ xc N a ↔ z ⊆ a ∧ z ∈ N := by
  simp [xc, mem_sep, mem_powerset]
private theorem z9 {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) : xc N a ∈ N := by
  have hp := hN.2.2 powersetAxiom
    (inl (inl (inr (inr (inr (inr (inl rfl)))))))
    (fun _ => a) (fun _ => ha) a ha
  rcases jt.1 hp with ⟨p, hpN, h⟩
  have : p = xc N a := by
    refine ZFSet.ext fun z => ?_
    rw [jq]
    constructor
    · intro hzp
      have hzN := hN.2.1 p hpN z hzp
      refine ⟨fun w hwz => ?_, hzN⟩
      have hwN := hN.2.1 z hzN w hwz
      have kM := (q3.1 (h z hzN)).1 (by simpa [Satisfies, updateEnv] using hzp)
      simpa [Satisfies, updateEnv] using
        kM w hwN (by simpa [Satisfies, updateEnv] using hwz)
    · rintro ⟨hza, hzN⟩
      have qt : Satisfies N (.all 3 (.imp (.mem 3 2) (.mem 3 0)))
          (updateEnv (updateEnv (updateEnv (fun _ => a) 0 a) 1 p) 2 z) := by
        intro w _ hwz
        have q3A : w ∈ z := by simpa [Satisfies, updateEnv] using hwz
        simpa [Satisfies, updateEnv] using hza q3A
      simpa [Satisfies, updateEnv] using (q3.1 (h z hzN)).2 qt
  exact this ▸ hpN
private theorem jL {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j : Fin k) : jc N (fun v : fV k => v i ⊆ v j) :=
  j8 (jr hN i (ju hN.1 (last k) j.castSucc)) fun _ _ =>
    ⟨fun h z hz => by simpa only [snoc_last, snoc_castSucc] using h z hz,
      fun h z hz => by simpa only [snoc_last, snoc_castSucc] using h hz⟩
private theorem xX {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j r : Fin k) : jc N (fun v : fV k => v r = {v i, v j}) := by
  have h1 := jr hN r (qJ
    (qO hN.1 (last k) i.castSucc) (qO hN.1 (last k) j.castSucc))
  have h2 := j1 (ju hN.1 i r) (ju hN.1 j r)
  refine j8 (j1 h1 h2) fun v _ => ?_
  constructor
  · rintro ⟨ha, hi, hj⟩
    refine ZFSet.ext fun z => ⟨fun hz => mem_pair.2 ?_,
      fun hz => (mem_pair.1 hz).elim (fun h => h ▸ hi) (fun h => h ▸ hj)⟩
    simpa only [snoc_last, snoc_castSucc] using ha z hz
  · intro hr
    rw [hr]
    refine ⟨fun z hz => ?_, mem_pair.2 (inl rfl), mem_pair.2 (inr rfl)⟩
    simpa only [snoc_last, snoc_castSucc] using mem_pair.1 hz
private theorem jm {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j r : Fin k) : jc N (fun v : fV k => v r = pair (v i) (v j)) := by
  have h := j6 (k := k) (j6 (k := k + 1) (j1
    (j1
      (xX hN i.castSucc.castSucc i.castSucc.castSucc (last k).castSucc)
      (xX hN i.castSucc.castSucc j.castSucc.castSucc (last (k + 1))))
    (xX hN (last k).castSucc (last (k + 1)) r.castSucc.castSucc)))
  refine j8 h fun v hv => ?_
  constructor
  · rintro ⟨s₁, _, s₂, _, ⟨hs₁, hs₂⟩, hr⟩
    simp only [snoc_castSucc, snoc_last, pair_eq_singleton] at hs₁ hs₂ hr; rw [hr, hs₁, hs₂]; rfl
  · intro hr
    refine ⟨{v i}, q0 hN (hv i), {v i, v j}, k2 hN (hv i) (hv j), ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [snoc_castSucc, snoc_last, pair_eq_singleton]
    · simp only [snoc_castSucc, snoc_last]
    · simp only [snoc_castSucc, snoc_last]; exact hr
private theorem q2 {N : sZ} (hN : IsTransitiveZFModel N)
    {a b : zZ} (ha : a ∈ N) (hb : b ∈ N) : a.prod b ∈ N := by
  have hu := kG hN ha hb; have hp1 := z9 hN hu; have hp2 := z9 hN hp1
  have kn : jc N (fun v : fV 1 => ∃ x ∈ a, ∃ y ∈ b, v 0 = pair x y) :=
    j4 hN ha (j4 hN hb (jm hN 1 2 0))
  have hs := ja hN hp2 kn
  have heq : (xc N (xc N (a ∪ b))).sep
      (fun z => ∃ x ∈ a, ∃ y ∈ b, z = pair x y) = a.prod b := by
    refine ZFSet.ext fun z => ?_
    simp only [mem_sep, jq, mem_prod]
    refine ⟨fun h => h.2, ?_⟩
    rintro ⟨x, hxa, y, hyb, rfl⟩; have hxN := hN.2.1 a ha x hxa; have hyN := hN.2.1 b hb y hyb
    refine ⟨⟨?_, jD hN hxN hyN⟩, x, hxa, y, hyb, rfl⟩
    intro w hw; rw [jq]
    rcases mem_pair.1 hw with rfl | rfl
    · exact ⟨fun u hu => mem_union.2 (inl ((mem_singleton.1 hu) ▸ hxa)), q0 hN hxN⟩
    · refine ⟨fun u hu => ?_, k2 hN hxN hyN⟩
      rcases mem_pair.1 hu with rfl | rfl
      · exact mem_union.2 (inl hxa)
      · exact mem_union.2 (inr hyb)
  exact heq ▸ hs
private theorem zq {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i : Fin k) : jc N (fun v : fV k => (v i).IsOrdinal) := by
  have htr : ∀ {m : ℕ} (j : Fin m), jc N (fun v : fV m => (v j).IsTransitive) :=
    fun j => j8 (jr hN j (jL hN (last _) j.castSucc))
      fun _ _ => forall₂_congr fun _ _ => by simp only [snoc_last, snoc_castSucc]
  refine j8 (j1 (htr i) (jr hN i (htr (last k)))) fun v _ => ?_
  rw [isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr_right fun _ => forall₂_congr fun _ _ =>
    by simp only [snoc_last]
private theorem y8 {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j f : Fin k) : jc N (fun v : fV k => IsFunc (v i) (v j) (v f)) := by
  have qt : jc N (fun v : fV k => ∀ z ∈ v f, ∃ a ∈ v i, ∃ b ∈ v j, z = pair a b) :=
    j8 (jr hN f (jX hN i.castSucc (jX hN j.castSucc.castSucc
      (jm hN (last (k + 1)).castSucc (last (k + 2))
        (last k).castSucc.castSucc)))) fun _ _ =>
      forall₂_congr fun _ _ => by simp only [snoc_last, snoc_castSucc]
  have q02 : ∀ {m : ℕ} (a b g : Fin m), jc N (fun v : fV m => pair (v a) (v b) ∈ v g) :=
    fun a b g => j8 (j6 (j1
      (jm hN a.castSucc b.castSucc (last _))
      (ju hN.1 (last _) g.castSucc))) fun v hv =>
      ⟨fun ⟨_, _, hp, hm⟩ => by
          simp only [snoc_last, snoc_castSucc] at hp hm; exact hp ▸ hm,
        fun hm => ⟨_, jD hN (hv a) (hv b),
          by simp only [snoc_last, snoc_castSucc],
          by simpa only [snoc_last, snoc_castSucc] using hm⟩⟩
  have fy := jr hN i (jX hN j.castSucc (j1
      (q02 (last k).castSucc (last (k + 1)) f.castSucc.castSucc)
      (jr hN j.castSucc.castSucc (jp
        (q02 (last k).castSucc.castSucc (last (k + 2)) f.castSucc.castSucc.castSucc)
        (qO hN.1 (last (k + 2)) (last (k + 1)).castSucc)))))
  have fg : jc N (fun v : fV k => ∀ a ∈ v i, ∃ b ∈ v j, pair a b ∈ v f ∧
        ∀ b' ∈ v j, pair a b' ∈ v f → b' = b) :=
    j8 fy fun _ _ => forall₂_congr fun _ _ => by simp only [snoc_last, snoc_castSucc]
  refine j8 (j1 qt fg) fun v _ => ?_
  dsimp only [IsFunc]; rw [subset_def]
  have q0s : (∀ z ∈ v f, ∃ a ∈ v i, ∃ b ∈ v j, z = pair a b) ↔ ∀ z ∈ v f, z ∈ (v i).prod (v j) :=
    forall₂_congr fun _ _ => mem_prod.symm
  rw [q0s]
  refine and_congr_right fun hpr => forall₂_congr fun a _ => ?_
  constructor
  · rintro ⟨b, _, hbf, hun⟩
    refine ⟨b, hbf, fun b' hb' => ?_⟩
    rcases mem_prod.1 (hpr _ hb') with ⟨a₁, _, b₁, hb₁, heq⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact hun b' hb₁ hb'
  · rintro ⟨b, hbf, hun⟩
    rcases mem_prod.1 (hpr _ hbf) with ⟨a₁, _, b₁, hb₁, heq⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨b, hb₁, hbf, fun b' _ hb' => hun b' hb'⟩
private def j7 : eZ
  | 0 => ∅
  | n + 1 => insert (j7 n) (j7 n)
private theorem qD : ∀ n : ℕ, j7 n = (n : Ordinal.{0}).toZFSet
  | 0 => by simp [j7]
  | n + 1 => by
    have h1 : ((n + 1 : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := Nat.cast_succ n
    rw [j7, qD n, h1, Ordinal.toZFSet_add_one]
private theorem ys (n : ℕ) : (j7 n).IsOrdinal := by
  rw [qD]; exact ZFSet.isOrdinal_toZFSet _
private theorem jS {m n : ℕ} : j7 m ∈ j7 n ↔ m < n := by
  simp [qD]
private theorem jF {m n : ℕ} : j7 m = j7 n ↔ m = n := by
  rw [qD, qD, Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj]
private theorem jb {x : zZ} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = j7 n := by
  constructor
  · intro hx
    have hP : ∀ z ∈ (mk PSet.omega : zZ), ∃ n : ℕ, z = j7 n := by
      intro z hz
      induction z using Quotient.ind with
      | _ pz =>
        rcases ZFSet.mk_mem_iff.1 hz with ⟨⟨n⟩, heq⟩
        have q1c : ∀ r : ℕ, mk (PSet.ofNat r) = j7 r := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr => exact congrArg (fun u => insert u u) ihr
        exact ⟨n, (Quotient.sound heq).trans (q1c n)⟩
    exact hP x hx
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih
private theorem j2 (n : ℕ) : j7 n ∈ ZFSet.omega := jb.2 ⟨n, rfl⟩
private theorem wB : (ZFSet.omega : zZ).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isOrdinal]
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rcases jb.1 hx with ⟨n, rfl⟩
    rw [qD, Ordinal.mem_toZFSet_iff] at hy; rcases hy with ⟨a, ha, rfl⟩
    rcases Ordinal.lt_omega0.1 (lt_trans ha (Ordinal.natCast_lt_omega0 n)) with ⟨m, rfl⟩
    rw [← qD]; exact j2 m
  · rcases jb.1 hx with ⟨n, rfl⟩; exact ys n
private theorem vQ : (ZFSet.omega : zZ) = Ordinal.omega0.toZFSet := by
  refine ZFSet.ext fun x => ?_
  rw [jb, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, (qD n).symm⟩
  · rintro ⟨a, ha, rfl⟩
    rcases Ordinal.lt_omega0.1 ha with ⟨n, rfl⟩; exact ⟨n, (qD n).symm⟩
private theorem z2 {n : ℕ} {x : zZ} :
    x ∈ j7 n ↔ ∃ m < n, x = j7 m := by
  rw [qD, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Ordinal.lt_omega0.1 (lt_trans ha (Ordinal.natCast_lt_omega0 n)) with ⟨m, rfl⟩
    exact ⟨m, by exact_mod_cast ha, (qD m).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by exact_mod_cast hm, (qD m).symm⟩
private theorem jC {N : sZ} (hN : IsTransitiveZFModel N) :
    (ZFSet.omega : zZ) ∈ N := by
  have he := jJ hN
  rcases jt.1
    (hN.2.2 infinityAxiom
      (inl (inl (inr (inr (inr (inr (inr (inl rfl))))))))
      (fun _ => ∅) fun _ => he) with ⟨w, hwN, hc⟩
  rcases jd.1 hc with ⟨h0, fu⟩
  have hew : (∅ : zZ) ∈ w := by
    rcases jt.1 h0 with ⟨e, heN, hec⟩; rcases jd.1 hec with ⟨hem, q1o⟩
    have : e = ∅ := by
      refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => elim (notMem_empty z hz)⟩
      exact elim (q1o z (hN.2.1 e heN z hz) (by simpa [Satisfies, updateEnv] using hz))
    rw [← this]; simpa [Satisfies, updateEnv] using hem
  have hsw : ∀ x ∈ w, insert x x ∈ w := by
    intro x hxw; have hxN := hN.2.1 w hwN x hxw
    rcases jt.1 (fu x hxN (by simpa [Satisfies, updateEnv] using hxw))
      with ⟨s, hsN, hsc⟩
    rcases jd.1 hsc with ⟨hsw, q0e⟩
    have : s = insert x x := by
      refine ZFSet.ext fun z => ?_
      rw [mem_insert_iff]
      constructor
      · intro hzs
        have hd := qy.1 ((q3.1 (q0e z (hN.2.1 s hsN z hzs))).1
          (by simpa [Satisfies, updateEnv] using hzs))
        have hd' : z ∈ x ∨ z = x := by simpa [Satisfies, updateEnv] using hd
        exact hd'.symm
      · intro hzx
        have hzN : z ∈ N := hzx.elim (fun h => h ▸ hxN) (fun h => hN.2.1 x hxN z h)
        have hd : Satisfies N (.disj (.mem 3 1) (.eq 3 1))
            (updateEnv (updateEnv (updateEnv (updateEnv (fun _ => ∅) 0 w) 1 x) 2 s) 3 z) :=
          qy.2 (by simpa [Satisfies, updateEnv] using hzx.symm)
        simpa [Satisfies, updateEnv] using (q3.1 (q0e z hzN)).2 hd
    rw [← this]; simpa [Satisfies, updateEnv] using hsw
  have qt : ZFSet.omega ⊆ w := by
    have q1c : ∀ n : ℕ, j7 n ∈ w := fun n => Nat.rec hew (fun _ ih => hsw _ ih) n
    intro x hx; rcases jb.1 hx with ⟨n, rfl⟩; exact q1c n
  let g9 : zZ → Prop := fun α => α.IsOrdinal ∧ (α = ∅ ∨ ∃ β ∈ α, α = insert β β) ∧
      ∀ γ ∈ α, γ = ∅ ∨ ∃ β ∈ γ, γ = insert β β
  have vf : ∀ {m : ℕ} (b a : Fin m),
      jc N (fun v : fV m => v a = insert (v b) (v b)) := fun {m} b a =>
    j8 (j1
      (j1 (ju hN.1 b a) (jL hN b a))
      (jr hN a (qJ
        (qO hN.1 (last m) b.castSucc)
        (ju hN.1 (last m) b.castSucc)))) fun u _ => by
      constructor
      · rintro ⟨⟨hb, hsb⟩, ha⟩
        refine ZFSet.ext fun z => ⟨fun hz => mem_insert_iff.2 ?_,
          fun hz => (mem_insert_iff.1 hz).elim (fun h => h ▸ hb) (fun h => hsb h)⟩
        simpa only [snoc_last, snoc_castSucc] using ha z hz
      · intro h; rw [h]
        refine ⟨⟨mem_insert_iff.2 (inl rfl),
            fun _ hz => mem_insert_iff.2 (inr hz)⟩, fun z hz => ?_⟩
        simpa only [snoc_last, snoc_castSucc] using mem_insert_iff.1 hz
  have q2u : ∀ {m : ℕ} (j : Fin m),
      jc N (fun v : fV m => v j = ∅ ∨ ∃ β ∈ v j, v j = insert β β) :=
    fun {m} j => j8 (qJ (jn he j)
      (jX hN j (vf (last m) j.castSucc))) fun _ _ =>
      or_congr_right (exists_congr fun _ => and_congr_right fun _ =>
        by simp only [snoc_last, snoc_castSucc])
  have kn : jc N (fun v : fV 1 => g9 (v 0)) := j8 (j1 (zq hN 0)
      (j1 (q2u 0) (jr hN 0 (q2u (last 1)))))
      fun _ _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => by simp only [snoc_last]
  have q0y := ja hN hwN kn
  have heq : w.sep (fun x => g9 (![x] 0)) = ZFSet.omega := by
    refine ZFSet.ext fun x => ?_
    rw [mem_sep]
    constructor
    · intro hxs
      simp only [Matrix.cons_val_zero] at hxs; rcases hxs with ⟨_, x9, q03, kM⟩; by_contra hnw
      have hle : Ordinal.omega0 ≤ x.rank := by
        by_contra hlt
        rcases Ordinal.lt_omega0.1 (lt_of_not_ge hlt) with ⟨n, hn⟩
        apply hnw
        rw [← x9.toZFSet_rank_eq, hn, ← qD]; exact j2 n
      have f0 : Ordinal.omega0.toZFSet = ∅ ∨
          ∃ β ∈ Ordinal.omega0.toZFSet, Ordinal.omega0.toZFSet = insert β β := by
        rcases lt_or_eq_of_le hle with hlt | heq'
        · refine kM _ ?_
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
        · have : Ordinal.omega0.toZFSet = x := by rw [← x9.toZFSet_rank_eq, heq']
          rwa [this]
      rw [← vQ] at f0
      rcases f0 with q1o | ⟨β, hβ, hβeq⟩
      · exact notMem_empty ∅ (q1o ▸ ZFSet.omega_zero)
      · have h1 := ZFSet.omega_succ hβ
        rw [← hβeq] at h1; exact ZFSet.mem_irrefl _ h1
    · intro hxw
      have hfo : ∀ z ∈ (ZFSet.omega : zZ), z = ∅ ∨ ∃ β ∈ z, z = insert β β := by
        intro z hz; rcases jb.1 hz with ⟨k, rfl⟩
        cases k with
        | zero => exact inl rfl
        | succ k => exact inr ⟨j7 k, mem_insert_iff.2 (inl rfl), rfl⟩
      exact ⟨qt hxw, wB.mem hxw, hfo x hxw, fun γ hγ => hfo γ (wB.mem_trans hγ hxw)⟩
  exact heq ▸ q0y
private theorem jQ {N : sZ} (hN : IsTransitiveZFModel N) (n : ℕ) :
    j7 n ∈ N :=
  hN.2.1 ZFSet.omega (jC hN) (j7 n) (j2 n)
private theorem yB {N : sZ} (hN : IsTransitiveZFModel N) : zfTwo ∈ N :=
  k2 hN (jJ hN) (q0 hN (jJ hN))
private def qq (N : sZ) (α : zZ) : zZ := (vonNeumann α.rank).sep (· ∈ N)
private theorem jw {N : sZ} {α x : zZ} :
    x ∈ qq N α ↔ x.rank < α.rank ∧ x ∈ N := by
  simp [qq, mem_sep, mem_vonNeumann]
private theorem yu {N : sZ} (hN : IsTransitiveZFModel N)
    (α : zZ) : (qq N α).IsTransitive := by
  intro x hx y hy; rw [jw] at hx ⊢; exact ⟨lt_trans (rank_lt_of_mem hy) hx.1, hN.2.1 x hx.2 y hy⟩
private def vd (N : sZ) (α f : zZ) : Prop := α.IsOrdinal ∧ (∀ z ∈ f, ∃ ξ ∈ α, ∃ w, z = pair ξ w) ∧
  (∀ ξ ∈ α, ∃ w, pair ξ w ∈ f ∧ ∀ w', pair ξ w' ∈ f → w' = w) ∧
  ∀ ξ ∈ α, ∀ w, pair ξ w ∈ f → ∀ x ∈ N, x ∈ w ↔ ∃ ζ ∈ ξ, ∃ u, pair ζ u ∈ f ∧ x ⊆ u
private theorem je {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j g : Fin k) :
    jc N (fun v : fV k => pair (v i) (v j) ∈ v g) :=
  j8 (j6 (j1
    (jm hN i.castSucc j.castSucc (last k))
    (ju hN.1 (last k) g.castSucc))) fun v hv =>
    ⟨fun ⟨_, _, hp, hm⟩ => by
        simp only [snoc_last, snoc_castSucc] at hp hm; exact hp ▸ hm,
      fun hm => ⟨_, jD hN (hv i) (hv j),
        by simp only [snoc_last, snoc_castSucc],
        by simpa only [snoc_last, snoc_castSucc] using hm⟩⟩
private theorem vc {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 2 => vd N (v 0) (v 1)) := by
  have hc1 := zq hN (k := 2) 0
  have hc2 : jc N (fun v : fV 2 => ∀ z ∈ v 1, ∃ ξ ∈ v 0, ∃ w ∈ N, z = pair ξ w) :=
    jr hN 1 (jX hN 0 (j6 (jm hN 3 4 2)))
  have hc3 : jc N (fun v : fV 2 => ∀ ξ ∈ v 0, ∃ w ∈ N, pair ξ w ∈ v 1 ∧
        ∀ w' ∈ N, pair ξ w' ∈ v 1 → w' = w) :=
    jr hN 0 (j6 (j1 (je hN 2 3 1)
      (jG (jp (je hN 2 4 1) (qO hN.1 4 3)))))
  have hc4 : jc N (fun v : fV 2 => ∀ ξ ∈ v 0, ∀ w ∈ N, pair ξ w ∈ v 1 →
        ∀ x ∈ N, x ∈ w ↔ ∃ ζ ∈ ξ, ∃ u ∈ N, pair ζ u ∈ v 1 ∧ x ⊆ u) :=
    jr hN 0 (jG (jp (je hN 2 3 1)
      (jG (z8 (ju hN.1 4 3)
        (jX hN 2 (j6 (j1
          (je hN 5 6 1) (jL hN 4 6))))))))
  refine j8 (j1 hc1 (j1 hc2 (j1 hc3 hc4))) fun v hv => ?_
  have hwN : ∀ {a b}, pair a b ∈ v 1 → b ∈ N := fun hm => (jh hN (hN.2.1 (v 1) (hv 1) _ hm)).2
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun z hz => exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, (jh hN (h ▸ hN.2.1 (v 1) (hv 1) z hz)).2, h⟩⟩
  · refine forall₂_congr fun ξ _ =>
      ⟨fun ⟨w, _, h1, h2⟩ => ⟨w, h1, fun w' hw' => h2 w' (hwN hw') hw'⟩,
        fun ⟨w, h1, h2⟩ => ⟨w, hwN h1, h1, fun w' _ hw' => h2 w' hw'⟩⟩
  · exact forall₂_congr fun _ _ => ⟨fun h w hw x hx => (h w (hwN hw) hw x hx).trans
          (exists_congr fun _ => and_congr_right fun _ =>
            ⟨fun ⟨u, _, hu, hs⟩ => ⟨u, hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨u, hwN hu, hu, hs⟩⟩),
        fun h w _ hw x hx => (h w hw x hx).trans
          (exists_congr fun _ => and_congr_right fun _ =>
            ⟨fun ⟨u, hu, hs⟩ => ⟨u, hwN hu, hu, hs⟩, fun ⟨u, _, hu, hs⟩ => ⟨u, hu, hs⟩⟩)⟩
private theorem zy {N : sZ} (hN : IsTransitiveZFModel N)
    {α f : zZ} (hfN : f ∈ N) (hf : vd N α f) :
    ∀ ξ ∈ α, ∀ w, pair ξ w ∈ f → w = qq N ξ := by
  intro ξ
  induction ξ using ZFSet.inductionOn with
  | _ ξ ih =>
    intro hξ w hwf
    have hwN := (jh hN (hN.2.1 f hfN _ hwf)).2; have hξord := hf.1.mem hξ
    refine ZFSet.ext fun x => ?_
    rw [jw]
    constructor
    · intro hxw
      have hxN := hN.2.1 w hwN x hxw
      rcases (hf.2.2.2 ξ hξ w hwf x hxN).1 hxw with ⟨ζ, hζ, u, huf, hxu⟩
      have hu := ih ζ hζ (hf.1.mem_trans hζ hξ) u huf; rw [hu] at hxu
      have hle : x.rank ≤ ζ.rank := ZFSet.rank_le_iff.2 fun y hy => (jw.1 (hxu hy)).1
      have hlt : ζ.rank < ξ.rank := (IsOrdinal.rank_lt_iff_mem (hξord.mem hζ) hξord).2 hζ
      exact ⟨lt_of_le_of_lt hle hlt, hxN⟩
    · rintro ⟨hlt, hxN⟩
      refine (hf.2.2.2 ξ hξ w hwf x hxN).2 ?_
      have hζ : x.rank.toZFSet ∈ ξ := by
        rw [← hξord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
      rcases hf.2.2.1 _ (hf.1.mem_trans hζ hξ) with ⟨u, huf, _⟩
      have hu := ih _ hζ (hf.1.mem_trans hζ hξ) u huf
      refine ⟨x.rank.toZFSet, hζ, u, huf, fun y hy => ?_⟩
      rw [hu, jw, rank_toZFSet]; exact ⟨rank_lt_of_mem hy, hN.2.1 x hxN y hy⟩
private theorem wQ {N : sZ} (hN : IsTransitiveZFModel N) :
    ∀ α ∈ N, α.IsOrdinal → ∃ f ∈ N, vd N α f := by
  intro α
  induction α using ZFSet.inductionOn with
  | _ α ih =>
    intro hα x9
    have kf : ∀ ξ ∈ α, qq N ξ ∈ N := by
      intro ξ hξ; have hξN := hN.2.1 α hα ξ hξ; have hξord := x9.mem hξ
      rcases ih ξ hξ hξN hξord with ⟨g, hgN, hg⟩
      have hR₁ := j6 (k := 2) (j1
        (j8 (j6 (j1 (jm hN 0 2 3)
          (jx hgN 3))) fun u hu =>
          ⟨fun ⟨_, _, hp, hm⟩ => hp ▸ hm, fun hm => ⟨_, jD hN (hu 0) (hu 2), rfl, hm⟩⟩)
        (jG (z8 (ju hN.1 3 1) (jL hN 3 2))))
      rcases jH hN hξN hR₁ (fun ζ hζ y₁ hy₁ y₂ hy₂ h₁ h₂ => by
        rcases h₁ with ⟨u₁, _, hu₁, he₁⟩; rcases h₂ with ⟨u₂, _, hu₂, he₂⟩
        have heq : u₁ = u₂ := (zy hN hgN hg ζ hζ u₁ hu₁).trans
          (zy hN hgN hg ζ hζ u₂ hu₂).symm
        refine ZFSet.ext fun z =>
          ⟨fun hz => (he₂ z (hN.2.1 y₁ hy₁ z hz)).2 (heq ▸ (he₁ z (hN.2.1 y₁ hy₁ z hz)).1 hz),
            fun hz => (he₁ z (hN.2.1 y₂ hy₂ z hz)).2
              (heq.symm ▸ (he₂ z (hN.2.1 y₂ hy₂ z hz)).1 hz)⟩) with ⟨b, hbN, hb⟩
      have hU := zz hN hbN
      have heq : sUnion b = qq N ξ := by
        refine ZFSet.ext fun x => ?_
        rw [mem_sUnion, jw]
        constructor
        · rintro ⟨y, hyb, hxy⟩
          rcases (hb y).1 hyb with ⟨ζ, hζ, hyN, u, _, huf, hyu⟩; have hxN := hN.2.1 y hyN x hxy
          have hxu : x ⊆ qq N ζ := zy hN hgN hg ζ hζ u huf ▸ (hyu x hxN).1 hxy
          have hle : x.rank ≤ ζ.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (hxu ht)).1
          exact ⟨lt_of_le_of_lt hle
            ((IsOrdinal.rank_lt_iff_mem (hξord.mem hζ) hξord).2 hζ), hxN⟩
        · rintro ⟨hlt, hxN⟩
          have hζ : x.rank.toZFSet ∈ ξ := by
            rw [← hξord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
          rcases hg.2.2.1 _ hζ with ⟨u, huf, _⟩; have hu := zy hN hgN hg _ hζ u huf
          have huN := (jh hN (hN.2.1 g hgN _ huf)).2
          refine ⟨xc N u, (hb _).2 ⟨x.rank.toZFSet, hζ, z9 hN huN,
            u, huN, huf, fun z hz => ⟨fun h => (jq.1 h).1,
              fun h => jq.2 ⟨h, hz⟩⟩⟩, jq.2 ⟨fun t ht => ?_, hxN⟩⟩
          rw [hu, jw, rank_toZFSet]; exact ⟨rank_lt_of_mem ht, hN.2.1 x hxN t ht⟩
      exact heq ▸ hU
    have hRf : jc N (fun v : fV 2 => ∃ g ∈ N, vd N (v 0) g ∧ ∃ w ∈ N,
          (∀ x ∈ N, x ∈ w ↔ ∃ ζ ∈ v 0, ∃ u ∈ N, pair ζ u ∈ g ∧ x ⊆ u) ∧
          v 1 = pair (v 0) w) :=
      j6 (j1
        (j3 ![0, 2] (vc hN))
        (j6 (j1
          (jG (z8 (ju hN.1 4 3)
            (jX hN 0 (j6 (j1
              (je hN 5 6 2) (jL hN 4 6))))))
          (jm hN 0 3 1))))
    have gq : ∀ ξ ∈ α, ∀ g ∈ N, vd N ξ g → ∀ w ∈ N,
        (∀ x ∈ N, x ∈ w ↔ ∃ ζ ∈ ξ, ∃ u ∈ N, pair ζ u ∈ g ∧ x ⊆ u) →
        w = qq N ξ := by
      intro ξ hξ g hgN hg w hwN hw; have hξord := x9.mem hξ
      refine ZFSet.ext fun x => ?_
      rw [jw]
      constructor
      · intro hxw
        have hxN := hN.2.1 w hwN x hxw; rcases (hw x hxN).1 hxw with ⟨ζ, hζ, u, _, huf, hxu⟩
        rw [zy hN hgN hg ζ hζ u huf] at hxu
        have hle : x.rank ≤ ζ.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (hxu ht)).1
        exact ⟨lt_of_le_of_lt hle
          ((IsOrdinal.rank_lt_iff_mem (hξord.mem hζ) hξord).2 hζ), hxN⟩
      · rintro ⟨hlt, hxN⟩
        refine (hw x hxN).2 ?_
        have hζ : x.rank.toZFSet ∈ ξ := by
          rw [← hξord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
        rcases hg.2.2.1 _ hζ with ⟨u, huf, _⟩; have huN := (jh hN (hN.2.1 g hgN _ huf)).2
        have hu := zy hN hgN hg _ hζ u huf
        refine ⟨x.rank.toZFSet, hζ, u, huN, huf, fun t ht => ?_⟩
        rw [hu, jw, rank_toZFSet]; exact ⟨rank_lt_of_mem ht, hN.2.1 x hxN t ht⟩
    rcases jH hN hα hRf (fun ξ hξ y₁ _ y₂ _ h₁ h₂ => by
      rcases h₁ with ⟨g₁, hg₁N, hg₁, w₁, hw₁N, hw₁, hy₁⟩
      rcases h₂ with ⟨g₂, hg₂N, hg₂, w₂, hw₂N, hw₂, hy₂⟩
      change y₁ = pair ξ w₁ at hy₁; change y₂ = pair ξ w₂ at hy₂
      rw [hy₁, hy₂, gq ξ hξ g₁ hg₁N hg₁ w₁ hw₁N hw₁, gq ξ hξ g₂ hg₂N hg₂ w₂ hw₂N hw₂])
      with ⟨f, hfN, hf⟩
    have vD : ∀ ξ w, pair ξ w ∈ f ↔ ξ ∈ α ∧ w = qq N ξ := by
      intro ξ w; rw [hf]
      constructor
      · rintro ⟨ξ', hξ', _, g, hgN, hg, w', q0x, hw', heq⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨hξ', gq ξ hξ' g hgN hg w q0x hw'⟩
      · rintro ⟨hξ, rfl⟩
        have hξN := hN.2.1 α hα ξ hξ; have hξord := x9.mem hξ; have hvN := kf ξ hξ
        rcases ih ξ hξ hξN hξord with ⟨g, hgN, hg⟩
        refine ⟨ξ, hξ, jD hN hξN hvN, g, hgN, hg, qq N ξ, hvN, fun x hx => ?_, rfl⟩
        rw [jw]
        constructor
        · rintro ⟨hlt, _⟩
          have hζ : x.rank.toZFSet ∈ ξ := by
            rw [← hξord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
          rcases hg.2.2.1 _ hζ with ⟨u, huf, _⟩; have huN := (jh hN (hN.2.1 g hgN _ huf)).2
          have q2n := zy hN hgN hg _ hζ u huf; rw [q2n] at huf
          exact ⟨x.rank.toZFSet, hζ, qq N x.rank.toZFSet, q2n ▸ huN, huf, fun t ht =>
            jw.2 ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem ht, hN.2.1 x hx t ht⟩⟩
        · rintro ⟨ζ, hζ, u, _, huf, hxu⟩
          rw [zy hN hgN hg ζ hζ u huf] at hxu
          have hle : x.rank ≤ ζ.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (hxu ht)).1
          exact ⟨lt_of_le_of_lt hle
            ((IsOrdinal.rank_lt_iff_mem (hξord.mem hζ) hξord).2 hζ), hx⟩
    refine ⟨f, hfN, x9, ?_, ?_, ?_⟩
    · intro z hz
      rcases (hf z).1 hz with ⟨ξ, hξ, _, _, _, _, w, _, _, hz'⟩; exact ⟨ξ, hξ, w, hz'⟩
    · intro ξ hξ
      exact ⟨qq N ξ, (vD ξ _).2 ⟨hξ, rfl⟩, fun w' hw' => ((vD ξ w').1 hw').2⟩
    · intro ξ hξ w hwf x hx
      rcases (vD ξ w).1 hwf with ⟨_, rfl⟩; rw [jw]; have hξord := x9.mem hξ
      constructor
      · rintro ⟨hlt, _⟩
        have hζ : x.rank.toZFSet ∈ ξ := by
          rw [← hξord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
        exact ⟨x.rank.toZFSet, hζ, qq N x.rank.toZFSet,
          (vD _ _).2 ⟨x9.mem_trans hζ hξ, rfl⟩, fun t ht =>
            jw.2 ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem ht, hN.2.1 x hx t ht⟩⟩
      · rintro ⟨ζ, hζ, u, huf, hxu⟩
        rcases (vD ζ u).1 huf with ⟨_, rfl⟩
        have hle : x.rank ≤ ζ.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (hxu ht)).1
        exact ⟨lt_of_le_of_lt hle
          ((IsOrdinal.rank_lt_iff_mem (hξord.mem hζ) hξord).2 hζ), hx⟩
private theorem xr {N : sZ} (hN : IsTransitiveZFModel N)
    {α : zZ} (hα : α ∈ N) (x9 : α.IsOrdinal) : qq N α ∈ N := by
  have hs := kd hN hα hα; have gK := ZFSet.isOrdinal_succ x9
  rcases wQ hN (insert α α) hs gK with ⟨f, hfN, hf⟩
  have qg : α ∈ insert α α := mem_insert_iff.2 (inl rfl); rcases hf.2.2.1 α qg with ⟨w, hwf, _⟩
  rw [← zy hN hfN hf α qg w hwf]; exact (jh hN (hN.2.1 f hfN _ hwf)).2
private theorem zj {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 2 => (v 0).IsOrdinal ∧ v 1 = qq N (v 0)) := by
  have h : jc N (fun v : fV 2 => (v 0).IsOrdinal ∧ ∃ s ∈ N, (v 0 ∈ s ∧ v 0 ⊆ s) ∧ s.IsOrdinal ∧
        ∃ f ∈ N, vd N s f ∧ pair (v 0) (v 1) ∈ f) :=
    j1 (zq hN 0) (j6 (j1
      (j1 (ju hN.1 0 2) (jL hN 0 2))
      (j1 (zq hN 2)
        (j6 (j1 (j3 ![2, 3] (vc hN))
          (je hN 0 1 3))))))
  refine j8 h fun v hv => and_congr_right fun x9 => ?_
  constructor
  · rintro ⟨s, _, ⟨hms, _⟩, _, f, hfN, hf, hpf⟩
    exact zy hN hfN hf (v 0) hms (v 1) hpf
  · intro hr
    rw [hr]; have hs := kd hN (hv 0) (hv 0); have gK := ZFSet.isOrdinal_succ x9
    rcases wQ hN _ hs gK with ⟨f, hfN, hf⟩
    have hm : v 0 ∈ insert (v 0) (v 0) := mem_insert_iff.2 (inl rfl)
    rcases hf.2.2.1 (v 0) hm with ⟨w, hwf, _⟩; rw [zy hN hfN hf (v 0) hm w hwf] at hwf
    exact ⟨insert (v 0) (v 0), hs, ⟨hm, fun z hz => mem_insert_iff.2 (inr hz)⟩,
      gK, f, hfN, hf, hwf⟩
private theorem wA {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 2 => (v 1).IsOrdinal ∧ v 0 ∈ qq N (v 1)) := by
  refine j8 (j6 (j1
    (j3 ![1, 2] (zj hN)) (ju hN.1 0 2))) fun v hv => ?_
  constructor
  · rintro ⟨w, _, ⟨ho, hw⟩, hm⟩
    simp only [snoc] at ho hw hm; exact ⟨ho, hw ▸ hm⟩
  · rintro ⟨ho, hm⟩; exact ⟨qq N (v 1), xr hN (hv 1) ho, ⟨ho, rfl⟩, hm⟩
private theorem ki {N : sZ} (hN : IsTransitiveZFModel N) :
    ∀ x ∈ N, x.rank.toZFSet ∈ N := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have f5 : jc N (fun u : fV 3 => u 1 = insert (u 2) (u 2)) := j8 (j1
        (j1 (ju hN.1 2 1) (jL hN 2 1))
        (jr hN 1 (qJ (qO hN.1 3 2) (ju hN.1 3 2))))
        fun u _ => ⟨fun ⟨⟨hm, hs⟩, ha⟩ => ZFSet.ext fun z =>
            ⟨fun hz => mem_insert_iff.2 (ha z hz),
              fun hz => (mem_insert_iff.1 hz).elim (fun h => h ▸ hm) (fun h => hs h)⟩,
          fun h => ⟨⟨h ▸ mem_insert_iff.2 (inl rfl), fun _ hz => h ▸ mem_insert_iff.2 (inr hz)⟩,
            fun _ hz => mem_insert_iff.1 (h ▸ hz)⟩⟩
    have hR : jc N (fun v : fV 2 => (v 1).IsOrdinal ∧ ∃ y ∈ v 1, v 1 = insert y y ∧
          (∃ w ∈ N, (y.IsOrdinal ∧ w = qq N y) ∧ v 0 ⊆ w) ∧
          ∀ β ∈ y, ¬ ∃ w ∈ N, (β.IsOrdinal ∧ w = qq N β) ∧ v 0 ⊆ w) :=
      j8 (j1 (zq hN 1) (jX hN 1 (j1
        f5
        (j1
          (j6 (j1 (j3 ![2, 3] (zj hN))
            (jL hN 0 3)))
          (jr hN 2 (q5 (j6 (j1
            (j3 ![3, 4] (zj hN)) (jL hN 0 4)))))))))
        fun v _ => by simp [snoc]
    have wx : ∀ z ∈ N, ∀ α ∈ N, (α.IsOrdinal ∧ ∃ y ∈ α, α = insert y y ∧
          (∃ w ∈ N, (y.IsOrdinal ∧ w = qq N y) ∧ z ⊆ w) ∧
          ∀ β ∈ y, ¬ ∃ w ∈ N, (β.IsOrdinal ∧ w = qq N β) ∧ z ⊆ w) ↔
        α = (z.rank + 1).toZFSet := by
      intro z hz α hα
      constructor
      · rintro ⟨x9, y, hy, rfl, ⟨_, _, ⟨hyo, rfl⟩, qt⟩, uf⟩
        have hle : z.rank ≤ y.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (qt ht)).1
        have heq : y.rank = z.rank := by
          refine le_antisymm ?_ hle
          by_contra hlt
          have hβ : z.rank.toZFSet ∈ y := by
            rw [← hyo.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact lt_of_not_ge hlt
          exact uf _ hβ ⟨qq N z.rank.toZFSet,
            xr hN (hN.2.1 y (hN.2.1 _ hα y hy) _ hβ) (ZFSet.isOrdinal_toZFSet _),
            ⟨ZFSet.isOrdinal_toZFSet _, rfl⟩, fun t ht => jw.2
              ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem ht, hN.2.1 z hz t ht⟩⟩
        rw [Ordinal.toZFSet_add_one, ← heq, hyo.toZFSet_rank_eq]
      · rintro rfl
        rw [Ordinal.toZFSet_add_one] at hα ⊢
        have hyN : z.rank.toZFSet ∈ N := hN.2.1 _ hα _ (mem_insert_iff.2 (inl rfl))
        have hyo := ZFSet.isOrdinal_toZFSet z.rank
        refine ⟨ZFSet.isOrdinal_succ hyo, z.rank.toZFSet, mem_insert_iff.2 (inl rfl), rfl,
          ⟨qq N z.rank.toZFSet, xr hN hyN hyo, ⟨hyo, rfl⟩, fun t ht =>
            jw.2 ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem ht,
              hN.2.1 z hz t ht⟩⟩, fun β hβ ⟨_, _, ⟨_, rfl⟩, qt⟩ => ?_⟩
        have hle : z.rank ≤ β.rank := ZFSet.rank_le_iff.2 fun t ht => (jw.1 (qt ht)).1
        have hlt : β.rank < z.rank := by
          have := (IsOrdinal.rank_lt_iff_mem (hyo.mem hβ) hyo).2 hβ; rwa [rank_toZFSet] at this
        exact not_lt_of_ge hle hlt
    rcases jH hN hx hR (fun z hz α₁ hα₁ α₂ hα₂ h₁ h₂ => by
      have hzN := hN.2.1 x hx z hz
      exact ((wx z hzN α₁ hα₁).1 h₁).trans ((wx z hzN α₂ hα₂).1 h₂).symm)
      with ⟨b, hbN, hb⟩
    have hU := zz hN hbN
    have heq : sUnion b = x.rank.toZFSet := by
      refine ZFSet.ext fun w => ?_
      rw [mem_sUnion, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨α, hαb, hwα⟩
        rcases (hb α).1 hαb with ⟨z, hzx, hαN, hα⟩
        rw [(wx z (hN.2.1 x hx z hzx) α hαN).1 hα, Ordinal.mem_toZFSet_iff] at hwα
        rcases hwα with ⟨o, ho, rfl⟩
        exact ⟨o, lt_of_le_of_lt (lt_add_one_iff.1 ho) (rank_lt_of_mem hzx), rfl⟩
      · rintro ⟨o, ho, rfl⟩
        rcases ZFSet.lt_rank_iff.1 ho with ⟨z, hzx, hoz⟩; have hzN := hN.2.1 x hx z hzx
        have hzr := ih z hzx hzN
        have hzs : (z.rank + 1).toZFSet ∈ N := by
          rw [Ordinal.toZFSet_add_one]; exact kd hN hzr hzr
        refine ⟨(z.rank + 1).toZFSet, (hb _).2 ⟨z, hzx, hzs, (wx z hzN _ hzs).2 rfl⟩,
          toZFSet_mem_toZFSet_iff.2 (lt_add_one_iff.2 hoz)⟩
    exact heq ▸ hU
private theorem x0 {N : sZ} (hN : IsTransitiveZFModel N)
    {x : zZ} (hx : x ∈ N) : ∃ α ∈ N, α.IsOrdinal ∧ x ∈ qq N α := by
  have hr := ki hN x hx
  refine ⟨insert x.rank.toZFSet x.rank.toZFSet, kd hN hr hr,
    ZFSet.isOrdinal_succ (ZFSet.isOrdinal_toZFSet _), jw.2 ⟨?_, hx⟩⟩
  rw [← Ordinal.toZFSet_add_one, rank_toZFSet]; exact lt_add_one_iff.2 le_rfl
private theorem vo {N : sZ} (hN : IsTransitiveZFModel N)
    {a : zZ} (ha : a ∈ N) {R : (fV 2) → Prop} (hR : jc N R) :
    ∃ B ∈ N, ∀ x ∈ a, (∃ y ∈ N, R ![x, y]) → ∃ y ∈ B, R ![x, y] := by
  have q2R := j1 (zq (k := 2) hN 1) (j6 (j1
    (j3 ![2, 1] (wA hN))
    (j8 (j3 ![0, 2] hR) fun u _ => by
      have : (fun i : Fin 2 => u (![0, 2] i)) = ![u 0, u 2] := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases with | zero => rfl | succ l => exact Fin.elim0 l
      rw [this])))
  have q1d := j6 (k := 2) (j1 (j3 ![2, 1] (zj hN))
    (j1 (j3 ![0, 2] q2R)
      (jr hN 2 (q5 (j3 ![0, 3] q2R)))))
  rcases jH hN ha q1d (fun x _ w₁ _ w₂ _ h₁ h₂ => by
    rcases h₁ with ⟨α₁, _, ⟨ho₁, hw₁⟩, hc₁, hm₁⟩; rcases h₂ with ⟨α₂, _, ⟨ho₂, hw₂⟩, hc₂, hm₂⟩
    change α₁.IsOrdinal at ho₁; change α₂.IsOrdinal at ho₂
    change w₁ = qq N α₁ at hw₁; change w₂ = qq N α₂ at hw₂
    rcases lt_trichotomy α₁.rank α₂.rank with hlt | heq | hlt
    · exact elim (hm₂ α₁ ((IsOrdinal.rank_lt_iff_mem ho₁ ho₂).1 hlt) hc₁)
    · rw [hw₁, hw₂, (IsOrdinal.rank_inj ho₁ ho₂).1 heq]
    · exact elim (hm₁ α₂ ((IsOrdinal.rank_lt_iff_mem ho₂ ho₁).1 hlt) hc₂))
    with ⟨b, hbN, hb⟩
  refine ⟨sUnion b, zz hN hbN, fun x hxa ⟨y₀, hy₀, hr₀⟩ => ?_⟩
  let P : Ordinal.{0} → Prop := fun o => o.toZFSet ∈ N ∧ ∃ y ∈ qq N o.toZFSet, R ![x, y]
  have q34 : ∃ o, P o := by
    rcases x0 hN hy₀ with ⟨α, hαN, hαo, hyα⟩
    refine ⟨α.rank, ?_⟩
    dsimp only [P]; rw [hαo.toZFSet_rank_eq]; exact ⟨hαN, y₀, hyα, hr₀⟩
  rcases WellFounded.has_min wellFounded_lt {o | P o} q34 with ⟨o, ⟨hoN, y, hyV, hry⟩, uf⟩
  have hoo := ZFSet.isOrdinal_toZFSet o; have hvN := xr hN hoN hoo
  have qg : qq N o.toZFSet ∈ b := by
    refine (hb _).2 ⟨x, hxa, hvN, o.toZFSet, hoN, ⟨hoo, rfl⟩,
      ⟨hoo, y, (jw.1 hyV).2, ⟨hoo, hyV⟩, hry⟩, fun β hβ ⟨hβo, y', _, ⟨_, hy'⟩, hr'⟩ => ?_⟩
    have hlt : β.rank < o := by
      have := (IsOrdinal.rank_lt_iff_mem hβo hoo).2 hβ; rwa [rank_toZFSet] at this
    refine uf β.rank ?_ hlt
    change β.rank.toZFSet ∈ N ∧ ∃ y ∈ qq N β.rank.toZFSet, R ![x, y]
    have hβe : β.rank.toZFSet = β := IsOrdinal.toZFSet_rank_eq hβo
    rw [hβe]; exact ⟨hN.2.1 _ hoN β hβ, y', hy', hr'⟩
  exact ⟨y, mem_sUnion.2 ⟨qq N o.toZFSet, qg, hyV⟩, hry⟩
private structure jO (N : sZ) (P le one : zZ) : Prop where
  P_mem : P ∈ N
  le_mem : le ∈ N
  one_mem : one ∈ P
  le_sub : ∀ z ∈ le, ∃ q ∈ P, ∃ p ∈ P, z = pair q p
  le_refl : ∀ p ∈ P, pair p p ∈ le
  le_trans : ∀ {r q p}, pair r q ∈ le → pair q p ∈ le → pair r p ∈ le
  le_one : ∀ p ∈ P, pair p one ∈ le
private theorem jO.left_mem {N : sZ} {P le one q p : zZ}
    (hP : jO N P le one) (h : pair q p ∈ le) : q ∈ P := by
  rcases hP.le_sub _ h with ⟨q', hq', _, _, heq⟩; exact (pair_inj.1 heq).1 ▸ hq'
private theorem jO.right_mem {N : sZ} {P le one q p : zZ}
    (hP : jO N P le one) (h : pair q p ∈ le) : p ∈ P := by
  rcases hP.le_sub _ h with ⟨_, _, p', hp', heq⟩; exact (pair_inj.1 heq).2 ▸ hp'
private def yC (P le D : zZ) : Prop := D ⊆ P ∧ ∀ p ∈ P, ∃ q ∈ D, pair q p ∈ le
private structure qs (N : sZ) (P le one : zZ)
    (G : sZ) : Prop where
  sub : ∀ p ∈ G, p ∈ P
  one_in : one ∈ G
  up : ∀ {p q}, p ∈ G → pair p q ∈ le → q ∈ G
  dir : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, pair r p ∈ le ∧ pair r q ∈ le
  gen : ∀ D ∈ N, yC P le D → ∃ p ∈ G, p ∈ D
private theorem kh {N : sZ} (hNc : N.Countable)
    {P le one : zZ} (hP : jO N P le one) {p₀ : zZ} (hp₀ : p₀ ∈ P) :
    ∃ G : sZ, p₀ ∈ G ∧ qs N P le one G := by
  by_cases hne : ({D : zZ | D ∈ N ∧ yC P le D}).Nonempty
  · have hdc : {D : zZ | D ∈ N ∧ yC P le D}.Countable := hNc.mono fun _ h => h.1
    rcases hdc.exists_eq_range hne with ⟨d, hd⟩
    have uR : ∀ n : ℕ, d n ∈ N ∧ yC P le (d n) := by
      intro n
      have : d n ∈ {D : zZ | D ∈ N ∧ yC P le D} := hd ▸ ⟨n, rfl⟩
      exact this
    let seq : ℕ → {p : zZ // p ∈ P} := Nat.rec ⟨p₀, hp₀⟩ fun n prev =>
        let hq := (uR n).2.2 prev.1 prev.2
        ⟨choose hq, (uR n).2.1 (choose_spec hq).1⟩
    have kf : ∀ n : ℕ, (seq (n + 1)).1 ∈ d n ∧ pair (seq (n + 1)).1 (seq n).1 ∈ le :=
      fun n => choose_spec ((uR n).2.2 (seq n).1 (seq n).2)
    have q0b : ∀ {m n : ℕ}, m ≤ n → pair (seq n).1 (seq m).1 ∈ le := by
      intro m n hmn
      induction hmn with
      | refl => exact hP.le_refl _ (seq m).2
      | @step k _ ih => exact hP.le_trans (kf k).2 ih
    let G : sZ := {q ∈ P | ∃ n : ℕ, pair (seq n).1 q ∈ le}
    refine ⟨G, ⟨hp₀, 0, hP.le_refl p₀ hp₀⟩,
      fun _ h => h.1, ⟨hP.one_mem, 0, hP.le_one p₀ hp₀⟩, ?_, ?_, ?_⟩
    · rintro p q ⟨_, n, hn⟩ hpq
      exact ⟨hP.right_mem hpq, n, hP.le_trans hn hpq⟩
    · rintro p q ⟨_, m, hm⟩ ⟨_, n, hn⟩
      exact ⟨(seq (max m n)).1, ⟨(seq _).2, max m n, hP.le_refl _ (seq _).2⟩,
        hP.le_trans (q0b (le_max_left m n)) hm,
        hP.le_trans (q0b (le_max_right m n)) hn⟩
    · intro D hDN hDd
      have qg : D ∈ Set.range d := hd ▸ ⟨hDN, hDd⟩; rcases qg with ⟨n, rfl⟩
      exact ⟨(seq (n + 1)).1, ⟨(seq (n + 1)).2, n + 1, hP.le_refl _ (seq (n + 1)).2⟩, (kf n).1⟩
  · let G : sZ := {q ∈ P | pair p₀ q ∈ le}
    exact ⟨G, ⟨hp₀, hP.le_refl p₀ hp₀⟩, fun _ h => h.1, ⟨hP.one_mem, hP.le_one p₀ hp₀⟩,
      fun ⟨_, h1⟩ h2 => ⟨hP.right_mem h2, hP.le_trans h1 h2⟩,
      fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨p₀, ⟨hp₀, hP.le_refl p₀ hp₀⟩, h1, h2⟩,
      fun D hDN hDd => elim (hne ⟨D, hDN, hDd⟩)⟩
private theorem jf {σ p τ : zZ} (h : pair σ p ∈ τ) :
    σ.rank < τ.rank := by
  have h1 : ({σ} : zZ) ∈ pair σ p := mem_pair.2 (inl rfl)
  have h2 : σ ∈ ({σ} : zZ) := mem_singleton.2 rfl
  exact lt_trans (rank_lt_of_mem h2)
    (lt_trans (rank_lt_of_mem h1) (rank_lt_of_mem h))
private theorem qE (x : zZ) (i : x.out.Type) :
    mk (x.out.Func i) ∈ x := by
  have h : mk (x.out.Func i) ∈ mk x.out := ZFSet.mk_mem_iff.2 ⟨i, PSet.Equiv.refl _⟩
  rwa [ZFSet.mk_out] at h
private theorem qK {x y : zZ} (hy : y ∈ x) :
    ∃ i : x.out.Type, y = mk (x.out.Func i) := by
  have hy' : y ∈ mk x.out := by rwa [ZFSet.mk_out]
  induction y using Quotient.ind with
  | _ py =>
    rcases ZFSet.mk_mem_iff.1 hy' with ⟨i, heq⟩
    exact ⟨i, Quotient.sound heq⟩
private def xb (τ : zZ) : zZ := (sUnion (sUnion τ)).sep fun σ => ∃ p, pair σ p ∈ τ
private theorem qY {τ σ : zZ} :
    σ ∈ xb τ ↔ ∃ p, pair σ p ∈ τ := by
  simp only [xb, mem_sep, mem_sUnion]
  refine ⟨fun h => h.2, fun ⟨p, hp⟩ => ⟨?_, p, hp⟩⟩
  exact ⟨{σ}, ⟨pair σ p, hp, mem_pair.2 (inl rfl)⟩, mem_singleton.2 rfl⟩
private theorem j5 {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j : Fin k) {c : zZ} (hc : c ∈ N) :
    jc N (fun v : fV k => pair (v i) (v j) ∈ c) :=
  j8 (j6 (j1
    (jm hN i.castSucc j.castSucc (last k))
    (jx hc (last k)))) fun u hu =>
    ⟨fun ⟨z, _, hz, hm⟩ => by
        simp only [snoc_last, snoc_castSucc] at hz hm; exact hz ▸ hm,
      fun hm => ⟨_, jD hN (hu i) (hu j),
        by simp only [snoc_last, snoc_castSucc],
        by simpa only [snoc_last] using hm⟩⟩
private theorem xg {N : sZ} (hN : IsTransitiveZFModel N)
    {τ : zZ} (hτ : τ ∈ N) : xb τ ∈ N := by
  have hu := zz hN (zz hN hτ)
  have kn : jc N (fun v : fV 1 => ∃ p ∈ N, pair (v 0) p ∈ τ) := j6 (j5 hN 0 1 hτ)
  have hs := ja hN hu kn
  have heq : (sUnion (sUnion τ)).sep
      (fun σ => ∃ p ∈ N, pair (![σ] 0) p ∈ τ) = xb τ := by
    refine ZFSet.ext fun σ => ?_
    simp only [xb, mem_sep, Matrix.cons_val_zero]
    exact and_congr_right fun _ => ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩,
        fun ⟨p, hp⟩ => ⟨p, (jh hN (hN.2.1 τ hτ _ hp)).2, hp⟩⟩
  exact heq ▸ hs
private theorem v2 (G : sZ) (τ : zZ) :
    Small.{0} {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ} := by
  have qg : ∀ s : {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ},
      ∃ i : (xb τ).out.Type, s.1 = mk ((xb τ).out.Func i) :=
    fun ⟨_, p, _, hp⟩ => qK (qY.2 ⟨p, hp⟩)
  exact small_of_injective (f := fun s => choose (qg s)) fun a b hab =>
    Subtype.ext ((choose_spec (qg a)).trans
      ((congrArg (fun i => mk ((xb τ).out.Func i)) hab).trans
        (choose_spec (qg b)).symm))
private def jl (G : sZ) : zZ → zZ :=
  (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).fix fun τ ih =>
    let _ := v2 G τ
    range fun s : Shrink.{0} {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ} =>
      let e := (equivShrink {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ}).symm s
      ih e.1 (let ⟨_, _, hp⟩ := e.2; jf hp)
private theorem jE {G : sZ} {τ z : zZ} :
    z ∈ jl G τ ↔ ∃ σ, ∃ p ∈ G, pair σ p ∈ τ ∧ jl G σ = z := by
  conv_lhs => unfold jl; rw [WellFounded.fix_eq]
  let _ := v2 G τ
  rw [mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    let e := (equivShrink {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ}).symm s
    rcases e.2 with ⟨p, hpG, hp⟩; exact ⟨e.1, p, hpG, hp, rfl⟩
  · rintro ⟨σ, p, hpG, hp, rfl⟩
    refine ⟨equivShrink {σ : zZ // ∃ p ∈ G, pair σ p ∈ τ} ⟨σ, p, hpG, hp⟩, ?_⟩
    let Sub := {u : zZ // ∃ q ∈ G, pair u q ∈ τ}
    change jl G ((equivShrink Sub).symm (equivShrink Sub ⟨σ, p, hpG, hp⟩)).1 = jl G σ
    rw [Equiv.symm_apply_apply]
private theorem vP (G : sZ) :
    ∀ τ : zZ, (jl G τ).rank ≤ τ.rank := by
  intro τ
  induction τ using (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
  | h τ ih =>
    refine ZFSet.rank_le_iff.2 fun z hz => ?_
    rcases jE.1 hz with ⟨σ, _, _, hp, rfl⟩; exact lt_of_le_of_lt (ih σ (jf hp)) (jf hp)
private def jg (one : zZ) : zZ → zZ := ZFSet.mem_wf.fix fun x ih => range fun i : x.out.Type =>
      pair (ih _ (qE x i)) one
private theorem zc {one x z : zZ} :
    z ∈ jg one x ↔ ∃ y ∈ x, z = pair (jg one y) one := by
  conv_lhs => unfold jg; rw [ZFSet.mem_wf.fix_eq]; rw [mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨mk (x.out.Func i), qE x i, rfl⟩
  · rintro ⟨y, hyx, rfl⟩
    rcases qK hyx with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change pair (jg one (mk (x.out.Func i))) one = pair (jg one y) one; rw [hi]
private theorem js {G : sZ} {one : zZ} (y2 : one ∈ G) :
    ∀ x : zZ, jl G (jg one x) = x := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.ext fun z => ?_
    rw [jE]
    constructor
    · rintro ⟨σ, _, _, hp, rfl⟩
      rcases zc.1 hp with ⟨y, hyx, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩; rwa [ih y hyx]
    · intro hzx
      exact ⟨jg one z, one, y2, zc.2 ⟨z, hzx, rfl⟩, ih z hzx⟩
private def ye (N : sZ) (one α f : zZ) : Prop := α.IsOrdinal ∧
  (∀ z ∈ f, ∃ x ∈ qq N α, ∃ w, z = pair x w) ∧
  (∀ x ∈ qq N α, ∃ w, pair x w ∈ f ∧ ∀ w', pair x w' ∈ f → w' = w) ∧
  ∀ x ∈ qq N α, ∀ w, pair x w ∈ f → ∀ u, u ∈ w ↔ ∃ y ∈ x, ∃ c, pair y c ∈ f ∧ u = pair c one
private theorem qF {N : sZ} (hN : IsTransitiveZFModel N)
    {one α f : zZ} (hf : ye N one α f) :
    ∀ x ∈ qq N α, ∀ w, pair x w ∈ f → w = jg one x := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx w hwf
    refine ZFSet.ext fun u => ?_
    rw [hf.2.2.2 x hx w hwf u, zc]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have hyV := yu hN α x hx hy
    constructor
    · rintro ⟨c, hcf, rfl⟩; rw [ih y hy hyV c hcf]
    · rintro rfl
      rcases hf.2.2.1 y hyV with ⟨c, hcf, _⟩
      exact ⟨c, hcf, by rw [ih y hy hyV c hcf]⟩
private theorem qp {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i r : Fin k) {c : zZ} (hc : c ∈ N) :
    jc N (fun v : fV k => v r = pair (v i) c) :=
  j8 (j6 (j1 (jn hc (last k))
    (jm hN i.castSucc (last k) r.castSucc))) fun v _ =>
    ⟨fun ⟨o, _, ho, hr⟩ => by
        simp only [snoc_last, snoc_castSucc] at ho hr; rw [hr, ho],
      fun hr => ⟨c, hc, by simp only [snoc_last],
        by simpa only [snoc_last, snoc_castSucc] using hr⟩⟩
private theorem yh {N : sZ} (hN : IsTransitiveZFModel N)
    {one : zZ} (y2 : one ∈ N) :
    jc N (fun v : fV 2 => ye N one (v 0) (v 1)) := by
  have g8 := j1
    (jr (k := 3) hN 1 (jX hN 2 (j6 (jm hN 4 5 3))))
    (j1
      (jr hN 2 (j6 (j1 (je hN 3 4 1)
        (jG (jp (je hN 3 5 1) (qO hN.1 5 4))))))
      (jr hN 2 (jG (jp (je hN 3 4 1)
        (jG (z8 (ju hN.1 5 4)
          (jX hN 3 (j6 (j1 (je hN 6 7 1)
            (qp hN 7 5 y2))))))))))
  refine j8 (j6 (j1
    (j3 ![0, 2] (zj hN)) g8)) fun v hv => ?_
  have hwN : ∀ {a b}, pair a b ∈ v 1 → b ∈ N := fun hm => (jh hN (hN.2.1 (v 1) (hv 1) _ hm)).2
  constructor
  · rintro ⟨va, _, ⟨ho, hva⟩, h1, h2, h3⟩
    change (v 0).IsOrdinal at ho; change va = qq N (v 0) at hva; rw [hva] at h1 h2 h3
    refine ⟨ho, fun z hz => ?_, fun x hx => ?_, fun x hx w hwf t => ?_⟩
    · rcases h1 z hz with ⟨x, hx, w, _, heq⟩; exact ⟨x, hx, w, heq⟩
    · rcases h2 x hx with ⟨w, _, hwf, hun⟩
      exact ⟨w, hwf, fun w' hw' => hun w' (hwN hw') hw'⟩
    · constructor
      · intro htw
        rcases (h3 x hx w (hwN hwf) hwf t (hN.2.1 w (hwN hwf) t htw)).1 htw
          with ⟨y, hy, c, _, hcf, ht⟩
        exact ⟨y, hy, c, hcf, ht⟩
      · rintro ⟨y, hy, c, hcf, rfl⟩
        exact (h3 x hx w (hwN hwf) hwf _ (jD hN (hwN hcf) y2)).2
          ⟨y, hy, c, hwN hcf, hcf, rfl⟩
  · rintro ⟨ho, h1, h2, h3⟩
    refine ⟨qq N (v 0), xr hN (hv 0) ho, ⟨ho, rfl⟩,
      fun z hz => ?_, fun x hx => ?_, fun x hx w _ hwf t _ => ?_⟩
    · rcases h1 z hz with ⟨x, hx, w, rfl⟩; exact ⟨x, hx, w, hwN hz, rfl⟩
    · rcases h2 x hx with ⟨w, hwf, hun⟩
      exact ⟨w, hwN hwf, hwf, fun w' _ hw' => hun w' hw'⟩
    · exact (h3 x hx w hwf t).trans (exists_congr fun y => and_congr_right fun _ =>
        ⟨fun ⟨c, hcf, ht⟩ => ⟨c, hwN hcf, hcf, ht⟩, fun ⟨c, _, hcf, ht⟩ => ⟨c, hcf, ht⟩⟩)
private theorem qi {N : sZ} (hN : IsTransitiveZFModel N)
    {one : zZ} (y2 : one ∈ N) :
    jc N (fun v : fV 2 => v 1 = jg one (v 0)) ∧
    (∀ x ∈ N, jg one x ∈ N) := by
  have q2x : ∀ α ∈ N, α.IsOrdinal → ∃ f ∈ N, ye N one α f := by
    intro α
    induction α using ZFSet.inductionOn with
    | _ α ih =>
      intro hα x9
      have kf : ∀ x ∈ qq N α, jg one x ∈ N := by
        intro x hx; have hxN := (jw.1 hx).2
        have hβ : x.rank.toZFSet ∈ α := by
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hx).1
        rcases ih _ hβ (hN.2.1 α hα _ hβ) (x9.mem hβ) with ⟨g, hgN, hg⟩
        have hR : jc N (fun v : fV 2 => ∃ c ∈ N, pair (v 0) c ∈ g ∧ v 1 = pair c one) :=
          j6 (j1 (j5 hN 0 2 hgN)
            (qp hN 2 1 y2))
        have hyV : ∀ y ∈ x, y ∈ qq N x.rank.toZFSet := fun y hy => jw.2
          ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem hy, hN.2.1 x hxN y hy⟩
        rcases jH hN hxN hR (fun y hy u₁ _ u₂ _ h₁ h₂ => by
          rcases h₁ with ⟨c₁, _, hcf₁, hu₁⟩; rcases h₂ with ⟨c₂, _, hcf₂, hu₂⟩
          have he₁ : u₁ = pair (jg one y) one := hu₁.trans (congrArg (fun c => pair c one)
              (qF hN hg y (hyV y hy) c₁ hcf₁))
          have he₂ : u₂ = pair (jg one y) one := hu₂.trans (congrArg (fun c => pair c one)
              (qF hN hg y (hyV y hy) c₂ hcf₂))
          exact he₁.trans he₂.symm) with ⟨w, hwN, hw⟩
        have heq : w = jg one x := by
          refine ZFSet.ext fun u => ?_
          rw [hw, zc]
          constructor
          · rintro ⟨y, hy, _, c, _, hcf, hu⟩
            exact ⟨y, hy, hu.trans (congrArg (fun c => pair c one)
              (qF hN hg y (hyV y hy) c hcf))⟩
          · rintro ⟨y, hy, rfl⟩
            rcases hg.2.2.1 y (hyV y hy) with ⟨c, hcf, _⟩
            have hcN := (jh hN (hN.2.1 g hgN _ hcf)).2; rw [← qF hN hg y (hyV y hy) c hcf]
            exact ⟨y, hy, jD hN hcN y2, c, hcN, hcf, rfl⟩
        exact heq ▸ hwN
      have hRf := j4 (k := 2) hN hα (j6 (j1
        (j3 ![2, 3] (yh hN y2))
        (j6 (j1
          (jG (z8 (ju hN.1 5 4)
            (jX hN 0 (j6 (j1 (je hN 6 7 3)
              (qp hN 7 5 y2))))))
          (j1
            (jr hN 0 (j6 (je hN 5 6 3)))
            (jm hN 0 4 1))))))
      have yM : ∀ x β g w, ye N one β g → w ∈ N →
          (∀ u ∈ N, u ∈ w ↔ ∃ y ∈ x, ∃ c ∈ N, pair y c ∈ g ∧ u = pair c one) →
          (∀ y ∈ x, ∃ c ∈ N, pair y c ∈ g) → w = jg one x := by
        intro x β g w hg hwN kv k4
        have hyV : ∀ y ∈ x, y ∈ qq N β := by
          intro y hy; rcases k4 y hy with ⟨c, _, hcf⟩; rcases hg.2.1 _ hcf with ⟨y', hy', _, heq⟩
          exact (pair_inj.1 heq).1 ▸ hy'
        refine ZFSet.ext fun u => ?_
        rw [zc]
        constructor
        · intro huw
          rcases (kv u (hN.2.1 w hwN u huw)).1 huw with ⟨y, hy, c, _, hcf, hu⟩
          exact ⟨y, hy, hu.trans (congrArg (fun c => pair c one)
            (qF hN hg y (hyV y hy) c hcf))⟩
        · rintro ⟨y, hy, rfl⟩
          rcases k4 y hy with ⟨c, hcN, hcf⟩; rw [← qF hN hg y (hyV y hy) c hcf]
          exact (kv _ (jD hN hcN y2)).2 ⟨y, hy, c, hcN, hcf, rfl⟩
      have hVa := xr hN hα x9
      rcases jH hN hVa hRf (fun x _ z₁ _ z₂ _ h₁ h₂ => by
        rcases h₁ with ⟨β₁, _, g₁, _, hg₁, w₁, hw₁N, hi₁, hd₁, hz₁⟩
        rcases h₂ with ⟨β₂, _, g₂, _, hg₂, w₂, hw₂N, hi₂, hd₂, hz₂⟩; change z₁ = pair x w₁ at hz₁
        change z₂ = pair x w₂ at hz₂
        rw [hz₁, hz₂, yM x β₁ g₁ w₁ hg₁ hw₁N hi₁ hd₁,
          yM x β₂ g₂ w₂ hg₂ hw₂N hi₂ hd₂]) with ⟨f, hfN, hf⟩
      have hpf : ∀ x w, pair x w ∈ f ↔ x ∈ qq N α ∧ w = jg one x := by
        intro x w; rw [hf]
        constructor
        · rintro ⟨x', hx', _, β, _, g, _, hg, w', q0x, hi, hd, heq⟩
          rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨hx', yM x β g w hg q0x hi hd⟩
        · rintro ⟨hx, rfl⟩
          have hxN := (jw.1 hx).2
          have hβ : x.rank.toZFSet ∈ α := by
            rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hx).1
          rcases ih _ hβ (hN.2.1 α hα _ hβ) (x9.mem hβ) with ⟨g, hgN, hg⟩; have hcN := kf x hx
          have hyV : ∀ y ∈ x, y ∈ qq N x.rank.toZFSet := fun y hy => jw.2
            ⟨by rw [rank_toZFSet]; exact rank_lt_of_mem hy, hN.2.1 x hxN y hy⟩
          refine ⟨x, hx, jD hN hxN hcN, x.rank.toZFSet, hβ, g, hgN, hg,
            jg one x, hcN, fun u _ => ?_, fun y hy => ?_, rfl⟩
          · change u ∈ jg one x ↔ ∃ y ∈ x, ∃ c ∈ N, pair y c ∈ g ∧ u = pair c one
            rw [zc]
            refine exists_congr fun y => and_congr_right fun hy => ?_
            constructor
            · intro hu
              rcases hg.2.2.1 y (hyV y hy) with ⟨c, hcf, _⟩
              exact ⟨c, (jh hN (hN.2.1 g hgN _ hcf)).2, hcf,
                hu.trans (congrArg (fun c => pair c one)
                  (qF hN hg y (hyV y hy) c hcf).symm)⟩
            · rintro ⟨c, _, hcf, hu⟩
              exact hu.trans (congrArg (fun c => pair c one)
                (qF hN hg y (hyV y hy) c hcf))
          · rcases hg.2.2.1 y (hyV y hy) with ⟨c, hcf, _⟩
            exact ⟨c, (jh hN (hN.2.1 g hgN _ hcf)).2, hcf⟩
      refine ⟨f, hfN, x9, fun z hz => ?_, fun x hx => ?_, fun x hx w hwf u => ?_⟩
      · rcases (hf z).1 hz with ⟨x, hx, _, _, _, _, _, _, w, _, _, _, hz'⟩
        exact ⟨x, hx, w, hz'⟩
      · exact ⟨jg one x, (hpf x _).2 ⟨hx, rfl⟩, fun w' hw' => ((hpf x w').1 hw').2⟩
      · rcases (hpf x w).1 hwf with ⟨_, rfl⟩
        rw [zc]
        refine exists_congr fun y => and_congr_right fun hy => ?_
        have hyV := yu hN α x hx hy
        exact ⟨fun h => ⟨jg one y, (hpf y _).2 ⟨hyV, rfl⟩, h⟩,
          fun ⟨c, hcf, h⟩ => ((hpf y c).1 hcf).2 ▸ h⟩
  have qg : ∀ x ∈ N, jg one x ∈ N := by
    intro x hx; rcases x0 hN hx with ⟨α, hαN, hαo, hxV⟩; rcases q2x α hαN hαo with ⟨f, hfN, hf⟩
    rcases hf.2.2.1 x hxV with ⟨w, hwf, _⟩; rw [← qF hN hf x hxV w hwf]
    exact (jh hN (hN.2.1 f hfN _ hwf)).2
  have kn := j6 (k := 2) (j1 (j3 ![0, 2] (wA hN))
    (j6 (j1 (j3 ![2, 3] (yh hN y2))
      (je hN 0 1 3))))
  refine ⟨j8 kn fun v hv => ?_, qg⟩
  constructor
  · rintro ⟨α, _, ⟨_, hxV⟩, f, _, hf, hpf⟩
    exact qF hN hf (v 0) hxV (v 1) hpf
  · intro hr
    rcases x0 hN (hv 0) with ⟨α, hαN, hαo, hxV⟩; rcases q2x α hαN hαo with ⟨f, hfN, hf⟩
    rcases hf.2.2.1 (v 0) hxV with ⟨w, hwf, _⟩
    have q46 : pair (v 0) (v 1) ∈ f := by
      rwa [hr, ← qF hN hf (v 0) hxV w hwf]
    exact ⟨α, hαN, ⟨hαo, hxV⟩, f, hfN, hf, q46⟩
private theorem jy {N : sZ} (hN : IsTransitiveZFModel N)
    {one x : zZ} (y2 : one ∈ N) (hx : x ∈ N) : jg one x ∈ N :=
  (qi hN y2).2 x hx
private def xi (one σ₁ σ₂ : zZ) : zZ := {pair σ₁ one, pair σ₂ one}
private theorem yK {G : sZ} {one : zZ} (y2 : one ∈ G)
    (σ₁ σ₂ : zZ) :
    jl G (xi one σ₁ σ₂) = {jl G σ₁, jl G σ₂} := by
  refine ZFSet.ext fun z => ?_
  rw [jE, mem_pair]
  constructor
  · rintro ⟨σ, _, _, hp, rfl⟩
    rcases mem_pair.1 hp with h | h
    · exact inl (by rw [(pair_inj.1 h).1])
    · exact inr (by rw [(pair_inj.1 h).1])
  · rintro (rfl | rfl)
    · exact ⟨σ₁, one, y2, mem_pair.2 (inl rfl), rfl⟩
    · exact ⟨σ₂, one, y2, mem_pair.2 (inr rfl), rfl⟩
private def zg (one σ₁ σ₂ : zZ) : zZ := xi one (xi one σ₁ σ₁) (xi one σ₁ σ₂)
private theorem ka {G : sZ} {one : zZ} (y2 : one ∈ G)
    (σ₁ σ₂ : zZ) :
    jl G (zg one σ₁ σ₂) = pair (jl G σ₁) (jl G σ₂) := by
  simp only [zg, yK y2, pair_eq_singleton]; rfl
private theorem xe {N : sZ} (hN : IsTransitiveZFModel N)
    {one σ₁ σ₂ : zZ} (ho : one ∈ N) (h₁ : σ₁ ∈ N) (h₂ : σ₂ ∈ N) :
    xi one σ₁ σ₂ ∈ N :=
  k2 hN (jD hN h₁ ho) (jD hN h₂ ho)
private theorem vw {N : sZ} (hN : IsTransitiveZFModel N)
    {one σ₁ σ₂ : zZ} (ho : one ∈ N) (h₁ : σ₁ ∈ N) (h₂ : σ₂ ∈ N) :
    zg one σ₁ σ₂ ∈ N :=
  xe hN ho (xe hN ho h₁ h₁) (xe hN ho h₁ h₂)
private def ky (P le τ : zZ) : zZ := ((xb (sUnion (xb τ))).prod P).sep fun z =>
    ∃ π r, z = pair π r ∧ ∃ σ q, pair σ q ∈ τ ∧ ∃ p, pair π p ∈ σ ∧ pair r q ∈ le ∧ pair r p ∈ le
private theorem uI {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one τ : zZ} (hP : jO N P le one) (hτ : τ ∈ N) :
    ky P le τ ∈ N := by
  have k4 := q2 hN (xg hN (zz hN (xg hN hτ))) hP.P_mem
  have kn := j6 (k := 1) (j6 (j1 (jm hN 1 2 0)
    (j6 (j6 (j1 (j5 hN 3 4 hτ)
      (j6 (j1 (je hN 1 5 3)
        (j1 (j5 hN 2 4 hP.le_mem)
          (j5 hN 2 5 hP.le_mem)))))))))
  have hs := ja hN k4 kn
  convert hs using 1
  refine ZFSet.ext fun z => ?_
  simp only [ky, mem_sep]
  refine and_congr_right fun hz => ?_
  constructor
  · rintro ⟨π, r, rfl, σ, q, hσq, p, hπp, hrq, hrp⟩
    rcases jh hN (hN.2.1 τ hτ _ hσq) with ⟨hσN, hqN⟩
    rcases jh hN (hN.2.1 σ hσN _ hπp) with ⟨hπN, hpN⟩
    have hrN := hN.2.1 P hP.P_mem r (pair_mem_prod.1 hz).2
    exact ⟨π, hπN, r, hrN, rfl, σ, hσN, q, hqN, hσq, p, hpN, hπp, hrq, hrp⟩
  · rintro ⟨π, _, r, _, h1, σ, _, q, _, h2, p, _, h3⟩
    exact ⟨π, r, h1, σ, q, h2, p, h3⟩
private theorem vt {N : sZ} {P le one : zZ}
    {G : sZ} (hG : qs N P le one G) (τ : zZ) :
    jl G (ky P le τ) = sUnion (jl G τ) := by
  refine ZFSet.ext fun z => ?_
  rw [jE, mem_sUnion]
  constructor
  · rintro ⟨π, r, hrG, qg, rfl⟩
    rcases (mem_sep.1 qg).2 with ⟨π', r', heq, σ, q, hσq, p, hπp, hrq, hrp⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩
    exact ⟨jl G σ, jE.2 ⟨σ, q, hG.up hrG hrq, hσq, rfl⟩, jE.2 ⟨π, p, hG.up hrG hrp, hπp, rfl⟩⟩
  · rintro ⟨y, hy, hzy⟩
    rcases jE.1 hy with ⟨σ, q, hqG, hσq, rfl⟩; rcases jE.1 hzy with ⟨π, p, hpG, hπp, rfl⟩
    rcases hG.dir hqG hpG with ⟨r, hrG, hrq, hrp⟩
    refine ⟨π, r, hrG, mem_sep.2 ⟨pair_mem_prod.2 ⟨?_, hG.sub r hrG⟩,
      π, r, rfl, σ, q, hσq, p, hπp, hrq, hrp⟩, rfl⟩
    exact qY.2 ⟨p, mem_sUnion.2 ⟨σ, qY.2 ⟨q, hσq⟩, hπp⟩⟩
private def ve (P one : zZ) : zZ := range fun i : P.out.Type =>
    pair (jg one (mk (P.out.Func i))) (mk (P.out.Func i))
private theorem wW {P one z : zZ} :
    z ∈ ve P one ↔ ∃ p ∈ P, z = pair (jg one p) p := by
  simp only [ve, mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, qE P i, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases qK hp with ⟨i, hi⟩
    exact ⟨i, by rw [← hi]⟩
private theorem g7 {N : sZ} (hN : IsTransitiveZFModel N)
    {P one : zZ} (hP : P ∈ N) (y2 : one ∈ N) : ve P one ∈ N := by
  have hR := j6 (k := 2) (j1
    (j3 ![0, 2] (qi hN y2).1) (jm hN 2 0 1))
  rcases jH hN hP hR (fun p _ z₁ _ z₂ _ h₁ h₂ => by
    rcases h₁ with ⟨c₁, _, hc₁, hz₁⟩; rcases h₂ with ⟨c₂, _, hc₂, hz₂⟩
    change c₁ = jg one p at hc₁; change c₂ = jg one p at hc₂
    change z₁ = pair c₁ p at hz₁; change z₂ = pair c₂ p at hz₂
    rw [hz₁, hz₂, hc₁, hc₂]) with ⟨g, hgN, hg⟩
  have heq : g = ve P one := by
    refine ZFSet.ext fun z => ?_
    rw [hg, wW]
    constructor
    · rintro ⟨p, hp, _, c, _, hc, hz⟩
      exact ⟨p, hp, hz.trans (congrArg (fun u => pair u p) hc)⟩
    · rintro ⟨p, hp, rfl⟩
      have hpN := hN.2.1 P hP p hp; have hcN := jy hN y2 hpN
      exact ⟨p, hp, jD hN hcN hpN, jg one p, hcN, rfl, rfl⟩
  exact heq ▸ hgN
private theorem vT {P one : zZ} {G : sZ}
    (y2 : one ∈ G) : jl G (ve P one) = P.sep (· ∈ G) := by
  refine ZFSet.ext fun z => ?_
  rw [jE, mem_sep]
  constructor
  · rintro ⟨σ, p, hpG, qg, rfl⟩
    rcases wW.1 qg with ⟨p', hp', heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
    rw [js y2]; exact ⟨hp', hpG⟩
  · rintro ⟨hzP, hzG⟩
    exact ⟨jg one z, z, hzG, wW.2 ⟨z, hzP, rfl⟩, js y2 z⟩
private def kL (N : sZ) (C : zZ → Prop)
    (G : sZ) : sZ :=
  {x | ∃ τ ∈ N, C τ ∧ jl G τ = x}
private theorem vl {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : ∀ {τ σ p}, C τ → pair σ p ∈ τ → C σ)
    (G : sZ) : ∀ x ∈ kL N C G, ∀ y ∈ x, y ∈ kL N C G := by
  rintro _ ⟨τ, hτN, hτC, rfl⟩ y hy; rcases jE.1 hy with ⟨σ, _, _, hp, rfl⟩
  exact ⟨σ, (jh hN (hN.2.1 τ hτN _ hp)).1, hC hτC hp, rfl⟩
private theorem vs {N : sZ} (hNc : N.Countable)
    (C : zZ → Prop) (G : sZ) : (kL N C G).Countable :=
  (hNc.image (jl G)).mono (by rintro _ ⟨τ, hτ, _, hx⟩; exact ⟨τ, hτ, hx⟩)
private def x1 (P le : zZ) (D : zZ → Prop) (p : zZ) : Prop :=
  ∀ q, pair q p ∈ le → ∃ r ∈ P, pair r q ∈ le ∧ D r
private theorem u9 {P le : zZ} {D : zZ → Prop} {p q : zZ}
    (htr : ∀ {a b c}, pair a b ∈ le → pair b c ∈ le → pair a c ∈ le)
    (hqp : pair q p ∈ le) (h : x1 P le D p) : x1 P le D q :=
  fun r hrq => h r (htr hrq hqp)
private theorem ud {P le : zZ} {D : zZ → Prop} {p : zZ}
    (q27 : ∀ r ∈ P, pair r r ∈ le)
    (htr : ∀ {a b c}, pair a b ∈ le → pair b c ∈ le → pair a c ∈ le)
    (h : x1 P le (x1 P le D) p) : x1 P le D p := by
  intro q hqp; rcases h q hqp with ⟨r, hrP, hrq, hdr⟩
  rcases hdr r (q27 r hrP) with ⟨s, hsP, hsr, hds⟩; exact ⟨s, hsP, htr hsr hrq, hds⟩
private def u6 (x : zZ × zZ) : Ordinal.{0} := max x.1.rank x.2.rank
private theorem za {σ₁ τ₁ σ₂ τ₂ : zZ}
    (h₁ : σ₁.rank < τ₁.rank) (h₂ : σ₂.rank < τ₂.rank) :
    max σ₁.rank σ₂.rank < max τ₁.rank τ₂.rank :=
  max_lt (lt_of_lt_of_le h₁ (le_max_left _ _)) (lt_of_lt_of_le h₂ (le_max_right _ _))
private def v4 (P le : zZ) :
    zZ × zZ → zZ → Prop :=
  (InvImage.wf u6 wellFounded_lt).fix fun x ih p => (∀ σ₁ q₁, (h₁ : pair σ₁ q₁ ∈ x.1) →
      ∀ r, pair r p ∈ le → pair r q₁ ∈ le → ∃ s ∈ P, pair s r ∈ le ∧
          ∃ σ₂ q₂, ∃ (h₂ : pair σ₂ q₂ ∈ x.2), pair s q₂ ∈ le ∧
            ih (σ₁, σ₂) (show max σ₁.rank σ₂.rank < max x.1.rank x.2.rank from
              za (jf h₁) (jf h₂)) s) ∧
    (∀ σ₂ q₂, (h₂ : pair σ₂ q₂ ∈ x.2) → ∀ r, pair r p ∈ le → pair r q₂ ∈ le →
        ∃ s ∈ P, pair s r ∈ le ∧ ∃ σ₁ q₁, ∃ (h₁ : pair σ₁ q₁ ∈ x.1), pair s q₁ ∈ le ∧
            ih (σ₁, σ₂) (show max σ₁.rank σ₂.rank < max x.1.rank x.2.rank from
              za (jf h₁) (jf h₂)) s)
private def q9 (P le p τ₁ τ₂ : zZ) : Prop := v4 P le (τ₁, τ₂) p
private theorem qZ {P le p τ₁ τ₂ : zZ} :
    q9 P le p τ₁ τ₂ ↔ (∀ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ → ∀ r, pair r p ∈ le → pair r q₁ ∈ le →
          ∃ s ∈ P, pair s r ∈ le ∧ ∃ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ ∧ pair s q₂ ∈ le ∧ q9 P le s σ₁ σ₂) ∧
      (∀ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ → ∀ r, pair r p ∈ le → pair r q₂ ∈ le → ∃ s ∈ P, pair s r ∈ le ∧
            ∃ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ ∧ pair s q₁ ∈ le ∧ q9 P le s σ₁ σ₂) := by
  conv_lhs =>
    unfold q9 v4
    rw [WellFounded.fix_eq]
  exact by simp only [q9, v4, exists_prop]
private def zD (P le p τ₁ τ₂ : zZ) : Prop := x1 P le (fun s => ∃ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ ∧
    pair s q₂ ∈ le ∧ q9 P le s τ₁ σ₂) p
private theorem y9 {N : sZ} {P le one : zZ}
    (hP : jO N P le one) {p q τ₁ τ₂ : zZ}
    (hqp : pair q p ∈ le) (h : q9 P le p τ₁ τ₂) :
    q9 P le q τ₁ τ₂ := by
  rw [qZ] at h ⊢
  exact ⟨fun σ₁ q₁ h₁ r hrq hrq₁ => h.1 σ₁ q₁ h₁ r (hP.le_trans hrq hqp) hrq₁,
    fun σ₂ q₂ h₂ r hrq hrq₂ => h.2 σ₂ q₂ h₂ r (hP.le_trans hrq hqp) hrq₂⟩
private theorem wk {N : sZ} {P le one : zZ}
    (hP : jO N P le one) {p τ₁ τ₂ : zZ}
    (hd : x1 P le (fun q => q9 P le q τ₁ τ₂) p) :
    q9 P le p τ₁ τ₂ := by
  rw [qZ]
  refine ⟨fun σ₁ q₁ h₁ r hrp hrq₁ => ?_, fun σ₂ q₂ h₂ r hrp hrq₂ => ?_⟩
  · rcases hd r hrp with ⟨q, hqP, hqr, hfq⟩
    rcases (qZ.1 hfq).1 σ₁ q₁ h₁ q (hP.le_refl q hqP) (hP.le_trans hqr hrq₁)
      with ⟨s, hsP, hsq, hw⟩
    exact ⟨s, hsP, hP.le_trans hsq hqr, hw⟩
  · rcases hd r hrp with ⟨q, hqP, hqr, hfq⟩
    rcases (qZ.1 hfq).2 σ₂ q₂ h₂ q (hP.le_refl q hqP) (hP.le_trans hqr hrq₂)
      with ⟨s, hsP, hsq, hw⟩
    exact ⟨s, hsP, hP.le_trans hsq hqr, hw⟩
private theorem ko {P le : zZ} :
    ∀ {τ₁ τ₂ p : zZ}, q9 P le p τ₁ τ₂ → q9 P le p τ₂ τ₁ := by
  have uv : ∀ (o : Ordinal.{0}) {τ₁ τ₂ p : zZ},
      max τ₁.rank τ₂.rank = o → q9 P le p τ₁ τ₂ → q9 P le p τ₂ τ₁ := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro τ₁ τ₂ p ho h
      rcases qZ.1 h with ⟨h1, h2⟩
      refine qZ.2 ⟨fun σ₂ q₂ h₂' r hrp hrq₂ => ?_, fun σ₁ q₁ h₁' r hrp hrq₁ => ?_⟩
      · rcases h2 σ₂ q₂ h₂' r hrp hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁', hsq₁, hf⟩
        exact ⟨s, hsP, hsr, σ₁, q₁, h₁', hsq₁,
          ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁') (jf h₂')) rfl hf⟩
      · rcases h1 σ₁ q₁ h₁' r hrp hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂', hsq₂, hf⟩
        exact ⟨s, hsP, hsr, σ₂, q₂, h₂', hsq₂,
          ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁') (jf h₂')) rfl hf⟩
  intro τ₁ τ₂ p h; exact uv (max τ₁.rank τ₂.rank) rfl h
private theorem v8 {N : sZ} {P le one : zZ}
    (hP : jO N P le one) {p q τ₁ τ₂ : zZ}
    (hqp : pair q p ∈ le) (h : zD P le p τ₁ τ₂) :
    zD P le q τ₁ τ₂ :=
  u9 hP.le_trans hqp h
private theorem w7 {N : sZ} {P le one : zZ}
    (hP : jO N P le one) {p τ₁ τ₂ : zZ}
    (h : x1 P le (fun q => zD P le q τ₁ τ₂) p) :
    zD P le p τ₁ τ₂ :=
  ud hP.le_refl hP.le_trans h
private def vJ (N : sZ) (P le α F : zZ) : Prop := α.IsOrdinal ∧
  F ⊆ P.prod ((qq N α).prod (qq N α)) ∧
  ∀ p ∈ P, ∀ τ₁ ∈ qq N α, ∀ τ₂ ∈ qq N α, pair p (pair τ₁ τ₂) ∈ F ↔ (∀ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ →
        ∀ r, pair r p ∈ le → pair r q₁ ∈ le → ∃ s ∈ P, pair s r ∈ le ∧
            ∃ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ ∧ pair s q₂ ∈ le ∧ pair s (pair σ₁ σ₂) ∈ F) ∧
      (∀ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ → ∀ r, pair r p ∈ le → pair r q₂ ∈ le → ∃ s ∈ P, pair s r ∈ le ∧
            ∃ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ ∧ pair s q₁ ∈ le ∧ pair s (pair σ₁ σ₂) ∈ F)
private theorem y7 {N : sZ} (hN : IsTransitiveZFModel N)
    {P le α F : zZ} (hF : vJ N P le α F) :
    ∀ {τ₁ τ₂ p}, p ∈ P → τ₁ ∈ qq N α → τ₂ ∈ qq N α →
      (pair p (pair τ₁ τ₂) ∈ F ↔ q9 P le p τ₁ τ₂) := by
  have uv : ∀ (o : Ordinal.{0}) {τ₁ τ₂ p}, max τ₁.rank τ₂.rank = o →
      p ∈ P → τ₁ ∈ qq N α → τ₂ ∈ qq N α →
      (pair p (pair τ₁ τ₂) ∈ F ↔ q9 P le p τ₁ τ₂) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro τ₁ τ₂ p ho hp hτ₁ hτ₂
      rw [hF.2.2 p hp τ₁ hτ₁ τ₂ hτ₂, qZ]
      have wl : ∀ {σ q τ}, τ ∈ qq N α → pair σ q ∈ τ → σ ∈ qq N α := by
        intro σ q τ hτ hσq; rw [jw] at hτ ⊢
        exact ⟨lt_trans (jf hσq) hτ.1, (jh hN (hN.2.1 τ hτ.2 _ hσq)).1⟩
      refine and_congr ?_ ?_
      · exact forall_congr' fun σ₁ => forall_congr' fun q₁ => imp_congr_right fun h₁ =>
          forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
          exists_congr fun s => and_congr_right fun hsP => and_congr_right fun _ =>
          exists_congr fun σ₂ => exists_congr fun q₂ => and_congr_right fun h₂ =>
          and_congr_right fun _ =>
          ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁) (jf h₂))
            rfl hsP (wl hτ₁ h₁) (wl hτ₂ h₂)
      · exact forall_congr' fun σ₂ => forall_congr' fun q₂ => imp_congr_right fun h₂ =>
          forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
          exists_congr fun s => and_congr_right fun hsP => and_congr_right fun _ =>
          exists_congr fun σ₁ => exists_congr fun q₁ => and_congr_right fun h₁ =>
          and_congr_right fun _ =>
          ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁) (jf h₂))
            rfl hsP (wl hτ₁ h₁) (wl hτ₂ h₂)
  intro τ₁ τ₂ p hp h₁ h₂; exact uv (max τ₁.rank τ₂.rank) rfl hp h₁ h₂
private theorem qe {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (a b c f : Fin k) :
    jc N (fun v : fV k => pair (v a) (pair (v b) (v c)) ∈ v f) :=
  j8 (j6 (j1
    (jm hN b.castSucc c.castSucc (last k))
    (je hN a.castSucc (last k) f.castSucc))) fun u hu =>
    ⟨fun ⟨z, _, hz, hm⟩ => by
        simp only [snoc_last, snoc_castSucc] at hz hm; exact hz ▸ hm,
      fun hm => ⟨_, jD hN (hu b) (hu c),
        by simp only [snoc_last, snoc_castSucc],
        by simpa only [snoc_last, snoc_castSucc] using hm⟩⟩
private theorem ww {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one) :
    jc N (fun v : fV 2 => vJ N P le (v 0) (v 1)) := by
  have q16 := jG (k := 4) (jG (jp (je hN 4 5 2)
    (j9 hN hP.P_mem (jp (j5 hN 6 1 hP.le_mem)
      (jp (j5 hN 6 5 hP.le_mem)
        (j4 hN hP.P_mem (j1 (j5 hN 7 6 hP.le_mem)
          (j6 (j6 (j1 (je hN 8 9 3)
            (j1 (j5 hN 7 9 hP.le_mem)
              (qe hN 7 4 8 0))))))))))))
  have q0O := jG (k := 4) (jG (jp (je hN 4 5 3)
    (j9 hN hP.P_mem (jp (j5 hN 6 1 hP.le_mem)
      (jp (j5 hN 6 5 hP.le_mem)
        (j4 hN hP.P_mem (j1 (j5 hN 7 6 hP.le_mem)
          (j6 (j6 (j1 (je hN 8 9 2)
            (j1 (j5 hN 7 9 hP.le_mem)
              (qe hN 7 8 4 0))))))))))))
  have qt := jr (k := 3) hN 1 (j4 hN hP.P_mem
    (jX hN 2 (jX hN 2
      (j6 (j1 (jm hN 5 6 7) (jm hN 4 7 3))))))
  have ul := j9 (k := 3) hN hP.P_mem (jr hN 2 (jr hN 2
    (z8 (qe hN 3 4 5 1)
      (j1 (j3 ![1, 3, 4, 5] q16)
        (j3 ![1, 3, 4, 5] q0O)))))
  refine j8 (j6 (j1
    (j3 ![0, 2] (zj hN))
    (j1 qt ul))) fun v hv => ?_
  constructor
  · rintro ⟨va, q1V, ⟨ho, hva⟩, hs, hr⟩
    change (v 0).IsOrdinal at ho; change va = qq N (v 0) at hva
    refine ⟨ho, fun z hz => ?_, fun p hp τ₁ hτ₁ τ₂ hτ₂ => ?_⟩
    · rcases hs z hz with ⟨p, hp, τ₁, h₁, τ₂, h₂, q, _, hq, hzq⟩
      change q = pair τ₁ τ₂ at hq; change z = pair p q at hzq; rw [hzq, hq, ← hva]
      exact pair_mem_prod.2 ⟨hp, pair_mem_prod.2 ⟨h₁, h₂⟩⟩
    · have hτ₁' : τ₁ ∈ va := hva ▸ hτ₁
      have hτ₂' : τ₂ ∈ va := hva ▸ hτ₂; have h1N := hN.2.1 va q1V τ₁ hτ₁'
      have h2N := hN.2.1 va q1V τ₂ hτ₂'
      refine (hr p hp τ₁ hτ₁' τ₂ hτ₂').trans (and_congr ?_ ?_)
      · constructor
        · intro h σ₁ q₁ h₁ r hrp hrq₁
          rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
          rcases h σ₁ hσ₁ q₁ hq₁ h₁ r (hP.left_mem hrp) hrp hrq₁
            with ⟨s, hsP, hsr, σ₂, _, q₂, _, h₂, hsq₂, hF⟩
          exact ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hF⟩
        · intro h σ₁ _ q₁ _ h₁ r _ hrp hrq₁
          rcases h σ₁ q₁ h₁ r hrp hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hF⟩
          rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
          exact ⟨s, hsP, hsr, σ₂, hσ₂, q₂, hq₂, h₂, hsq₂, hF⟩
      · constructor
        · intro h σ₂ q₂ h₂ r hrp hrq₂
          rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
          rcases h σ₂ hσ₂ q₂ hq₂ h₂ r (hP.left_mem hrp) hrp hrq₂
            with ⟨s, hsP, hsr, σ₁, _, q₁, _, h₁, hsq₁, hF⟩
          exact ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hF⟩
        · intro h σ₂ _ q₂ _ h₂ r _ hrp hrq₂
          rcases h σ₂ q₂ h₂ r hrp hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hF⟩
          rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
          exact ⟨s, hsP, hsr, σ₁, hσ₁, q₁, hq₁, h₁, hsq₁, hF⟩
  · rintro ⟨ho, hs, hr⟩
    refine ⟨qq N (v 0), xr hN (hv 0) ho, ⟨ho, rfl⟩, fun z hz => ?_, fun p hp τ₁ hτ₁ τ₂ hτ₂ => ?_⟩
    · rcases mem_prod.1 (hs hz) with ⟨p, hp, w, hw, rfl⟩
      rcases mem_prod.1 hw with ⟨τ₁, h₁, τ₂, h₂, rfl⟩
      exact ⟨p, hp, τ₁, h₁, τ₂, h₂, pair τ₁ τ₂, jD hN (jw.1 h₁).2 (jw.1 h₂).2, rfl, rfl⟩
    · have h1N := (jw.1 hτ₁).2
      have h2N := (jw.1 hτ₂).2
      refine (hr p hp τ₁ hτ₁ τ₂ hτ₂).trans (and_congr ?_ ?_)
      · constructor
        · intro h σ₁ _ q₁ _ h₁ r _ hrp hrq₁
          rcases h σ₁ q₁ h₁ r hrp hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hF⟩
          rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
          exact ⟨s, hsP, hsr, σ₂, hσ₂, q₂, hq₂, h₂, hsq₂, hF⟩
        · intro h σ₁ q₁ h₁ r hrp hrq₁
          rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
          rcases h σ₁ hσ₁ q₁ hq₁ h₁ r (hP.left_mem hrp) hrp hrq₁
            with ⟨s, hsP, hsr, σ₂, _, q₂, _, h₂, hsq₂, hF⟩
          exact ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hF⟩
      · constructor
        · intro h σ₂ _ q₂ _ h₂ r _ hrp hrq₂
          rcases h σ₂ q₂ h₂ r hrp hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hF⟩
          rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
          exact ⟨s, hsP, hsr, σ₁, hσ₁, q₁, hq₁, h₁, hsq₁, hF⟩
        · intro h σ₂ q₂ h₂ r hrp hrq₂
          rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
          rcases h σ₂ hσ₂ q₂ hq₂ h₂ r (hP.left_mem hrp) hrp hrq₂
            with ⟨s, hsP, hsr, σ₁, _, q₁, _, h₁, hsq₁, hF⟩
          exact ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hF⟩
private theorem uc {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one) :
    ∀ α ∈ N, α.IsOrdinal → ∃ F ∈ N, vJ N P le α F := by
  intro α
  induction α using ZFSet.inductionOn with
  | _ α ih =>
    intro hα x9
    have hVa := xr hN hα x9; have k4 := q2 hN hP.P_mem (q2 hN hVa hVa)
    have u1 := j4 (k := 3) hN hα (j6 (j1
      (j3 ![3, 4] (ww hN hP))
      (qe hN 0 1 2 4)))
    have vh : ∀ {s σ₁ σ₂}, s ∈ P → σ₁.rank + 1 < α.rank → σ₂.rank + 1 < α.rank → σ₁ ∈ N → σ₂ ∈ N →
        ((∃ β ∈ α, ∃ F ∈ N, vJ N P le β F ∧ pair s (pair σ₁ σ₂) ∈ F) ↔ q9 P le s σ₁ σ₂) := by
      intro s σ₁ σ₂ hs h1 h2 hσ₁ hσ₂
      constructor
      · rintro ⟨_, _, F, _, hF, hm⟩
        rcases pair_mem_prod.1 (pair_mem_prod.1 (hF.2.1 hm)).2 with ⟨hv₁, hv₂⟩
        exact (y7 hN hF hs hv₁ hv₂).1 hm
      · intro hf
        let o := max (σ₁.rank + 1) (σ₂.rank + 1)
        have hβ : o.toZFSet ∈ α := by
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact max_lt h1 h2
        rcases ih _ hβ (hN.2.1 α hα _ hβ) (x9.mem hβ) with ⟨F, hFN, hF⟩
        have hv₁ : σ₁ ∈ qq N o.toZFSet := jw.2
          ⟨by rw [rank_toZFSet]; exact lt_of_lt_of_le (lt_add_one_iff.2 le_rfl) (le_max_left
            (σ₁.rank + 1) (σ₂.rank + 1)), hσ₁⟩
        have hv₂ : σ₂ ∈ qq N o.toZFSet := jw.2
          ⟨by rw [rank_toZFSet]; exact lt_of_lt_of_le (lt_add_one_iff.2 le_rfl) (le_max_right
            (σ₁.rank + 1) (σ₂.rank + 1)), hσ₂⟩
        exact ⟨o.toZFSet, hβ, F, hFN, hF, (y7 hN hF hs hv₁ hv₂).2 hf⟩
    have q05 := jG (k := 3) (jG (jp (je hN 3 4 1)
      (j9 hN hP.P_mem (jp (j5 hN 5 0 hP.le_mem)
        (jp (j5 hN 5 4 hP.le_mem)
          (j4 hN hP.P_mem (j1 (j5 hN 6 5 hP.le_mem)
            (j6 (j6 (j1 (je hN 7 8 2)
              (j1 (j5 hN 6 8 hP.le_mem)
                (j3 ![6, 3, 7] u1))))))))))))
    have kn : jc N (fun v : fV 1 => ∃ p ∈ P, ∃ τ₁ ∈ qq N α, ∃ τ₂ ∈ qq N α,
          v 0 = pair p (pair τ₁ τ₂) ∧ q9 P le p τ₁ τ₂) := by
      have q3Y := j4 (k := 1) hN hP.P_mem
        (j4 hN hVa (j4 hN hVa (j1
          (j6 (j1 (jm hN 2 3 4) (jm hN 1 4 0)))
          (j1 (j3 ![1, 2, 3] q05)
            (j3 ![1, 3, 2] q05)))))
      refine j8 q3Y fun v _ => exists_congr fun p => and_congr_right fun _ =>
        exists_congr fun τ₁ => and_congr_right fun hτ₁ =>
        exists_congr fun τ₂ => and_congr_right fun hτ₂ => ?_
      have h1N := (jw.1 hτ₁).2; have h2N := (jw.1 hτ₂).2
      have hrk : ∀ {σ q τ}, τ ∈ qq N α → pair σ q ∈ τ → σ.rank + 1 < α.rank :=
        fun hτ hp => lt_of_le_of_lt (add_one_le_of_lt (jf hp))
          (jw.1 hτ).1
      refine and_congr ?_ ?_
      · exact ⟨fun ⟨w, _, hw, hv⟩ => hv.trans (congrArg (pair p) hw),
          fun hv => ⟨pair τ₁ τ₂, jD hN h1N h2N, rfl, hv⟩⟩
      · rw [qZ]
        refine and_congr ?_ ?_
        · constructor
          · intro h σ₁ q₁ h₁ r hrp hrq₁
            rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
            rcases h σ₁ hσ₁ q₁ hq₁ h₁ r (hP.left_mem hrp) hrp hrq₁
              with ⟨s, hsP, hsr, σ₂, hσ₂, q₂, _, h₂, hsq₂, hp'⟩
            exact ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂,
              (vh hsP (hrk hτ₁ h₁) (hrk hτ₂ h₂) hσ₁ hσ₂).1 hp'⟩
          · intro h σ₁ hσ₁ q₁ _ h₁ r _ hrp hrq₁
            rcases h σ₁ q₁ h₁ r hrp hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hf⟩
            rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
            exact ⟨s, hsP, hsr, σ₂, hσ₂, q₂, hq₂, h₂, hsq₂,
              (vh hsP (hrk hτ₁ h₁) (hrk hτ₂ h₂) hσ₁ hσ₂).2 hf⟩
        · constructor
          · intro h σ₂ q₂ h₂ r hrp hrq₂
            rcases jh hN (hN.2.1 τ₂ h2N _ h₂) with ⟨hσ₂, hq₂⟩
            rcases h σ₂ hσ₂ q₂ hq₂ h₂ r (hP.left_mem hrp) hrp hrq₂
              with ⟨s, hsP, hsr, σ₁, hσ₁, q₁, _, h₁, hsq₁, hp'⟩
            exact ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁,
              ko ((vh hsP (hrk hτ₂ h₂) (hrk hτ₁ h₁) hσ₂ hσ₁).1 hp')⟩
          · intro h σ₂ hσ₂ q₂ _ h₂ r _ hrp hrq₂
            rcases h σ₂ q₂ h₂ r hrp hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hf⟩
            rcases jh hN (hN.2.1 τ₁ h1N _ h₁) with ⟨hσ₁, hq₁⟩
            exact ⟨s, hsP, hsr, σ₁, hσ₁, q₁, hq₁, h₁, hsq₁,
              (vh hsP (hrk hτ₂ h₂) (hrk hτ₁ h₁) hσ₂ hσ₁).2 (ko hf)⟩
    have hFN := ja hN k4 kn
    set F := (P.prod ((qq N α).prod (qq N α))).sep fun z => ∃ p ∈ P, ∃ τ₁ ∈ qq N α, ∃ τ₂ ∈ qq N α,
        ![z] 0 = pair p (pair τ₁ τ₂) ∧ q9 P le p τ₁ τ₂
    have f2 : ∀ {p τ₁ τ₂}, p ∈ P → τ₁ ∈ qq N α → τ₂ ∈ qq N α →
        (pair p (pair τ₁ τ₂) ∈ F ↔ q9 P le p τ₁ τ₂) := by
      intro p τ₁ τ₂ hp h₁ h₂; simp only [F, mem_sep, Matrix.cons_val_zero]
      constructor
      · rintro ⟨_, p', _, τ₁', _, τ₂', _, heq, hf⟩
        rcases pair_inj.1 heq with ⟨rfl, heq'⟩; rcases pair_inj.1 heq' with ⟨rfl, rfl⟩; exact hf
      · intro hf
        exact ⟨pair_mem_prod.2 ⟨hp, pair_mem_prod.2 ⟨h₁, h₂⟩⟩, p, hp, τ₁, h₁, τ₂, h₂, rfl, hf⟩
    have wl : ∀ {σ q τ}, τ ∈ qq N α → pair σ q ∈ τ → σ ∈ qq N α := by
      intro σ q τ hτ hp; rw [jw] at hτ ⊢
      exact ⟨lt_trans (jf hp) hτ.1, (jh hN (hN.2.1 τ hτ.2 _ hp)).1⟩
    refine ⟨F, hFN, x9, sep_subset, fun p hp τ₁ hτ₁ τ₂ hτ₂ => ?_⟩
    rw [f2 hp hτ₁ hτ₂, qZ]
    refine and_congr ?_ ?_
    · exact forall_congr' fun σ₁ => forall_congr' fun q₁ => imp_congr_right fun h₁ =>
        forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun s => and_congr_right fun hsP => and_congr_right fun _ =>
        exists_congr fun σ₂ => exists_congr fun q₂ => and_congr_right fun h₂ =>
        and_congr_right fun _ => (f2 hsP (wl hτ₁ h₁) (wl hτ₂ h₂)).symm
    · exact forall_congr' fun σ₂ => forall_congr' fun q₂ => imp_congr_right fun h₂ =>
        forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun s => and_congr_right fun hsP => and_congr_right fun _ =>
        exists_congr fun σ₁ => exists_congr fun q₁ => and_congr_right fun h₁ =>
        and_congr_right fun _ => (f2 hsP (wl hτ₁ h₁) (wl hτ₂ h₂)).symm
private theorem yn {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one) :
    jc N (fun v : fV 3 => v 0 ∈ P ∧ q9 P le (v 0) (v 1) (v 2)) := by
  have h := j1 (jx (k := 3) hP.P_mem 0)
    (j6 (j6 (j1
      (j3 ![3, 4] (ww hN hP))
      (qe hN 0 1 2 4))))
  refine j8 h fun v hv => and_congr_right fun hp => ?_
  constructor
  · rintro ⟨_, _, F, _, hF, hm⟩
    rcases pair_mem_prod.1 (pair_mem_prod.1 (hF.2.1 hm)).2 with ⟨h₁, h₂⟩
    exact (y7 hN hF hp h₁ h₂).1 hm
  · intro hf
    let o := max ((v 1).rank + 1) ((v 2).rank + 1)
    have hoN : o.toZFSet ∈ N := by
      rcases le_total ((v 1).rank + 1) ((v 2).rank + 1) with hle | hle
      · rw [show o = (v 2).rank + 1 from max_eq_right hle, Ordinal.toZFSet_add_one]
        have hr := ki hN (v 2) (hv 2); exact kd hN hr hr
      · rw [show o = (v 1).rank + 1 from max_eq_left hle, Ordinal.toZFSet_add_one]
        have hr := ki hN (v 1) (hv 1); exact kd hN hr hr
    rcases uc hN hP o.toZFSet hoN (ZFSet.isOrdinal_toZFSet o) with ⟨F, hFN, hF⟩
    have h₁ : v 1 ∈ qq N o.toZFSet := jw.2
      ⟨by rw [rank_toZFSet]; exact lt_of_lt_of_le (lt_add_one_iff.2 le_rfl) (le_max_left ((v
        1).rank + 1) ((v 2).rank + 1)), hv 1⟩
    have h₂ : v 2 ∈ qq N o.toZFSet := jw.2
      ⟨by rw [rank_toZFSet]; exact lt_of_lt_of_le (lt_add_one_iff.2 le_rfl) (le_max_right ((v
        1).rank + 1) ((v 2).rank + 1)), hv 2⟩
    exact ⟨o.toZFSet, hoN, F, hFN, hF, (y7 hN hF hp h₁ h₂).2 hf⟩
private theorem vX {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one) :
    jc N (fun v : fV 3 => v 0 ∈ P ∧ zD P le (v 0) (v 1) (v 2)) := by
  have h := j1 (jx (k := 3) hP.P_mem 0)
    (j9 hN hP.P_mem (jp (j5 hN 3 0 hP.le_mem)
      (j4 hN hP.P_mem (j1 (j5 hN 4 3 hP.le_mem)
        (j6 (j6 (j1 (je hN 5 6 2)
          (j1 (j5 hN 4 6 hP.le_mem)
            (j3 ![4, 1, 5] (yn hN hP))))))))))
  refine j8 h fun v hv => and_congr_right fun _ => ?_
  constructor
  · intro hm q hqp
    rcases hm q (hP.left_mem hqp) hqp with ⟨s, hsP, hsq, σ₂, _, q₂, _, h₂, hsq₂, _, hf⟩
    exact ⟨s, hsP, hsq, σ₂, q₂, h₂, hsq₂, hf⟩
  · intro hm q _ hqp
    rcases hm q hqp with ⟨s, hsP, hsq, σ₂, q₂, h₂, hsq₂, hf⟩
    rcases jh hN (hN.2.1 (v 2) (hv 2) _ h₂) with ⟨hσ₂, hq₂⟩
    exact ⟨s, hsP, hsq, σ₂, hσ₂, q₂, hq₂, h₂, hsq₂, hsP, hf⟩
private def jv (N : sZ) (C : zZ → Prop) (P le : zZ) :
    Formula → zZ → (eZ) → Prop
  | .eq x y, p, ρ => q9 P le p (ρ x) (ρ y)
  | .mem x y, p, ρ => zD P le p (ρ x) (ρ y)
  | .falsum, _, _ => False
  | .imp φ ψ, p, ρ => ∀ q ∈ P, pair q p ∈ le →
      jv N C P le φ q ρ → x1 P le (fun r => jv N C P le ψ r ρ) q
  | .all x φ, p, ρ => ∀ σ ∈ N, C σ → jv N C P le φ p (updateEnv ρ x σ)
private theorem zs {N : sZ} {C : zZ → Prop}
    {P le one : zZ} (hP : jO N P le one) :
    ∀ (φ : Formula) {p q : zZ} {ρ : eZ}, pair q p ∈ le → jv N C P le φ p ρ → jv N C P le φ q ρ
  | .eq _ _, _, _, _, hqp, h => y9 hP hqp h
  | .mem _ _, _, _, _, hqp, h => v8 hP hqp h
  | .falsum, _, _, _, _, h => h
  | .imp _ _, _, _, _, hqp, h => fun r hrP hrq hf => h r hrP (hP.le_trans hrq hqp) hf
  | .all _ φ, _, _, _, hqp, h => fun σ hσN hσC => zs hP φ hqp (h σ hσN hσC)
private theorem xu {N : sZ} {C : zZ → Prop}
    {P le one : zZ} (hP : jO N P le one) :
    ∀ (φ : Formula) {p : zZ}, p ∈ P → ∀ {ρ : eZ}, x1 P le (fun q => jv N C P le φ q ρ) p →
      jv N C P le φ p ρ
  | .eq _ _, _, _, _, hd => wk hP hd
  | .mem _ _, _, _, _, hd => w7 hP hd
  | .falsum, _, hp, _, hd => let ⟨_, _, _, hf⟩ := hd _ (hP.le_refl _ hp); hf
  | .imp φ ψ, _, _, _, hd => by
    intro q _ hqp hfq r hrq; rcases hd r (hP.le_trans hrq hqp) with ⟨s, hsP, hsr, hfs⟩
    have q2v := zs hP φ (hP.le_trans hsr hrq) hfq
    rcases hfs s hsP (hP.le_refl s hsP) q2v s (hP.le_refl s hsP) with ⟨t, htP, hts, hft⟩
    exact ⟨t, htP, hP.le_trans hts hsr, hft⟩
  | .all _ φ, _, hp, _, hd => fun σ hσN hσC => xu hP φ hp fun q hqp =>
      let ⟨r, hrP, hrq, hfr⟩ := hd q hqp; ⟨r, hrP, hrq, hfr σ hσN hσC⟩
private theorem zN {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one) :
    ∀ (φ : Formula) {k : ℕ} (idx : ℕ → Fin (k + 1)), jc N (fun v : fV (k + 1) =>
        v 0 ∈ P ∧ jv N C P le φ (v 0) (fun n => v (idx n)))
  | .eq x y, _, idx => j3 ![0, idx x, idx y] (yn hN hP)
  | .mem x y, _, idx => j3 ![0, idx x, idx y] (vX hN hP)
  | .falsum, _, _ => j1 (jx hP.P_mem 0) (vO hN.1)
  | .imp φ ψ, k, idx => by
    have ihφ := zN hN hC hP φ (fun n => (idx n).succ)
    have ihψ := zN hN hC hP ψ (fun n => (idx n).succ)
    let gφ : Fin (k + 2) → Fin (k + 2) := Fin.cases (last (k + 1)) fun i => i.castSucc
    let gψ : Fin (k + 2) → Fin (k + 4) :=
      Fin.cases (last (k + 3)) fun i => i.castSucc.castSucc.castSucc
    have h := j1 (jx (k := k + 1) hP.P_mem 0)
      (j9 hN hP.P_mem
        (jp (j5 hN (last (k + 1)) 0 hP.le_mem)
          (jp (j3 gφ ihφ)
            (j9 hN hP.P_mem (jp
              (j5 hN (last (k + 2)) (last (k + 1)).castSucc hP.le_mem)
              (j4 hN hP.P_mem (j1
                (j5 hN (last (k + 3)) (last (k + 2)).castSucc hP.le_mem)
                (j3 gψ ihψ))))))))
    refine j8 h fun v _ => and_congr_right fun _ => ?_
    constructor
    · intro hi q hqP hqp hfq r hrq
      have hgφ0 : @snoc (k + 1) (fun _ => zZ) v q (gφ 0) = q := @snoc_last (k + 1) (fun _ => zZ) q
        v
      have hgφs : (fun n => @snoc (k + 1) (fun _ => zZ) v q (gφ (idx n).succ)) = (fun n => v (idx
        n)) :=
        funext fun n => @snoc_castSucc (k + 1) (fun _ => zZ) q v (idx n)
      have q4q : pair (@snoc (k + 1) (fun _ => zZ) v q (last (k + 1)))
          (@snoc (k + 1) (fun _ => zZ) v q 0) ∈ le := by simpa using hqp
      have gV : jv N C P le φ (@snoc (k + 1) (fun _ => zZ) v q (gφ 0))
          (fun n => @snoc (k + 1) (fun _ => zZ) v q (gφ (idx n).succ)) := by rwa [hgφ0, hgφs]
      have q3l : @snoc (k + 1) (fun _ => zZ) v q (gφ 0) ∈ P := by rwa [hgφ0]
      rcases hi q hqP q4q ⟨q3l, gV⟩
        r (hP.left_mem hrq) (by simpa using hrq) with ⟨s, hsP, hsr, _, hψ'⟩
      have hψ'' : jv N C P le ψ
          (@snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ 0))
          (fun n => @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ (idx n).succ)) := hψ'
      have hgψ0 : @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ 0) = s :=
        @snoc_last (k + 3) (fun _ => zZ) s _
      have hgψs : (fun n => @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ (idx n).succ)) =
          (fun n => v (idx n)) := funext fun n => by simp [gψ]
      rw [hgψ0, hgψs] at hψ''
      exact ⟨s, hsP, by simpa using hsr, hψ''⟩
    · intro hi q hqP hqp ⟨_, hfq⟩ r _ hrq
      have gV : jv N C P le φ (@snoc (k + 1) (fun _ => zZ) v q (gφ 0))
          (fun n => @snoc (k + 1) (fun _ => zZ) v q (gφ (idx n).succ)) := hfq
      have hgφ0 : @snoc (k + 1) (fun _ => zZ) v q (gφ 0) = q := @snoc_last (k + 1) (fun _ => zZ) q
        v
      have hgφs : (fun n => @snoc (k + 1) (fun _ => zZ) v q (gφ (idx n).succ)) = (fun n => v (idx
        n)) :=
        funext fun n => @snoc_castSucc (k + 1) (fun _ => zZ) q v (idx n)
      rw [hgφ0, hgφs] at gV; have hfq := gV
      have hqp : pair q (v 0) ∈ le := by simpa using hqp
      have hrq : pair r q ∈ le := by simpa using hrq
      rcases hi q hqP hqp hfq r hrq with ⟨s, hsP, hsr, hfs⟩
      have hgψ0 : @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ 0) = s :=
        @snoc_last (k + 3) (fun _ => zZ) s _
      have hgψs : (fun n => @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ (idx n).succ)) =
          (fun n => v (idx n)) := funext fun n => by simp [gψ]
      have q3Z : @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ 0) ∈ P := by rwa [hgψ0]
      have fb : jv N C P le ψ (@snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ 0))
          (fun n => @snoc (k + 3) (fun _ => zZ) (snoc (snoc v q) r) s (gψ (idx n).succ)) := by rwa
            [hgψ0, hgψs]
      exact ⟨s, hsP, by simpa using hsr, q3Z, fb⟩
  | .all x φ, k, idx => by
    let q0E : ℕ → Fin (k + 2) := fun n => if n = x then last (k + 1) else (idx n).castSucc
    have ihφ := zN hN hC hP φ q0E
    have h := j1 (jx (k := k + 1) hP.P_mem 0)
      (jG (jp (j3 ![last (k + 1)] hC) ihφ))
    refine j8 h fun v _ => and_congr_right fun hp =>
      forall₂_congr fun σ _ => imp_congr (by simp) ?_
    have uJ : (fun n => @snoc (k + 1) (fun _ => zZ) v σ (q0E n)) = updateEnv (fun n => v (idx n))
      x σ := by
      funext n; dsimp only [q0E, updateEnv]; by_cases hnx : n = x <;> simp [hnx]
    have h0 : @snoc (k + 1) (fun _ => zZ) v σ 0 = v 0 := @snoc_castSucc (k + 1) (fun _ => zZ) σ v
      0
    rw [h0, uJ]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
private theorem zh {N : sZ} {C : zZ → Prop}
    {P le : zZ} :
    ∀ (φ : Formula) {p : zZ} {ρ₁ ρ₂ : eZ}, (∀ v ≤ φ.maxVar, ρ₁ v = ρ₂ v) →
      (jv N C P le φ p ρ₁ ↔ jv N C P le φ p ρ₂)
  | .eq x y, _, _, _, h => by
    simp only [jv, Formula.maxVar] at h ⊢; rw [h x (le_max_left x y), h y (le_max_right x y)]
  | .mem x y, _, _, _, h => by
    simp only [jv, Formula.maxVar] at h ⊢; rw [h x (le_max_left x y), h y (le_max_right x y)]
  | .falsum, _, _, _, _ => Iff.rfl
  | .imp φ ψ, _, _, _, h => by
    simp only [jv, x1, Formula.maxVar] at h ⊢
    exact forall₂_congr fun _ _ => imp_congr_right fun _ => imp_congr
      (zh φ fun v hv => h v (le_trans hv (le_max_left _ _)))
      (forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => and_congr_right fun _ =>
        zh ψ fun v hv => h v (le_trans hv (le_max_right _ _)))
  | .all x φ, _, _, _, h => by
    simp only [jv, Formula.maxVar] at h ⊢
    refine forall₂_congr fun _ _ => imp_congr_right fun _ => zh φ fun v hv => ?_
    by_cases hvx : v = x
    · simp [updateEnv, hvx]
    · simp [updateEnv, hvx, h v (le_trans hv (le_max_right _ _))]
private theorem yq {N : sZ} {m b : ℕ}
    {ρ : eZ} (hρ : ∀ n, ρ n ∈ N)
    {F : (fV b) → (eZ) → Prop}
    (q2o : jc N (fun v : fV (b + m) => F (fun i => v ⟨i.1, by omega⟩)
        (fun n => if h : n < m then v ⟨b + n, by omega⟩ else ρ n))) :
    jc N (fun v : fV b => F v ρ) := by
  have ul : ∀ d : ℕ, ∀ r : ℕ, r + d = m → jc N (fun v : fV (b + r) =>
        F (fun i => v ⟨i.1, by omega⟩)
          (fun n => if h : n < r then v ⟨b + n, by omega⟩ else ρ n)) := by
    intro d
    induction d with
    | zero => intro r hr; subst hr; exact q2o
    | succ d ihd =>
      intro r hr
      have u1 : jc N (fun v : Fin ((b + r) + 1) → zZ =>
          F (fun i => v ⟨i.1, by have := i.2; omega⟩)
            (fun n => if h : n < r + 1 then v ⟨b + n, by omega⟩ else ρ n)) := by
        rcases ihd (r + 1) (by omega) with ⟨θ, τ, hτ, hθ⟩
        refine ⟨θ, τ, hτ, fun w hw => (hθ (fun j => w ⟨j.1, by omega⟩) (fun _ => hw _)).trans ?_⟩
        refine qQ θ fun n _ => ?_
        dsimp only [zV]
        by_cases h1 : n < b + (r + 1)
        · have h2 : n < b + r + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ n < b + r + 1 := by omega
          have h3 : n - (b + (r + 1)) = n - (b + r + 1) := by omega
          simp [h1, h2, h3]
      refine j8 (j6 (j1
        (jn (hρ r) (last (b + r))) u1)) fun v _ => ?_
      have fY : ∀ (a : zZ), (fun i : Fin b => @snoc (b + r) (fun _ => zZ) v a
        ⟨i.1, by have := i.2; omega⟩) = (fun i : Fin b => v ⟨i.1, by omega⟩) := by
        intro a; funext i; have hlt : i.1 < b + r := by omega
        simp [snoc, hlt]
      have q0f : ∀ (a : zZ), a = ρ r →
          (fun n => if h : n < r + 1 then @snoc (b + r) (fun _ => zZ) v a ⟨b + n, by omega⟩ else ρ
            n) =
          (fun n => if h : n < r then v ⟨b + n, by omega⟩ else ρ n) := by
        intro a ha; funext n
        by_cases hnr : n < r
        · have h1 : n < r + 1 := by omega
          have h2 : b + n < b + r := by omega
          simp [hnr, h1, snoc, h2]
        · by_cases hne : n = r
          · subst hne
            have hsn : @snoc (b + n) (fun _ => zZ) v a ⟨b + n, by omega⟩ = a := by
              have : (⟨b + n, by omega⟩ : Fin ((b + n) + 1)) = last (b + n) := rfl
              rw [this, snoc_last]
            rw [dif_pos (Nat.lt_succ_self n), dif_neg (lt_irrefl n), hsn, ha]
          · have h1 : ¬ (n < r + 1) := by omega
            simp [hnr, h1]
      constructor
      · rintro ⟨a, _, ha, hf⟩
        simp only [snoc_last] at ha; rwa [fY a, q0f a ha] at hf
      · intro hf
        refine ⟨ρ r, hρ r, by simp [snoc], ?_⟩
        rwa [fY (ρ r), q0f (ρ r) rfl]
  exact j8 (ul m 0 (Nat.zero_add m)) fun _ _ => Iff.rfl
private theorem ze {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    (φ : Formula) {ρ : eZ} (hρ : ∀ n, ρ n ∈ N) :
    jc N (fun v : fV 1 => v 0 ∈ P ∧ jv N C P le φ (v 0) ρ) := by
  let m := φ.maxVar + 1
  let idx : ℕ → Fin (1 + m) := fun n => if h : n < m then ⟨1 + n, by omega⟩ else 0
  have hfc : jc N (fun v : fV (1 + m) => v 0 ∈ P ∧ jv N C P le φ (v 0) (fun n => v (idx n))) := by
    have heq : 1 + m = m + 1 := Nat.add_comm 1 m
    exact j3 (fun i => i.cast heq.symm)
      (zN hN hC hP φ (fun n => (idx n).cast heq))
  refine yq (m := m) (b := 1)
    (F := fun u σ => u 0 ∈ P ∧ jv N C P le φ (u 0) σ) hρ
    (j8 hfc fun v _ => and_congr_right fun _ => zh φ fun n hn => ?_)
  have hlt : n < m := by omega
  simp [idx, hlt]
private theorem qI {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    (φ : Formula) (x : ℕ) {ρ : eZ} (hρ : ∀ n, ρ n ∈ N) :
    jc N (fun v : fV 2 => v 0 ∈ P ∧ jv N C P le φ (v 0) (updateEnv ρ x (v 1))) := by
  let m := φ.maxVar + 1
  let idx : ℕ → Fin (2 + m) := fun n =>
    if n = x then 1 else if h : n < m then ⟨2 + n, by omega⟩ else 0
  have hfc : jc N (fun v : fV (2 + m) => v 0 ∈ P ∧ jv N C P le φ (v 0) (fun n => v (idx n))) := by
    have heq : 2 + m = (m + 1) + 1 := by omega
    exact j3 (fun i => i.cast heq.symm)
      (zN hN hC hP φ (fun n => (idx n).cast heq))
  refine yq (m := m) (b := 2)
    (F := fun u σ => u 0 ∈ P ∧ jv N C P le φ (u 0) (updateEnv σ x (u 1))) hρ
    (j8 hfc fun v _ => and_congr_right fun _ => zh φ fun n hn => ?_)
  by_cases hnx : n = x
  · subst hnx; dsimp only [idx, updateEnv]; rw [if_pos rfl, if_pos rfl]; exact congrArg v (Fin.ext
    (show 1 % (2 + m) = 1 from mod_eq_of_lt (by omega)))
  · have hlt : n < m := by omega
    simp [idx, updateEnv, hnx, hlt]
private theorem kE {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    (φ : Formula) {x y : ℕ} (_ : x ≠ y) {ρ : eZ} (hρ : ∀ n, ρ n ∈ N) :
    jc N (fun v : fV 3 =>
      v 0 ∈ P ∧ jv N C P le φ (v 0) (updateEnv (updateEnv ρ x (v 1)) y (v 2))) := by
  let m := φ.maxVar + 1
  let idx : ℕ → Fin (3 + m) := fun n =>
    if n = y then 2 else if n = x then 1 else if h : n < m then ⟨3 + n, by omega⟩ else 0
  have hfc : jc N (fun v : fV (3 + m) => v 0 ∈ P ∧ jv N C P le φ (v 0) (fun n => v (idx n))) := by
    have heq : 3 + m = (m + 2) + 1 := by omega
    exact j3 (fun i => i.cast heq.symm)
      (zN hN hC hP φ (fun n => (idx n).cast heq))
  refine yq (m := m) (b := 3)
    (F := fun u σ => u 0 ∈ P ∧ jv N C P le φ (u 0)
      (updateEnv (updateEnv σ x (u 1)) y (u 2))) hρ
    (j8 hfc fun v _ => and_congr_right fun _ => zh φ fun n hn => ?_)
  by_cases hny : n = y
  · subst hny; dsimp only [idx, updateEnv]; rw [if_pos rfl, if_pos rfl]; exact congrArg v (Fin.ext
    (show 2 % (3 + m) = 2 from mod_eq_of_lt (by omega)))
  · by_cases hnx : n = x
    · subst hnx; dsimp only [idx, updateEnv]; rw [if_neg hny, if_neg hny, if_pos rfl, if_pos rfl]
      exact congrArg v (Fin.ext (show 1 % (3 + m) = 1 from mod_eq_of_lt (by omega)))
    · have hlt : n < m := by omega
      simp [idx, updateEnv, hny, hnx, hlt]
private theorem wZ {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i : Fin k) {le p : zZ} (hle : le ∈ N) (hp : p ∈ N) :
    jc N (fun v : fV k => pair (v i) p ∈ le) :=
  j8 (j6 (j1 (jn hp (last k))
    (j5 hN i.castSucc (last k) hle))) fun _ _ =>
    ⟨fun ⟨_, _, h1, h2⟩ => by
        simp only [snoc_last, snoc_castSucc] at h1 h2; exact h1 ▸ h2,
      fun h => ⟨p, hp, by simp only [snoc_last],
        by simpa only [snoc_last, snoc_castSucc] using h⟩⟩
private theorem kP {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G)
    {p : zZ} (hpG : p ∈ G)
    {D : zZ → Prop} (yI : jc N (fun v : fV 1 => D (v 0)))
    (hd : x1 P le D p) :
    ∃ s ∈ G, pair s p ∈ le ∧ D s := by
  have hpN := hN.2.1 P hP.P_mem p (hG.sub p hpG)
  have kn : jc N (fun v : fV 1 => (pair (v 0) p ∈ le ∧ D (v 0)) ∨
        ∀ t ∈ P, pair t (v 0) ∈ le → ¬ (pair t p ∈ le)) :=
    qJ (j1 (wZ hN 0 hP.le_mem hpN) yI)
      (j9 hN hP.P_mem (jp (j5 hN 1 0 hP.le_mem)
        (q5 (wZ hN 1 hP.le_mem hpN))))
  have hEN := ja hN hP.P_mem kn
  have hEd : yC P le (P.sep fun s => (pair (![s] 0) p ∈ le ∧ D (![s] 0)) ∨
        ∀ t ∈ P, pair t (![s] 0) ∈ le → ¬ (pair t p ∈ le)) := by
    refine ⟨sep_subset, fun u huP => ?_⟩
    by_cases uN : ∃ t ∈ P, pair t u ∈ le ∧ pair t p ∈ le
    · rcases uN with ⟨t, _, htu, htp⟩
      rcases hd t htp with ⟨s, hsP, hst, hDs⟩
      exact ⟨s, mem_sep.2 ⟨hsP, inl ⟨hP.le_trans hst htp, hDs⟩⟩, hP.le_trans hst htu⟩
    · exact ⟨u, mem_sep.2 ⟨huP, inr fun t htP htu htp => uN ⟨t, htP, htu, htp⟩⟩, hP.le_refl u huP⟩
  rcases hG.gen _ hEN hEd with ⟨s, hsG, hsE⟩
  rcases (mem_sep.1 hsE).2 with ⟨hsp, hDs⟩ | fT
  · exact ⟨s, hsG, hsp, hDs⟩
  · rcases hG.dir hsG hpG with ⟨t, htG, hts, htp⟩
    exact elim (fT t (hG.sub t htG) hts htp)
private theorem yL {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G) :
    ∀ {τ₁ τ₂ : zZ}, τ₁ ∈ N → τ₂ ∈ N → (jl G τ₁ = jl G τ₂ ↔ ∃ p ∈ G, q9 P le p τ₁ τ₂) := by
  have uv : ∀ (o : Ordinal.{0}) {τ₁ τ₂ : zZ}, max τ₁.rank τ₂.rank = o → τ₁ ∈ N → τ₂ ∈ N →
      (jl G τ₁ = jl G τ₂ ↔ ∃ p ∈ G, q9 P le p τ₁ τ₂) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro τ₁ τ₂ ho hτ₁ hτ₂
      constructor
      · intro heq
        have q2Z : ∀ {tA tB : zZ}, tA ∈ N → tB ∈ N → jc N (fun v : fV 1 =>
              ∃ σ₁ ∈ N, ∃ q₁ ∈ N, pair σ₁ q₁ ∈ tA ∧ pair (v 0) q₁ ∈ le ∧
                ∀ s ∈ P, pair s (v 0) ∈ le →
                  ∀ σ₂ ∈ N, ∀ q₂ ∈ N, pair σ₂ q₂ ∈ tB → pair s q₂ ∈ le →
                    ¬ (s ∈ P ∧ q9 P le s σ₁ σ₂)) := fun htA htB =>
          j6 (j6 (j1 (j5 hN 1 2 htA)
            (j1 (j5 hN 0 2 hP.le_mem)
              (j9 hN hP.P_mem (jp (j5 hN 3 0 hP.le_mem)
                (jG (jG (jp (j5 hN 4 5 htB)
                  (jp (j5 hN 3 5 hP.le_mem)
                    (q5 (j3 ![3, 1, 4] (yn hN hP))))))))))))
        have fv : jc N (fun v : fV 1 => v 0 ∈ P ∧ q9 P le (v 0) τ₁ τ₂) :=
          ze hN (C := fun _ => True) (xA (k := 1) hN.1) hP (.eq 0 1)
            (show ∀ n, (if n = 0 then τ₁ else τ₂) ∈ N from fun n => by
              split_ifs <;> assumption)
        have yI := qJ fv (qJ (q2Z hτ₁ hτ₂) (q2Z hτ₂ hτ₁)); have hDN := ja hN hP.P_mem yI
        rcases hG.gen _ hDN ⟨sep_subset, fun p₀ hp₀ => by
          by_cases hf : q9 P le p₀ τ₁ τ₂
          · exact ⟨p₀, mem_sep.2 ⟨hp₀, inl ⟨hp₀, hf⟩⟩, hP.le_refl p₀ hp₀⟩
          · rw [qZ] at hf
            by_cases h1 : ∀ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ → ∀ r, pair r p₀ ∈ le → pair r q₁ ∈ le →
                  ∃ s ∈ P, pair s r ∈ le ∧ ∃ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ ∧ pair s q₂ ∈ le ∧
                      q9 P le s σ₁ σ₂
            · have h2 : ∃ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ ∧ ∃ r, pair r p₀ ∈ le ∧ pair r q₂ ∈ le ∧
                    ∀ s ∈ P, pair s r ∈ le → ∀ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ → pair s q₁ ∈ le →
                        ¬ q9 P le s σ₁ σ₂ := by
                by_contra hn; apply hf; refine ⟨h1, fun σ₂ q₂ h₂ r hrp hrq₂ => ?_⟩
                by_contra hno
                exact hn ⟨σ₂, q₂, h₂, r, hrp, hrq₂, fun s hsP hsr σ₁ q₁ h₁ hsq₁ hfs =>
                  hno ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hfs⟩⟩
              rcases h2 with ⟨σ₂, q₂, h₂, r, hrp₀, hrq₂, hno⟩
              rcases jh hN (hN.2.1 τ₂ hτ₂ _ h₂) with ⟨hσ₂, hq₂⟩
              exact ⟨r, mem_sep.2 ⟨hP.left_mem hrp₀, inr (inr
                ⟨σ₂, hσ₂, q₂, hq₂, h₂, hrq₂, fun s hsP hsr σ₁ _ q₁ _ h₁ hsq₁ ⟨_, hfs⟩ =>
                    hno s hsP hsr σ₁ q₁ h₁ hsq₁ (ko hfs)⟩)⟩, hrp₀⟩
            · have h1' : ∃ σ₁ q₁, pair σ₁ q₁ ∈ τ₁ ∧ ∃ r, pair r p₀ ∈ le ∧ pair r q₁ ∈ le ∧
                    ∀ s ∈ P, pair s r ∈ le → ∀ σ₂ q₂, pair σ₂ q₂ ∈ τ₂ → pair s q₂ ∈ le →
                        ¬ q9 P le s σ₁ σ₂ := by
                by_contra hn; apply h1; intro σ₁ q₁ h₁' r hrp hrq₁; by_contra hno
                exact hn ⟨σ₁, q₁, h₁', r, hrp, hrq₁, fun s hsP hsr σ₂ q₂ h₂ hsq₂ hfs =>
                  hno ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hfs⟩⟩
              rcases h1' with ⟨σ₁, q₁, h₁', r, hrp₀, hrq₁, hno⟩
              rcases jh hN (hN.2.1 τ₁ hτ₁ _ h₁') with ⟨hσ₁, hq₁⟩
              exact ⟨r, mem_sep.2 ⟨hP.left_mem hrp₀, inr (inl
                ⟨σ₁, hσ₁, q₁, hq₁, h₁', hrq₁, fun s hsP hsr σ₂ _ q₂ _ h₂ hsq₂ ⟨_, hfs⟩ =>
                    hno s hsP hsr σ₂ q₂ h₂ hsq₂ hfs⟩)⟩, hrp₀⟩⟩ with ⟨p, hpG, hpD⟩
        rcases (mem_sep.1 hpD).2 with ⟨_, hf⟩ | hb1 | hb2
        · exact ⟨p, hpG, hf⟩
        · rcases hb1 with ⟨σ₁, hσ₁, q₁, _, h₁, hpq₁, hno⟩
          have qg : jl G σ₁ ∈ jl G τ₂ := heq ▸ jE.2 ⟨σ₁, q₁, hG.up hpG hpq₁, h₁, rfl⟩
          rcases jE.1 qg with ⟨σ₂, q₂, hq₂G, h₂, vu⟩
          rcases jh hN (hN.2.1 τ₂ hτ₂ _ h₂) with ⟨hσ₂, hq₂⟩
          rcases (ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁) (jf h₂))
            rfl hσ₁ hσ₂).1 vu.symm with ⟨p', fG, hfp'⟩
          rcases hG.dir hpG hq₂G with ⟨t, htG, htp, htq₂⟩
          rcases hG.dir htG fG with ⟨s, hsG, hst, hsp'⟩
          exact elim (hno s (hG.sub s hsG) (hP.le_trans hst htp) σ₂ hσ₂ q₂ hq₂ h₂
            (hP.le_trans hst htq₂) ⟨hG.sub s hsG, y9 hP hsp' hfp'⟩)
        · rcases hb2 with ⟨σ₂, hσ₂, q₂, _, h₂, hpq₂, hno⟩
          have qg : jl G σ₂ ∈ jl G τ₁ := heq.symm ▸ jE.2 ⟨σ₂, q₂, hG.up hpG hpq₂, h₂, rfl⟩
          rcases jE.1 qg with ⟨σ₁, q₁, hq₁G, h₁, vu⟩
          rcases jh hN (hN.2.1 τ₁ hτ₁ _ h₁) with ⟨hσ₁, hq₁⟩
          rcases (ih (max σ₁.rank σ₂.rank) (ho ▸ za (jf h₁) (jf h₂))
            rfl hσ₁ hσ₂).1 vu with ⟨p', fG, hfp'⟩
          rcases hG.dir hpG hq₁G with ⟨t, htG, htp, htq₁⟩
          rcases hG.dir htG fG with ⟨s, hsG, hst, hsp'⟩
          exact elim (hno s (hG.sub s hsG) (hP.le_trans hst htp) σ₁ hσ₁ q₁ hq₁ h₁
            (hP.le_trans hst htq₁) ⟨hG.sub s hsG, ko (y9 hP hsp' hfp')⟩)
      · rintro ⟨p, hpG, hfp⟩
        have qt : ∀ {tA tB : zZ}, max tA.rank tB.rank = o →
            tA ∈ N → tB ∈ N → q9 P le p tA tB → jl G tA ⊆ jl G tB := by
          intro tA tB ho' htA htB hf z hz; rcases jE.1 hz with ⟨σ₁, q₁, hq₁G, h₁, rfl⟩
          have hσ₁ := (jh hN (hN.2.1 tA htA _ h₁)).1
          rcases hG.dir hpG hq₁G with ⟨r, hrG, hrp, hrq₁⟩
          have hfeqσ : jc N (fun v : fV 2 => v 0 ∈ P ∧ q9 P le (v 0) σ₁ (v 1)) :=
            j8 (qI hN (C := fun _ => True) (xA (k := 1) hN.1) hP (.eq 0 1) 1 (fun _ => hσ₁)) (fun
              _ _ => Iff.rfl)
          have yI : jc N (fun v : fV 1 =>
              ∃ σ₂ ∈ N, ∃ q₂ ∈ N, pair σ₂ q₂ ∈ tB ∧ pair (v 0) q₂ ∈ le ∧
                (v 0 ∈ P ∧ q9 P le (v 0) σ₁ σ₂)) :=
            j6 (j6 (j1 (j5 hN 1 2 htB)
              (j1 (j5 hN 0 2 hP.le_mem)
                (j3 ![0, 1] hfeqσ))))
          rcases kP hN hP hG (D := fun q => ∃ σ₂ ∈ N, ∃ q₂ ∈ N,
              pair σ₂ q₂ ∈ tB ∧ pair q q₂ ∈ le ∧ (q ∈ P ∧ q9 P le q σ₁ σ₂))
            hrG yI (fun r' q2l => by
            rcases (qZ.1 hf).1 σ₁ q₁ h₁ r' (hP.le_trans q2l hrp)
              (hP.le_trans q2l hrq₁) with ⟨s, hsP, hsr', σ₂, q₂, h₂, hsq₂, hfs⟩
            rcases jh hN (hN.2.1 tB htB _ h₂) with ⟨hσ₂, hq₂⟩
            exact ⟨s, hsP, hsr', σ₂, hσ₂, q₂, hq₂, h₂, hsq₂, hsP, hfs⟩)
            with ⟨s, hsG, _, σ₂, hσ₂, q₂, _, h₂, hsq₂, _, hfs⟩
          have vu := (ih (max σ₁.rank σ₂.rank) (ho' ▸ za (jf h₁) (jf h₂))
            rfl hσ₁ hσ₂).2 ⟨s, hsG, hfs⟩
          exact jE.2 ⟨σ₂, q₂, hG.up hsG hsq₂, h₂, vu.symm⟩
        exact subset_antisymm (qt ho hτ₁ hτ₂ hfp)
          (qt (max_comm τ₂.rank τ₁.rank ▸ ho) hτ₂ hτ₁ (ko hfp))
  intro τ₁ τ₂ h₁ h₂; exact uv (max τ₁.rank τ₂.rank) rfl h₁ h₂
private theorem x6 {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G)
    {τ₁ τ₂ : zZ} (hτ₁ : τ₁ ∈ N) (hτ₂ : τ₂ ∈ N) :
    jl G τ₁ ∈ jl G τ₂ ↔ ∃ p ∈ G, zD P le p τ₁ τ₂ := by
  constructor
  · intro qg
    rcases jE.1 qg with ⟨σ₂, q₂, hq₂G, h₂, vu⟩; have hσ₂ := (jh hN (hN.2.1 τ₂ hτ₂ _ h₂)).1
    rcases (yL hN hP hG hτ₁ hσ₂).1 vu.symm with ⟨p₁, hp₁G, hfp₁⟩
    rcases hG.dir hq₂G hp₁G with ⟨p, hpG, hpq₂, hpp₁⟩
    exact ⟨p, hpG, fun r hrp => ⟨r, hP.left_mem hrp, hP.le_refl r (hP.left_mem hrp),
      σ₂, q₂, h₂, hP.le_trans hrp hpq₂, y9 hP (hP.le_trans hrp hpp₁) hfp₁⟩⟩
  · rintro ⟨p, hpG, hfp⟩
    have fv : jc N (fun v : fV 2 => v 0 ∈ P ∧ q9 P le (v 0) τ₁ (v 1)) :=
      j8 (qI hN (C := fun _ => True) (xA (k := 1) hN.1) hP (.eq 0 1) 1 (fun _ => hτ₁)) (fun _ _ =>
        Iff.rfl)
    have yI : jc N (fun v : fV 1 => ∃ σ₂ ∈ N, ∃ q₂ ∈ N, pair σ₂ q₂ ∈ τ₂ ∧ pair (v 0) q₂ ∈ le ∧
          (v 0 ∈ P ∧ q9 P le (v 0) τ₁ σ₂)) :=
      j6 (j6 (j1 (j5 hN 1 2 hτ₂)
        (j1 (j5 hN 0 2 hP.le_mem)
          (j3 ![0, 1] fv))))
    rcases kP hN hP hG (D := fun q => ∃ σ₂ ∈ N, ∃ q₂ ∈ N,
        pair σ₂ q₂ ∈ τ₂ ∧ pair q q₂ ∈ le ∧ (q ∈ P ∧ q9 P le q τ₁ σ₂))
      hpG yI (fun q hqp => by
      rcases hfp q hqp with ⟨s, hsP, hsq, σ₂, q₂, h₂, hsq₂, hfs⟩
      rcases jh hN (hN.2.1 τ₂ hτ₂ _ h₂) with ⟨hσ₂, hq₂⟩
      exact ⟨s, hsP, hsq, σ₂, hσ₂, q₂, hq₂, h₂, hsq₂, hsP, hfs⟩)
      with ⟨s, hsG, _, σ₂, hσ₂, q₂, _, h₂, hsq₂, _, hfs⟩
    exact jE.2 ⟨σ₂, q₂, hG.up hsG hsq₂, h₂, ((yL hN hP hG hτ₁ hσ₂).2 ⟨s, hsG, hfs⟩).symm⟩
private theorem qu {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (hC : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G) :
    ∀ (φ : Formula) {ρ : eZ}, (∀ n, ρ n ∈ N) → (Satisfies (kL N C G) φ (jl G ∘ ρ) ↔
        ∃ p ∈ G, jv N C P le φ p ρ)
  | .eq x y, ρ, hρ => yL hN hP hG (hρ x) (hρ y)
  | .mem x y, ρ, hρ => x6 hN hP hG (hρ x) (hρ y)
  | .falsum, _, _ => ⟨elim, fun ⟨_, _, h⟩ => h⟩
  | .imp φ ψ, ρ, hρ => by
    simp only [Satisfies]; rw [qu hN hC hP hG φ hρ, qu hN hC hP hG ψ hρ]
    constructor
    · intro q37
      have q1Q := ze hN hC hP (.imp φ ψ) hρ; have hfφ := ze hN hC hP φ hρ
      have hfψ := ze hN hC hP ψ hρ
      have yI := qJ q1Q (j1 hfφ
        (j9 hN hP.P_mem (jp (j5 hN 1 0 hP.le_mem)
          (q5 (j3 ![1] hfψ)))))
      have hDN := ja hN hP.P_mem yI
      rcases hG.gen _ hDN ⟨sep_subset, fun p₀ hp₀ => by
        by_cases hf : jv N C P le (.imp φ ψ) p₀ ρ
        · exact ⟨p₀, mem_sep.2 ⟨hp₀, inl ⟨hp₀, hf⟩⟩, hP.le_refl p₀ hp₀⟩
        · have hex : ∃ q ∈ P, pair q p₀ ∈ le ∧ jv N C P le φ q ρ ∧ ∃ r, pair r q ∈ le ∧
                ∀ s ∈ P, pair s r ∈ le → ¬ jv N C P le ψ s ρ := by
            by_contra hn; apply hf; intro q hqP hqp hfq r hrq; by_contra hno
            exact hn ⟨q, hqP, hqp, hfq, r, hrq, fun s hsP hsr hfs => hno ⟨s, hsP, hsr, hfs⟩⟩
          rcases hex with ⟨_, _, hqp₀, hfq, r, hrq, hno⟩; have hrP := hP.left_mem hrq
          exact ⟨r, mem_sep.2 ⟨hrP, inr ⟨⟨hrP, zs hP φ hrq hfq⟩,
            fun s hsP hsr ⟨_, hfs⟩ => hno s hsP hsr hfs⟩⟩, hP.le_trans hrq hqp₀⟩⟩
        with ⟨p, hpG, hpD⟩
      rcases (mem_sep.1 hpD).2 with ⟨_, hf⟩ | ⟨⟨_, hfq⟩, hno⟩
      · exact ⟨p, hpG, hf⟩
      · rcases q37 ⟨p, hpG, hfq⟩ with ⟨p₂, hp₂G, hfψ₂⟩
        rcases hG.dir hpG hp₂G with ⟨r, hrG, hrp, hrp₂⟩
        exact elim (hno r (hG.sub r hrG) hrp
          ⟨hG.sub r hrG, zs hP ψ hrp₂ hfψ₂⟩)
    · rintro ⟨p, hpG, hfp⟩ ⟨p₁, hp₁G, hfp₁⟩
      rcases hG.dir hpG hp₁G with ⟨q, hqG, hqp, hqp₁⟩
      have hd := hfp q (hG.sub q hqG) hqp (zs hP φ hqp₁ hfp₁); have hfψ := ze hN hC hP ψ hρ
      rcases kP hN hP hG hqG hfψ
        (D := fun r => r ∈ P ∧ jv N C P le ψ r ρ)
        (fun r hrq => let ⟨s, hsP, hsr, hfs⟩ := hd r hrq; ⟨s, hsP, hsr, hsP, hfs⟩)
        with ⟨s, hsG, _, _, hfs⟩
      exact ⟨s, hsG, hfs⟩
  | .all x φ, ρ, hρ => by
    simp only [Satisfies]
    constructor
    · intro kM
      have q2S := ze hN hC hP (.all x φ) hρ; have hfφ1 := qI hN hC hP φ x hρ
      have yI := qJ q2S (j6 (j1 (j3 ![1] hC)
        (j9 hN hP.P_mem (jp (j5 hN 2 0 hP.le_mem)
          (q5 (j3 ![2, 1] hfφ1))))))
      have hDN := ja hN hP.P_mem yI
      rcases hG.gen _ hDN ⟨sep_subset, fun p₀ hp₀ => by
        by_cases hf : jv N C P le (.all x φ) p₀ ρ
        · exact ⟨p₀, mem_sep.2 ⟨hp₀, inl ⟨hp₀, hf⟩⟩, hP.le_refl p₀ hp₀⟩
        · have hex : ∃ σ ∈ N, C σ ∧ ¬ jv N C P le φ p₀ (updateEnv ρ x σ) := by
            by_contra hn; apply hf; intro σ hσN hσC; by_contra hnf; exact hn ⟨σ, hσN, hσC, hnf⟩
          rcases hex with ⟨σ, hσN, hσC, hnf⟩
          have q3d : ∃ q, pair q p₀ ∈ le ∧ ∀ r ∈ P, pair r q ∈ le →
              ¬ jv N C P le φ r (updateEnv ρ x σ) := by
            by_contra hn; apply hnf
            refine xu hP φ hp₀ fun q hqp₀ => ?_
            by_contra hno
            exact hn ⟨q, hqp₀, fun r hrP hrq hfr => hno ⟨r, hrP, hrq, hfr⟩⟩
          rcases q3d with ⟨q, hqp₀, hno⟩
          exact ⟨q, mem_sep.2 ⟨hP.left_mem hqp₀, inr ⟨σ, hσN, hσC,
            fun r hrP hrq ⟨_, hfr⟩ => hno r hrP hrq hfr⟩⟩, hqp₀⟩⟩
        with ⟨p, hpG, hpD⟩
      rcases (mem_sep.1 hpD).2 with ⟨_, hf⟩ | ⟨σ, hσN, hσC, hno⟩
      · exact ⟨p, hpG, hf⟩
      · have ws := kM _ ⟨σ, hσN, hσC, rfl⟩
        have heq : updateEnv (jl G ∘ ρ) x (jl G σ) = jl G ∘ updateEnv ρ x σ := by
          funext n; by_cases hnx : n = x <;> simp [updateEnv, hnx]
        have hρσ : ∀ n, updateEnv ρ x σ n ∈ N := by
          intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, hσN, hρ n]
        rw [heq, qu hN hC hP hG φ hρσ] at ws; rcases ws with ⟨p₁, hp₁G, hfp₁⟩
        rcases hG.dir hpG hp₁G with ⟨r, hrG, hrp, hrp₁⟩
        exact elim (hno r (hG.sub r hrG) hrp
          ⟨hG.sub r hrG, zs hP φ hrp₁ hfp₁⟩)
    · rintro ⟨p, hpG, hfp⟩ _ ⟨σ, hσN, hσC, rfl⟩
      have heq : updateEnv (jl G ∘ ρ) x (jl G σ) = jl G ∘ updateEnv ρ x σ := by
        funext n; by_cases hnx : n = x <;> simp [updateEnv, hnx]
      have hρσ : ∀ n, updateEnv ρ x σ n ∈ N := by
        intro n; by_cases hnx : n = x <;> simp [updateEnv, hnx, hσN, hρ n]
      rw [heq, qu hN hC hP hG φ hρσ]; exact ⟨p, hpG, hfp σ hσN hσC⟩
private def yd (N : sZ) (C : zZ → Prop) (P le : zZ)
    (φ : Formula) (x : ℕ) (ρ : eZ) (τ : zZ) : zZ :=
  ((xb τ).prod P).sep fun z => ∃ σ r, z = pair σ r ∧ ∃ q, pair σ q ∈ τ ∧ pair r q ∈ le ∧
      jv N C P le φ r (updateEnv ρ x σ)
private theorem wU {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (yO : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    (φ : Formula) (x : ℕ) {ρ : eZ} (hρN : ∀ n, ρ n ∈ N)
    {τ : zZ} (hτN : τ ∈ N) :
    yd N C P le φ x ρ τ ∈ N := by
  have hf1 := qI hN yO hP φ x hρN
  have kn := j6 (k := 1) (j4 hN hP.P_mem (j1
    (jm hN 1 2 0)
    (j6 (j1 (j5 hN 1 3 hτN)
      (j1 (j5 hN 2 3 hP.le_mem)
        (j3 ![2, 1] hf1))))))
  have hs := ja hN (q2 hN (xg hN hτN) hP.P_mem) kn
  convert hs using 1; refine ZFSet.ext fun z => ?_
  simp only [yd, mem_sep]
  refine and_congr_right fun hz => ?_
  constructor
  · rintro ⟨σ, r, rfl, q, hσq, hrq, hf⟩
    rcases jh hN (hN.2.1 τ hτN _ hσq) with ⟨hσN, hqN⟩; have hrP := (pair_mem_prod.1 hz).2
    exact ⟨σ, hσN, r, hrP, rfl, q, hqN, hσq, hrq, hrP, hf⟩
  · rintro ⟨σ, _, r, _, h1, q, _, hσq, hrq, _, hf⟩
    exact ⟨σ, r, h1, q, hσq, hrq, hf⟩
private theorem kb {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (yO : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G)
    (φ : Formula) (x : ℕ) {ρ : eZ} (hρN : ∀ n, ρ n ∈ N)
    {τ : zZ} (hτN : τ ∈ N) (vx : zZ) :
    vx ∈ jl G (yd N C P le φ x ρ τ) ↔
      vx ∈ jl G τ ∧ Satisfies (kL N C G) φ (updateEnv (jl G ∘ ρ) x vx) := by
  constructor
  · intro hvx
    rcases jE.1 hvx with ⟨σ, r, hrG, hσr, rfl⟩
    rcases (mem_sep.1 hσr).2 with ⟨σ', r', heq, q, hσq, hrq, hfr⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩; have hσN := (jh hN (hN.2.1 τ hτN _ hσq)).1
    have hρσ : ∀ n, updateEnv ρ x σ n ∈ N := by
      intro n; by_cases h : n = x <;> simp [updateEnv, h, hσN, hρN n]
    have uJ : updateEnv (jl G ∘ ρ) x (jl G σ) = jl G ∘ updateEnv ρ x σ := by
      funext n; by_cases h : n = x <;> simp [updateEnv, h]
    refine ⟨jE.2 ⟨σ, q, hG.up hrG hrq, hσq, rfl⟩, ?_⟩
    rw [uJ, qu hN yO hP hG φ hρσ]; exact ⟨r, hrG, hfr⟩
  · rintro ⟨hvx, ws⟩
    rcases jE.1 hvx with ⟨σ, q, hqG, hσq, rfl⟩; have hσN := (jh hN (hN.2.1 τ hτN _ hσq)).1
    have hρσ : ∀ n, updateEnv ρ x σ n ∈ N := by
      intro n; by_cases h : n = x <;> simp [updateEnv, h, hσN, hρN n]
    have uJ : updateEnv (jl G ∘ ρ) x (jl G σ) = jl G ∘ updateEnv ρ x σ := by
      funext n; by_cases h : n = x <;> simp [updateEnv, h]
    rw [uJ, qu hN yO hP hG φ hρσ] at ws; rcases ws with ⟨p, hpG, hfp⟩
    rcases hG.dir hqG hpG with ⟨r, hrG, hrq, hrp⟩
    exact jE.2 ⟨σ, r, hrG, mem_sep.2
      ⟨pair_mem_prod.2 ⟨qY.2 ⟨q, hσq⟩, hG.sub r hrG⟩,
        σ, r, rfl, q, hσq, hrq, zs hP φ hrp hfp⟩, rfl⟩
private theorem xY {N : sZ} (hN : IsTransitiveZFModel N)
    {C : zZ → Prop} (yO : jc N (fun v : fV 1 => C (v 0)))
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G)
    (fO : ∀ {τ σ p}, C τ → pair σ p ∈ τ → C σ)
    (gI : ∀ x ∈ N, C (jg one x))
    (fS : ∀ {σ₁ σ₂}, σ₁ ∈ N → σ₂ ∈ N → C σ₁ → C σ₂ → C (xi one σ₁ σ₂))
    (fQ : ∀ {τ}, τ ∈ N → C τ → C (ky P le τ))
    (fH : ∀ (φ : Formula) (x : ℕ) (ρ : eZ), (∀ n, ρ n ∈ N) → (∀ n, C (ρ n)) → ∀ τ ∈ N, C τ →
      C (yd N C P le φ x ρ τ))
    (q1D : ∀ τ ∈ N, C τ → (∀ ν ∈ N, C ν → C (((xb τ).prod P).sep fun z =>
          ∃ σ r, z = pair σ r ∧ zD P le r σ ν)) ∧
      ∃ π ∈ N, C π ∧ ∀ μ ∈ xc N ((xb τ).prod P), C μ → pair μ one ∈ π)
    (q2c : ∀ B ∈ N, ∃ π ∈ N, C π ∧ ∀ η ∈ B, C η → pair η one ∈ π) :
    IsTransitiveZFModel (kL N C G) := by
  set M := kL N C G
  have wR := hN.2.1 P hP.P_mem one hP.one_mem
  have qt : N ⊆ M := fun x hx => ⟨jg one x, jy hN wR hx, gI x hx, js hG.one_in x⟩
  have htr : ∀ x ∈ M, ∀ y ∈ x, y ∈ M := vl hN fO G
  have q0j : ∀ ρ' : eZ, (∀ n, ρ' n ∈ M) →
      ∃ ρ : eZ, (∀ n, ρ n ∈ N) ∧ (∀ n, C (ρ n)) ∧ jl G ∘ ρ = ρ' :=
    fun ρ' hρ' => ⟨fun n => choose (hρ' n), fun n => (choose_spec (hρ' n)).1,
      fun n => (choose_spec (hρ' n)).2.1,
      funext fun n => (choose_spec (hρ' n)).2.2⟩
  refine ⟨⟨∅, qt (jJ hN)⟩, htr, fun φ hφ => ?_⟩
  rcases hφ with (h7 | ⟨ψ, x, rfl⟩) | ⟨ψ, x, y, hxy, rfl⟩
  · rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro _ _ a ha b hb h
      refine ZFSet.ext fun z => ⟨fun hza => by
            simpa [Satisfies, updateEnv] using
              (q3.1 (h z (htr a ha z hza))).1 (by simpa [Satisfies, updateEnv] using hza),
          fun hzb => by simpa [Satisfies, updateEnv] using
            (q3.1 (h z (htr b hb z hzb))).2 (by simpa [Satisfies, updateEnv] using hzb)⟩
    · intro _ _
      refine jt.2 ⟨∅, qt (jJ hN), fun _ _ hz => ?_⟩
      simp [Satisfies, updateEnv] at hz
    · rintro _ _ _ ⟨σ₁, h₁N, h₁C, rfl⟩ _ ⟨σ₂, h₂N, h₂C, rfl⟩
      refine jt.2 ⟨{jl G σ₁, jl G σ₂}, ⟨xi one σ₁ σ₂, xe hN wR h₁N h₂N,
          fS h₁N h₂N h₁C h₂C, yK hG.one_in σ₁ σ₂⟩,
        fun _ _ => q3.2 ?_⟩
      rw [qy]; simp [Satisfies, updateEnv]
    · rintro ρ₀ _ _ ⟨τ, hτN, hτC, rfl⟩
      refine jt.2 ⟨sUnion (jl G τ), ⟨ky P le τ, uI hN hP hτN, fQ hτN hτC,
          vt hG τ⟩, fun z _ => q3.2 ?_⟩
      rw [jt]
      have hl : Satisfies M (.mem 2 1)
          (updateEnv (updateEnv (updateEnv ρ₀ 0 (jl G τ)) 1
            (sUnion (jl G τ))) 2 z) ↔ ∃ y ∈ jl G τ, z ∈ y := by
        simp [Satisfies, updateEnv, mem_sUnion]
      exact hl.trans ⟨fun ⟨y, hy, hzy⟩ => ⟨y, htr _ ⟨τ, hτN, hτC, rfl⟩ y hy, jd.2
            ⟨by simpa [Satisfies, updateEnv] using hy,
              by simpa [Satisfies, updateEnv] using hzy⟩⟩,
        fun ⟨y, _, hc⟩ => ⟨y,
          by simpa [Satisfies, updateEnv] using (jd.1 hc).1,
          by simpa [Satisfies, updateEnv] using (jd.1 hc).2⟩⟩
    · rintro ρ₀ _ _ ⟨τ, hτN, hτC, rfl⟩
      rcases q1D τ hτN hτC with ⟨hμC, π, hπN, hπC, hπmem⟩; have k4 := q2 hN (xg hN hτN) hP.P_mem
      have q3i : ∀ z ∈ M, z ⊆ jl G τ → z ∈ jl G π := by
        rintro _ ⟨ν, hνN, hνC, rfl⟩ q1T
        set μ := ((xb τ).prod P).sep fun w => ∃ σ r, w = pair σ r ∧ zD P le r σ ν
        have q49 : jc N (fun v : fV 2 => v 0 ∈ P ∧ zD P le (v 0) (v 1) ν) :=
          qI hN (C := fun _ => True) (xA (k := 1) hN.1) hP (.mem 0 1) 0 (fun _ => hνN)
        have hμdef := j6 (k := 1) (j4 hN hP.P_mem
          (j1 (jm hN 1 2 0) (j3 ![2, 1] q49)))
        have hμN : μ ∈ N := by
          have hs := ja hN k4 hμdef
          convert hs using 1; refine ZFSet.ext fun w => ?_
          simp only [μ, mem_sep]
          refine and_congr_right fun hw => ?_
          constructor
          · rintro ⟨σ, r, rfl, hf⟩
            rcases pair_mem_prod.1 hw with ⟨hσd, hrP⟩
            exact ⟨σ, hN.2.1 _ (xg hN hτN) σ hσd, r, hrP, rfl, hrP, hf⟩
          · rintro ⟨σ, _, r, _, h1, _, hf⟩; exact ⟨σ, r, h1, hf⟩
        have hμeq : jl G μ = jl G ν := by
          refine ZFSet.ext fun u => ?_
          constructor
          · intro hu
            rcases jE.1 hu with ⟨σ, r, hrG, hσr, rfl⟩
            rcases (mem_sep.1 hσr).2 with ⟨σ', r', heq, hfm⟩
            rcases pair_inj.1 heq with ⟨rfl, rfl⟩
            have hσN := hN.2.1 _ (xg hN hτN) σ
              (pair_mem_prod.1 (mem_sep.1 hσr).1).1
            exact (x6 hN hP hG hσN hνN).2 ⟨r, hrG, hfm⟩
          · intro hu
            rcases jE.1 (q1T hu) with ⟨σ, q, _, hσq, rfl⟩
            have hσN := (jh hN (hN.2.1 τ hτN _ hσq)).1
            rcases (x6 hN hP hG hσN hνN).1 hu with ⟨r, hrG, hfr⟩
            exact jE.2 ⟨σ, r, hrG, mem_sep.2
              ⟨pair_mem_prod.2 ⟨qY.2 ⟨q, hσq⟩, hG.sub r hrG⟩, σ, r, rfl, hfr⟩, rfl⟩
        exact jE.2 ⟨μ, one, hG.one_in, hπmem μ (jq.2 ⟨sep_subset, hμN⟩) (hμC ν hνN hνC), hμeq⟩
      let fw : Formula := .all 2 (.imp (.mem 2 0) (.mem 2 1))
      let ρs : eZ := fun n => if n = 1 then τ else jg one ∅
      have hρsN : ∀ n, ρs n ∈ N := fun n => by
        dsimp only [ρs]; split_ifs <;> [exact hτN; exact jy hN wR (jJ hN)]
      have hρsC : ∀ n, C (ρs n) := fun n => by
        dsimp only [ρs]; split_ifs <;> [exact hτC; exact gI ∅ (jJ hN)]
      set π' := yd N C P le fw 0 ρs π
      refine jt.2 ⟨jl G π', ⟨π', wU hN yO hP fw 0 hρsN hπN, fH fw 0 ρs hρsN hρsC π hπN hπC, rfl⟩,
        fun z hzM => q3.2 ?_⟩
      have fC : Satisfies M fw (updateEnv (jl G ∘ ρs) 0 z) ↔ z ⊆ jl G τ := ⟨fun h w hw => by
            have := h w (htr z hzM w hw) (by simpa [Satisfies, updateEnv] using hw)
            simpa [Satisfies, updateEnv, ρs] using this,
          fun h w _ hw => by
            have : w ∈ z := by simpa [Satisfies, updateEnv] using hw
            simpa [Satisfies, updateEnv, ρs] using h this⟩
      have qg : z ∈ jl G π' ↔ z ⊆ jl G τ := by
        rw [kb hN yO hP hG fw 0 hρsN hπN z, fC]; exact ⟨fun h => h.2, fun h => ⟨q3i z hzM h, h⟩⟩
      have hl : Satisfies M (.mem 2 1)
          (updateEnv (updateEnv (updateEnv ρ₀ 0 (jl G τ)) 1 (jl G π')) 2 z) ↔
          z ∈ jl G π' := by simp [Satisfies, updateEnv]
      have hr : Satisfies M (.all 3 (.imp (.mem 3 2) (.mem 3 0)))
          (updateEnv (updateEnv (updateEnv ρ₀ 0 (jl G τ)) 1 (jl G π')) 2 z) ↔
          z ⊆ jl G τ :=
        ⟨fun h w hw => by
            have := h w (htr z hzM w hw) (by simpa [Satisfies, updateEnv] using hw)
            simpa [Satisfies, updateEnv] using this,
          fun h w _ hw => by
            have hw' : w ∈ z := by simpa [Satisfies, updateEnv] using hw
            simpa [Satisfies, updateEnv] using h hw'⟩
      exact hl.trans (qg.trans hr.symm)
    · intro _ _
      refine jt.2 ⟨ZFSet.omega, qt (jC hN), jd.2 ⟨?_, ?_⟩⟩
      · refine jt.2 ⟨∅, qt (jJ hN), jd.2 ⟨?_, fun _ _ hz => ?_⟩⟩
        · simp [Satisfies, updateEnv, ZFSet.omega_zero]
        · simp [Satisfies, updateEnv] at hz
      · intro a _ ha
        have haw : a ∈ ZFSet.omega := by simpa [Satisfies, updateEnv] using ha
        refine jt.2 ⟨insert a a, htr _ (qt (jC hN)) _ (ZFSet.omega_succ haw),
          jd.2 ⟨by simp [Satisfies, updateEnv, ZFSet.omega_succ haw], fun _ _ => q3.2 (by
              rw [qy]; simp [Satisfies, updateEnv, or_comm])⟩⟩
    · intro _ _ a ha hex
      rcases jt.1 hex with ⟨y₀, _, hy₀⟩
      rcases ZFSet.mem_wf.has_min {y : zZ | y ∈ a}
        ⟨y₀, by simpa [Satisfies, updateEnv] using hy₀⟩ with ⟨y, hya, uf⟩
      refine jt.2 ⟨y, htr a ha y hya,
        jd.2 ⟨by simpa [Satisfies, updateEnv] using hya, fun z _ hc => ?_⟩⟩
      rcases jd.1 hc with ⟨hzy, hza⟩
      exact uf z (by simpa [Satisfies, updateEnv] using hza)
        (by simpa [Satisfies, updateEnv] using hzy)
  · refine (yS ψ x).2 ?_
    rintro ρ' hρ' _ ⟨τ, hτN, hτC, rfl⟩; rcases q0j ρ' hρ' with ⟨ρ, hρN, hρC, rfl⟩
    exact ⟨jl G (yd N C P le ψ x ρ τ),
      ⟨_, wU hN yO hP ψ x hρN hτN, fH ψ x ρ hρN hρC τ hτN hτC, rfl⟩,
      fun vx _ => kb hN yO hP hG ψ x hρN hτN vx⟩
  · refine (yN ψ hxy).2 ?_
    rintro ρ' hρ' _ ⟨τ, hτN, hτC, rfl⟩ vA; rcases q0j ρ' hρ' with ⟨ρ, hρN, hρC, rfl⟩
    have k4 := q2 hN (xg hN hτN) hP.P_mem; have hf2 := kE hN yO hP ψ hxy hρN
    have hR := j1 (j3 (l := 2) ![1] yO)
      (j6 (j4 hN hP.P_mem (j1 (jm hN 2 3 0)
        (j3 ![3, 2, 1] hf2))))
    rcases vo hN k4 hR with ⟨B, hBN, hB⟩; rcases q2c B hBN with ⟨π, hπN, hπC, hπmem⟩
    let m := max (max x y) ψ.maxVar + 1
    have hxm : x ≠ m := by omega
    have hym : y ≠ m := by omega
    have hfm : ψ.maxVar < m := by omega
    let φs : Formula := .ex x (.conj (.mem x m) ψ)
    let ρs : eZ := updateEnv ρ m τ
    have hρsN : ∀ n, ρs n ∈ N := fun n => by
      by_cases h : n = m <;> simp [ρs, updateEnv, h, hτN, hρN n]
    have hρsC : ∀ n, C (ρs n) := fun n => by
      by_cases h : n = m <;> simp [ρs, updateEnv, h, hτC, hρC n]
    have hφs_iff : ∀ vy : zZ, Satisfies M φs (updateEnv (jl G ∘ ρs) y vy) ↔
        ∃ vx ∈ M, vx ∈ jl G τ ∧ Satisfies M ψ (updateEnv (updateEnv (jl G ∘ ρ) x vx) y vy) := by
      intro vy; dsimp only [φs]; rw [jt]
      refine exists_congr fun vx => and_congr_right fun _ => jd.trans (and_congr ?_ ?_)
      · simp [Satisfies, updateEnv, ρs, hxm.symm, hym.symm]
      · refine qQ ψ fun v hv => ?_
        by_cases hvx : v = x
        · subst hvx; simp [updateEnv, hxy]
        · by_cases hvy : v = y
          · subst hvy; simp [updateEnv, hvx]
          · simp [updateEnv, ρs, hvx, hvy, ne_of_lt (Nat.lt_of_le_of_lt hv hfm)]
    have q00 : ∀ σ η, updateEnv (updateEnv (jl G ∘ ρ) x (jl G σ)) y (jl G η) =
        jl G ∘ updateEnv (updateEnv ρ x σ) y η := fun σ η => funext fun n => by
      dsimp only [Function.comp, updateEnv]
      split_ifs <;> rfl
    have hhρ : ∀ {σ η}, σ ∈ N → η ∈ N → ∀ n, updateEnv (updateEnv ρ x σ) y η n ∈ N :=
      fun hσ hη n => by dsimp only [updateEnv]; split_ifs; exact hη; exact hσ; exact hρN n
    refine ⟨jl G (yd N C P le φs y ρs π), ⟨_, wU hN yO hP φs y hρsN hπN,
        fH φs y ρs hρsN hρsC π hπN hπC, rfl⟩, fun vy q3O => ?_⟩
    rw [kb hN yO hP hG φs y hρsN hπN vy, hφs_iff]
    refine ⟨fun h => h.2, fun ⟨vx, q1J, hvxτ, ws⟩ => ⟨?_, vx, q1J, hvxτ, ws⟩⟩
    rcases jE.1 hvxτ with ⟨σ, q₀, _, hσq₀, rfl⟩; have hσN := (jh hN (hN.2.1 τ hτN _ hσq₀)).1
    rcases q3O with ⟨η₀, hη₀N, hη₀C, rfl⟩; have q01 := ws
    rw [q00 σ η₀, qu hN yO hP hG ψ (hhρ hσN hη₀N)] at q01; rcases q01 with ⟨p, hpG, hfp⟩
    have hsp : pair σ p ∈ (xb τ).prod P := pair_mem_prod.2 ⟨qY.2 ⟨q₀, hσq₀⟩, hG.sub p hpG⟩
    rcases hB _ hsp ⟨η₀, hη₀N, hη₀C, σ, hσN, p, hG.sub p hpG, rfl, hG.sub p hpG, hfp⟩
      with ⟨η, hηB, hηC, σ', _, p', _, q18, _, hfp'⟩
    rcases pair_inj.1 q18 with ⟨rfl, rfl⟩; have hηN := hN.2.1 B hBN η hηB
    have hsatη : Satisfies M ψ
        (updateEnv (updateEnv (jl G ∘ ρ) x (jl G σ)) y (jl G η)) := by
      rw [q00 σ η, qu hN yO hP hG ψ (hhρ hσN hηN)]; exact ⟨p, hpG, hfp'⟩
    have vu : jl G η₀ = jl G η :=
      vA _ q1J hvxτ _ ⟨η, hηN, hηC, rfl⟩ hsatη _ ⟨η₀, hη₀N, hη₀C, rfl⟩ ws
    exact jE.2 ⟨η, one, hG.one_in, hπmem η hηB hηC, vu.symm⟩
private def kO (N : sZ) (G : sZ) : sZ := kL N (fun _ => True) G
private theorem yQ {N : sZ} (hN : IsTransitiveZFModel N)
    {S one : zZ} (hS : S ∈ N) (y2 : one ∈ N) :
    ∃ π ∈ N, ∀ z, z ∈ π ↔ ∃ μ ∈ S, z = pair μ one := by
  rcases jH hN hS (qp hN 0 1 y2)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm) with ⟨π, hπN, hπ⟩
  exact ⟨π, hπN, fun z => (hπ z).trans (exists_congr fun μ => and_congr_right fun hμ =>
    ⟨fun h => h.2, fun h => ⟨h ▸ jD hN (hN.2.1 S hS μ hμ) y2, h⟩⟩)⟩
private theorem zb {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G) :
    IsTransitiveZFModel (kO N G) := by
  have wR := hN.2.1 P hP.P_mem one hP.one_mem
  refine xY hN (xA (k := 1) hN.1) hP hG
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun τ hτN _ => ⟨fun _ _ _ => trivial, ?_⟩) (fun B hBN => ?_)
  · have hS := z9 hN (q2 hN (xg hN hτN) hP.P_mem)
    rcases yQ hN hS wR with ⟨π, hπN, hπ⟩
    exact ⟨π, hπN, trivial, fun μ hμ _ => (hπ _).2 ⟨μ, hμ, rfl⟩⟩
  · rcases yQ hN hBN wR with ⟨π, hπN, hπ⟩
    exact ⟨π, hπN, trivial, fun η hη _ => (hπ _).2 ⟨η, hη, rfl⟩⟩
private def wr (zG t f : zZ) : Prop := t.IsTransitive ∧ (∀ z ∈ f, ∃ τ ∈ t, ∃ w, z = pair τ w) ∧
  (∀ τ ∈ t, ∃ w, pair τ w ∈ f ∧ ∀ w', pair τ w' ∈ f → w' = w) ∧
  ∀ τ ∈ t, ∀ w, pair τ w ∈ f → ∀ u, u ∈ w ↔ ∃ σ ∈ t, ∃ p ∈ zG, pair σ p ∈ τ ∧ pair σ u ∈ f
private theorem zm {P : zZ} {G : sZ} (qt : ∀ p ∈ G, p ∈ P)
    {t f : zZ} (hf : wr (P.sep (· ∈ G)) t f) :
    ∀ τ ∈ t, ∀ w, pair τ w ∈ f → w = jl G τ := by
  intro τ
  induction τ using (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
  | h τ ih =>
    intro hτ w hwf
    refine ZFSet.ext fun u => ?_
    rw [hf.2.2.2 τ hτ w hwf u, jE]
    constructor
    · rintro ⟨σ, hσt, p, hpz, hσp, hσu⟩
      exact ⟨σ, p, (mem_sep.1 hpz).2, hσp, (ih σ (jf hσp) hσt u hσu).symm⟩
    · rintro ⟨σ, p, hpG, hσp, rfl⟩
      have h1 : ({σ} : zZ) ∈ pair σ p := mem_pair.2 (inl rfl)
      have hσt : σ ∈ t := hf.1.mem_trans (mem_singleton.2 rfl)
        (hf.1.mem_trans h1 (hf.1.mem_trans hσp hτ))
      rcases hf.2.2.1 σ hσt with ⟨u, hσu, _⟩; rw [← ih σ (jf hσp) hσt u hσu]
      exact ⟨σ, hσt, p, mem_sep.2 ⟨qt p hpG, hpG⟩, hσp, hσu⟩
private theorem wN {N W : sZ} (hW : IsTransitiveZFModel W) (hNW : N ⊆ W)
    {P : zZ} {G : sZ} (qt : ∀ p ∈ G, p ∈ P)
    (hzG : P.sep (· ∈ G) ∈ W) : kO N G ⊆ W := by
  set zG := P.sep (· ∈ G)
  have q0B : jc W (fun v : fV 2 => wr zG (v 0) (v 1)) := by
    have htr := jr (k := 2) hW 0 (jL hW 2 0)
    have hc1 := jr (k := 2) hW 1 (jX hW 0 (j6 (jm hW 3 4 2)))
    have hc2 := jr (k := 2) hW 0 (j6 (j1 (je hW 2 3 1)
      (jG (jp (je hW 2 4 1) (qO hW.1 4 3)))))
    have hc3 := jr (k := 2) hW 0 (jG (jp (je hW 2 3 1)
      (jG (z8 (ju hW.1 4 3)
        (jX hW 0 (j4 hW hzG (j1
          (je hW 5 6 2) (je hW 5 4 1))))))))
    refine j8 (j1 htr (j1 hc1 (j1 hc2 hc3))) fun v hv => ?_
    have hwW : ∀ {a b}, pair a b ∈ v 1 → b ∈ W := fun hm => (jh hW (hW.2.1 (v 1) (hv 1) _ hm)).2
    refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · exact forall₂_congr fun z hz => exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, (jh hW (h ▸ hW.2.1 (v 1) (hv 1) z hz)).2, h⟩⟩
    · exact forall₂_congr fun _ _ =>
        ⟨fun ⟨w, _, h1, h2⟩ => ⟨w, h1, fun w' hw' => h2 w' (hwW hw') hw'⟩,
          fun ⟨w, h1, h2⟩ => ⟨w, hwW h1, h1, fun w' _ hw' => h2 w' hw'⟩⟩
    · exact forall₂_congr fun _ _ => ⟨fun h w hwf u =>
            ⟨fun hu => (h w (hwW hwf) hwf u (hW.2.1 w (hwW hwf) u hu)).1 hu,
              fun ⟨σ, hσ, p, hp, h1, h2⟩ =>
                (h w (hwW hwf) hwf u (hwW h2)).2 ⟨σ, hσ, p, hp, h1, h2⟩⟩,
          fun h w _ hwf u _ => h w hwf u⟩
  have q2m : ∀ α ∈ W, α.IsOrdinal → ∃ f ∈ W, wr zG (qq W α) f := by
    intro α
    induction α using ZFSet.inductionOn with
    | _ α ih =>
      intro hα x9
      have kf : ∀ τ ∈ qq W α, jl G τ ∈ W := by
        intro τ hτ; have hτW := (jw.1 hτ).2
        have hβ : τ.rank.toZFSet ∈ α := by
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hτ).1
        rcases ih _ hβ (hW.2.1 α hα _ hβ) (x9.mem hβ) with ⟨g, hgW, hg⟩
        have hDN := ja hW (xg hW hτW)
          (j4 hW hzG (j5 hW 0 1 hτW))
        have hσV : ∀ σ, (∃ p, pair σ p ∈ τ) → σ ∈ qq W τ.rank.toZFSet := fun σ ⟨p, hσp⟩ => jw.2
            ⟨by rw [rank_toZFSet]; exact jf hσp, (jh hW (hW.2.1 τ hτW _ hσp)).1⟩
        rcases jH hW hDN (j5 hW 0 1 hgW)
          (fun σ hσ u₁ _ u₂ _ h₁ h₂ => by
            rcases (mem_sep.1 hσ).2 with ⟨p, _, hσp⟩
            exact (zm qt hg σ (hσV σ ⟨p, hσp⟩) u₁ h₁).trans
              (zm qt hg σ (hσV σ ⟨p, hσp⟩) u₂ h₂).symm)
          with ⟨w, hwW, hw⟩
        have heq : w = jl G τ := by
          refine ZFSet.ext fun u => ?_
          rw [hw, jE]
          constructor
          · rintro ⟨σ, hσD, _, hσu⟩
            rcases (mem_sep.1 hσD).2 with ⟨p, hpz, hσp⟩
            exact ⟨σ, p, (mem_sep.1 hpz).2, hσp, (zm qt hg σ (hσV σ ⟨p, hσp⟩) u hσu).symm⟩
          · rintro ⟨σ, p, hpG, hσp, rfl⟩
            have hV := hσV σ ⟨p, hσp⟩; rcases hg.2.2.1 σ hV with ⟨u, hσu, _⟩
            have huW := (jh hW (hW.2.1 g hgW _ hσu)).2; rw [← zm qt hg σ hV u hσu]
            exact ⟨σ, mem_sep.2 ⟨qY.2 ⟨p, hσp⟩, p, mem_sep.2 ⟨qt p hpG, hpG⟩, hσp⟩, huW, hσu⟩
        exact heq ▸ hwW
      have hVa := xr hW hα x9
      have hRf := j4 (k := 2) hW hα (j6 (j1
        (j3 ![2, 3] (zj hW))
        (j6 (j1 (j3 ![3, 4] q0B)
          (j1
            (jG (j9 hW hzG
              (jp (je hW 5 6 0) (ju hW.1 5 3))))
            (j6 (j1
              (jG (z8 (ju hW.1 6 5)
                (jX hW 3 (j4 hW hzG (j1
                  (je hW 7 8 0) (je hW 7 6 4))))))
              (jm hW 0 5 1))))))))
      have yM : ∀ τ ∈ qq W α, ∀ t g w, g ∈ W → wr zG t g →
          (∀ σ ∈ W, ∀ p ∈ zG, pair σ p ∈ τ → σ ∈ t) → w ∈ W →
          (∀ u ∈ W, u ∈ w ↔ ∃ σ ∈ t, ∃ p ∈ zG, pair σ p ∈ τ ∧ pair σ u ∈ g) →
          w = jl G τ := by
        intro τ hτ t g w hgW hg k4 hwW kv; have hτW := (jw.1 hτ).2
        refine ZFSet.ext fun u => ?_
        rw [jE]
        constructor
        · intro huw
          rcases (kv u (hW.2.1 w hwW u huw)).1 huw with ⟨σ, hσt, p, hpz, hσp, hσu⟩
          exact ⟨σ, p, (mem_sep.1 hpz).2, hσp, (zm qt hg σ hσt u hσu).symm⟩
        · rintro ⟨σ, p, hpG, hσp, rfl⟩
          have hσW := (jh hW (hW.2.1 τ hτW _ hσp)).1
          have hpz : p ∈ zG := mem_sep.2 ⟨qt p hpG, hpG⟩; have hσt := k4 σ hσW p hpz hσp
          rcases hg.2.2.1 σ hσt with ⟨u, hσu, _⟩; have huW := (jh hW (hW.2.1 g hgW _ hσu)).2
          rw [← zm qt hg σ hσt u hσu]; exact (kv u huW).2 ⟨σ, hσt, p, hpz, hσp, hσu⟩
      rcases jH hW hVa hRf (fun τ hτ z₁ _ z₂ _ h₁ h₂ => by
        rcases h₁ with ⟨_, _, t₁, _, _, g₁, hg₁W, hg₁, hd₁, w₁, hw₁W, hi₁, hz₁⟩
        rcases h₂ with ⟨_, _, t₂, _, _, g₂, hg₂W, hg₂, hd₂, w₂, hw₂W, hi₂, hz₂⟩
        change z₁ = pair τ w₁ at hz₁; change z₂ = pair τ w₂ at hz₂
        rw [hz₁, hz₂, yM τ hτ t₁ g₁ w₁ hg₁W hg₁ hd₁ hw₁W hi₁,
          yM τ hτ t₂ g₂ w₂ hg₂W hg₂ hd₂ hw₂W hi₂]) with ⟨f, hfW, hf⟩
      have hpf : ∀ τ w, pair τ w ∈ f ↔ τ ∈ qq W α ∧ w = jl G τ := by
        intro τ w; rw [hf]
        constructor
        · rintro ⟨τ', hτ', _, _, _, t, _, _, g, hgW, hg, hd, w', q30, hi, heq⟩
          rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨hτ', yM τ hτ' t g w hgW hg hd q30 hi⟩
        · rintro ⟨hτ, rfl⟩
          have hτW := (jw.1 hτ).2
          have hβ : τ.rank.toZFSet ∈ α := by
            rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hτ).1
          have hβo := x9.mem hβ; have htW := xr hW (hW.2.1 α hα _ hβ) hβo
          rcases ih _ hβ (hW.2.1 α hα _ hβ) hβo with ⟨g, hgW, hg⟩; have hwW := kf τ hτ
          have k4 : ∀ σ ∈ W, ∀ p ∈ zG, pair σ p ∈ τ → σ ∈ qq W τ.rank.toZFSet :=
            fun σ hσ _ _ hσp => jw.2
              ⟨by rw [rank_toZFSet]; exact jf hσp, hσ⟩
          refine ⟨τ, hτ, jD hW hτW hwW, τ.rank.toZFSet, hβ,
            qq W τ.rank.toZFSet, htW, ⟨hβo, rfl⟩, g, hgW, hg, k4,
            jl G τ, hwW, fun u _ => ?_, rfl⟩
          change u ∈ jl G τ ↔ ∃ σ ∈ qq W τ.rank.toZFSet, ∃ p ∈ zG, pair σ p ∈ τ ∧ pair σ u ∈ g
          rw [jE]
          constructor
          · rintro ⟨σ, p, hpG, hσp, rfl⟩
            have hσW := (jh hW (hW.2.1 τ hτW _ hσp)).1
            have hpz : p ∈ zG := mem_sep.2 ⟨qt p hpG, hpG⟩; have hσt := k4 σ hσW p hpz hσp
            rcases hg.2.2.1 σ hσt with ⟨u', hσu, _⟩; rw [← zm qt hg σ hσt u' hσu]
            exact ⟨σ, hσt, p, hpz, hσp, hσu⟩
          · rintro ⟨σ, hσt, p, hpz, hσp, hσu⟩
            exact ⟨σ, p, (mem_sep.1 hpz).2, hσp, (zm qt hg σ hσt u hσu).symm⟩
      refine ⟨f, hfW, yu hW α, fun z hz => ?_, fun τ hτ => ?_, fun τ hτ w hwf u => ?_⟩
      · rcases (hf z).1 hz with ⟨τ, hτ, _, _, _, _, _, _, _, _, _, _, w, _, _, hz'⟩
        exact ⟨τ, hτ, w, hz'⟩
      · exact ⟨jl G τ, (hpf τ _).2 ⟨hτ, rfl⟩, fun w' hw' => ((hpf τ w').1 hw').2⟩
      · rcases (hpf τ w).1 hwf with ⟨_, rfl⟩
        rw [jE]
        constructor
        · rintro ⟨σ, p, hpG, hσp, rfl⟩
          have hσV : σ ∈ qq W α := jw.2
            ⟨lt_trans (jf hσp) (jw.1 hτ).1, (jh hW (hW.2.1 τ (jw.1 hτ).2 _ hσp)).1⟩
          exact ⟨σ, hσV, p, mem_sep.2 ⟨qt p hpG, hpG⟩, hσp, (hpf σ _).2 ⟨hσV, rfl⟩⟩
        · rintro ⟨σ, _, p, hpz, hσp, hσu⟩
          exact ⟨σ, p, (mem_sep.1 hpz).2, hσp, ((hpf σ u).1 hσu).2.symm⟩
  rintro _ ⟨τ, hτN, _, rfl⟩; rcases x0 hW (hNW hτN) with ⟨α, hαW, hαo, hτV⟩
  rcases q2m α hαW hαo with ⟨f, hfW, hf⟩; rcases hf.2.2.1 τ hτV with ⟨w, hwf, _⟩
  rw [← zm qt hf τ hτV w hwf]; exact (jh hW (hW.2.1 f hfW _ hwf)).2
private theorem wF {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G)
    (α : zZ) (x9 : α.IsOrdinal) : α ∈ N ↔ α ∈ kO N G := by
  have wR := hN.2.1 P hP.P_mem one hP.one_mem
  refine ⟨fun hα => ⟨jg one α, jy hN wR hα, trivial, js hG.one_in α⟩, fun ⟨τ, hτN, _, hα⟩ => ?_⟩
  have hle : α.rank ≤ τ.rank := hα ▸ vP G τ; have htr := ki hN τ hτN
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine hN.2.1 _ htr α ?_
    rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact hlt
  · rwa [← x9.toZFSet_rank_eq, heq]
private theorem vM {N : sZ} (hN : IsTransitiveZFModel N)
    {P le one : zZ} (hP : jO N P le one)
    {G : sZ} (hG : qs N P le one G) :
    IsAdjoinedZFModel N (P.sep (· ∈ G)) (kO N G) := by
  have wR := hN.2.1 P hP.P_mem one hP.one_mem
  exact ⟨zb hN hP hG, fun x hx => ⟨jg one x, jy hN wR hx, trivial, js hG.one_in x⟩,
    ⟨ve P one, g7 hN hP.P_mem wR, trivial, vT hG.one_in⟩,
    wF hN hP hG,
    fun _ hW hNW hzG => wN hW hNW hG.sub hzG⟩
private def uh (s : zZ) : Prop :=
  ∃ m ∈ ZFSet.omega, ∃ f, IsFunc m s f ∧ ∀ z ∈ s, ∃ j ∈ m, pair j z ∈ f
private theorem y0 {N : sZ} (hN : IsTransitiveZFModel N)
    {s : zZ} (w5 : ({z : zZ | z ∈ s}).Finite) (qt : ∀ z ∈ s, z ∈ N) :
    s ∈ N := by
  have q19 : ∀ (T : sZ), T.Finite → (∀ z ∈ T, z ∈ N) → ∃ u ∈ N, ∀ z, z ∈ u ↔ z ∈ T := by
    intro T hT
    refine Finite.induction_on _ hT ?_ ?_
    · intro _; exact ⟨∅, jJ hN, fun z => by simp⟩
    · intro a t _ _ ih qg
      rcases ih (fun z hz => qg z (mem_insert_of_mem a hz)) with ⟨u, huN, hu⟩
      exact ⟨insert a u, kd hN (qg a (Set.mem_insert a t)) huN,
        fun z => mem_insert_iff.trans (or_congr_right (hu z))⟩
  rcases q19 {z | z ∈ s} w5 qt with ⟨u, huN, hu⟩
  have heq : u = s := ZFSet.ext hu; exact heq ▸ huN
private theorem xo {s : zZ} :
    uh s ↔ ({z : zZ | z ∈ s}).Finite := by
  constructor
  · rintro ⟨m, hm, f, hf, uq⟩
    rcases jb.1 hm with ⟨k, rfl⟩
    let g : fV k := fun i => choose (hf.2 (j7 i.1) (jS.2 i.2)).exists
    refine ((finRange k).map g).finite_toSet.subset fun z hzs => ?_
    rcases uq z hzs with ⟨j, hj, hjz⟩; rcases z2.1 hj with ⟨i, hik, rfl⟩
    exact by simpa using (mem_map.2 ⟨⟨i, hik⟩, mem_finRange _, (hf.2 (j7 i) (jS.2 hik)).unique
      (choose_spec (hf.2 (j7 i) (jS.2 hik)).exists) hjz⟩)
  · intro w5
    have q19 : ∀ (T : sZ), T.Finite → ∀ u : zZ, (∀ z, z ∈ u ↔ z ∈ T) → uh u := by
      intro T hT
      refine Finite.induction_on _ hT ?_ ?_
      · intro u hu
        have he : u = ∅ := ZFSet.ext fun z =>
          ⟨fun hz => elim ((hu z).1 hz), fun hz => elim (notMem_empty z hz)⟩
        rw [he]
        exact ⟨∅, ZFSet.omega_zero, ∅, ⟨fun _ h => elim (notMem_empty _ h),
            fun _ h => elim (notMem_empty _ h)⟩,
          fun _ h => elim (notMem_empty _ h)⟩
      · intro a t _ htf ih u hu
        let ut := u.sep (· ∈ t)
        rcases ih ut (fun z => mem_sep.trans
          ⟨fun h => h.2, fun h => ⟨(hu z).2 (mem_insert_of_mem a h), h⟩⟩)
          with ⟨m, hm, f, hf, uq⟩
        rcases jb.1 hm with ⟨k, rfl⟩; have hau : a ∈ u := (hu a).2 (Set.mem_insert a t)
        have qt : ut ⊆ u := sep_subset
        refine ⟨j7 (k + 1), j2 (k + 1), insert (pair (j7 k) a) f, ⟨?_, ?_⟩, ?_⟩
        · intro w hw
          rcases mem_insert_iff.1 hw with rfl | hw
          · exact pair_mem_prod.2 ⟨jS.2 (Nat.lt_succ_self k), hau⟩
          · rcases mem_prod.1 (hf.1 hw) with ⟨j, hj, z, hz, rfl⟩
            rcases z2.1 hj with ⟨i, hik, rfl⟩
            exact pair_mem_prod.2 ⟨jS.2 (Nat.lt_succ_of_lt hik), qt hz⟩
        · intro j hj
          rcases z2.1 hj with ⟨i, hik, rfl⟩
          rcases lt_succ_iff_lt_or_eq.1 hik with hlt | rfl
          · rcases hf.2 (j7 i) (jS.2 hlt) with ⟨z, hzf, hun⟩
            refine ⟨z, mem_insert_iff.2 (inr hzf), fun z' hz' => ?_⟩
            rcases mem_insert_iff.1 hz' with heq | hz'
            · exact elim ((ne_of_lt hlt) (jF.1 (pair_inj.1 heq).1))
            · exact hun z' hz'
          · refine ⟨a, mem_insert_iff.2 (inl rfl), fun z' hz' => ?_⟩
            rcases mem_insert_iff.1 hz' with heq | hz'
            · exact (pair_inj.1 heq).2
            · have hj' := (pair_mem_prod.1 (hf.1 hz')).1
              exact elim (ZFSet.mem_irrefl _ hj')
        · intro z hzu
          rcases (hu z).1 hzu with rfl | hzt
          · exact ⟨j7 k, jS.2 (Nat.lt_succ_self k), mem_insert_iff.2 (inl rfl)⟩
          · rcases uq z (mem_sep.2 ⟨hzu, hzt⟩) with ⟨j, hj, hjz⟩
            rcases z2.1 hj with ⟨i, hik, rfl⟩
            exact ⟨j7 i, jS.2 (Nat.lt_succ_of_lt hik), mem_insert_iff.2 (inr hjz)⟩
    exact q19 {z | z ∈ s} w5 s fun _ => Iff.rfl
private theorem yE {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 1 => uh (v 0)) := by
  have h := j4 (k := 1) hN (jC hN) (j6 (j1
    (y8 hN 1 0 2)
    (jr hN 0 (jX hN 1 (je hN 4 3 2)))))
  refine j8 h fun v hv => exists_congr fun m => and_congr_right fun hm => ?_
  constructor
  · rintro ⟨f, _, hf, hs⟩; exact ⟨f, hf, hs⟩
  · rintro ⟨f, hf, hs⟩
    have hfN : f ∈ N := by
      have q1t : ({j : zZ | j ∈ m}).Finite := by
        rcases jb.1 hm with ⟨k, rfl⟩
        exact ((finRange k).map (fun i : Fin k => j7 i.1)).finite_toSet.subset fun j hj => by
          rcases z2.1 hj with ⟨i, hik, rfl⟩
          show j7 i ∈ (List.map (fun x : Fin k => j7 x.1) (finRange k))
          exact mem_map.2 ⟨⟨i, hik⟩, mem_finRange _, rfl⟩
      have q1v := xo.1 ⟨m, hm, f, hf, hs⟩
      have q2t : ({w : zZ | w ∈ f}).Finite :=
        ((q1t.prod q1v).image fun p => pair p.1 p.2).subset fun w hw => by
          rcases mem_prod.1 (hf.1 hw) with ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      refine y0 hN q2t fun w hw => ?_
      rcases mem_prod.1 (hf.1 hw) with ⟨a, ha, b, hb, rfl⟩
      exact jD hN (hN.2.1 m (hN.2.1 _ (jC hN) m hm) a ha)
        (hN.2.1 (v 0) (hv 0) b hb)
    exact ⟨f, hfN, hf, hs⟩
private def wM (X : zZ) : zZ := (powerset X).sep uh
private theorem y1 {X s : zZ} :
    s ∈ wM X ↔ s ⊆ X ∧ ({z : zZ | z ∈ s}).Finite := by
  rw [wM, mem_sep, mem_powerset, xo]
private theorem kW {N : sZ} (hN : IsTransitiveZFModel N)
    {X : zZ} (hX : X ∈ N) : wM X ∈ N := by
  have hs := ja hN (z9 hN hX) (yE hN)
  convert hs using 1; refine ZFSet.ext fun s => ?_
  simp only [wM, mem_sep, mem_powerset, jq, Matrix.cons_val_zero]
  exact ⟨fun ⟨hsX, hf⟩ => ⟨⟨hsX, y0 hN (xo.1 hf)
      fun z hz => hN.2.1 X hX z (hsX hz)⟩, hf⟩,
    fun ⟨⟨hsX, _⟩, hf⟩ => ⟨hsX, hf⟩⟩
private def zv (p : zZ) : Prop := ∀ a b₁ b₂, pair a b₁ ∈ p → pair a b₂ ∈ p → b₁ = b₂
private theorem zQ {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 1 => zv (v 0)) := by
  have h := jG (k := 1) (jG (jG
    (jp (je hN 1 2 0)
      (jp (je hN 1 3 0) (qO hN.1 2 3)))))
  refine j8 h fun v hv => ?_
  constructor
  · intro hs a b₁ b₂ h1 h2
    rcases jh hN (hN.2.1 (v 0) (hv 0) _ h1) with ⟨ha, hb₁⟩
    rcases jh hN (hN.2.1 (v 0) (hv 0) _ h2) with ⟨_, hb₂⟩; exact hs a ha b₁ hb₁ b₂ hb₂ h1 h2
  · intro hs a _ b₁ _ b₂ _ h1 h2; exact hs a b₁ b₂ h1 h2
private def wn (A B : zZ) : zZ := (wM (A.prod B)).sep zv
private theorem qW {A B p : zZ} :
    p ∈ wn A B ↔ p ⊆ A.prod B ∧ ({z : zZ | z ∈ p}).Finite ∧ zv p := by
  rw [wn, mem_sep, y1, and_assoc]
private theorem vZ {N : sZ} (hN : IsTransitiveZFModel N)
    {A B : zZ} (hA : A ∈ N) (hB : B ∈ N) : wn A B ∈ N :=
  ja hN (kW hN (q2 hN hA hB)) (zQ hN)
private theorem gP {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 3 => v 2 = wn (v 0) (v 1)) := by
  have q2b : jc N (fun u : fV 3 => u 2 ∈ wn (u 0) (u 1)) := j8 (j1
      (jr hN 2 (jX hN 0 (jX hN 1 (jm hN 4 5 3))))
      (j1 (j3 ![2] (yE hN))
        (j3 ![2] (zQ hN)))) fun u _ => by
      rw [qW, subset_def, xo.symm]
      exact and_congr (forall₂_congr fun _ _ => mem_prod.symm) Iff.rfl
  refine j8 (jG (z8 (ju hN.1 3 2)
    (j3 ![0, 1, 3] q2b))) fun v hv => ?_
  have q0r := vZ hN (hv 0) (hv 1)
  exact ⟨fun h => ZFSet.ext fun z => ⟨fun hz => (h z (hN.2.1 (v 2) (hv 2) z hz)).1 hz,
        fun hz => (h z (hN.2.1 _ q0r z hz)).2 hz⟩,
    fun h z _ => by change z ∈ v 2 ↔ z ∈ wn (v 0) (v 1); rw [h]⟩
private def qb (i a b : ℕ) : zZ := pair (j7 i) (pair (j7 a) (j7 b))
private theorem zY {i₁ a₁ b₁ i₂ a₂ b₂ : ℕ}
    (h : qb i₁ a₁ b₁ = qb i₂ a₂ b₂) : i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  rcases pair_inj.1 h with ⟨hi, hab⟩; rcases pair_inj.1 hab with ⟨ha, hb⟩
  exact ⟨jF.1 hi, jF.1 ha, jF.1 hb⟩
private def yR (k : zZ) (P : zZ) : zZ :=
  let L := xc v0 (ZFSet.omega.prod P)
  let U := sUnion P ∪ ((({k} : zZ).prod (ZFSet.omega.prod ZFSet.omega)).prod L)
  (wM U).sep (fun x => zv (![x] 0))
private def flP : eZ
  | 0 => {∅}
  | n + 1 => yR (j7 n) (flP n)
private def qz (n : ℕ) : zZ := xc v0 (ZFSet.omega.prod (flP n))
private theorem qh : ∀ n : ℕ, flP n ∈ v0
  | 0 => q0 jo (jJ jo)
  | n + 1 => by
    have h0 := jo; have hP := qh n; have hw := jC h0; have hL := z9 h0 (q2 h0 hw hP)
    have hU := kG h0 (zz h0 hP)
      (q2 h0 (q2 h0 (q0 h0 (jQ h0 n)) (q2 h0 hw hw)) hL)
    exact ja h0 (kW h0 hU) (zQ h0)
private theorem z5 (n : ℕ) : qz n ∈ v0 := z9 jo (q2 jo
    (jC jo) (qh n))
private theorem qC : ∀ {n : ℕ} {p : zZ}, p ∈ flP n ↔ ({z : zZ | z ∈ p}).Finite ∧ zv p ∧
      ∀ z ∈ p, ∃ i < n, ∃ (a b : ℕ) (y : zZ), y ∈ qz i ∧ z = pair (qb i a b) y
  | 0, p => by
    simp only [flP, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp, fun _ _ _ h => elim (notMem_empty _ h), fun _ h => elim (notMem_empty _ h)⟩
    · rintro ⟨_, _, h⟩
      refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => elim (notMem_empty z hz)⟩
      rcases h z hz with ⟨i, hi, _⟩; exact elim (Nat.not_lt_zero i hi)
  | n + 1, p => by
    simp only [flP, yR, mem_sep, y1]
    constructor
    · rintro ⟨⟨qt, w5⟩, hsv⟩
      refine ⟨w5, hsv, fun z hzp => ?_⟩
      rcases mem_union.1 (qt hzp) with h1 | h2
      · rcases mem_sUnion.1 h1 with ⟨q, hq, hzq⟩
        rcases (qC.1 hq).2.2 z hzq with ⟨i, hi, a, b, y, hy, hz⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, a, b, y, hy, hz⟩
      · rcases mem_prod.1 h2 with ⟨k, hk, y, hy, rfl⟩
        rcases mem_prod.1 hk with ⟨iz, hiz, ab, hab, rfl⟩; rw [mem_singleton.1 hiz]
        rcases mem_prod.1 hab with ⟨az, haz, bz, hbz, rfl⟩; rcases jb.1 haz with ⟨a, rfl⟩
        rcases jb.1 hbz with ⟨b, rfl⟩; exact ⟨n, Nat.lt_succ_self n, a, b, y, hy, rfl⟩
    · rintro ⟨w5, hsv, kM⟩
      refine ⟨⟨fun z hzp => ?_, w5⟩, hsv⟩
      rcases kM z hzp with ⟨i, hi, a, b, y, hy, rfl⟩
      rcases lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · refine mem_union.2 (inl (mem_sUnion.2
          ⟨{pair (qb i a b) y}, qC.2 ⟨(finite_singleton _).subset (fun _ hw => mem_singleton.1
            hw),
            fun _ _ _ h1 h2 => ?_, fun w hw => ?_⟩, mem_singleton.2 rfl⟩))
        · rw [mem_singleton] at h1 h2
          exact (pair_inj.1 (h1.trans h2.symm)).2
        · rw [mem_singleton.1 hw]; exact ⟨i, hlt, a, b, y, hy, rfl⟩
      · exact mem_union.2 (inr (pair_mem_prod.2
          ⟨pair_mem_prod.2 ⟨mem_singleton.2 rfl, pair_mem_prod.2 ⟨j2 a, j2 b⟩⟩, hy⟩))
private theorem yb (n : ℕ) : (∅ : zZ) ∈ flP n :=
  qC.2 ⟨by simp, fun _ _ _ h => elim (notMem_empty _ h), fun _ h => elim (notMem_empty _ h)⟩
private theorem gg {m n : ℕ} (hmn : m ≤ n) : flP m ⊆ flP n := fun _ hp => by
  rcases qC.1 hp with ⟨hf, hs, ha⟩
  exact qC.2 ⟨hf, hs, fun z hz =>
    let ⟨i, hi, r⟩ := ha z hz; ⟨i, Nat.lt_of_lt_of_le hi hmn, r⟩⟩
private theorem uH :
    jc v0 (fun v : fV 3 => v 2 = yR (v 0) (v 1)) := by
  have h0 := jo; have hw := jC h0
  have q1C : jc v0 (fun u : fV 3 => (∃ q ∈ u 1, u 2 ∈ q) ∨
      ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, ∃ y ∈ v0,
        (∀ t ∈ y, ∃ m ∈ ZFSet.omega, ∃ p ∈ u 1, t = pair m p) ∧
        u 2 = pair (pair (u 0) (pair a b)) y) :=
    j8 (qJ
      (jX h0 1 (ju h0.1 2 3))
      (j4 h0 hw (j4 h0 hw (j6 (j1
        (jr h0 5 (j4 h0 hw (jX h0 1 (jm h0 7 8 6))))
        (j6 (j1 (jm h0 3 4 6)
          (j6 (j1 (jm h0 0 6 7) (jm h0 7 5 2))))))))))
      fun u hu => or_congr_right (exists_congr fun a => and_congr_right fun ha =>
        exists_congr fun b => and_congr_right fun hb => exists_congr fun y =>
        and_congr_right fun _ => and_congr_right fun _ => by
          have ha0 := h0.2.1 _ hw a ha; have hb0 := h0.2.1 _ hw b hb; have hab := jD h0 ha0 hb0
          exact ⟨fun ⟨w₁, _, hw₁, w₂, _, hw₂, hr⟩ => by
              change w₁ = pair a b at hw₁; change w₂ = pair (u 0) w₁ at hw₂
              change u 2 = pair w₂ y at hr; rw [hr, hw₂, hw₁],
            fun hr => ⟨_, hab, rfl, _, jD h0 (hu 0) hab, rfl, hr⟩⟩)
  have q2I : jc v0 (fun u : fV 3 => u 2 ∈ yR (u 0) (u 1)) := j8 (j1
      (jr h0 2 (j3 ![0, 1, 3] q1C))
      (j1 (j3 ![2] (yE h0))
        (j3 ![2] (zQ h0)))) fun u _ => by
      simp only [yR, mem_sep, y1, xo.symm]; rw [and_assoc]
      refine and_congr (Iff.trans (forall₂_congr fun z _ => ?_) subset_def.symm) Iff.rfl
      refine Iff.trans (or_congr Iff.rfl ?_) (mem_union.trans (or_congr mem_sUnion Iff.rfl)).symm
      constructor
      · rintro ⟨a, ha, b, hb, y, hy0, hys, hze⟩
        change z = _ at hze; rw [hze]
        refine pair_mem_prod.2 ⟨pair_mem_prod.2
          ⟨mem_singleton.2 rfl, pair_mem_prod.2 ⟨ha, hb⟩⟩,
          jq.2 ⟨fun t ht => ?_, hy0⟩⟩
        rcases hys t ht with ⟨m, hm, p, hp, rfl⟩; exact pair_mem_prod.2 ⟨hm, hp⟩
      · intro hz
        rcases mem_prod.1 hz with ⟨k, hk, y, hy, rfl⟩
        rcases mem_prod.1 hk with ⟨k', hk', ab, hab, rfl⟩; rw [mem_singleton.1 hk']
        rcases mem_prod.1 hab with ⟨a, ha, b, hb, rfl⟩; rcases jq.1 hy with ⟨hys, hy0⟩
        exact ⟨a, ha, b, hb, y, hy0, fun t ht => mem_prod.1 (hys ht), rfl⟩
  refine j8 (jG (z8 (ju h0.1 3 2)
    (j3 ![0, 1, 3] q2I))) fun v hv => ?_
  have hsN : yR (v 0) (v 1) ∈ v0 := by
    have hL := z9 h0 (q2 h0 hw (hv 1))
    have hU := kG h0 (zz h0 (hv 1))
      (q2 h0 (q2 h0 (q0 h0 (hv 0)) (q2 h0 hw hw)) hL)
    exact ja h0 (kW h0 hU) (zQ h0)
  exact ⟨fun h => ZFSet.ext fun z => ⟨fun hz => (h z (h0.2.1 (v 2) (hv 2) z hz)).1 hz,
        fun hz => (h z (h0.2.1 _ hsN z hz)).2 hz⟩,
    fun h z _ => by change z ∈ v 2 ↔ z ∈ yR (v 0) (v 1); rw [h]⟩
private theorem yG :
    ∃ seq ∈ v0, ∀ z, z ∈ seq ↔ ∃ n : ℕ, z = pair (j7 n) (flP n) := by
  have h0 := jo; have hw := jC h0; have he1 : ({(∅ : zZ)} : zZ) ∈ v0 := q0 h0 (jJ h0)
  let f9 : zZ → zZ → Prop := fun m f => m ∈ ZFSet.omega ∧ pair ∅ {∅} ∈ f ∧
    ∀ k ∈ m, ∀ P ∈ v0, pair k P ∈ f → (∀ P' ∈ v0, pair k P' ∈ f → P' = P) ∧
      (insert k k ∈ m → pair (insert k k) (yR k P) ∈ f)
  have vf : jc v0 (fun u : fV 2 => u 1 = insert (u 0) (u 0)) :=
    j8 (j1 (j1 (ju h0.1 0 1) (jL h0 0 1))
      (jr h0 1 (qJ (qO h0.1 2 0) (ju h0.1 2 0))))
      fun u _ => ⟨fun ⟨⟨hm, hs⟩, ha⟩ => ZFSet.ext fun z => ⟨fun hz => mem_insert_iff.2 (ha z hz),
            fun hz => (mem_insert_iff.1 hz).elim (fun h => h ▸ hm) (fun h => hs h)⟩,
        fun h => ⟨⟨h ▸ mem_insert_iff.2 (inl rfl), fun _ hz => h ▸ mem_insert_iff.2 (inr hz)⟩,
          fun _ hz => mem_insert_iff.1 (h ▸ hz)⟩⟩
  have gQ : jc v0 (fun v : fV 2 => f9 (v 0) (v 1)) := j8 (j1 (jx hw 0) (j1
      (j6 (j1 (jn (jJ h0) 2)
        (j6 (j1 (jn he1 3) (je h0 2 3 1)))))
      (jr h0 0 (jG (jp (je h0 2 3 1)
        (j1
          (jG (jp (je h0 2 4 1) (qO h0.1 4 3)))
          (jG (jp (j3 ![2, 4] vf)
            (jp (ju h0.1 4 0)
              (j6 (j1 (j3 ![2, 3, 5] uH)
                (je h0 4 5 1)))))))))))) fun v _ =>
      and_congr_right fun hm => and_congr
        ⟨fun ⟨a1, _, h1, a2, _, h2, hp⟩ => by
            have hp' : pair a1 a2 ∈ v 1 := hp
            rwa [show a1 = ∅ from h1, show a2 = {∅} from h2] at hp',
          fun hp => ⟨∅, jJ h0, rfl, {∅}, he1, rfl, hp⟩⟩
        (forall₂_congr fun k hk => forall₂_congr fun P hP => imp_congr_right fun _ =>
          and_congr_right fun _ => by
            have hkN := h0.2.1 (v 0) (h0.2.1 _ hw (v 0) hm) k hk; have hsN := kd h0 hkN hkN
            have q35 : yR k P ∈ v0 := by
              have hL := z9 h0 (q2 h0 hw hP)
              have hU := kG h0 (zz h0 hP)
                (q2 h0 (q2 h0 (q0 h0 hkN) (q2 h0 hw hw)) hL)
              exact ja h0 (kW h0 hU) (zQ h0)
            exact ⟨fun h hkm => by
                rcases h _ hsN rfl hkm with ⟨w, _, hw', hp⟩
                change w = yR k P at hw'; rwa [hw'] at hp,
              fun h s _ hse hsm => ⟨yR k P, q35, rfl, by
                change s = insert k k at hse; rw [hse] at hsm ⊢; exact h hsm⟩⟩)
  have vY : ∀ n : ℕ, ∀ f ∈ v0, f9 (j7 (n + 1)) f →
      ∀ j ≤ n, ∀ P, pair (j7 j) P ∈ f → P = flP j := by
    intro n f hf0 hf j
    induction j with
    | zero =>
      intro _ P hP
      exact (hf.2.2 ∅ (jS.2 (Nat.zero_lt_succ n)) {∅} he1 hf.2.1).1 P
        (jh h0 (h0.2.1 f hf0 _ hP)).2 hP
    | succ j ih =>
      intro hj P hP
      have hlt : j < n + 1 := by omega
      have kf : pair (j7 (j + 1)) (flP (j + 1)) ∈ f := by
        have hex : ∀ i ≤ n, pair (j7 i) (flP i) ∈ f := fun i =>
          Nat.rec (fun _ => hf.2.1) (fun i' ihi hi' =>
            (hf.2.2 (j7 i') (jS.2 (by omega)) (flP i') (qh i')
              (ihi (by omega))).2 (jS.2 (Nat.succ_lt_succ hi'))) i
        exact hex (j + 1) hj
      exact (hf.2.2 (j7 (j + 1)) (jS.2 (Nat.succ_lt_succ hj))
        (flP (j + 1)) (qh (j + 1)) kf).1 P
        (jh h0 (h0.2.1 f hf0 _ hP)).2 hP
  have fK : ∀ n : ℕ, ∃ f ∈ v0, f9 (j7 (n + 1)) f ∧ pair (j7 n) (flP n) ∈ f := by
    intro n
    let T : sZ := (fun j : Fin (n + 1) => pair (j7 j.1) (flP j.1)) '' Set.univ
    have q2M : T.Finite := Set.toFinite T
    have qt : ∀ z ∈ T, z ∈ v0 := by
      rintro _ ⟨j, _, rfl⟩; exact jD h0 (jQ h0 j.1) (qh j.1)
    let f := range fun j : Fin (n + 1) => pair (j7 j.1) (flP j.1)
    have qg : ∀ j P, pair (j7 j) P ∈ f ↔ j ≤ n ∧ P = flP j := by
      intro j P; simp only [f, mem_range]
      constructor
      · rintro ⟨i, heq⟩
        rcases pair_inj.1 heq with ⟨hi, hP⟩; have hij := jF.1 hi; subst hij
        exact ⟨Nat.lt_succ_iff.1 i.2, hP.symm⟩
      · rintro ⟨hj, rfl⟩; exact ⟨⟨j, Nat.lt_succ_iff.2 hj⟩, rfl⟩
    have hf0 : f ∈ v0 := y0 h0
      (q2M.subset fun z hz => by
        rcases mem_range.1 hz with ⟨j, rfl⟩; exact ⟨j, trivial, rfl⟩)
      fun z hz => by
        rcases mem_range.1 hz with ⟨j, rfl⟩; exact jD h0 (jQ h0 j.1) (qh j.1)
    refine ⟨f, hf0, ⟨j2 (n + 1), (qg 0 {∅}).2 ⟨Nat.zero_le n, rfl⟩,
      fun k hk P _ hP => ?_⟩, (qg n (flP n)).2 ⟨le_rfl, rfl⟩⟩
    rcases z2.1 hk with ⟨j, hj, rfl⟩; rcases (qg j P).1 hP with ⟨_, rfl⟩
    exact ⟨fun P' _ hP' => ((qg j P').1 hP').2, fun hsm =>
      (qg (j + 1) (flP (j + 1))).2 ⟨Nat.lt_succ_iff.1 (jS.1 hsm), rfl⟩⟩
  have hR := j6 (k := 2) (j1 (j3 ![0, 2] vf)
    (j6 (j1 (j3 ![2, 3] gQ)
      (j6 (j1 (je h0 0 4 3) (jm h0 0 4 1))))))
  rcases jH h0 hw hR (fun k hk z₁ _ z₂ _ h₁ h₂ => by
    rcases jb.1 hk with ⟨n, rfl⟩; rcases h₁ with ⟨s₁, _, hs₁, f₁, hf₁0, hf₁, P₁, _, hp₁, hz₁⟩
    rcases h₂ with ⟨s₂, _, hs₂, f₂, hf₂0, hf₂, P₂, _, hp₂, hz₂⟩
    change s₁ = j7 (n + 1) at hs₁; change s₂ = j7 (n + 1) at hs₂; rw [hs₁] at hf₁; rw [hs₂] at hf₂
    change z₁ = pair (j7 n) P₁ at hz₁; change z₂ = pair (j7 n) P₂ at hz₂
    rw [hz₁, hz₂, vY n f₁ hf₁0 hf₁ n le_rfl P₁ hp₁,
      vY n f₂ hf₂0 hf₂ n le_rfl P₂ hp₂]) with ⟨seq, q1y, q3V⟩
  refine ⟨seq, q1y, fun z => (q3V z).trans ?_⟩
  constructor
  · rintro ⟨k, hk, _, s, _, hs, f, hf0, hf, P, _, hp, hz⟩
    rcases jb.1 hk with ⟨n, rfl⟩; change s = j7 (n + 1) at hs; rw [hs] at hf
    exact ⟨n, hz.trans (congrArg (pair (j7 n)) (vY n f hf0 hf n le_rfl P hp))⟩
  · rintro ⟨n, rfl⟩
    rcases fK n with ⟨f, hf0, hf, hpf⟩
    exact ⟨j7 n, j2 n, jD h0 (jQ h0 n) (qh n),
      j7 (n + 1), jQ h0 (n + 1), rfl, f, hf0, hf, flP n, qh n, hpf, rfl⟩
private def wV : zZ := choose yG
private theorem y5 : wV ∈ v0 := (choose_spec yG).1
private theorem gm {z : zZ} :
    z ∈ wV ↔ ∃ n : ℕ, z = pair (j7 n) (flP n) :=
  (choose_spec yG).2 z
private theorem zF {n : ℕ} {P : zZ} :
    pair (j7 n) P ∈ wV ↔ P = flP n := by
  rw [gm]
  exact ⟨fun ⟨m, h⟩ => by
      rcases pair_inj.1 h with ⟨hm, hP⟩; cases jF.1 hm.symm; exact hP,
    fun h => ⟨n, h ▸ rfl⟩⟩
private def ji : zZ := sUnion ((sUnion (sUnion wV)).sep fun P => ∃ k ∈ ZFSet.omega, pair k P ∈ wV)
private theorem jN {p : zZ} :
    p ∈ ji ↔ ∃ n : ℕ, p ∈ flP n := by
  simp only [ji, mem_sUnion, mem_sep]
  constructor
  · rintro ⟨P, ⟨_, k, hk, hkP⟩, hp⟩
    rcases jb.1 hk with ⟨n, rfl⟩; rw [zF.1 hkP] at hp; exact ⟨n, hp⟩
  · rintro ⟨n, hp⟩
    have hpf : pair (j7 n) (flP n) ∈ wV := zF.2 rfl
    exact ⟨flP n, ⟨⟨{j7 n, flP n}, ⟨_, hpf, mem_pair.2 (inr rfl)⟩,
      mem_pair.2 (inr rfl)⟩, j7 n, j2 n, hpf⟩, hp⟩
private theorem jZ : ji ∈ v0 := by
  have h0 := jo
  exact zz h0 (ja h0 (zz h0 (zz h0 y5))
    (j4 h0 (jC h0) (j5 h0 1 0 y5)))
private theorem q8 {p : zZ} :
    p ∈ ji ↔ ({z : zZ | z ∈ p}).Finite ∧ zv p ∧ ∀ z ∈ p, ∃ (i a b : ℕ) (y : zZ),
        y ∈ qz i ∧ z = pair (qb i a b) y := by
  rw [jN]
  constructor
  · rintro ⟨n, hp⟩
    rcases qC.1 hp with ⟨hf, hs, ha⟩
    exact ⟨hf, hs, fun z hz => let ⟨i, _, r⟩ := ha z hz; ⟨i, r⟩⟩
  · rintro ⟨hf, hs, ha⟩
    have hbd : ∀ (T : sZ), T.Finite → (∀ z ∈ T, z ∈ p) →
        ∃ n : ℕ, ∀ z ∈ T, ∃ i < n, ∃ (a b : ℕ) (y : zZ), y ∈ qz i ∧ z = pair (qb i a b) y := by
      intro T hT
      refine Finite.induction_on _ hT ?_ ?_
      · intro _; exact ⟨0, fun _ h => elim h⟩
      · intro z t _ _ ih qt
        rcases ha z (qt z (Set.mem_insert z t)) with ⟨i, a, b, y, hy, hz⟩
        rcases ih (fun w hw => qt w (mem_insert_of_mem z hw)) with ⟨n, hn⟩
        refine ⟨max (i + 1) n, fun w hw => ?_⟩
        rcases Set.mem_insert_iff.1 hw with rfl | hwt
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _), a, b, y, hy, hz⟩
        · rcases hn w hwt with ⟨j, hj, r⟩
          exact ⟨j, lt_of_lt_of_le hj (le_max_right _ _), r⟩
    rcases hbd {z | z ∈ p} hf (fun _ h => h) with ⟨n, hn⟩
    exact ⟨n, qC.2 ⟨hf, hs, hn⟩⟩
private def xB (P : zZ) : zZ := (P.prod P).sep fun z => ∃ q p, z = pair q p ∧ p ⊆ q
private theorem jj {P q p : zZ} :
    pair q p ∈ xB P ↔ q ∈ P ∧ p ∈ P ∧ p ⊆ q := by
  simp only [xB, mem_sep, pair_mem_prod]
  exact ⟨fun ⟨⟨hq, hp⟩, _, _, heq, hs⟩ => by
      rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨hq, hp, hs⟩,
    fun ⟨hq, hp, hs⟩ => ⟨⟨hq, hp⟩, q, p, rfl, hs⟩⟩
private theorem xv {N : sZ} (hN : IsTransitiveZFModel N)
    {P : zZ} (hP : P ∈ N) (he : (∅ : zZ) ∈ P) :
    jO N P (xB P) ∅ := by
  have kn := j4 (k := 1) hN hP (j4 hN hP
    (j1 (jm hN 1 2 0) (jL hN 2 1)))
  have hs := ja hN (q2 hN hP hP) kn
  have q3B : xB P ∈ N := by
    convert hs using 1; refine ZFSet.ext fun z => ?_
    simp only [xB, mem_sep, mem_prod]
    refine and_congr_right fun ⟨q, hq, p, hp, hz⟩ => ?_
    subst hz
    exact ⟨fun ⟨_, _, heq, qt⟩ => by
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨q, hq, p, hp, rfl, qt⟩,
      fun ⟨q', _, p', _, h1, h2⟩ => ⟨q', p', h1, h2⟩⟩
  refine ⟨hP, q3B, he, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨q, hq, p, hp, rfl⟩; exact ⟨q, hq, p, hp, rfl⟩
  · intro p hp; exact jj.2 ⟨hp, hp, fun _ h => h⟩
  · intro r q p hrq hqp
    rcases jj.1 hrq with ⟨hr, _, h1⟩; rcases jj.1 hqp with ⟨_, hp, h2⟩
    exact jj.2 ⟨hr, hp, fun _ h => h1 (h2 h)⟩
  · intro p hp
    exact jj.2 ⟨hp, he, fun _ h => elim (notMem_empty _ h)⟩
private def zX : zZ := xB ji
private def q07 (n : ℕ) : zZ := xB (flP n)
private theorem qc : jO v0 ji zX ∅ := xv jo jZ
    (jN.2 ⟨0, yb 0⟩)
private theorem kk (n : ℕ) : jO v0 (flP n) (q07 n) ∅ := xv jo (qh n) (yb n)
private def xt (n : ℕ) (p : zZ) : zZ := p.sep fun z => ∃ i ∈ j7 n, ∃ ab y, z = pair (pair i ab) y
private theorem yx (n : ℕ) (p : zZ) : xt n p ⊆ p := sep_subset
private theorem xI (n : ℕ) {p : zZ} (hp : p ∈ ji) :
    xt n p ∈ flP n := by
  rcases q8.1 hp with ⟨hf, hs, ha⟩
  refine qC.2 ⟨hf.subset fun _ h => (mem_sep.1 h).1,
    fun a b₁ b₂ h1 h2 => hs a b₁ b₂ (mem_sep.1 h1).1 (mem_sep.1 h2).1,
    fun z hz => ?_⟩
  rcases mem_sep.1 hz with ⟨hzp, i', hi', ab, y', heq⟩; rcases ha z hzp with ⟨i, a, b, y, hy, rfl⟩
  rcases pair_inj.1 heq with ⟨hk, _⟩; have hii : j7 i = i' := (pair_inj.1 hk).1; rw [← hii] at hi'
  exact ⟨i, jS.1 hi', a, b, y, hy, rfl⟩
private theorem vn {n : ℕ} {p : zZ} (hp : p ∈ flP n) : xt n p = p := by
  refine ZFSet.ext fun z => mem_sep.trans ⟨fun h => h.1, fun hzp => ⟨hzp, ?_⟩⟩
  rcases (qC.1 hp).2.2 z hzp with ⟨i, hi, a, b, y, _, rfl⟩
  exact ⟨j7 i, jS.2 hi, pair (j7 a) (j7 b), y, rfl⟩
private theorem xF {p q : zZ} (hp : p ∈ ji)
    (hq : q ∈ ji) (hsv : zv (p ∪ q)) : p ∪ q ∈ ji := by
  rcases q8.1 hp with ⟨hfp, _, hap⟩; rcases q8.1 hq with ⟨hfq, _, haq⟩
  refine q8.2 ⟨(hfp.union hfq).subset fun z hz => mem_union.1 hz,
    hsv, fun z hz => (mem_union.1 hz).elim (hap z) (haq z)⟩
private def qk (π : pN) : Prop :=
  (∀ i : ℕ, Function.Bijective (π i)) ∧ ∃ B : ℕ, ∀ i a : ℕ, (B ≤ i ∨ B ≤ a) → π i a = a
private def k8 (n : ℕ) (π : pN) : Prop := qk π ∧ ∀ i < n, ∀ a : ℕ, π i a = a
private theorem u0 : qk (fun _ a => a) := ⟨fun _ => Function.bijective_id, 0, fun _ _ _ => rfl⟩
private theorem kp {π₁ π₂ : pN} (h₁ : qk π₁) (h₂ : qk π₂) :
    qk (fun i a => π₁ i (π₂ i a)) := by
  rcases h₁ with ⟨hb₁, B₁, hB₁⟩; rcases h₂ with ⟨hb₂, B₂, hB₂⟩
  refine ⟨fun i => (hb₁ i).comp (hb₂ i), max B₁ B₂, fun i a h => ?_⟩
  rcases h with hi | ha
  · dsimp only [Function.comp]
    rw [hB₂ i a (inl (le_trans (le_max_right _ _) hi)),
      hB₁ i a (inl (le_trans (le_max_left _ _) hi))]
  · dsimp only [Function.comp]
    rw [hB₂ i a (inr (le_trans (le_max_right _ _) ha)),
      hB₁ i a (inr (le_trans (le_max_left _ _) ha))]
private def jK (π : pN) (i a : ℕ) : ℕ := open Classical in
  if h : ∃ b : ℕ, π i b = a then choose h else a
private theorem qw {π : pN} (hπ : qk π) (i a : ℕ) :
    π i (jK π i a) = a := by
  dsimp only [jK]; rw [dif_pos ((hπ.1 i).2 a)]; exact choose_spec ((hπ.1 i).2 a)
private theorem kQ {π : pN} (hπ : qk π) (i a : ℕ) :
    jK π i (π i a) = a :=
  (hπ.1 i).1 (qw hπ i (π i a))
private theorem z4 {π : pN} (hπ : qk π) : qk (jK π) := by
  rcases hπ.2 with ⟨B, hB⟩
  refine ⟨fun i => ⟨fun a b h => by rw [← qw hπ i a, ← qw hπ i b, h],
    fun a => ⟨π i a, kQ hπ i a⟩⟩, B, fun i a h => ?_⟩
  apply (hπ.1 i).1
  rw [qw hπ, hB i a h]
private theorem yY {n : ℕ} {π : pN} (hπ : k8 n π) :
    k8 n (jK π) :=
  ⟨z4 hπ.1, fun i hi a => by
    apply (hπ.1.1 i).1; rw [qw hπ.1, hπ.2 i hi a]⟩
private theorem fU {n : ℕ} {π ρ : pN} (hπ : qk π) (hρ : k8 n ρ) :
    k8 n (fun i a => π i (ρ i (jK π i a))) :=
  ⟨kp hπ (kp hρ.1 (z4 hπ)), fun i hi a => by dsimp only; rw [hρ.2 i hi, qw hπ]⟩
private def q1 (π : pN) : zZ := (ZFSet.omega.prod (ZFSet.omega.prod ZFSet.omega)).sep fun z =>
    ∃ i a : ℕ, π i a ≠ a ∧ z = pair (j7 i) (pair (j7 a) (j7 (π i a)))
private theorem vE {π₁ π₂ : pN} (h : q1 π₁ = q1 π₂) :
    π₁ = π₂ := by
  funext i a
  by_cases h1 : π₁ i a = a
  · by_cases h2 : π₂ i a = a
    · exact h1.trans h2.symm
    · have hm : pair (j7 i) (pair (j7 a) (j7 (π₂ i a))) ∈ q1 π₁ :=
        h.symm ▸ mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 i, pair_mem_prod.2 ⟨j2 a, j2 _⟩⟩, i, a, h2, rfl⟩
      rcases (mem_sep.1 hm).2 with ⟨i', a', hne, heq⟩; rcases zY heq with ⟨rfl, rfl, _⟩
      exact elim (hne h1)
  · have hm : pair (j7 i) (pair (j7 a) (j7 (π₁ i a))) ∈ q1 π₂ :=
      h ▸ mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 i, pair_mem_prod.2 ⟨j2 a, j2 _⟩⟩, i, a, h1, rfl⟩
    rcases (mem_sep.1 hm).2 with ⟨i', a', _, heq⟩; rcases zY heq with ⟨rfl, rfl, hc⟩; exact hc
private def ge (g : zZ) : Prop := (∀ i a b, pair i (pair a b) ∈ g → a ≠ b) ∧
  (∀ i a b₁ b₂, pair i (pair a b₁) ∈ g → pair i (pair a b₂) ∈ g → b₁ = b₂) ∧
  (∀ i a₁ a₂ b, pair i (pair a₁ b) ∈ g → pair i (pair a₂ b) ∈ g → a₁ = a₂) ∧
  ∀ i a b, pair i (pair a b) ∈ g → ∃ c, pair i (pair b c) ∈ g
private def yl : zZ := (wM (ZFSet.omega.prod (ZFSet.omega.prod ZFSet.omega))).sep ge
private theorem zU {g : zZ} :
    g ∈ yl ↔ ∃ π : pN, qk π ∧ g = q1 π := by
  simp only [yl, mem_sep, y1]
  constructor
  · rintro ⟨⟨qt, w5⟩, hne, hsv, q2h, hcl⟩
    let π : pN := fun i a => open Classical in
      if h : ∃ b : ℕ, qb i a b ∈ g then choose h else a
    have hπ_of : ∀ {i a b : ℕ}, qb i a b ∈ g → π i a = b := fun {i a b} hm => by
      have hex : ∃ b' : ℕ, qb i a b' ∈ g := ⟨b, hm⟩; dsimp only [π]; rw [dif_pos hex]
      exact jF.1 (hsv _ _ _ _ (choose_spec hex) hm)
    have hπ_none : ∀ {i a : ℕ}, (∀ b : ℕ, qb i a b ∉ g) → π i a = a := fun {i a} hn => by
      dsimp only [π]; rw [dif_neg fun ⟨b, hb⟩ => hn b hb]
    have fN : ∀ i : ℕ, Function.Bijective (π i) := by
      intro i; refine ⟨fun a₁ a₂ heq => ?_, fun b => ?_⟩
      · by_cases h1 : ∃ b₁ : ℕ, qb i a₁ b₁ ∈ g <;>
        by_cases h2 : ∃ b₂ : ℕ, qb i a₂ b₂ ∈ g
        · rcases h1 with ⟨b₁, hb₁⟩; rcases h2 with ⟨b₂, hb₂⟩
          rw [hπ_of hb₁, hπ_of hb₂] at heq; subst heq; exact jF.1 (q2h _ _ _ _ hb₁ hb₂)
        · rcases h1 with ⟨b₁, hb₁⟩
          rw [hπ_of hb₁, hπ_none fun b hb => h2 ⟨b, hb⟩] at heq; subst heq
          rcases hcl _ _ _ hb₁ with ⟨c, hc⟩
          have hcw := (pair_mem_prod.1 (pair_mem_prod.1 (qt hc)).2).2
          rcases jb.1 hcw with ⟨cn, rfl⟩; exact elim (h2 ⟨cn, hc⟩)
        · rcases h2 with ⟨b₂, hb₂⟩
          rw [hπ_none fun b hb => h1 ⟨b, hb⟩, hπ_of hb₂] at heq; subst heq
          rcases hcl _ _ _ hb₂ with ⟨c, hc⟩
          have hcw := (pair_mem_prod.1 (pair_mem_prod.1 (qt hc)).2).2
          rcases jb.1 hcw with ⟨cn, rfl⟩; exact elim (h1 ⟨cn, hc⟩)
        · rwa [hπ_none fun b hb => h1 ⟨b, hb⟩, hπ_none fun b hb => h2 ⟨b, hb⟩] at heq
      · by_cases hb : ∃ c : ℕ, qb i b c ∈ g
        ·
          have fc : ∃ a : ℕ, qb i a b ∈ g := by
            let S : Set ℕ := {x : ℕ | ∃ c : ℕ, qb i x c ∈ g}
            have hSf : S.Finite := (w5.image fun z => open Classical in
              if h : ∃ a c : ℕ, z = qb i a c then choose h else 0).subset
              fun x ⟨c, hxc⟩ => ⟨qb i x c, hxc, by
                have hex : ∃ a c' : ℕ, qb i x c = qb i a c' := ⟨x, c, rfl⟩
                dsimp only; rw [dif_pos hex]; exact (zY (choose_spec (choose_spec hex))).2.1.symm⟩
            have q2A : ∀ x ∈ S, π i x ∈ S := by
              rintro x ⟨c, hxc⟩; rw [hπ_of hxc]; rcases hcl _ _ _ hxc with ⟨d, hd⟩
              rcases jb.1
                (pair_mem_prod.1 (pair_mem_prod.1 (qt hd)).2).2 with ⟨dn, rfl⟩
              exact ⟨dn, hd⟩
            have q2q : Set.InjOn (π i) S := by
              rintro x₁ ⟨c₁, h₁⟩ x₂ ⟨c₂, h₂⟩ he; rw [hπ_of h₁, hπ_of h₂] at he; subst he
              exact jF.1 (q2h _ _ _ _ h₁ h₂)
            have q0T : S ⊆ π i '' S := by
              classical
              let fs := hSf.toFinset
              have q1R : (fs.image (π i)).card = fs.card :=
                Finset.card_image_of_injOn fun x hx y hy =>
                  q2q (hSf.mem_toFinset.1 hx) (hSf.mem_toFinset.1 hy)
              have q2V : fs.image (π i) ⊆ fs := fun y hy => by
                rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
                exact hSf.mem_toFinset.2 (q2A x (hSf.mem_toFinset.1 hx))
              have q42 := Finset.eq_of_subset_of_card_le q2V (le_of_eq q1R.symm); intro y hy
              have hyf : y ∈ fs.image (π i) := by rw [q42]; exact hSf.mem_toFinset.2 hy
              rcases Finset.mem_image.1 hyf with ⟨x, hx, rfl⟩
              exact ⟨x, hSf.mem_toFinset.1 hx, rfl⟩
            rcases q0T hb with ⟨a, ⟨c, hac⟩, hab⟩
            rw [hπ_of hac] at hab; subst hab; exact ⟨a, hac⟩
          rcases fc with ⟨a, hab⟩; exact ⟨a, hπ_of hab⟩
        · exact ⟨b, hπ_none fun c hc => hb ⟨c, hc⟩⟩
    have hbd : ∃ B : ℕ, ∀ i a : ℕ, (B ≤ i ∨ B ≤ a) → π i a = a := by
      have uv : ∀ (T : sZ), T.Finite → (∀ z ∈ T, z ∈ g) →
          ∃ B : ℕ, ∀ z ∈ T, ∀ i a c : ℕ, z = qb i a c → i < B ∧ a < B := by
        intro T hT
        refine Finite.induction_on _ hT ?_ ?_
        · intro _; exact ⟨0, fun _ h => elim h⟩
        · intro z t _ _ ih ht
          rcases mem_prod.1 (qt (ht z (Set.mem_insert z t))) with ⟨iz, hiz, ac, hac, rfl⟩
          rcases mem_prod.1 hac with ⟨az, haz, cz, _, rfl⟩; rcases jb.1 hiz with ⟨i₀, rfl⟩
          rcases jb.1 haz with ⟨a₀, rfl⟩
          rcases ih (fun w hw => ht w (mem_insert_of_mem _ hw)) with ⟨B, hB⟩
          refine ⟨max B (max (i₀ + 1) (a₀ + 1)), fun w hw i a c heq => ?_⟩
          rcases Set.mem_insert_iff.1 hw with rfl | hwt
          · rcases pair_inj.1 heq with ⟨hi, ha'⟩
            cases jF.1 hi; cases jF.1 (pair_inj.1 ha').1
            exact ⟨by omega, by omega⟩
          · have := hB w hwt i a c heq; exact ⟨by omega, by omega⟩
      rcases uv {z | z ∈ g} w5 (fun _ h => h) with ⟨B, hB⟩
      exact ⟨B, fun i a h => hπ_none fun c hc => by
        have ⟨hi, ha⟩ := hB _ hc i a c rfl; omega⟩
    refine ⟨π, ⟨fN, hbd⟩, ZFSet.ext fun z => ?_⟩
    simp only [q1, mem_sep]
    constructor
    · intro hzg
      rcases mem_prod.1 (qt hzg) with ⟨iz, hiz, ab, hab, rfl⟩
      rcases mem_prod.1 hab with ⟨az, haz, bz, hbz, rfl⟩; rcases jb.1 hiz with ⟨i, rfl⟩
      rcases jb.1 haz with ⟨a, rfl⟩; rcases jb.1 hbz with ⟨b, rfl⟩; have hpb := hπ_of hzg
      exact ⟨qt hzg, i, a, fun h => hne _ _ _ hzg (congrArg j7 (hpb.symm.trans h)).symm,
        by rw [hpb]⟩
    · rintro ⟨_, i, a, hpa, rfl⟩
      by_cases hex : ∃ b : ℕ, qb i a b ∈ g
      · rcases hex with ⟨b, hb⟩; rwa [hπ_of hb]
      · exact elim (hpa (hπ_none fun b hb => hex ⟨b, hb⟩))
  · rintro ⟨π, ⟨fN, B, hB⟩, rfl⟩
    have w5 : ({z : zZ | z ∈ q1 π}).Finite := by
      let S := (Set.Iio B).prod (Set.Iio B)
      refine (((Set.finite_lt_nat B).prod (Set.finite_lt_nat B)).image
        fun p : ℕ × ℕ => qb p.1 p.2 (π p.1 p.2)).subset fun z hz => ?_
      rcases (mem_sep.1 hz).2 with ⟨i, a, hne, rfl⟩
      have hi : i < B := Classical.byContradiction fun h => hne (hB i a (inl (le_of_not_gt h)))
      have ha : a < B := Classical.byContradiction fun h => hne (hB i a (inr (le_of_not_gt h)))
      exact ⟨(i, a), ⟨hi, ha⟩, rfl⟩
    have qg : ∀ {i a b}, pair i (pair a b) ∈ q1 π ↔
        ∃ i' a' : ℕ, i = j7 i' ∧ a = j7 a' ∧ b = j7 (π i' a') ∧ π i' a' ≠ a' := by
      intro i a b; simp only [q1, mem_sep]
      constructor
      · rintro ⟨_, i', a', hne, heq⟩
        rcases pair_inj.1 heq with ⟨rfl, hab⟩; rcases pair_inj.1 hab with ⟨rfl, rfl⟩
        exact ⟨i', a', rfl, rfl, rfl, hne⟩
      · rintro ⟨i', a', rfl, rfl, rfl, hne⟩
        exact ⟨pair_mem_prod.2 ⟨j2 i', pair_mem_prod.2 ⟨j2 a', j2 _⟩⟩, i', a', hne, rfl⟩
    refine ⟨⟨sep_subset, w5⟩, ?_, ?_, ?_, ?_⟩
    · intro i a b h
      rcases qg.1 h with ⟨i', a', rfl, rfl, rfl, hne⟩; exact fun he => hne (jF.1 he).symm
    · intro i a b₁ b₂ h1 h2
      rcases qg.1 h1 with ⟨i₁, a₁, rfl, rfl, rfl, _⟩; rcases qg.1 h2 with ⟨i₂, a₂, hi, ha, rfl, _⟩
      cases jF.1 hi; cases jF.1 ha; rfl
    · intro i a₁ a₂ b h1 h2
      rcases qg.1 h1 with ⟨i₁, x₁, rfl, rfl, rfl, _⟩; rcases qg.1 h2 with ⟨i₂, x₂, hi, rfl, hb, _⟩
      cases jF.1 hi; rw [(fN i₁).1 (jF.1 hb)]
    · intro i a b h
      rcases qg.1 h with ⟨i', a', rfl, rfl, rfl, hne⟩
      exact ⟨j7 (π i' (π i' a')), qg.2 ⟨i', π i' a', rfl, rfl, rfl, fun he => hne ((fN i').1 he)⟩⟩
private theorem xd : yl ∈ v0 := by
  have h0 := jo; have hw := jC h0; have k4 := kW h0 (q2 h0 hw (q2 h0 hw hw))
  have hs := ja h0 k4 (j1
    (j9 h0 hw (j9 h0 hw (j9 h0 hw
      (jp (qe h0 1 2 3 0) (q5 (qO h0.1 2 3))))))
    (j1
      (j9 h0 hw (j9 h0 hw (j9 h0 hw
        (j9 h0 hw (jp (qe h0 1 2 3 0)
          (jp (qe h0 1 2 4 0) (qO h0.1 3 4)))))))
      (j1
        (j9 h0 hw (j9 h0 hw (j9 h0 hw
          (j9 h0 hw (jp (qe h0 1 2 4 0)
            (jp (qe h0 1 3 4 0) (qO h0.1 2 3)))))))
        (j9 h0 hw (j9 h0 hw (j9 h0 hw
          (jp (qe h0 1 2 3 0)
            (j4 h0 hw (qe h0 1 3 4 0)))))))))
  convert hs using 1; refine ZFSet.ext fun g => ?_
  simp only [yl, mem_sep, y1]
  refine and_congr_right fun ⟨qt, _⟩ => ?_
  have hw3 : ∀ {i a b}, pair i (pair a b) ∈ g →
      i ∈ ZFSet.omega ∧ a ∈ ZFSet.omega ∧ b ∈ ZFSet.omega := fun hm => by
    rcases pair_mem_prod.1 (qt hm) with ⟨hi, hab⟩; exact ⟨hi, pair_mem_prod.1 hab⟩
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨fun i _ a _ b _ hm => h1 i a b hm,
        fun i _ a _ b₁ _ b₂ _ hm1 hm2 => h2 i a b₁ b₂ hm1 hm2,
        fun i _ a₁ _ a₂ _ b _ hm1 hm2 => h3 i a₁ a₂ b hm1 hm2,
        fun i _ a _ b _ hm => let ⟨c, hc⟩ := h4 i a b hm; ⟨c, (hw3 hc).2.2, hc⟩⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨fun i a b hm => let ⟨hi, ha, hb⟩ := hw3 hm; h1 i hi a ha b hb hm,
        fun i a b₁ b₂ hm1 hm2 =>
          let ⟨hi, ha, hb₁⟩ := hw3 hm1; h2 i hi a ha b₁ hb₁ b₂ (hw3 hm2).2.2 hm1 hm2,
        fun i a₁ a₂ b hm1 hm2 =>
          let ⟨hi, ha₁, hb⟩ := hw3 hm1; h3 i hi a₁ ha₁ a₂ (hw3 hm2).2.1 b hb hm1 hm2,
        fun i a b hm =>
          let ⟨hi, ha, hb⟩ := hw3 hm; let ⟨c, _, hc⟩ := h4 i hi a ha b hb hm; ⟨c, hc⟩⟩⟩
private def vF (k : zZ) : zZ := yl.sep fun g => ∀ i ∈ k, ∀ a ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega,
    pair i (pair a b) ∉ g
private theorem wd {n : ℕ} {g : zZ} :
    g ∈ vF (j7 n) ↔ ∃ π : pN, k8 n π ∧ g = q1 π := by
  simp only [vF, mem_sep, zU]
  constructor
  · rintro ⟨⟨π, hπ, rfl⟩, ua⟩
    refine ⟨π, ⟨hπ, fun i hi a => Classical.byContradiction fun hne =>
      ua (j7 i) (jS.2 hi) (j7 a) (j2 a)
        (j7 (π i a)) (j2 _)
        (mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 i, pair_mem_prod.2 ⟨j2 a, j2 _⟩⟩, i, a, hne, rfl⟩)⟩, rfl⟩
  · rintro ⟨π, ⟨hπ, ua⟩, rfl⟩
    refine ⟨⟨π, hπ, rfl⟩, fun i hi a _ b _ hm => ?_⟩
    rcases (mem_sep.1 hm).2 with ⟨i', a', hne, heq⟩; rcases pair_inj.1 heq with ⟨rfl, _⟩
    exact hne (ua i' (jS.1 hi) a')
private def xm (g i a : zZ) : zZ := open Classical in
  if h : ∃ b ∈ ZFSet.omega, pair i (pair a b) ∈ g then choose h else a
private theorem zo (π : pN) (i a : ℕ) :
    xm (q1 π) (j7 i) (j7 a) = j7 (π i a) := by
  dsimp only [xm]
  by_cases hne : π i a = a
  · rw [dif_neg, hne]
    rintro ⟨b, _, hb⟩; rcases (mem_sep.1 hb).2 with ⟨i', a', hne', heq⟩
    rcases pair_inj.1 heq with ⟨hi, hab⟩
    cases jF.1 hi; cases jF.1 (pair_inj.1 hab).1
    exact hne' hne
  · have hex : ∃ b ∈ ZFSet.omega, pair (j7 i) (pair (j7 a) b) ∈ q1 π :=
      ⟨j7 (π i a), j2 _, mem_sep.2
        ⟨pair_mem_prod.2 ⟨j2 i, pair_mem_prod.2 ⟨j2 a, j2 _⟩⟩, i, a, hne, rfl⟩⟩
    rw [dif_pos hex]; rcases (mem_sep.1 (choose_spec hex).2).2 with ⟨i', a', _, heq⟩
    rcases pair_inj.1 heq with ⟨hi, hab⟩
    cases jF.1 hi; cases jF.1 (pair_inj.1 hab).1
    exact (pair_inj.1 hab).2
private def jA (π : pN) (p : zZ) : zZ := range fun idx : p.out.Type =>
    let z := mk (p.out.Func idx)
    open Classical in
    if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
      let i := choose h
      let h1 := choose_spec h
      let a := choose h1
      let h2 := choose_spec h1
      let b := choose h2
      let h3 := choose_spec h2
      let y := choose h3
      pair (qb i (π i a) b) y
    else z
private theorem jR {π : pN} {p : zZ} (hp : p ∈ ji)
    {w : zZ} :
    w ∈ jA π p ↔ ∃ (i a b : ℕ) (y : zZ), pair (qb i a b) y ∈ p ∧ w = pair (qb i (π i a) b) y := by
  have kM := (q8.1 hp).2.2; simp only [jA, mem_range]
  have q09 : ∀ idx : p.out.Type, ∀ (i a b : ℕ) (y : zZ), mk (p.out.Func idx) = pair (qb i a b) y →
      (let z := mk (p.out.Func idx)
        open Classical in
        if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
          pair (qb (choose h)
            (π (choose h) (choose (choose_spec h)))
            (choose (choose_spec (choose_spec h))))
            (choose (choose_spec
              (choose_spec (choose_spec h))))
        else z) = pair (qb i (π i a) b) y := by
    intro idx i a b y heq
    have hex : ∃ (i' a' b' : ℕ) (y' : zZ),
        mk (p.out.Func idx) = pair (qb i' a' b') y' := ⟨i, a, b, y, heq⟩
    dsimp only; rw [dif_pos hex]
    have hsp := choose_spec (choose_spec
      (choose_spec (choose_spec hex)))
    rcases pair_inj.1 (hsp.symm.trans heq) with ⟨hk, hy⟩; rcases zY hk with ⟨hi, ha, hb⟩
    exact congrArg₂ pair (congrArg₂ pair (congrArg j7 hi) (congrArg₂ pair (congrArg j7 (congrArg₂
      π hi ha)) (congrArg j7 hb))) hy
  constructor
  · rintro ⟨idx, rfl⟩
    have hm := qE p idx; rcases kM _ hm with ⟨i, a, b, y, _, heq⟩
    exact ⟨i, a, b, y, heq ▸ hm, q09 idx i a b y heq⟩
  · rintro ⟨i, a, b, y, hm, rfl⟩
    rcases qK hm with ⟨idx, heq⟩; exact ⟨idx, q09 idx i a b y heq.symm⟩
private theorem yr {π : pN} (hπ : qk π) {n : ℕ} {p : zZ}
    (hp : p ∈ flP n) : jA π p ∈ flP n := by
  have hpP : p ∈ ji := jN.2 ⟨n, hp⟩; rcases qC.1 hp with ⟨w5, hsv, kM⟩
  refine qC.2 ⟨?_, ?_, ?_⟩
  · refine (w5.image fun z => open Classical in
      if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
        pair (qb (choose h)
          (π (choose h) (choose (choose_spec h)))
          (choose (choose_spec (choose_spec h))))
          (choose (choose_spec
            (choose_spec (choose_spec h))))
      else z).subset fun w hw => ?_
    rcases (jR hpP).1 hw with ⟨i, a, b, y, hm, rfl⟩
    refine ⟨pair (qb i a b) y, hm, ?_⟩
    have hex : ∃ (i' a' b' : ℕ) (y' : zZ),
        pair (qb i a b) y = pair (qb i' a' b') y' := ⟨i, a, b, y, rfl⟩
    dsimp only; rw [dif_pos hex]
    have hsp := choose_spec (choose_spec
      (choose_spec (choose_spec hex)))
    rcases pair_inj.1 hsp with ⟨hk, hy⟩; rcases zY hk with ⟨hi, ha, hb⟩
    exact congrArg₂ pair (congrArg₂ pair (congrArg j7 hi.symm) (congrArg₂ pair (congrArg j7
      (congrArg₂ π hi.symm ha.symm)) (congrArg j7 hb.symm))) hy.symm
  · intro k y₁ y₂ h1 h2
    rcases (jR hpP).1 h1 with ⟨i₁, a₁, b₁, y₁', hm₁, he₁⟩
    rcases (jR hpP).1 h2 with ⟨i₂, a₂, b₂, y₂', hm₂, he₂⟩; rcases pair_inj.1 he₁ with ⟨rfl, rfl⟩
    rcases pair_inj.1 he₂ with ⟨hk, rfl⟩; rcases zY hk with ⟨rfl, ha, rfl⟩
    cases (hπ.1 i₁).1 ha
    exact hsv _ _ _ hm₁ hm₂
  · intro w hw
    rcases (jR hpP).1 hw with ⟨i, a, b, y, hm, rfl⟩
    rcases kM _ hm with ⟨i', hi', a', b', y', hy', heq⟩; rcases pair_inj.1 heq with ⟨hk, rfl⟩
    rcases zY hk with ⟨rfl, rfl, rfl⟩; exact ⟨i, hi', π i a, b, y, hy', rfl⟩
private theorem jW {π : pN} (hπ : qk π) {p : zZ}
    (hp : p ∈ ji) : jA π p ∈ ji := by
  rcases jN.1 hp with ⟨n, hpn⟩; exact jN.2 ⟨n, yr hπ hpn⟩
private theorem x4 (p : zZ) : jA (fun _ a => a) p = p := by
  by_cases hp : p ∈ ji
  · refine ZFSet.ext fun w => (jR hp).trans ?_
    exact ⟨fun ⟨i, a, b, y, hm, hw⟩ => hw ▸ hm,
      fun hw => let ⟨i, a, b, y, _, he⟩ := (q8.1 hp).2.2 w hw
        ⟨i, a, b, y, he ▸ hw, he⟩⟩
  · refine ZFSet.ext fun w => ?_
    simp only [jA, mem_range]
    have q03 : ∀ z : zZ, (open Classical in
          if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
            pair (qb (choose h)
              (choose (choose_spec h))
              (choose (choose_spec (choose_spec h))))
              (choose (choose_spec
                (choose_spec (choose_spec h))))
          else z) = z := fun z => by
      split_ifs with h
      · exact (choose_spec (choose_spec
          (choose_spec (choose_spec h)))).symm
      · rfl
    simp only [q03]
    exact ⟨fun ⟨idx, hw⟩ => hw ▸ qE p idx, fun hw => let ⟨idx, hi⟩ := qK hw; ⟨idx, hi.symm⟩⟩
private theorem yA (π₁ π₂ : pN) (p : zZ) :
    jA π₁ (jA π₂ p) = jA (fun i a => π₁ i (π₂ i a)) p := by
  have kf : ∀ (π : pN) (z : zZ), (open Classical in
        if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
          pair (qb (choose h)
            (π (choose h) (choose (choose_spec h)))
            (choose (choose_spec (choose_spec h))))
            (choose (choose_spec
              (choose_spec (choose_spec h))))
        else z) =
      (open Classical in
        if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
          pair (qb (choose h)
            (π (choose h) (choose (choose_spec h)))
            (choose (choose_spec (choose_spec h))))
            (choose (choose_spec
              (choose_spec (choose_spec h))))
        else z) := fun _ _ => rfl
  clear kf
  let tr : (pN) → zZ → zZ := fun π z => open Classical in
    if h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y then
      pair (qb (choose h)
        (π (choose h) (choose (choose_spec h)))
        (choose (choose_spec (choose_spec h))))
        (choose (choose_spec
          (choose_spec (choose_spec h))))
    else z
  have q0W : ∀ π i a b y, tr π (pair (qb i a b) y) = pair (qb i (π i a) b) y := by
    intro π i a b y
    have hex : ∃ (i' a' b' : ℕ) (y' : zZ),
        pair (qb i a b) y = pair (qb i' a' b') y' := ⟨i, a, b, y, rfl⟩
    dsimp only [tr]; rw [dif_pos hex]
    have hsp := choose_spec (choose_spec
      (choose_spec (choose_spec hex)))
    rcases pair_inj.1 hsp with ⟨hk, hy⟩; rcases zY hk with ⟨hi, ha, hb⟩
    exact congrArg₂ pair (congrArg₂ pair (congrArg j7 hi.symm) (congrArg₂ pair (congrArg j7
      (congrArg₂ π hi.symm ha.symm)) (congrArg j7 hb.symm))) hy.symm
  have gj : ∀ z, tr π₁ (tr π₂ z) = tr (fun i a => π₁ i (π₂ i a)) z := by
    intro z
    by_cases h : ∃ (i a b : ℕ) (y : zZ), z = pair (qb i a b) y
    · rcases h with ⟨i, a, b, y, rfl⟩; simp only [q0W]
    · have h2 : tr π₂ z = z := by dsimp only [tr]; rw [dif_neg h]
      rw [h2]; dsimp only [tr]; rw [dif_neg h, dif_neg h]
  have qg : ∀ π (q w : zZ), w ∈ jA π q ↔ ∃ z ∈ q, tr π z = w := by
    intro π q w; simp only [jA, mem_range]
    exact ⟨fun ⟨idx, hw⟩ => ⟨_, qE q idx, hw⟩,
      fun ⟨z, hz, hw⟩ => let ⟨idx, hi⟩ := qK hz; ⟨idx, hi ▸ hw⟩⟩
  refine ZFSet.ext fun w => ?_
  rw [qg, qg]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (qg π₂ p u).1 hu with ⟨z, hz, rfl⟩; exact ⟨z, hz, (gj z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨tr π₂ z, (qg π₂ p _).2 ⟨z, hz, rfl⟩, gj z⟩
private theorem kU {π : pN} (hπ : qk π) (p : zZ) :
    jA (jK π) (jA π p) = p := by
  rw [yA]
  have : (fun i a => jK π i (π i a)) = (fun _ a => a) := funext fun i => funext fun a => kQ hπ i a
  rw [this, x4]
private theorem jV {π : pN} (hπ : qk π) (p : zZ) :
    jA π (jA (jK π) p) = p := by
  rw [yA]
  have : (fun i a => π i (jK π i a)) = (fun _ a => a) := funext fun i => funext fun a => qw hπ i a
  rw [this, x4]
private theorem wY {n : ℕ} {π : pN} (hπ : k8 n π)
    {p : zZ} (hp : p ∈ flP n) : jA π p = p := by
  have hpP : p ∈ ji := jN.2 ⟨n, hp⟩
  refine ZFSet.ext fun w => (jR hpP).trans ?_
  constructor
  · rintro ⟨i, a, b, y, hm, rfl⟩
    rcases (qC.1 hp).2.2 _ hm with ⟨i', hi', a', b', y', _, heq⟩
    rcases pair_inj.1 heq with ⟨hk, _⟩; rcases zY hk with ⟨rfl, rfl, rfl⟩; rwa [hπ.2 i hi' a]
  · intro hw
    rcases (qC.1 hp).2.2 w hw with ⟨i, hi, a, b, y, _, rfl⟩
    exact ⟨i, a, b, y, hw, by rw [hπ.2 i hi a]⟩
private theorem jY {π : pN} (hπ : qk π) {q p : zZ} :
    pair (jA π q) (jA π p) ∈ zX ↔ pair q p ∈ zX := by
  have vV : ∀ {σ : pN}, qk σ → ∀ {a b}, pair a b ∈ zX → pair (jA σ a) (jA σ b) ∈ zX := by
    intro σ hσ a b h; rcases jj.1 h with ⟨ha, hb, qt⟩
    refine jj.2 ⟨jW hσ ha, jW hσ hb, fun w hw => ?_⟩
    rcases (jR hb).1 hw with ⟨i, x, c, y, hm, rfl⟩; exact (jR ha).2 ⟨i, x, c, y, qt hm, rfl⟩
  refine ⟨fun h => ?_, vV hπ⟩
  have h' := vV (z4 hπ) h; rwa [kU hπ, kU hπ] at h'
private theorem qU (π : pN) : jA π ∅ = ∅ := by
  refine ZFSet.ext fun w => ⟨fun hw => ?_, fun hw => elim (notMem_empty w hw)⟩
  rcases (jR (jN.2 ⟨0, yb 0⟩)).1 hw
    with ⟨_, _, _, _, hm, _⟩
  exact elim (notMem_empty _ hm)
private theorem vN (n : ℕ) {p q : zZ}
    (hp : p ∈ ji) (hq : q ∈ ji)
    (uN : zv (xt n p ∪ xt n q)) :
    ∃ π : pN, k8 n π ∧ ∃ r ∈ ji, pair r (jA π p) ∈ zX ∧ pair r q ∈ zX := by
  have hbd : ∀ {u : zZ}, u ∈ ji → ∃ M : ℕ, ∀ i a b y, pair (qb i a b) y ∈ u → i < M ∧ a < M := by
    intro u hu; rcases q8.1 hu with ⟨hf, _, ha⟩
    have ul : ∀ (T : sZ), T.Finite → (∀ z ∈ T, z ∈ u) →
        ∃ M : ℕ, ∀ z ∈ T, ∀ i a b y, z = pair (qb i a b) y → i < M ∧ a < M := by
      intro T hT
      refine Finite.induction_on _ hT ?_ ?_
      · intro _; exact ⟨1, fun _ h => elim h⟩
      · intro z t _ _ ih ht
        rcases ha z (ht z (Set.mem_insert z t)) with ⟨i₀, a₀, b₀, y₀, _, hz⟩
        rcases ih (fun w hw => ht w (mem_insert_of_mem z hw)) with ⟨M, hM⟩
        refine ⟨max M (max (i₀ + 1) (a₀ + 1)), fun w hw i a b y heq => ?_⟩
        rcases Set.mem_insert_iff.1 hw with rfl | hwt
        · rcases zY (pair_inj.1 (hz.symm.trans heq)).1 with ⟨rfl, rfl, _⟩
          exact ⟨by omega, by omega⟩
        · have := hM w hwt i a b y heq; exact ⟨by omega, by omega⟩
    rcases ul {z | z ∈ u} hf (fun _ h => h) with ⟨M, hM⟩
    exact ⟨M, fun i a b y hm => hM _ hm i a b y rfl⟩
  rcases hbd hp with ⟨Mp, hMp⟩; rcases hbd hq with ⟨Mq, hMq⟩
  let M := max Mp Mq
  let B := M + 1
  let π : pN := fun i a => if n ≤ i ∧ i < B then
      if a < B then a + B else if a < 2 * B then a - B else a
    else a
  have q0R : ∀ i a, π i (π i a) = a := by
    intro i a; dsimp only [π]
    by_cases hi : n ≤ i ∧ i < B
    · simp only [hi, and_self, ite_true]
      by_cases h1 : a < B
      · have h2 : ¬ (a + B < B) := by omega
        have h3 : a + B < 2 * B := by omega
        simp [h1, h2, h3]
      · by_cases h2 : a < 2 * B
        · have h3 : a - B < B := by omega
          simp [h1, h2, h3]; omega
        · simp [h1, h2]
    · simp [hi]
  have ua : k8 n π :=
    ⟨⟨fun i => ⟨fun a b h => by rw [← q0R i a, ← q0R i b, h], fun a => ⟨π i a, q0R i a⟩⟩,
      2 * B, fun i a h => by
        dsimp only [π]; split_ifs <;> omega⟩,
      fun i hi a => by dsimp only [π]; split_ifs <;> omega⟩
  have hap := jW ua.1 hp
  have hsv : zv (jA π p ∪ q) := by
    have q3H := (q8.1 hap).2.1; have q3F := (q8.1 hq).2.1
    have uo : ∀ k y₁ y₂, pair k y₁ ∈ jA π p → pair k y₂ ∈ q → y₁ = y₂ := by
      intro k y₁ y₂ h1 h2; rcases (jR hp).1 h1 with ⟨i, a, b, y₁', hm₁, he₁⟩
      rcases pair_inj.1 he₁ with ⟨rfl, rfl⟩
      by_cases hin : i < n
      · have hπeq : π i a = a := ua.2 i hin a
        rw [hπeq] at h2
        have hr1 : pair (qb i a b) y₁ ∈ xt n p := mem_sep.2 ⟨hm₁, j7 i, jS.2 hin, _, y₁, rfl⟩
        have hr2 : pair (qb i a b) y₂ ∈ xt n q := mem_sep.2 ⟨h2, j7 i, jS.2 hin, _, y₂, rfl⟩
        exact uN _ _ _ (mem_union.2 (inl hr1)) (mem_union.2 (inr hr2))
      · have ⟨hip, hap'⟩ := hMp i a b y₁ hm₁
        have ⟨_, haq⟩ := hMq i (π i a) b y₂ h2
        have hiB : n ≤ i ∧ i < B := ⟨by omega, by omega⟩
        have haB : a < B := by omega
        have q4u : π i a = a + B := by simp [π, hiB, haB]
        omega
    intro k y₁ y₂ h1 h2
    rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
    · exact q3H k y₁ y₂ h1 h2
    · exact uo k y₁ y₂ h1 h2
    · exact (uo k y₂ y₁ h2 h1).symm
    · exact q3F k y₁ y₂ h1 h2
  have hr := xF hap hq hsv
  exact ⟨π, ua, jA π p ∪ q, hr, jj.2 ⟨hr, hap, fun _ h => mem_union.2 (inl h)⟩,
    jj.2 ⟨hr, hq, fun _ h => mem_union.2 (inr h)⟩⟩
private def jB (π : pN) : zZ → zZ :=
  (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).fix fun τ ih =>
    let _ : Small.{0} {sp : zZ × zZ // pair sp.1 sp.2 ∈ τ} := by
      have qg : ∀ s : {sp : zZ × zZ // pair sp.1 sp.2 ∈ τ},
          ∃ idx : τ.out.Type, pair s.1.1 s.1.2 = mk (τ.out.Func idx) :=
        fun s => qK s.2
      exact small_of_injective (f := fun s => choose (qg s)) fun x y hxy => by
        have hx := choose_spec (qg x); have hy := choose_spec (qg y)
        dsimp only at hxy; rw [hxy] at hx; rcases pair_inj.1 (hx.trans hy.symm) with ⟨h1, h2⟩
        exact Subtype.ext (Prod.ext h1 h2)
    range fun s : Shrink.{0} {sp : zZ × zZ // pair sp.1 sp.2 ∈ τ} =>
      let e := (equivShrink {sp : zZ × zZ // pair sp.1 sp.2 ∈ τ}).symm s
      pair (ih e.1.1 (jf e.2)) (jA π e.1.2)
private theorem jI {π : pN} {τ z : zZ} :
    z ∈ jB π τ ↔ ∃ σ p, pair σ p ∈ τ ∧ z = pair (jB π σ) (jA π p) := by
  conv_lhs => unfold jB; rw [WellFounded.fix_eq]; rw [mem_range]
  let Sub := {sp : zZ × zZ // pair sp.1 sp.2 ∈ τ}
  let _ : Small.{0} Sub := by
    have qg : ∀ s : Sub, ∃ idx : τ.out.Type,
        pair s.1.1 s.1.2 = mk (τ.out.Func idx) := fun s => qK s.2
    exact small_of_injective (f := fun s => choose (qg s)) fun x y hxy => by
      have hx := choose_spec (qg x); have hy := choose_spec (qg y)
      dsimp only at hxy; rw [hxy] at hx; rcases pair_inj.1 (hx.trans hy.symm) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  constructor
  · rintro ⟨s, rfl⟩
    let e := (equivShrink Sub).symm s
    exact ⟨e.1.1, e.1.2, e.2, rfl⟩
  · rintro ⟨σ, p, hσp, rfl⟩
    refine ⟨equivShrink Sub ⟨(σ, p), hσp⟩, ?_⟩
    change pair (jB π ((equivShrink Sub).symm (equivShrink Sub ⟨(σ, p), hσp⟩)).1.1)
      (jA π ((equivShrink Sub).symm (equivShrink Sub ⟨(σ, p), hσp⟩)).1.2) =
      pair (jB π σ) (jA π p)
    rw [Equiv.symm_apply_apply]
private theorem zd (π₁ π₂ : pN) :
    ∀ τ : zZ, jB π₁ (jB π₂ τ) = jB (fun i a => π₁ i (π₂ i a)) τ := by
  intro τ
  induction τ using (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction
    with
  | h τ ih =>
    refine ZFSet.ext fun z => ?_
    rw [jI, jI]
    constructor
    · rintro ⟨σ', p', h', rfl⟩
      rcases jI.1 h' with ⟨σ, p, hσp, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
      exact ⟨σ, p, hσp, by rw [ih σ (jf hσp), yA]⟩
    · rintro ⟨σ, p, hσp, rfl⟩
      exact ⟨jB π₂ σ, jA π₂ p, jI.2 ⟨σ, p, hσp, rfl⟩,
        by rw [← ih σ (jf hσp), ← yA]⟩
private theorem gl : ∀ {τ : zZ}, (∀ z ∈ τ, ∃ σ p, z = pair σ p) →
    (∀ σ p, pair σ p ∈ τ → jB (fun _ a => a) σ = σ) →
    jB (fun _ a => a) τ = τ := fun h1 h2 => by
  refine ZFSet.ext fun z => jI.trans ?_
  constructor
  · rintro ⟨σ, p, hσp, rfl⟩; rwa [h2 σ p hσp, x4]
  · intro hz; rcases h1 z hz with ⟨σ, p, rfl⟩
    exact ⟨σ, p, hz, by rw [h2 σ p hz, x4]⟩
private theorem kX {π : pN} (hπ : qk π) {τ : zZ} :
    jB (jK π) (jB π τ) = jB (fun _ a => a) τ := by
  rw [zd]
  have : (fun i a => jK π i (π i a)) = (fun _ a => a) := funext fun i => funext fun a => kQ hπ i a
  rw [this]
private theorem z3 (π : pN) :
    ∀ x : zZ, jB π (jg ∅ x) = jg ∅ x := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ zc.symm)
    constructor
    · rintro ⟨σ, p, hp, rfl⟩
      rcases zc.1 hp with ⟨y, hy, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
      exact ⟨y, hy, by rw [ih y hy, qU]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨jg ∅ y, ∅, zc.2 ⟨y, hy, rfl⟩,
        by rw [ih y hy, qU]⟩
private theorem w0 (π : pN) (σ₁ σ₂ : zZ) :
    jB π (xi ∅ σ₁ σ₂) = xi ∅ (jB π σ₁) (jB π σ₂) := by
  refine ZFSet.ext fun z => ?_
  simp only [xi, jI, mem_pair]
  constructor
  · rintro ⟨σ, p, h | h, rfl⟩ <;> rcases pair_inj.1 h with ⟨rfl, rfl⟩
    · exact inl (by rw [qU])
    · exact inr (by rw [qU])
  · rintro (rfl | rfl)
    · exact ⟨σ₁, ∅, inl rfl, by rw [qU]⟩
    · exact ⟨σ₂, ∅, inr rfl, by rw [qU]⟩
private theorem kV (π : pN) (σ₁ σ₂ : zZ) :
    jB π (zg ∅ σ₁ σ₂) = zg ∅ (jB π σ₁) (jB π σ₂) := by
  simp only [zg, w0]
private def kF (n : ℕ) (τ : zZ) : Prop := ∀ π : pN, k8 n π → jB π τ = τ
private theorem x2 {m n : ℕ} (hmn : m ≤ n) {τ : zZ} (h : kF m τ) :
    kF n τ :=
  fun π ⟨hp, hf⟩ => h π ⟨hp, fun i hi => hf i (Nat.lt_of_lt_of_le hi hmn)⟩
private theorem xE {n : ℕ} {τ : zZ} (h : kF n τ) :
    jB (fun _ a => a) τ = τ :=
  h _ ⟨u0, fun _ _ _ => rfl⟩
private theorem f8 {n : ℕ} {τ : zZ} (h : kF n τ)
    {π : pN} (hπ : qk π) :
    jB (jK π) (jB π τ) = τ :=
  (kX hπ).trans (xE h)
private theorem gS {n : ℕ} {τ : zZ} (h : kF n τ)
    {π : pN} (hπ : qk π) : kF n (jB π τ) := by
  intro ρ hρ
  have h1 : jB (jK π) (jB ρ (jB π τ)) = τ := by
    rw [zd, zd]
    have hcj : k8 n (fun i a => jK π i (ρ i (π i a))) := ⟨kp (z4 hπ) (kp hρ.1 hπ),
        fun i hi a => by dsimp only; rw [hρ.2 i hi, kQ hπ]⟩
    exact h _ hcj
  have h2 := congrArg (jB π) h1; rw [zd] at h2
  have hid : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
    funext fun i => funext fun a => qw hπ i a
  rw [hid] at h2
  have h3 : jB (fun _ a => a) (jB ρ (jB π τ)) = jB ρ (jB π τ) := by
    rw [zd]
  rwa [h3] at h2
private def zi (τ : zZ) : Prop := (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji) ∧ (∃ n : ℕ, kF n τ) ∧
  ∀ σ p, pair σ p ∈ τ → zi σ
termination_by τ.rank
decreasing_by exact jf ‹pair σ p ∈ τ›
private theorem ql {τ : zZ} :
    zi τ ↔ (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji) ∧
      (∃ n : ℕ, kF n τ) ∧ ∀ σ p, pair σ p ∈ τ → zi σ := by
  conv_lhs => unfold zi
private theorem wK {π : pN} (hπ : qk π) :
    ∀ {τ : zZ}, zi τ → zi (jB π τ) := by
  intro τ
  induction τ using (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction
    with
  | h τ ih =>
    intro hτ
    rcases ql.1 hτ with ⟨wa, ⟨n, vB⟩, hch⟩
    refine ql.2 ⟨fun z hz => ?_, ⟨n, gS vB hπ⟩, fun σ' p' h' => ?_⟩
    · rcases jI.1 hz with ⟨σ, p, hσp, rfl⟩
      rcases wa _ hσp with ⟨_, _, heq, hpP⟩; exact ⟨_, _, rfl, jW hπ ((pair_inj.1 heq).2 ▸ hpP)⟩
    · rcases jI.1 h' with ⟨σ, p, hσp, heq⟩
      rcases pair_inj.1 heq with ⟨rfl, _⟩; exact ih σ (jf hσp) (hch σ p hσp)
private theorem km :
    (∀ {π : pN}, qk π → ∀ {τ : zZ}, τ ∈ v0 → zi τ → jB π τ ∈ v0) ∧
    jc v0 (fun v : fV 1 => zi (v 0)) ∧
    jc v0 (fun v : fV 3 => v 0 ∈ yl ∧ zi (v 1) ∧ ∀ π, qk π → v 0 = q1 π → v 2 = jB π (v 1)) := by
  have h0 := jo; have hw := jC h0
  let yP : zZ → zZ → zZ → Prop := fun g p p' => p ∈ ji ∧ p' ∈ ji ∧
    (∀ w ∈ p', ∃ i ∈ ZFSet.omega, ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, ∃ y ∈ v0,
      pair (pair i (pair a b)) y ∈ p ∧
      w = pair (pair i (pair (xm g i a) b)) y) ∧
    ∀ i ∈ ZFSet.omega, ∀ a ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ y ∈ v0,
      pair (pair i (pair a b)) y ∈ p →
      pair (pair i (pair (xm g i a) b)) y ∈ p'
  have xw : ∀ {π : pN}, qk π → ∀ {p p' : zZ}, p ∈ ji → (yP (q1 π) p p' ↔ p' = jA π p) := by
    intro π hπ p p' hp
    constructor
    · rintro ⟨_, hp', h1, h2⟩
      refine ZFSet.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
      · rcases h1 w hw with ⟨iz, hiz, az, haz, bz, hbz, y, _, hm, rfl⟩
        rcases jb.1 hiz with ⟨i, rfl⟩; rcases jb.1 haz with ⟨a, rfl⟩
        rcases jb.1 hbz with ⟨b, rfl⟩; rw [zo]; exact (jR hp).2 ⟨i, a, b, y, hm, rfl⟩
      · rcases (jR hp).1 hw with ⟨i, a, b, y, hm, rfl⟩
        have hy0 := (jh h0 (h0.2.1 p (h0.2.1 _ jZ p hp) _ hm)).2
        have := h2 (j7 i) (j2 i) (j7 a) (j2 a)
          (j7 b) (j2 b) y hy0 hm
        rwa [zo] at this
    · rintro rfl
      refine ⟨hp, jW hπ hp, fun w hw => ?_, fun iz hiz az haz bz hbz y _ hm => ?_⟩
      · rcases (jR hp).1 hw with ⟨i, a, b, y, hm, rfl⟩
        have hy0 := (jh h0 (h0.2.1 p (h0.2.1 _ jZ p hp) _ hm)).2
        exact ⟨j7 i, j2 i, j7 a, j2 a, j7 b, j2 b, y, hy0, hm, by rw [zo]; rfl⟩
      · rcases jb.1 hiz with ⟨i, rfl⟩
        rcases jb.1 haz with ⟨a, rfl⟩; rcases jb.1 hbz with ⟨b, rfl⟩; rw [zo]
        exact (jR hp).2 ⟨i, a, b, y, hm, rfl⟩
  have gb : jc v0 (fun v : fV 4 => v 0 ∈ yl ∧ v 3 = xm (v 0) (v 1) (v 2)) := j8 (j1 (jx xd 0) (qJ
      (j1 (jx hw 3) (qe h0 1 2 3 0))
      (j1 (qO h0.1 3 2)
        (q5 (j4 h0 hw (qe h0 1 2 4 0))))))
      fun v _ => and_congr_right fun hg => by
        dsimp only [xm]
        by_cases hex : ∃ b ∈ ZFSet.omega, pair (v 1) (pair (v 2) b) ∈ v 0
        · rw [dif_pos hex]
          rcases choose_spec hex with ⟨hcw, hcg⟩; have hsv := (mem_sep.1 hg).2.2.1
          exact ⟨fun h => h.elim (fun ⟨_, hm⟩ => hsv _ _ _ _ hm hcg)
              (fun ⟨_, hn⟩ => elim (hn hex)),
            fun h => inl ⟨h.symm ▸ hcw, h.symm ▸ hcg⟩⟩
        · rw [dif_neg hex]
          exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => elim (hex ⟨v 3, h1, h2⟩)) (fun h => h.1),
            fun h => inr ⟨h, hex⟩⟩
  have vi : jc v0 (fun v : fV 5 => pair (pair (v 0) (pair (v 1) (v 2))) (v 3) ∈ v 4) :=
    j8 (j6 (j1 (jm h0 1 2 5)
      (j6 (j1 (jm h0 0 5 6) (je h0 6 3 4)))))
      fun v hv => ⟨fun ⟨ab, _, hab, k, _, hk, hm⟩ => by
          change ab = _ at hab; change k = _ at hk; rwa [hk, hab] at hm,
        fun hm => ⟨_, jD h0 (hv 1) (hv 2), rfl, _, jD h0 (hv 0) (jD h0 (hv 1) (hv 2)), rfl, hm⟩⟩
  have q1e : jc v0 (fun v : fV 5 => v 4 = pair (pair (v 0) (pair (v 1) (v 2))) (v 3)) :=
    j8 (j6 (j1 (jm h0 1 2 5)
      (j6 (j1 (jm h0 0 5 6) (jm h0 6 3 4)))))
      fun v hv => ⟨fun ⟨ab, _, hab, k, _, hk, hm⟩ => by
          exact Eq.trans hm (congrArg (fun u => pair u (v 3)) (Eq.trans hk (congrArg (pair (v 0))
            hab))),
        fun hm => ⟨_, jD h0 (hv 1) (hv 2), rfl, _, jD h0 (hv 0) (jD h0 (hv 1) (hv 2)), rfl, hm⟩⟩
  have wX : jc v0 (fun v : fV 3 => v 0 ∈ yl ∧ yP (v 0) (v 1) (v 2)) := j8 (j1 (jx xd 0)
      (j1 (jx jZ 1)
        (j1 (jx jZ 2)
          (j1
            (jr h0 2 (j4 h0 hw (j4 h0 hw
              (j4 h0 hw (j6 (j1
                (j3 ![4, 5, 6, 7, 1] vi)
                (j4 h0 hw (j1
                  (j3 ![0, 4, 5, 8] gb)
                  (j3 ![4, 8, 6, 7, 3] q1e)))))))))
            (j9 h0 hw (j9 h0 hw (j9 h0 hw
              (jG (jp (j3 ![3, 4, 5, 6, 1] vi)
                (j4 h0 hw (j1
                  (j3 ![0, 3, 4, 7] gb)
                  (j3 ![3, 7, 5, 6, 2] vi))))))))))))
      fun v _ => and_congr_right fun hg => and_congr_right fun _ => and_congr_right fun _ => by
        have fo : ∀ {i a}, a ∈ ZFSet.omega → xm (v 0) i a ∈ ZFSet.omega := by
          intro i a ha; dsimp only [xm]
          split_ifs with h
          · exact (choose_spec h).1
          · exact ha
        refine and_congr
          (forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
            exists_congr fun a => and_congr_right fun ha =>
            exists_congr fun _ => and_congr_right fun _ =>
            exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun ⟨_, _, ⟨_, hc⟩, he⟩ => hc ▸ he, fun he => ⟨_, fo ha, ⟨hg, rfl⟩, he⟩⟩)
          (forall₂_congr fun _ _ => forall₂_congr fun a ha => forall₂_congr fun _ _ =>
            forall₂_congr fun _ _ => imp_congr_right fun _ =>
            ⟨fun ⟨_, _, ⟨_, hc⟩, hm⟩ => hc ▸ hm, fun hm => ⟨_, fo ha, ⟨hg, rfl⟩, hm⟩⟩)
  let kB : zZ → Prop := (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).fix fun τ ih =>
      ∀ z, ∀ (hz : z ∈ τ), ∃ σ p, ∃ (h : z = pair σ p), p ∈ ji ∧ ih σ (jf (h ▸ hz))
  have kZ : ∀ τ, kB τ ↔ ∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji ∧ kB σ := fun τ => by
    conv_lhs => dsimp only [kB]; rw [WellFounded.fix_eq]
    exact forall₂_congr fun z _ => exists_congr fun σ => exists_congr fun p =>
      ⟨fun ⟨h, hp, hi⟩ => ⟨h, hp, hi⟩, fun ⟨h, hp, hi⟩ => ⟨h, hp, hi⟩⟩
  have uk : jc v0 (fun u : fV 1 => ∀ z ∈ u 0, ∃ σ ∈ v0, ∃ p ∈ ji, z = pair σ p) :=
    jr h0 0 (j6 (j4 h0 jZ (jm h0 2 3 1)))
  let wg : zZ → zZ → zZ → Prop := fun g α f => g ∈ yl ∧ α.IsOrdinal ∧
    (∀ z ∈ f, ∃ τ ∈ qq v0 α, ∃ w, z = pair τ w) ∧
    (∀ τ ∈ qq v0 α, ∃ w, pair τ w ∈ f ∧ ∀ w', pair τ w' ∈ f → w' = w) ∧
    ∀ τ ∈ qq v0 α, ∀ w, pair τ w ∈ f → ∀ u, u ∈ w ↔ (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji) ∧
        ∃ σ ∈ qq v0 α, ∃ p ∈ ji, pair σ p ∈ τ ∧
          ∃ σ' p', pair σ σ' ∈ f ∧ yP g p p' ∧ u = pair σ' p'
  let zJ : (pN) → zZ → zZ := fun π =>
    (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).fix fun τ ih => open Classical in
      if h : ∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji then
        range fun idx : τ.out.Type =>
          let hs := h _ (qE τ idx)
          let σ := choose hs
          let hsp := choose_spec hs
          let p := choose hsp
          have hlt : σ.rank < τ.rank := jf ((choose_spec hsp).1 ▸ qE τ idx)
          pair (ih σ hlt) (jA π p)
      else ∅
  have xJ : ∀ π τ u, u ∈ zJ π τ ↔ (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji) ∧
      ∃ σ, ∃ p ∈ ji, pair σ p ∈ τ ∧ u = pair (zJ π σ) (jA π p) := by
    intro π τ u
    conv_lhs => dsimp only [zJ]; rw [WellFounded.fix_eq]; dsimp only
    by_cases h : ∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji
    · rw [dif_pos h, mem_range]
      refine ⟨fun ⟨idx, hu⟩ => ⟨h, ?_⟩, fun ⟨_, σ, p, _, hσp, hu⟩ => ?_⟩
      · have hs := h _ (qE τ idx)
        set σ := choose hs
        have hsp := choose_spec hs
        set p := choose hsp
        rcases choose_spec hsp with ⟨heq, hpP⟩; exact ⟨σ, p, hpP, heq ▸ qE τ idx, hu.symm⟩
      · rcases qK hσp with ⟨idx, q4n⟩
        refine ⟨idx, ?_⟩
        have hs := h _ (qE τ idx); have hsp := choose_spec hs
        rcases pair_inj.1 (q4n.trans (choose_spec hsp).1) with ⟨hσ, hp⟩
        exact (congrArg₂ pair (congrArg (zJ π) hσ.symm)
          (congrArg (jA π) hp.symm)).trans hu.symm
    · rw [dif_neg h]
      exact ⟨fun hu => elim (notMem_empty u hu), fun ⟨h', _⟩ => elim (h h')⟩
  have xL : ∀ π {τ}, kB τ → zJ π τ = jB π τ := by
    intro π τ
    induction τ using
      (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
    | h τ ih =>
      intro wa
      have q4b : ∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji := fun z hz =>
        let ⟨σ, p, h1, h2, _⟩ := (kZ τ).1 wa z hz; ⟨σ, p, h1, h2⟩
      refine ZFSet.ext fun u => (xJ π τ u).trans (Iff.trans ?_ jI.symm)
      constructor
      · rintro ⟨_, σ, p, _, hσp, rfl⟩
        rcases (kZ τ).1 wa _ hσp with ⟨_, _, heq, _, hσp'⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        exact ⟨σ, p, hσp, by rw [ih σ (jf hσp) hσp']⟩
      · rintro ⟨σ, p, hσp, rfl⟩
        rcases (kZ τ).1 wa _ hσp with ⟨_, _, heq, hpP, hσp'⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        exact ⟨q4b, σ, p, hpP, hσp, by rw [ih σ (jf hσp) hσp']⟩
  have xn : ∀ {π : pN}, qk π → ∀ {α f}, wg (q1 π) α f →
      ∀ τ ∈ qq v0 α, ∀ w, pair τ w ∈ f → w = zJ π τ := by
    intro π hπ α f hf τ
    induction τ using
      (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
    | h τ ih =>
      intro hτ w hwf
      refine ZFSet.ext fun u => ?_
      rw [hf.2.2.2.2 τ hτ w hwf u, xJ]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨σ, hσV, p, hpP, hσp, σ', p', hσf, hr, rfl⟩
        exact ⟨σ, p, hpP, hσp, by rw [ih σ (jf hσp) hσV σ' hσf, (xw hπ hpP).1 hr]⟩
      · rintro ⟨σ, p, hpP, hσp, rfl⟩
        have hσV : σ ∈ qq v0 α := jw.2
          ⟨lt_trans (jf hσp) (jw.1 hτ).1, (jh h0 (h0.2.1 τ (jw.1 hτ).2 _ hσp)).1⟩
        rcases hf.2.2.2.1 σ hσV with ⟨σ', hσf, _⟩
        exact ⟨σ, hσV, p, hpP, hσp, σ', jA π p, hσf, (xw hπ hpP).2 rfl,
          by rw [ih σ (jf hσp) hσV σ' hσf]⟩
  have gk : jc v0 (fun v : fV 3 => wg (v 0) (v 1) (v 2)) := by
    have g8 := j1
      (jr (k := 4) h0 2 (jX h0 3 (j6 (jm h0 5 6 4))))
      (j1
        (jr h0 3 (j6 (j1 (je h0 4 5 2)
          (jG (jp (je h0 4 6 2) (qO h0.1 6 5))))))
        (jr h0 3 (jG (jp (je h0 4 5 2)
          (jG (z8 (ju h0.1 6 5)
            (j1 (j3 ![4] uk)
              (jX h0 3 (j4 h0 jZ
                (j1 (je h0 7 8 4)
                  (j6 (j4 h0 jZ (j1
                    (je h0 7 9 2)
                    (j1 (j3 ![0, 8, 10] wX)
                      (jm h0 9 10 6)))))))))))))))
    refine j8 (j1 (jx xd 0)
      (j6 (j1 (j3 ![1, 3] (zj h0)) g8))) fun v hv =>
      and_congr_right fun hg => ?_
    have hw0 : ∀ {a b}, pair a b ∈ v 2 → b ∈ v0 := fun hm => (jh h0 (h0.2.1 (v 2) (hv 2) _ hm)).2
    have uQ : ∀ {τ}, τ ∈ v0 → ((∀ z ∈ τ, ∃ σ ∈ v0, ∃ p ∈ ji, z = pair σ p) ↔
          (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji)) := fun {τ} hτ0 =>
      forall₂_congr fun z hz => ⟨fun ⟨σ, _, p, hp, he⟩ => ⟨σ, p, he, hp⟩,
          fun ⟨σ, p, he, hp⟩ => ⟨σ, (jh h0 (h0.2.1 τ hτ0 _ (he ▸ hz))).1, p, hp, he⟩⟩
    constructor
    · rintro ⟨va, _, ⟨ho, hva⟩, h1, h2, h3⟩
      change (v 1).IsOrdinal at ho; change va = qq v0 (v 1) at hva; rw [hva] at h1 h2 h3
      refine ⟨ho, fun z hz => let ⟨τ, hτ, w, _, h⟩ := h1 z hz; ⟨τ, hτ, w, h⟩,
        fun τ hτ => let ⟨w, _, hwf, hu⟩ := h2 τ hτ
          ⟨w, hwf, fun w' hw' => hu w' (hw0 hw') hw'⟩,
        fun τ hτ w hwf u => ?_⟩
      constructor
      · intro huw
        rcases (h3 τ hτ w (hw0 hwf) hwf u (h0.2.1 w (hw0 hwf) u huw)).1 huw
          with ⟨ht, σ, hσ, p, hp, hσp, σ', _, p', _, hσf, ⟨_, hr⟩, hu⟩
        exact ⟨(uQ (jw.1 hτ).2).1 ht, σ, hσ, p, hp, hσp, σ', p', hσf, hr, hu⟩
      · rintro ⟨ht, σ, hσ, p, hp, hσp, σ', p', hσf, hr, rfl⟩
        have q3K := h0.2.1 _ jZ p' hr.2.1
        exact (h3 τ hτ w (hw0 hwf) hwf _ (jD h0 (hw0 hσf) q3K)).2
          ⟨(uQ (jw.1 hτ).2).2 ht, σ, hσ, p, hp, hσp, σ', hw0 hσf, p', hr.2.1, hσf, ⟨hg, hr⟩, rfl⟩
    · rintro ⟨ho, h1, h2, h3⟩
      refine ⟨qq v0 (v 1), xr h0 (hv 1) ho, ⟨ho, rfl⟩,
        fun z hz => by rcases h1 z hz with ⟨τ, hτ, w, rfl⟩; exact ⟨τ, hτ, w, hw0 hz, rfl⟩,
        fun τ hτ => let ⟨w, hwf, hu⟩ := h2 τ hτ; ⟨w, hw0 hwf, hwf, fun w' _ => hu w'⟩,
        fun τ hτ w _ hwf u _ => (h3 τ hτ w hwf u).trans (and_congr
          (uQ (jw.1 hτ).2).symm
          (exists_congr fun _ => and_congr_right fun _ =>
            exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun ⟨σ', p', hσf, hr, hu⟩ => ⟨σ', hw0 hσf, p', hr.2.1, hσf, ⟨hg, hr⟩, hu⟩,
              fun ⟨σ', _, p', _, hσf, ⟨_, hr⟩, hu⟩ => ⟨σ', p', hσf, hr, hu⟩⟩))⟩
  have gu : ∀ {π : pN}, qk π → ∀ α ∈ v0, α.IsOrdinal → ∃ f ∈ v0, wg (q1 π) α f := by
    intro π hπ α; have hgG : q1 π ∈ yl := zU.2 ⟨π, hπ, rfl⟩
    have hg0 : q1 π ∈ v0 := h0.2.1 _ xd _ hgG
    induction α using ZFSet.inductionOn with
    | _ α ih =>
      intro hα x9
      have kf : ∀ τ ∈ qq v0 α, zJ π τ ∈ v0 := by
        intro τ hτ; have hτ0 := (jw.1 hτ).2
        by_cases ht : ∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji
        · have hβ : τ.rank.toZFSet ∈ α := by
            rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hτ).1
          rcases ih _ hβ (h0.2.1 α hα _ hβ) (x9.mem hβ) with ⟨f', g1, hf'⟩
          have hR := j6 (k := 2) (j4 h0 jZ
            (j1 (jm h0 2 3 0)
              (j6 (j4 h0 jZ (j1
                (j5 h0 2 4 g1)
                (j1 (j6 (j1 (jn hg0 6)
                  (j3 ![6, 3, 5] wX)))
                  (jm h0 4 5 1)))))))
          have hσV : ∀ {σ p}, pair σ p ∈ τ → σ ∈ qq v0 τ.rank.toZFSet :=
            fun {σ _} hm => jw.2 ⟨by rw [rank_toZFSet]; exact jf hm,
              (jh h0 (h0.2.1 τ hτ0 _ hm)).1⟩
          rcases jH h0 hτ0 hR (fun z hz u₁ _ u₂ _ h₁ h₂ => by
            rcases h₁ with ⟨σ₁, _, p₁, hp₁, hz₁, σ₁', _, p₁', _, hf₁, ⟨gz₁, _, hg₁, _, hr₁⟩, hu₁⟩
            rcases h₂ with ⟨σ₂, _, p₂, hp₂, hz₂, σ₂', _, p₂', _, hf₂, ⟨gz₂, _, hg₂, _, hr₂⟩, hu₂⟩
            change z = pair σ₁ p₁ at hz₁; change z = pair σ₂ p₂ at hz₂
            rcases pair_inj.1 (hz₁.symm.trans hz₂) with ⟨rfl, rfl⟩
            have hg₁' : gz₁ = q1 π := hg₁; subst hg₁'; have hg₂' : gz₂ = q1 π := hg₂; subst hg₂'
            change u₁ = _ at hu₁; change u₂ = _ at hu₂
            have hp₁e : p₁' = jA π p₁ := (xw hπ hp₁).1 hr₁
            have hp₂e : p₂' = jA π p₁ := (xw hπ hp₁).1 hr₂
            exact (hu₁ : u₁ = pair σ₁' p₁').trans (Eq.trans
              (congrArg₂ pair ((xn hπ hf' σ₁ (hσV (hz₁ ▸ hz)) σ₁' hf₁).trans
                (xn hπ hf' σ₁ (hσV (hz₁ ▸ hz)) σ₂' hf₂).symm) (hp₁e.trans hp₂e.symm))
              (hu₂ : u₂ = pair σ₂' p₂').symm)) with ⟨w, hw0, hw⟩
          have heq : w = zJ π τ := by
            refine ZFSet.ext fun u => (hw u).trans (Iff.trans ?_ (xJ π τ u).symm)
            constructor
            · rintro ⟨z, hz, _, σ, _, p, hp, hz', σ', _, p', _, hσf, ⟨gz, _, hge, _, hr⟩, hu⟩
              change z = pair σ p at hz'; have q15 : gz = q1 π := hge; subst q15
              have hpe : p' = jA π p := (xw hπ hp).1 hr
              exact ⟨ht, σ, p, hp, hz' ▸ hz, (hu : u = pair σ' p').trans
                (congrArg₂ pair (xn hπ hf' σ (hσV (hz' ▸ hz)) σ' hσf) hpe)⟩
            · rintro ⟨_, σ, p, hp, hσp, rfl⟩
              rcases hf'.2.2.2.1 σ (hσV hσp) with ⟨σ', hσf, _⟩
              have hσ'0 := (jh h0 (h0.2.1 f' g1 _ hσf)).2; have hap := jW hπ hp
              have q0S := h0.2.1 _ jZ _ hap; rw [← xn hπ hf' σ (hσV hσp) σ' hσf]
              exact ⟨_, hσp, jD h0 hσ'0 q0S, σ, (jw.1 (hσV hσp)).2, p, hp, rfl,
                σ', hσ'0, jA π p, hap, hσf,
                ⟨q1 π, hg0, rfl, hgG, (xw hπ hp).2 rfl⟩, rfl⟩
          exact heq ▸ hw0
        · have heq : zJ π τ = ∅ := ZFSet.ext fun u => ⟨fun hu => elim (ht ((xJ π τ u).1 hu).1),
              fun hu => elim (notMem_empty u hu)⟩
          rw [heq]; exact jJ h0
      have hVa := xr h0 hα x9
      have hRf := j6 (k := 2) (j1 (jn hg0 2)
        (j4 h0 hα (j6 (j1
          (j3 ![3, 4] (zj h0))
          (j6 (j1 (j3 ![2, 3, 5] gk)
            (j1
              (jG (j9 h0 jZ
                (jp (je h0 6 7 0) (ju h0.1 6 4))))
              (j6 (j1
                (jG (z8 (ju h0.1 7 6)
                  (j1 (j3 ![0] uk)
                    (jX h0 4 (j4 h0 jZ
                      (j1 (je h0 8 9 0)
                        (j6 (j4 h0 jZ (j1
                          (je h0 8 10 5)
                          (j1 (j3 ![2, 9, 11] wX)
                            (jm h0 10 11 7)))))))))))
                (jm h0 0 6 1))))))))))
      have yM : ∀ τ ∈ qq v0 α, ∀ β f' w, wg (q1 π) β f' →
          (∀ σ ∈ v0, ∀ p ∈ ji, pair σ p ∈ τ → σ ∈ qq v0 β) →
          f' ∈ v0 → w ∈ v0 →
          (∀ u ∈ v0, u ∈ w ↔ (∀ z ∈ τ, ∃ σ ∈ v0, ∃ p ∈ ji, z = pair σ p) ∧
            ∃ σ ∈ qq v0 β, ∃ p ∈ ji, pair σ p ∈ τ ∧ ∃ σ' ∈ v0, ∃ p' ∈ ji, pair σ σ' ∈ f' ∧
                (q1 π ∈ yl ∧ yP (q1 π) p p') ∧
                u = pair σ' p') →
          w = zJ π τ := by
        intro τ hτ β f' w hf' k4 g1 hw0 kv; have hτ0 := (jw.1 hτ).2
        refine ZFSet.ext fun u => ?_
        rw [xJ]
        constructor
        · intro huw
          rcases (kv u (h0.2.1 w hw0 u huw)).1 huw
            with ⟨ht, σ, hσV, p, hp, hσp, σ', _, p', _, hσf, ⟨_, hr⟩, hu⟩
          exact ⟨fun z hz => let ⟨s, _, q, hq, he⟩ := ht z hz; ⟨s, q, he, hq⟩,
            σ, p, hp, hσp, hu.trans (by
              rw [xn hπ hf' σ hσV σ' hσf, (xw hπ hp).1 hr])⟩
        · rintro ⟨ht, σ, p, hp, hσp, rfl⟩
          have hσ0 := (jh h0 (h0.2.1 τ hτ0 _ hσp)).1; have hσV := k4 σ hσ0 p hp hσp
          rcases hf'.2.2.2.1 σ hσV with ⟨σ', hσf, _⟩; have hσ'0 := (jh h0 (h0.2.1 f' g1 _ hσf)).2
          have hap := jW hπ hp; have q0S := h0.2.1 _ jZ _ hap; rw [← xn hπ hf' σ hσV σ' hσf]
          exact (kv _ (jD h0 hσ'0 q0S)).2
            ⟨fun z hz => let ⟨s, q, he, hq⟩ := ht z hz
              ⟨s, (jh h0 (h0.2.1 τ hτ0 _ (he ▸ hz))).1, q, hq, he⟩,
              σ, hσV, p, hp, hσp, σ', hσ'0, jA π p, hap, hσf,
              ⟨hgG, (xw hπ hp).2 rfl⟩, rfl⟩
      rcases jH h0 hVa hRf (fun τ hτ z₁ _ z₂ _ h₁ h₂ => by
        rcases h₁ with ⟨_, _, hg₁, β₁, _, vb₁, _, ⟨_, hvb₁⟩, f₁, hf₁0, hf₁, hd₁, w₁, hw₁0, hi₁,
          hz₁⟩
        rcases h₂ with ⟨_, _, hg₂, β₂, _, vb₂, _, ⟨_, hvb₂⟩, f₂, hf₂0, hf₂, hd₂, w₂, hw₂0, hi₂,
          hz₂⟩
        change _ = q1 π at hg₁; change _ = q1 π at hg₂
        change vb₁ = qq v0 β₁ at hvb₁; change vb₂ = qq v0 β₂ at hvb₂
        subst hg₁; subst hg₂; subst hvb₁; subst hvb₂
        change z₁ = pair τ w₁ at hz₁; change z₂ = pair τ w₂ at hz₂
        rw [hz₁, hz₂, yM τ hτ β₁ f₁ w₁ hf₁ hd₁ hf₁0 hw₁0 hi₁,
          yM τ hτ β₂ f₂ w₂ hf₂ hd₂ hf₂0 hw₂0 hi₂]) with ⟨f, hf0, hf⟩
      have hpf : ∀ τ w, pair τ w ∈ f ↔ τ ∈ qq v0 α ∧ w = zJ π τ := by
        intro τ w; rw [hf]
        constructor
        · rintro ⟨τ', hτ', _, _, _, hge, β, _, vb, _, ⟨_, hvb⟩, f', g1, hf', hd, w', q3C, hi, heq⟩
          rcases pair_inj.1 heq with ⟨rfl, rfl⟩; change vb = qq v0 β at hvb; subst hge; subst hvb
          exact ⟨hτ', yM τ hτ' β f' w hf' hd g1 q3C hi⟩
        · rintro ⟨hτ, rfl⟩
          have hτ0 := (jw.1 hτ).2
          have hβ : τ.rank.toZFSet ∈ α := by
            rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]; exact (jw.1 hτ).1
          have hβo := x9.mem hβ; rcases ih _ hβ (h0.2.1 α hα _ hβ) hβo with ⟨f', g1, hf'⟩
          have hw0 := kf τ hτ
          have k4 : ∀ σ ∈ v0, ∀ p ∈ ji, pair σ p ∈ τ →
              σ ∈ qq v0 τ.rank.toZFSet := fun σ hσ _ _ hm =>
            jw.2 ⟨by rw [rank_toZFSet]; exact jf hm, hσ⟩
          refine ⟨τ, hτ, jD h0 hτ0 hw0, q1 π, hg0, rfl, τ.rank.toZFSet, hβ, qq v0 τ.rank.toZFSet,
            xr h0 (h0.2.1 α hα _ hβ) hβo, ⟨hβo, rfl⟩, f', g1, hf', k4,
            zJ π τ, hw0, fun u _ => ?_, rfl⟩
          change u ∈ zJ π τ ↔ (∀ z ∈ τ, ∃ σ ∈ v0, ∃ p ∈ ji, z = pair σ p) ∧
            ∃ σ ∈ qq v0 τ.rank.toZFSet, ∃ p ∈ ji, pair σ p ∈ τ ∧
              ∃ σ' ∈ v0, ∃ p' ∈ ji, pair σ σ' ∈ f' ∧ (q1 π ∈ yl ∧ yP (q1 π) p p') ∧ u = pair σ' p'
          rw [xJ]
          constructor
          · rintro ⟨ht, σ, p, hp, hσp, rfl⟩
            have hσV := k4 σ (jh h0 (h0.2.1 τ hτ0 _ hσp)).1 p hp hσp
            rcases hf'.2.2.2.1 σ hσV with ⟨σ', hσf, _⟩
            have hσ'0 := (jh h0 (h0.2.1 f' g1 _ hσf)).2; rw [← xn hπ hf' σ hσV σ' hσf]
            exact ⟨fun z hz => let ⟨s, q, he, hq⟩ := ht z hz
                ⟨s, (jh h0 (h0.2.1 τ hτ0 _ (he ▸ hz))).1, q, hq, he⟩,
              σ, hσV, p, hp, hσp, σ', hσ'0, jA π p, jW hπ hp,
              hσf, ⟨hgG, (xw hπ hp).2 rfl⟩, rfl⟩
          · rintro ⟨ht, σ, hσV, p, hp, hσp, σ', _, p', _, hσf, ⟨_, hr⟩, hu⟩
            exact ⟨fun z hz => let ⟨s, _, q, hq, he⟩ := ht z hz; ⟨s, q, he, hq⟩,
              σ, p, hp, hσp, hu.trans (by
                rw [xn hπ hf' σ hσV σ' hσf, (xw hπ hp).1 hr])⟩
      refine ⟨f, hf0, hgG, x9, fun z hz => ?_, fun τ hτ => ?_, fun τ hτ w hwf u => ?_⟩
      · rcases (hf z).1 hz with ⟨τ, hτ, _, _, _, _, _, _, _, _, _, _, _, _, _, w, _, _, hz'⟩
        exact ⟨τ, hτ, w, hz'⟩
      · exact ⟨zJ π τ, (hpf τ _).2 ⟨hτ, rfl⟩, fun w' hw' => ((hpf τ w').1 hw').2⟩
      · rcases (hpf τ w).1 hwf with ⟨_, rfl⟩
        rw [xJ]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨σ, p, hp, hσp, rfl⟩
          have hσV : σ ∈ qq v0 α := jw.2
            ⟨lt_trans (jf hσp) (jw.1 hτ).1, (jh h0 (h0.2.1 τ (jw.1 hτ).2 _ hσp)).1⟩
          exact ⟨σ, hσV, p, hp, hσp, zJ π σ, jA π p,
            (hpf σ _).2 ⟨hσV, rfl⟩, (xw hπ hp).2 rfl, rfl⟩
        · rintro ⟨σ, _, p, hp, hσp, σ', p', hσf, hr, hu⟩
          exact ⟨σ, p, hp, hσp, hu.trans (by
            rw [((hpf σ σ').1 hσf).2, (xw hπ hp).1 hr])⟩
  have vG : jc v0 (fun v : fV 3 => v 0 ∈ yl ∧ ∀ π, qk π → v 0 = q1 π → v 2 = zJ π (v 1)) := by
    have h := j1 (jx (k := 3) xd 0)
      (j6 (j6 (j1 (j3 ![0, 3, 4] gk)
        (je h0 1 2 4))))
    refine j8 h fun v hv => and_congr_right fun hg => ?_
    constructor
    · rintro ⟨α, _, f, _, hf, hpf⟩ π hπ hge
      have hf : wg (q1 π) α f := hge ▸ hf; rcases hf.2.2.1 _ hpf with ⟨τ', hτ', _, heq⟩
      have h1e : v 1 = τ' := (pair_inj.1 heq).1; have hτV : v 1 ∈ qq v0 α := h1e.symm ▸ hτ'
      exact xn hπ hf (v 1) hτV (v 2) hpf
    · intro hsp
      rcases zU.1 hg with ⟨π, hπ, hge⟩; rcases x0 h0 (hv 1) with ⟨α, hα0, hαo, hτV⟩
      rcases gu hπ α hα0 hαo with ⟨f, hf0, hf⟩; rcases hf.2.2.2.1 (v 1) hτV with ⟨w, hwf, _⟩
      have heq := (hsp π hπ hge).trans (xn hπ hf (v 1) hτV w hwf).symm; rw [← hge] at hf
      exact ⟨α, hα0, f, hf0, hf, show pair (v 1) (v 2) ∈ f by rw [heq]; exact hwf⟩
  have kx : ∀ {τ}, zi τ → kB τ := by
    intro τ
    induction τ using
      (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
    | h τ ih =>
      intro hτ
      rcases ql.1 hτ with ⟨ht, _, hch⟩
      refine (kZ τ).2 fun z hz => ?_
      rcases ht z hz with ⟨σ, p, rfl, hp⟩; exact ⟨σ, p, rfl, hp, ih σ (jf hz) (hch σ p hz)⟩
  have gN : jc v0 (fun v : fV 1 => ∃ n : ℕ, ∀ π, k8 n π → zJ π (v 0) = v 0) := by
    have h := j4 (k := 1) h0 hw (j9 h0 xd
      (jp
        (jr h0 1 (j9 h0 hw (j9 h0 hw
          (q5 (qe h0 3 4 5 2)))))
        (j3 ![2, 0, 0] vG)))
    refine j8 h fun v _ => ?_
    constructor
    · rintro ⟨k, hk, kM⟩
      rcases jb.1 hk with ⟨n, rfl⟩
      refine ⟨n, fun π hπ => ?_⟩
      have hg : q1 π ∈ vF (j7 n) := wd.2 ⟨π, hπ, rfl⟩; rcases mem_sep.1 hg with ⟨hgG, hgf⟩
      exact ((kM (q1 π) hgG hgf).2 π hπ.1 rfl).symm
    · rintro ⟨n, kM⟩
      refine ⟨j7 n, j2 n, fun g hgG hgf => ⟨hgG, fun π hπ hge => ?_⟩⟩
      have hfx : g ∈ vF (j7 n) := mem_sep.2 ⟨hgG, hgf⟩; rcases wd.1 hfx with ⟨π', hπ', q15⟩
      cases vE (hge.symm.trans q15)
      exact (kM π hπ').symm
  let uY : zZ → zZ → Prop := fun α H => α.IsOrdinal ∧ H ⊆ qq v0 α ∧ ∀ τ ∈ qq v0 α, τ ∈ H ↔
      (∀ z ∈ τ, ∃ σ p, z = pair σ p ∧ p ∈ ji) ∧
      (∃ n : ℕ, ∀ π, k8 n π → zJ π τ = τ) ∧
      ∀ σ p, pair σ p ∈ τ → σ ∈ H
  have kA : ∀ {α H}, uY α H → ∀ τ ∈ qq v0 α, τ ∈ H ↔ zi τ := by
    intro α H hH τ
    induction τ using
      (InvImage.wf (rank : zZ → Ordinal.{0}) wellFounded_lt).induction with
    | h τ ih =>
      intro hτ
      rw [hH.2.2 τ hτ, ql]
      have gJ : (∀ σ p, pair σ p ∈ τ → σ ∈ H) ↔ (∀ σ p, pair σ p ∈ τ → zi σ) :=
        forall_congr' fun σ => forall_congr' fun p => imp_congr_right fun hσp =>
          ih σ (jf hσp) (jw.2
            ⟨lt_trans (jf hσp) (jw.1 hτ).1, (jh h0 (h0.2.1 τ (jw.1 hτ).2 _ hσp)).1⟩)
      refine and_congr_right fun ht => ?_
      constructor
      · rintro ⟨⟨n, hs⟩, hch⟩
        have uV := gJ.1 hch
        have wa : kB τ := (kZ τ).2 fun z hz => by
          rcases ht z hz with ⟨σ, p, rfl, hp⟩; exact ⟨σ, p, rfl, hp, kx (uV σ p hz)⟩
        exact ⟨⟨n, fun π hπ => (xL π wa).symm.trans (hs π hπ)⟩, uV⟩
      · rintro ⟨⟨n, hs⟩, uV⟩
        have wa : kB τ := (kZ τ).2 fun z hz => by
          rcases ht z hz with ⟨σ, p, rfl, hp⟩; exact ⟨σ, p, rfl, hp, kx (uV σ p hz)⟩
        exact ⟨⟨n, fun π hπ => (xL π wa).trans (hs π hπ)⟩, gJ.2 uV⟩
  have uL : jc v0 (fun v : fV 2 => uY (v 0) (v 1)) := by
    have g8 := j1 (jL (k := 3) h0 1 2)
      (jr h0 2 (z8 (ju h0.1 3 1)
        (j1 (j3 ![3] uk)
          (j1 (j3 ![3] gN)
            (jG (jG (jp (je h0 4 5 3)
              (ju h0.1 4 1))))))))
    refine j8 (j6 (j1
      (j3 ![0, 2] (zj h0)) g8)) fun v hv => ?_
    constructor
    · rintro ⟨va, _, ⟨ho, hva⟩, hs, hr⟩
      change (v 0).IsOrdinal at ho; change va = qq v0 (v 0) at hva; subst hva
      refine ⟨ho, hs, fun τ hτ => (hr τ hτ).trans (and_congr ?_ (and_congr_right fun _ => ?_))⟩
      · exact forall₂_congr fun z hz => ⟨fun ⟨σ, _, p, hp, he⟩ => ⟨σ, p, he, hp⟩,
            fun ⟨σ, p, he, hp⟩ => ⟨σ, (jh h0 (h0.2.1 τ (jw.1 hτ).2 _ (he ▸ hz))).1, p, hp, he⟩⟩
      · exact ⟨fun h σ p hm =>
            let ⟨hσ, hp⟩ := jh h0 (h0.2.1 τ (jw.1 hτ).2 _ hm); h σ hσ p hp hm,
          fun h σ _ p _ hm => h σ p hm⟩
    · rintro ⟨ho, hs, hr⟩
      refine ⟨qq v0 (v 0), xr h0 (hv 0) ho, ⟨ho, rfl⟩, hs,
        fun τ hτ => (hr τ hτ).trans (and_congr ?_ (and_congr_right fun _ => ?_))⟩
      · exact forall₂_congr fun z hz => ⟨fun ⟨σ, p, he, hp⟩ =>
              ⟨σ, (jh h0 (h0.2.1 τ (jw.1 hτ).2 _ (he ▸ hz))).1, p, hp, he⟩,
            fun ⟨σ, _, p, hp, he⟩ => ⟨σ, p, he, hp⟩⟩
      · exact ⟨fun h σ _ p _ hm => h σ p hm, fun h σ p hm =>
            let ⟨hσ, hp⟩ := jh h0 (h0.2.1 τ (jw.1 hτ).2 _ hm); h σ hσ p hp hm⟩
  have fh : ∀ α ∈ v0, α.IsOrdinal → ∃ H ∈ v0, uY α H := by
    intro α
    induction α using ZFSet.inductionOn with
    | _ α ih =>
      intro hα x9
      have hVa := xr h0 hα x9
      have kn := j1 (j3 (l := 1) ![0] uk)
        (j1 gN
          (jG (jG (jp (je h0 1 2 0)
            (j4 h0 hα (j6 (j1
              (j3 ![3, 4] uL) (ju h0.1 1 4))))))))
      have hHN := ja h0 hVa kn
      refine ⟨_, hHN, x9, sep_subset, fun τ hτ => ?_⟩
      have hτ0 := (jw.1 hτ).2; rw [mem_sep]
      refine ⟨fun ⟨_, ht, hs, hch⟩ => ⟨fun z hz =>
          let ⟨σ, _, p, hp, he⟩ := ht z hz; ⟨σ, p, he, hp⟩, hs, fun σ p hσp => ?_⟩,
        fun ⟨ht, hs, hch⟩ => ⟨hτ, fun z hz =>
          let ⟨σ, p, he, hp⟩ := ht z hz
          ⟨σ, (jh h0 (h0.2.1 τ hτ0 _ (he ▸ hz))).1, p, hp, he⟩,
          hs, fun σ _ p _ hσp => ?_⟩⟩
      · rcases jh h0 (h0.2.1 τ hτ0 _ hσp) with ⟨hσ0, hp0⟩
        rcases hch σ hσ0 p hp0 hσp with ⟨β, _, H', _, hH', hσH'⟩
        have hσHS := (kA hH' σ (hH'.2.1 hσH')).1 hσH'
        have hσV : σ ∈ qq v0 α := jw.2
          ⟨lt_trans (jf hσp) (jw.1 hτ).1, hσ0⟩
        rcases ql.1 hσHS with ⟨ht', ⟨n, hs'⟩, uV⟩; have hσ0_ := (jw.1 hσV).2; have wa := kx hσHS
        refine mem_sep.2 ⟨hσV, fun z hz => let ⟨s, q, he, hq⟩ := ht' z hz
            ⟨s, (jh h0 (h0.2.1 σ hσ0_ _ (show pair s q ∈ σ from he ▸ hz))).1, q, hq, he⟩,
          ⟨n, fun π hπ => (xL π wa).trans (hs' π hπ)⟩,
          fun s hs0 q _ hsq => ?_⟩
        have hβ : (s.rank + 1).toZFSet ∈ α := by
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]
          exact lt_of_le_of_lt (add_one_le_of_lt (jf hsq)) (jw.1 hσV).1
        rcases ih _ hβ (h0.2.1 α hα _ hβ) (x9.mem hβ) with ⟨Hb, q0G, hHb⟩
        have hsV : s ∈ qq v0 (s.rank + 1).toZFSet := jw.2
          ⟨by rw [rank_toZFSet]; exact lt_add_one_iff.2 le_rfl, hs0⟩
        exact ⟨_, hβ, Hb, q0G, hHb, (kA hHb s hsV).2 (uV s q hsq)⟩
      · have hσH := hch σ p hσp
        have hσHS : zi σ := by
          rcases mem_sep.1 hσH with ⟨hσV_, ht', ⟨n, hs'⟩, uV⟩; have hσ0_ := (jw.1 hσV_).2
          have q0h : ∀ s q, pair s q ∈ σ → zi s := by
            intro s q hsq; rcases jh h0 (h0.2.1 σ hσ0_ _ hsq) with ⟨hs0, hq0⟩
            rcases uV s hs0 q hq0 hsq with ⟨_, _, Hb, _, hHb, q1s⟩
            exact (kA hHb s (hHb.2.1 q1s)).1 q1s
          have q2H : ∀ z ∈ σ, ∃ s q, z = pair s q ∧ q ∈ ji :=
            fun z hz => let ⟨s, _, q, hq, he⟩ := ht' z hz; ⟨s, q, he, hq⟩
          have wa : kB σ := (kZ σ).2 fun z hz => by
            rcases q2H z hz with ⟨s, q, rfl, hq⟩; exact ⟨s, q, rfl, hq, kx (q0h s q hz)⟩
          exact ql.2 ⟨q2H, ⟨n, fun π hπ => (xL π wa).symm.trans (hs' π hπ)⟩, q0h⟩
        have hσ0 := (jh h0 (h0.2.1 τ hτ0 _ hσp)).1
        have hβ : (σ.rank + 1).toZFSet ∈ α := by
          rw [← x9.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff]
          exact lt_of_le_of_lt (add_one_le_of_lt (jf hσp)) (jw.1 hτ).1
        rcases ih _ hβ (h0.2.1 α hα _ hβ) (x9.mem hβ) with ⟨Hb, q0G, hHb⟩
        have hsV : σ ∈ qq v0 (σ.rank + 1).toZFSet := jw.2
          ⟨by rw [rank_toZFSet]; exact lt_add_one_iff.2 le_rfl, hσ0⟩
        exact ⟨_, hβ, Hb, q0G, hHb, (kA hHb σ hsV).2 hσHS⟩
  refine ⟨fun {π} hπ {τ} hτ hHS => ?_, ?_⟩
  · rcases x0 h0 hτ with ⟨α, hα0, hαo, hτV⟩
    rcases gu hπ α hα0 hαo with ⟨f, hf0, hf⟩; rcases hf.2.2.2.1 τ hτV with ⟨w, hwf, _⟩
    have heq := (xn hπ hf τ hτV w hwf).trans (xL π (kx hHS))
    exact heq ▸ (jh h0 (h0.2.1 f hf0 _ hwf)).2
  · have fq : jc v0 (fun v : fV 1 => zi (v 0)) := by
      refine j8 (j6 (k := 1) (j6 (j1
        (j3 ![1, 2] uL) (ju h0.1 0 2)))) fun v hv =>
        ⟨fun ⟨_, _, H, _, hH, hm⟩ => (kA hH (v 0) (hH.2.1 hm)).1 hm, fun hHS => by
            rcases x0 h0 (hv 0) with ⟨α, hα0, hαo, hV⟩; rcases fh α hα0 hαo with ⟨H, hH0, hH⟩
            exact ⟨α, hα0, H, hH0, hH, (kA hH (v 0) hV).2 hHS⟩⟩
    refine ⟨fq, j8 (j1 (j3 ![1] fq) vG)
      fun v _ => ⟨fun ⟨hHS, hg, hc⟩ => ⟨hg, hHS, fun π hπ he =>
          (hc π hπ he).trans (xL π (kx hHS))⟩,
        fun ⟨hg, hHS, hc⟩ => ⟨hHS, hg, fun π hπ he => (hc π hπ he).trans (xL π (kx hHS)).symm⟩⟩⟩
private theorem xS : jc v0 (fun v : fV 1 => zi (v 0)) := km.2.1
private theorem vK : jc v0 (fun v : fV 3 =>
    v 0 ∈ yl ∧ zi (v 1) ∧ ∀ π, qk π → v 0 = q1 π → v 2 = jB π (v 1)) :=
  km.2.2
private theorem wj {π : pN} (hπ : qk π) :
    ∀ {τ₁ τ₂ p : zZ}, q9 ji zX (jA π p) (jB π τ₁) (jB π τ₂) ↔ q9 ji zX p τ₁ τ₂ := by
  have vV : ∀ (o : Ordinal.{0}) {σ : pN}, qk σ → ∀ {τ₁ τ₂ p : zZ},
      max τ₁.rank τ₂.rank = o → q9 ji zX p τ₁ τ₂ →
      q9 ji zX (jA σ p) (jB σ τ₁) (jB σ τ₂) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro σ hσ τ₁ τ₂ p ho h
      rcases qZ.1 h with ⟨h1, h2⟩
      refine qZ.2 ⟨fun σ₁' q₁' h₁' r' hrp' hrq₁' => ?_, fun σ₂' q₂' h₂' r' hrp' hrq₂' => ?_⟩
      · rcases jI.1 h₁' with ⟨σ₁, q₁, h₁, heq⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        have hrp : pair (jA (jK σ) r') p ∈ zX := by
          rw [← jY hσ, jV hσ]; exact hrp'
        have hrq₁ : pair (jA (jK σ) r') q₁ ∈ zX := by
          rw [← jY hσ, jV hσ]; exact hrq₁'
        rcases h1 σ₁ q₁ h₁ _ hrp hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hfs⟩
        refine ⟨jA σ s, jW hσ hsP, ?_, jB σ σ₂, jA σ q₂, jI.2 ⟨σ₂, q₂, h₂, rfl⟩, (jY hσ).2 hsq₂,
          ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) hσ rfl hfs⟩
        have := (jY hσ).2 hsr; rwa [jV hσ] at this
      · rcases jI.1 h₂' with ⟨σ₂, q₂, h₂, heq⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        have hrp : pair (jA (jK σ) r') p ∈ zX := by
          rw [← jY hσ, jV hσ]; exact hrp'
        have hrq₂ : pair (jA (jK σ) r') q₂ ∈ zX := by
          rw [← jY hσ, jV hσ]; exact hrq₂'
        rcases h2 σ₂ q₂ h₂ _ hrp hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hfs⟩
        refine ⟨jA σ s, jW hσ hsP, ?_, jB σ σ₁, jA σ q₁, jI.2 ⟨σ₁, q₁, h₁, rfl⟩, (jY hσ).2 hsq₁,
          ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) hσ rfl hfs⟩
        have := (jY hσ).2 hsr; rwa [jV hσ] at this
  intro τ₁ τ₂ p
  refine ⟨fun h => ?_, vV _ hπ rfl⟩
  have h' := vV _ (z4 hπ) rfl h; rw [kU hπ, kX hπ, kX hπ] at h'
  have hid : ∀ (o : Ordinal.{0}) {a b q : zZ}, max a.rank b.rank = o →
      (q9 ji zX q (jB (fun _ x => x) a) (jB (fun _ x => x) b) ↔ q9 ji zX q a b) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro a b q ho
      rw [qZ, qZ]
      refine and_congr ⟨fun h1 σ₁ q₁ h₁ r hrq hrq₁ => ?_, fun h1 σ₁' q₁' h₁' r hrq hrq₁ => ?_⟩
        ⟨fun h2 σ₂ q₂ h₂ r hrq hrq₂ => ?_, fun h2 σ₂' q₂' h₂' r hrq hrq₂ => ?_⟩
      · rw [← x4 q₁] at hrq₁
        rcases h1 _ _ (jI.2 ⟨σ₁, q₁, h₁, rfl⟩) r hrq hrq₁
          with ⟨s, hsP, hsr, σ₂', q₂', h₂', hsq₂, hfs⟩
        rcases jI.1 h₂' with ⟨σ₂, q₂, h₂, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        rw [x4] at hsq₂
        exact ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, (ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) rfl).1 hfs⟩
      · rcases jI.1 h₁' with ⟨σ₁, q₁, h₁, heq⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; rw [x4] at hrq₁
        rcases h1 σ₁ q₁ h₁ r hrq hrq₁ with ⟨s, hsP, hsr, σ₂, q₂, h₂, hsq₂, hfs⟩
        exact ⟨s, hsP, hsr, _, _, jI.2 ⟨σ₂, q₂, h₂, rfl⟩,
          by rwa [x4],
          (ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) rfl).2 hfs⟩
      · rw [← x4 q₂] at hrq₂
        rcases h2 _ _ (jI.2 ⟨σ₂, q₂, h₂, rfl⟩) r hrq hrq₂
          with ⟨s, hsP, hsr, σ₁', q₁', h₁', hsq₁, hfs⟩
        rcases jI.1 h₁' with ⟨σ₁, q₁, h₁, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        rw [x4] at hsq₁
        exact ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, (ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) rfl).1 hfs⟩
      · rcases jI.1 h₂' with ⟨σ₂, q₂, h₂, heq⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; rw [x4] at hrq₂
        rcases h2 σ₂ q₂ h₂ r hrq hrq₂ with ⟨s, hsP, hsr, σ₁, q₁, h₁, hsq₁, hfs⟩
        exact ⟨s, hsP, hsr, _, _, jI.2 ⟨σ₁, q₁, h₁, rfl⟩,
          by rwa [x4],
          (ih (max σ₁.rank σ₂.rank)
            (ho ▸ za (jf h₁) (jf h₂)) rfl).2 hfs⟩
  exact (hid _ rfl).1 h'
private theorem w4 {π : pN} (hπ : qk π) {p τ₁ τ₂ : zZ} :
    zD ji zX (jA π p) (jB π τ₁) (jB π τ₂) ↔
    zD ji zX p τ₁ τ₂ := by
  constructor
  · intro h q hqp
    rcases h (jA π q) ((jY hπ).2 hqp)
      with ⟨s', q1p, q3S, σ₂', q₂', h₂', hs'q₂, fb⟩
    rcases jI.1 h₂' with ⟨σ₂, q₂, h₂, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
    refine ⟨jA (jK π) s', jW (z4 hπ) q1p, ?_, σ₂, q₂, h₂, ?_, ?_⟩
    · rw [← jY hπ, jV hπ]; exact q3S
    · rw [← jY hπ, jV hπ]; exact hs'q₂
    · rw [← wj hπ, jV hπ]; exact fb
  · intro h q' q14
    have hqp : pair (jA (jK π) q') p ∈ zX := by
      rw [← jY hπ, jV hπ]; exact q14
    rcases h _ hqp with ⟨s, hsP, hsq, σ₂, q₂, h₂, hsq₂, hfs⟩
    refine ⟨jA π s, jW hπ hsP, ?_, jB π σ₂, jA π q₂, jI.2 ⟨σ₂, q₂, h₂, rfl⟩,
      (jY hπ).2 hsq₂, (wj hπ).2 hfs⟩
    have := (jY hπ).2 hsq; rwa [jV hπ] at this
private theorem k7 {π : pN} (hπ : qk π)
    {τ : zZ} (hτ0 : τ ∈ v0) (hτ : zi τ) : jB π τ ∈ v0 :=
  km.1 hπ hτ0 hτ
private theorem xD {π : pN} (hπ : qk π)
 :
    ∀ (φ : Formula) {p : zZ} {ρ : eZ}, jv v0 zi ji zX φ (jA π p) (jB π ∘ ρ) ↔ jv v0 zi ji zX φ p ρ
  | .eq _ _, _, _ => wj hπ
  | .mem _ _, _, _ => w4 hπ
  | .falsum, _, _ => Iff.rfl
  | .imp φ ψ, p, ρ => by
    have vV : ∀ {σ : pN}, qk σ → ∀ {p₀ : zZ} {ρ₀ : eZ},
        (∀ {p₁}, jv v0 zi ji zX φ (jA σ p₁) (jB σ ∘ ρ₀) ↔ jv v0 zi ji zX φ p₁ ρ₀) →
        (∀ {p₁}, jv v0 zi ji zX ψ (jA σ p₁) (jB σ ∘ ρ₀) ↔ jv v0 zi ji zX ψ p₁ ρ₀) →
        jv v0 zi ji zX (.imp φ ψ) p₀ ρ₀ →
        jv v0 zi ji zX (.imp φ ψ) (jA σ p₀) (jB σ ∘ ρ₀) := by
      intro σ hσ p₀ ρ₀ ihφ ihψ h q' q3G q14 gV r' q3b
      have hqp : pair (jA (jK σ) q') p₀ ∈ zX := by
        rw [← jY hσ, jV hσ]; exact q14
      have hfq : jv v0 zi ji zX φ (jA (jK σ) q') ρ₀ := by
        rw [← ihφ, jV hσ]; exact gV
      have hrq : pair (jA (jK σ) r') (jA (jK σ) q') ∈ zX := (jY (z4 hσ)).2 q3b
      rcases h _ (jW (z4 hσ) q3G) hqp hfq _ hrq
        with ⟨s, hsP, hsr, hfs⟩
      refine ⟨jA σ s, jW hσ hsP, ?_, ihψ.2 hfs⟩
      have := (jY hσ).2 hsr; rwa [jV hσ] at this
    refine ⟨fun h => ?_, vV hπ (xD hπ φ) (xD hπ ψ)⟩
    intro q hqP hqp hfq r hrq
    rcases h (jA π q) (jW hπ hqP) ((jY hπ).2 hqp)
      ((xD hπ φ).2 hfq) (jA π r) ((jY hπ).2 hrq)
      with ⟨s', q1p, q4r, fb⟩
    refine ⟨jA (jK π) s', jW (z4 hπ) q1p, ?_, ?_⟩
    · rw [← jY hπ, jV hπ]; exact q4r
    · have kv := @xD π hπ ψ (jA (jK π) s') ρ
      rw [jV hπ] at kv; exact kv.1 fb
  | .all x φ, p, ρ => by
    dsimp only [jv]
    have uJ : ∀ σ, updateEnv (jB π ∘ ρ) x (jB π σ) =
        jB π ∘ updateEnv ρ x σ := fun σ => funext fun n => by
      by_cases h : n = x <;> simp [updateEnv, h]
    constructor
    · intro h σ hσ0 hσ
      have := h (jB π σ) (k7 hπ hσ0 hσ) (wK hπ hσ); rwa [uJ σ, xD hπ φ] at this
    · intro h σ' hσ'0 hσ'
      let σ := jB (jK π) σ'
      have hσ0 : σ ∈ v0 := k7 (z4 hπ) hσ'0 hσ'; have hσ : zi σ := wK (z4 hπ) hσ'
      have heq : jB π σ = σ' := by
        rcases (ql.1 hσ').2.1 with ⟨n, hs⟩; dsimp only [σ]; rw [zd]
        have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
          funext fun i => funext fun a => qw hπ i a
        rw [this]; exact xE hs
      rw [← heq, uJ σ, xD hπ φ]; exact h σ hσ0 hσ
private theorem wT
    (n : ℕ) (φ : Formula) {p : zZ} (hp : p ∈ ji)
    {ρ : eZ} (vB : ∀ v ≤ φ.maxVar, kF n (ρ v))
    (hf : jv v0 zi ji zX φ p ρ) :
    jv v0 zi ji zX φ (xt n p) ρ := by
  have hrP : xt n p ∈ ji := jN.2 ⟨n, xI n hp⟩
  refine xu qc φ hrP fun q hqr => ?_
  rcases jj.1 hqr with ⟨hqP, _, qt⟩
  have uN : zv (xt n p ∪ xt n q) := by
    have gd : xt n p ⊆ xt n q := fun z hz => mem_sep.2 ⟨qt hz, (mem_sep.1 hz).2⟩
    have heq : xt n p ∪ xt n q = xt n q :=
      ZFSet.ext fun z => mem_union.trans ⟨fun h => h.elim (fun h => gd h) id, inr⟩
    rw [heq]; exact (qC.1 (xI n hqP)).2.1
  rcases vN n hp hqP uN with ⟨π, hπ, r, hr, hrp, hrq⟩
  have hf' : jv v0 zi ji zX φ (jA π p) ρ := (zh φ fun v hv => vB v hv π hπ).1 ((xD hπ.1 φ).2 hf)
  exact ⟨r, hr, hrq, zs qc φ hrp hf'⟩
private theorem z7 : ∀ x : zZ, kF 0 (jg ∅ x) ∧ zi (jg ∅ x) :=
  fun x => ZFSet.inductionOn x fun y ih => by
    have vB : kF 0 (jg ∅ y) := fun π _ => z3 π y
    refine ⟨vB, ql.2 ⟨fun z hz => ?_, ⟨0, vB⟩, fun σ p hσp => ?_⟩⟩
    · rcases zc.1 hz with ⟨w, _, rfl⟩
      exact ⟨_, ∅, rfl, qc.one_mem⟩
    · rcases zc.1 hσp with ⟨w, hw, heq⟩
      exact (pair_inj.1 heq).1 ▸ (ih w hw).2
private theorem kH {σ₁ σ₂ : zZ} (h₁ : zi σ₁) (h₂ : zi σ₂) :
    zi (xi ∅ σ₁ σ₂) := by
  rcases (ql.1 h₁).2.1 with ⟨n₁, hs₁⟩; rcases (ql.1 h₂).2.1 with ⟨n₂, hs₂⟩
  refine ql.2 ⟨fun z hz => ?_, ⟨max n₁ n₂, fun π hπ => ?_⟩, fun σ p hσp => ?_⟩
  · rcases mem_pair.1 hz with rfl | rfl <;> exact ⟨_, ∅, rfl, qc.one_mem⟩
  · rw [w0, x2 (le_max_left n₁ n₂) hs₁ π hπ, x2 (le_max_right n₁ n₂) hs₂ π hπ]
  · rcases mem_pair.1 hσp with h | h <;>
    [exact (pair_inj.1 h).1 ▸ h₁; exact (pair_inj.1 h).1 ▸ h₂]
private theorem vr {σ₁ σ₂ : zZ} (h₁ : zi σ₁) (h₂ : zi σ₂) :
    zi (zg ∅ σ₁ σ₂) :=
  kH (kH h₁ h₁) (kH h₁ h₂)
private theorem uw {τ : zZ} (hτ : zi τ) :
    zi (ky ji zX τ) := by
  rcases ql.1 hτ with ⟨_, ⟨n, hs⟩, hch⟩
  refine ql.2 ⟨fun z hz => ?_, ⟨n, fun π hπ => ?_⟩, fun ρ r hρr => ?_⟩
  · rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨ρ, _, r, hrP, rfl⟩
    exact ⟨ρ, r, rfl, hrP⟩
  · have qg : ∀ {ρ r}, pair ρ r ∈ ky ji zX τ ↔ ∃ σ q, pair σ q ∈ τ ∧ ∃ p, pair ρ p ∈ σ ∧
          pair r q ∈ zX ∧ pair r p ∈ zX := by
      intro ρ r; simp only [ky, mem_sep, pair_mem_prod]
      constructor
      · rintro ⟨_, ρ', r', heq, σ, q, hσq, p, hρp, hrq, hrp⟩
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨σ, q, hσq, p, hρp, hrq, hrp⟩
      · rintro ⟨σ, q, hσq, p, hρp, hrq, hrp⟩
        exact ⟨⟨qY.2 ⟨p, mem_sUnion.2 ⟨σ, qY.2 ⟨q, hσq⟩, hρp⟩⟩,
          qc.left_mem hrq⟩, ρ, r, rfl, σ, q, hσq, p, hρp, hrq, hrp⟩
    refine ZFSet.ext fun z => jI.trans ?_
    constructor
    · rintro ⟨ρ, r, hρr, rfl⟩
      rcases qg.1 hρr with ⟨σ, q, hσq, p, hρp, hrq, hrp⟩
      have hσq' : pair (jB π σ) (jA π q) ∈ τ := hs π hπ ▸ jI.2 ⟨σ, q, hσq, rfl⟩
      exact qg.2 ⟨jB π σ, jA π q, hσq', jA π p, jI.2 ⟨ρ, p, hρp, rfl⟩,
        (jY hπ.1).2 hrq, (jY hπ.1).2 hrp⟩
    · intro hz
      rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨ρ', _, r', _, rfl⟩
      rcases qg.1 hz with ⟨σ', q', hσ'q', p', hρ'p', hr'q', hr'p'⟩; have hπi := yY hπ
      have hσq : pair (jB (jK π) σ') (jA (jK π) q') ∈ τ := hs _ hπi ▸ jI.2 ⟨σ', q', hσ'q', rfl⟩
      have hρp : pair (jB (jK π) ρ') (jA (jK π) p') ∈
          jB (jK π) σ' := jI.2 ⟨ρ', p', hρ'p', rfl⟩
      have hρHS := (ql.1 (hch _ _ hσ'q')).2.2 ρ' p' hρ'p'; rcases (ql.1 hρHS).2.1 with ⟨m, hρs⟩
      have hρeq : jB π (jB (jK π) ρ') = ρ' := by
        rw [zd]
        have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
          funext fun i => funext fun a => qw hπ.1 i a
        rw [this]; exact xE hρs
      refine ⟨jB (jK π) ρ', jA (jK π) r', qg.2 ⟨_, _, hσq, _, hρp, (jY hπi.1).2 hr'q',
          (jY hπi.1).2 hr'p'⟩, by rw [hρeq, jV hπ.1]⟩
  · rcases (mem_sep.1 hρr).2 with ⟨ρ', r', heq, σ, q, hσq, p, hρp, _, _⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact (ql.1 (hch σ q hσq)).2.2 ρ p hρp
private theorem gs (m : ℕ) {ρ : eZ} (hC : ∀ n, zi (ρ n)) :
    ∃ N : ℕ, ∀ v ≤ m, kF N (ρ v) := by
  induction m with
  | zero =>
    rcases (ql.1 (hC 0)).2.1 with ⟨n, hs⟩
    exact ⟨n, fun v hv => by cases Nat.le_zero.1 hv; exact hs⟩
  | succ m ih =>
    rcases ih with ⟨N₁, hN₁⟩
    rcases (ql.1 (hC (m + 1))).2.1 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun v hv => ?_⟩
    rcases lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hv) with hlt | rfl
    · exact x2 (le_max_left _ _) (hN₁ v (Nat.le_of_lt_succ hlt))
    · exact x2 (le_max_right _ _) hN₂
private theorem uZ (φ : Formula) (x : ℕ) (ρ : eZ)
    (hρC : ∀ n, zi (ρ n)) (τ : zZ) (hτ : zi τ) :
    zi (yd v0 zi ji zX φ x ρ τ) := by
  rcases ql.1 hτ with ⟨_, ⟨n₀, hsτ⟩, hch⟩; rcases gs φ.maxVar hρC with ⟨n₁, hsρ⟩
  let N := max n₀ n₁
  have hsτ' := x2 (le_max_left n₀ n₁) hsτ
  have qg : ∀ {σ r}, pair σ r ∈ yd v0 zi ji zX φ x ρ τ ↔
      r ∈ ji ∧ ∃ q, pair σ q ∈ τ ∧ pair r q ∈ zX ∧ jv v0 zi ji zX φ r (updateEnv ρ x σ) := by
    intro σ r; simp only [yd, mem_sep, pair_mem_prod]
    exact ⟨fun ⟨⟨_, hrP⟩, _, _, heq, q, hq⟩ => by
        rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact ⟨hrP, q, hq⟩,
      fun ⟨hrP, q, hσq, q1X⟩ => ⟨⟨qY.2 ⟨q, hσq⟩, hrP⟩, σ, r, rfl, q, hσq, q1X⟩⟩
  have fr : ∀ {π : pN}, k8 N π → ∀ {σ r}, jv v0 zi ji zX φ (jA π r) (updateEnv ρ x (jB π σ)) ↔
      jv v0 zi ji zX φ r (updateEnv ρ x σ) := by
    intro π hπ σ r
    refine (zh φ fun v hv => ?_).trans (xD hπ.1 φ)
    by_cases hvx : v = x
    · simp [updateEnv, hvx]
    · simp only [updateEnv, hvx, ite_false, Function.comp_apply]
      exact (x2 (le_max_right n₀ n₁) (hsρ v hv) π hπ).symm
  refine ql.2 ⟨fun z hz => ?_, ⟨N, fun π hπ => ?_⟩, fun σ r hσr => ?_⟩
  · rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨σ, _, r, hrP, rfl⟩
    exact ⟨σ, r, rfl, hrP⟩
  · refine ZFSet.ext fun z => jI.trans ?_
    constructor
    · rintro ⟨σ, r, hσr, rfl⟩
      rcases qg.1 hσr with ⟨hrP, q, hσq, hrq, hfr⟩
      exact qg.2 ⟨jW hπ.1 hrP, jA π q, hsτ' π hπ ▸ jI.2 ⟨σ, q, hσq, rfl⟩,
        (jY hπ.1).2 hrq, (fr hπ).2 hfr⟩
    · intro hz
      rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨σ', _, r', _, rfl⟩
      rcases qg.1 hz with ⟨q0z, q', hσ'q', hr'q', hfr'⟩; have hπi := yY hπ
      rcases (ql.1 (hch σ' q' hσ'q')).2.1 with ⟨m, hσs⟩
      have hσeq : jB π (jB (jK π) σ') = σ' := by
        rw [zd]
        have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
          funext fun i => funext fun a => qw hπ.1 i a
        rw [this]; exact xE hσs
      refine ⟨jB (jK π) σ', jA (jK π) r', qg.2 ⟨jW hπi.1 q0z, jA (jK π) q',
          hsτ' _ hπi ▸ jI.2 ⟨σ', q', hσ'q', rfl⟩,
          (jY hπi.1).2 hr'q', ?_⟩,
        by rw [hσeq, jV hπ.1]⟩
      rw [← fr hπ, jV hπ.1, hσeq]; exact hfr'
  · rcases qg.1 hσr with ⟨_, q, hσq, _, _⟩
    exact hch σ q hσq
private theorem gy :
    ∃ G : sZ, (∅ : zZ) ∈ G ∧ qs v0 ji zX ∅ G :=
  kh vI qc qc.one_mem
private def flG : sZ := choose gy
private theorem q6 : qs v0 ji zX ∅ flG := (choose_spec gy).2
private def flM : sZ := kL v0 zi flG
private theorem w2 : flM.Countable := vs vI zi flG
private theorem jT : IsTransitiveZFModel flM := by
  have h0 := jo; have he0 := jJ h0
  refine xY h0 xS qc q6
    (fun hτ hp => (ql.1 hτ).2.2 _ _ hp)
    (fun x _ => (z7 x).2)
    (fun _ _ h₁ h₂ => kH h₁ h₂)
    (fun _ hτ => uw hτ)
    (fun φ x ρ _ hρC τ _ hτ => uZ φ x ρ hρC τ hτ)
    (fun τ hτ0 hτ => ⟨fun ν _ hν => ?_, ?_⟩)
    (fun B hB0 => ?_)
  · rcases ql.1 hτ with ⟨_, ⟨n₁, hsτ⟩, hch⟩
    rcases (ql.1 hν).2.1 with ⟨n₂, hsν⟩
    let N := max n₁ n₂
    have hsτ' := x2 (le_max_left n₁ n₂) hsτ; have hsν' := x2 (le_max_right n₁ n₂) hsν
    set μ := ((xb τ).prod ji).sep fun z => ∃ σ r, z = pair σ r ∧ zD ji zX r σ ν
    have qg : ∀ {σ r}, pair σ r ∈ μ ↔ σ ∈ xb τ ∧ r ∈ ji ∧ zD ji zX r σ ν := by
      intro σ r; simp only [μ, mem_sep, pair_mem_prod]
      exact ⟨fun ⟨⟨h1, h2⟩, _, _, he, h3⟩ => by
          rcases pair_inj.1 he with ⟨rfl, rfl⟩; exact ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, σ, r, rfl, h3⟩⟩
    refine ql.2 ⟨fun z hz => ?_, ⟨N, fun π hπ => ?_⟩, fun σ r hσr => ?_⟩
    · rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨σ, _, r, hr, rfl⟩
      exact ⟨σ, r, rfl, hr⟩
    · refine ZFSet.ext fun z => jI.trans ?_
      constructor
      · rintro ⟨σ, r, hσr, rfl⟩
        rcases qg.1 hσr with ⟨hσd, hrP, hfr⟩; rcases qY.1 hσd with ⟨q, hσq⟩
        refine qg.2 ⟨qY.2 ⟨jA π q, hsτ' π hπ ▸ jI.2 ⟨σ, q, hσq, rfl⟩⟩, jW hπ.1 hrP, ?_⟩
        rw [← hsν' π hπ, w4 hπ.1]; exact hfr
      · intro hz
        rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨σ', _, r', _, rfl⟩
        rcases qg.1 hz with ⟨hσ'd, q0z, hfr'⟩; rcases qY.1 hσ'd with ⟨q', hσ'q'⟩
        have hπi := yY hπ; rcases (ql.1 (hch σ' q' hσ'q')).2.1 with ⟨_, hσs⟩
        have hσeq : jB π (jB (jK π) σ') = σ' := by
          rw [zd]
          have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
            funext fun i => funext fun a => qw hπ.1 i a
          rw [this]; exact xE hσs
        refine ⟨jB (jK π) σ', jA (jK π) r',
          qg.2 ⟨qY.2 ⟨_, hsτ' _ hπi ▸ jI.2 ⟨σ', q', hσ'q', rfl⟩⟩, jW hπi.1 q0z, ?_⟩,
          by rw [hσeq, jV hπ.1]⟩
        rw [← w4 hπ.1, hσeq, jV hπ.1, hsν' π hπ]; exact hfr'
    · rcases qY.1 (qg.1 hσr).1 with ⟨q, hσq⟩; exact hch σ q hσq
  · rcases ql.1 hτ with ⟨_, ⟨n, hsτ⟩, _⟩
    have hP0 := z9 h0 (q2 h0 (xg h0 hτ0) jZ); have hS0 := ja h0 hP0 xS
    rcases yQ h0 hS0 he0 with ⟨π₀, hπ₀0, hπ₀⟩
    refine ⟨π₀, hπ₀0, ql.2 ⟨fun z hz => ?_, ⟨n, fun π hπ => ?_⟩, fun μ p hμp => ?_⟩,
      fun μ hμ hμC => (hπ₀ _).2 ⟨μ, mem_sep.2 ⟨hμ, hμC⟩, rfl⟩⟩
    · rcases (hπ₀ z).1 hz with ⟨μ, _, rfl⟩; exact ⟨μ, ∅, rfl, qc.one_mem⟩
    · have gF : ∀ {ρ : pN}, k8 n ρ → ∀ {μ}, μ ∈ xc v0 ((xb τ).prod ji) → zi μ →
          jB ρ μ ∈ xc v0 ((xb τ).prod ji) ∧ zi (jB ρ μ) := by
        intro ρ hρ μ hμ hμC
        refine ⟨jq.2 ⟨fun w hw => ?_, k7 hρ.1 (jq.1 hμ).2 hμC⟩, wK hρ.1 hμC⟩
        rcases jI.1 hw with ⟨σ, r, hσr, rfl⟩
        rcases pair_mem_prod.1 ((jq.1 hμ).1 hσr) with ⟨hσd, hrP⟩; rcases qY.1 hσd with ⟨q, hσq⟩
        exact pair_mem_prod.2
          ⟨qY.2 ⟨jA ρ q, hsτ ρ hρ ▸ jI.2 ⟨σ, q, hσq, rfl⟩⟩, jW hρ.1 hrP⟩
      refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ (hπ₀ z).symm)
      constructor
      · rintro ⟨μ, p, hμp, rfl⟩
        rcases (hπ₀ _).1 hμp with ⟨μ', hμ'S, heq⟩; rcases pair_inj.1 heq with ⟨rfl, rfl⟩
        rcases mem_sep.1 hμ'S with ⟨hμP, hμC⟩; rcases gF hπ hμP hμC with ⟨h1, h2⟩
        exact ⟨jB π μ, mem_sep.2 ⟨h1, h2⟩, by rw [qU]⟩
      · rintro ⟨μ', hμ'S, rfl⟩
        rcases mem_sep.1 hμ'S with ⟨hμ'P, hμ'C⟩; rcases gF (yY hπ) hμ'P hμ'C with ⟨h1, h2⟩
        rcases (ql.1 hμ'C).2.1 with ⟨_, hμs⟩
        have hμeq : jB π (jB (jK π) μ') = μ' := by
          rw [zd]
          have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
            funext fun i => funext fun a => qw hπ.1 i a
          rw [this]; exact xE hμs
        exact ⟨_, ∅, (hπ₀ _).2 ⟨_, mem_sep.2 ⟨h1, h2⟩, rfl⟩,
          by rw [hμeq, qU]⟩
    · rcases (hπ₀ _).1 hμp with ⟨μ', hμ'S, heq⟩
      exact (pair_inj.1 heq).1 ▸ (mem_sep.1 hμ'S).2
  · have hBS := ja h0 hB0 xS
    have k4 := q2 h0 xd hBS
    have hR : jc v0 (fun v : fV 2 => ∃ g ∈ v0, ∃ η ∈ v0, v 0 = pair g η ∧
          (g ∈ yl ∧ zi η ∧ ∀ π, qk π → g = q1 π → v 1 = jB π η)) :=
      j6 (j6 (j1 (jm h0 2 3 0)
        (j3 ![2, 3, 1] vK)))
    rcases jH h0 k4 hR (by
      rintro _ _ _ _ _ _ ⟨g₁, _, η₁, _, he₁, hg₁, _, hc₁⟩ ⟨g₂, _, η₂, _, he₂, _, _, hc₂⟩
      rcases pair_inj.1 ((by simpa using he₁ : _ = pair g₁ η₁).symm.trans (by simpa using he₂))
        with ⟨rfl, rfl⟩
      rcases zU.1 hg₁ with ⟨π, hπ, rfl⟩
      exact (hc₁ π hπ rfl).trans (hc₂ π hπ rfl).symm) with ⟨S, hS0, hS⟩
    have uD : ∀ w, w ∈ S ↔ ∃ π, qk π ∧ ∃ η ∈ B, zi η ∧ w = jB π η := by
      intro w; rw [hS]; constructor
      · rintro ⟨x, hx, _, g, _, η, _, rfl, hg, hηC, hc⟩
        rcases pair_mem_prod.1 hx with ⟨_, hηBS⟩; rcases zU.1 hg with ⟨π, hπ, rfl⟩
        exact ⟨π, hπ, η, (mem_sep.1 hηBS).1, hηC, hc π hπ rfl⟩
      · rintro ⟨π, hπ, η, hηB, hηC, rfl⟩
        have hg0 := h0.2.1 yl xd _ (zU.2 ⟨π, hπ, rfl⟩); have hη0 := h0.2.1 B hB0 η hηB
        refine ⟨pair (q1 π) η, pair_mem_prod.2 ⟨zU.2 ⟨π, hπ, rfl⟩, mem_sep.2 ⟨hηB, hηC⟩⟩,
          k7 hπ hη0 hηC, q1 π, hg0, η, hη0, rfl,
          zU.2 ⟨π, hπ, rfl⟩, hηC, fun π' _ he => ?_⟩
        cases vE he; rfl
    have fD : ∀ {π}, qk π → ∀ {w}, w ∈ S → jB π w ∈ S := by
      intro π hπ w hw; rcases (uD w).1 hw with ⟨ρ, hρ, η, hηB, hηC, rfl⟩; rw [zd]
      exact (uD _).2 ⟨_, kp hπ hρ, η, hηB, hηC, rfl⟩
    rcases jH h0 hS0
      (j6 (j1 (jn (k := 3) (jJ h0) (last 2)) (jm h0 0 2 1)))
      (fun w _ z₁ _ z₂ _ ⟨e₁, _, h1, hp1⟩ ⟨e₂, _, h2, hp2⟩ =>
        Eq.trans (hp1 : z₁ = pair w e₁) (Eq.trans (congrArg (pair w)
          (Eq.trans (h1 : e₁ = ∅) (Eq.symm (h2 : e₂ = ∅)))) (Eq.symm (hp2 : z₂ = pair w e₂))))
      with ⟨π₀, hπ₀0, hπ₀⟩
    have hπ₀_iff : ∀ z, z ∈ π₀ ↔ ∃ w ∈ S, z = pair w ∅ := fun z =>
      (hπ₀ z).trans ⟨fun ⟨w, hw, _, _, _, he, hp⟩ => ⟨w, hw, Eq.trans hp (congrArg (pair w) he)⟩,
        fun ⟨w, hw, hz⟩ => ⟨w, hw, hz ▸ jD h0 (h0.2.1 S hS0 w hw) (jJ h0), ∅, jJ h0, rfl, hz⟩⟩
    refine ⟨π₀, hπ₀0, ql.2 ⟨fun z hz => ?_, ⟨0, fun π hπ => ?_⟩, fun η p hηp => ?_⟩,
      fun η hηB hηC => (hπ₀_iff _).2 ⟨η, (ql.1 hηC).2.1.elim fun _ hηs =>
        (uD η).2 ⟨fun _ a => a, u0, η, hηB, hηC, (xE hηs).symm⟩, rfl⟩⟩
    · rcases (hπ₀_iff z).1 hz with ⟨w, _, rfl⟩; exact ⟨w, ∅, rfl, qc.one_mem⟩
    · refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ (hπ₀_iff z).symm)
      constructor
      · rintro ⟨w, p, hwp, rfl⟩
        rcases (hπ₀_iff _).1 hwp with ⟨w', q4h, heq⟩
        rcases pair_inj.1 heq with ⟨hw1, rfl⟩; subst hw1
        exact ⟨jB π w, fD hπ.1 q4h, by rw [qU]⟩
      · rintro ⟨w, hwS, rfl⟩
        have hπi := z4 hπ.1
        have hwC : zi w := by
          rcases (uD w).1 hwS with ⟨ρ, hρ, η, _, hηC, rfl⟩; exact wK hρ hηC
        rcases (ql.1 hwC).2.1 with ⟨_, hws⟩
        have q3D : jB π (jB (jK π) w) = w := by
          rw [zd]
          have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
            funext fun i => funext fun a => qw hπ.1 i a
          rw [this]; exact xE hws
        exact ⟨_, ∅, (hπ₀_iff _).2 ⟨_, fD hπi hwS, rfl⟩, by rw [q3D, qU]⟩
    · rcases (hπ₀_iff _).1 hηp with ⟨w, hwS, heq⟩
      rcases pair_inj.1 heq with ⟨rfl, _⟩; rcases (uD η).1 hwS with ⟨ρ, hρ, η₀, _, hη₀C, rfl⟩
      exact wK hρ hη₀C
private def xh (n : ℕ) : zZ := range fun p : ℕ × (qz n).out.Type =>
    let y := mk ((qz n).out.Func p.2)
    pair (zg ∅ (jg ∅ (j7 p.1)) (jg ∅ y))
      {pair (qb n 0 p.1) y}
private theorem zI {n : ℕ} {z : zZ} :
    z ∈ xh n ↔ ∃ (b : ℕ), ∃ y ∈ qz n, z = pair (zg ∅ (jg ∅ (j7 b)) (jg ∅ y))
        {pair (qb n 0 b) y} := by
  simp only [xh, mem_range]
  constructor
  · rintro ⟨⟨b, idx⟩, rfl⟩
    exact ⟨b, _, qE (qz n) idx, rfl⟩
  · rintro ⟨b, y, hy, rfl⟩
    rcases qK hy with ⟨idx, hi⟩
    exact ⟨(b, idx), by rw [← hi]⟩
private theorem qL {n a b : ℕ} {y : zZ} (hy : y ∈ qz n) :
    ({pair (qb n a b) y} : zZ) ∈ flP (n + 1) :=
  qC.2 ⟨(finite_singleton _).subset (fun _ hw => mem_singleton.1 hw),
    fun _ _ _ h1 h2 => (pair_inj.1
      ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm)).2,
    fun _ hw => ⟨n, Nat.lt_succ_self n, a, b, y, hy, mem_singleton.1 hw⟩⟩
private theorem wm (n : ℕ) :
    xh n ∈ v0 ∧ zi (xh n) := by
  have h0 := jo; have he0 := jJ h0; have hw := jC h0; have hL := z5 n; have wh := (qi h0 he0).1
  have hpn : jc v0 (fun u : fV 3 => u 2 = zg ∅ (u 0) (u 1)) := by
    have hup : jc v0 (fun w : fV 3 => w 2 = xi ∅ (w 0) (w 1)) := j8 (j6 (j1 (qp h0 0 3 he0)
        (j6 (j1 (qp h0 1 4 he0) (xX h0 3 4 2)))))
        fun w hw => ⟨fun ⟨a, _, ha, b, _, hb, hr⟩ => by
            change a = _ at ha; change b = _ at hb; change w 2 = _ at hr; rw [hr, ha, hb]; rfl,
          fun hr => ⟨_, jD h0 (hw 0) he0, rfl, _, jD h0 (hw 1) he0, rfl, hr⟩⟩
    exact j8 (j6 (j1 (j3 ![0, 0, 3] hup)
      (j6 (j1 (j3 ![0, 1, 4] hup)
        (j3 ![3, 4, 2] hup))))) fun u hu =>
      ⟨fun ⟨a, _, ha, b, _, hb, hr⟩ => by
          change a = _ at ha; change b = _ at hb; change u 2 = _ at hr; rw [hr, ha, hb]; rfl,
        fun hr => ⟨_, xe h0 he0 (hu 0) (hu 0), rfl, _, xe h0 he0 (hu 0) (hu 1), rfl, hr⟩⟩
  have hR := j4 (k := 2) h0 hw (j4 h0 hL (j1
    (jm h0 2 3 0)
    (j6 (j1 (j3 ![2, 4] wh)
      (j6 (j1 (j3 ![3, 5] wh)
        (j6 (j1 (j3 ![4, 5, 6] hpn)
          (j6 (j1 (jn he0 7)
            (j6 (j1 (jm h0 7 2 8)
              (j6 (j1 (jn (jQ h0 n) 9)
                (j6 (j1 (jm h0 9 8 10)
                  (j6 (j1 (jm h0 10 3 11)
                    (j6 (j1 (xX h0 11 11 12)
                      (jm h0 6 12 1)))))))))))))))))))))
  rcases jH h0 (q2 h0 hw hL) hR (fun _ _ z₁ _ z₂ _ h₁ h₂ => by
    rcases h₁ with ⟨b₁, _, y₁, _, hp₁, cb₁, _, hcb₁, cy₁, _, hcy₁, pr₁, _, hpr₁,
      z0₁, _, hz0₁, ab₁, _, hab₁, zn₁, _, hzn₁, k₁, _, hk₁, e₁, _, he₁, s₁, _, hs₁, hz₁⟩
    rcases h₂ with ⟨b₂, _, y₂, _, hp₂, cb₂, _, hcb₂, cy₂, _, hcy₂, pr₂, _, hpr₂,
      z0₂, _, hz0₂, ab₂, _, hab₂, zn₂, _, hzn₂, k₂, _, hk₂, e₂, _, he₂, s₂, _, hs₂, hz₂⟩
    rcases pair_inj.1 (hp₁.symm.trans hp₂) with ⟨rfl, rfl⟩
    have h1 : z₁ = pair (zg ∅ (jg ∅ b₁) (jg ∅ y₁))
        {pair (pair (j7 n) (pair ∅ b₁)) y₁} := by
      exact Eq.trans hz₁ (congrArg₂ pair (Eq.trans hpr₁ (congrArg₂ (zg ∅) hcb₁ hcy₁)) (Eq.trans
        hs₁ ((pair_eq_singleton _).trans (congrArg (fun u : zZ => ({u} : zZ)) (Eq.trans he₁
        (congrArg (fun u => pair u y₁) (Eq.trans hk₁ (congrArg₂ pair hzn₁ (Eq.trans hab₁ (congrArg
        (fun u => pair u b₁) hz0₁))))))))))
    have h2 : z₂ = pair (zg ∅ (jg ∅ b₁) (jg ∅ y₁))
        {pair (pair (j7 n) (pair ∅ b₁)) y₁} := by
      exact Eq.trans hz₂ (congrArg₂ pair (Eq.trans hpr₂ (congrArg₂ (zg ∅) hcb₂ hcy₂)) (Eq.trans
        hs₂ ((pair_eq_singleton _).trans (congrArg (fun u : zZ => ({u} : zZ)) (Eq.trans he₂
        (congrArg (fun u => pair u y₁) (Eq.trans hk₂ (congrArg₂ pair hzn₂ (Eq.trans hab₂ (congrArg
        (fun u => pair u b₁) hz0₂))))))))))
    exact h1.trans h2.symm) with ⟨g, hg0, hg⟩
  have heq : g = xh n := by
    refine ZFSet.ext fun z => (hg z).trans (Iff.trans ?_ zI.symm)
    constructor
    · rintro ⟨_, _, _, bz, hbw, y, hy, _, cb, _, hcb, cy, _, hcy, pr, _, hpr,
        z0, _, hz0, ab, _, hab, zn, _, hzn, k, _, hk, e, _, he, s, _, hs, hz⟩
      rcases jb.1 hbw with ⟨b, rfl⟩
      refine ⟨b, y, hy, ?_⟩
      exact Eq.trans hz (congrArg₂ pair (Eq.trans hpr (congrArg₂ (zg ∅) hcb hcy)) (Eq.trans hs
        ((pair_eq_singleton _).trans (congrArg (fun u : zZ => ({u} : zZ)) (Eq.trans he (congrArg
        (fun u => pair u y) (Eq.trans hk (congrArg₂ pair hzn (Eq.trans hab (congrArg (fun u =>
        pair u (j7 b)) hz0))))))))))
    · rintro ⟨b, y, hy, rfl⟩
      have hb0 := jQ h0 b; have hy0 := h0.2.1 _ hL y hy
      have q1F := jy h0 he0 hb0; have q2P := jy h0 he0 hy0; have q1K := vw h0 he0 q1F q2P
      have hs0 := h0.2.1 _ (qh (n + 1)) _ (qL (a := 0) (b := b) hy); have uG := jD h0 he0 hb0
      have hk0 := jD h0 (jQ h0 n) uG; have q0U := jD h0 hk0 hy0
      exact ⟨_, pair_mem_prod.2 ⟨j2 b, hy⟩, jD h0 q1K hs0,
        j7 b, j2 b, y, hy, rfl, _, q1F, rfl, _, q2P, rfl, _, q1K, rfl,
        ∅, he0, rfl, _, uG, rfl, _, jQ h0 n, rfl, _, hk0, rfl, _, q0U, rfl,
        _, hs0, (pair_eq_singleton _).symm, rfl⟩
  refine ⟨heq ▸ hg0, ql.2 ⟨fun z hz => ?_, ⟨n + 1, fun π hπ => ?_⟩, fun σ p hσp => ?_⟩⟩
  · rcases zI.1 hz with ⟨b, y, hy, rfl⟩
    exact ⟨_, _, rfl, jN.2 ⟨n + 1, qL hy⟩⟩
  · refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ zI.symm)
    have ua : ∀ b (y : zZ), y ∈ qz n → jB π (zg ∅ (jg ∅ (j7 b)) (jg ∅ y)) =
          zg ∅ (jg ∅ (j7 b)) (jg ∅ y) ∧
        jA π {pair (qb n 0 b) y} = {pair (qb n 0 b) y} :=
      fun b y hy => ⟨by rw [kV, z3, z3], wY hπ (qL hy)⟩
    constructor
    · rintro ⟨σ, p, hσp, rfl⟩
      rcases zI.1 hσp with ⟨b, y, hy, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      exact ⟨b, y, hy, by rw [(ua b y hy).1, (ua b y hy).2]⟩
    · rintro ⟨b, y, hy, rfl⟩
      exact ⟨_, _, zI.2 ⟨b, y, hy, rfl⟩,
        by rw [(ua b y hy).1, (ua b y hy).2]⟩
  · rcases zI.1 hσp with ⟨b, y, _, he⟩
    exact (pair_inj.1 he).1 ▸ vr (z7 (j7 b)).2 (z7 y).2
private theorem w1 (n : ℕ) :
    (∀ b : ℕ, ∃ y ∈ qz n, {pair (qb n 0 b) y} ∈ flG) ∧
    (∀ y ∈ qz n, ∃ b : ℕ, {pair (qb n 0 b) y} ∈ flG) := by
  have h0 := jo; have hL := z5 n
  have q1z : ∀ b : ℕ, qb n 0 b ∈ v0 := fun b => jD h0 (jQ h0 n) (jD h0 (jJ h0) (jQ h0 b))
  constructor
  · intro b
    have hk0 := q1z b
    have yI := j4 (k := 1) h0 hL
      (j6 (j1 (jn hk0 2) (je h0 2 1 0)))
    have hDN := ja h0 jZ yI
    rcases q6.gen _ hDN ⟨sep_subset, fun p hp => by
      by_cases hex : ∃ y ∈ qz n, pair (qb n 0 b) y ∈ p
      · rcases hex with ⟨y, hy, hpy⟩
        exact ⟨p, mem_sep.2 ⟨hp, y, hy, qb n 0 b, hk0, rfl, hpy⟩, qc.le_refl p hp⟩
      · have hy0 : (∅ : zZ) ∈ qz n := jq.2 ⟨fun _ h => elim (notMem_empty _ h), jJ h0⟩
        have hs : ({pair (qb n 0 b) ∅} : zZ) ∈ ji := jN.2 ⟨n + 1, qL hy0⟩
        have hsv : zv (p ∪ {pair (qb n 0 b) ∅}) := by
          have q26 := (q8.1 hp).2.1; have q2w := (q8.1 hp).2.2
          have hno : ∀ y', pair (qb n 0 b) y' ∉ p := fun y' hm => by
            rcases q2w _ hm with ⟨i, a, b', y'', hy'', he⟩; rcases pair_inj.1 he with ⟨hk, rfl⟩
            rcases zY hk with ⟨rfl, rfl, rfl⟩; exact hex ⟨y', hy'', hm⟩
          intro k y₁ y₂ h1 h2
          rcases mem_union.1 h1 with h1 | h1 <;>
          rcases mem_union.1 h2 with h2 | h2
          · exact q26 k y₁ y₂ h1 h2
          · rcases pair_inj.1 (mem_singleton.1 h2) with ⟨rfl, rfl⟩
            exact elim (hno y₁ h1)
          · rcases pair_inj.1 (mem_singleton.1 h1) with ⟨rfl, rfl⟩
            exact elim (hno y₂ h2)
          · rw [(pair_inj.1 (mem_singleton.1 h1)).2, (pair_inj.1 (mem_singleton.1 h2)).2]
        have hq := xF hp hs hsv
        exact ⟨_, mem_sep.2 ⟨hq, ∅, hy0, qb n 0 b, hk0, rfl,
          mem_union.2 (inr (mem_singleton.2 rfl))⟩,
          jj.2 ⟨hq, hp, fun _ h => mem_union.2 (inl h)⟩⟩⟩
      with ⟨q, hqG, hqD⟩
    rcases (mem_sep.1 hqD).2 with ⟨y, hy, _, _, hke, hqy⟩
    change _ = qb n 0 b at hke; rw [hke] at hqy
    have hsP : ({pair (qb n 0 b) y} : zZ) ∈ ji := jN.2 ⟨n + 1, qL hy⟩
    exact ⟨y, hy, q6.up hqG (jj.2
      ⟨q6.sub q hqG, hsP, fun _ h => (mem_singleton.1 h) ▸ hqy⟩)⟩
  · intro y hy
    have hy0 := h0.2.1 _ hL y hy
    have yI := j4 (k := 1) h0 (jC h0)
      (j6 (j1 (jn (jJ h0) 2)
        (j6 (j1 (jm h0 2 1 3)
          (j6 (j1 (jn (jQ h0 n) 4)
            (j6 (j1 (jm h0 4 3 5)
              (j6 (j1 (jn hy0 6)
                (je h0 5 6 0)))))))))))
    have hDN := ja h0 jZ yI
    rcases q6.gen _ hDN ⟨sep_subset, fun p hp => by
      rcases q8.1 hp with ⟨hfp, gX, hap⟩
      have q17 : ∃ b : ℕ, ∀ y', pair (qb n 0 b) y' ∉ p := by
        have hbd : ∀ (T : sZ), T.Finite →
            ∃ B : ℕ, ∀ z ∈ T, ∀ b y', z = pair (qb n 0 b) y' → b < B := by
          intro T hT
          refine Finite.induction_on _ hT ?_ ?_
          · exact ⟨0, fun _ h => elim h⟩
          · intro z t _ _ ⟨B, hB⟩
            by_cases hz : ∃ b y', z = pair (qb n 0 b) y'
            · rcases hz with ⟨b₀, _, hz₀⟩
              refine ⟨max B (b₀ + 1), fun w hw b y' he => ?_⟩
              rcases Set.mem_insert_iff.1 hw with rfl | hwt
              · cases (zY (pair_inj.1 (hz₀.symm.trans he)).1).2.2; omega
              · have := hB w hwt b y' he; omega
            · refine ⟨B, fun w hw b y' he => ?_⟩
              rcases Set.mem_insert_iff.1 hw with rfl | hwt
              · exact elim (hz ⟨b, y', he⟩)
              · exact hB w hwt b y' he
        rcases hbd {z | z ∈ p} hfp with ⟨B, hB⟩
        exact ⟨B, fun y' hm => lt_irrefl B (hB _ hm B y' rfl)⟩
      rcases q17 with ⟨b, hno⟩; have hs : ({pair (qb n 0 b) y} : zZ) ∈ ji := jN.2 ⟨n + 1, qL hy⟩
      have hsv : zv (p ∪ {pair (qb n 0 b) y}) := by
        intro k y₁ y₂ h1 h2
        rcases mem_union.1 h1 with h1 | h1 <;>
        rcases mem_union.1 h2 with h2 | h2
        · exact gX k y₁ y₂ h1 h2
        · rcases pair_inj.1 (mem_singleton.1 h2) with ⟨hk, _⟩
          exact elim (hno y₁ (hk ▸ h1))
        · rcases pair_inj.1 (mem_singleton.1 h1) with ⟨hk, _⟩
          exact elim (hno y₂ (hk ▸ h2))
        · rw [(pair_inj.1 (mem_singleton.1 h1)).2, (pair_inj.1 (mem_singleton.1 h2)).2]
      have hq := xF hp hs hsv; have uG := jD h0 (jJ h0) (jQ h0 b); have hk0 := jD h0 (jQ h0 n) uG
      exact ⟨_, mem_sep.2 ⟨hq, j7 b, j2 b, ∅, jJ h0, rfl,
        _, uG, rfl, _, jQ h0 n, rfl, _, hk0, rfl, y, hy0, rfl,
        mem_union.2 (inr (mem_singleton.2 rfl))⟩,
        jj.2 ⟨hq, hp, fun _ h => mem_union.2 (inl h)⟩⟩⟩
      with ⟨q, hqG, hqD⟩
    rcases (mem_sep.1 hqD).2
      with ⟨bz, hbw, z0, _, hz0, ab, _, hab, zn, _, hzn, k, _, hk, y', _, hy', hqy⟩
    rcases jb.1 hbw with ⟨b, rfl⟩
    have hke : k = qb n 0 b :=
      Eq.trans hk (congrArg₂ pair hzn (Eq.trans hab (congrArg (fun u => pair u (j7 b)) hz0)))
    have q45 : pair (qb n 0 b) y ∈ q := by
      rw [← hke, ← show y' = y from hy']; exact hqy
    have hqy := q45; have hsP : ({pair (qb n 0 b) y} : zZ) ∈ ji := jN.2 ⟨n + 1, qL hy⟩
    exact ⟨b, q6.up hqG (jj.2
      ⟨q6.sub q hqG, hsP, fun _ h => (mem_singleton.1 h) ▸ hqy⟩)⟩
private theorem yz (n : ℕ) :
    jl flG (xh n) ∈ flM ∧
    IsFunc ZFSet.omega (qz n) (jl flG (xh n)) ∧
    ∀ y ∈ qz n, ∃ b ∈ ZFSet.omega, pair b y ∈ jl flG (xh n) := by
  rcases wm n with ⟨h0n, hhs⟩; rcases w1 n with ⟨fg, uq⟩
  have qg : ∀ z, z ∈ jl flG (xh n) ↔ ∃ (b : ℕ), ∃ y ∈ qz n, {pair (qb n 0 b) y} ∈ flG ∧
        z = pair (j7 b) y := by
    intro z; rw [jE]
    constructor
    · rintro ⟨σ, p, hpG, hσp, rfl⟩
      rcases zI.1 hσp with ⟨b, y, hy, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      rw [ka q6.one_in, js q6.one_in, js q6.one_in]; exact ⟨b, y, hy, hpG, rfl⟩
    · rintro ⟨b, y, hy, hpG, rfl⟩
      refine ⟨_, _, hpG, zI.2 ⟨b, y, hy, rfl⟩, ?_⟩
      rw [ka q6.one_in, js q6.one_in, js q6.one_in]
  have hun : ∀ b y₁ y₂, ({pair (qb n 0 b) y₁} : zZ) ∈ flG →
      ({pair (qb n 0 b) y₂} : zZ) ∈ flG → y₁ = y₂ := by
    intro b y₁ y₂ h1 h2; rcases q6.dir h1 h2 with ⟨r, hrG, hr1, hr2⟩
    have hsv := (q8.1 (q6.sub r hrG)).2.1
    exact hsv _ _ _ ((jj.1 hr1).2.2 (mem_singleton.2 rfl))
      ((jj.1 hr2).2.2 (mem_singleton.2 rfl))
  refine ⟨⟨_, h0n, hhs, rfl⟩, ⟨fun z hz => ?_, fun bz hbz => ?_⟩, fun y hy => ?_⟩
  · rcases (qg z).1 hz with ⟨b, y, hy, _, rfl⟩
    exact pair_mem_prod.2 ⟨j2 b, hy⟩
  · rcases jb.1 hbz with ⟨b, rfl⟩
    rcases fg b with ⟨y, hy, hpG⟩
    refine ⟨y, (qg _).2 ⟨b, y, hy, hpG, rfl⟩, fun y' hy' => ?_⟩
    rcases (qg _).1 hy' with ⟨b', y'', _, fG, he⟩; rcases pair_inj.1 he with ⟨hb, rfl⟩
    cases jF.1 hb; exact hun b y' y fG hpG
  · rcases uq y hy with ⟨b, hpG⟩
    exact ⟨j7 b, j2 b, (qg _).2 ⟨b, y, hy, hpG, rfl⟩⟩
private theorem gr : ¬ Models flM acAxiom := by
  intro hac; have hM := jT; have h0 := jo
  have vg : v0 ⊆ flM := fun x hx => ⟨jg ∅ x, jy h0 (jJ h0) hx, (z7 x).2, js q6.one_in x⟩
  have hw0 := jC h0; have hwM := jC hM
  have q1r : ∃ s ∈ v0, ∀ z, z ∈ s ↔ ∃ n : ℕ, z = pair (j7 n) (qz n) := by
    have hR := j6 (k := 2) (j1 (j5 h0 0 2 y5)
      (j6 (j1
        (jG (z8 (ju h0.1 4 3)
          (jr h0 4 (j4 h0 hw0 (jX h0 2 (jm h0 6 7 5))))))
        (jm h0 0 3 1))))
    have wx : ∀ n L, L ∈ v0 →
        (∀ y ∈ v0, y ∈ L ↔ ∀ t ∈ y, ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, t = pair m p) →
        L = qz n := fun n L hL0 hi => ZFSet.ext fun y => by
      rw [qz, jq]
      exact ⟨fun hy => ⟨fun t ht => by
          rcases (hi y (h0.2.1 L hL0 y hy)).1 hy t ht with ⟨m, hm, p, hp, rfl⟩
          exact pair_mem_prod.2 ⟨hm, hp⟩, h0.2.1 L hL0 y hy⟩,
        fun ⟨hs, hy0⟩ => (hi y hy0).2 fun t ht => mem_prod.1 (hs ht)⟩
    rcases jH h0 hw0 hR (fun k hk z₁ _ z₂ _ h₁ h₂ => by
      rcases jb.1 hk with ⟨n, rfl⟩; rcases h₁ with ⟨P₁, _, hP₁, L₁, hL₁0, hi₁, hz₁⟩
      rcases h₂ with ⟨P₂, _, hP₂, L₂, hL₂0, hi₂, hz₂⟩
      cases zF.1 hP₁; cases zF.1 hP₂
      have hz₁' : z₁ = pair (j7 n) L₁ := hz₁; have hz₂' : z₂ = pair (j7 n) L₂ := hz₂
      exact Eq.trans hz₁' (Eq.trans (congrArg (pair (j7 n)) ((wx n L₁ hL₁0 hi₁).trans (wx n L₂
        hL₂0 hi₂).symm)) hz₂'.symm)) with ⟨s, hs0, hs⟩
    refine ⟨s, hs0, fun z => (hs z).trans ?_⟩
    constructor
    · rintro ⟨k, hk, _, P, _, hP, L, hL0, hi, hz⟩
      rcases jb.1 hk with ⟨n, rfl⟩
      cases zF.1 hP
      exact ⟨n, hz.trans (congrArg (pair (j7 n)) (wx n L hL0 hi))⟩
    · rintro ⟨n, rfl⟩
      exact ⟨j7 n, j2 n, jD h0 (jQ h0 n) (z5 n), flP n, qh n, zF.2 rfl, qz n, z5 n,
        fun y _ => ⟨fun hy t ht => mem_prod.1 ((jq.1 hy).1 ht), fun hi => jq.2 ⟨fun t ht => by
            rcases hi t ht with ⟨m, hm, p, hp, hte⟩
            rw [show t = pair m p from hte]; exact pair_mem_prod.2 ⟨hm, hp⟩,
            by assumption⟩⟩, rfl⟩
  rcases q1r with ⟨lseq, q1l, q0g⟩; have q0J := vg q1l
  let g4 : eZ := fun n => (({j7 n} : zZ).prod (xc flM (ZFSet.omega.prod (qz n)))).sep fun z =>
      ∃ f, z = pair (j7 n) f ∧ IsFunc ZFSet.omega (qz n) f ∧
        ∀ y ∈ qz n, ∃ b ∈ ZFSet.omega, pair b y ∈ f
  have uM : ∀ n, g4 n ∈ flM := fun n => by
    have hLM := vg (z5 n)
    have k4 := q2 hM (q0 hM (jQ hM n))
      (z9 hM (q2 hM hwM hLM))
    have kn := j6 (k := 1) (j1
      (j6 (j1 (jn (jQ hM n) 2) (jm hM 2 1 0)))
      (j1
        (j6 (j1 (jn hwM 2)
          (j6 (j1 (jn hLM 3) (y8 hM 2 3 1)))))
        (j9 hM hLM (j4 hM hwM (je hM 3 2 1)))))
    have hs := ja hM k4 kn
    convert hs using 1; refine ZFSet.ext fun z => ?_
    simp only [g4, mem_sep]
    refine and_congr_right fun hz => ?_
    constructor
    · rintro ⟨f, rfl, hf, hsu⟩
      have hfM := (jq.1 (pair_mem_prod.1 hz).2).2
      exact ⟨f, hfM, ⟨_, jQ hM n, rfl, rfl⟩, ⟨_, hwM, rfl, _, hLM, rfl, hf⟩, hsu⟩
    · rintro ⟨f, _, ⟨kz, _, hk, hz'⟩, ⟨wz, _, hw', Lz, _, hL', hf⟩, hsu⟩
      have hf' : IsFunc wz Lz f := hf
      rw [show wz = ZFSet.omega from hw', show Lz = qz n from hL'] at hf'
      exact ⟨f, Eq.trans (hz' : _ = pair kz f) (congrArg (fun u => pair u f) hk), hf', hsu⟩
  have kY : ∀ {n z}, z ∈ g4 n ↔ ∃ f ∈ flM, z = pair (j7 n) f ∧ IsFunc ZFSet.omega (qz n) f ∧
      ∀ y ∈ qz n, ∃ b ∈ ZFSet.omega, pair b y ∈ f := by
    intro n z; dsimp only [g4]; rw [mem_sep]
    exact ⟨fun ⟨hz, f, he, hf, hs⟩ => ⟨f, (jq.1 (pair_mem_prod.1 (he ▸ hz)).2).2, he, hf, hs⟩,
      fun ⟨f, hfM, he, hf, hs⟩ => ⟨he ▸ pair_mem_prod.2
        ⟨mem_singleton.2 rfl, jq.2 ⟨hf.1, hfM⟩⟩, f, he, hf, hs⟩⟩
  have hF : ∃ F ∈ flM, ∀ X, X ∈ F ↔ ∃ n : ℕ, X = g4 n := by
    have hR := j6 (k := 2) (j1 (j5 hM 0 2 q0J)
      (jG (z8 (ju hM.1 3 1)
        (j6 (j1 (jm hM 0 4 3)
          (j1
            (j6 (j1 (jn hwM 5) (y8 hM 5 2 4)))
            (jr hM 2 (j4 hM hwM (je hM 6 5 4)))))))))
    have hlp : ∀ n L, pair (j7 n) L ∈ lseq → L = qz n := fun n L hm => by
      rcases (q0g _).1 hm with ⟨m, he⟩
      rcases pair_inj.1 he with ⟨hk, hL⟩; cases jF.1 hk.symm; exact hL
    have q0V : ∀ n X, X ∈ flM → (∀ z ∈ flM, z ∈ X ↔ ∃ f ∈ flM, z = pair (j7 n) f ∧
          (∃ w ∈ flM, w = ZFSet.omega ∧ IsFunc w (qz n) f) ∧
          ∀ y ∈ qz n, ∃ b ∈ ZFSet.omega, pair b y ∈ f) → X = g4 n :=
      fun n X hXM hi => ZFSet.ext fun z => by
        rw [kY]
        constructor
        · intro hz
          rcases (hi z (hM.2.1 X hXM z hz)).1 hz with ⟨f, hfM, he, ⟨_, _, hw', hf⟩, hs⟩
          exact ⟨f, hfM, he, hw' ▸ hf, hs⟩
        · rintro ⟨f, hfM, rfl, hf, hs⟩
          exact (hi _ (jD hM (jQ hM n) hfM)).2
            ⟨f, hfM, rfl, ⟨ZFSet.omega, hwM, rfl, hf⟩, hs⟩
    rcases jH hM hwM hR (fun k hk X₁ hX₁ X₂ hX₂ h₁ h₂ => by
      rcases jb.1 hk with ⟨n, rfl⟩
      rcases h₁ with ⟨L₁, _, hL₁, hi₁⟩; rcases h₂ with ⟨L₂, _, hL₂, hi₂⟩
      cases hlp n L₁ hL₁; cases hlp n L₂ hL₂
      exact (q0V n X₁ hX₁ hi₁).trans (q0V n X₂ hX₂ hi₂).symm) with ⟨F, hFM, hFm⟩
    refine ⟨F, hFM, fun X => (hFm X).trans ?_⟩
    constructor
    · rintro ⟨k, hk, hXM, L, _, hL, hi⟩
      rcases jb.1 hk with ⟨n, rfl⟩
      cases hlp n L hL; exact ⟨n, q0V n X hXM hi⟩
    · rintro ⟨n, rfl⟩
      refine ⟨j7 n, j2 n, uM n, qz n, vg (z5 n), (q0g _).2 ⟨n, rfl⟩, fun z _ => kY.trans
          (exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
            and_congr ⟨fun hf => ⟨ZFSet.omega, hwM, rfl, hf⟩,
              fun ⟨_, _, hw', hf⟩ => hw' ▸ hf⟩ Iff.rfl)⟩
  rcases hF with ⟨F, hFM, gE⟩
  have ga : Satisfies flM
      (.conj (.all 1 (.imp (.mem 1 0) (.ex 3 (.mem 3 1))))
        (.all 1 (.imp (.mem 1 0) (.all 2 (.imp (.mem 2 0)
          (.imp (.ex 3 (.conj (.mem 3 1) (.mem 3 2))) (.eq 1 2)))))))
      (updateEnv (fun _ => F) 0 F) := by
    refine jd.2 ⟨fun X _ hXF => ?_, fun X _ hXF Y _ hYF hex => ?_⟩
    · rcases (gE X).1 (by simpa [Satisfies, updateEnv] using hXF) with ⟨n, rfl⟩
      rcases yz n with ⟨hgM, hgf, hgs⟩
      exact jt.2 ⟨pair (j7 n) (jl flG (xh n)), jD hM (jQ hM n) hgM,
        by simpa [Satisfies, updateEnv] using kY.2 ⟨_, hgM, rfl, hgf, hgs⟩⟩
    · rcases (gE X).1 (by simpa [Satisfies, updateEnv] using hXF) with ⟨n₁, rfl⟩
      rcases (gE Y).1 (by simpa [Satisfies, updateEnv] using hYF) with ⟨n₂, rfl⟩
      rcases jt.1 hex with ⟨z, _, hc⟩; rcases jd.1 hc with ⟨hz1, hz2⟩
      rcases kY.1 (by simpa [Satisfies, updateEnv] using hz1) with ⟨_, _, he1, _⟩
      rcases kY.1 (by simpa [Satisfies, updateEnv] using hz2) with ⟨_, _, he2, _⟩
      cases jF.1 (pair_inj.1 (he1.symm.trans he2)).1
      simp [Satisfies, updateEnv]
  rcases jt.1 (hac (fun _ => F) (fun _ => hFM) F hFM ga) with ⟨C, hCM, q1i⟩
  rcases hCM with ⟨cName, hc0, q3a, rfl⟩; rcases (ql.1 q3a).2.1 with ⟨n, q2i⟩
  have q0H := q1i (g4 n) (uM n)
    (by simpa [Satisfies, updateEnv] using (gE _).2 ⟨n, rfl⟩)
  rcases jt.1 q0H with ⟨z₀, _, hzc⟩; rcases jd.1 hzc with ⟨q3N, q0C⟩
  rcases jd.1 q3N with ⟨hz₀X, hz₀C⟩
  have hz₀X' : z₀ ∈ g4 n := by simpa [Satisfies, updateEnv] using hz₀X
  have hz₀C' : z₀ ∈ jl flG cName := by simpa [Satisfies, updateEnv] using hz₀C
  rcases kY.1 hz₀X' with ⟨fn, q1P, hz₀eq, fP, gv⟩; rw [hz₀eq] at hz₀C'
  let yD (a b g : ℕ) : Formula := .ex 10 (.conj (.mem 10 g)
      (.ex 11 (.conj (.conj (.mem a 11) (.all 13 (.imp (.mem 13 11) (.eq 13 a))))
        (.ex 12 (.conj (.conj (.mem a 12) (.conj (.mem b 12)
            (.all 13 (.imp (.mem 13 12) (.disj (.eq 13 a) (.eq 13 b))))))
          (.conj (.mem 11 10) (.conj (.mem 12 10)
            (.all 13 (.imp (.mem 13 10) (.disj (.eq 13 11) (.eq 13 12)))))))))))
  have xf : ∀ (ρ : eZ) {a b g : ℕ}, a < 10 → b < 10 → g < 10 → ρ a ∈ flM → ρ b ∈ flM →
      (Satisfies flM (yD a b g) ρ ↔ pair (ρ a) (ρ b) ∈ ρ g) := by
    intro ρ a b g ha hb hg haM hbM
    have h10 : ∀ u < 10, (10 : ℕ) ≠ u ∧ (11 : ℕ) ≠ u ∧ (12 : ℕ) ≠ u ∧ (13 : ℕ) ≠ u :=
      fun _ _ => ⟨by omega, by omega, by omega, by omega⟩
    dsimp only [yD]; rw [jt]
    constructor
    · rintro ⟨pr, gT, hc0⟩
      rcases jd.1 hc0 with ⟨q0K, q1m⟩; rcases jt.1 q1m with ⟨s₁, hs₁M, hc1⟩
      rcases jd.1 hc1 with ⟨hs₁, q0D⟩; rcases jt.1 q0D with ⟨s₂, hs₂M, hc2⟩
      rcases jd.1 hc2 with ⟨hs₂, hpr⟩
      have he1 : s₁ = {ρ a} := by
        rcases jd.1 hs₁ with ⟨hm, hal⟩
        refine ZFSet.ext fun w => ⟨fun hw => mem_singleton.2 (by
            have := hal w (hM.2.1 s₁ hs₁M w hw) (by simpa [Satisfies, updateEnv] using hw)
            simpa [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm, (h10 a
              ha).2.2.2.symm] using this),
          fun hw => by
            rw [mem_singleton.1 hw]
            simpa [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm] using hm⟩
      have he2 : s₂ = {ρ a, ρ b} := by
        rcases jd.1 hs₂ with ⟨hma, hcb⟩; rcases jd.1 hcb with ⟨hmb, hal⟩
        refine ZFSet.ext fun w => Iff.symm (mem_pair.trans ?_)
        exact ⟨fun h => Or.elim h
            (fun hw => by rw [hw]; simpa [Satisfies, updateEnv, (h10 a ha).1.symm,
              (h10 a ha).2.1.symm, (h10 a ha).2.2.1.symm] using hma)
            (fun hw => by rw [hw]; simpa [Satisfies, updateEnv, (h10 b hb).1.symm,
              (h10 b hb).2.1.symm, (h10 b hb).2.2.1.symm] using hmb),
            fun hw => by
              have hd := qy.1 (hal w (hM.2.1 s₂ hs₂M w hw)
                (by simpa [Satisfies, updateEnv] using hw))
              simpa [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm,
                (h10 a ha).2.2.1.symm, (h10 a ha).2.2.2.symm, (h10 b hb).1.symm,
                (h10 b hb).2.1.symm, (h10 b hb).2.2.1.symm, (h10 b hb).2.2.2.symm] using hd⟩
      have q3z : pr = pair (ρ a) (ρ b) := by
        rcases jd.1 hpr with ⟨hm1, hc3⟩; rcases jd.1 hc3 with ⟨hm2, hal⟩; rw [pair, ← he1, ← he2]
        refine ZFSet.ext fun w => Iff.symm (mem_pair.trans ?_)
        exact ⟨fun h => Or.elim h (fun hw => by rw [hw]; simpa [Satisfies, updateEnv] using hm1)
            (fun hw => by rw [hw]; simpa [Satisfies, updateEnv] using hm2),
            fun hw => by
              have hd := qy.1 (hal w (hM.2.1 pr gT w hw)
                (by simpa [Satisfies, updateEnv] using hw))
              simpa [Satisfies, updateEnv] using hd⟩
      rw [← q3z]; simpa [Satisfies, updateEnv, (h10 g hg).1.symm] using q0K
    · intro qg
      have hs₁M := q0 hM haM; have hs₂M := k2 hM haM hbM; have gT := jD hM haM hbM
      refine ⟨_, gT, jd.2
        ⟨by simpa [Satisfies, updateEnv, (h10 g hg).1.symm] using qg,
          jt.2 ⟨_, hs₁M, jd.2 ⟨jd.2 ⟨?_, ?_⟩, jt.2 ⟨_, hs₂M, jd.2
              ⟨jd.2 ⟨?_, jd.2 ⟨?_, ?_⟩⟩, jd.2 ⟨?_, jd.2 ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩
      · simp [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm]
      · intro w _ hw
        have hw' := mem_singleton.1 (by simpa [Satisfies, updateEnv] using hw)
        simpa [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm,
          (h10 a ha).2.2.2.symm] using hw'
      · simp [Satisfies, updateEnv, (h10 a ha).1.symm, (h10 a ha).2.1.symm, (h10 a ha).2.2.1.symm]
      · simp [Satisfies, updateEnv, (h10 b hb).1.symm, (h10 b hb).2.1.symm, (h10 b hb).2.2.1.symm]
      · intro w _ hw
        have hw0 : w ∈ ({ρ a, ρ b} : zZ) := by simpa [Satisfies, updateEnv] using hw
        have hw' := mem_pair.1 hw0
        exact qy.2 (by simpa [Satisfies, updateEnv,
          (h10 a ha).1.symm, (h10 a ha).2.1.symm, (h10 a ha).2.2.1.symm, (h10 a ha).2.2.2.symm,
          (h10 b hb).1.symm, (h10 b hb).2.1.symm, (h10 b hb).2.2.1.symm, (h10 b hb).2.2.2.symm]
          using hw')
      · simp [Satisfies, updateEnv]; exact mem_pair.2 (inl rfl)
      · simp [Satisfies, updateEnv]; exact mem_pair.2 (inr rfl)
      · intro w _ hw
        have hw0 : w ∈ pair (ρ a) (ρ b) := by simpa [Satisfies, updateEnv] using hw
        rw [pair] at hw0; have hw' := mem_pair.1 hw0
        exact qy.2 (by simpa [Satisfies, updateEnv] using hw')
  let fM : Formula := .conj
      (.all 7 (.imp (.mem 7 6)
        (.ex 8 (.conj (.mem 8 2) (.ex 9 (.conj (.mem 9 3)
          (.conj (yD 8 9 6) (.eq 7 7))))))))
      (.conj
        (.all 7 (.imp (.mem 7 2) (.ex 8 (.conj (.mem 8 3) (.conj (yD 7 8 6)
          (.all 9 (.imp (.mem 9 3) (.imp (yD 7 9 6) (.eq 9 8)))))))))
        (.all 8 (.imp (.mem 8 3) (.ex 7 (.conj (.mem 7 2) (yD 7 8 6))))))
  clear fM
  let kK : Formula := .ex 6 (.conj (yD 1 6 0) (.conj (.all 9 (.imp (.mem 9 6) (.mem 9 7)))
      (.conj
        (.all 8 (.imp (.mem 8 2) (.ex 9 (.conj (.mem 9 3) (.conj (yD 8 9 6)
          (.all 7 (.imp (yD 8 7 6) (.eq 7 9))))))))
        (.conj
          (.all 9 (.imp (.mem 9 3) (.ex 8 (.conj (.mem 8 2) (yD 8 9 6)))))
          (yD 4 5 6)))))
  have u2 : ∀ (m y : zZ), m ∈ ZFSet.omega → y ∈ qz n →
      let ρ : eZ := fun k => match k with
        | 0 => jl flG cName
        | 1 => j7 n
        | 2 => ZFSet.omega
        | 3 => qz n
        | 4 => m
        | 5 => y
        | 7 => ZFSet.omega.prod (qz n)
        | _ => ∅
      Satisfies flM kK ρ ↔ pair m y ∈ fn := by
    intro m y hm hy ρ; have hmM := hM.2.1 _ hwM m hm; have hyM := hM.2.1 _ (vg (z5 n)) y hy
    dsimp only [kK]; rw [jt]
    constructor
    · rintro ⟨f, hfM, hc⟩
      rcases jd.1 hc with ⟨hfC, hc1⟩; rcases jd.1 hc1 with ⟨q2E, hc2⟩
      rcases jd.1 hc2 with ⟨q2L, hc3⟩; rcases jd.1 hc3 with ⟨q1k, hmy⟩
      have q3I : pair (j7 n) f ∈ jl flG cName :=
        (xf (a := 1) (b := 6) (g := 0) (ρ := updateEnv (updateEnv (updateEnv ρ 4 m) 5 y) 6 f) (by
          omega) (by omega) (by omega) (jQ hM n) hfM).1 hfC
      have gd : f ⊆ ZFSet.omega.prod (qz n) := fun z hz => by
        simpa [Satisfies, updateEnv, ρ] using
          q2E z (hM.2.1 f hfM z hz) (by simpa [Satisfies, updateEnv] using hz)
      have q2G : ∀ a ∈ ZFSet.omega, ∃! b, pair a b ∈ f := by
        intro a ha; have haM := hM.2.1 _ hwM a ha
        rcases jt.1 (q2L a haM (by simpa [Satisfies, updateEnv, ρ] using ha))
          with ⟨b, hbM, hbc⟩
        rcases jd.1 hbc with ⟨_, q3u⟩; rcases jd.1 q3u with ⟨hab, hbu⟩
        refine ⟨b, (xf _ (by omega) (by omega) (by omega) haM hbM).1 hab, fun b' hab' => ?_⟩
        have fR := (jh hM (hM.2.1 f hfM _ hab')).2
        have := hbu b' fR ((xf _ (by omega) (by omega) (by omega) haM fR).2 hab')
        simpa [Satisfies, updateEnv] using this
      have q1q : ∀ w ∈ qz n, ∃ a ∈ ZFSet.omega, pair a w ∈ f := by
        intro w hw; have hwM := hM.2.1 _ (vg (z5 n)) w hw
        rcases jt.1 (q1k w hwM (by simpa [Satisfies, updateEnv, ρ] using hw))
          with ⟨a, haM, hac⟩
        rcases jd.1 hac with ⟨haw, q0P⟩
        exact ⟨a, by simpa [Satisfies, updateEnv, ρ] using haw,
          (xf _ (by omega) (by omega) (by omega) haM hwM).1 q0P⟩
      have hfX : pair (j7 n) f ∈ g4 n := kY.2 ⟨f, hfM, rfl, ⟨gd, q2G⟩, q1q⟩
      have q4a : pair (j7 n) f = pair (j7 n) fn := by
        have := q0C (pair (j7 n) f) (jD hM (jQ hM n) hfM)
          (jd.2 ⟨by simpa [Satisfies, updateEnv] using hfX,
            by simpa [Satisfies, updateEnv] using q3I⟩)
        exact (by simpa [Satisfies, updateEnv] using this : pair (j7 n) f = z₀).trans hz₀eq
      rw [← (pair_inj.1 q4a).2]; exact (xf _ (by omega) (by omega) (by omega) hmM hyM).1 hmy
    · intro hmy
      refine ⟨fn, q1P, jd.2 ⟨?_, jd.2 ⟨?_, jd.2 ⟨?_, jd.2 ⟨?_, ?_⟩⟩⟩⟩⟩
      · exact (xf (a := 1) (b := 6) (g := 0) (ρ := updateEnv (updateEnv (updateEnv ρ 4 m) 5 y) 6
        fn) (by omega) (by omega) (by omega) (jQ hM n) q1P).2 hz₀C'
      · intro z _ hzf
        have q4m : z ∈ fn := by simpa [Satisfies, updateEnv] using hzf
        simpa [Satisfies, updateEnv, ρ] using fP.1 q4m
      · intro a haM ha
        rcases fP.2 a (by simpa [Satisfies, updateEnv, ρ] using ha) with ⟨b, hab, hbu⟩
        have hbL := (pair_mem_prod.1 (fP.1 hab)).2; have hbM := hM.2.1 _ (vg (z5 n)) b hbL
        refine jt.2 ⟨b, hbM, jd.2
          ⟨by simpa [Satisfies, updateEnv, ρ] using hbL, jd.2
            ⟨(xf _ (by omega) (by omega) (by omega) haM hbM).2 hab, fun b' fR hab' => by
                have := hbu b' ((xf _ (by omega) (by omega) (by omega) haM fR).1 hab')
                simpa [Satisfies, updateEnv] using this⟩⟩⟩
      · intro w hwM hw
        rcases gv w (by simpa [Satisfies, updateEnv, ρ] using hw) with ⟨a, haw, q0P⟩
        have haM := hM.2.1 _ (jC hM) a haw
        exact jt.2 ⟨a, haM, jd.2
          ⟨by simpa [Satisfies, updateEnv, ρ] using haw,
            (xf _ (by omega) (by omega) (by omega) haM hwM).2 q0P⟩⟩
      · exact (xf _ (by omega) (by omega) (by omega) hmM hyM).2 hmy
  have he0 := jJ h0
  let ρbase : eZ := fun k => match k with
    | 0 => cName
    | 1 => jg ∅ (j7 n)
    | 2 => jg ∅ ZFSet.omega
    | 3 => jg ∅ (qz n)
    | 7 => jg ∅ (ZFSet.omega.prod (qz n))
    | _ => jg ∅ ∅
  have hρb0 : ∀ k, ρbase k ∈ v0 := fun k => by
    dsimp only [ρbase]
    match k with
    | 0 => exact hc0
    | 1 => exact jy h0 he0 (jQ h0 n)
    | 2 => exact jy h0 he0 hw0
    | 3 => exact jy h0 he0 (z5 n)
    | 7 => exact jy h0 he0 (q2 h0 hw0 (z5 n))
    | 4 | 5 | 6 | _ + 8 => exact jy h0 he0 he0
  have hρbSym : ∀ k, kF n (ρbase k) := fun k => by
    dsimp only [ρbase]
    match k with
    | 0 => exact q2i
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
      exact x2 (Nat.zero_le n) (z7 _).1
  let k9 (m y : zZ) : eZ := updateEnv (updateEnv ρbase 4 (jg ∅ m)) 5 (jg ∅ y)
  have hL0 := z5 n
  have hf2 := kE h0 xS qc kK
    (show (4 : ℕ) ≠ 5 by omega) hρb0
  have wh := (qi h0 he0).1
  have q2k := j4 (k := 1) h0 hw0 (j4 h0 (qh n)
    (j1 (jm h0 1 2 0)
      (j9 h0 hL0 (jp
        (j6 (j1 (j3 ![1, 4] wh)
          (j6 (j1 (j3 ![3, 5] wh)
            (j3 ![2, 4, 5] hf2)))))
        (q5 (ju h0.1 0 3))))))
  set S := (ZFSet.omega.prod (flP n)).sep fun z => ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, z = pair m p ∧
      ∀ y ∈ qz n, jv v0 zi ji zX kK p (k9 m y) → z ∉ y
  have hS0 : S ∈ v0 := by
    have hs := ja h0 (q2 h0 hw0 (qh n)) q2k
    convert hs using 1; refine ZFSet.ext fun z => ?_
    simp only [S, mem_sep]
    refine and_congr_right fun _ => exists_congr fun m => and_congr_right fun hm =>
      exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ =>
      forall₂_congr fun y hy => imp_congr ?_ Iff.rfl
    have hm0 := h0.2.1 _ hw0 m hm; have hy0 := h0.2.1 _ hL0 y hy
    have hpP : p ∈ ji := jN.2 ⟨n, hp⟩
    exact ⟨fun hf => ⟨_, jy h0 he0 hm0, rfl, _, jy h0 he0 hy0, rfl, hpP, hf⟩,
      fun ⟨cm, _, hcm, cy, _, hcy, _, hf⟩ => by
        have e1 : cm = jg ∅ m := hcm; subst e1; have e2 : cy = jg ∅ y := hcy; subst e2; exact hf⟩
  have hSL : S ∈ qz n := jq.2 ⟨sep_subset, hS0⟩; rcases gv S hSL with ⟨m, hm, hmS⟩
  have ws : Satisfies flM kK (jl flG ∘ k9 m S) := by
    have h1 := (u2 m S hm hSL).2 hmS
    refine (qQ kK fun k _ => ?_).1 h1
    dsimp only [Function.comp_apply, k9, updateEnv, ρbase]
    match k with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp [js q6.one_in]
  have hd0 : ∀ y ∈ qz n, ∀ k, k9 m y k ∈ v0 := fun y hy k => by
    have hm0 := h0.2.1 _ hw0 m hm; have hy0 := h0.2.1 _ hL0 y hy
    by_cases h5 : k = 5
    · simp [k9, updateEnv, h5, jy h0 he0 hy0]
    · by_cases h4 : k = 4 <;>
        simp [k9, updateEnv, h5, h4, jy h0 he0 hm0, hρb0 k]
  rcases (qu h0 xS qc q6 kK (hd0 S hSL)).1 ws
    with ⟨q, hqG, hfq⟩
  have q2K : ∀ k ≤ kK.maxVar, kF n (k9 m S k) := fun k _ => by
    by_cases h5 : k = 5
    · simp [k9, updateEnv, h5]; exact x2 (Nat.zero_le n) (z7 S).1
    · by_cases h4 : k = 4
      · subst h4; simp [k9, updateEnv]; exact x2 (Nat.zero_le n) (z7 m).1
      · simp [k9, updateEnv, h5, h4]; exact hρbSym k
  set p := xt n q
  have hpn : p ∈ flP n := xI n (q6.sub q hqG)
  have hpG : p ∈ flG := q6.up hqG (jj.2
    ⟨q6.sub q hqG, jN.2 ⟨n, hpn⟩, yx n q⟩)
  have hfp : jv v0 zi ji zX kK p (k9 m S) := wT n kK (q6.sub q hqG) q2K hfq
  by_cases hin : pair m p ∈ S
  · rcases (mem_sep.1 hin).2 with ⟨m', _, p', _, heq, kM⟩
    rcases pair_inj.1 heq with ⟨rfl, rfl⟩; exact kM S hSL hfp hin
  · have q0q : ¬ ∀ y ∈ qz n, jv v0 zi ji zX kK p (k9 m y) → pair m p ∉ y :=
      fun kM => hin (mem_sep.2 ⟨pair_mem_prod.2 ⟨hm, hpn⟩, m, hm, p, hpn, rfl, kM⟩)
    have hex : ∃ y ∈ qz n, jv v0 zi ji zX kK p (k9 m y) ∧ pair m p ∈ y := by
      by_contra hne; apply q0q; intro y hy hf hmy; exact hne ⟨y, hy, hf, hmy⟩
    rcases hex with ⟨y, hy, hfy, hmy⟩
    have q1Y := (qu h0 xS qc q6 kK (hd0 y hy)).2
      ⟨p, hpG, hfy⟩
    have q1b : pair m y ∈ fn := (u2 m y hm hy).1
      ((qQ kK fun k _ => by
        dsimp only [Function.comp_apply, k9, updateEnv, ρbase]
        match k with
        | 0 => rfl
        | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
          simp [js q6.one_in]).1 q1Y)
    have q12 : y = S := (fP.2 m hm).unique q1b hmS; exact hin (q12 ▸ hmy)
private def uC (n : ℕ) : sZ := {p ∈ flG | p ∈ flP n}
private theorem xZ (n : ℕ) : qs v0 (flP n) (q07 n) ∅ (uC n) := by
  have h0 := jo
  refine ⟨fun _ h => h.2, ⟨q6.one_in, yb n⟩, ?_, ?_, ?_⟩
  · rintro p q ⟨hpG, _⟩ hpq
    rcases jj.1 hpq with ⟨hp, hq, qt⟩
    exact ⟨q6.up hpG (jj.2
      ⟨jN.2 ⟨n, hp⟩, jN.2 ⟨n, hq⟩, qt⟩), hq⟩
  · rintro p q ⟨hpG, hpn⟩ ⟨hqG, hqn⟩
    rcases q6.dir hpG hqG with ⟨r, hrG, hrp, hrq⟩; have hrn := xI n (q6.sub r hrG)
    have q41 : xt n r ∈ flG := q6.up hrG (jj.2
      ⟨q6.sub r hrG, jN.2 ⟨n, hrn⟩, yx n r⟩)
    have hsp : p ⊆ xt n r := fun z hz => by
      rw [← vn hpn] at hz; exact mem_sep.2 ⟨(jj.1 hrp).2.2 (mem_sep.1 hz).1, (mem_sep.1 hz).2⟩
    have hsq : q ⊆ xt n r := fun z hz => by
      rw [← vn hqn] at hz; exact mem_sep.2 ⟨(jj.1 hrq).2.2 (mem_sep.1 hz).1, (mem_sep.1 hz).2⟩
    exact ⟨xt n r, ⟨q41, hrn⟩, jj.2 ⟨hrn, hpn, hsp⟩, jj.2 ⟨hrn, hqn, hsq⟩⟩
  · intro D hD0 hDd
    have q0u : jc v0 (fun u : fV 2 => u 1 = xt n (u 0)) := j8 (jG (z8 (ju h0.1 2 1)
        (j1 (ju h0.1 2 0)
          (j4 h0 (jQ h0 n) (j6 (j6
            (j6 (j1 (jm h0 3 4 6) (jm h0 6 5 2)))))))))
        fun u hu => ⟨fun hi => ZFSet.ext fun z => by
            rw [xt, mem_sep]
            constructor
            · intro hz
              rcases (hi z (h0.2.1 (u 1) (hu 1) z hz)).1 hz
                with ⟨hzu, i, hi', ab, _, y, _, k, _, hk, hzk⟩
              exact ⟨hzu, i, hi', ab, y, hzk.trans (congrArg (fun t => pair t y) hk)⟩
            · rintro ⟨hzu, i, hi', ab, y, rfl⟩
              have hz0 := h0.2.1 (u 0) (hu 0) _ hzu; rcases jh h0 hz0 with ⟨hk0, hy0⟩
              rcases jh h0 hk0 with ⟨_, uG⟩
              exact (hi _ hz0).2 ⟨hzu, i, hi', ab, uG, y, hy0, _, hk0, rfl, rfl⟩,
          fun he z _ => by
            change z ∈ u 1 ↔ _; rw [he, xt, mem_sep]
            exact and_congr_right fun hzu => exists_congr fun i => and_congr_right fun _ =>
              ⟨fun ⟨ab, y, hz⟩ => by
                  have hz0 := hz ▸ h0.2.1 (u 0) (hu 0) z hzu; rcases jh h0 hz0 with ⟨hk0, hy0⟩
                  exact ⟨ab, (jh h0 hk0).2, y, hy0, _, hk0, rfl, hz⟩,
                fun ⟨ab, _, y, _, k, _, hk, hz⟩ =>
                  ⟨ab, y, hz.trans (congrArg (fun t => pair t y) hk)⟩⟩⟩
    have q24 := j4 (k := 1) h0 hD0 (j3 ![0, 1] q0u); have hEN := ja h0 jZ q24
    rcases q6.gen _ hEN ⟨sep_subset, fun p hp => by
      have hrn := xI n hp; rcases hDd.2 _ hrn with ⟨d, hdD, hdr⟩
      rcases jj.1 hdr with ⟨hdn, _, q2D⟩
      let tail := p.sep fun z => ¬ ∃ i ∈ j7 n, ∃ ab y, z = pair (pair i ab) y
      rcases q8.1 hp with ⟨hfp, gX, hap⟩
      have htp : tail ∈ ji := q8.2
        ⟨hfp.subset fun _ h => (mem_sep.1 h).1,
          fun a b₁ b₂ h1 h2 => gX a b₁ b₂ (mem_sep.1 h1).1 (mem_sep.1 h2).1,
          fun z hz => hap z (mem_sep.1 hz).1⟩
      have hdp : d ∈ ji := jN.2 ⟨n, hdn⟩
      have hsv : zv (d ∪ tail) := by
        have q47 := (qC.1 hdn).2.1; have had := (qC.1 hdn).2.2
        have hno : ∀ k y₁ y₂, pair k y₁ ∈ d → pair k y₂ ∈ tail → False := by
          intro k y₁ y₂ h1 h2; rcases had _ h1 with ⟨i, hi, a, b, _, _, he⟩
          rcases pair_inj.1 he with ⟨rfl, _⟩; exact (mem_sep.1 h2).2 ⟨j7 i, jS.2 hi, _, y₂, rfl⟩
        intro k y₁ y₂ h1 h2
        rcases mem_union.1 h1 with h1 | h1 <;>
        rcases mem_union.1 h2 with h2 | h2
        · exact q47 k y₁ y₂ h1 h2
        · exact elim (hno k y₁ y₂ h1 h2)
        · exact elim (hno k y₂ y₁ h2 h1)
        · exact gX k y₁ y₂ (mem_sep.1 h1).1 (mem_sep.1 h2).1
      have hq := xF hdp htp hsv
      have q2F : d = xt n (d ∪ tail) := by
        refine ZFSet.ext fun z => ?_
        simp only [xt, mem_sep, mem_union]
        constructor
        · intro hzd
          rcases (qC.1 hdn).2.2 z hzd with ⟨i, hi, a, b, y, _, rfl⟩
          exact ⟨inl hzd, j7 i, jS.2 hi, _, y, rfl⟩
        · rintro ⟨hzd | hzt, hex⟩
          · exact hzd
          · exact elim ((mem_sep.1 hzt).2 hex)
      have hpq : p ⊆ d ∪ tail := fun z hzp => by
        by_cases hex : ∃ i ∈ j7 n, ∃ ab y, z = pair (pair i ab) y
        · exact mem_union.2 (inl (q2D (mem_sep.2 ⟨hzp, hex⟩)))
        · exact mem_union.2 (inr (mem_sep.2 ⟨hzp, hex⟩))
      exact ⟨d ∪ tail, mem_sep.2 ⟨hq, d, hdD, q2F⟩, jj.2 ⟨hq, hp, hpq⟩⟩⟩ with ⟨q, hqG, hqE⟩
    rcases (mem_sep.1 hqE).2 with ⟨d, hdD, q0I⟩; change d = xt n q at q0I
    have hdn : d ∈ flP n := q0I ▸ xI n (q6.sub q hqG)
    have hdG : d ∈ flG := q6.up hqG (jj.2
      ⟨q6.sub q hqG, jN.2 ⟨n, hdn⟩, q0I ▸ yx n q⟩)
    exact ⟨d, ⟨hdG, hdn⟩, hdD⟩
private def xj (n : ℕ) : sZ := kO v0 (uC n)
private theorem qM (n : ℕ) : IsTransitiveZFModel (xj n) := zb jo (kk n) (xZ n)
private def qX (y : zZ) : zZ := range fun idx : y.out.Type =>
    let z := mk (y.out.Func idx)
    open Classical in
    if h : ∃ m p, z = pair m p then
      pair (jg ∅ (choose h))
        (choose (choose_spec h))
    else ∅
private theorem qn {n : ℕ} {y : zZ} (hy : y ∈ qz n) {w : zZ} :
    w ∈ qX y ↔ ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, pair m p ∈ y ∧ w = pair (jg ∅ m) p := by
  have qt := (jq.1 hy).1; simp only [qX, mem_range]
  constructor
  · rintro ⟨idx, rfl⟩
    have hm := qE y idx; rcases mem_prod.1 (qt hm) with ⟨m, hmw, p, hpn, he⟩
    have hex : ∃ m' p', mk (y.out.Func idx) = pair m' p' := ⟨m, p, he⟩; rw [dif_pos hex]
    rcases pair_inj.1 ((choose_spec (choose_spec hex)).symm.trans he)
      with ⟨h1, h2⟩
    exact ⟨m, hmw, p, hpn, he ▸ hm, congrArg₂ pair (congrArg (jg ∅) h1) h2⟩
  · rintro ⟨m, _, p, _, hmp, rfl⟩
    rcases qK hmp with ⟨idx, hi⟩
    have hex : ∃ m' p', mk (y.out.Func idx) = pair m' p' := ⟨m, p, hi.symm⟩
    refine ⟨idx, ?_⟩; rw [dif_pos hex]
    rcases pair_inj.1 ((choose_spec (choose_spec hex)).symm.trans hi.symm)
      with ⟨h1, h2⟩
    exact congrArg₂ pair (congrArg (jg ∅) h1) h2
private theorem xz {n : ℕ} {y : zZ} (hy : y ∈ qz n) :
    qX y ∈ v0 := by
  have h0 := jo; have he0 := jJ h0; have hy0 := (jq.1 hy).2
  have hR := j4 (k := 2) h0 (jC h0)
    (j4 h0 (qh n) (j1 (jm h0 2 3 0)
      (j6 (j1 (j3 ![2, 4] (qi h0 he0).1)
        (jm h0 4 3 1)))))
  rcases jH h0 hy0 hR (fun _ _ w₁ _ w₂ _ h₁ h₂ => by
    rcases h₁ with ⟨m₁, _, p₁, _, he₁, c₁, _, hc₁, hw₁⟩
    rcases h₂ with ⟨m₂, _, p₂, _, he₂, c₂, _, hc₂, hw₂⟩
    rcases pair_inj.1 (he₁.symm.trans he₂) with ⟨rfl, rfl⟩
    exact Eq.trans hw₁ (Eq.trans (congrArg₂ pair (Eq.trans hc₁ (Eq.symm hc₂)) rfl) (Eq.symm hw₂)))
      with ⟨u, hu0, hu⟩
  have heq : u = qX y := by
    refine ZFSet.ext fun w => (hu w).trans (Iff.trans ?_ (qn hy).symm)
    constructor
    · rintro ⟨z, hzy, _, m, hm, p, hp, he, c, _, hc, hw⟩
      change z = _ at he; change c = _ at hc; change w = _ at hw
      exact ⟨m, hm, p, hp, he ▸ hzy, hw.trans (congrArg (fun t => pair t p) hc)⟩
    · rintro ⟨m, hm, p, hp, hmp, rfl⟩
      have hc0 := jy h0 he0 (h0.2.1 _ (jC h0) m hm); have hp0 := h0.2.1 _ (qh n) p hp
      exact ⟨_, hmp, jD h0 hc0 hp0, m, hm, p, hp, rfl, _, hc0, rfl, rfl⟩
  exact heq ▸ hu0
private theorem ku :
    jc v0 (fun v : fV 3 => v 1 ⊆ ZFSet.omega.prod (v 0) ∧
      (∀ w ∈ v 2, ∃ m ∈ ZFSet.omega, ∃ p ∈ v 0, pair m p ∈ v 1 ∧ w = pair (jg ∅ m) p) ∧
      ∀ m ∈ ZFSet.omega, ∀ p ∈ v 0, pair m p ∈ v 1 → pair (jg ∅ m) p ∈ v 2) := by
  have h0 := jo; have he0 := jJ h0; have hw := jC h0; have wh := (qi h0 he0).1
  refine j8 (j1
    (jr (k := 3) h0 1 (j4 h0 hw (jX h0 0 (jm h0 4 5 3))))
    (j1
      (jr h0 2 (j4 h0 hw (jX h0 0 (j1
        (je h0 4 5 1)
        (j6 (j1 (j3 ![4, 6] wh) (jm h0 6 5 3)))))))
      (j9 h0 hw (jr h0 0 (jp (je h0 3 4 1)
        (j6 (j1 (j3 ![3, 5] wh) (je h0 5 4 2))))))))
    fun v _ => and_congr (Iff.trans (forall₂_congr fun _ _ => mem_prod.symm) subset_def.symm)
      (and_congr
        (forall₂_congr fun _ _ => exists_congr fun m => and_congr_right fun hm =>
          exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
          ⟨fun ⟨c, _, hc, hw'⟩ => hw'.trans (congrArg (fun t => pair t p) hc),
            fun hw' => ⟨_, jy h0 he0 (h0.2.1 _ hw m hm), rfl, hw'⟩⟩)
        (forall₂_congr fun m hm => forall₂_congr fun p _ => imp_congr_right fun _ =>
          ⟨fun ⟨c, _, hc, hmw⟩ => by change c = _ at hc; rwa [hc] at hmw,
            fun hmw => ⟨_, jy h0 he0 (h0.2.1 _ hw m hm), rfl, hmw⟩⟩))
private theorem w3 {n : ℕ} {y : zZ} (hy : y ∈ qz n) :
    kF n (qX y) ∧ zi (qX y) := by
  have vB : kF n (qX y) := fun π hπ => by
    refine ZFSet.ext fun w => jI.trans (Iff.trans ?_ (qn hy).symm)
    constructor
    · rintro ⟨σ, p, hσp, rfl⟩
      rcases (qn hy).1 hσp with ⟨m, hm, p', hp', hmp, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      exact ⟨m, hm, p, hp', hmp, by rw [z3, wY hπ hp']⟩
    · rintro ⟨m, hm, p, hp, hmp, rfl⟩
      exact ⟨_, p, (qn hy).2 ⟨m, hm, p, hp, hmp, rfl⟩,
        by rw [z3, wY hπ hp]⟩
  refine ⟨vB, ql.2 ⟨fun z hz => ?_, ⟨n, vB⟩, fun σ p hσp => ?_⟩⟩
  · rcases (qn hy).1 hz with ⟨m, _, p, hp, _, rfl⟩
    exact ⟨_, p, rfl, jN.2 ⟨n, hp⟩⟩
  · rcases (qn hy).1 hσp with ⟨m, _, _, _, _, he⟩
    exact (pair_inj.1 he).1 ▸ (z7 m).2
private theorem zW {n : ℕ} {y : zZ} (hy : y ∈ qz n) :
    jl (uC n) (qX y) = jl flG (qX y) ∧
    jl flG (qX y) = ZFSet.omega.sep (fun m => ∃ p ∈ uC n, pair m p ∈ y) := by
  have hr : jl flG (qX y) = ZFSet.omega.sep (fun m => ∃ p ∈ uC n, pair m p ∈ y) := by
    refine ZFSet.ext fun z => jE.trans (Iff.trans ?_ mem_sep.symm)
    constructor
    · rintro ⟨σ, p, hpG, hσp, rfl⟩
      rcases (qn hy).1 hσp with ⟨m, hm, _, hpn, hmp, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      rw [js q6.one_in]; exact ⟨hm, p, ⟨hpG, hpn⟩, hmp⟩
    · rintro ⟨hz, p, ⟨hpG, hpn⟩, hzp⟩
      exact ⟨jg ∅ z, p, hpG, (qn hy).2 ⟨z, hz, p, hpn, hzp, rfl⟩, js q6.one_in z⟩
  refine ⟨?_, hr⟩
  rw [hr]; refine ZFSet.ext fun z => jE.trans (Iff.trans ?_ mem_sep.symm)
  constructor
  · rintro ⟨σ, p, w8, hσp, rfl⟩
    rcases (qn hy).1 hσp with ⟨m, hm, _, _, hmp, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
    rw [js (xZ n).one_in]; exact ⟨hm, p, w8, hmp⟩
  · rintro ⟨hz, p, w8, hzp⟩
    exact ⟨jg ∅ z, p, w8, (qn hy).2 ⟨z, hz, p, w8.2, hzp, rfl⟩, js (xZ n).one_in z⟩
private def flR (n : ℕ) : zZ := xc (xj n) ZFSet.omega
private theorem zT (n : ℕ) {x : zZ} :
    x ∈ flR n ↔ ∃ y ∈ qz n, jl flG (qX y) = x := by
  have h0 := jo; have he0 := jJ h0; rw [flR, jq]
  constructor
  · rintro ⟨hxw, τ, hτ0, _, rfl⟩
    have hfm := qI h0 (C := fun _ => True) (xA (k := 1) h0.1)
      (kk n) (.mem 0 1) 0 (fun _ => hτ0)
    have kn := j4 (k := 1) h0 (jC h0)
      (j4 h0 (qh n) (j1 (jm h0 1 2 0)
        (j6 (j1 (j3 ![1, 3] (qi h0 he0).1)
          (j3 ![2, 3] hfm)))))
    have hy0 := ja h0 (q2 h0 (jC h0) (qh n)) kn; have hyL : _ ∈ qz n := jq.2 ⟨sep_subset, hy0⟩
    refine ⟨_, hyL, ?_⟩
    rw [(zW hyL).2]
    refine ZFSet.ext fun m => mem_sep.trans ?_
    constructor
    · rintro ⟨hm, p, w8, hmp⟩
      rcases (mem_sep.1 hmp).2 with ⟨m', _, p', _, he, c, _, hc, _, hf⟩
      rcases pair_inj.1 he with ⟨rfl, rfl⟩; change c = jg ∅ m at hc; rw [hc] at hf
      have hc0 := jy h0 he0 (h0.2.1 _ (jC h0) m hm)
      have := (x6 h0 (kk n) (xZ n) hc0 hτ0).2 ⟨p, w8, hf⟩; rwa [js (xZ n).one_in] at this
    · intro hmx
      have hm := hxw hmx; have hc0 := jy h0 he0 (h0.2.1 _ (jC h0) m hm)
      have q43 : jl (uC n) (jg ∅ m) ∈ jl (uC n) τ := by
        rwa [js (xZ n).one_in]
      rcases (x6 h0 (kk n) (xZ n) hc0 hτ0).1 q43
        with ⟨p, w8, hfp⟩
      exact ⟨hm, p, w8, mem_sep.2 ⟨pair_mem_prod.2 ⟨hm, w8.2⟩,
        m, hm, p, w8.2, rfl, jg ∅ m, hc0, rfl, w8.2, hfp⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ h => (mem_sep.1 ((zW hy).2 ▸ h)).1, qX y, xz hy, trivial, (zW hy).1⟩
private theorem ym (n : ℕ) {x : zZ} (hx : x ∈ flR n) : x ∈ flM := by
  rcases (zT n).1 hx with ⟨y, hy, rfl⟩; exact ⟨qX y, xz hy, (w3 hy).2, rfl⟩
private theorem wc {m n : ℕ} (hmn : m ≤ n) : flR m ⊆ flR n := fun _ hx => by
  rcases (zT m).1 hx with ⟨y, hy, rfl⟩
  have hy' : y ∈ qz n := jq.2
    ⟨fun z hz => by
        rcases mem_prod.1 ((jq.1 hy).1 hz) with ⟨a, ha, p, hp, rfl⟩
        exact pair_mem_prod.2 ⟨ha, gg hmn hp⟩,
      (jq.1 hy).2⟩
  exact (zT n).2 ⟨y, hy', rfl⟩
private theorem uA {x : zZ} (hxM : x ∈ flM) (hxw : x ⊆ ZFSet.omega) :
    ∃ n : ℕ, x ∈ flR n := by
  have h0 := jo; have he0 := jJ h0; rcases hxM with ⟨τ, hτ0, hτHS, rfl⟩
  rcases (ql.1 hτHS).2.1 with ⟨n, hsτ⟩; have hfm := qI h0 xS qc (.mem 0 1) 0 (fun _ => hτ0)
  have kn := j4 (k := 1) h0 (jC h0)
    (j4 h0 (qh n) (j1 (jm h0 1 2 0)
      (j6 (j1 (j3 ![1, 3] (qi h0 he0).1)
        (j3 ![2, 3] hfm)))))
  have hy0 := ja h0 (q2 h0 (jC h0) (qh n)) kn; have hyL : _ ∈ qz n := jq.2 ⟨sep_subset, hy0⟩
  refine ⟨n, (zT n).2 ⟨_, hyL, ?_⟩⟩
  rw [(zW hyL).2]
  refine ZFSet.ext fun m => mem_sep.trans ?_
  constructor
  · rintro ⟨hm, p, ⟨hpG, _⟩, hmp⟩
    rcases (mem_sep.1 hmp).2 with ⟨m', _, p', _, he, c, _, hc, _, hf⟩
    rcases pair_inj.1 he with ⟨rfl, rfl⟩; change c = jg ∅ m at hc; rw [hc] at hf
    have hc0 := jy h0 he0 (h0.2.1 _ (jC h0) m hm); have := (x6 h0 qc q6 hc0 hτ0).2 ⟨p, hpG, hf⟩
    rwa [js q6.one_in] at this
  · intro hmx
    have hm := hxw hmx; have hc0 := jy h0 he0 (h0.2.1 _ (jC h0) m hm)
    let ρ : eZ := fun k => if k = 0 then jg ∅ m else τ
    have hρ0 : ∀ k, ρ k ∈ v0 := fun k => by dsimp only [ρ]; split_ifs <;> assumption
    have ws : Satisfies flM (.mem 0 1) (jl flG ∘ ρ) := by
      simpa [Satisfies, ρ, js q6.one_in] using hmx
    rcases (qu h0 xS qc q6 (.mem 0 1) hρ0).1 ws
      with ⟨q, hqG, hfq⟩
    have vB : ∀ k ≤ (Formula.mem 0 1).maxVar, kF n (ρ k) := fun k _ => by
      dsimp only [ρ]; split_ifs
      · exact x2 (Nat.zero_le n) (z7 m).1
      · exact hsτ
    have hfp := wT n (.mem 0 1) (q6.sub q hqG) vB hfq; have hpn := xI n (q6.sub q hqG)
    have hpG : xt n q ∈ flG := q6.up hqG (jj.2
      ⟨q6.sub q hqG, jN.2 ⟨n, hpn⟩, yx n q⟩)
    exact ⟨hm, xt n q, ⟨hpG, hpn⟩, mem_sep.2
      ⟨pair_mem_prod.2 ⟨hm, hpn⟩, m, hm, xt n q, hpn, rfl, jg ∅ m, hc0, rfl, jN.2 ⟨n, hpn⟩, hfp⟩⟩
private theorem ue :
    (∀ n : ℕ, flR n ∈ flM) ∧
    ∃ rseq ∈ flM, ∀ z, z ∈ rseq ↔ ∃ n : ℕ, z = pair (j7 n) (flR n) := by
  have h0 := jo; have he0 := jJ h0; have hw := jC h0
  let yF : eZ := fun n => range fun idx : (qz n).out.Type =>
      pair (qX (mk ((qz n).out.Func idx))) ∅
  have x5 : ∀ n z, z ∈ yF n ↔ ∃ y ∈ qz n, z = pair (qX y) ∅ := fun n z => by
      simp only [yF, mem_range]
      exact ⟨fun ⟨idx, hz⟩ => ⟨_, qE (qz n) idx, hz.symm⟩,
        fun ⟨y, hy, hz⟩ => let ⟨idx, hi⟩ := qK hy; ⟨idx, by rw [← hi, hz]⟩⟩
  have f7 : ∀ {n : ℕ} {π : pN}, qk π → ∀ {y : zZ}, y ∈ qz n →
      ∃ y' ∈ qz n, jB π (qX y) = qX y' := by
    intro n π hπ y hy
    let y' := (ZFSet.omega.prod (flP n)).sep fun z =>
      ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, pair m p ∈ y ∧ z = pair m (jA π p)
    have hπi := z4 hπ
    have hy' : y' ∈ qz n := by
      have hy0 := (jq.1 hy).2; have qt := (jq.1 hy).1; have hgG : q1 π ∈ yl := zU.2 ⟨π, hπ, rfl⟩
      have hg0 : q1 π ∈ v0 := h0.2.1 _ xd _ hgG
      have vi : jc v0 (fun u : fV 5 => pair (pair (u 0) (pair (u 1) (u 2))) (u 3) ∈ u 4) :=
        j8 (j6 (j1 (jm h0 1 2 5)
          (j6 (j1 (jm h0 0 5 6) (je h0 6 3 4)))))
          fun u hu => ⟨fun ⟨ab, _, hab, k, _, hk, hm⟩ => by
              change ab = _ at hab; change k = _ at hk; rwa [hk, hab] at hm,
            fun hm => ⟨_, jD h0 (hu 1) (hu 2), rfl,
              _, jD h0 (hu 0) (jD h0 (hu 1) (hu 2)), rfl, hm⟩⟩
      have q1N : jc v0 (fun u : fV 3 => u 2 = xm (q1 π) (u 0) (u 1)) := j8 (qJ
          (j1 (jx hw 2)
            (j6 (j1 (jn hg0 3) (qe h0 0 1 2 3))))
          (j1 (qO h0.1 2 1)
            (q5 (j4 h0 hw (j6 (j1
              (jn hg0 4) (qe h0 0 1 3 4))))))) fun u _ => by
          dsimp only [xm]
          by_cases hex : ∃ b ∈ ZFSet.omega, pair (u 0) (pair (u 1) b) ∈ q1 π
          · rw [dif_pos hex]
            rcases choose_spec hex with ⟨hcw, hcg⟩; have hsv := (mem_sep.1 hgG).2.2.1
            exact ⟨fun h => h.elim (fun ⟨_, _, _, hg', hm⟩ =>
                hsv _ _ _ _ (by change _ = q1 π at hg'; rwa [hg'] at hm) hcg)
                (fun ⟨_, hn⟩ => elim (hn (let ⟨b, hb, hm⟩ := hex
                  ⟨b, hb, q1 π, hg0, rfl, hm⟩))),
              fun h => inl ⟨by rw [h]; exact hcw, q1 π, hg0, rfl, by
                change pair (u 0) (pair (u 1) (u 2)) ∈ q1 π; rw [h]; exact hcg⟩⟩
          · rw [dif_neg hex]
            exact ⟨fun h => h.elim (fun ⟨h1, _, _, hg', hm⟩ => elim (hex ⟨u 2, h1, by
                change _ = q1 π at hg'; rwa [hg'] at hm⟩)) (fun h => h.1),
              fun h => inr ⟨h, fun ⟨b, hb, _, _, hg', hm⟩ => hex ⟨b, hb, by
                change _ = q1 π at hg'; rwa [hg'] at hm⟩⟩⟩
      have fa : jc v0 (fun u : fV 2 =>
          (∀ i ∈ ZFSet.omega, ∀ a ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ t ∈ v0,
            pair (pair i (pair a b)) t ∈ u 0 ↔
            pair (pair i (pair (xm (q1 π) i a) b)) t ∈ u 1)) :=
        j8 (j9 h0 hw (j9 h0 hw
          (j9 h0 hw (jG (z8
            (j3 ![2, 3, 4, 5, 0] vi)
            (j4 h0 hw (j1 (j3 ![2, 3, 6] q1N)
              (j3 ![2, 6, 4, 5, 1] vi)))))))) fun _ _ =>
          forall₂_congr fun _ _ => forall₂_congr fun a ha => forall₂_congr fun _ _ =>
            forall₂_congr fun _ _ => iff_congr Iff.rfl
              ⟨fun ⟨_, _, hc, hm⟩ => hc ▸ hm, fun hm => ⟨xm (q1 π) _ a, (by
                  dsimp only [xm]; split_ifs with h
                  · exact (choose_spec h).1
                  · exact ha), rfl, hm⟩⟩
      have kn := j4 (k := 1) h0 hw (j4 h0 (qh n)
        (j1 (jm h0 1 2 0)
          (j4 h0 (qh n) (j1
            (j5 h0 1 3 hy0) (j3 ![3, 2] fa)))))
      refine jq.2 ⟨sep_subset, ja h0 (q2 h0 hw (qh n))
        (j8 (Q₂ := fun v : fV 1 =>
            ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, pair m p ∈ y ∧ v 0 = pair m (jA π p))
          kn fun v _ => by
        constructor
        · rintro ⟨m, hm, p', hp', hz', p, hp, hmp, kv⟩
          have q18 : p' = jA π p := by
            have hpP : p ∈ ji := jN.2 ⟨n, hp⟩
            refine ZFSet.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
            · rcases (qC.1 hp').2.2 w hw with ⟨i, _, a', b, t, ht, rfl⟩
              rcases (hπ.1 i).2 a' with ⟨a, rfl⟩; have ht0 := (jq.1 ht).2
              have h1 := (kv (j7 i) (j2 i) (j7 a) (j2 a)
                (j7 b) (j2 b) t ht0).2 (by rwa [zo])
              exact (jR hpP).2 ⟨i, a, b, t, h1, rfl⟩
            · rcases (jR hpP).1 hw with ⟨i, a, b, t, hm', rfl⟩
              have ht0 := (jh h0 (h0.2.1 p (h0.2.1 _ (qh n) p hp) _ hm')).2
              have h1 := (kv (j7 i) (j2 i) (j7 a) (j2 a)
                (j7 b) (j2 b) t ht0).1 hm'
              rwa [zo] at h1
          exact ⟨m, hm, p, hp, hmp, q18 ▸ hz'⟩
        · rintro ⟨m, hm, p, hp, hmp, hve⟩
          have hp' := yr hπ hp; have hpP : p ∈ ji := jN.2 ⟨n, hp⟩
          refine ⟨m, hm, jA π p, hp', hve, p, hp, hmp, fun iz hiz az haz bz hbz t _ => ?_⟩
          rcases jb.1 hiz with ⟨i, rfl⟩; rcases jb.1 haz with ⟨a, rfl⟩
          rcases jb.1 hbz with ⟨b, rfl⟩; rw [zo]
          refine ⟨fun hm' => (jR hpP).2 ⟨i, a, b, t, hm', rfl⟩, fun hm' => ?_⟩
          rcases (jR hpP).1 hm' with ⟨i', a', b', t', hm'', he⟩
          rcases pair_inj.1 he with ⟨hk, rfl⟩; rcases zY hk with ⟨rfl, ha', rfl⟩
          cases (hπ.1 i).1 ha'; exact hm''        )⟩
    refine ⟨y', hy', ZFSet.ext fun w => jI.trans (Iff.trans ?_ (qn hy').symm)⟩
    constructor
    · rintro ⟨σ, p, hσp, rfl⟩
      rcases (qn hy).1 hσp with ⟨m, hm, _, hp, hmp, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      have hp' := yr hπ hp
      exact ⟨m, hm, jA π p, hp', mem_sep.2
        ⟨pair_mem_prod.2 ⟨hm, hp'⟩, m, hm, p, hp, hmp, rfl⟩,
        by rw [z3]⟩
    · rintro ⟨m, hm, p', _, hmp', rfl⟩
      rcases (mem_sep.1 hmp').2 with ⟨m', _, p, hp, hmp, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      exact ⟨jg ∅ m, p, (qn hy).2 ⟨m, hm, p, hp, hmp, rfl⟩,
        by rw [z3]⟩
  have xG : ∀ n, yF n ∈ v0 ∧ kF 0 (yF n) ∧ zi (yF n) ∧ jl flG (yF n) = flR n := by
    intro n
    have hRn : yF n ∈ v0 := by
      have hR := j6 (k := 2) (j1
        (j6 (j1 (jn (qh n) 3)
          (j3 ![3, 0, 2] ku)))
        (qp h0 2 1 he0))
      have gR : ∀ y ∈ qz n, ∀ u, (y ⊆ ZFSet.omega.prod (flP n) ∧
            (∀ w ∈ u, ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, pair m p ∈ y ∧ w = pair (jg ∅ m) p) ∧
            ∀ m ∈ ZFSet.omega, ∀ p ∈ flP n, pair m p ∈ y → pair (jg ∅ m) p ∈ u) → u = qX y :=
        fun y hy u ⟨_, h1, h2⟩ => ZFSet.ext fun w => ⟨fun hw => (qn hy).2 (h1 w hw),
            fun hw => let ⟨m, hm, p, hp, hmp, hw'⟩ := (qn hy).1 hw
              hw' ▸ h2 m hm p hp hmp⟩
      rcases jH h0 (z5 n) hR (fun y hy z₁ _ z₂ _ h₁ h₂ => by
        rcases h₁ with ⟨u₁, _, ⟨P₁, _, hp₁, hs₁⟩, hz₁⟩
        rcases h₂ with ⟨u₂, _, ⟨P₂, _, hp₂, hs₂⟩, hz₂⟩; have hp₁' : P₁ = flP n := hp₁; subst hp₁'
        have hp₂' : P₂ = flP n := hp₂; subst hp₂'
        exact Eq.trans hz₁ (Eq.trans (congrArg (fun u => pair u ∅)
          ((gR y hy u₁ hs₁).trans (gR y hy u₂ hs₂).symm)) (Eq.symm hz₂))) with ⟨r, hr0, hr⟩
      have heq : r = yF n := ZFSet.ext fun z => (hr z).trans
        ⟨fun ⟨y, hy, _, u, _, ⟨Pz, _, hp, hs⟩, hz'⟩ => by
            have hp' : Pz = flP n := hp; subst hp'
            exact (x5 n z).2 ⟨y, hy, Eq.trans hz' (congrArg (fun t => pair t ∅) (gR y hy u hs))⟩,
          fun hz => by
            rcases (x5 n z).1 hz with ⟨y, hy, rfl⟩
            exact ⟨y, hy, jD h0 (xz hy) he0, qX y, xz hy, ⟨flP n, qh n, rfl, (jq.1 hy).1,
                fun _ hw => (qn hy).1 hw,
                fun m hm p hp hmp => (qn hy).2 ⟨m, hm, p, hp, hmp, rfl⟩⟩, rfl⟩⟩
      exact heq ▸ hr0
    have vB : kF 0 (yF n) := fun π hπ => by
      refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ (x5 n z).symm)
      constructor
      · rintro ⟨σ, p, hσp, rfl⟩
        rcases (x5 n _).1 hσp with ⟨y, hy, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
        rcases f7 hπ.1 hy with ⟨y', hy', hye⟩
        exact ⟨y', hy', by rw [hye, qU]⟩
      · rintro ⟨y', hy', rfl⟩
        rcases f7 (z4 hπ.1) hy' with ⟨y, hy, hye⟩
        refine ⟨qX y, ∅, (x5 n _).2 ⟨y, hy, rfl⟩, ?_⟩
        rw [← hye, zd, qU]
        have : (fun i a => π i (jK π i a)) = (fun _ a => a) :=
          funext fun i => funext fun a => qw hπ.1 i a
        rw [this, xE (w3 hy').1]
    have hhs : zi (yF n) := ql.2
      ⟨fun z hz => by rcases (x5 n z).1 hz with ⟨_, _, rfl⟩
                      exact ⟨_, ∅, rfl, qc.one_mem⟩,
        ⟨0, vB⟩, fun σ p hσp => by
          rcases (x5 n _).1 hσp with ⟨y, hy, he⟩; exact (pair_inj.1 he).1 ▸ (w3 hy).2⟩
    have hev : jl flG (yF n) = flR n := by
      refine ZFSet.ext fun x => jE.trans (Iff.trans ?_ (zT n).symm)
      constructor
      · rintro ⟨σ, _, _, hσp, rfl⟩
        rcases (x5 n _).1 hσp with ⟨y, hy, he⟩
        exact ⟨y, hy, by rw [(pair_inj.1 he).1]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨qX y, ∅, q6.one_in, (x5 n _).2 ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨hRn, vB, hhs, hev⟩
  refine ⟨fun n => ⟨yF n, (xG n).1, (xG n).2.2.1, (xG n).2.2.2⟩, ?_⟩
  have wh := (qi h0 he0).1
  have hup : jc v0 (fun w : fV 3 => w 2 = xi ∅ (w 0) (w 1)) := j8 (j6 (j1 (qp h0 0 3 he0)
      (j6 (j1 (qp h0 1 4 he0) (xX h0 3 4 2)))))
      fun w hw => ⟨fun ⟨a, _, ha, b, _, hb, hr⟩ => by
          change a = _ at ha; change b = _ at hb; change w 2 = _ at hr; rw [hr, ha, hb]; rfl,
        fun hr => ⟨_, jD h0 (hw 0) he0, rfl, _, jD h0 (hw 1) he0, rfl, hr⟩⟩
  have hpn : jc v0 (fun u : fV 3 => u 2 = zg ∅ (u 0) (u 1)) := j8 (j6 (j1 (j3 ![0, 0, 3] hup)
      (j6 (j1 (j3 ![0, 1, 4] hup) (j3 ![3, 4, 2] hup)))))
      fun u hu => ⟨fun ⟨a, _, ha, b, _, hb, hr⟩ => by
          change a = _ at ha; change b = _ at hb; change u 2 = _ at hr; rw [hr, ha, hb]; rfl,
        fun hr => ⟨_, xe h0 he0 (hu 0) (hu 0), rfl, _, xe h0 he0 (hu 0) (hu 1), rfl, hr⟩⟩
  have q0Q : jc v0 (fun u : fV 2 => ∃ P ∈ v0, pair (u 0) P ∈ wV ∧ (∀ z ∈ u 1, ∃ y ∈ v0, ∃ nn ∈ v0,
          (y ⊆ ZFSet.omega.prod P ∧ (∀ w ∈ nn, ∃ m ∈ ZFSet.omega, ∃ p ∈ P, pair m p ∈ y ∧
              w = pair (jg ∅ m) p) ∧
            ∀ m ∈ ZFSet.omega, ∀ p ∈ P, pair m p ∈ y → pair (jg ∅ m) p ∈ nn) ∧
          z = pair nn ∅) ∧
        ∀ y ∈ v0, y ⊆ ZFSet.omega.prod P → ∃ nn ∈ v0, (y ⊆ ZFSet.omega.prod P ∧
            (∀ w ∈ nn, ∃ m ∈ ZFSet.omega, ∃ p ∈ P, pair m p ∈ y ∧ w = pair (jg ∅ m) p) ∧
            ∀ m ∈ ZFSet.omega, ∀ p ∈ P, pair m p ∈ y → pair (jg ∅ m) p ∈ nn) ∧ pair nn ∅ ∈ u 1) :=
    j6 (j1 (j5 h0 0 2 y5)
      (j1
        (jr h0 1 (j6 (j6 (j1
          (j3 ![2, 4, 5] ku) (qp h0 5 3 he0)))))
        (jG (jp
          (j3 ![3, 2] (j8 (Q₂ := fun u : fV 2 => u 0 ⊆ ZFSet.omega.prod (u 1))
            (jr h0 0 (j4 h0 hw (jX h0 1 (jm h0 3 4 2))))
            fun u _ => ⟨fun h t ht => let ⟨a, ha, b, hb, he⟩ := h t ht
                (show t = pair a b from he) ▸ pair_mem_prod.2 ⟨ha, hb⟩,
              fun h t ht => let ⟨a, ha, b, hb, he⟩ := mem_prod.1 (h ht); ⟨a, ha, b, hb, he⟩⟩))
          (j6 (j1 (j3 ![2, 3, 4] ku)
            (j8 (Q₂ := fun w : fV 5 => pair (w 4) ∅ ∈ w 1) (j6 (j1 (qp h0 4 5 he0) (ju h0.1 5 1)))
              fun w hw => ⟨fun ⟨_, _, he, hm⟩ => (show _ = pair (w 4) ∅ from he) ▸ hm, fun hm =>
              ⟨_, jD h0 (hw 4) he0, rfl, hm⟩⟩)))))))
  have ui : ∀ n rn, (∃ P ∈ v0, pair (j7 n) P ∈ wV ∧ (∀ z ∈ rn, ∃ y ∈ v0, ∃ nn ∈ v0,
          (y ⊆ ZFSet.omega.prod P ∧ (∀ w ∈ nn, ∃ m ∈ ZFSet.omega, ∃ p ∈ P, pair m p ∈ y ∧
              w = pair (jg ∅ m) p) ∧
            ∀ m ∈ ZFSet.omega, ∀ p ∈ P, pair m p ∈ y → pair (jg ∅ m) p ∈ nn) ∧ z = pair nn ∅) ∧
        ∀ y ∈ v0, y ⊆ ZFSet.omega.prod P → ∃ nn ∈ v0, (y ⊆ ZFSet.omega.prod P ∧
            (∀ w ∈ nn, ∃ m ∈ ZFSet.omega, ∃ p ∈ P, pair m p ∈ y ∧ w = pair (jg ∅ m) p) ∧
            ∀ m ∈ ZFSet.omega, ∀ p ∈ P, pair m p ∈ y → pair (jg ∅ m) p ∈ nn) ∧
            pair nn ∅ ∈ rn) ↔ rn = yF n := by
    intro n rn
    have gR : ∀ y ∈ qz n, ∀ nn, (∀ w ∈ nn, ∃ m ∈ ZFSet.omega, ∃ p ∈ flP n, pair m p ∈ y ∧
          w = pair (jg ∅ m) p) →
        (∀ m ∈ ZFSet.omega, ∀ p ∈ flP n, pair m p ∈ y → pair (jg ∅ m) p ∈ nn) → nn = qX y :=
      fun y hy nn h1 h2 => ZFSet.ext fun w =>
        Iff.trans ⟨h1 w, fun ⟨m, hm, p, hp, hmp, he⟩ => he.symm ▸ h2 m hm p hp hmp⟩ (qn hy).symm
    constructor
    · rintro ⟨P, _, hP, h1, h2⟩
      cases zF.1 hP
      refine ZFSet.ext fun z => (Iff.trans (x5 n z) ⟨?_, ?_⟩).symm
      · rintro ⟨y, hy, rfl⟩
        rcases jq.1 hy with ⟨hys, hy0⟩; rcases h2 y hy0 hys with ⟨nn, _, ⟨_, ha, hb⟩, q4s⟩
        rwa [← gR y hy nn ha hb]
      · intro hzr
        rcases h1 z hzr with ⟨y, hy0, nn, _, ⟨hys, ha, hb⟩, hze⟩
        have hy : y ∈ qz n := jq.2 ⟨hys, hy0⟩
        exact ⟨y, hy, hze.trans (congrArg (fun t => pair t ∅) (gR y hy nn ha hb))⟩
    · rintro rfl
      refine ⟨flP n, qh n, zF.2 rfl, fun z hz => ?_, fun y hy0 hys => ?_⟩
      · rcases (x5 n z).1 hz with ⟨y, hy, rfl⟩
        exact ⟨y, (jq.1 hy).2, qX y, xz hy, ⟨(jq.1 hy).1, fun w hw => (qn hy).1 hw,
            fun m hm p hp hmp => (qn hy).2 ⟨m, hm, p, hp, hmp, rfl⟩⟩, rfl⟩
      · have hy : y ∈ qz n := jq.2 ⟨hys, hy0⟩
        have hn0 := xz hy
        exact ⟨qX y, hn0, ⟨hys, fun w hw => (qn hy).1 hw,
          fun m hm p hp hmp => (qn hy).2 ⟨m, hm, p, hp, hmp, rfl⟩⟩,
          (x5 n _).2 ⟨y, hy, rfl⟩⟩
  have hR := j6 (k := 2) (j1 (j3 ![0, 2] wh)
    (j6 (j1 (j3 ![0, 3] q0Q)
      (j6 (j1 (j3 ![2, 3, 4] hpn)
        (qp h0 4 1 he0))))))
  rcases jH h0 hw hR (fun k hk z₁ _ z₂ _ h₁ h₂ => by
    rcases jb.1 hk with ⟨n, rfl⟩; rcases h₁ with ⟨c₁, _, hc₁, r₁, _, hr₁, p₁, _, hp₁, hz₁⟩
    rcases h₂ with ⟨c₂, _, hc₂, r₂, _, hr₂, p₂, _, hp₂, hz₂⟩
    have hr₁' := (ui n r₁).1 hr₁; have hr₂' := (ui n r₂).1 hr₂
    change z₁ = pair p₁ ∅ at hz₁; change z₂ = pair p₂ ∅ at hz₂
    change p₁ = zg ∅ c₁ r₁ at hp₁; change p₂ = zg ∅ c₂ r₂ at hp₂
    change c₁ = jg ∅ (j7 n) at hc₁; change c₂ = jg ∅ (j7 n) at hc₂
    rw [hz₁, hz₂, hp₁, hp₂, hc₁, hc₂, hr₁', hr₂']) with ⟨rs, q4l, hrs⟩
  have wo : ∀ z, z ∈ rs ↔ ∃ n : ℕ, z = pair (zg ∅ (jg ∅ (j7 n)) (yF n)) ∅ := fun z =>
    (hrs z).trans ⟨fun ⟨k, hk, _, c, _, hc, r, _, hr, p, _, hp, hz⟩ => by
        rcases jb.1 hk with ⟨n, rfl⟩; have hr' := (ui n r).1 hr
        change z = pair p ∅ at hz; change p = zg ∅ c r at hp; change c = jg ∅ (j7 n) at hc
        exact ⟨n, by rw [hz, hp, hc, hr']⟩,
      fun ⟨n, hz⟩ => by
        subst hz; have hc0 := jy h0 he0 (jQ h0 n); have hr0 := (xG n).1
        have hp0 := vw h0 he0 hc0 hr0
        exact ⟨j7 n, j2 n, jD h0 hp0 he0,
          _, hc0, rfl, yF n, hr0, (ui n _).2 rfl, _, hp0, rfl, rfl⟩⟩
  have q0N : kF 0 rs := fun π hπ => by
    refine ZFSet.ext fun z => jI.trans (Iff.trans ?_ (wo z).symm)
    constructor
    · rintro ⟨σ, p, hσp, rfl⟩
      rcases (wo _).1 hσp with ⟨n, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
      exact ⟨n, by rw [kV, z3, (xG n).2.1 π hπ, qU]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ∅, (wo _).2 ⟨n, rfl⟩, by rw [kV, z3, (xG n).2.1 π hπ, qU]⟩
  have q2j : zi rs := ql.2
    ⟨fun z hz => by rcases (wo z).1 hz with ⟨_, rfl⟩; exact ⟨_, ∅, rfl, qc.one_mem⟩,
      ⟨0, q0N⟩, fun σ p hσp => by
        rcases (wo _).1 hσp with ⟨n, he⟩; exact (pair_inj.1 he).1 ▸ vr (z7 (j7 n)).2 (xG n).2.2.1⟩
  refine ⟨jl flG rs, ⟨rs, q4l, q2j, rfl⟩, fun z => jE.trans ?_⟩
  constructor
  · rintro ⟨σ, _, _, hσp, rfl⟩
    rcases (wo _).1 hσp with ⟨n, he⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
    rw [ka q6.one_in, js q6.one_in, (xG n).2.2.2]; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨_, ∅, q6.one_in, (wo _).2 ⟨n, rfl⟩, ?_⟩
    rw [ka q6.one_in, js q6.one_in, (xG n).2.2.2]
private theorem kS (n : ℕ) :
    ∃ g ∈ xj (n + 1), (∀ b : ℕ, ZFSet.omega.sep (fun m => pair (j7 b) m ∈ g) ∈ flR n) ∧
      ∀ r ∈ flR n, ∃ b : ℕ, ZFSet.omega.sep (fun m => pair (j7 b) m ∈ g) = r := by
  have h0 := jo; have he0 := jJ h0; have hw := jC h0
  let fd (b : ℕ) (y p : zZ) : zZ := insert (pair (qb n 0 b) y) p
  have uK : ∀ b {y p}, y ∈ qz n → p ∈ flP n → fd b y p ∈ flP (n + 1) := by
    intro b y p hy hp; rcases qC.1 hp with ⟨hfp, gX, hap⟩
    have hno : ∀ y', pair (qb n 0 b) y' ∉ p := fun y' hm => by
      rcases hap _ hm with ⟨i, hi, _, _, _, _, he⟩
      cases (zY (pair_inj.1 he).1).1; exact lt_irrefl n hi
    refine qC.2 ⟨(hfp.insert _).subset fun z hz => mem_insert_iff.1 hz,
      fun k y₁ y₂ h1 h2 => ?_, fun z hz => ?_⟩
    · rcases mem_insert_iff.1 h1 with he1 | h1 <;>
      rcases mem_insert_iff.1 h2 with he2 | h2
      · exact (pair_inj.1 (he1.trans he2.symm)).2
      · rcases pair_inj.1 he1 with ⟨hk, _⟩; exact elim (hno y₂ (hk ▸ h2))
      · rcases pair_inj.1 he2 with ⟨hk, _⟩; exact elim (hno y₁ (hk ▸ h1))
      · exact gX k y₁ y₂ h1 h2
    · rcases mem_insert_iff.1 hz with rfl | hz
      · exact ⟨n, Nat.lt_succ_self n, 0, b, y, hy, rfl⟩
      · rcases hap z hz with ⟨i, hi, r⟩; exact ⟨i, Nat.lt_succ_of_lt hi, r⟩
  have gc : ∀ b {y p}, y ∈ qz n → p ∈ flP n → (fd b y p ∈ uC (n + 1) ↔
        ({pair (qb n 0 b) y} : zZ) ∈ flG ∧ p ∈ uC n) := by
    intro b y p hy hp; have hc := uK b hy hp; have hs := qL hy (a := 0) (b := b)
    have q31 := gg (Nat.le_succ n) hp
    constructor
    · rintro ⟨hcG, _⟩
      exact ⟨q6.up hcG (jj.2 ⟨jN.2 ⟨n + 1, hc⟩, jN.2 ⟨n + 1, hs⟩, fun _ h =>
            mem_insert_iff.2 (inl (mem_singleton.1 h))⟩),
        q6.up hcG (jj.2 ⟨jN.2 ⟨n + 1, hc⟩,
          jN.2 ⟨n, hp⟩, fun _ h => mem_insert_iff.2 (inr h)⟩), hp⟩
    · rintro ⟨hsG, hpG, _⟩
      rcases (xZ (n + 1)).dir ⟨hsG, hs⟩ ⟨hpG, q31⟩ with ⟨r, q1Z, hrs, hrp⟩
      refine (xZ (n + 1)).up q1Z (jj.2 ⟨q1Z.2, hc, fun z hz => ?_⟩)
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact (jj.1 hrs).2.2 (mem_singleton.2 rfl)
      · exact (jj.1 hrp).2.2 hz
  have wh := (qi h0 he0).1
  have fx : ∃ D ∈ v0, ∀ c, c ∈ D ↔ ∃ b m, b ∈ ZFSet.omega ∧ m ∈ ZFSet.omega ∧
      c = jg ∅ (pair b m) := by
    rcases jH h0 (q2 h0 hw hw) wh
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm) with ⟨D, hD0, hD⟩
    refine ⟨D, hD0, fun c => (hD c).trans ?_⟩
    constructor
    · rintro ⟨bm, hbm, _, hc⟩
      rcases mem_prod.1 hbm with ⟨b, hb, m, hm, rfl⟩; exact ⟨b, m, hb, hm, hc⟩
    · rintro ⟨b, m, hb, hm, rfl⟩
      have hbm := pair_mem_prod.2 ⟨hb, hm⟩
      exact ⟨_, hbm, jy h0 he0 (h0.2.1 _ (q2 h0 hw hw) _ hbm), rfl⟩
  rcases fx with ⟨D, hD0, hD⟩
  have kn := j4 (k := 1) h0 hw (j4 h0 hw
    (j4 h0 (z5 n) (j4 h0 (qh n)
      (j1 (je h0 2 4 3)
        (j6 (j1 (jm h0 1 2 5)
          (j6 (j1 (j3 ![5, 6] wh)
            (j6 (j1 (jn he0 7)
              (j6 (j1 (jm h0 7 1 8)
                (j6 (j1 (jn (jQ h0 n) 9)
                  (j6 (j1 (jm h0 9 8 10)
                    (j6 (j1 (jm h0 10 3 11)
                      (j6 (j1
                        (j1 (ju h0.1 11 12)
                          (j1 (jL h0 4 12)
                            (jr h0 12 (qJ (qO h0.1 13 11)
                              (ju h0.1 13 4)))))
                        (jm h0 6 12 0)))))))))))))))))))))
  have q44 := ja h0 (q2 h0 hD0 (qh (n + 1))) kn
  set g := jl (uC (n + 1))
    ((D.prod (flP (n + 1))).sep fun z => _)
  have hgM : g ∈ xj (n + 1) := ⟨_, q44, trivial, rfl⟩
  have gM : ∀ (b : ℕ) (m : zZ), pair (j7 b) m ∈ g ↔ m ∈ ZFSet.omega ∧
        ∃ y ∈ qz n, ({pair (qb n 0 b) y} : zZ) ∈ flG ∧ ∃ p ∈ uC n, pair m p ∈ y := by
    intro b m; simp only [g, jE]
    constructor
    · rintro ⟨σ, q, f4, hσq, hev⟩
      rcases (mem_sep.1 hσq).2 with ⟨bz, hbw, mz, hmw, y, hy, p, hp, hmp,
        bm, _, hbm, c, _, hc, z0, _, hz0, ab, _, hab, zn, _, hzn, k, _, hk, e, _, he,
        q', _, ⟨hem, hps, hqa⟩, hzq⟩
      rcases pair_inj.1 hzq with ⟨hσe, rfl⟩; subst hσe
      rw [show σ = jg ∅ bm from hc, show bm = pair bz mz from hbm, js (xZ (n + 1)).one_in] at hev
      rcases pair_inj.1 hev with ⟨rfl, rfl⟩
      have hpe : e = pair (qb n 0 b) y := Eq.trans he (congrArg (fun u => pair u y)
          (Eq.trans hk (congrArg₂ pair hzn (Eq.trans hab (congrArg (fun u => pair u (j7 b))
            hz0)))))
      have hqe : q = fd b y p := ZFSet.ext fun w =>
        ⟨fun hw => mem_insert_iff.2 ((hqa w hw).imp (fun hw' => Eq.trans hw' hpe) id),
          fun hw => (mem_insert_iff.1 hw).elim
            (fun hw' => (Eq.trans hw' hpe.symm) ▸ hem) (fun hw' => hps hw')⟩
      rw [hqe, gc b hy hp] at f4; exact ⟨hmw, y, hy, f4.1, p, f4.2, hmp⟩
    · rintro ⟨hmw, y, hy, hsG, p, w8, hmp⟩
      have hq := uK b hy w8.2; have f4 := (gc b hy w8.2).2 ⟨hsG, w8⟩
      have q2y := jD h0 (jQ h0 b) (h0.2.1 _ hw m hmw); have hc0 := jy h0 he0 q2y
      have uG := jD h0 he0 (jQ h0 b); have hk0 := jD h0 (jQ h0 n) uG
      have q0U := jD h0 hk0 (jq.1 hy).2
      refine ⟨jg ∅ (pair (j7 b) m), fd b y p, f4, mem_sep.2 ⟨pair_mem_prod.2
          ⟨(hD _).2 ⟨j7 b, m, j2 b, hmw, rfl⟩, hq⟩,
          j7 b, j2 b, m, hmw, y, hy, p, w8.2, hmp,
          _, q2y, rfl, _, hc0, rfl, ∅, he0, rfl, _, uG, rfl, _, jQ h0 n, rfl,
          _, hk0, rfl, _, q0U, rfl, fd b y p, h0.2.1 _ (qh (n + 1)) _ hq,
          ⟨mem_insert_iff.2 (inl rfl), fun _ h => mem_insert_iff.2 (inr h),
            fun _ h => mem_insert_iff.1 h⟩, rfl⟩,
        js (xZ (n + 1)).one_in _⟩
  have gW : ∀ (b : ℕ) {y : zZ}, y ∈ qz n → ({pair (qb n 0 b) y} : zZ) ∈ flG →
      ZFSet.omega.sep (fun m => pair (j7 b) m ∈ g) = jl flG (qX y) := by
    intro b y hy hsG; rw [(zW hy).2]
    refine ZFSet.ext fun m => mem_sep.trans (Iff.trans ?_ mem_sep.symm)
    refine and_congr_right fun hmw => ⟨fun hm => ?_, fun ⟨p, w8, hmp⟩ =>
      (gM b m).2 ⟨hmw, y, hy, hsG, p, w8, hmp⟩⟩
    rcases (gM b m).1 hm with ⟨_, y', _, q4j, p, w8, hmp⟩
    rcases q6.dir hsG q4j with ⟨r, hrG, hr1, hr2⟩
    have hye : y' = y := (q8.1 (q6.sub r hrG)).2.1 _ _ _
      ((jj.1 hr2).2.2 (mem_singleton.2 rfl))
      ((jj.1 hr1).2.2 (mem_singleton.2 rfl))
    exact ⟨p, w8, hye ▸ hmp⟩
  rcases w1 n with ⟨fg, uq⟩
  refine ⟨g, hgM, fun b => ?_, fun r hr => ?_⟩
  · rcases fg b with ⟨y, hy, hsG⟩
    rw [gW b hy hsG]; exact (zT n).2 ⟨y, hy, rfl⟩
  · rcases (zT n).1 hr with ⟨y, hy, rfl⟩
    rcases uq y hy with ⟨b, hsG⟩; exact ⟨b, gW b hy hsG⟩
private theorem kC (n : ℕ) : v0 ⊆ xj n := fun x hx => ⟨jg ∅ x, jy jo (jJ jo) hx, trivial,
    js (xZ n).one_in x⟩
private theorem xH : v0 ⊆ flM := fun x hx => ⟨jg ∅ x, jy jo (jJ jo) hx, (z7 x).2, js q6.one_in x⟩
private theorem kl {n : ℕ} {x : zZ} :
    x ∈ flR n ↔ x ⊆ ZFSet.omega ∧ x ∈ xj n :=
  jq
private theorem qN : (∅ : zZ) ≠ {∅} := fun h =>
  notMem_empty ∅ (by have hm : (∅ : zZ) ∈ ({∅} : zZ) := mem_singleton.2 rfl; rwa [← h] at hm)
private def qV (b : Bool) : zZ := if b then {∅} else ∅
private theorem zr (b : Bool) : qV b ∈ zfTwo := by
  cases b <;> simp [qV, zfTwo]
private theorem ya {z : zZ} : z ∈ zfTwo ↔ ∃ b : Bool, z = qV b := by
  simp only [zfTwo, mem_insert_iff, mem_singleton]
  exact ⟨fun h => h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩),
    fun ⟨b, hb⟩ => by cases b <;> simp [qV] at hb <;> simp [hb]⟩
private theorem kt {b₁ b₂ : Bool} (h : qV b₁ = qV b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [qV] at h ⊢
  · exact qN h
  · exact qN h.symm
private def xs : lB → ℕ
  | [] => 0
  | false :: l => 2 * xs l + 1
  | true :: l => 2 * xs l + 2
private def wq : ℕ → lB
  | 0 => []
  | n + 1 => (if n % 2 = 0 then false else true) :: wq (n / 2)
termination_by n => n
private theorem v7 : wq 0 = [] := by unfold wq; rfl
private theorem wO (n : ℕ) :
    wq (n + 1) = (if n % 2 = 0 then false else true) :: wq (n / 2) := by
  conv_lhs => unfold wq
private theorem yJ : ∀ l : lB, wq (xs l) = l
  | [] => v7
  | false :: l => by
    rw [xs, wO, if_pos (by omega : 2 * xs l % 2 = 0), show 2 * xs l / 2 = xs l by omega, yJ l]
  | true :: l => by
    rw [xs, show 2 * xs l + 2 = (2 * xs l + 1) + 1 by omega, wO,
      if_neg (by omega : (2 * xs l + 1) % 2 ≠ 0),
      show (2 * xs l + 1) / 2 = xs l by omega, yJ l]
private theorem ur (c : ℕ) : xs (wq c) = c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => rw [v7]; rfl
    | succ n =>
      rw [wO]
      by_cases h : n % 2 = 0
      · rw [if_pos h, xs, ih (n / 2) (by omega)]; omega
      · rw [if_neg h, xs, ih (n / 2) (by omega)]; omega
private def jk (l : lB) : ℕ := xs l.reverse
private def zl (c : ℕ) : lB := (wq c).reverse
private theorem fL : jk [] = 0 := rfl
private theorem k3 (l : lB) (b : Bool) :
    jk (l ++ [b]) = 2 * jk l + if b then 2 else 1 := by
  cases b <;> simp [jk, xs]
private theorem zu (l : lB) : zl (jk l) = l := by
  simp [zl, jk, yJ]
private theorem jM (c : ℕ) : jk (zl c) = c := by
  simp [zl, jk, ur]
private theorem xT {l₁ l₂ : lB} (h : jk l₁ = jk l₂) : l₁ = l₂ := by
  rw [← zu l₁, h, zu]
private def qB (l : lB) : zZ := range fun i : Fin l.length => pair (j7 i.1) (qV (l.get i))
private theorem qr {l : lB} {z : zZ} :
    z ∈ qB l ↔ ∃ i : Fin l.length, z = pair (j7 i.1) (qV (l.get i)) := by
  simp only [qB, mem_range]; exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
private theorem gi : qB [] = ∅ :=
  ZFSet.ext fun z => ⟨fun hz => let ⟨i, _⟩ := qr.1 hz; Fin.elim0 i,
    fun hz => elim (notMem_empty z hz)⟩
private theorem xW (l : lB) (b : Bool) :
    qB (l ++ [b]) = snocSeq (j7 l.length) (qB l) (qV b) := by
  refine ZFSet.ext fun z => qr.trans ?_
  simp only [snocSeq, mem_insert_iff, qr]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    simp only [length_append, List.length_singleton] at hi
    rcases lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · refine inr ⟨⟨i, hlt⟩, congrArg (fun x => pair (j7 i) (qV x)) ?_⟩
      simp [getElem_append_left hlt]
    · refine inl (congrArg (fun x => pair (j7 l.length) (qV x)) ?_)
      simp
  · rintro (rfl | ⟨⟨i, hlt⟩, rfl⟩)
    · refine ⟨⟨l.length, by simp⟩, congrArg (fun x => pair (j7 l.length) (qV x)) ?_⟩
      simp
    · refine ⟨⟨i, by simp; omega⟩, congrArg (fun x => pair (j7 i) (qV x)) ?_⟩
      simp [getElem_append_left hlt]
private theorem zf (l : lB) : IsBinSeqOfLen (j7 l.length) (qB l) := by
  refine ⟨ys _, fun z hz => ?_, fun x hx => ?_⟩
  · rcases qr.1 hz with ⟨i, rfl⟩
    exact pair_mem_prod.2 ⟨jS.2 i.2, zr _⟩
  · rcases z2.1 hx with ⟨i, hi, rfl⟩
    refine ⟨qV (l.get ⟨i, hi⟩), qr.2 ⟨⟨i, hi⟩, rfl⟩, fun y hy => ?_⟩
    rcases qr.1 hy with ⟨j, he⟩; rcases pair_inj.1 he with ⟨hij, rfl⟩
    exact congrArg (fun k : Fin l.length => qV (l.get k)) (Fin.ext (jF.1 hij).symm)
private theorem qA {n : ℕ} {t : zZ} (ht : IsBinSeqOfLen (j7 n) t) :
    ∃ l : lB, l.length = n ∧ t = qB l := by
  classical
  let l : lB := List.ofFn fun i : Fin n => if pair (j7 i.1) {∅} ∈ t then true else false
  refine ⟨l, List.length_ofFn, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rcases mem_prod.1 (ht.2.1 hz) with ⟨x, hx, y, hy, rfl⟩
    rcases z2.1 hx with ⟨i, hi, rfl⟩; rcases ya.1 hy with ⟨b, rfl⟩
    refine qr.2 ⟨⟨i, by simp [l, hi]⟩, congrArg (pair (j7 i)) ?_⟩
    simp only [l, get_eq_getElem, List.getElem_ofFn]
    cases b
    · have hn : pair (j7 i) {∅} ∉ t := fun h1 => qN ((ht.2.2 _ hx).unique hz h1)
      simp [hn, qV]
    · simp [qV] at hz; simp [hz, qV]
  · rcases qr.1 hz with ⟨⟨i, hi⟩, rfl⟩
    have hi' : i < n := by simpa [l] using hi
    simp only [l, get_eq_getElem, List.getElem_ofFn]
    by_cases h1 : pair (j7 i) {∅} ∈ t
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      rcases (ht.2.2 (j7 i) (jS.2 hi')).exists with ⟨y, hyt⟩
      rcases ya.1 (pair_mem_prod.1 (ht.2.1 hyt)).2 with ⟨b, rfl⟩
      cases b
      · exact hyt
      · exact elim (h1 hyt)
private theorem zH {l₁ l₂ : lB} :
    qB l₁ ⊆ qB l₂ ↔ l₁ <+: l₂ := by
  constructor
  · intro h
    have w6 : l₁.length ≤ l₂.length := by
      by_contra hlt
      rcases qr.1 (h (qr.2 ⟨⟨l₂.length, by omega⟩, rfl⟩)) with ⟨⟨j, hj⟩, he⟩
      have hje : l₂.length = j := jF.1 (pair_inj.1 he).1; omega
    refine ⟨l₂.drop l₁.length, ext_getElem (by simp [w6]) fun i h1 h2 => ?_⟩
    by_cases hi : i < l₁.length
    · rw [getElem_append_left hi]
      rcases qr.1 (h (qr.2 ⟨⟨i, hi⟩, rfl⟩)) with ⟨j, he⟩; rcases pair_inj.1 he with ⟨hij, hb⟩
      cases jF.1 hij
      exact kt hb
    · rw [getElem_append_right (le_of_not_lt hi), getElem_drop]; congr 1; omega
  · rintro ⟨t, rfl⟩ z hz
    rcases qr.1 hz with ⟨⟨i, hi⟩, rfl⟩
    refine qr.2 ⟨⟨i, by simp; omega⟩, congrArg (fun x => pair (j7 i) (qV x)) ?_⟩
    simp [getElem_append_left hi]
private theorem wG {l₁ l₂ : lB} (h : qB l₁ = qB l₂) : l₁ = l₂ := by
  have h1 := zH.1 h.subset; have h2 := zH.1 h.symm.subset
  exact List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le)
private theorem yv (l : lB) {m : ℕ} (hm : m ≤ l.length) :
    restrictSeq (qB l) (j7 m) = qB (l.take m) := by
  refine ZFSet.ext fun z => ?_
  simp only [restrictSeq, mem_sep, qr]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, rfl⟩, ξ, hξ, b, _, he⟩
    cases (pair_inj.1 he).1
    have him := jS.1 hξ
    refine ⟨⟨i, by simp [him, hi]⟩, congrArg (fun x => pair (j7 i) (qV x)) ?_⟩
    simp
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have him : i < m := by simp at hi; omega
    have hil : i < l.length := lt_of_lt_of_le him hm
    refine ⟨⟨⟨i, hil⟩, congrArg (fun x => pair (j7 i) (qV x)) (by simp)⟩,
      j7 i, jS.2 him, _, zr _, rfl⟩
private theorem yp {N : sZ} (hN : IsTransitiveZFModel N)
    {B : zZ} (hB : B ∈ N) (f : eZ) (hfB : ∀ n, f n ∈ B)
    (gp : zZ → zZ → zZ → Prop)
    (ux : jc N (fun v : fV 3 => gp (v 0) (v 1) (v 2)))
    (q06 : ∀ n y, y ∈ B → (gp (j7 n) (f n) y ↔ y = f (n + 1))) :
    ∃ R ∈ N, ∀ z, z ∈ R ↔ ∃ n : ℕ, z = pair (j7 n) (f n) := by
  have hw := jC hN; have k4 := q2 hN hw hB; have hP := z9 hN k4
  have hf0 : f 0 ∈ N := hN.2.1 B hB _ (hfB 0)
  let k5 (L : zZ) : Prop := pair ∅ (f 0) ∈ L ∧ ∀ k ∈ ZFSet.omega, ∀ y ∈ B, pair k y ∈ L →
      ∀ y' ∈ B, gp k y y' → pair (insert k k) y' ∈ L
  have vf : jc N (fun v : fV 2 => v 1 = insert (v 0) (v 0)) :=
    j8 (j1 (j1 (ju hN.1 0 1) (jL hN 0 1))
      (jr hN 1 (qJ (qO hN.1 2 0) (ju hN.1 2 0)))) fun v _ =>
      ⟨fun ⟨⟨hm, hs⟩, ha⟩ => ZFSet.ext fun z => ⟨fun hz => mem_insert_iff.2 (ha z hz), fun hz =>
        (mem_insert_iff.1 hz).elim (fun h => h ▸ hm) (fun h => hs h)⟩,
        fun h => ⟨⟨h ▸ mem_insert_iff.2 (inl rfl), fun _ hz => h ▸ mem_insert_iff.2 (inr hz)⟩,
          fun _ hz => mem_insert_iff.1 (h ▸ hz)⟩⟩
  have uE : jc N (fun v : fV 1 => k5 (v 0)) := j8 (j1
      (kj (jD hN (jJ hN) hf0) 0)
      (j9 hN hw (j9 hN hB
        (jp (je hN 1 2 0)
          (j9 hN hB (jp (j3 ![1, 2, 3] ux)
            (j6 (j1 (j3 ![1, 4] vf)
              (je hN 4 3 0))))))))) fun v _ =>
      and_congr_right fun _ => forall₂_congr fun k hk => forall₂_congr fun _ _ =>
        imp_congr_right fun _ => forall₂_congr fun y' _ => imp_congr_right fun _ =>
          have hkN := hN.2.1 _ hw k hk
          ⟨fun ⟨s, _, hs, hm⟩ => (show s = insert k k from hs) ▸ hm, fun hm => ⟨insert k k, by
              have hu := kG hN (q0 hN hkN) hkN
              rwa [show ({k} : zZ) ∪ k = insert k k from
                ZFSet.ext fun z => by simp] at hu, rfl, hm⟩⟩
  have q1W := ja hN k4
    (j9 hN hP (jp (j3 ![1] uE) (ju hN.1 0 1)))
  set R := (ZFSet.omega.prod B).sep
    (fun z => ∀ L ∈ xc N (ZFSet.omega.prod B), k5 L → z ∈ L)
  have hRN : R ∈ N := q1W; have hRP : R ∈ xc N (ZFSet.omega.prod B) := jq.2 ⟨sep_subset, hRN⟩
  have vm : k5 R := ⟨mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 0, hfB 0⟩, fun L _ hL => hL.1⟩,
      fun k hk y hy hky y' hy' hst => by
        rcases jb.1 hk with ⟨n, rfl⟩
        exact mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 (n + 1), hy'⟩,
          fun L hLP hL => hL.2 _ hk y hy ((mem_sep.1 hky).2 L hLP hL) y' hy' hst⟩⟩
  have vV : ∀ n : ℕ, pair (j7 n) (f n) ∈ R := fun n => by
    induction n with
    | zero => exact vm.1
    | succ n ih =>
      exact vm.2 _ (j2 n) _ (hfB n) ih _ (hfB (n + 1))
        ((q06 n _ (hfB (n + 1))).2 rfl)
  have fz : ∀ n : ℕ, ∀ y, pair (j7 n) y ∈ R → y = f n := fun n => by
    induction n with
    | zero =>
      intro y hy
      by_contra hne
      have q3s := hN.2.1 R hRN _ hy
      let L' := R.sep (fun v => ¬ v = pair ∅ y)
      have q0v : L' ∈ N := ja hN hRN (q5 (jn q3s 0))
      have uU : L' ∈ xc N (ZFSet.omega.prod B) :=
        jq.2 ⟨fun _ hz => (mem_sep.1 (mem_sep.1 hz).1).1, q0v⟩
      have fi : k5 L' := ⟨mem_sep.2 ⟨vm.1, fun he => hne (pair_inj.1 he).2.symm⟩,
          fun k hk w hw hkw y' hy' hst => mem_sep.2
            ⟨vm.2 k hk w hw (mem_sep.1 hkw).1 y' hy' hst, fun he =>
              notMem_empty k ((pair_inj.1 he).1 ▸ mem_insert_iff.2 (inl rfl))⟩⟩
      exact (mem_sep.1 ((mem_sep.1 hy).2 L' uU fi)).2 rfl
    | succ n ih =>
      intro y hy
      by_contra hne
      have hzN := hN.2.1 R hRN _ hy
      let L' := R.sep (fun v => ¬ v = pair (j7 (n + 1)) y)
      have q0v : L' ∈ N := ja hN hRN (q5 (jn hzN 0))
      have uU : L' ∈ xc N (ZFSet.omega.prod B) :=
        jq.2 ⟨fun _ hz => (mem_sep.1 (mem_sep.1 hz).1).1, q0v⟩
      have fi : k5 L' := ⟨mem_sep.2 ⟨vm.1, fun he => notMem_empty (j7 n)
              ((pair_inj.1 he).1.symm ▸ mem_insert_iff.2 (inl rfl))⟩,
          fun k hk w hw hkw y' hy' hst => mem_sep.2
            ⟨vm.2 k hk w hw (mem_sep.1 hkw).1 y' hy' hst, fun he => by
              rcases jb.1 hk with ⟨j, rfl⟩; rcases pair_inj.1 he with ⟨hkj, rfl⟩
              cases Nat.succ.inj (jF.1 hkj)
              cases ih w (mem_sep.1 hkw).1
              exact hne ((q06 n y' hy').1 hst)⟩⟩
      exact (mem_sep.1 ((mem_sep.1 hy).2 L' uU fi)).2 rfl
  refine ⟨R, hRN, fun z => ⟨fun hz => ?_, fun ⟨n, h⟩ => h ▸ vV n⟩⟩
  rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨k, hk, y, _, rfl⟩; rcases jb.1 hk with ⟨n, rfl⟩
  exact ⟨n, congrArg (pair (j7 n)) (fz n y hz)⟩
private theorem zx {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j : Fin k) : jc N (fun v : fV k => v j = insert (v i) (v i)) :=
  j8 (j1 (j1 (ju hN.1 i j) (jL hN i j))
    (jr hN j (qJ (qO hN.1 (last k) i.castSucc)
      (ju hN.1 (last k) i.castSucc)))) fun v _ =>
    ⟨fun ⟨⟨hm, hs⟩, ha⟩ => ZFSet.ext fun z => ⟨fun hz => mem_insert_iff.2
      (by simpa using ha z hz),
      fun hz => (mem_insert_iff.1 hz).elim (fun h => h ▸ hm) (fun h => hs h)⟩,
      fun h => ⟨⟨by rw [h]; exact mem_insert_iff.2 (inl rfl),
        fun _ hz => by rw [h]; exact mem_insert_iff.2 (inr hz)⟩,
        fun z hz => by simpa using mem_insert_iff.1 (show z ∈ insert (v i) (v i) from h ▸ hz)⟩⟩
private theorem kr {N : sZ} (hN : IsTransitiveZFModel N)
    {x : zZ} (hx : x ∈ N) : insert x x ∈ N := by
  have hu := kG hN (q0 hN hx) hx
  rwa [show ({x} : zZ) ∪ x = insert x x from ZFSet.ext fun z => by simp] at hu
private theorem kD :
    ∃ s0 s1 : zZ, s0 ∈ v0 ∧ s1 ∈ v0 ∧ (∀ z, z ∈ s0 ↔ ∃ u : lB,
        z = pair (j7 (jk u)) (j7 (jk (u ++ [false])))) ∧
      (∀ z, z ∈ s1 ↔ ∃ u : lB, z = pair (j7 (jk u)) (j7 (jk (u ++ [true])))) := by
  have h0 := jo; have hw := jC h0
  rcases yp h0 hw (fun n => j7 (2 * n)) (fun n => j2 _)
    (fun _ y y' => y' = insert (insert y y) (insert y y))
    (j8 (j6 (j1 (zx h0 1 3) (zx h0 3 2)))
      fun v hv => ⟨fun ⟨s, _, hs, hy⟩ => Eq.trans (hy : v 2 = insert s s) (congrArg (fun t =>
        insert t t) (hs : s = insert (v 1) (v 1))),
        fun hy => ⟨_, kr h0 (hv 1), rfl, hy⟩⟩)
    (fun n _ _ => by simp [j7, show 2 * (n + 1) = 2 * n + 2 by omega]) with ⟨dbl, q2d, fp⟩
  have hmk : ∀ b : Bool, ∃ sb ∈ v0, ∀ z, z ∈ sb ↔ ∃ c : ℕ,
      z = pair (j7 c) (j7 (2 * c + if b then 2 else 1)) := fun b => by
    let q1I : jc v0 (fun v : fV 2 =>
        v 1 = if b then insert (insert (v 0) (v 0)) (insert (v 0) (v 0)) else insert (v 0) (v 0))
          := by
      cases b
      · exact zx h0 0 1
      · exact j8 (j6 (j1 (zx h0 0 2) (zx h0 2 1)))
          fun v hv => ⟨fun ⟨s, _, hs, hy⟩ =>
              Eq.trans (hy : v 1 = insert s s) (congrArg (fun t => insert t t) (hs : s = insert (v
                0) (v 0))),
            fun hy => ⟨_, kr h0 (hv 0), rfl, hy⟩⟩
    have hsb := ja h0 (q2 h0 hw hw)
      (j4 h0 hw (j4 h0 hw
        (j1 (jm h0 1 2 0)
          (j4 h0 hw (j1 (j5 h0 1 3 q2d)
            (j3 ![3, 2] q1I))))))
    refine ⟨_, hsb, fun z => mem_sep.trans ⟨fun ⟨_, c, _, c', _, he, d, _, hcd, hd⟩ => ?_,
      fun ⟨c, hze⟩ => ?_⟩⟩
    · rcases (fp _).1 hcd with ⟨n, hn⟩
      rcases pair_inj.1 hn with ⟨rfl, rfl⟩
      refine ⟨n, Eq.trans he (congrArg (pair (j7 n)) (Eq.trans hd ?_))⟩
      cases b <;> rfl
    · subst hze
      refine ⟨pair_mem_prod.2 ⟨j2 c, j2 _⟩, j7 c, j2 c, _, j2 _, rfl,
        j7 (2 * c), j2 _, (fp _).2 ⟨c, rfl⟩, ?_⟩
      cases b <;> rfl
  rcases hmk false with ⟨s0, hs0, h0i⟩; rcases hmk true with ⟨s1, hs1, h1i⟩
  exact ⟨s0, s1, hs0, hs1,
    fun z => (h0i z).trans ⟨fun ⟨c, h⟩ => ⟨zl c, by simpa [k3, jM] using h⟩,
      fun ⟨u, h⟩ => ⟨jk u, by simpa [k3] using h⟩⟩,
    fun z => (h1i z).trans ⟨fun ⟨c, h⟩ => ⟨zl c, by simpa [k3, jM] using h⟩,
      fun ⟨u, h⟩ => ⟨jk u, by simpa [k3] using h⟩⟩⟩
private def x7 : zZ := choose kD
private def xC : zZ := choose (choose_spec kD)
private theorem z1 : x7 ∈ v0 := (choose_spec (choose_spec kD)).1
private theorem zk : xC ∈ v0 := (choose_spec (choose_spec kD)).2.1
private theorem zB {z : zZ} : z ∈ x7 ↔ ∃ u : lB, z = pair (j7 (jk u)) (j7 (jk (u ++ [false]))) :=
  (choose_spec (choose_spec kD)).2.2.1 z
private theorem xa {z : zZ} : z ∈ xC ↔ ∃ u : lB, z = pair (j7 (jk u)) (j7 (jk (u ++ [true]))) :=
  (choose_spec (choose_spec kD)).2.2.2 z
private theorem q4 {u : lB} {b : Bool} {x : zZ} :
    pair (j7 (jk u)) x ∈ (if b then xC else x7) ↔ x = j7 (jk (u ++ [b])) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zB]
    exact ⟨fun ⟨u', h⟩ => by
        rcases pair_inj.1 h with ⟨hu, rfl⟩; rw [xT (jF.1 hu)],
      fun h => ⟨u, h ▸ rfl⟩⟩
  · simp only [↓reduceIte, xa]
    exact ⟨fun ⟨u', h⟩ => by
        rcases pair_inj.1 h with ⟨hu, rfl⟩; rw [xT (jF.1 hu)],
      fun h => ⟨u, h ▸ rfl⟩⟩
private theorem y3 {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N)
    {B : zZ} (hB : B ∈ N) (f : lB → zZ) (hfB : ∀ u, f u ∈ B)
    (Step0 Step1 : zZ → zZ → zZ → Prop)
    (hS0 : jc N (fun v : fV 3 => Step0 (v 0) (v 1) (v 2)))
    (hS1 : jc N (fun v : fV 3 => Step1 (v 0) (v 1) (v 2)))
    (gZ : ∀ u y, y ∈ B → (Step0 (j7 (jk u)) (f u) y ↔ y = f (u ++ [false])))
    (gY : ∀ u y, y ∈ B → (Step1 (j7 (jk u)) (f u) y ↔ y = f (u ++ [true]))) :
    ∃ R ∈ N, ∀ z, z ∈ R ↔ ∃ u : lB, z = pair (j7 (jk u)) (f u) := by
  have hw := jC hN; have k4 := q2 hN hw hB; have hP := z9 hN k4; have fW := hv z1
  have g6 := hv zk
  let k5 (L : zZ) : Prop := pair ∅ (f []) ∈ L ∧ ∀ c ∈ ZFSet.omega, ∀ y ∈ B, pair c y ∈ L →
      ∀ c' ∈ ZFSet.omega, ∀ y' ∈ B, ((pair c c' ∈ x7 ∧ Step0 c y y') ∨
         (pair c c' ∈ xC ∧ Step1 c y y')) → pair c' y' ∈ L
  have uE : jc N (fun v : fV 1 => k5 (v 0)) := j1 (kj (jD hN (jJ hN) (hN.2.1 B hB _ (hfB []))) 0)
      (j9 hN hw (j9 hN hB
        (jp (je hN 1 2 0)
          (j9 hN hw (j9 hN hB
            (jp (qJ
              (j1 (j5 hN 1 3 fW) (j3 ![1, 2, 4] hS0))
              (j1 (j5 hN 1 3 g6) (j3 ![1, 2, 4] hS1)))
              (je hN 3 4 0)))))))
  have hRN := ja hN k4
    (j9 hN hP (jp (j3 ![1] uE) (ju hN.1 0 1)))
  set R := (ZFSet.omega.prod B).sep
    (fun z => ∀ L ∈ xc N (ZFSet.omega.prod B), k5 L → z ∈ L)
  have vm : k5 R := ⟨mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 0, hfB []⟩, fun _ _ hL => hL.1⟩,
      fun c hc y hy hcy c' hc' y' hy' hst => mem_sep.2
        ⟨pair_mem_prod.2 ⟨hc', hy'⟩,
          fun L hLP hL => hL.2 c hc y hy ((mem_sep.1 hcy).2 L hLP hL) c' hc' y' hy' hst⟩⟩
  have vV : ∀ u : lB, pair (j7 (jk u)) (f u) ∈ R := fun u => by
    induction u using List.reverseRecOn with
    | nil => exact vm.1
    | append_singleton u b ih =>
      refine vm.2 _ (j2 _) _ (hfB u) ih _ (j2 _) _ (hfB _) ?_
      cases b
      · exact inl ⟨zB.2 ⟨u, rfl⟩, (gZ u _ (hfB _)).2 rfl⟩
      · exact inr ⟨xa.2 ⟨u, rfl⟩, (gY u _ (hfB _)).2 rfl⟩
  have fz : ∀ c : ℕ, ∀ y, pair (j7 c) y ∈ R → y = f (zl c) := fun c => by
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro y hy
      by_contra hne
      have hzN := hN.2.1 R hRN _ hy
      let L' := R.sep (fun v => ¬ v = pair (j7 c) y)
      have uU : L' ∈ xc N (ZFSet.omega.prod B) :=
        jq.2 ⟨fun _ hz => (mem_sep.1 (mem_sep.1 hz).1).1, ja hN hRN (q5 (jn hzN 0))⟩
      have fi : k5 L' := ⟨mem_sep.2 ⟨vm.1, fun he => by
            rcases pair_inj.1 he with ⟨hc0, rfl⟩
            have q48 : c = 0 := (jF.1 (show j7 0 = j7 c from hc0)).symm
            subst q48; exact hne (by simp [zl, v7])⟩,
          fun k hk w hw hkw k' hk' y' hy' hst => mem_sep.2
            ⟨vm.2 k hk w hw (mem_sep.1 hkw).1 k' hk' y' hy' hst, fun he => by
              rcases pair_inj.1 he with ⟨rfl, rfl⟩
              rcases hst with ⟨hs, hsp⟩ | ⟨hs, hsp⟩
              · rcases zB.1 hs with ⟨u, hu⟩
                rcases pair_inj.1 hu with ⟨rfl, hcu⟩; have hce := jF.1 hcu
                have hlt : jk u < c := by rw [hce, k3]; split_ifs <;> omega
                have hwu := ih _ hlt w (mem_sep.1 hkw).1; rw [zu] at hwu; subst hwu
                have q0F := (gZ u y' hy').1 hsp; rw [hce, zu] at hne; exact hne q0F
              · rcases xa.1 hs with ⟨u, hu⟩
                rcases pair_inj.1 hu with ⟨rfl, hcu⟩; have hce := jF.1 hcu
                have hlt : jk u < c := by rw [hce, k3]; split_ifs <;> omega
                have hwu := ih _ hlt w (mem_sep.1 hkw).1; rw [zu] at hwu; subst hwu
                have q0F := (gY u y' hy').1 hsp; rw [hce, zu] at hne; exact hne q0F⟩⟩
      exact (mem_sep.1 ((mem_sep.1 hy).2 L' uU fi)).2 rfl
  refine ⟨R, hRN, fun z => ⟨fun hz => ?_, fun ⟨u, h⟩ => h ▸ vV u⟩⟩
  rcases mem_prod.1 (mem_sep.1 hz).1 with ⟨k, hk, y, _, rfl⟩; rcases jb.1 hk with ⟨c, rfl⟩
  exact ⟨zl c, by rw [jM, fz c y hz]⟩
private def qf : zZ := (wM (ZFSet.omega.prod zfTwo)).sep fun t => IsBinSeqLt ZFSet.omega t
private theorem qx {t : zZ} :
    t ∈ qf ↔ ∃ l : lB, t = qB l := by
  simp only [qf, mem_sep, y1]
  constructor
  · rintro ⟨_, α, hα, ht⟩
    rcases jb.1 hα with ⟨n, rfl⟩; rcases qA ht with ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    have hb := zf l
    refine ⟨⟨fun z hz => ?_, ?_⟩, j7 l.length, j2 _, hb⟩
    · rcases mem_prod.1 (hb.2.1 hz) with ⟨x, hx, y, hy, rfl⟩
      rcases z2.1 hx with ⟨i, _, rfl⟩; exact pair_mem_prod.2 ⟨j2 i, hy⟩
    · refine ((finRange l.length).map
        (fun i => pair (j7 i.1) (qV (l.get i)))).finite_toSet.subset fun z hz => ?_
      rcases qr.1 hz with ⟨i, rfl⟩
      show _ ∈ List.map _ (finRange l.length); exact mem_map.2 ⟨i, mem_finRange i, rfl⟩
private theorem kR {t : zZ} :
    t ∈ qf ↔ IsBinSeqLt ZFSet.omega t :=
  qx.trans ⟨fun ⟨l, h⟩ => h ▸ ⟨j7 l.length, j2 _, zf l⟩, fun ⟨_, hα, ht⟩ => let ⟨_, ha⟩ := jb.1 hα
      let ⟨l, _, hl⟩ := qA (ha ▸ ht); ⟨l, hl⟩⟩
private theorem zt {N : sZ} (hN : IsTransitiveZFModel N) {k : ℕ}
    (i j : Fin k) : jc N (fun v : fV k => IsBinSeqOfLen (v i) (v j)) :=
  j8 (j1 (zq hN i)
    (j6 (j1 (jn (yB hN) (last k))
      (y8 hN i.castSucc (last k) j.castSucc)))) fun v _ =>
    and_congr_right fun _ => ⟨fun ⟨t2, _, he, hf⟩ => by
          have he' : t2 = zfTwo := by simpa using he
          subst he'; simpa using hf,
        fun hf => ⟨zfTwo, yB hN, by simp, by simpa using hf⟩⟩
private theorem qT : qf ∈ v0 := by
  have h0 := jo
  exact ja h0 (kW h0 (q2 h0 (jC h0) (yB h0)))
    (j4 h0 (jC h0) (zt h0 1 0))
private theorem vS :
    ∃ sb ∈ v0, ∀ z, z ∈ sb ↔ ∃ l : lB, z = pair (j7 (jk l)) (qB l) := by
  have h0 := jo; have hw := jC h0
  have kf : ∀ b : Bool, jc v0 (fun v : fV 3 =>
      ∃ α ∈ ZFSet.omega, IsBinSeqOfLen α (v 1) ∧ v 2 = snocSeq α (v 1) (qV b)) := fun b =>
    j8 (j4 h0 hw (j1 (zt h0 3 1)
      (j6 (j1 (jn (h0.2.1 _ (yB h0) _ (zr b)) 4)
        (j6 (j1 (jm h0 3 4 5)
          (j1 (j1 (ju h0.1 5 2) (jL h0 1 2))
            (jr h0 2 (qJ (qO h0.1 6 5) (ju h0.1 6 1))))))))))
      fun v hv => exists_congr fun α => and_congr_right fun hα => and_congr_right fun _ =>
        ⟨fun ⟨bz, _, hbz, pr, _, hpr, ⟨hm, hs⟩, ha⟩ =>
            have hpe : pr = pair α (qV b) := Eq.trans hpr (congrArg (pair α) hbz)
            ZFSet.ext fun z => ⟨fun hz => mem_insert_iff.2 ((ha z hz).imp (fun h => Eq.trans h
              hpe) id),
              fun hz => (mem_insert_iff.1 hz).elim (fun h => by rw [h, ← hpe]; exact hm) (fun h =>
                hs h)⟩,
          fun he =>
            have hb0 := h0.2.1 _ (yB h0) _ (zr b)
            ⟨qV b, hb0, rfl, _, jD h0 (h0.2.1 _ hw α hα) hb0, rfl,
              ⟨by change pair α (qV b) ∈ v 2; rw [he]; exact mem_insert_iff.2 (inl rfl),
                fun _ hz => by change _ ∈ v 2; rw [he]; exact mem_insert_iff.2 (inr hz)⟩,
              fun z hz => mem_insert_iff.1 (show z ∈ snocSeq α (v 1) (qV b) from he ▸ hz)⟩⟩
  have hsp : ∀ (b : Bool) (u : lB) (y : zZ),
      (∃ α ∈ ZFSet.omega, IsBinSeqOfLen α (qB u) ∧ y = snocSeq α (qB u) (qV b)) ↔
        y = qB (u ++ [b]) := fun b u y => by
    rw [xW]
    refine ⟨fun ⟨α, hα, hb, hy⟩ => ?_, fun hy => ⟨j7 u.length, j2 _, zf u, hy⟩⟩
    rcases jb.1 hα with ⟨m, rfl⟩; rcases qA hb with ⟨u', rfl, he⟩
    cases wG he; exact hy
  exact y3 h0 (fun _ h => h) qT qB
    (fun u => qx.2 ⟨u, rfl⟩)
    (fun _ t y => ∃ α ∈ ZFSet.omega, IsBinSeqOfLen α t ∧ y = snocSeq α t (qV false))
    (fun _ t y => ∃ α ∈ ZFSet.omega, IsBinSeqOfLen α t ∧ y = snocSeq α t (qV true))
    (kf false) (kf true) (fun u y _ => hsp false u y) (fun u y _ => hsp true u y)
private def v5 : zZ := choose vS
private theorem zw : v5 ∈ v0 := (choose_spec vS).1
private theorem x3 {z : zZ} :
    z ∈ v5 ↔ ∃ l : lB, z = pair (j7 (jk l)) (qB l) :=
  (choose_spec vS).2 z
private def ks : zZ := (ZFSet.omega.prod ZFSet.omega).sep fun z =>
    ∃ c₁ ∈ ZFSet.omega, ∃ c₂ ∈ ZFSet.omega, z = pair c₁ c₂ ∧ ∃ t₁ ∈ qf, ∃ t₂ ∈ qf,
        pair c₁ t₁ ∈ v5 ∧ pair c₂ t₂ ∈ v5 ∧ t₁ ⊆ t₂
private theorem kg : ks ∈ v0 := by
  have h0 := jo; have hw := jC h0; have hf := qT
  exact ja h0 (q2 h0 hw hw)
    (j4 h0 hw (j4 h0 hw (j1 (jm h0 1 2 0)
      (j4 h0 hf (j4 h0 hf
        (j1 (j5 h0 1 3 zw)
          (j1 (j5 h0 2 4 zw) (jL h0 3 4))))))))
private theorem qj {u v : lB} :
    pair (j7 (jk u)) (j7 (jk v)) ∈ ks ↔ u <+: v := by
  simp only [ks, mem_sep]
  constructor
  · rintro ⟨_, c₁, _, c₂, _, he, t₁, _, t₂, _, h1, h2, qt⟩
    rcases pair_inj.1 he with ⟨rfl, rfl⟩
    rcases x3.1 h1 with ⟨u', hu'⟩; rcases pair_inj.1 hu' with ⟨hu1, rfl⟩
    rcases x3.1 h2 with ⟨v', hv'⟩; rcases pair_inj.1 hv' with ⟨hv1, rfl⟩
    cases xT (jF.1 hu1); cases xT (jF.1 hv1)
    exact zH.1 qt
  · intro hp
    exact ⟨pair_mem_prod.2 ⟨j2 _, j2 _⟩, _, j2 _, _, j2 _, rfl,
      qB u, qx.2 ⟨u, rfl⟩, qB v, qx.2 ⟨v, rfl⟩,
      x3.2 ⟨u, rfl⟩, x3.2 ⟨v, rfl⟩, zH.2 hp⟩
private def vU : zZ := (ZFSet.omega.prod ZFSet.omega).sep fun z =>
    ∃ c ∈ ZFSet.omega, ∃ m ∈ ZFSet.omega, z = pair c m ∧
      ∃ t ∈ qf, pair c t ∈ v5 ∧ IsBinSeqOfLen m t
private theorem vq : vU ∈ v0 := by
  have h0 := jo; have hw := jC h0
  exact ja h0 (q2 h0 hw hw)
    (j4 h0 hw (j4 h0 hw (j1 (jm h0 1 2 0)
      (j4 h0 qT
        (j1 (j5 h0 1 3 zw) (zt h0 2 3))))))
private theorem xx {u : lB} {x : zZ} :
    pair (j7 (jk u)) x ∈ vU ↔ x = j7 u.length := by
  simp only [vU, mem_sep]
  constructor
  · rintro ⟨_, c, _, m, hm, he, t, _, hct, w6⟩
    rcases pair_inj.1 he with ⟨rfl, rfl⟩
    rcases x3.1 hct with ⟨u', hu'⟩; rcases pair_inj.1 hu' with ⟨hu1, rfl⟩
    cases xT (jF.1 hu1)
    rcases jb.1 hm with ⟨k, rfl⟩; rcases qA w6 with ⟨u'', rfl, he'⟩
    cases wG he'; rfl
  · rintro rfl
    exact ⟨pair_mem_prod.2 ⟨j2 _, j2 _⟩, _, j2 _, _, j2 _, rfl,
      qB u, qx.2 ⟨u, rfl⟩, x3.2 ⟨u, rfl⟩, zf u⟩
private def qR (p : zZ) : zZ := ZFSet.omega.sep fun c => ∃ t ∈ p, pair c t ∈ v5
private def zP (X : zZ) : zZ := qf.sep fun t => ∃ c ∈ X, pair c t ∈ v5
private theorem wp {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N)
    {p : zZ} (hp : p ∈ N) : qR p ∈ N :=
  ja hN (jC hN)
    (j4 hN hp (j5 hN 0 1 (hv zw)))
private theorem gn {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N)
    {X : zZ} (hX : X ∈ N) : zP X ∈ N :=
  ja hN (hv qT)
    (j4 hN hX (j5 hN 1 0 (hv zw)))
private theorem qo {p : zZ} {u : lB} :
    j7 (jk u) ∈ qR p ↔ qB u ∈ p := by
  simp only [qR, mem_sep]
  refine ⟨fun ⟨_, t, htp, hct⟩ => ?_, fun h => ⟨j2 _, qB u, h, x3.2 ⟨u, rfl⟩⟩⟩
  rcases x3.1 hct with ⟨u', hu'⟩; rcases pair_inj.1 hu' with ⟨hu1, rfl⟩
  cases xT (jF.1 hu1); exact htp
private theorem xp {X : zZ} {u : lB} :
    qB u ∈ zP X ↔ j7 (jk u) ∈ X := by
  simp only [zP, mem_sep]
  refine ⟨fun ⟨_, c, hcX, hct⟩ => ?_, fun h => ⟨qx.2 ⟨u, rfl⟩, _, h, x3.2 ⟨u, rfl⟩⟩⟩
  rcases x3.1 hct with ⟨u', hu'⟩; rcases pair_inj.1 hu' with ⟨rfl, hu2⟩
  cases wG hu2; exact hcX
private theorem y4 {p : zZ} (hp : p ⊆ qf) : zP (qR p) = p := ZFSet.ext fun t => ⟨fun ht => by
      rcases qx.1 (mem_sep.1 ht).1 with ⟨u, rfl⟩
      exact qo.1 (xp.1 ht),
    fun ht => by
      rcases qx.1 (hp ht) with ⟨u, rfl⟩; exact xp.2 (qo.2 ht)⟩
private theorem vp {X : zZ} (hX : X ⊆ ZFSet.omega) : qR (zP X) = X :=
  ZFSet.ext fun c => ⟨fun hc => by
      rcases jb.1 (mem_sep.1 hc).1 with ⟨n, rfl⟩
      rw [← jM n] at hc ⊢; exact xp.1 (qo.1 hc),
    fun hc => by
      rcases jb.1 (hX hc) with ⟨n, rfl⟩; rw [← jM n] at hc ⊢; exact qo.2 (xp.2 hc)⟩
private theorem xP {X Y : zZ} (hX : X ⊆ ZFSet.omega) :
    zP X ⊆ zP Y ↔ X ⊆ Y :=
  ⟨fun h c hc => by
      rcases jb.1 (hX hc) with ⟨n, rfl⟩
      rw [← jM n] at hc ⊢; exact xp.1 (h (xp.2 hc)),
    fun h _ ht => let ⟨hf, c, hc, hb⟩ := mem_sep.1 ht; mem_sep.2 ⟨hf, c, h hc, hb⟩⟩
private def qG (X : zZ) : Prop := X ⊆ ZFSet.omega ∧ (∅ : zZ) ∈ X ∧
  (∀ u v : lB, u <+: v → j7 (jk v) ∈ X → j7 (jk u) ∈ X) ∧
  ∀ u : lB, j7 (jk u) ∈ X → ∃ v : lB, u <+: v ∧
      j7 (jk (v ++ [false])) ∈ X ∧ j7 (jk (v ++ [true])) ∈ X
private theorem xM {δ : zZ} (hδ : δ ∈ ZFSet.omega) :
    ¬ IsLimitOrdinal δ := by
  rcases jb.1 hδ with ⟨n, rfl⟩; intro ⟨_, hne, fu⟩
  cases n with
  | zero => exact hne rfl
  | succ k =>
    exact ZFSet.mem_irrefl (j7 (k + 1)) (fu (j7 k) (jS.2 (Nat.lt_succ_self k)))
private theorem q7 {p : zZ} :
    p ∈ sacksPoset flM ZFSet.omega ↔ p ∈ flM ∧ p ⊆ qf ∧ qG (qR p) := by
  constructor
  · rintro ⟨hpM, ⟨t₀, ht₀⟩, hlt, q0n, q1h, _, _⟩
    have qt : p ⊆ qf := fun t ht => kR.2 (hlt t ht)
    have hdc : ∀ u v : lB, u <+: v → j7 (jk v) ∈ qR p → j7 (jk u) ∈ qR p := by
      intro u v huv hv; have hvp := qo.1 hv
      rcases Nat.eq_or_lt_of_le huv.length_le with he | fB
      · rw [List.IsPrefix.eq_of_length huv he]; exact hv
      · have hr := q0n _ hvp _ (j2 _) (zf v) _ (jS.2 fB)
        rw [yv v (le_of_lt fB)] at hr; rcases huv with ⟨w, rfl⟩; rw [List.take_left] at hr
        exact qo.2 hr
    rcases qx.1 (qt ht₀) with ⟨u₀, rfl⟩
    refine ⟨hpM, qt, sep_subset, hdc [] u₀ nil_prefix (qo.2 ht₀), hdc, fun u hu => ?_⟩
    rcases q1h _ (qo.1 hu) with ⟨sv, hsv, β, hβ, hbv, gd, hs0, hs1⟩; rcases jb.1 hβ with ⟨m, rfl⟩
    rcases qA hbv with ⟨v, rfl, rfl⟩; exact ⟨v, zH.1 gd, qo.2 (by rwa [xW]), qo.2 (by rwa [xW])⟩
  · rintro ⟨hpM, qt, _, h0, hdc, q1h⟩
    refine ⟨hpM, ⟨∅, gi ▸ qo.1 h0⟩, fun t ht => kR.1 (qt ht), fun t ht α hα hta β hβ => ?_,
      fun t ht => ?_,
      fun δ hδ q0M => elim (xM hδ q0M),
      fun δ hδ q0M => elim (xM hδ q0M)⟩
    · rcases jb.1 hα with ⟨n, rfl⟩
      rcases z2.1 hβ with ⟨m, hmn, rfl⟩; rcases qA hta with ⟨v, rfl, rfl⟩
      rw [yv v (le_of_lt hmn)]; exact qo.1 (hdc _ v (List.take_prefix m v) (qo.2 ht))
    · rcases qx.1 (qt ht) with ⟨u, rfl⟩
      rcases q1h u (qo.2 ht) with ⟨v, huv, hv0, hv1⟩
      have hvp := qo.1 (hdc v (v ++ [false]) ⟨[false], rfl⟩ hv0)
      refine ⟨qB v, hvp, j7 v.length, j2 _, zf v, zH.2 huv, ?_, ?_⟩
      · have := qo.1 hv0; rwa [xW] at this
      · have := qo.1 hv1; rwa [xW] at this
private theorem zL {X : zZ} (hXM : X ∈ flM) (hX : qG X) :
    zP X ∈ sacksPoset flM ZFSet.omega :=
  q7.2 ⟨gn jT xH hXM, sep_subset, (vp hX.1).symm ▸ hX⟩
private def zS : zZ := (xc flM qf).sep fun p => p ∈ sacksPoset flM ZFSet.omega
private theorem xR {p : zZ} : p ∈ zS ↔ p ∈ sacksPoset flM ZFSet.omega :=
  mem_sep.trans ⟨fun h => h.2, fun h => ⟨jq.2 ⟨(q7.1 h).2.1, h.1⟩, h⟩⟩
private theorem vz {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N) :
    jc N (fun v : fV 1 => qG (v 0)) := by
  have hw := jC hN; have hp := hv kg; have hs0 := hv z1; have hs1 := hv zk
  refine j8 (j1 (j1
    (jr hN 0 (jx hw 1))
    (kj (jJ hN) 0))
    (j1
      (j9 hN hw (j9 hN hw
        (jp (j1 (j5 hN 1 2 hp) (ju hN.1 2 0))
          (ju hN.1 1 0))))
      (jr hN 0 (j4 hN hw
        (j1 (j5 hN 1 2 hp)
          (j1 (jX hN 0 (j5 hN 2 3 hs0))
            (jX hN 0 (j5 hN 2 3 hs1)))))))) fun v _ => by
    refine ⟨fun ⟨⟨qt, h0⟩, hdc, hsp⟩ => ⟨qt, h0, fun u w huw hw' =>
        hdc _ (j2 _) _ (j2 _) ⟨qj.2 huw, hw'⟩,
      fun u hu => ?_⟩,
      fun ⟨qt, h0, hdc, hsp⟩ => ⟨⟨qt, h0⟩, fun c₁ h1 c₂ h2 ⟨hp', hm⟩ => ?_, fun c hc => ?_⟩⟩
    · rcases hsp _ hu with ⟨cv, hcv, hp', ⟨c0, hc0, hs0'⟩, ⟨c1, hc1, hs1'⟩⟩
      rcases jb.1 hcv with ⟨n, rfl⟩; rw [← jM n] at hp' hs0' hs1'
      have h0e : c0 = j7 (jk (zl n ++ [false])) := (q4 (u := zl n) (b := false)).1 hs0'
      have h1e : c1 = j7 (jk (zl n ++ [true])) := (q4 (u := zl n) (b := true)).1 hs1'
      rw [h0e] at hc0; rw [h1e] at hc1; exact ⟨zl n, qj.1 hp', hc0, hc1⟩
    · rcases jb.1 h1 with ⟨n₁, rfl⟩; rcases jb.1 h2 with ⟨n₂, rfl⟩
      rw [← jM n₁] at hp' ⊢; rw [← jM n₂] at hp' hm; exact hdc _ _ (qj.1 hp') hm
    · rcases jb.1 (qt hc) with ⟨n, rfl⟩
      rw [← jM n] at hc ⊢; rcases hsp _ hc with ⟨w, huw, hw0, hw1⟩
      exact ⟨j7 (jk w), j2 _, qj.2 huw, ⟨_, hw0, zB.2 ⟨w, rfl⟩⟩, ⟨_, hw1, xa.2 ⟨w, rfl⟩⟩⟩
private theorem zM : zS ∈ flM := by
  have hM := jT; have hv := xH; have hP := z9 hM (hv qT)
  have q2W : jc flM (fun v : fV 2 => v 1 = qR (v 0)) := j8 (j1
      (jr hM 1 (j1 (jx (jC hM) 2)
        (jX hM 0 (j5 hM 2 3 (hv zw)))))
      (j9 hM (jC hM)
        (jp (jX hM 0 (j5 hM 2 3 (hv zw)))
          (ju hM.1 2 1)))) fun v _ =>
      ⟨fun ⟨h1, h2⟩ => ZFSet.ext fun c => ⟨fun hc => mem_sep.2 (h1 c hc),
            fun hc => let ⟨hw, he⟩ := mem_sep.1 hc; h2 c hw he⟩,
        fun he => ⟨fun c hc => mem_sep.1 (he ▸ hc),
          fun c hw he' => by change c ∈ v 1; rw [he]; exact mem_sep.2 ⟨hw, he'⟩⟩⟩
  exact ja hM hP (j8
    (Q₂ := fun v : fV 1 => v 0 ∈ sacksPoset flM ZFSet.omega)
    (j1 (jx hP 0) (j6 (j1 q2W
      (j3 ![1] (vz hM hv)))))
    fun v _ => ⟨fun ⟨hp, c, _, hc, hpf⟩ => q7.2
        ⟨(jq.1 hp).2, (jq.1 hp).1, (show c = qR (v 0) from hc) ▸ hpf⟩,
      fun hs => ⟨jq.2 ⟨(q7.1 hs).2.1, (q7.1 hs).1⟩, qR (v 0), wp hM hv (q7.1 hs).1, rfl,
        (q7.1 hs).2.2⟩⟩)
private def kI : zZ := (zS.prod zS).sep fun z => ∃ q ∈ zS, ∃ p ∈ zS, z = pair q p ∧ q ⊆ p
private theorem jU {q p : zZ} :
    pair q p ∈ kI ↔ q ∈ zS ∧ p ∈ zS ∧ q ⊆ p := by
  simp only [kI, mem_sep]
  exact ⟨fun ⟨_, q', hq, p', hp, he, hs⟩ => by
      rcases pair_inj.1 he with ⟨rfl, rfl⟩; exact ⟨hq, hp, hs⟩,
    fun ⟨hq, hp, hs⟩ => ⟨pair_mem_prod.2 ⟨hq, hp⟩, q, hq, p, hp, rfl, hs⟩⟩
private theorem k6 : qf ∈ zS := xR.2 (q7.2 ⟨xH qT, fun _ h => h,
    sep_subset, qo.2 (qx.2 ⟨[], rfl⟩),
    fun u _ _ _ => qo.2 (qx.2 ⟨u, rfl⟩),
    fun u _ => ⟨u, prefix_rfl, qo.2 (qx.2 ⟨_, rfl⟩), qo.2 (qx.2 ⟨_, rfl⟩)⟩⟩)
private theorem zp : jO flM zS kI qf := by
  have hM := jT
  exact { P_mem := zM
          le_mem := ja hM (q2 hM zM zM)
            (j4 hM zM (j4 hM zM
              (j1 (jm hM 1 2 0) (jL hM 1 2))))
          one_mem := k6
          le_sub := fun _ hz => mem_prod.1 (sep_subset hz)
          le_refl := fun _ hp => jU.2 ⟨hp, hp, fun _ h => h⟩
          le_trans := fun h1 h2 => jU.2
            ⟨(jU.1 h1).1, (jU.1 h2).2.1, fun _ h => (jU.1 h2).2.2 ((jU.1 h1).2.2 h)⟩
          le_one := fun _ hp => jU.2
            ⟨hp, k6, (q7.1 (xR.1 hp)).2.1⟩ }
private def yf (X : zZ) (t : lB) : zZ := X.sep fun c => pair c (j7 (jk t)) ∈ ks ∨
    pair (j7 (jk t)) c ∈ ks
private theorem v1 {X : zZ} (hX : qG X) {t : lB}
    (ht : j7 (jk t) ∈ X) :
    yf X t ⊆ X ∧ qG (yf X t) ∧
    (∀ m : ℕ, X ∈ flR m → yf X t ∈ flR m) ∧
    ∀ u : lB, j7 (jk u) ∈ yf X t → u.length = t.length → u = t := by
  have qg : ∀ u, j7 (jk u) ∈ yf X t ↔ j7 (jk u) ∈ X ∧ (u <+: t ∨ t <+: u) := fun u => by
    simp only [yf, mem_sep, qj]
  refine ⟨sep_subset, ⟨fun _ h => hX.1 (mem_sep.1 h).1,
    (qg []).2 ⟨hX.2.1, inl nil_prefix⟩, fun u v huv hv => ?_, fun u hu => ?_⟩,
    fun m hXm => ?_, fun u hu w6 => ?_⟩
  · rcases (qg v).1 hv with ⟨hvX, hvt | htv⟩
    · exact (qg u).2 ⟨hX.2.2.1 u v huv hvX, inl (huv.trans hvt)⟩
    · refine (qg u).2 ⟨hX.2.2.1 u v huv hvX, ?_⟩
      rcases prefix_or_prefix_of_prefix huv htv with hut | htu
      · exact inl hut
      · exact inr htu
  · rcases (qg u).1 hu with ⟨huX, hut | htu⟩
    · rcases hX.2.2.2 t ht with ⟨v, htv, hv0, hv1⟩
      exact ⟨v, hut.trans htv, (qg _).2 ⟨hv0, inr (htv.trans ⟨[false], rfl⟩)⟩,
        (qg _).2 ⟨hv1, inr (htv.trans ⟨[true], rfl⟩)⟩⟩
    · rcases hX.2.2.2 u huX with ⟨v, huv, hv0, hv1⟩
      exact ⟨v, huv, (qg _).2 ⟨hv0, inr ((htu.trans huv).trans ⟨[false], rfl⟩)⟩,
        (qg _).2 ⟨hv1, inr ((htu.trans huv).trans ⟨[true], rfl⟩)⟩⟩
  · have hN := qM m; have hp := kC m kg
    have htc := jQ hN (jk t)
    refine kl.2 ⟨fun _ h => (kl.1 hXm).1 (mem_sep.1 h).1, ja hN (kl.1 hXm).2 (qJ
        (j8 (j6 (j1 (jn htc 1)
          (j5 hN 0 1 hp))) fun v _ =>
          ⟨fun ⟨z, _, he, hm⟩ => (show z = _ from he) ▸ hm, fun hm => ⟨_, htc, rfl, hm⟩⟩)
        (j8 (j6 (j1 (jn htc 1)
          (j5 hN 1 0 hp))) fun v _ =>
          ⟨fun ⟨z, _, he, hm⟩ => (show z = _ from he) ▸ hm, fun hm => ⟨_, htc, rfl, hm⟩⟩))⟩
  · rcases ((qg u).1 hu).2 with hut | htu
    · exact List.IsPrefix.eq_of_length hut w6
    · exact (List.IsPrefix.eq_of_length htu w6.symm).symm
private def kw (Y : zZ) : zZ := Y.sep fun c => ∃ d ∈ Y, pair c d ∈ ks ∧
    (∃ d0 ∈ Y, pair d d0 ∈ x7) ∧ (∃ d1 ∈ Y, pair d d1 ∈ xC)
private theorem yT (Y : zZ) : kw Y ⊆ Y := sep_subset
private theorem w9 {Y₁ Y₂ : zZ} (h : Y₁ ⊆ Y₂) : kw Y₁ ⊆ kw Y₂ := fun _ hc => by
  rcases mem_sep.1 hc with ⟨hc1, d, hd, hp, ⟨d0, hd0, h0⟩, ⟨d1, hd1, h1⟩⟩
  exact mem_sep.2 ⟨h hc1, d, h hd, hp, ⟨d0, h hd0, h0⟩, ⟨d1, h hd1, h1⟩⟩
private theorem gU {m : ℕ} {X : zZ} (hXR : X ∈ flR m)
    (hdc : ∀ u v : lB, u <+: v → j7 (jk v) ∈ X → j7 (jk u) ∈ X)
    {Q : zZ} (hQ : qG Q) (hQX : Q ⊆ X) :
    ∃ Z ∈ flR m, Z ⊆ X ∧ qG Z := by
  have hN := qM m; have hv := kC m; rcases kl.1 hXR with ⟨hXw, hXN⟩
  have hpN := hv kg; have fW := hv z1; have g6 := hv zk
  have f1 : jc (xj m) (fun v : fV 2 => v 1 = kw (v 0)) := by
    have qg : jc (xj m) (fun v : fV 2 => v 1 ∈ kw (v 0)) := j8 (j1 (ju hN.1 1 0) (jX hN 0 (j1
        (j5 hN 1 2 hpN) (j1
          (jX hN 0 (j5 hN 2 3 fW))
          (jX hN 0 (j5 hN 2 3 g6)))))) (fun _ _ => by
            refine Iff.trans ?_ mem_sep.symm
            exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
              ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩)
    exact j8 (j1 (jr hN 1 (j3 ![0, 2] qg))
      (jr hN 0 (jp (j3 ![0, 2] qg) (ju hN.1 2 1))))
      fun v _ => ⟨fun ⟨h1, h2⟩ => ZFSet.ext fun c =>
          ⟨fun hc => h1 c hc, fun hc => h2 c (mem_sep.1 hc).1 hc⟩,
        fun he => ⟨fun c hc => show c ∈ kw (v 0) from he ▸ hc,
          fun c _ hc => show c ∈ v 1 from he.symm ▸ hc⟩⟩
  have un : ∀ {Y}, Y ∈ xj m → kw Y ∈ xj m := fun {Y} hY => ja hN hY (j4 hN hY (j1
      (j5 hN 0 1 hpN) (j1
        (j4 hN hY (j5 hN 1 2 fW))
        (j4 hN hY (j5 hN 1 2 g6)))))
  let PX := xc (xj m) X
  have hPX : PX ∈ xj m := z9 hN hXN
  let PPX := xc (xj m) PX
  have q1L : PPX ∈ xj m := z9 hN hPX
  let zK (S : zZ) : zZ := X.sep fun c => ∀ Y ∈ S, c ∈ Y
  have q0i : ∀ {S}, S ∈ xj m → zK S ∈ PX := fun {S} hS => jq.2 ⟨sep_subset,
      ja hN hXN (j9 hN hS (ju hN.1 0 1))⟩
  have q2g : jc (xj m) (fun v : fV 2 => v 1 = zK (v 0)) := j8 (j1
      (jr hN 1 (j1 (jx hXN 2)
        (jr hN 0 (ju hN.1 2 3))))
      (j9 hN hXN (jp (jr hN 0 (ju hN.1 2 3))
        (ju hN.1 2 1)))) fun v _ =>
      ⟨fun ⟨h1, h2⟩ => ZFSet.ext fun c => ⟨fun hc => mem_sep.2 (h1 c hc),
            fun hc => let ⟨hx, ha⟩ := mem_sep.1 hc; h2 c hx ha⟩,
        fun he => ⟨fun _ hc => mem_sep.1 (he ▸ hc),
          fun c hx ha => by change c ∈ v 1; rw [he]; exact mem_sep.2 ⟨hx, ha⟩⟩⟩
  let k5 (F : zZ) : Prop := X ∈ F ∧ (∀ Y ∈ F, kw Y ∈ F) ∧ ∀ S ∈ PPX, S ⊆ F → zK S ∈ F
  have uE : jc (xj m) (fun v : fV 1 => k5 (v 0)) := j8 (j1 (kj hXN 0) (j1
      (jr hN 0 (j6 (j1 (j3 ![1, 2] f1)
        (ju hN.1 2 0))))
      (j9 hN q1L (jp (jL hN 1 0)
        (j6 (j1 (j3 ![1, 2] q2g) (ju hN.1 2 0)))))))
      fun v hv => and_congr_right fun _ => and_congr
        (forall₂_congr fun Y hY => ⟨fun ⟨w, _, hw, hm⟩ => (show w = kw Y from hw) ▸ hm,
            fun hm => ⟨kw Y, un (hN.2.1 _ (hv 0) Y hY), rfl, hm⟩⟩)
        (forall₂_congr fun S hS => imp_congr_right fun _ =>
          ⟨fun ⟨w, _, hw, hm⟩ => (show w = zK S from hw) ▸ hm,
            fun hm => ⟨zK S, (jq.1 (q0i (jq.1 hS).2)).2, rfl, hm⟩⟩)
  let I := PX.sep fun Y => ∀ F ∈ PPX, k5 F → Y ∈ F
  have hIN : I ∈ xj m := ja hN hPX
    (j9 hN q1L (jp (j3 ![1] uE) (ju hN.1 0 1)))
  have hIP : I ∈ PPX := jq.2 ⟨sep_subset, hIN⟩
  have fj : ∀ {F}, F ∈ PPX → k5 F → I ⊆ F := fun hFP hCF _ hY => (mem_sep.1 hY).2 _ hFP hCF
  have yy : k5 I := ⟨mem_sep.2 ⟨jq.2 ⟨fun _ h => h, hXN⟩, fun _ _ hF => hF.1⟩, fun Y hY => by
        rcases jq.1 (mem_sep.1 hY).1 with ⟨hYX, hYN⟩
        exact mem_sep.2 ⟨jq.2 ⟨fun _ h => hYX (yT Y h), un hYN⟩,
          fun F hFP hF => hF.2.1 Y ((mem_sep.1 hY).2 F hFP hF)⟩,
      fun S hSP hSI => mem_sep.2 ⟨q0i (jq.1 hSP).2,
        fun F hFP hF => hF.2.2 S hSP fun _ hY => (mem_sep.1 (hSI hY)).2 F hFP hF⟩⟩
  let Z := zK I
  have hZI : Z ∈ I := yy.2.2 I hIP fun _ h => h
  have q3j : kw Z = Z := subset_antisymm (yT Z)
    fun _ hc => (mem_sep.1 hc).2 (kw Z) (yy.2.1 Z hZI)
  have q3r : ∀ u v : lB, u <+: v → j7 (jk v) ∈ Z → j7 (jk u) ∈ Z := by
    let DC (Y : zZ) : Prop := ∀ c₁ ∈ ZFSet.omega, ∀ c₂ ∈ ZFSet.omega,
      pair c₁ c₂ ∈ ks → c₂ ∈ Y → c₁ ∈ Y
    have hF : I.sep DC ∈ PPX := jq.2
      ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hIN (j8 (j9 hN (jC hN)
          (j9 hN (jC hN)
            (jp (j1 (j5 hN 1 2 hpN) (ju hN.1 2 0))
              (ju hN.1 1 0)))) fun _ _ => forall₂_congr fun _ _ =>
              forall₂_congr fun _ _ => and_imp)⟩
    have hCF : k5 (I.sep DC) := ⟨mem_sep.2 ⟨yy.1, fun c₁ h1 c₂ h2 hp hc₂ => by
          rcases jb.1 h1 with ⟨n₁, rfl⟩; rcases jb.1 h2 with ⟨n₂, rfl⟩
          rw [← jM n₁] at hp ⊢; rw [← jM n₂] at hp hc₂
          exact hdc _ _ (qj.1 hp) hc₂⟩,
        fun Y hY => by
          rcases mem_sep.1 hY with ⟨hYI, q3m⟩
          refine mem_sep.2 ⟨yy.2.1 Y hYI, fun c₁ h1 c₂ h2 hp hc₂ => ?_⟩
          rcases mem_sep.1 hc₂ with ⟨hc₂Y, d, hdY, hpd, h01⟩
          refine mem_sep.2 ⟨q3m c₁ h1 c₂ h2 hp hc₂Y, d, hdY, ?_, h01⟩
          have hdX := (jq.1 (mem_sep.1 hYI).1).1 hdY
          rcases jb.1 h1 with ⟨n₁, rfl⟩; rcases jb.1 h2 with ⟨n₂, rfl⟩
          rcases jb.1 (hXw hdX) with ⟨n₃, rfl⟩; rw [← jM n₁] at hp ⊢; rw [← jM n₂] at hp hpd
          rw [← jM n₃] at hpd ⊢
          exact qj.2 ((qj.1 hp).trans (qj.1 hpd)),
        fun S hSP hSF => mem_sep.2
          ⟨yy.2.2 S hSP fun _ h => (mem_sep.1 (hSF h)).1, fun c₁ h1 c₂ h2 hp hc₂ => mem_sep.2
              ⟨(by rcases jb.1 h1 with ⟨n₁, rfl⟩
                   rcases jb.1 h2 with ⟨n₂, rfl⟩; have hc₂X := (mem_sep.1 hc₂).1
                   rw [← jM n₁] at hp ⊢; rw [← jM n₂] at hp hc₂X
                   exact hdc _ _ (qj.1 hp) hc₂X),
                fun Y hYS => (mem_sep.1 (hSF hYS)).2 c₁ h1 c₂ h2 hp
                  ((mem_sep.1 hc₂).2 Y hYS)⟩⟩⟩
    intro u v huv hv
    exact (mem_sep.1 (fj hF hCF hZI)).2 _ (j2 _) _ (j2 _)
      (qj.2 huv) hv
  have uO : ∀ Y ∈ I, ∀ W ∈ I, W ⊆ kw Y ∨ Y ⊆ W := by
    let K (U : zZ) : zZ := I.sep fun W => W ⊆ kw U ∨ U ⊆ W
    have hKP : ∀ {U}, U ∈ xj m → K U ∈ PPX := fun {U} hU => jq.2
      ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hIN (qJ
          (j8 (j6 (j1 (jn (un hU) 1)
            (jL hN 0 1))) fun _ _ =>
            ⟨fun ⟨z, _, he, hs⟩ => (show z = kw U from he) ▸ hs, fun hs => ⟨_, un hU, rfl, hs⟩⟩)
          (j8 (j6 (j1 (jn hU 1)
            (jL hN 1 0))) fun _ _ =>
            ⟨fun ⟨z, _, he, hs⟩ => (show z = U from he) ▸ hs, fun hs => ⟨_, hU, rfl, hs⟩⟩))⟩
    have uz : ∀ {U}, U ∈ I → (∀ W ∈ I, U ⊆ W → W = U ∨ U ⊆ kw W) → I ⊆ K U := fun {U} hUI kf => by
      have hUN := (jq.1 (mem_sep.1 hUI).1).2
      refine fj (hKP hUN) ⟨mem_sep.2 ⟨yy.1, inr (jq.1 (mem_sep.1 hUI).1).1⟩,
        fun W hW => ?_, fun S hSP hSK => ?_⟩
      · rcases mem_sep.1 hW with ⟨hWI, hle | hge⟩
        · exact mem_sep.2 ⟨yy.2.1 W hWI, inl fun _ h => hle (yT W h)⟩
        · refine mem_sep.2 ⟨yy.2.1 W hWI, ?_⟩
          rcases kf W hWI hge with rfl | hcb
          · exact inl fun _ h => h
          · exact inr hcb
      · refine mem_sep.2 ⟨yy.2.2 S hSP fun _ h => (mem_sep.1 (hSK h)).1, ?_⟩
        by_cases hex : ∃ W ∈ S, W ⊆ kw U
        · rcases hex with ⟨W, hWS, hle⟩
          exact inl fun _ hc => hle ((mem_sep.1 hc).2 W hWS)
        · exact inr fun c hc => mem_sep.2
            ⟨(jq.1 (mem_sep.1 hUI).1).1 hc, fun W hWS =>
              ((mem_sep.1 (hSK hWS)).2.resolve_left fun h => hex ⟨W, hWS, h⟩) hc⟩
    let M := I.sep fun Y => ∀ W ∈ I, W ⊆ kw Y ∨ Y ⊆ W
    have hMP : M ∈ PPX := jq.2
      ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hIN (j8 (j9 hN hIN (qJ
          (j6 (j1 (j3 ![0, 2] f1) (jL hN 1 2)))
          (jL hN 0 1))) fun v hv => forall₂_congr fun _ _ => or_congr
              ⟨fun ⟨z, _, he, hs⟩ => (show z = kw (v 0) from he) ▸ hs,
                fun hs => ⟨kw (v 0), un (hv 0), rfl, hs⟩⟩ Iff.rfl)⟩
    have hIM : I ⊆ M := fj hMP
      ⟨mem_sep.2 ⟨yy.1, fun W hWI => (mem_sep.1 (uz yy.1
          (fun W' hW' hXW => inl (subset_antisymm
            (jq.1 (mem_sep.1 hW').1).1 hXW)) hWI)).2⟩,
        fun Y hYM => by
          rcases mem_sep.1 hYM with ⟨hYI, hY⟩
          refine mem_sep.2 ⟨yy.2.1 Y hYI, fun W hWI =>
            (mem_sep.1 (uz (yy.2.1 Y hYI) (fun W' hW' hge => ?_) hWI)).2⟩
          rcases hY W' hW' with hle | hYW
          · exact inl (subset_antisymm hle hge)
          · exact inr (w9 hYW),
        fun S hSP hSM => by
          have hUI := yy.2.2 S hSP fun _ h => (mem_sep.1 (hSM h)).1
          refine mem_sep.2 ⟨hUI, fun W hWI => ?_⟩
          by_cases hex : ∃ Y ∈ S, ¬ zK S ⊆ kw Y
          · rcases hex with ⟨Y, hYS, q0q⟩
            have hY := (mem_sep.1 (hSM hYS)).2
            have heq : zK S = Y := subset_antisymm
              (fun c hc => (show c ∈ X ∧ ∀ Z ∈ S, c ∈ Z from mem_sep.1 hc).2 Y hYS)
              (fun c hc => mem_sep.2
                ⟨(jq.1 (mem_sep.1 (mem_sep.1 (hSM hYS)).1).1).1 hc,
                  fun Y' q2s => ((hY Y' (mem_sep.1 (hSM q2s)).1).resolve_left
                    fun hle => q0q fun _ h => hle ((mem_sep.1 h).2 Y' q2s)) hc⟩)
            rw [heq]; exact hY W hWI
          · refine (mem_sep.1 (uz hUI (fun W' hW' hge => ?_) hWI)).2
            by_cases heq : W' = zK S
            · exact inl heq
            · have hnc : ∃ c ∈ W', c ∉ zK S := by
                by_contra ha
                exact heq (subset_antisymm (fun c hc => by_contra fun hn => ha ⟨c, hc, hn⟩) hge)
              rcases hnc with ⟨c, hcW, hcn⟩
              have q4k : ∃ Y ∈ S, c ∉ Y := by
                by_contra ha
                exact hcn (mem_sep.2
                  ⟨(jq.1 (mem_sep.1 hW').1).1 hcW,
                    fun Y hYS => by_contra fun hn => ha ⟨Y, hYS, hn⟩⟩)
              rcases q4k with ⟨Y, hYS, hcY⟩
              have hYW : Y ⊆ W' := ((mem_sep.1 (hSM hYS)).2 W' hW').resolve_left
                fun hle => hcY (yT Y (hle hcW))
              have q39 : zK S ⊆ kw Y := by_contra fun hn => hex ⟨Y, hYS, hn⟩
              exact inr fun _ h => w9 hYW (q39 h)⟩
    exact fun Y hYI => (mem_sep.1 (hIM hYI)).2
  have hWO : ∀ {T}, T ∈ PPX → T ⊆ I → (∃ Y, Y ∈ T) → ∃ Y ∈ T, ∀ W ∈ T, W ⊆ Y := by
    intro T hTP hTI ⟨Y₀, hY₀⟩; by_contra hno
    let L := I.sep fun U => ∀ W ∈ T, W ⊆ U ∧ W ≠ U
    have hLN : L ∈ xj m := ja hN hIN
      (j9 hN (jq.1 hTP).2
        (j1 (jL hN 1 0) (q5 (qO hN.1 1 0))))
    have hPI : zK L ∈ I := yy.2.2 L (jq.2 ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, hLN⟩)
        sep_subset
    have hPL : zK L ∈ L := mem_sep.2 ⟨hPI, fun W hWT => by
      have qt : W ⊆ zK L := fun c hc => mem_sep.2
        ⟨(jq.1 (mem_sep.1 (hTI hWT)).1).1 hc, fun U hUL => ((mem_sep.1 hUL).2 W hWT).1 hc⟩
      refine ⟨qt, fun heq => hno ⟨W, hWT, fun W' hW' => ?_⟩⟩
      rcases uO W (hTI hWT) W' (hTI hW') with hle | hge
      · exact fun _ h => yT W (hle h)
      · by_contra q1A
        have q3q : W' ∈ L := mem_sep.2 ⟨hTI hW', fun V hVT => by
          have hVW : V ⊆ W := fun c hc => heq.symm ▸ mem_sep.2
            ⟨(jq.1 (mem_sep.1 (hTI hVT)).1).1 hc, fun U hUL => ((mem_sep.1 hUL).2 V hVT).1 hc⟩
          exact ⟨fun _ h => hge (hVW h), fun hv => q1A (hv ▸ hVW)⟩⟩
        exact ((mem_sep.1 q3q).2 W' hW').2 rfl⟩
    by_cases q1S : kw (zK L) ∈ L
    · have hfp : kw (zK L) = zK L := subset_antisymm (yT _)
        fun c hc => (show c ∈ X ∧ ∀ U ∈ L, c ∈ U from mem_sep.1 hc).2 _ q1S
      let F := I.sep fun W => zK L ⊆ W
      have hFP : F ∈ PPX := jq.2 ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1,
        ja hN hIN (j8 (j6 (j1 (jn (hN.2.1 I hIN _ hPI) 1) (jL hN 1 0))) fun v _ => ⟨fun ⟨p, _, he,
          hs⟩ => (he : p = zK L) ▸ hs, fun hs => ⟨zK L, hN.2.1 I hIN _ hPI, rfl, hs⟩⟩)⟩
      have hCF : k5 F := ⟨mem_sep.2 ⟨yy.1, (jq.1 (mem_sep.1 hPI).1).1⟩,
          fun W hWF => mem_sep.2 ⟨yy.2.1 W (mem_sep.1 hWF).1, hfp ▸ w9 (mem_sep.1 hWF).2⟩,
          fun S hSP hSF => mem_sep.2
            ⟨yy.2.2 S hSP fun _ h => (mem_sep.1 (hSF h)).1,
              fun c hc => mem_sep.2 ⟨(mem_sep.1 hc).1, fun W hWS => (mem_sep.1 (hSF hWS)).2 hc⟩⟩⟩
      have hPY₀ := (mem_sep.1 (fj hFP hCF (hTI hY₀))).2
      exact ((mem_sep.1 hPL).2 Y₀ hY₀).2
        (subset_antisymm ((mem_sep.1 hPL).2 Y₀ hY₀).1 hPY₀)
    · have hex : ∃ W ∈ T, ¬ (W ⊆ kw (zK L) ∧ W ≠ kw (zK L)) := by
        by_contra ha
        exact q1S (mem_sep.2 ⟨yy.2.1 _ hPI, fun W hW => by_contra fun hn => ha ⟨W, hW, hn⟩⟩)
      rcases hex with ⟨W, hWT, hn⟩
      rcases uO (zK L) hPI W (hTI hWT) with hle | hge
      · have heq : W = kw (zK L) := by_contra fun hne => hn ⟨hle, hne⟩
        refine hno ⟨W, hWT, fun W' hW' => ?_⟩
        rcases uO (zK L) hPI W' (hTI hW') with h1 | h2
        · exact heq.symm ▸ h1
        · exact elim (((mem_sep.1 hPL).2 W' hW').2
            (subset_antisymm ((mem_sep.1 hPL).2 W' hW').1 h2))
      · exact ((mem_sep.1 hPL).2 W hWT).2
          (subset_antisymm ((mem_sep.1 hPL).2 W hWT).1 hge)
  let um (f : zZ) : Prop := ∀ p ∈ f, ∃ Y ∈ I, ∃ α, α.IsOrdinal ∧ p = pair Y α ∧
      (∀ W ∈ I, Y ⊂ W → ∃ β ∈ α, pair W β ∈ f) ∧
      ∀ β ∈ α, ∃ W ∈ I, Y ⊂ W ∧ pair W β ∈ f
  have gD : ∀ {f₁ f₂ Y α₁ α₂}, um f₁ → um f₂ → pair Y α₁ ∈ f₁ → pair Y α₂ ∈ f₂ → α₁ = α₂ := by
    have uv : ∀ (o : Ordinal.{0}) {f₁ f₂ Y α₁ α₂}, α₁.rank = o → um f₁ → um f₂ →
        pair Y α₁ ∈ f₁ → pair Y α₂ ∈ f₂ → α₁ = α₂ := fun o => by
      induction o using WellFoundedLT.induction with
      | ind o ih =>
        rintro f₁ f₂ Y α₁ α₂ rfl h1 h2 hp1 hp2
        rcases h1 _ hp1 with ⟨_, _, _, _, he1, hf1, hb1⟩; rcases pair_inj.1 he1 with ⟨rfl, rfl⟩
        rcases h2 _ hp2 with ⟨_, _, _, _, he2, hf2, hb2⟩; rcases pair_inj.1 he2 with ⟨rfl, rfl⟩
        refine ZFSet.ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
        · rcases hb1 β hβ with ⟨W, hWI, hYW, hW1⟩
          rcases hf2 W hWI hYW with ⟨β', hβ', hW2⟩
          rwa [ih β.rank (rank_lt_of_mem hβ) rfl h1 h2 hW1 hW2]
        · rcases hb2 β hβ with ⟨W, hWI, hYW, hW2⟩
          rcases hf1 W hWI hYW with ⟨β', hβ', hW1⟩
          rwa [← ih β'.rank (rank_lt_of_mem hβ') rfl h1 h2 hW1 hW2]
    intro _ _ _ _ _ h1 h2 hp1 hp2; exact uv _ rfl h1 h2 hp1 hp2
  have g0 : jc (xj m) (fun v : fV 2 => v 0 ⊂ v 1) := j8 (j1 (jL hN 0 1) (q5 (jL hN 1 0)))
      fun _ _ => Iff.rfl
  have uT : jc (xj m) (fun v : fV 1 => um (v 0)) := j8 (jr hN 0 (j4 hN hIN (j6
      (j1 (zq hN 3) (j1 (jm hN 2 3 1)
        (j1 (j9 hN hIN (jp (j3 ![2, 4] g0)
          (jX hN 3 (je hN 4 5 0))))
          (jr hN 3 (j4 hN hIN (j1
            (j3 ![2, 5] g0) (je hN 5 4 0))))))))))
      fun v hv => forall₂_congr fun p hp => exists_congr fun Y => and_congr_right fun _ =>
        ⟨fun ⟨α, _, ho, he, h1, h2⟩ => ⟨α, ho, he, h1, h2⟩, fun ⟨α, ho, he, h1, h2⟩ =>
            ⟨α, (jh hN ((show p = pair Y α from he) ▸ hN.2.1 _ (hv 0) p hp)).2, ho, he, h1, h2⟩⟩
  have q0Z : ∀ Y ∈ I, ∃ f ∈ xj m, um f ∧ ∃ α, α.IsOrdinal ∧ pair Y α ∈ f := by
    let gL (Y : zZ) : Prop := ∃ f ∈ xj m, um f ∧ ∃ α ∈ xj m, pair Y α ∈ f
    have q21 : jc (xj m) (fun v : fV 1 => gL (v 0)) := j6 (j1 (j3 ![1] uT) (j6 (je hN 0 2 1)))
    let Bad := I.sep fun Y => ¬ gL Y
    have q28 : Bad ∈ PPX := jq.2
      ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hIN (q5 q21)⟩
    have q1n : ∀ Y, Y ∉ Bad := by
      by_contra hne
      have hex : ∃ Y, Y ∈ Bad := by_contra fun ha => hne fun Y hY => ha ⟨Y, hY⟩
      rcases hWO q28 sep_subset hex with ⟨Y₀, hY₀B, q3U⟩; rcases mem_sep.1 hY₀B with ⟨hY₀I, hnH⟩
      have hY₀N := (jq.1 (mem_sep.1 hY₀I).1).2
      have u1 : ∀ W ∈ I, Y₀ ⊂ W → gL W := fun W hWI hYW =>
        by_contra fun hn => hYW.not_ge (q3U W (mem_sep.2 ⟨hWI, hn⟩))
      let seg := I.sep fun W => Y₀ ⊂ W
      have gA : seg ∈ xj m := ja hN hIN
        (j8 (j6 (j1 (jn hY₀N 1)
          (j3 ![1, 0] g0))) fun _ _ =>
          ⟨fun ⟨z, _, he, hs⟩ => (show z = Y₀ from he) ▸ hs, fun hs => ⟨Y₀, hY₀N, rfl, hs⟩⟩)
      have hR : jc (xj m) (fun v : fV 2 => ∃ f ∈ xj m, um f ∧ pair (v 0) (v 1) ∈ f) :=
        j6 (j1 (j3 ![2] uT) (je hN 0 1 2))
      rcases jH hN gA hR
        (fun _ _ _ _ _ _ ⟨_, _, h1, hp1⟩ ⟨_, _, h2, hp2⟩ => gD h1 h2 hp1 hp2)
        with ⟨α₀, hα₀N, hα₀⟩
      have hα₀o : α₀.IsOrdinal := isOrdinal_iff_forall_mem_isTransitive.2
        ⟨fun β hβ γ hγ => by
            rcases (hα₀ β).1 hβ with ⟨W, hWs, _, f, hfN, hf, hWβ⟩
            rcases hf _ hWβ with ⟨_, _, _, hβo, he, _, hb⟩; rcases pair_inj.1 he with ⟨rfl, rfl⟩
            rcases hb γ hγ with ⟨U, hUI, hWU, hUγ⟩
            exact (hα₀ γ).2 ⟨U, mem_sep.2 ⟨hUI, lt_trans (mem_sep.1 hWs).2 hWU⟩,
              hN.2.1 β (hN.2.1 α₀ hα₀N β hβ) γ hγ, f, hfN, hf, hUγ⟩,
          fun β hβ => by
            rcases (hα₀ β).1 hβ with ⟨_, _, _, f, _, hf, hWβ⟩
            rcases hf _ hWβ with ⟨_, _, _, hβo, he, _, _⟩
            cases (pair_inj.1 he).2; exact hβo.isTransitive⟩
      rcases vo hN gA
        (j8 (j1 (j3 ![1] uT)
          (j6 (je hN 0 2 1))) fun _ _ => Iff.rfl) with ⟨F, hFN, hF⟩
      let fI := (sUnion F).sep fun p => ∃ f ∈ F, um f ∧ p ∈ f
      have q0r : fI ∈ xj m := ja hN (zz hN hFN)
        (j4 hN hFN (j1 (j3 ![1] uT) (ju hN.1 0 1)))
      let f₀ := insert (pair Y₀ α₀) fI
      have hf₀N : f₀ ∈ xj m := by
        have hu := kG hN (q0 hN (jD hN hY₀N hα₀N)) q0r
        rwa [show ({pair Y₀ α₀} : zZ) ∪ fI = f₀ from
          ZFSet.ext fun z => by simp [f₀]] at hu
      have hf₀ : um f₀ := fun p hp => by
        rcases mem_insert_iff.1 hp with rfl | hp
        · refine ⟨Y₀, hY₀I, α₀, hα₀o, rfl, fun W hWI hYW => ?_, fun β hβ => ?_⟩
          · rcases hF W (mem_sep.2 ⟨hWI, hYW⟩)
              (let ⟨f, hfN, hf, α, hαN, hp⟩ := u1 W hWI hYW; ⟨f, hfN, hf, α, hαN, hp⟩)
              with ⟨f, hfF, hf, α, hαN, hWα⟩
            exact ⟨α, (hα₀ α).2 ⟨W, mem_sep.2 ⟨hWI, hYW⟩, hαN, f, hN.2.1 F hFN f hfF, hf, hWα⟩,
              mem_insert_iff.2 (inr (mem_sep.2
                ⟨mem_sUnion.2 ⟨f, hfF, hWα⟩, f, hfF, hf, hWα⟩))⟩
          · rcases (hα₀ β).1 hβ with ⟨W, hWs, _, f, _, hf, hWβ⟩
            rcases hF W hWs
              (let ⟨g, hgN, hg, α, hαN, hp⟩ := u1 W (mem_sep.1 hWs).1 (mem_sep.1 hWs).2;
                ⟨g, hgN, hg, α, hαN, hp⟩) with ⟨f', q22, hf', α', _, hWα'⟩
            cases gD hf hf' hWβ hWα'
            exact ⟨W, (mem_sep.1 hWs).1, (mem_sep.1 hWs).2, mem_insert_iff.2 (inr (mem_sep.2
                ⟨mem_sUnion.2 ⟨f', q22, hWα'⟩, f', q22, hf', hWα'⟩))⟩
        · rcases mem_sep.1 hp with ⟨_, f, hfF, hf, hpf⟩
          rcases hf p hpf with ⟨Y, hYI, α, hαo, rfl, h1, h2⟩
          exact ⟨Y, hYI, α, hαo, rfl, fun W hWI hYW => let ⟨β, hβ, hWβ⟩ := h1 W hWI hYW
              ⟨β, hβ, mem_insert_iff.2 (inr (mem_sep.2
                ⟨mem_sUnion.2 ⟨f, hfF, hWβ⟩, f, hfF, hf, hWβ⟩))⟩,
            fun β hβ => let ⟨W, hWI, hYW, hWβ⟩ := h2 β hβ
              ⟨W, hWI, hYW, mem_insert_iff.2 (inr (mem_sep.2
                ⟨mem_sUnion.2 ⟨f, hfF, hWβ⟩, f, hfF, hf, hWβ⟩))⟩⟩
      exact hnH ⟨f₀, hf₀N, hf₀, α₀, hα₀N, mem_insert_iff.2 (inl rfl)⟩
    intro Y hYI
    have ⟨f, hfN, hf, α, _, hp⟩ : gL Y :=
      by_contra fun hn => q1n Y (mem_sep.2 ⟨hYI, hn⟩)
    rcases hf _ hp with ⟨_, _, _, ho, he, _, _⟩
    cases (pair_inj.1 he).2
    exact ⟨f, hfN, hf, α, ho, hp⟩
  have q36 : Q ⊆ kw Q := fun c hc => by
    rcases jb.1 (hQ.1 hc) with ⟨n, rfl⟩; rw [← jM n] at hc ⊢
    rcases hQ.2.2.2 _ hc with ⟨v, huv, hv0, hv1⟩
    exact mem_sep.2 ⟨hc, j7 (jk v), hQ.2.2.1 v (v ++ [false]) ⟨[false], rfl⟩ hv0, qj.2 huv,
      ⟨_, hv0, zB.2 ⟨v, rfl⟩⟩, ⟨_, hv1, xa.2 ⟨v, rfl⟩⟩⟩
  have q2O : ∀ Y ∈ I, Q ⊆ Y := by
    have uv : ∀ (o : Ordinal.{0}) {Y f α}, Y ∈ I → um f → α.IsOrdinal →
        pair Y α ∈ f → α.rank = o → Q ⊆ Y := fun o => by
      induction o using WellFoundedLT.induction with
      | ind o ih =>
        rintro Y f α hYI hf hαo hp rfl
        let seg := I.sep fun W => Y ⊂ W
        have gA : seg ∈ xj m := ja hN hIN
          (j8 (j6 (j1
            (jn (jq.1 (mem_sep.1 hYI).1).2 1)
            (j3 ![1, 0] g0))) fun _ _ =>
            ⟨fun ⟨z, _, he, hs⟩ => (show z = Y from he) ▸ hs, fun hs => ⟨Y, hN.2.1 I hIN Y hYI,
              rfl, hs⟩⟩)
        have hPI : zK seg ∈ I := yy.2.2 seg (jq.2 ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, gA⟩)
            sep_subset
        have hQP : Q ⊆ zK seg := fun c hc => mem_sep.2 ⟨hQX hc, fun W hWs => by
          rcases mem_sep.1 hWs with ⟨hWI, hYW⟩; rcases hf _ hp with ⟨_, _, _, _, he, h1, _⟩
          cases (pair_inj.1 he).1; cases (pair_inj.1 he).2
          rcases h1 W hWI hYW with ⟨β, hβ, hWβ⟩
          exact ih β.rank (rank_lt_of_mem hβ) hWI hf (hαo.mem hβ) hWβ rfl hc⟩
        have hYP : Y ⊆ zK seg := fun c hc => mem_sep.2
          ⟨(jq.1 (mem_sep.1 hYI).1).1 hc, fun W hWs => (mem_sep.1 hWs).2.1 hc⟩
        by_cases heq : Y = zK seg
        · exact heq ▸ hQP
        · rcases uO (zK seg) hPI Y hYI with hle | hge
          · by_cases hye : Y = kw (zK seg)
            · exact fun c hc => (hye.symm ▸ w9 hQP (q36 hc))
            · have hcs : kw (zK seg) ∈ seg := mem_sep.2
                ⟨yy.2.1 _ hPI, hle, fun h => hye (subset_antisymm hle h)⟩
              have hfp : kw (zK seg) = zK seg := subset_antisymm (yT _)
                fun c hc => (show c ∈ X ∧ ∀ W ∈ seg, c ∈ W from mem_sep.1 hc).2 _ hcs
              let F := I.sep fun W => zK seg ⊆ W
              have hFP : F ∈ PPX := jq.2
                ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hIN (j8 (j6 (j1
                    (jn (hN.2.1 I hIN _ hPI) 1) (jL hN 1 0)))
                    fun _ _ => ⟨fun ⟨p, _, he, hs⟩ => (he : p = zK seg) ▸ hs,
                      fun hs => ⟨zK seg, hN.2.1 I hIN _ hPI, rfl, hs⟩⟩)⟩
              have hCF : k5 F := ⟨mem_sep.2 ⟨yy.1, (jq.1 (mem_sep.1 hPI).1).1⟩,
                  fun W hWF => mem_sep.2 ⟨yy.2.1 W (mem_sep.1 hWF).1, hfp ▸ w9 (mem_sep.1 hWF).2⟩,
                  fun S hSP hSF => mem_sep.2
                    ⟨yy.2.2 S hSP fun _ h => (mem_sep.1 (hSF h)).1,
                      fun c hc => mem_sep.2 ⟨(mem_sep.1 hc).1,
                        fun W hWS => (mem_sep.1 (hSF hWS)).2 hc⟩⟩⟩
              exact elim (heq (subset_antisymm hYP (mem_sep.1 (fj hFP hCF hYI)).2))
          · exact elim (heq (subset_antisymm hYP hge))
    intro Y hYI; rcases q0Z Y hYI with ⟨f, _, hf, α, ho, hp⟩; exact uv α.rank hYI hf ho hp rfl
  have hQZ : Q ⊆ Z := q2O Z hZI; rcases jq.1 (mem_sep.1 hZI).1 with ⟨hZX, hZN⟩
  refine ⟨Z, kl.2 ⟨fun _ h => hXw (hZX h), hZN⟩, hZX,
    fun _ h => hXw (hZX h), hQZ hQ.2.1, q3r, fun u hu => ?_⟩
  rw [← q3j] at hu; rcases mem_sep.1 hu with ⟨_, d, hdZ, hp, ⟨d0, hd0, h0⟩, ⟨d1, hd1, h1⟩⟩
  rcases jb.1 (hXw (hZX hdZ)) with ⟨n, rfl⟩; rw [← jM n] at hp h0 h1
  rw [(q4 (u := zl n) (b := false)).1 h0] at hd0; rw [(q4 (u := zl n) (b := true)).1 h1] at hd1
  exact ⟨zl n, qj.1 hp, hd0, hd1⟩
private def qS (r : zZ) (m : ℕ) : lB := open Classical in
  List.ofFn fun i : Fin m => if j7 i.1 ∈ r then true else false
private theorem qv (r : zZ) (m : ℕ) : (qS r m).length = m := List.length_ofFn
private theorem zO (r : zZ) {m i : ℕ} (hi : i < m) :
    (qS r m)[i]'(by simp [qS, hi]) = (open Classical in if j7 i ∈ r then true else false) := by
  simp [qS]
private theorem yo (r : zZ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    qS r m₁ <+: qS r m₂ := by
  refine ⟨(qS r m₂).drop m₁, ext_getElem (by simp [qS, h]) fun i h1 h2 => ?_⟩
  by_cases hi : i < m₁
  · rw [getElem_append_left (by simp [qS, hi])]
    simp [qS]
  · have hge : (qS r m₁).length ≤ i := by rw [qv]; omega
    rw [getElem_append_right hge, getElem_drop]; congr 1; rw [qv]; omega
private def xq (r p : zZ) : Prop := ∀ m : ℕ, qB (qS r m) ∈ p
private theorem u7 {N : sZ} (hN : IsTransitiveZFModel N) :
    jc N (fun v : fV 2 => xq (v 0) (v 1)) := by
  have hw := jC hN; have he0 := jJ hN; have he1 := q0 hN he0
  refine j8 (j9 hN hw (jX hN 1
    (j1 (zt hN 2 3)
      (jr hN 2 (j1
        (jp (ju hN.1 4 0)
          (j6 (j1 (jn he1 5) (je hN 4 5 3))))
        (jp (q5 (ju hN.1 4 0))
          (j6 (j1 (jn he0 5) (je hN 4 5 3)))))))))
    fun v _ => ⟨fun h m => ?_, fun h mz hmw => ?_⟩
  · rcases h (j7 m) (j2 m) with ⟨t, htp, hbt, q2C⟩
    rcases qA hbt with ⟨l, hlm, rfl⟩
    have heq : l = qS (v 0) m := ext_getElem (by simp [hlm, qS]) fun i h1 h2 => by
      have hi : i < m := by omega
      rcases q2C (j7 i) (jS.2 hi) with ⟨ht, hf⟩; rw [zO (v 0) hi]
      by_cases hir : j7 i ∈ v 0
      · rw [if_pos hir]
        rcases ht hir with ⟨o, _, ho, hm⟩
        have hm' : pair (j7 i) {∅} ∈ qB l := (show o = {∅} from ho) ▸ hm
        rcases qr.1 hm' with ⟨j, hj⟩; rcases pair_inj.1 hj with ⟨hij, hb⟩
        cases jF.1 hij
        exact (kt (b₁ := true) hb).symm
      · rw [if_neg hir]
        rcases hf hir with ⟨o, _, ho, hm⟩
        have hm' : pair (j7 i) ∅ ∈ qB l := (show o = ∅ from ho) ▸ hm; rcases qr.1 hm' with ⟨j, hj⟩
        rcases pair_inj.1 hj with ⟨hij, hb⟩
        cases jF.1 hij
        exact (kt (b₁ := false) hb).symm
    exact heq ▸ htp
  · rcases jb.1 hmw with ⟨m, rfl⟩
    have hbm : IsBinSeqOfLen (j7 m) (qB (qS (v 0) m)) := by
      have hb0 := zf (qS (v 0) m); rwa [qv] at hb0
    refine ⟨qB (qS (v 0) m), h m, hbm, fun iz hiz => ?_⟩
    rcases z2.1 hiz with ⟨i, hi, rfl⟩
    refine ⟨fun hir => ⟨{∅}, he1, rfl, ?_⟩, fun hir => ⟨∅, he0, rfl, ?_⟩⟩
    · have q0Y : j7 i ∈ v 0 := hir
      exact show pair (j7 i) {∅} ∈ qB (qS (v 0) m) from
        qr.2 ⟨⟨i, by rw [qv]; exact hi⟩, by simp only [get_eq_getElem, zO _ hi, q0Y, ↓reduceIte,
          qV]⟩
    · have q0Y : j7 i ∉ v 0 := hir
      exact show pair (j7 i) ∅ ∈ qB (qS (v 0) m) from
        qr.2 ⟨⟨i, by rw [qv]; exact hi⟩, by simp [get_eq_getElem, zO _ hi, q0Y, qV]⟩
private def zE (k : ℕ) : zZ :=
  zS.sep fun e => qR e ∈ flR (2 * k + 1) ∧ ∀ r ∈ flR (2 * k), ¬ xq r e
private theorem v9 {k : ℕ} {e : zZ} :
    e ∈ zE k ↔ e ∈ zS ∧ qR e ∈ flR (2 * k + 1) ∧ ∀ r ∈ flR (2 * k), ¬ xq r e :=
  mem_sep
private theorem vW {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N) :
    jc N (fun v : fV 2 => v 1 = qR (v 0)) :=
  j8 (j1
    (jr hN 1 (j1 (jx (jC hN) 2)
      (jX hN 0 (j5 hN 2 3 (hv zw)))))
    (j9 hN (jC hN)
      (jp (jX hN 0 (j5 hN 2 3 (hv zw)))
        (ju hN.1 2 1)))) fun v _ =>
    ⟨fun ⟨h1, h2⟩ => ZFSet.ext fun c => ⟨fun hc => mem_sep.2 (h1 c hc),
          fun hc => let ⟨hw, he⟩ := mem_sep.1 hc; h2 c hw he⟩,
      fun he => ⟨fun _ hc => mem_sep.1 (he ▸ hc),
        fun c hw he' => by change c ∈ v 1; rw [he]; exact mem_sep.2 ⟨hw, he'⟩⟩⟩
private theorem ke :
    (∀ k : ℕ, zE k ∈ flM) ∧
    ∃ eseq ∈ flM, ∀ z, z ∈ eseq ↔ ∃ k : ℕ, z = pair (j7 k) (zE k) := by
  have hM := jT; have hv := xH; have hw := jC hM; rcases ue with ⟨hRM, rseq, fF, gH⟩
  have uX : jc flM (fun v : fV 3 => v 2 ∈ zS ∧ qR (v 2) ∈ v 1 ∧ ∀ r ∈ v 0, ¬ xq r (v 2)) :=
    j8 (j1 (jx zM 2) (j1
      (j6 (j1 (j3 ![2, 3] (vW hM hv))
        (ju hM.1 3 1)))
      (jr hM 0 (q5 (j3 ![3, 2] (u7 hM))))))
      fun v hv' => and_congr_right fun _ => and_congr
        ⟨fun ⟨c, _, hc, hm⟩ => (show c = qR (v 2) from hc) ▸ hm,
          fun hm => ⟨qR (v 2), wp hM hv (hv' 2), rfl, hm⟩⟩ Iff.rfl
  have q0X : ∀ k : ℕ, zE k ∈ flM := fun k => by
    have heq : zE k = zS.sep (fun e => e ∈ zS ∧ qR e ∈ flR (2 * k + 1) ∧
        ∀ r ∈ flR (2 * k), ¬ xq r e) := ZFSet.ext fun e => by simp [zE]
    rw [heq]; exact ja hM zM
      (j8 (j6 (j1 (jn (hRM (2 * k)) 1)
        (j6 (j1 (jn (hRM (2 * k + 1)) 2)
          (j3 ![1, 2, 0] uX))))) fun v _ =>
        ⟨fun ⟨r0, _, h0, r1, _, h1, hm⟩ => by
            have h0' : r0 = flR (2 * k) := h0; have h1' : r1 = flR (2 * k + 1) := h1
            have hm' : v 0 ∈ zS ∧ qR (v 0) ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r (v 0) := hm
            rwa [h0', h1'] at hm',
          fun hm => ⟨_, hRM (2 * k), rfl, _, hRM (2 * k + 1), rfl, hm⟩⟩)
  rcases yp hM hw (fun k => j7 (2 * k)) (fun _ => j2 _)
    (fun _ y y' => y' = insert (insert y y) (insert y y))
    (j8 (j6 (j1 (zx hM 1 3) (zx hM 3 2)))
      fun v hv' => ⟨fun ⟨s, _, hs, hy⟩ =>
          Eq.trans (hy : v 2 = insert s s) (congrArg (fun t => insert t t) (hs : s = insert (v 1)
            (v 1))),
        fun hy => ⟨_, kr hM (hv' 1), rfl, hy⟩⟩)
    (fun n _ _ => by simp [j7, show 2 * (n + 1) = 2 * n + 2 by omega]) with ⟨dbl, q2B, fp⟩
  have q4e : jc flM (fun v : fV 2 => ∃ d ∈ ZFSet.omega, pair (v 0) d ∈ dbl ∧
        ∃ d1 ∈ ZFSet.omega, d1 = insert d d ∧ ∃ r0 ∈ flM, pair d r0 ∈ rseq ∧
            ∃ r1 ∈ flM, pair d1 r1 ∈ rseq ∧ (∀ e ∈ v 1, e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) ∧
              ∀ e ∈ zS, (e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) → e ∈ v 1) :=
    j4 hM hw (j1 (j5 hM 0 2 q2B)
      (j4 hM hw (j1 (zx hM 2 3)
        (j6 (j1 (j5 hM 2 4 fF)
          (j6 (j1 (j5 hM 3 5 fF)
            (j1 (jr hM 1 (j3 ![4, 5, 6] uX))
              (j9 hM zM
                (jp (j3 ![4, 5, 6] uX) (ju hM.1 6 1)))))))))))
  have wx : ∀ (k : ℕ) (E : zZ), (∃ d ∈ ZFSet.omega, pair (j7 k) d ∈ dbl ∧
        ∃ d1 ∈ ZFSet.omega, d1 = insert d d ∧ ∃ r0 ∈ flM, pair d r0 ∈ rseq ∧
            ∃ r1 ∈ flM, pair d1 r1 ∈ rseq ∧ (∀ e ∈ E, e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) ∧
              ∀ e ∈ zS, (e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) → e ∈ E) →
      E = zE k := by
    rintro k E ⟨d, _, hd, d1, _, hd1, r0, _, hr0, r1, _, hr1, h1, h2⟩
    rcases (fp _).1 hd with ⟨k', hk'⟩; rcases pair_inj.1 hk' with ⟨hk1, rfl⟩
    cases jF.1 hk1; subst hd1
    rcases (gH _).1 hr0 with ⟨n0, hn0⟩; rcases pair_inj.1 hn0 with ⟨q3W, rfl⟩
    cases jF.1 q3W
    rcases (gH _).1 hr1 with ⟨n1, hn1⟩; rcases pair_inj.1 hn1 with ⟨q4g, rfl⟩
    cases (jF (m := 2 * k + 1)).1 q4g
    exact ZFSet.ext fun e => ⟨fun he => mem_sep.2 (h1 e he),
      fun he => let ⟨hs, h⟩ := mem_sep.1 he; h2 e hs ⟨hs, h⟩⟩
  have hR : jc flM (fun v : fV 2 => ∃ E ∈ flM, v 1 = pair (v 0) E ∧
        ∃ d ∈ ZFSet.omega, pair (v 0) d ∈ dbl ∧ ∃ d1 ∈ ZFSet.omega, d1 = insert d d ∧
            ∃ r0 ∈ flM, pair d r0 ∈ rseq ∧ ∃ r1 ∈ flM, pair d1 r1 ∈ rseq ∧
                (∀ e ∈ E, e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) ∧
                ∀ e ∈ zS, (e ∈ zS ∧ qR e ∈ r1 ∧ ∀ r ∈ r0, ¬ xq r e) → e ∈ E) :=
    j6 (j1 (jm hM 0 2 1) (j3 ![0, 2] q4e))
  rcases jH hM hw hR (fun kz hkw z₁ _ z₂ _ ⟨E₁, _, hz₁, h₁⟩ ⟨E₂, _, hz₂, h₂⟩ => by
    rcases jb.1 hkw with ⟨k, rfl⟩
    exact Eq.trans hz₁ (Eq.trans (congrArg (pair (j7 k))
      ((wx k E₁ h₁).trans (wx k E₂ h₂).symm)) (Eq.symm hz₂))) with ⟨eseq, heM, he⟩
  refine ⟨q0X, eseq, heM, fun z => (he z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨kz, hkw, _, E, _, hze, hE⟩
    rcases jb.1 hkw with ⟨k, rfl⟩; exact ⟨k, Eq.trans hze (congrArg (pair (j7 k)) (wx k E hE))⟩
  · rintro ⟨k, rfl⟩
    exact ⟨j7 k, j2 k, jD hM (jQ hM k) (q0X k),
      zE k, q0X k, rfl, j7 (2 * k), j2 _, (fp _).2 ⟨k, rfl⟩,
      j7 (2 * k + 1), j2 _, rfl,
      flR (2 * k), hRM _, (gH _).2 ⟨2 * k, rfl⟩,
      flR (2 * k + 1), hRM _, (gH _).2 ⟨2 * k + 1, rfl⟩,
      fun _ he => mem_sep.1 he, fun _ _ h => mem_sep.2 h⟩
private def xl (Y : zZ) (j : ℕ) (b : Bool) : Prop := if b then ∃ e ∈ zE j, zP Y ⊆ e
  else ∀ q₁ ∈ zS, q₁ ⊆ zP Y → ∀ e ∈ zE j, ¬ q₁ ⊆ e
private theorem xQ {Z Y : zZ} (hZ : Z ⊆ ZFSet.omega) (hZY : Z ⊆ Y)
    {j : ℕ} {b : Bool} (h : xl Y j b) : xl Z j b := by
  have qt := (xP hZ).2 hZY
  cases b
  · exact fun q₁ hq₁ hqZ e he hqe => h q₁ hq₁ (fun _ ht => qt (hqZ ht)) e he hqe
  · rcases h with ⟨e, he, hYe⟩; exact ⟨e, he, fun _ ht => hYe (qt ht)⟩
private theorem u4 (K : ℕ) {X : zZ} (hXR : X ∈ flR (2 * K)) (hX : qG X) :
    ∃ Y ∈ flR (2 * K), ∃ τ₀ : bN, Y ⊆ X ∧ qG Y ∧ ∀ j < K, xl Y j (τ₀ j) := by
  have ul : ∀ J ≤ K, ∃ Y ∈ flR (2 * K), ∃ τ₀ : bN, Y ⊆ X ∧ qG Y ∧
      ∀ j < J, xl Y j (τ₀ j) := fun J => by
    induction J with
    | zero =>
      exact fun _ => ⟨X, hXR, fun _ => false, fun _ h => h, hX,
        fun j hj => elim (Nat.not_lt_zero j hj)⟩
    | succ J ih =>
      intro hJK
      rcases ih (le_of_lt hJK) with ⟨Y, hYR, τ₀, hYX, hYP, uu⟩
      by_cases hex : ∃ q₁ ∈ zS, q₁ ⊆ zP Y ∧ ∃ e ∈ zE J, q₁ ⊆ e
      · rcases hex with ⟨q₁, hq₁S, hqY, e, heE, hqe⟩
        rcases v9.1 heE with ⟨heS, heR, _⟩; rcases q7.1 (xR.1 heS) with ⟨_, q1B, heP⟩
        rcases q7.1 (xR.1 hq₁S) with ⟨_, q04, hqP⟩
        have q3c : qR e ∈ flR (2 * K) := wc (by omega) heR; have hN := qM (2 * K)
        let W := Y.sep fun c => c ∈ qR e
        have hWR : W ∈ flR (2 * K) := kl.2
          ⟨fun _ h => hYP.1 (mem_sep.1 h).1, ja hN (kl.1 hYR).2 (jx (kl.1 q3c).2 0)⟩
        have q3X : ∀ u v : lB, u <+: v → j7 (jk v) ∈ W → j7 (jk u) ∈ W := fun u v huv hv =>
          mem_sep.2 ⟨hYP.2.2.1 u v huv (mem_sep.1 hv).1, heP.2.2.1 u v huv (mem_sep.1 hv).2⟩
        have hqW : qR q₁ ⊆ W := fun c hc => by
          rcases jb.1 (hqP.1 hc) with ⟨n, rfl⟩; rw [← jM n] at hc ⊢; have htp := qo.1 hc
          exact mem_sep.2 ⟨xp.1 (hqY htp), qo.2 (hqe htp)⟩
        rcases gU hWR q3X hqP hqW with ⟨Z, hZR, hZW, hZP⟩
        have hZY : Z ⊆ Y := fun _ h => (mem_sep.1 (hZW h)).1
        have hZe : zP Z ⊆ e := by
          rw [← y4 q1B]; exact (xP hZP.1).2 fun _ h => (mem_sep.1 (hZW h)).2
        refine ⟨Z, hZR, fun j => if j = J then true else τ₀ j,
          fun _ h => hYX (hZY h), hZP, fun j hj => ?_⟩
        rcases lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · dsimp only; rw [if_neg (ne_of_lt hlt)]; exact xQ hZP.1 hZY (uu j hlt)
        · dsimp only; rw [if_pos rfl]; exact ⟨e, heE, hZe⟩
      · refine ⟨Y, hYR, fun j => if j = J then false else τ₀ j, hYX, hYP, fun j hj => ?_⟩
        rcases lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · dsimp only; rw [if_neg (ne_of_lt hlt)]; exact uu j hlt
        · dsimp only; rw [if_pos rfl]; exact fun q₁ hq₁ hqY e he hqe => hex ⟨q₁, hq₁, hqY, e, he,
          hqe⟩
  exact ul K le_rfl
private def yi (X : zZ) (u : lB) : Prop := j7 (jk (u ++ [false])) ∈ X ∧ j7 (jk (u ++ [true])) ∈ X
private def qP (X : zZ) (t : lB) : lB := open Classical in
  if h : ∃ c : ℕ, t <+: zl c ∧ yi X (zl c) then zl (find h) else t
private theorem qm {X : zZ} (hX : qG X) {t : lB}
    (ht : j7 (jk t) ∈ X) :
    t <+: qP X t ∧ yi X (qP X t) ∧
    ∀ u : lB, jk u < jk (qP X t) → ¬ (t <+: u ∧ yi X u) := by
  classical
  have hex : ∃ c : ℕ, t <+: zl c ∧ yi X (zl c) := by
    rcases hX.2.2.2 t ht with ⟨v, htv, hv0, hv1⟩
    exact ⟨jk v, by rw [zu]; exact ⟨htv, hv0, hv1⟩⟩
  have hms : qP X t = zl (find hex) := dif_pos hex; rw [hms, jM]
  rcases find_spec hex with ⟨h1, h2⟩
  refine ⟨h1, h2, fun u hlt hu => find_min hex hlt ?_⟩
  rwa [zu]
private def kJ (X ct cw : zZ) : Prop := pair ct cw ∈ ks ∧
  (∃ c0 ∈ X, pair cw c0 ∈ x7) ∧ (∃ c1 ∈ X, pair cw c1 ∈ xC) ∧
  ∀ c' ∈ cw, ¬ (pair ct c' ∈ ks ∧ (∃ c0 ∈ X, pair c' c0 ∈ x7) ∧ (∃ c1 ∈ X, pair c' c1 ∈ xC))
private theorem yw {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N)
    {X : zZ} (hX : X ∈ N) :
    jc N (fun v : fV 2 => kJ X (v 0) (v 1)) := by
  have hp := hv kg; have hs0 := hv z1; have hs1 := hv zk
  have ok : jc N (fun v : fV 2 => pair (v 0) (v 1) ∈ ks ∧
      (∃ c0 ∈ X, pair (v 1) c0 ∈ x7) ∧ (∃ c1 ∈ X, pair (v 1) c1 ∈ xC)) :=
    j1 (j5 hN 0 1 hp)
      (j1 (j4 hN hX (j5 hN 1 2 hs0))
        (j4 hN hX (j5 hN 1 2 hs1)))
  exact j8 (j1 ok (jr hN 1 (q5 (j3 (![0, 2] : Fin 2 → Fin 3) ok))))
    fun _ _ => ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩,
      h4⟩⟩
private theorem xk {X : zZ} (hX : qG X) {t : lB}
    (ht : j7 (jk t) ∈ X) {cw : zZ} (hcw : cw ∈ ZFSet.omega) :
    kJ X (j7 (jk t)) cw ↔ cw = j7 (jk (qP X t)) := by
  rcases jb.1 hcw with ⟨c, rfl⟩; rcases qm hX ht with ⟨hpr, ⟨hs0, hs1⟩, uf⟩
  have hok : ∀ u : lB, (pair (j7 (jk t)) (j7 (jk u)) ∈ ks ∧ (∃ c0 ∈ X, pair (j7 (jk u)) c0 ∈ x7) ∧
        (∃ c1 ∈ X, pair (j7 (jk u)) c1 ∈ xC)) ↔
      t <+: u ∧ yi X u := fun u =>
    and_congr qj (and_congr
      ⟨fun ⟨c0, h0, hm⟩ => ((q4 (b := false)).1 hm) ▸ h0, fun h0 => ⟨_, h0, zB.2 ⟨u, rfl⟩⟩⟩
      ⟨fun ⟨c1, h1, hm⟩ => ((q4 (b := true)).1 hm) ▸ h1, fun h1 => ⟨_, h1, xa.2 ⟨u, rfl⟩⟩⟩)
  constructor
  · rintro ⟨h1, h2, h3, hlt⟩
    rw [← jM c] at h1 h2 h3 ⊢; have hu := (hok (zl c)).1 ⟨h1, h2, h3⟩
    refine congrArg j7 (le_antisymm (by_contra fun hgt => ?_)
      (by_contra fun fB => uf _ (by omega) hu))
    have q38 : jk (qP X t) < c := by rw [jM c] at hgt; omega
    exact hlt (j7 (jk (qP X t))) (jS.2 q38)
      ((hok (qP X t)).2 ⟨hpr, hs0, hs1⟩)
  · intro hce; cases jF.1 hce
    refine ⟨((hok _).2 ⟨hpr, hs0, hs1⟩).1, ((hok _).2 ⟨hpr, hs0, hs1⟩).2.1,
      ((hok _).2 ⟨hpr, hs0, hs1⟩).2.2, fun c' hc' hn => ?_⟩
    rcases z2.1 hc' with ⟨j, hj, rfl⟩; rw [← jM j] at hn hj; exact uf (zl j) hj ((hok _).1 hn)
private theorem wC {m : ℕ} {X : zZ} (hX : qG X)
    (φ : lB → lB) (wOf : lB → lB)
    (h0 : φ [] = [])
    (q2f : ∀ u, j7 (jk (φ u)) ∈ X)
    (hw : ∀ u, φ u <+: wOf u ∧ wOf u ++ [false] <+: φ (u ++ [false]) ∧
      wOf u ++ [true] <+: φ (u ++ [true]))
    {R : zZ} (hRN : R ∈ xj m)
    (hR : ∀ z, z ∈ R ↔ ∃ u : lB, z = pair (j7 (jk u)) (j7 (jk (φ u)))) :
    ∃ Y ∈ flR m, Y ⊆ X ∧ qG Y ∧ (∀ v, j7 (jk v) ∈ Y ↔ ∃ u, v <+: φ u) ∧ ∀ r, xq r (zP Y) →
        ∀ n : ℕ, ∃ (u : lB) (b : Bool), u.length = n ∧
          φ (u ++ [b]) = qS r (φ (u ++ [b])).length := by
  have hN := qM m; have hwN := jC hN
  let Y := ZFSet.omega.sep fun c => ∃ cu ∈ ZFSet.omega, ∃ d ∈ ZFSet.omega,
    pair cu d ∈ R ∧ pair c d ∈ ks
  have hYR : Y ∈ flR m := kl.2 ⟨sep_subset, ja hN hwN
    (j4 hN hwN (j4 hN hwN
      (j1 (j5 hN 1 2 hRN)
        (j5 hN 0 2 (kC m kg)))))⟩
  have hYm : ∀ v, j7 (jk v) ∈ Y ↔ ∃ u, v <+: φ u := fun v =>
    mem_sep.trans ⟨fun ⟨_, _, _, _, _, hd, hp⟩ => by
        rcases (hR _).1 hd with ⟨u, hu⟩; rcases pair_inj.1 hu with ⟨_, rfl⟩
        exact ⟨u, qj.1 hp⟩,
      fun ⟨u, hp⟩ => ⟨j2 _, _, j2 _, _, j2 _, (hR _).2 ⟨u, rfl⟩, qj.2 hp⟩⟩
  have hφmono : ∀ {u v : lB}, u <+: v → φ u <+: φ v := by
    rintro u _ ⟨t, rfl⟩
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t b ih =>
      rw [← List.append_assoc]
      rcases hw (u ++ t) with ⟨h1, h0', h1'⟩
      refine ih.trans (h1.trans ?_)
      cases b
      · exact (List.prefix_append (wOf (u ++ t)) [false]).trans h0'
      · exact (List.prefix_append (wOf (u ++ t)) [true]).trans h1'
  have hφincomp : ∀ {u v : lB} {b : Bool}, u ++ [b] <+: v →
      wOf u ++ [b] <+: φ v := fun {u v b} h => by
    have := hφmono h
    cases b
    · exact (hw u).2.1.trans this
    · exact (hw u).2.2.trans this
  have hYX : Y ⊆ X := fun c hc => by
    rcases jb.1 (mem_sep.1 hc).1 with ⟨n, rfl⟩; rw [← jM n] at hc ⊢
    rcases (hYm _).1 hc with ⟨u, hp⟩; exact hX.2.2.1 _ _ hp (q2f u)
  have hYP : qG Y := ⟨sep_subset, (hYm []).2 ⟨[], nil_prefix⟩,
    fun u v huv hv => let ⟨t, hvt⟩ := (hYm v).1 hv; (hYm u).2 ⟨t, huv.trans hvt⟩,
    fun v hv => by
      rcases (hYm v).1 hv with ⟨u, hvu⟩; rcases hw u with ⟨h1, h0', h1'⟩
      exact ⟨wOf u, hvu.trans h1, (hYm _).2 ⟨u ++ [false], h0'⟩, (hYm _).2 ⟨u ++ [true], h1'⟩⟩⟩
  refine ⟨Y, hYR, hYX, hYP, hYm, fun r hbr => ?_⟩
  have q2e : ∀ k : ℕ, ∃ u : lB, u.length = k ∧ φ u = qS r (φ u).length := fun k => by
    induction k with
    | zero => exact ⟨[], rfl, by simp [h0, qS]⟩
    | succ k ih =>
      rcases ih with ⟨u, w6, hu⟩
      classical
      let b : Bool := if j7 (wOf u).length ∈ r then true else false
      let M := (φ (u ++ [b])).length
      rcases (hYm _).1 (xp.1 (hbr M)) with ⟨v, hrv⟩
      have hwb : wOf u ++ [b] <+: φ (u ++ [b]) := by
        cases b
        · exact (hw u).2.1
        · exact (hw u).2.2
      have q4v : (φ u).length ≤ (wOf u).length ∧ (wOf u).length + 1 ≤ M :=
        ⟨(hw u).1.length_le, by simpa using hwb.length_le⟩
      have huv : u <+: v := by
        by_contra hnp
        have fe : ∀ (a c : lB), ¬ a <+: c → (∀ d, d <+: a → c <+: d → c = a) →
            ∃ (p : lB) (ba : Bool), p ++ [ba] <+: a ∧ p ++ [!ba] <+: c := by
          intro a
          induction a with
          | nil => intro c h _; exact elim (h nil_prefix)
          | cons x a iha =>
            intro c h hc
            cases c with
            | nil => exact elim (h (hc (x :: a) prefix_rfl nil_prefix ▸ prefix_rfl))
            | cons y c =>
              by_cases hxy : x = y
              · subst hxy
                rcases iha c (fun hp => h (cons_prefix_cons.2 ⟨rfl, hp⟩))
                  (fun d hd hcd => (List.cons.inj (hc (x :: d)
                    (cons_prefix_cons.2 ⟨rfl, hd⟩)
                    (cons_prefix_cons.2 ⟨rfl, hcd⟩))).2) with ⟨p, ba, h1, h2⟩
                exact ⟨x :: p, ba, cons_prefix_cons.2 ⟨rfl, h1⟩, cons_prefix_cons.2 ⟨rfl, h2⟩⟩
              · refine ⟨[], x, by simp, ?_⟩
                cases x <;> cases y <;> simp at hxy ⊢
        by_cases hvu : v <+: u
        · have hle := (hφmono hvu).length_le
          have q4f := hrv.length_le; rw [qv] at q4f; omega
        · rcases fe u v hnp (fun _ hd hvd => elim (hvu (hvd.trans hd)))
            with ⟨p, bu, hpu, hpv⟩
          have h1 : wOf p ++ [bu] <+: φ v :=
            ((hφincomp hpu).trans (hu ▸ yo r (by omega))).trans hrv
          have h2 : wOf p ++ [!bu] <+: φ v := hφincomp hpv
          have heq := List.IsPrefix.eq_of_length
            ((prefix_or_prefix_of_prefix h1 h2).elim id fun h =>
              (List.IsPrefix.eq_of_length h (by simp)) ▸ prefix_rfl) (by simp)
          have : bu = !bu := by simp at heq
          cases bu <;> simp at this
      rcases huv with ⟨t, rfl⟩
      cases t with
      | nil =>
        have hle := hrv.length_le; simp [qv] at hle; omega
      | cons b' t' =>
        have q2T : u ++ [b'] <+: u ++ b' :: t' := ⟨t', by simp⟩
        have hwv : wOf u ++ [b'] <+: φ (u ++ b' :: t') := hφincomp q2T
        have q4d : b' = b := by
          have h1 : (φ (u ++ b' :: t'))[(wOf u).length]'(by
            have := hwv.length_le; simp at this; omega) = b' := by
            rcases hwv with ⟨s, hs⟩; simp [← hs]
          have h2 : (φ (u ++ b' :: t'))[(wOf u).length]'(by
            have := hwv.length_le; simp at this; omega) = b := by
            rcases hrv with ⟨s, hs⟩
            have fB : (wOf u).length < (qS r M).length := by rw [qv]; omega
            simp only [← hs, getElem_append_left fB]; exact zO r (by omega)
          exact h1.symm.trans h2
        subst q4d; have hp1 : φ (u ++ [b]) <+: φ (u ++ b :: t') := hφmono q2T
        have heq : φ (u ++ [b]) = qS r M := by
          rcases prefix_or_prefix_of_prefix hp1 hrv with h | h
          · exact List.IsPrefix.eq_of_length h (by rw [qv])
          · exact (List.IsPrefix.eq_of_length h (by rw [qv])).symm
        exact ⟨u ++ [b], by simp [w6], heq⟩
  intro n; rcases q2e (n + 1) with ⟨v, gC, vu⟩
  rcases eq_nil_or_concat v with rfl | ⟨u, b, rfl⟩
  · simp at gC
  · rw [concat_eq_append] at gC vu
    exact ⟨u, b, by simp at gC; exact gC, vu⟩
private theorem gf (k : ℕ) {X : zZ} (hXR : X ∈ flR (2 * k)) (hX : qG X) :
    ∃ Y ∈ flR (2 * (k + 1)), Y ⊆ X ∧ qG Y ∧ zP Y ∈ zE k := by
  classical
  rcases kS (2 * k) with ⟨g, hgN, _, gt⟩; have hN := qM (2 * k + 1); have hv := kC (2 * k + 1)
  have hw := jC hN; have hXN : X ∈ xj (2 * k + 1) := (kl.1 (wc (by omega) hXR)).2
  let wD (u t : lB) (b : Bool) : lB :=
    let w := qP X t
    let wb := qP X (w ++ [b])
    wb ++ [if pair (j7 u.length) (j7 wb.length) ∈ g then false else true]
  let φ : lB → lB := fun u =>
    List.recOn u.reverse [] fun b _ acc => wD (u.take (u.length - 1)) acc b
  let φRev : lB → lB := fun r => List.recOn r [] fun b r' acc =>
      let w := qP X acc
      let wb := qP X (w ++ [b])
      wb ++ [if pair (j7 r'.length) (j7 wb.length) ∈ g then false else true]
  let ψ (u : lB) : lB := φRev u.reverse
  have hψ0 : ψ [] = [] := rfl
  have hψs : ∀ u b, ψ (u ++ [b]) = wD u (ψ u) b := fun u b => by
    simp [ψ, φRev, wD]
  have hψX : ∀ u, j7 (jk (ψ u)) ∈ X := fun u => by
    induction u using List.reverseRecOn with
    | nil => exact hX.2.1
    | append_singleton u b ih =>
      rw [hψs]; dsimp only [wD]
      have hwb : j7 (jk (qP X (ψ u) ++ [b])) ∈ X := by
        cases b
        · exact (qm hX ih).2.1.1
        · exact (qm hX ih).2.1.2
      rcases (qm hX hwb).2.1 with ⟨h0, h1⟩
      split_ifs
      · exact h0
      · exact h1
  have ux : ∀ b : Bool, ∃ S : zZ → zZ → zZ → Prop,
      jc (xj (2 * k + 1)) (fun v : fV 3 => S (v 0) (v 1) (v 2)) ∧
      ∀ u y, y ∈ ZFSet.omega → (S (j7 (jk u)) (j7 (jk (ψ u))) y ↔
          y = j7 (jk (ψ (u ++ [b])))) := fun b => by
    let gh := if b then xC else x7
    have q0A : gh ∈ xj (2 * k + 1) := by
      cases b
      · exact hv z1
      · exact hv zk
    let S (cu ct cy : zZ) : Prop := ∃ m ∈ ZFSet.omega, pair cu m ∈ vU ∧
        ∃ cw ∈ ZFSet.omega, kJ X ct cw ∧ ∃ cwb0 ∈ ZFSet.omega, pair cw cwb0 ∈ gh ∧
            ∃ cwb ∈ ZFSet.omega, kJ X cwb0 cwb ∧ ∃ lw ∈ ZFSet.omega, pair cwb lw ∈ vU ∧
                ((pair m lw ∈ g ∧ pair cwb cy ∈ x7) ∨ (pair m lw ∉ g ∧ pair cwb cy ∈ xC))
    have hms := yw hN hv hXN; have hln := hv vq
    have kn : jc (xj (2 * k + 1)) (fun v : fV 3 => S (v 0) (v 1) (v 2)) :=
      j4 hN hw (j1 (j5 hN 0 3 hln)
        (j4 hN hw (j1 (j3 ![1, 4] hms)
          (j4 hN hw (j1 (j5 hN 4 5 q0A)
            (j4 hN hw (j1 (j3 ![5, 6] hms)
              (j4 hN hw (j1 (j5 hN 6 7 hln)
                (qJ
                  (j1 (j5 hN 3 7 hgN)
                    (j5 hN 6 2 (hv z1)))
                  (j1 (q5 (j5 hN 3 7 hgN))
                    (j5 hN 6 2 (hv zk)))))))))))))
    refine ⟨S, kn, fun u y _ => ⟨?_, ?_⟩⟩
    · rintro ⟨m, _, hm, cw, hcw, hmw, cwb0, _, q2a, cwb, q32, q1w, lw, _, hlw, hch⟩
      rw [xx.1 hm] at hch; rw [(xk hX (hψX u) hcw).1 hmw] at q2a; rw [q4.1 q2a] at q1w
      have hwX : j7 (jk (qP X (ψ u) ++ [b])) ∈ X := by
        cases b
        · exact (qm hX (hψX u)).2.1.1
        · exact (qm hX (hψX u)).2.1.2
      rw [(xk hX hwX q32).1 q1w] at hlw hch; rw [xx.1 hlw] at hch; rw [hψs]; dsimp only [wD]
      rcases hch with ⟨hg, hs⟩ | ⟨hg, hs⟩
      · rw [if_pos hg]; exact (q4 (b := false)).1 hs
      · rw [if_neg hg]; exact (q4 (b := true)).1 hs
    · rintro rfl; rw [hψs]; dsimp only [wD]
      set w := qP X (ψ u)
      set wb := qP X (w ++ [b])
      have hwX : j7 (jk (w ++ [b])) ∈ X := by
        cases b
        · exact (qm hX (hψX u)).2.1.1
        · exact (qm hX (hψX u)).2.1.2
      refine ⟨_, j2 _, xx.2 rfl, _, j2 _, (xk hX (hψX u) (j2 _)).2 rfl, _, j2 _, q4.2 rfl,
        _, j2 _, (xk hX hwX (j2 _)).2 rfl,
        _, j2 _, xx.2 rfl, ?_⟩
      by_cases hg : pair (j7 u.length) (j7 wb.length) ∈ g
      · rw [if_pos hg]; exact inl ⟨hg, zB.2 ⟨wb, rfl⟩⟩
      · rw [if_neg hg]; exact inr ⟨hg, xa.2 ⟨wb, rfl⟩⟩
  rcases ux false with ⟨S0, hS0, gZ⟩; rcases ux true with ⟨S1, hS1, gY⟩
  rcases y3 hN hv hw (fun u => j7 (jk (ψ u))) (fun _ => j2 _)
    S0 S1 hS0 hS1 gZ gY with ⟨R, hRN, hR⟩
  rcases wC hX ψ (fun u => qP X (ψ u)) hψ0 hψX
    (fun u => ⟨(qm hX (hψX u)).1,
      by rw [hψs]; dsimp only [wD]
         exact (qm hX (qm hX (hψX u)).2.1.1).1.trans ⟨[_], rfl⟩,
      by rw [hψs]; dsimp only [wD]
         exact (qm hX (qm hX (hψX u)).2.1.2).1.trans ⟨[_], rfl⟩⟩)
    hRN hR with ⟨Y, hYR, hYX, hYP, _, hBr⟩
  have hYS : zP Y ∈ zS := xR.2 (zL (ym _ hYR) hYP)
  refine ⟨Y, wc (by omega) hYR, hYX, hYP, v9.2 ⟨hYS, (vp hYP.1).symm ▸ hYR, fun r hr hbr => ?_⟩⟩
  rcases gt r hr with ⟨b₀, gW⟩; rcases hBr r hbr b₀ with ⟨u, b, w6, heq⟩
  rw [hψs] at heq; dsimp only [wD] at heq
  set wb := qP X (qP X (ψ u) ++ [b])
  set bit : Bool := if pair (j7 u.length) (j7 wb.length) ∈ g then false else true
  have h3 : bit = (if j7 wb.length ∈ r then true else false) := by
    have hq := congrArg (fun l : lB => l[wb.length]?) heq
    have hlt : wb.length < (wb ++ [bit]).length := by simp
    rw [getElem?_eq_getElem hlt, getElem?_eq_getElem (by rw [qv]; exact hlt), zO r hlt] at hq
    simpa using hq
  have kv : j7 wb.length ∈ r ↔ pair (j7 b₀) (j7 wb.length) ∈ g := by
    rw [← gW, mem_sep]; exact ⟨fun h => h.2, fun h => ⟨j2 _, h⟩⟩
  dsimp only [bit] at h3; rw [w6] at h3
  by_cases hg : pair (j7 b₀) (j7 wb.length) ∈ g
  · rw [if_pos hg, if_pos (kv.2 hg)] at h3; cases h3
  · rw [if_neg hg, if_neg (fun hr' => hg (kv.1 hr'))] at h3; cases h3
private def yH (X : zZ) (s : lB) : lB := open Classical in
  if j7 (jk (s ++ [false])) ∈ X then s ++ [false] else s ++ [true]
private def qd (X : zZ) (s : lB) : ℕ → lB
  | 0 => s
  | i + 1 => yH X (qd X s i)
private theorem kc {X : zZ} (hX : qG X) {s : lB}
    (hs : j7 (jk s) ∈ X) :
    (∀ i, j7 (jk (qd X s i)) ∈ X) ∧
    (∀ i, (qd X s i).length = s.length + i) ∧
    ∀ i j, i ≤ j → qd X s i <+: qd X s j := by
  have kf : ∀ {t}, j7 (jk t) ∈ X → j7 (jk (yH X t)) ∈ X ∧
      (yH X t).length = t.length + 1 ∧ t <+: yH X t := fun {t} ht => by
    classical
    dsimp only [yH]
    by_cases h0 : j7 (jk (t ++ [false])) ∈ X
    · rw [if_pos h0]; exact ⟨h0, by simp, ⟨[false], rfl⟩⟩
    · rw [if_neg h0]
      refine ⟨?_, by simp, ⟨[true], rfl⟩⟩
      rcases hX.2.2.2 t ht with ⟨v, ⟨d, rfl⟩, hv0, _⟩
      cases d with
      | nil => simp at hv0; exact elim (h0 hv0)
      | cons c d' =>
        have htc : j7 (jk (t ++ [c])) ∈ X :=
          hX.2.2.1 _ (t ++ c :: d' ++ [false]) ⟨d' ++ [false], by simp⟩ hv0
        cases c
        · exact elim (h0 htc)
        · exact htc
  have hm : ∀ i, j7 (jk (qd X s i)) ∈ X := fun i => by
    induction i with
    | zero => exact hs
    | succ i ih => exact (kf ih).1
  refine ⟨hm, fun i => ?_, fun i j hij => ?_⟩
  · induction i with
    | zero => simp [qd]
    | succ i ih => rw [qd, (kf (hm i)).2.1, ih]; omega
  · rcases Nat.exists_eq_add_of_le hij with ⟨d, rfl⟩
    induction d with
    | zero => exact prefix_rfl
    | succ d ih => exact (ih (by omega)).trans (kf (hm (i + d))).2.2
private theorem yW {m : ℕ} {X : zZ} (hXR : X ∈ flR m)
    (hX : qG X) {s : lB} (hs : j7 (jk s) ∈ X) :
    ∃ r ∈ flR m, xq r (zP X) ∧ ∀ i, qS r (s.length + i) = qd X s i := by
  have hN := qM m; have hv := kC m; have hw := jC hN; have hXN := (kl.1 hXR).2
  rcases kc hX hs with ⟨qg, w6, q08⟩
  let gp (_ c c' : zZ) : Prop := (pair c c' ∈ x7 ∧ c' ∈ X) ∨
    ((∀ c0 ∈ X, pair c c0 ∉ x7) ∧ pair c c' ∈ xC)
  have q1E : jc (xj m) (fun v : fV 3 => gp (v 0) (v 1) (v 2)) := qJ (j1 (j5 hN 1 2 (hv z1))
        (jx hXN 2))
      (j1 (j9 hN hXN
        (q5 (j5 hN 1 3 (hv z1))))
        (j5 hN 1 2 (hv zk)))
  rcases yp hN hw (fun i => j7 (jk (qd X s i)))
    (fun _ => j2 _) gp q1E (fun i y _ => by
      classical
      simp only [gp, qd, yH]
      by_cases h0 : j7 (jk (qd X s i ++ [false])) ∈ X
      · rw [if_pos h0]
        exact ⟨fun h => h.elim (fun ⟨hs', _⟩ => (q4 (b := false)).1 hs')
            (fun ⟨hn, _⟩ => elim (hn _ h0 (zB.2 ⟨_, rfl⟩))),
          fun h => inl ⟨h ▸ zB.2 ⟨_, rfl⟩, h ▸ h0⟩⟩
      · rw [if_neg h0]
        exact ⟨fun h => h.elim
            (fun ⟨hs', hyX⟩ => elim (h0 ((q4 (b := false)).1 hs' ▸ hyX)))
            (fun ⟨_, hs'⟩ => (q4 (b := true)).1 hs'),
          fun h => inr ⟨fun c0 hc0 hs' => h0 ((q4 (b := false)).1 hs' ▸ hc0),
            h ▸ xa.2 ⟨_, rfl⟩⟩⟩) with ⟨L, hLN, hL⟩
  let r := ZFSet.omega.sep fun a => ∃ i ∈ ZFSet.omega, ∃ c ∈ ZFSet.omega,
    pair i c ∈ L ∧ ∃ t ∈ qf, pair c t ∈ v5 ∧ pair a {∅} ∈ t
  have he1 := q0 hN (jJ hN)
  have hrR : r ∈ flR m := kl.2 ⟨sep_subset, ja hN hw
    (j4 hN hw (j4 hN hw (j1 (j5 hN 1 2 hLN)
      (j4 hN (hv qT)
        (j1 (j5 hN 2 3 (hv zw))
          (j8 (j6 (j1 (jn he1 4) (je hN 0 4 3)))
            fun _ _ => ⟨fun ⟨o, _, ho, hm⟩ => (show o = {∅} from ho) ▸ hm,
              fun hm => ⟨{∅}, he1, rfl, hm⟩⟩))))))⟩
  have q2r : ∀ j i (hji : j < s.length + i),
      (j7 j ∈ r ↔ (qd X s i)[j]'(by rw [w6 i]; exact hji) = true) := by
    intro j i hji; simp only [r, mem_sep]
    constructor
    · rintro ⟨_, iz, _, cz, _, hic, t, _, hct, hjt⟩
      rcases (hL _).1 hic with ⟨i', hi'⟩; rcases pair_inj.1 hi' with ⟨_, rfl⟩
      rcases x3.1 hct with ⟨u, hu⟩; rcases pair_inj.1 hu with ⟨hue, rfl⟩
      cases xT (jF.1 hue)
      rcases qr.1 hjt with ⟨⟨j', hj'⟩, hje⟩; rcases pair_inj.1 hje with ⟨hjj, hb⟩
      cases jF.1 hjj
      have hbt : (qd X s i')[j'] = true := kt (b₂ := true) hb.symm
      rcases le_total i i' with hle | hle
      · rcases q08 i i' hle with ⟨d, hd⟩
        simp only [← hd, getElem_append_left (by rw [w6]; exact hji)] at hbt; exact hbt
      · rcases q08 i' i hle with ⟨d, hd⟩
        simp only [← hd, getElem_append_left hj']; exact hbt
    · intro hbt
      exact ⟨j2 j, j7 i, j2 i, _, j2 _, (hL _).2 ⟨i, rfl⟩, _, qx.2 ⟨_, rfl⟩, x3.2 ⟨_, rfl⟩,
        qr.2 ⟨⟨j, by rw [w6]; exact hji⟩, by simp [hbt, qV]⟩⟩
  have q2Y : ∀ i, qS r (s.length + i) = qd X s i := fun i =>
    ext_getElem (by rw [qv, w6]) fun j h1 h2 => by
      have hj : j < s.length + i := by rw [qv] at h1; exact h1
      rw [zO r hj]
      by_cases hjr : j7 j ∈ r
      · rw [if_pos hjr, (q2r j i hj).1 hjr]
      · rw [if_neg hjr]
        cases hgb : (qd X s i)[j]
        · rfl
        · exact elim (hjr ((q2r j i hj).2 hgb))
  refine ⟨r, hrR, fun l => xp.2 ?_, q2Y⟩
  have hrp := yo r (show l ≤ s.length + l by omega)
  rw [q2Y l] at hrp; exact hX.2.2.1 _ _ hrp (qg l)
private theorem uW (k : ℕ) {X : zZ} (hXR : X ∈ flR (2 * k)) (hX : qG X) :
    ∃ Y ∈ flR (2 * (k + 1)), Y ⊆ X ∧ qG Y ∧ ∀ q₁ ∈ zS, q₁ ⊆ zP Y → ∀ e ∈ zE k, ¬ q₁ ⊆ e := by
  classical
  rcases kS (2 * k + 1) with ⟨g, hgN, _, gt⟩; have hN := qM (2 * k + 2); have hv := kC (2 * k + 2)
  have hw := jC hN; have hXN : X ∈ xj (2 * k + 2) := (kl.1 (wc (by omega) hXR)).2
  let wD (u t : lB) (b : Bool) : lB :=
    let s := qP X t ++ [b]
    if h : ∃ i : ℕ, pair (j7 u.length) (j7 (jk (qd X s i))) ∉ g
    then qd X s (find h) else s
  let φRev : lB → lB := fun r => List.recOn r [] fun b r' acc =>
      let s := qP X acc ++ [b]
      if h : ∃ i : ℕ, pair (j7 r'.length) (j7 (jk (qd X s i))) ∉ g
      then qd X s (find h) else s
  let ψ (u : lB) : lB := φRev u.reverse
  have hψ0 : ψ [] = [] := rfl
  have hψs : ∀ u b, ψ (u ++ [b]) = wD u (ψ u) b := fun u b => by
    simp [ψ, φRev, wD]
  have hψX : ∀ u, j7 (jk (ψ u)) ∈ X := fun u => by
    induction u using List.reverseRecOn with
    | nil => exact hX.2.1
    | append_singleton u b ih =>
      rw [hψs]; dsimp only [wD]
      have hsX : j7 (jk (qP X (ψ u) ++ [b])) ∈ X := by
        cases b
        · exact (qm hX ih).2.1.1
        · exact (qm hX ih).2.1.2
      split_ifs with h
      · exact (kc hX hsX).1 _
      · exact hsX
  let gG (c c' : zZ) : Prop := (pair c c' ∈ x7 ∧ c' ∈ X) ∨
    ((∀ c0 ∈ X, pair c c0 ∉ x7) ∧ pair c c' ∈ xC)
  let yX (cs L : zZ) : Prop :=
    pair ∅ cs ∈ L ∧ ∀ i ∈ ZFSet.omega, ∀ c ∈ ZFSet.omega, pair i c ∈ L →
      ∀ c' ∈ ZFSet.omega, gG c c' → pair (insert i i) c' ∈ L
  let Pww := xc (xj (2 * k + 2)) (ZFSet.omega.prod ZFSet.omega)
  have q3x : Pww ∈ xj (2 * k + 2) := z9 hN (q2 hN hw hw)
  let wt (cs iz cw : zZ) : Prop := ∀ L ∈ Pww, yX cs L → pair iz cw ∈ L
  have g3 : jc (xj (2 * k + 2))
      (fun v : fV 3 => wt (v 0) (v 1) (v 2)) := by
    have hls : jc (xj (2 * k + 2)) (fun v : fV 2 => gG (v 0) (v 1)) := qJ (j1 (j5 hN 0 1 (hv z1))
          (jx hXN 1))
        (j1 (j9 hN hXN
          (q5 (j5 hN 0 2 (hv z1))))
          (j5 hN 0 1 (hv zk)))
    have hcl : jc (xj (2 * k + 2)) (fun v : fV 2 => yX (v 0) (v 1)) := j8 (j1
        (j6 (j1 (jn (jJ hN) 2) (je hN 2 0 1)))
        (j9 hN hw (j9 hN hw (jp (je hN 2 3 1)
          (j9 hN hw (jp (j3 ![3, 4] hls)
            (j6 (j1 (zx hN 2 5) (je hN 5 4 1)))))))))
        fun _ _ => and_congr
          ⟨fun ⟨e, _, he, hm⟩ => (show e = ∅ from he) ▸ hm, fun hm => ⟨∅, jJ hN, rfl, hm⟩⟩
          (forall₂_congr fun i hi => forall₂_congr fun _ _ => imp_congr_right fun _ =>
            forall₂_congr fun _ _ => imp_congr_right fun _ =>
              ⟨fun ⟨si, _, hsi, hm⟩ => (show si = insert i i from hsi) ▸ hm,
                fun hm => ⟨_, kr hN (hN.2.1 _ hw i hi), rfl, hm⟩⟩)
    exact j9 hN q3x
      (jp (j3 ![0, 3] hcl) (je hN 1 2 3))
  have vj : ∀ (s : lB) (i : ℕ) {cw : zZ}, cw ∈ ZFSet.omega → (wt (j7 (jk s)) (j7 i) cw ↔
        cw = j7 (jk (qd X s i))) := by
    intro s i cw hcw
    have hsp : ∀ j y, gG (j7 (jk (qd X s j))) y ↔ y = j7 (jk (qd X s (j + 1))) := fun j y => by
      simp only [gG, qd, yH]
      by_cases h0 : j7 (jk (qd X s j ++ [false])) ∈ X
      · rw [if_pos h0]
        exact ⟨fun h => h.elim (fun ⟨hs', _⟩ => (q4 (b := false)).1 hs')
            (fun ⟨hn, _⟩ => elim (hn _ h0 (zB.2 ⟨_, rfl⟩))),
          fun h => inl ⟨h ▸ zB.2 ⟨_, rfl⟩, h ▸ h0⟩⟩
      · rw [if_neg h0]
        exact ⟨fun h => h.elim
            (fun ⟨hs', hyX⟩ => elim (h0 ((q4 (b := false)).1 hs' ▸ hyX)))
            (fun ⟨_, hs'⟩ => (q4 (b := true)).1 hs'),
          fun h => inr ⟨fun c0 hc0 hs' => h0 ((q4 (b := false)).1 hs' ▸ hc0), h ▸ xa.2 ⟨_, rfl⟩⟩⟩
    let R := (ZFSet.omega.prod ZFSet.omega).sep fun z => ∀ L ∈ Pww, yX (j7 (jk s)) L → z ∈ L
    have hRN : R ∈ xj (2 * k + 2) := ja hN (q2 hN hw hw)
      (j8 (Q₂ := fun v : fV 1 => ∀ L ∈ Pww, yX (j7 (jk s)) L → v 0 ∈ L)
        (j4 hN hw (j4 hN hw
        (j1 (jm hN 1 2 0)
          (j6 (j1 (jn (jQ hN (jk s)) 3)
            (j3 ![3, 1, 2] g3)))))) fun v _ =>
        ⟨fun ⟨a, _, b, _, he, cs, _, hcs, hl⟩ => fun L hLP hLC => by
            have he' : v 0 = pair a b := he; have q3g : cs = j7 (jk s) := hcs
            have hl' : ∀ L ∈ Pww, yX cs L → pair a b ∈ L := hl
            rw [he']; exact hl' L hLP (q3g.symm ▸ hLC),
          fun hl => by
            by_cases hp : v 0 ∈ ZFSet.omega.prod ZFSet.omega
            · rcases mem_prod.1 hp with ⟨a, ha, b, hb, he⟩
              exact ⟨a, ha, b, hb, he, _, jQ hN _, rfl, fun L hLP hLC => he ▸ hl L hLP hLC⟩
            · exact elim (hp (hl _ (jq.2 ⟨fun _ h => h, q2 hN hw hw⟩)
                ⟨pair_mem_prod.2 ⟨j2 0, j2 _⟩, fun k hk _ _ _ c' hc' _ => by
                    rcases jb.1 hk with ⟨j, rfl⟩; exact pair_mem_prod.2 ⟨j2 (j + 1), hc'⟩⟩))⟩)
    have vm : yX (j7 (jk s)) R := ⟨mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 0, j2 _⟩, fun _ _ hL => hL.1⟩,
        fun j hj c hc hjc c' hc' hst => by
          rcases jb.1 hj with ⟨j0, rfl⟩
          exact mem_sep.2 ⟨pair_mem_prod.2 ⟨j2 (j0 + 1), hc'⟩,
            fun L hLP hLC => hLC.2 _ hj c hc ((mem_sep.1 hjc).2 L hLP hLC) c' hc' hst⟩⟩
    have vV : ∀ j, wt (j7 (jk s)) (j7 j)
        (j7 (jk (qd X s j))) := fun j => by
      induction j with
      | zero => exact fun _ _ hL => hL.1
      | succ j ih =>
        exact fun L hLP hLC => hLC.2 _ (j2 j) _ (j2 _)
          (ih L hLP hLC) _ (j2 _) ((hsp j _).2 rfl)
    have fz : ∀ j y, y ∈ ZFSet.omega → wt (j7 (jk s)) (j7 j) y → y = j7 (jk (qd X s j)) := by
      intro j
      induction j with
      | zero =>
        intro y hy hl; by_contra hne
        have hzN := jD hN (jJ hN) (hN.2.1 _ hw y hy)
        let L' := R.sep fun z => ¬ z = pair ∅ y
        have uU : L' ∈ Pww := jq.2
          ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hRN (q5 (jn hzN 0))⟩
        have hC' : yX (j7 (jk s)) L' := ⟨mem_sep.2 ⟨vm.1, fun he => hne (pair_inj.1 he).2.symm⟩,
            fun k hk c hc hkc c' hc' hst => mem_sep.2
              ⟨vm.2 k hk c hc (mem_sep.1 hkc).1 c' hc' hst, fun he => notMem_empty k
                  ((pair_inj.1 he).1 ▸ mem_insert_iff.2 (inl rfl))⟩⟩
        exact (mem_sep.1 (hl L' uU hC')).2 rfl
      | succ j ih =>
        intro y hy hl; by_contra hne
        have hzN := jD hN (jQ hN (j + 1)) (hN.2.1 _ hw y hy)
        let L' := R.sep fun z => ¬ z = pair (j7 (j + 1)) y
        have uU : L' ∈ Pww := jq.2
          ⟨fun _ h => (mem_sep.1 (mem_sep.1 h).1).1, ja hN hRN (q5 (jn hzN 0))⟩
        have hC' : yX (j7 (jk s)) L' := ⟨mem_sep.2 ⟨vm.1, fun he => notMem_empty (j7 j)
              ((pair_inj.1 he).1.symm ▸ mem_insert_iff.2 (inl rfl))⟩,
            fun k hk c hc hkc c' hc' hst => mem_sep.2
              ⟨vm.2 k hk c hc (mem_sep.1 hkc).1 c' hc' hst, fun he => by
                rcases jb.1 hk with ⟨j', rfl⟩; rcases pair_inj.1 he with ⟨hkj, rfl⟩
                cases Nat.succ.inj (jF.1 hkj)
                have hce := ih c hc (mem_sep.1 (mem_sep.1 hkc).1).2
                rw [hce] at hst; exact hne ((hsp j c').1 hst)⟩⟩
        exact (mem_sep.1 (hl L' uU hC')).2 rfl
    exact ⟨fz i cw hcw, fun h => h ▸ vV i⟩
  have ux : ∀ b : Bool, ∃ S : zZ → zZ → zZ → Prop,
      jc (xj (2 * k + 2)) (fun v : fV 3 => S (v 0) (v 1) (v 2)) ∧
      ∀ u y, y ∈ ZFSet.omega → (S (j7 (jk u)) (j7 (jk (ψ u))) y ↔
          y = j7 (jk (ψ (u ++ [b])))) := fun b => by
    let gh := if b then xC else x7
    have q0A : gh ∈ xj (2 * k + 2) := by
      cases b
      · exact hv z1
      · exact hv zk
    let S (cu ct cy : zZ) : Prop := ∃ m ∈ ZFSet.omega, pair cu m ∈ vU ∧
        ∃ cw ∈ ZFSet.omega, kJ X ct cw ∧ ∃ cs ∈ ZFSet.omega, pair cw cs ∈ gh ∧
            ((∃ i ∈ ZFSet.omega, wt cs i cy ∧ pair m cy ∉ g ∧
                ∀ j ∈ i, ∀ cj ∈ ZFSet.omega, wt cs j cj → pair m cj ∈ g) ∨
             ((∀ i ∈ ZFSet.omega, ∀ ci ∈ ZFSet.omega, wt cs i ci → pair m ci ∈ g) ∧ cy = cs))
    have kn : jc (xj (2 * k + 2)) (fun v : fV 3 => S (v 0) (v 1) (v 2)) :=
      j4 hN hw (j1 (j5 hN 0 3 (hv vq))
        (j4 hN hw (j1 (j3 ![1, 4] (yw hN hv hXN))
          (j4 hN hw (j1 (j5 hN 4 5 q0A)
            (qJ
              (j4 hN hw (j1 (j3 ![5, 6, 2] g3)
                (j1 (q5 (j5 hN 3 2 hgN))
                  (jr hN 6 (j9 hN hw
                    (jp (j3 ![5, 7, 8] g3)
                      (j5 hN 3 8 hgN)))))))
              (j1 (j9 hN hw (j9 hN hw
                (jp (j3 ![5, 6, 7] g3)
                  (j5 hN 3 7 hgN))))
                (qO hN.1 2 5))))))))
    refine ⟨S, kn, fun u y hy => ⟨?_, ?_⟩⟩
    · rintro ⟨m, _, hm, cw, hcw, hmw, cs, _, hcs, hch⟩
      rw [xx.1 hm] at hch; rw [(xk hX (hψX u) hcw).1 hmw] at hcs; rw [q4.1 hcs] at hch
      set s := qP X (ψ u) ++ [b]
      rw [hψs]; dsimp only [wD]
      rcases hch with ⟨iz, hiz, hli, hng, uf⟩ | ⟨kM, rfl⟩
      · rcases jb.1 hiz with ⟨i, rfl⟩
        have hye := (vj s i hy).1 hli; subst hye
        have hex : ∃ i' : ℕ, pair (j7 u.length) (j7 (jk (qd X s i'))) ∉ g := ⟨i, hng⟩
        rw [dif_pos hex]
        have hi : i = find hex := le_antisymm
          (by_contra fun hgt => find_spec hex (uf _ (jS.2 (by omega))
            _ (j2 _) ((vj s _ (j2 _)).2 rfl)))
          (find_min' hex hng)
        rw [hi]
      · rw [dif_neg]
        rintro ⟨i, hng⟩
        exact hng (kM _ (j2 i) _ (j2 _)
          ((vj s i (j2 _)).2 rfl))
    · rintro rfl; rw [hψs]; dsimp only [wD]
      set s := qP X (ψ u) ++ [b]
      refine ⟨_, j2 _, xx.2 rfl, _, j2 _, (xk hX (hψX u) (j2 _)).2 rfl, _, j2 _, q4.2 rfl, ?_⟩
      by_cases hex : ∃ i : ℕ, pair (j7 u.length) (j7 (jk (qd X s i))) ∉ g
      · rw [dif_pos hex]
        refine inl ⟨j7 (find hex), j2 _,
          (vj s _ (j2 _)).2 rfl, find_spec hex, fun jz hjz cj hcj hli => ?_⟩
        rcases z2.1 hjz with ⟨j, hj, rfl⟩; rw [(vj s j hcj).1 hli]
        exact by_contra fun hn => find_min hex hj hn
      · rw [dif_neg hex]
        exact inr ⟨fun iz hiz ci hci hli => by
          rcases jb.1 hiz with ⟨i, rfl⟩
          rw [(vj s i hci).1 hli]; exact by_contra fun hn => hex ⟨i, hn⟩, rfl⟩
  rcases ux false with ⟨S0, hS0, gZ⟩; rcases ux true with ⟨S1, hS1, gY⟩
  rcases y3 hN hv hw (fun u => j7 (jk (ψ u))) (fun _ => j2 _)
    S0 S1 hS0 hS1 gZ gY with ⟨R, hRN, hR⟩
  have ff : ∀ u b, qP X (ψ u) ++ [b] <+: ψ (u ++ [b]) := fun u b => by
    rw [hψs]; dsimp only [wD]
    have hsX : j7 (jk (qP X (ψ u) ++ [b])) ∈ X := by
      cases b
      · exact (qm hX (hψX u)).2.1.1
      · exact (qm hX (hψX u)).2.1.2
    split_ifs with h
    · exact (kc hX hsX).2.2 0 _ (Nat.zero_le _)
    · exact prefix_rfl
  rcases wC hX ψ (fun u => qP X (ψ u)) hψ0 hψX
    (fun u => ⟨(qm hX (hψX u)).1, ff u false, ff u true⟩)
    hRN hR with ⟨Y, hYR, hYX, hYP, _, hBr⟩
  refine ⟨Y, hYR, hYX, hYP, fun q₁ hq₁S hqY e heE hqe => ?_⟩
  rcases v9.1 heE with ⟨_, heR, q4i⟩; rcases q7.1 (xR.1 hq₁S) with ⟨_, _, hqP⟩
  rcases gt (qR e) heR with ⟨b₀, gW⟩; rcases kc (s := []) hqP hqP.2.1 with ⟨hqm, hql, q3L⟩
  let rq := ZFSet.omega.sep fun z => ∃ i : ℕ, z = j7 i ∧
    (qd (qR q₁) [] (i + 1))[i]'(by rw [hql]; simp) = true
  have q2X : ∀ m, qS rq m = qd (qR q₁) [] m := fun m =>
    ext_getElem (by rw [qv, hql]; simp) fun i h1 h2 => by
      have hi : i < m := by rw [qv] at h1; exact h1
      rw [zO rq hi]; rcases q3L (i + 1) m (by omega) with ⟨d, hd⟩
      have hgi : (qd (qR q₁) [] m)[i]'(by rw [hql]; simp [hi]) =
          (qd (qR q₁) [] (i + 1))[i]'(by rw [hql]; simp) := by
        have hq := congrArg (fun l : lB => l[i]?) hd
        have h1l : i < (qd (qR q₁) [] (i + 1) ++ d).length := by simp [hql]; omega
        have h2l : i < (qd (qR q₁) [] m).length := by simp [hql, hi]
        rw [getElem?_eq_getElem h1l, getElem?_eq_getElem h2l,
          getElem_append_left (by simp [hql])] at hq
        exact Option.some.inj hq.symm
      have kv : j7 i ∈ rq ↔ (qd (qR q₁) [] (i + 1))[i]'(by rw [hql]; simp) = true := by
        simp only [rq, mem_sep]
        exact ⟨fun ⟨_, i', hi', hb⟩ => by cases jF.1 hi'; exact hb, fun hb => ⟨j2 i, i, rfl, hb⟩⟩
      rw [hgi]
      by_cases hir : j7 i ∈ rq
      · rw [if_pos hir, kv.1 hir]
      · rw [if_neg hir]
        cases hgb : (qd (qR q₁) [] (i + 1))[i]'(by rw [hql]; simp)
        · rfl
        · exact elim (hir (kv.2 hgb))
  have q1x : xq rq q₁ := fun m => by rw [q2X m]; exact qo.1 (hqm m)
  rcases hBr rq (fun m => hqY (q1x m)) b₀ with ⟨u, b, w6, heq⟩
  have q0m : j7 (jk (ψ (u ++ [b]))) ∈ qR e := qo.2 (heq.symm ▸ hqe (q1x _))
  set s := qP X (ψ u) ++ [b]
  have hsX : j7 (jk s) ∈ X := by
    cases b
    · exact (qm hX (hψX u)).2.1.1
    · exact (qm hX (hψX u)).2.1.2
  have q0c : ∀ w, pair (j7 b₀) (j7 (jk w)) ∈ g ↔ j7 (jk w) ∈ qR e := fun w => by
    rw [← gW, mem_sep]; exact ⟨fun h => ⟨j2 _, h⟩, fun h => h.2⟩
  have hex : ∃ i : ℕ, pair (j7 u.length) (j7 (jk (qd X s i))) ∉ g := by
    rw [w6]; by_contra kM
    rcases yW hXR hX hsX with ⟨rl, q33, _, q25⟩
    refine q4i rl q33 fun m => ?_
    have hm : j7 (jk (qd X s m)) ∈ qR e := (q0c _).1 (by_contra fun hn => kM ⟨m, hn⟩)
    rcases q7.1 (xR.1 (v9.1 heE).1) with ⟨_, _, heP⟩
    have hpr := yo rl (show m ≤ s.length + m by omega)
    rw [q25 m] at hpr; exact qo.1 (heP.2.2.1 _ _ hpr hm)
  have fl : ψ (u ++ [b]) = qd X s (find hex) := by
    rw [hψs]; dsimp only [wD]; exact dif_pos hex
  have qg : pair (j7 b₀) (j7 (jk (qd X s (find hex)))) ∈ g := (q0c _).2 (fl ▸ q0m)
  rw [← w6] at qg; exact find_spec hex qg
private theorem u3 {K L : ℕ} (hKL : K ≤ L) {X : zZ} (hXR : X ∈ flR (2 * K))
    (hX : qG X) (σ : bN) :
    ∃ Z ∈ flR (2 * L), Z ⊆ X ∧ qG Z ∧ ∀ k, K ≤ k → k < L → xl Z k (σ k) := by
  rcases Nat.exists_eq_add_of_le hKL with ⟨d, rfl⟩
  induction d with
  | zero => exact ⟨X, hXR, fun _ h => h, hX, fun _ h1 h2 => elim (by omega)⟩
  | succ d ih =>
    rcases ih (Nat.le_add_right K d) with ⟨Y, hYR, hYX, hYP, uu⟩
    by_cases hs : σ (K + d) = true
    · rcases gf (K + d) hYR hYP with ⟨Z, hZR, hZY, hZP, hZE⟩
      refine ⟨Z, by rwa [show 2 * (K + (d + 1)) = 2 * (K + d + 1) by omega], fun _ h => hYX (hZY
        h), hZP, fun k h1 h2 => ?_⟩
      rcases lt_succ_iff_lt_or_eq.1 h2 with hlt | rfl
      · exact xQ hZP.1 hZY (uu k h1 hlt)
      · change xl Z (K + d) (σ (K + d)); rw [xl, if_pos hs]; exact ⟨zP Z, hZE, fun _ h => h⟩
    · have hsf : σ (K + d) = false := by cases h : σ (K + d) <;> simp_all
      rcases uW (K + d) hYR hYP with ⟨Z, hZR, hZY, hZP, q3e⟩
      refine ⟨Z, by rwa [show 2 * (K + (d + 1)) = 2 * (K + d + 1) by omega], fun _ h => hYX (hZY
        h), hZP, fun k h1 h2 => ?_⟩
      rcases lt_succ_iff_lt_or_eq.1 h2 with hlt | rfl
      · exact xQ hZP.1 hZY (uu k h1 hlt)
      · change xl Z (K + d) (σ (K + d)); rw [xl, if_neg (by rw [hsf]; simp)]; exact q3e
private def zC : zZ := wn ZFSet.omega zfTwo
private def uj : zZ := xB zC
private theorem xV : zC ∈ flM := vZ jT (jC jT)
    (yB jT)
private theorem vC : (∅ : zZ) ∈ zC := qW.2 ⟨fun _ h => elim (notMem_empty _ h),
    finite_empty.subset fun _ h => notMem_empty _ h,
    fun _ _ _ h => elim (notMem_empty _ h)⟩
private theorem zR : jO flM zC uj ∅ := xv jT xV vC
private theorem yt {τ : zZ} (hτ : τ ∈ zC) :
    ∃ L : ℕ, ∀ k b, pair (j7 k) b ∈ τ → k < L := by
  rcases qW.1 hτ with ⟨qt, w5, _⟩
  have ul : ∀ (T : sZ), T.Finite → (∀ z ∈ T, z ∈ τ) →
      ∃ L : ℕ, ∀ z ∈ T, ∀ k b, z = pair (j7 k) b → k < L := by
    intro T hT; refine Finite.induction_on _ hT ?_ ?_
    · exact fun _ => ⟨0, fun _ h => elim h⟩
    · intro z t _ _ ih ht
      rcases ih (fun w hw => ht w (mem_insert_of_mem z hw)) with ⟨L, hL⟩
      rcases mem_prod.1 (qt (ht z (Set.mem_insert z t))) with ⟨kz, hkz, bz, _, rfl⟩
      rcases jb.1 hkz with ⟨k₀, rfl⟩
      refine ⟨max L (k₀ + 1), fun w hw k b he => ?_⟩
      rcases Set.mem_insert_iff.1 hw with rfl | hwt
      · cases jF.1 (pair_inj.1 he).1; omega
      · have := hL w hwt k b he; omega
  rcases ul _ w5 (fun _ h => h) with ⟨L, hL⟩; exact ⟨L, fun k b hm => hL _ hm k b rfl⟩
private def wS (K : ℕ) (τ₀ : bN) : zZ := range fun j : Fin K => pair (j7 j.1) (qV (τ₀ j.1))
private theorem xU {K : ℕ} {τ₀ : bN} {z : zZ} :
    z ∈ wS K τ₀ ↔ ∃ j < K, z = pair (j7 j) (qV (τ₀ j)) := by
  simp only [wS, mem_range]
  exact ⟨fun ⟨j, h⟩ => ⟨j.1, j.2, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h.symm⟩⟩
private theorem wy (K : ℕ) (τ₀ : bN) : wS K τ₀ ∈ zC := by
  refine qW.2 ⟨fun z hz => ?_, ?_, fun k y₁ y₂ h1 h2 => ?_⟩
  · rcases xU.1 hz with ⟨j, _, rfl⟩
    exact pair_mem_prod.2 ⟨j2 j, zr _⟩
  · refine ((finRange K).map
      (fun j => pair (j7 j.1) (qV (τ₀ j.1)))).finite_toSet.subset fun z hz => ?_
    rcases xU.1 hz with ⟨j, hj, rfl⟩
    show _ ∈ List.map _ (finRange K)
    exact mem_map.2 ⟨⟨j, hj⟩, mem_finRange _, rfl⟩
  · rcases xU.1 h1 with ⟨j₁, _, he1⟩; rcases xU.1 h2 with ⟨j₂, _, he2⟩
    rcases pair_inj.1 he1 with ⟨rfl, rfl⟩; rcases pair_inj.1 he2 with ⟨hj, rfl⟩
    cases jF.1 hj; rfl
private def aOf (H : sZ) : zZ := ZFSet.omega.sep fun z => ∃ k : ℕ, z = j7 k ∧ ∃ e ∈ zE k, e ∈ H
private theorem k1 {H : sZ} {k : ℕ} :
    j7 k ∈ aOf H ↔ ∃ e ∈ zE k, e ∈ H :=
  mem_sep.trans ⟨fun ⟨_, _, hk, he⟩ => (jF.1 hk) ▸ he, fun he => ⟨j2 k, k, rfl, he⟩⟩
private def yV (H : sZ) : sZ := {τ | τ ∈ zC ∧ (∀ k : ℕ, pair (j7 k) {∅} ∈ τ → j7 k ∈ aOf H) ∧
    ∀ k : ℕ, pair (j7 k) ∅ ∈ τ → j7 k ∉ aOf H}
private theorem yZ {H : sZ} {τ₁ τ₂ : zZ}
    (h₁ : τ₁ ∈ yV H) (h₂ : τ₂ ∈ yV H) : τ₁ ∪ τ₂ ∈ zC := by
  rcases qW.1 h₁.1 with ⟨hs1, hf1, hv1⟩; rcases qW.1 h₂.1 with ⟨hs2, hf2, hv2⟩
  refine qW.2 ⟨fun z hz => (mem_union.1 hz).elim (fun h => hs1 h) (fun h => hs2 h),
    (hf1.union hf2).subset fun z hz => mem_union.1 hz, fun x y₁ y₂ hm1 hm2 => ?_⟩
  have uo : ∀ {a b}, a ∈ yV H → b ∈ yV H → ∀ {u v}, pair x u ∈ a → pair x v ∈ b → u = v := by
    intro a b ha hb u v hu hv; rcases pair_mem_prod.1 ((qW.1 ha.1).1 hu) with ⟨hx, hu2⟩
    rcases jb.1 hx with ⟨k, rfl⟩; rcases ya.1 hu2 with ⟨bu, rfl⟩
    rcases ya.1 (pair_mem_prod.1 ((qW.1 hb.1).1 hv)).2 with ⟨bv, rfl⟩
    cases bu <;> cases bv
    · rfl
    · exact elim (ha.2.2 k hu (hb.2.1 k hv))
    · exact elim (hb.2.2 k hv (ha.2.1 k hu))
    · rfl
  rcases mem_union.1 hm1 with hm1 | hm1 <;> rcases mem_union.1 hm2 with hm2 | hm2
  · exact hv1 x y₁ y₂ hm1 hm2
  · exact uo h₁ h₂ hm1 hm2
  · exact uo h₂ h₁ hm1 hm2
  · exact hv2 x y₁ y₂ hm1 hm2
private theorem yU {H : sZ}
    (hH : qs flM zS kI qf H) {Y τ : zZ} (hτ : τ ∈ zC)
    (hYH : zP Y ∈ H) {K L : ℕ} {τ₀ σ : bN}
    (ht0 : wS K τ₀ ⊆ τ)
    (k4 : ∀ k b, pair (j7 k) b ∈ τ → k < L)
    (hd1 : ∀ j < K, xl Y j (τ₀ j))
    (hd2 : ∀ k, K ≤ k → k < L → xl Y k (σ k))
    (hσ : ∀ k, (pair (j7 k) {∅} ∈ τ → σ k = true) ∧
      (pair (j7 k) ∅ ∈ τ → σ k = false)) : τ ∈ yV H := by
  have uu : ∀ k (b : Bool), pair (j7 k) (qV b) ∈ τ → xl Y k b := by
    intro k b hm
    by_cases hk : k < K
    · have h0 : pair (j7 k) (qV (τ₀ k)) ∈ τ := ht0 (xU.2 ⟨k, hk, rfl⟩)
      have hbe := kt ((qW.1 hτ).2.2 _ _ _ hm h0); subst hbe; exact hd1 k hk
    · have hd := hd2 k (by omega) (k4 k _ hm)
      cases b
      · rwa [(hσ k).2 hm] at hd
      · rwa [(hσ k).1 hm] at hd
  refine ⟨hτ, fun k hm => k1.2 ?_, fun k hm ha => ?_⟩
  · rcases uu k true hm with ⟨e, heE, hYe⟩
    exact ⟨e, heE, hH.up hYH (jU.2 ⟨hH.sub _ hYH, (v9.1 heE).1, hYe⟩)⟩
  · rcases k1.1 ha with ⟨e, heE, heH⟩
    rcases hH.dir hYH heH with ⟨q₁, hq₁H, hqY, hqe⟩
    exact uu k false hm q₁ (hH.sub _ hq₁H) (jU.1 hqY).2.2 e heE
      (jU.1 hqe).2.2
private theorem wP {H : sZ} (hH : qs flM zS kI qf H) :
    qs flM zC uj ∅ (yV H) := by
  have hM := jT; have hw := jC hM; have he0 := jJ hM; have he1 := q0 hM he0
  rcases ke with ⟨_, eseq, g5, uy⟩
  refine ⟨fun _ h => h.1, ⟨vC, fun _ h => elim (notMem_empty _ h),
      fun _ h => elim (notMem_empty _ h)⟩,
    fun hτ hle => by
      rcases jj.1 hle with ⟨_, hqC, qt⟩
      exact ⟨hqC, fun k h => hτ.2.1 k (qt h), fun k h => hτ.2.2 k (qt h)⟩,
    fun h₁ h₂ => by
      have hu := yZ h₁ h₂
      exact ⟨_, ⟨hu, fun k h => (mem_union.1 h).elim (h₁.2.1 k) (h₂.2.1 k),
        fun k h => (mem_union.1 h).elim (h₁.2.2 k) (h₂.2.2 k)⟩,
        jj.2 ⟨hu, h₁.1, fun _ h => mem_union.2 (inl h)⟩,
        jj.2 ⟨hu, h₂.1, fun _ h => mem_union.2 (inr h)⟩⟩,
    fun D hDM ⟨gx, fA⟩ => ?_⟩
  let q0l (q τ : zZ) : Prop := (∀ k ∈ ZFSet.omega, (∃ o ∈ flM, o = {∅} ∧ pair k o ∈ τ) →
      ∃ E ∈ flM, pair k E ∈ eseq ∧ ∃ e ∈ E, q ⊆ e) ∧
    ∀ k ∈ ZFSet.omega, (∃ o ∈ flM, o = ∅ ∧ pair k o ∈ τ) →
      ∀ E ∈ flM, pair k E ∈ eseq → ∀ q₁ ∈ zS, q₁ ⊆ q → ∀ e ∈ E, ¬ q₁ ⊆ e
  have q4c : (zS.sep fun q => ∃ τ ∈ D, q0l q τ) ∈ flM := ja hM zM (j4 hM hDM (j1
      (j9 hM hw (jp
        (j6 (j1 (jn he1 3) (je hM 2 3 1)))
        (j6 (j1 (j5 hM 2 3 g5)
          (jX hM 3 (jL hM 0 4))))))
      (j9 hM hw (jp
        (j6 (j1 (jn he0 3) (je hM 2 3 1)))
        (jG (jp (j5 hM 2 3 g5)
          (j9 hM zM (jp (jL hM 4 0)
            (jr hM 3 (q5 (jL hM 4 5)))))))))))
  rcases hH.gen _ q4c ⟨fun _ h => (mem_sep.1 h).1, fun q hqS => by
    rcases q7.1 (xR.1 hqS) with ⟨hqM, q04, hqP⟩; rcases uA (wp hM xH hqM) hqP.1 with ⟨K, hKR⟩
    rcases u4 K (wc (by omega) hKR) hqP with ⟨Y, hYR, τ₀, hYq, hYP, hd1⟩
    rcases fA _ (wy K τ₀) with ⟨τ, hτD, hτle⟩; rcases jj.1 hτle with ⟨hτC, _, ht0⟩
    rcases yt hτC with ⟨L₀, hL₀⟩
    let L := max K L₀
    classical
    let σ (k : ℕ) : Bool := if pair (j7 k) {∅} ∈ τ then true else false
    rcases u3 (Nat.le_max_left K L₀) hYR hYP σ with ⟨Z, hZR, hZY, hZP, hd2⟩
    have hZS : zP Z ∈ zS := xR.2 (zL (ym _ hZR) hZP)
    have hZq : zP Z ⊆ q := by
      rw [← y4 q04]; exact (xP hZP.1).2 fun _ h => hYq (hZY h)
    have uu : ∀ k (b : Bool), pair (j7 k) (qV b) ∈ τ → xl Z k b := by
      intro k b hm
      by_cases hk : k < K
      · have h0 := ht0 (xU.2 ⟨k, hk, rfl⟩)
        have hbe := kt ((qW.1 hτC).2.2 _ _ _ hm h0); subst hbe; exact xQ hZP.1 hZY (hd1 k hk)
      · have hd := hd2 k (by omega) (lt_of_lt_of_le (hL₀ k _ hm) (Nat.le_max_right K L₀))
        cases b
        · have hs : σ k = false := if_neg fun h1 => qN ((qW.1 hτC).2.2 _ _ _ hm h1)
          rwa [hs] at hd
        · have hs : σ k = true := if_pos hm; rwa [hs] at hd
    refine ⟨zP Z, mem_sep.2 ⟨hZS, τ, hτD, ?_, ?_⟩, jU.2 ⟨hZS, hqS, hZq⟩⟩
    · rintro kz hkw ⟨_, _, rfl, hm⟩
      rcases jb.1 hkw with ⟨k, rfl⟩; rcases uu k true hm with ⟨e, heE, hZe⟩
      exact ⟨zE k, ke.1 k, (uy _).2 ⟨k, rfl⟩, e, heE, hZe⟩
    · rintro kz hkw ⟨_, _, rfl, hm⟩ E _ hkE q₁ hq₁ hqZ e heE hqe
      rcases jb.1 hkw with ⟨k, rfl⟩
      rcases (uy _).1 hkE with ⟨k', hk'⟩; rcases pair_inj.1 hk' with ⟨hke, rfl⟩
      cases jF.1 hke
      exact uu k false hm q₁ hq₁ hqZ e heE hqe⟩ with ⟨q', q1g, q3f⟩
  rcases (mem_sep.1 q3f).2 with ⟨τ, hτD, h1, h2⟩
  refine ⟨τ, ⟨gx hτD, fun k hm => k1.2 ?_, fun k hm ha => ?_⟩, hτD⟩
  · rcases h1 _ (j2 k) ⟨{∅}, he1, rfl, hm⟩ with ⟨E, _, hkE, e, heE, q3w⟩
    rcases (uy _).1 hkE with ⟨k', hk'⟩; rcases pair_inj.1 hk' with ⟨hke, rfl⟩
    cases jF.1 hke
    exact ⟨e, heE, hH.up q1g (jU.2 ⟨hH.sub _ q1g, (v9.1 heE).1, q3w⟩)⟩
  · rcases k1.1 ha with ⟨e, heE, heH⟩
    rcases hH.dir q1g heH with ⟨q₁, hq₁H, hq1, hq2⟩
    exact h2 _ (j2 k) ⟨∅, he0, rfl, hm⟩ (zE k) (ke.1 k)
      ((uy _).2 ⟨k, rfl⟩) q₁ (hH.sub _ hq₁H) (jU.1 hq1).2.2 e heE
      (jU.1 hq2).2.2
private def wI (p : zZ) (m : ℕ) : Prop := ∃ t : lB, t.length = m ∧
    ∀ u : lB, qB u ∈ p → u.length = m + 1 → u = t ++ [true]
private def xOf (H : sZ) : zZ :=
  ZFSet.omega.sep fun z => ∃ m : ℕ, z = j7 m ∧ ∃ p ∈ H, p ∈ zS ∧ wI p m
private theorem yc {H : sZ} {m : ℕ} :
    j7 m ∈ xOf H ↔ ∃ p ∈ H, p ∈ zS ∧ wI p m :=
  mem_sep.trans ⟨fun ⟨_, _, hm, h⟩ => (jF.1 hm) ▸ h, fun h => ⟨j2 m, m, rfl, h⟩⟩
private theorem wv {N : sZ} (hN : IsTransitiveZFModel N) (hv : v0 ⊆ N) :
    jc N (fun v : fV 2 => v 1 ∈ ZFSet.omega ∧ ∀ m, v 1 = j7 m → wI (v 0) m) := by
  have hw := jC hN; have he1 := q0 hN (jJ hN)
  refine j8 (j1 (jx hw 1)
    (j4 hN (hv qT) (j1 (zt hN 1 2)
      (j6 (j1 (zx hN 1 3)
        (jr hN 0 (jp (zt hN 3 4)
          (j1 (jL hN 2 4)
            (j6 (j1 (jn he1 5) (je hN 1 5 4)))))))))))
    fun v _ => and_congr_right fun hmw => by
      rcases jb.1 hmw with ⟨m, hm1⟩
      constructor
      · rintro ⟨st, _, hbt, sm, _, hsm, kM⟩ _ hm
        cases jF.1 (hm1.symm.trans hm)
        have q3P : IsBinSeqOfLen (j7 m) st := hm1 ▸ hbt; rcases qA q3P with ⟨t, htl, rfl⟩
        refine ⟨t, htl, fun u hup hul => ?_⟩
        have q3J : sm = insert (v 1) (v 1) := hsm
        have q3v : sm = j7 (m + 1) := by rw [q3J, hm1]; rfl
        rcases kM _ hup (q3v.symm ▸ hul ▸ zf u) with ⟨qt, o, _, ho, hmo⟩
        rcases zH.1 qt with ⟨d, rfl⟩
        cases d with
        | nil => simp [htl] at hul
        | cons b d' =>
          have hd' : d' = [] := eq_nil_of_length_eq_zero (by
            rw [length_append, List.length_cons, htl] at hul; omega)
          subst hd'
          have q23 : pair (j7 t.length) {∅} ∈ qB (t ++ [b]) :=
            htl.symm ▸ hm1 ▸ (show o = {∅} from ho) ▸ hmo
          rw [xW, snocSeq, mem_insert_iff] at q23
          rcases q23 with he | hlt
          · cases kt (b₂ := true) (pair_inj.1 he).2.symm; rfl
          · rcases qr.1 hlt with ⟨i, hi⟩
            have hie : t.length = i.1 := jF.1 (pair_inj.1 hi).1
            exact elim (by have := i.2; omega)
      · intro h
        rcases h m hm1 with ⟨t, rfl, kM⟩
        refine ⟨qB t, qx.2 ⟨t, rfl⟩, show IsBinSeqOfLen (v 1) (qB t) by rw [hm1]; exact zf t,
          j7 (t.length + 1), jQ hN _, show j7 (t.length + 1) = insert (v 1) (v 1) by
            rw [hm1]; rfl,
          fun su hsu hbs => ?_⟩
        rcases qA hbs with ⟨u, hul, rfl⟩; rw [kM u hsu hul]
        exact ⟨zH.2 ⟨[true], rfl⟩, {∅}, he1, rfl, show pair (v 1) {∅} ∈ _ by
          rw [hm1, xW, snocSeq]; exact mem_insert_iff.2 (inl rfl)⟩
private theorem v3 :
    ∃ aN xN : zZ, aN ∈ flM ∧ xN ∈ flM ∧ ∀ {H : sZ}, qs flM zS kI qf H →
        jl H aN = aOf H ∧ jl H xN = xOf H := by
  have hM := jT; have hv := xH; have hw := jC hM; have hfM : qf ∈ flM := xH qT
  have wh := (qi hM hfM).1
  rcases jH hM hw wh
    (fun _ _ _ _ _ _ h1 h2 => Eq.trans h1 (Eq.symm h2)) with ⟨cw, q13, hcw⟩
  have k4 := q2 hM q13 zM; rcases ke with ⟨_, eseq, g5, uy⟩
  let aN := (cw.prod zS).sep fun z => ∃ k ∈ ZFSet.omega, ∃ e ∈ zS, ∃ c ∈ flM,
    c = jg qf k ∧ z = pair c e ∧ ∃ E ∈ flM, pair k E ∈ eseq ∧ e ∈ E
  have haM : aN ∈ flM := ja hM k4
    (j4 hM hw (j4 hM zM
      (j6 (j1 (j3 ![1, 3] wh)
        (j1 (jm hM 3 2 0)
          (j6 (j1 (j5 hM 1 4 g5)
            (ju hM.1 2 4))))))))
  let xN := (cw.prod zS).sep fun z => ∃ m ∈ ZFSet.omega, ∃ p ∈ zS, ∃ c ∈ flM,
    c = jg qf m ∧ z = pair c p ∧ (m ∈ ZFSet.omega ∧ ∀ j, m = j7 j → wI p j)
  have hxM : xN ∈ flM := ja hM k4
    (j4 hM hw (j4 hM zM
      (j6 (j1 (j3 ![1, 3] wh)
        (j1 (jm hM 3 2 0)
          (j3 ![2, 1] (wv hM hv)))))))
  exact ⟨aN, xN, haM, hxM, fun {H} hH => ⟨ZFSet.ext fun z => jE.trans ⟨by
      rintro ⟨σ, e, heH, hm, rfl⟩
      rcases (mem_sep.1 hm).2 with ⟨kz, hkw, e', _, c, _, hc, hpr, E, _, hkE, heE⟩
      rcases pair_inj.1 hpr with ⟨rfl, rfl⟩; rcases jb.1 hkw with ⟨k, rfl⟩
      rcases (uy _).1 hkE with ⟨k', hk'⟩; rcases pair_inj.1 hk' with ⟨hke, rfl⟩
      cases jF.1 hke
      rw [show σ = jg qf (j7 k) from hc, js hH.one_in]
      exact k1.2 ⟨e, heE, heH⟩, fun hz => by
      rcases jb.1 (mem_sep.1 hz).1 with ⟨k, rfl⟩; rcases k1.1 hz with ⟨e, heE, heH⟩
      have fk := jy hM hfM (jQ hM k)
      refine ⟨jg qf (j7 k), e, heH, mem_sep.2
        ⟨pair_mem_prod.2 ⟨(hcw _).2 ⟨j7 k, j2 k, fk, rfl⟩,
          (v9.1 heE).1⟩, j7 k, j2 k, e, (v9.1 heE).1,
          _, fk, rfl, rfl, zE k, ke.1 k, (uy _).2 ⟨k, rfl⟩, heE⟩,
        js hH.one_in _⟩⟩,
   ZFSet.ext fun z => jE.trans ⟨by
      rintro ⟨σ, p, hpH, hm, rfl⟩
      rcases (mem_sep.1 hm).2 with ⟨mz, hmw, p', hpS, c, _, hc, hpr, _, hst⟩
      rcases pair_inj.1 hpr with ⟨rfl, rfl⟩; rcases jb.1 hmw with ⟨m, rfl⟩
      rw [show σ = jg qf (j7 m) from hc, js hH.one_in]
      exact yc.2 ⟨p, hpH, hpS, hst m rfl⟩, fun hz => by
      rcases jb.1 (mem_sep.1 hz).1 with ⟨m, rfl⟩; rcases yc.1 hz with ⟨p, hpH, hpS, hst⟩
      have q1O := jy hM hfM (jQ hM m)
      refine ⟨jg qf (j7 m), p, hpH, mem_sep.2
        ⟨pair_mem_prod.2 ⟨(hcw _).2 ⟨j7 m, j2 m, q1O, rfl⟩, hpS⟩,
          j7 m, j2 m, p, hpS, _, q1O, rfl, rfl,
          j2 m, fun m' hm' => (jF.1 hm') ▸ hst⟩,
        js hH.one_in _⟩⟩⟩⟩
private theorem vk {H : sZ}
    (hH : qs flM zS kI qf H) : aOf H ∈ kO flM (yV H) := by
  have hM := jT; have hw := jC hM; have he0 := jJ hM; have he1 := q0 hM he0
  have wh := (qi hM he0).1
  rcases jH hM hw wh
    (fun _ _ _ _ _ _ h1 h2 => Eq.trans h1 (Eq.symm h2)) with ⟨cw, q13, hcw⟩
  have haM := ja hM (q2 hM q13 xV)
    (j4 hM hw (j6 (j1 (j3 ![1, 2] wh)
      (j6 (j1 (jn he1 3)
        (j6 (j1 (jm hM 1 3 4)
          (j6 (j1 (xX hM 4 4 5) (jm hM 2 5 0))))))))))
  refine ⟨_, haM, trivial, ZFSet.ext fun z => jE.trans ⟨?_, ?_⟩⟩
  · rintro ⟨σ, τ, hτG, hm, rfl⟩
    rcases (mem_sep.1 hm).2 with ⟨kz, hkw, c, _, hc, o, _, ho, pr, _, hpr, sg, _, hsg, he⟩
    rcases pair_inj.1 he with ⟨rfl, rfl⟩; rcases jb.1 hkw with ⟨k, rfl⟩
    rw [show σ = jg ∅ (j7 k) from hc, js (wP hH).one_in]
    have hτe : τ = {pair (j7 k) {∅}} := Eq.trans hsg ((pair_eq_singleton _).trans
        (congrArg (fun u : zZ => ({u} : zZ))
          (Eq.trans hpr (congrArg (pair (j7 k)) ho))))
    rw [hτe] at hτG; exact hτG.2.1 k (mem_singleton.2 rfl)
  · intro hz
    rcases jb.1 (mem_sep.1 hz).1 with ⟨k, rfl⟩
    have hsC : ({pair (j7 k) {∅}} : zZ) ∈ zC := qW.2
      ⟨fun w hw => (mem_singleton.1 hw) ▸ pair_mem_prod.2 ⟨j2 k, zr true⟩,
        (finite_singleton _).subset fun _ hw => mem_singleton.1 hw,
        fun _ _ _ h1 h2 => (pair_inj.1
          ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm)).2⟩
    have hsG : ({pair (j7 k) {∅}} : zZ) ∈ yV H :=
      ⟨hsC, fun k' hk' => (jF.1 (pair_inj.1 (mem_singleton.1 hk')).1) ▸ hz, fun _ hk' => elim (qN
          (pair_inj.1 (mem_singleton.1 hk')).2)⟩
    have fk := jy hM he0 (jQ hM k); have gT := jD hM (jQ hM k) he1
    exact ⟨jg ∅ (j7 k), _, hsG, mem_sep.2
      ⟨pair_mem_prod.2 ⟨(hcw _).2 ⟨j7 k, j2 k, fk, rfl⟩, hsC⟩,
        j7 k, j2 k, _, fk, rfl, {∅}, he1, rfl, _, gT, rfl,
        _, q0 hM gT, (pair_eq_singleton _).symm, rfl⟩,
      js (wP hH).one_in _⟩
private theorem u8 {H : sZ}
    (hH : qs flM zS kI qf H) : aOf H ∉ flM := by
  intro hAM; have hM := jT; have hw := jC hM; have he0 := jJ hM; have he1 := q0 hM he0
  let D := zC.sep fun τ => ∃ k ∈ ZFSet.omega, ((∃ o ∈ flM, o = {∅} ∧ pair k o ∈ τ) ∧ k ∉ aOf H) ∨
    ((∃ o ∈ flM, o = ∅ ∧ pair k o ∈ τ) ∧ k ∈ aOf H)
  have hDM : D ∈ flM := ja hM xV
    (j4 hM hw (qJ
      (j1 (j6 (j1 (jn he1 2) (je hM 1 2 0)))
        (q5 (jx hAM 1)))
      (j1 (j6 (j1 (jn he0 2) (je hM 1 2 0)))
        (jx hAM 1))))
  rcases (wP hH).gen D hDM ⟨fun _ h => sep_subset h, fun τ hτ => by
    rcases yt hτ with ⟨L, hL⟩; rcases qW.1 hτ with ⟨qt, w5, hsv⟩
    classical
    let b : zZ := if j7 L ∈ aOf H then ∅ else {∅}
    have hb2 : b ∈ zfTwo := by
      dsimp only [b]; split_ifs
      · exact zr false
      · exact zr true
    let τ' := insert (pair (j7 L) b) τ
    have hτ'C : τ' ∈ zC := qW.2
      ⟨fun z hz => (mem_insert_iff.1 hz).elim
          (fun h => h ▸ pair_mem_prod.2 ⟨j2 L, hb2⟩) fun h => qt h,
        (w5.insert _).subset fun _ hz => mem_insert_iff.1 hz,
        fun x y₁ y₂ h1 h2 => by
          rcases mem_insert_iff.1 h1 with h1 | h1 <;>
          rcases mem_insert_iff.1 h2 with h2 | h2
          · exact (pair_inj.1 (h1.trans h2.symm)).2
          · exact elim (lt_irrefl L (hL L y₂ ((pair_inj.1 h1).1 ▸ h2)))
          · exact elim (lt_irrefl L (hL L y₁ ((pair_inj.1 h2).1 ▸ h1)))
          · exact hsv x y₁ y₂ h1 h2⟩
    refine ⟨τ', mem_sep.2 ⟨hτ'C, j7 L, j2 L, ?_⟩,
      jj.2 ⟨hτ'C, hτ, fun _ h => mem_insert_iff.2 (inr h)⟩⟩
    by_cases hLA : j7 L ∈ aOf H
    · refine inr ⟨⟨∅, he0, rfl, ?_⟩, hLA⟩
      have : b = ∅ := if_pos hLA; exact this ▸ mem_insert_iff.2 (inl rfl)
    · refine inl ⟨⟨{∅}, he1, rfl, ?_⟩, hLA⟩
      have : b = {∅} := if_neg hLA; exact this ▸ mem_insert_iff.2 (inl rfl)⟩ with ⟨τ, hτG, hτD⟩
  rcases (mem_sep.1 hτD).2 with ⟨kz, hkw, ⟨⟨_, _, rfl, hm⟩, hn⟩ | ⟨⟨_, _, rfl, hm⟩, hy⟩⟩
  · rcases jb.1 hkw with ⟨k, rfl⟩; exact hn (hτG.2.1 k hm)
  · rcases jb.1 hkw with ⟨k, rfl⟩; exact hτG.2.2 k hm hy
private theorem vR {Gs : sZ}
    (hGs : qs flM zS kI qf Gs) :
    zS.sep (· ∈ Gs) ∉ kO flM (yV Gs) := by
  intro q3R; have hM := jT; have hw := jC hM; have he0 := jJ hM; have he1 := q0 hM he0
  have hGA := wP hGs; have hMA := zb hM zR hGA
  have q0L : flM ⊆ kO flM (yV Gs) := fun x hx => ⟨jg ∅ x, jy hM he0 hx, trivial, js hGA.one_in x⟩
  have q3E : xOf Gs ∈ kO flM (yV Gs) := by
    exact ja hMA (jC hMA) (j8
      (Q₂ := fun v : fV 1 => ∃ m : ℕ, v 0 = j7 m ∧ ∃ p ∈ Gs, p ∈ zS ∧ wI p m)
      (j4 hMA q3R (j3 ![1, 0]
        (wv hMA fun _ h => q0L (xH h))))
      fun v _ => ⟨fun ⟨p, hps, hzw, hst⟩ => by
          rcases jb.1 hzw with ⟨m, hm⟩; rcases mem_sep.1 hps with ⟨hpS, hpG⟩
          exact ⟨m, hm, p, hpG, hpS, hst m hm⟩,
        fun ⟨m, hm, p, hpG, hpS, hst⟩ =>
          ⟨p, mem_sep.2 ⟨hpS, hpG⟩, show v 0 ∈ ZFSet.omega from hm.symm ▸ j2 m,
            fun _ hm' => (jF.1 (hm.symm.trans hm')) ▸ hst⟩⟩)
  rcases q3E with ⟨yName, hyM, _, q12⟩
  have hfm := qI hM (C := fun _ => True) (xA (k := 1) hM.1)
    zR (.mem 0 1) 0 (fun _ => hyM)
  let u5 := (ZFSet.omega.prod zC).sep fun z => ∃ m ∈ ZFSet.omega, ∃ τ ∈ zC, z = pair m τ ∧
      ∃ cm ∈ flM, cm = jg ∅ m ∧ (τ ∈ zC ∧ zD zC uj τ cm yName)
  have hUM : u5 ∈ flM := ja hM (q2 hM hw xV)
    (j4 hM hw (j4 hM xV (j1 (jm hM 1 2 0)
      (j6 (j1 (j3 ![1, 3] (qi hM he0).1)
        (j3 ![2, 3] hfm))))))
  have gw : ∀ (m : ℕ) {τ}, τ ∈ zC → (pair (j7 m) τ ∈ u5 ↔ zD zC uj τ (jg ∅ (j7 m)) yName) :=
    fun m {τ} hτ => mem_sep.trans
      ⟨fun ⟨_, _, _, _, _, he, cm, _, hcm, _, hf⟩ => by
          rcases pair_inj.1 he with ⟨rfl, rfl⟩
          exact (show cm = _ from hcm) ▸ hf,
        fun hf => ⟨pair_mem_prod.2 ⟨j2 m, hτ⟩, j7 m, j2 m, τ, hτ, rfl, _,
          jy hM he0 (jQ hM m), rfl, hτ, hf⟩⟩
  have q0p : ∀ {m τ τ'}, pair (j7 m) τ ∈ u5 → τ' ∈ zC → τ ⊆ τ' →
      pair (j7 m) τ' ∈ u5 := fun {m τ τ'} hm hτ' qt => by
    have hτ := (pair_mem_prod.1 (mem_sep.1 hm).1).2
    exact (gw m hτ').2 (v8 zR
      (jj.2 ⟨hτ', hτ, qt⟩) ((gw m hτ).1 hm))
  have q29 : ∀ m : ℕ, j7 m ∈ xOf Gs ↔ ∃ τ ∈ yV Gs, pair (j7 m) τ ∈ u5 := by
    intro m
    have qg : j7 m ∈ xOf Gs ↔ jl (yV Gs) (jg ∅ (j7 m)) ∈ jl (yV Gs) yName := by
      rw [q12, js hGA.one_in]
    rw [qg, x6 hM zR hGA (jy hM he0 (jQ hM m)) hyM]
    exact ⟨fun ⟨τ, hτG, hf⟩ => ⟨τ, hτG, (gw m hτG.1).2 hf⟩,
      fun ⟨τ, hτG, hm⟩ => ⟨τ, hτG, (gw m hτG.1).1 hm⟩⟩
  rcases v3 with ⟨aN, xN, q10, q3Q, q0o⟩
  let v6 (a b g : ℕ) : Formula := .ex 10 (.conj (.mem 10 g)
      (.ex 11 (.conj (.conj (.mem a 11) (.all 13 (.imp (.mem 13 11) (.eq 13 a))))
        (.ex 12 (.conj (.conj (.mem a 12) (.conj (.mem b 12)
            (.all 13 (.imp (.mem 13 12) (.disj (.eq 13 a) (.eq 13 b))))))
          (.conj (.mem 11 10) (.conj (.mem 12 10)
            (.all 13 (.imp (.mem 13 10) (.disj (.eq 13 11) (.eq 13 12)))))))))))
  have hpi : ∀ {N : sZ}, IsTransitiveZFModel N →
      ∀ {a b g : ℕ} {ρ : eZ}, a < 10 → b < 10 → g < 10 → ρ a ∈ N → ρ b ∈ N →
        (Satisfies N (v6 a b g) ρ ↔ pair (ρ a) (ρ b) ∈ ρ g) := by
    intro N hN a b g ρ ha hb hg haN hbN; dsimp only [v6]; rw [jt]
    constructor
    · rintro ⟨pr, q3o, hc0⟩
      rcases jd.1 hc0 with ⟨q0K, q1m⟩; rcases jt.1 q1m with ⟨s1, g6, hc1⟩
      rcases jd.1 hc1 with ⟨hs1, q0D⟩; rcases jt.1 q0D with ⟨s2, q0w, hc2⟩
      rcases jd.1 hc2 with ⟨hs2, hpr⟩
      have q1f : s1 = {ρ a} := by
        rcases jd.1 hs1 with ⟨hm, hal⟩
        refine ZFSet.ext fun w => ⟨fun hw => mem_singleton.2 (by
            have := hal w (hN.2.1 s1 g6 w hw) (by simpa [Satisfies, updateEnv] using hw)
            simpa [Satisfies, updateEnv, show a ≠ 10 by omega, show a ≠ 11 by omega,
              show a ≠ 13 by omega] using this),
          fun hw => by
            rw [mem_singleton.1 hw]
            simpa [Satisfies, updateEnv, show a ≠ 10 by omega, show a ≠ 11 by omega] using hm⟩
      have q4p : s2 = {ρ a, ρ b} := by
        rcases jd.1 hs2 with ⟨hma, hcb⟩; rcases jd.1 hcb with ⟨hmb, hal⟩
        refine ZFSet.ext fun w => ⟨fun hw => mem_pair.2 (by
            have := qy.1
              (hal w (hN.2.1 s2 q0w w hw) (by simpa [Satisfies, updateEnv] using hw))
            simpa [Satisfies, updateEnv, show a ≠ 10 by omega, show a ≠ 11 by omega,
              show a ≠ 12 by omega, show a ≠ 13 by omega, show b ≠ 10 by omega,
              show b ≠ 11 by omega, show b ≠ 12 by omega, show b ≠ 13 by omega] using this),
          fun hw => (mem_pair.1 hw).elim
            (fun h => by rw [h]; simpa [Satisfies, updateEnv, show a ≠ 10 by omega,
              show a ≠ 11 by omega, show a ≠ 12 by omega] using hma)
            (fun h => by rw [h]; simpa [Satisfies, updateEnv, show b ≠ 10 by omega,
              show b ≠ 11 by omega, show b ≠ 12 by omega] using hmb)⟩
      have hpe : pr = pair (ρ a) (ρ b) := by
        rcases jd.1 hpr with ⟨hm1, hc3⟩; rcases jd.1 hc3 with ⟨hm2, hal⟩; rw [pair, ← q1f, ← q4p]
        refine ZFSet.ext fun w => ⟨fun hw => mem_pair.2 (by
            have := qy.1
              (hal w (hN.2.1 pr q3o w hw) (by simpa [Satisfies, updateEnv] using hw))
            simpa [Satisfies, updateEnv] using this),
          fun hw => (mem_pair.1 hw).elim
            (fun h => by rw [h]; simpa [Satisfies, updateEnv] using hm1)
            (fun h => by rw [h]; simpa [Satisfies, updateEnv] using hm2)⟩
      rw [← hpe]; simpa [Satisfies, updateEnv, show g ≠ 10 by omega] using q0K
    · intro qg
      have g6 := q0 hN haN; have q0w := k2 hN haN hbN
      refine ⟨_, jD hN haN hbN, jd.2
        ⟨by simpa [Satisfies, updateEnv, show g ≠ 10 by omega] using qg, jt.2 ⟨_, g6, jd.2 ⟨jd.2
            ⟨by simp [Satisfies, updateEnv, show a ≠ 10 by omega, show a ≠ 11 by omega],
              fun w _ hw => by
                have hw' : w = ρ a := mem_singleton.1 (by simpa [Satisfies, updateEnv] using hw)
                simp [Satisfies, updateEnv, hw', show a ≠ 10 by omega, show a ≠ 11 by omega,
                  show a ≠ 13 by omega]⟩,
            jt.2 ⟨_, q0w, jd.2 ⟨jd.2
              ⟨by simp [Satisfies, updateEnv, show a ≠ 10 by omega, show a ≠ 11 by omega,
                    show a ≠ 12 by omega],
                jd.2
                  ⟨by simp [Satisfies, updateEnv, show b ≠ 10 by omega, show b ≠ 11 by omega,
                        show b ≠ 12 by omega],
                    fun w _ hw => by
                      have hw0 : w ∈ ({ρ a, ρ b} : zZ) :=
                        by simpa [Satisfies, updateEnv] using hw
                      exact qy.2 ((mem_pair.1 hw0).imp
                        (fun h => by simp [Satisfies, updateEnv, h, show a ≠ 10 by omega,
                          show a ≠ 11 by omega, show a ≠ 12 by omega, show a ≠ 13 by omega])
                        (fun h => by simp [Satisfies, updateEnv, h, show b ≠ 10 by omega,
                          show b ≠ 11 by omega, show b ≠ 12 by omega, show b ≠ 13 by omega]))⟩⟩,
              jd.2 ⟨by simp [Satisfies, updateEnv, pair],
                jd.2 ⟨by simp [Satisfies, updateEnv, pair], fun w _ hw => by
                    have hw0 : w ∈ pair (ρ a) (ρ b) := by simpa [Satisfies, updateEnv] using hw
                    rw [pair, mem_pair] at hw0
                    exact qy.2 (by simpa [Satisfies, updateEnv] using hw0)⟩⟩⟩⟩⟩⟩⟩⟩
  let q3k : Formula := .conj (.all 9 (.imp (.mem 9 4) (.imp (v6 9 6 8) (.mem 9 1))))
      (.all 9 (.imp (.mem 9 4) (.imp (v6 9 5 8) (.neg (.mem 9 1)))))
  let q11 : Formula := .ex 8 (.conj (.mem 8 3) (.conj (v6 7 8 2) q3k))
  let ψ : Formula := .all 7 (.imp (.mem 7 4) (.iff (.mem 7 0) q11))
  let one := qf
  have hoM : one ∈ flM := xH qT
  let ρ (v : ℕ) : zZ := if v = 0 then xN else if v = 1 then aN else if v = 2 then jg one u5
    else if v = 3 then jg one zC else if v = 4 then jg one ZFSet.omega
    else if v = 5 then jg one ∅ else jg one {∅}
  have hρM : ∀ v, ρ v ∈ flM := fun v => by
    dsimp only [ρ]; split_ifs
    · exact q3Q
    · exact q10
    · exact jy hM hoM hUM
    · exact jy hM hoM xV
    · exact jy hM hoM hw
    · exact jy hM hoM he0
    · exact jy hM hoM he1
  have hψiff : ∀ {H : sZ}, qs flM zS kI one H → (Satisfies (kO flM H) ψ (jl H ∘ ρ) ↔
        ∀ m : ℕ, j7 m ∈ xOf H ↔ ∃ τ ∈ yV H, pair (j7 m) τ ∈ u5) := by
    intro H hH; have hMH := zb hM zp hH
    have q2J : flM ⊆ kO flM H := fun x hx => ⟨jg one x, jy hM hoM hx, trivial, js hH.one_in x⟩
    rcases q0o hH with ⟨haH, hxH⟩
    have hev : jl H (ρ 0) = xOf H ∧ jl H (ρ 1) = aOf H ∧ jl H (ρ 2) = u5 ∧ jl H (ρ 3) = zC ∧
        jl H (ρ 4) = ZFSet.omega ∧ jl H (ρ 5) = ∅ ∧
        jl H (ρ 6) = {∅} := by
      simp [ρ, haH, hxH, js hH.one_in]
    have q2p : ∀ (m : ℕ), Satisfies (kO flM H) q11 (updateEnv (jl H ∘ ρ) 7 (j7 m)) ↔
        ∃ τ ∈ yV H, pair (j7 m) τ ∈ u5 := fun m => by
      dsimp only [q11]; rw [jt]; have hmH := jQ hMH m
      constructor
      · rintro ⟨τ, hτH, hc⟩
        rcases jd.1 hc with ⟨hτC, hc2⟩; rcases jd.1 hc2 with ⟨hmU, hga⟩
        rcases jd.1 hga with ⟨hg1, hg0⟩
        have hτC' : τ ∈ zC := by simpa [Satisfies, updateEnv, hev.2.2.2.1] using hτC
        have q3h : pair (j7 m) τ ∈ u5 := by
          have := (hpi hMH (a := 7) (b := 8) (g := 2)
            (ρ := updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ)
            (by omega) (by omega) (by omega) hmH hτH).1 hmU
          simpa [updateEnv, hev.2.2.1] using this
        refine ⟨τ, ⟨hτC', fun k hk => ?_, fun k hk => ?_⟩, q3h⟩
        · have hkH := jQ hMH k
          have h1 := hg1 (j7 k) hkH (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using j2 k)
            ((hpi hMH (a := 9) (b := 6) (g := 8)
              (ρ := updateEnv (updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ) 9 (j7 k))
              (by omega) (by omega) (by omega) hkH
                (by simpa [updateEnv, hev.2.2.2.2.2.2] using q0 hMH (jJ hMH))).2
              (by simpa [updateEnv, hev.2.2.2.2.2.2] using hk))
          simpa [Satisfies, updateEnv, hev.2.1] using h1
        · have hkH := jQ hMH k
          have h0 := hg0 (j7 k) hkH (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using j2 k)
            ((hpi hMH (a := 9) (b := 5) (g := 8)
              (ρ := updateEnv (updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ) 9 (j7 k))
              (by omega) (by omega) (by omega) hkH
                (by simpa [updateEnv, hev.2.2.2.2.2.1] using jJ hMH)).2
              (by simpa [updateEnv, hev.2.2.2.2.2.1] using hk))
          simpa [Formula.neg, Satisfies, updateEnv, hev.2.1] using h0
      · rintro ⟨τ, hτG, hmU⟩
        have hτH := hMH.2.1 zC (q2J xV) τ hτG.1
        refine ⟨τ, hτH, jd.2
          ⟨by simpa [Satisfies, updateEnv, hev.2.2.2.1] using hτG.1, jd.2
              ⟨(hpi hMH (a := 7) (b := 8) (g := 2)
                  (ρ := updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ)
                  (by omega) (by omega) (by omega) hmH hτH).2
                  (by simpa [updateEnv, hev.2.2.1] using hmU),
                jd.2 ⟨fun kz hkH hkw hkp => ?_, fun kz hkH hkw hkp => ?_⟩⟩⟩⟩
        · rcases jb.1 (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using hkw)
            with ⟨k, rfl⟩
          have hk' : pair (j7 k) {∅} ∈ τ := by
            have := (hpi hMH (a := 9) (b := 6) (g := 8)
              (ρ := updateEnv (updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ) 9 (j7 k))
              (by omega) (by omega) (by omega) hkH
                (by simpa [updateEnv, hev.2.2.2.2.2.2] using q0 hMH (jJ hMH))).1 hkp
            simpa [updateEnv, hev.2.2.2.2.2.2] using this
          simpa [Satisfies, updateEnv, hev.2.1] using hτG.2.1 k hk'
        · rcases jb.1 (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using hkw)
            with ⟨k, rfl⟩
          have hk' : pair (j7 k) ∅ ∈ τ := by
            have := (hpi hMH (a := 9) (b := 5) (g := 8)
              (ρ := updateEnv (updateEnv (updateEnv (jl H ∘ ρ) 7 (j7 m)) 8 τ) 9 (j7 k))
              (by omega) (by omega) (by omega) hkH
                (by simpa [updateEnv, hev.2.2.2.2.2.1] using jJ hMH)).1 hkp
            simpa [updateEnv, hev.2.2.2.2.2.1] using this
          simpa [Formula.neg, Satisfies, updateEnv, hev.2.1] using hτG.2.2 k hk'
    constructor
    · intro h m
      have hi := q3.1 (h (j7 m) (jQ hMH m)
        (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using j2 m))
      exact (show j7 m ∈ xOf H ↔ _ by simp [Satisfies, updateEnv, hev.1]).trans
        (hi.trans (q2p m))
    · intro h mz _ hmw
      rcases jb.1 (by simpa [Satisfies, updateEnv, hev.2.2.2.2.1] using hmw)
        with ⟨m, rfl⟩
      exact q3.2 ((show _ ↔ j7 m ∈ xOf H by simp [Satisfies, updateEnv, hev.1]).trans
        ((h m).trans (q2p m).symm))
  rcases (qu hM (C := fun _ => True) (xA (k := 1) hM.1)
    zp hGs ψ hρM).1 ((hψiff hGs).2 q29) with ⟨p, q0k, hfp⟩
  have gB : ∀ {H : sZ}, qs flM zS kI one H → p ∈ H →
      ∀ m : ℕ, j7 m ∈ xOf H ↔ ∃ τ ∈ yV H, pair (j7 m) τ ∈ u5 := fun {H} hH hpH =>
    (hψiff hH).1 ((qu hM (C := fun _ => True) (xA (k := 1) hM.1)
      zp hH ψ hρM).2 ⟨p, hpH, hfp⟩)
  rcases q7.1 (xR.1 (hGs.sub _ q0k)) with ⟨hpM, fZ, hpP⟩
  rcases uA (wp hM xH hpM) hpP.1 with ⟨K, hKR⟩
  rcases u4 K (wc (by omega) hKR) hpP with ⟨Y, hYR, τ₀, hYp, hYP, hd1⟩
  let t₀ := wS K τ₀
  have ht₀C : t₀ ∈ zC := wy K τ₀; rcases hYP.2.2.2 [] hYP.2.1 with ⟨t, _, ht0, ht1⟩
  let m := t.length
  let Y₀ := yf Y (t ++ [false])
  let Y₁ := yf Y (t ++ [true])
  rcases v1 hYP ht0 with ⟨hY₀Y, hY₀P, hY₀R, hY₀eq⟩
  rcases v1 hYP ht1 with ⟨hY₁Y, hY₁P, hY₁R, hY₁eq⟩
  by_cases hex : ∃ τ ∈ zC, pair (j7 m) τ ∈ u5 ∧ t₀ ⊆ τ
  · rcases hex with ⟨τ, hτC, hmU, ht₀τ⟩
    rcases yt hτC with ⟨L₀, hL₀⟩
    let L := max K L₀
    classical
    let σ (k : ℕ) : Bool := if pair (j7 k) {∅} ∈ τ then true else false
    rcases u3 (Nat.le_max_left K L₀) (hY₀R _ hYR) hY₀P σ with ⟨Z, hZR, hZY₀, hZP, hd2⟩
    have hZS : zP Z ∈ zS := xR.2 (zL (ym _ hZR) hZP); rcases kh w2 zp hZS with ⟨H, hZH, hH⟩
    have hY₀S : zP Y₀ ∈ zS := xR.2 (zL (ym _ (hY₀R _ hYR)) hY₀P)
    have hY₀H : zP Y₀ ∈ H := hH.up hZH (jU.2 ⟨hZS, hY₀S, (xP hZP.1).2 hZY₀⟩)
    have hpH : p ∈ H := hH.up hZH (jU.2 ⟨hZS, hGs.sub _ q0k, by
      rw [← y4 fZ]; exact (xP hZP.1).2 fun _ h => hYp (hY₀Y (hZY₀ h))⟩)
    have hτG : τ ∈ yV H := yU hH hτC hZH ht₀τ
      (fun k b hm => lt_of_lt_of_le (hL₀ k b hm) (Nat.le_max_right K L₀))
      (fun j hj => xQ hZP.1 (fun _ h => hY₀Y (hZY₀ h)) (hd1 j hj)) hd2
      (fun k => ⟨fun hm => if_pos hm, fun hm => if_neg fun h1 => qN ((qW.1 hτC).2.2 _ _ _ hm h1)⟩)
    have hmx : j7 m ∈ xOf H := (gB hH hpH m).2 ⟨τ, hτG, hmU⟩
    rcases yc.1 hmx with ⟨p', q3T, _, t', q4t, ht'⟩
    rcases hH.dir q3T hY₀H with ⟨r, hrH, hrp', hrY₀⟩
    rcases q7.1 (xR.1 (hH.sub _ hrH)) with ⟨_, _, hrP⟩
    rcases kc (s := []) hrP hrP.2.1 with ⟨hrm, hrl, _⟩
    let u := qd (qR r) [] (m + 1)
    have q0d : u.length = m + 1 := by simp [u, hrl]
    have hur : qB u ∈ r := qo.1 (hrm (m + 1))
    have q1f : u = t' ++ [true] := ht' u ((jU.1 hrp').2.2 hur) q0d
    have q4o : u = t ++ [false] := hY₀eq u (xp.1 ((jU.1 hrY₀).2.2 hur)) (by simp [q0d, m])
    have : t' ++ [true] = t ++ [false] := q1f.symm.trans q4o
    have q20 := congrArg List.getLast? this; simp at q20
  · have hY₁S : zP Y₁ ∈ zS := xR.2 (zL (ym _ (hY₁R _ hYR)) hY₁P)
    rcases kh w2 zp hY₁S with ⟨H, hY₁H, hH⟩
    have hpH : p ∈ H := hH.up hY₁H (jU.2 ⟨hY₁S, hGs.sub _ q0k, by
      rw [← y4 fZ]; exact (xP hY₁P.1).2 fun _ h => hYp (hY₁Y h)⟩)
    classical
    have ht₀G : t₀ ∈ yV H := yU (L := K)
      (σ := fun k => if pair (j7 k) {∅} ∈ t₀ then true else false) hH ht₀C hY₁H
      (fun _ h => h) (fun k b hm => by
        rcases xU.1 hm with ⟨j, hj, he⟩
        cases jF.1 (pair_inj.1 he).1; exact hj)
      (fun j hj => xQ hY₁P.1 hY₁Y (hd1 j hj))
      (fun _ h1 h2 => elim (by omega))
      (fun k => ⟨fun hm => if_pos hm, fun hm => if_neg fun h1 =>
        qN ((qW.1 ht₀C).2.2 _ _ _ hm h1)⟩)
    have hmx : j7 m ∈ xOf H := yc.2 ⟨zP Y₁, hY₁H, hY₁S, t, rfl,
      fun u hu hul => hY₁eq u (xp.1 hu) (by simp [hul, m])⟩
    rcases (gB hH hpH m).1 hmx with ⟨τ, hτG, hmU⟩; have huC := yZ hτG ht₀G
    exact hex ⟨τ ∪ t₀, huC, q0p hmU huC (fun _ h => mem_union.2 (inl h)),
      fun _ h => mem_union.2 (inr h)⟩
private theorem zMP : type_of% @OMA.S_mo_222689.main := by
  have hM := jT; rcases kh w2 zp k6 with ⟨Gs, _, hGs⟩
  let s := zS.sep fun p => p ∈ Gs
  let Ms := kO flM Gs
  let A := aOf Gs
  let MA := kO flM (yV Gs)
  have hGA := wP hGs
  have q2U : IsSacksGeneric flM ZFSet.omega s := ⟨fun _ hp => xR.1 (mem_sep.1 hp).1,
      ⟨qf, mem_sep.2 ⟨k6, hGs.one_in⟩⟩,
      fun p hp q hq hpq => mem_sep.2 ⟨xR.2 hq, hGs.up (mem_sep.1 hp).2
          (jU.2 ⟨(mem_sep.1 hp).1, xR.2 hq, hpq⟩)⟩,
      fun p hp q hq => by
        rcases hGs.dir (mem_sep.1 hp).2 (mem_sep.1 hq).2 with ⟨r, hrG, hrp, hrq⟩
        exact ⟨r, mem_sep.2 ⟨hGs.sub _ hrG, hrG⟩, (jU.1 hrp).2.2, (jU.1 hrq).2.2⟩,
      fun D hDM ⟨gx, fA⟩ => by
        rcases hGs.gen D hDM ⟨fun _ hd => xR.2 (gx _ hd),
          fun p hp => let ⟨q, hqD, hqp⟩ := fA p (xR.1 hp)
            ⟨q, hqD, jU.2 ⟨xR.2 (gx q hqD), hp, hqp⟩⟩⟩
          with ⟨p, hpG, hpD⟩
        exact ⟨p, mem_sep.2 ⟨hGs.sub _ hpG, hpG⟩, hpD⟩⟩
  have g2 : IsAdjoinedZFModel flM s Ms := vM hM zp hGs
  have q1M : IsSetOfOrdinals A := fun α hα => by
    rcases jb.1 (mem_sep.1 hα).1 with ⟨k, rfl⟩; exact ys k
  have q2z : A ∈ MA := vk hGs
  have f6 : ∀ W : sZ, IsTransitiveZFModel W → flM ⊆ W → A ∈ W → MA ⊆ W := by
    intro W hW hMW hAW; have he0 := jJ hW; have he1 := q0 hW he0; have hw := jC hW
    have hge : zC.sep (· ∈ yV Gs) ∈ W := ja hW (hMW xV)
      (j8 (Q₂ := fun v : fV 1 => v 0 ∈ yV Gs)
        (j1 (jx (hMW xV) 0) (j1
          (j9 hW hw (jp
            (j6 (j1 (jn he1 2) (je hW 1 2 0)))
            (jx hAW 1)))
          (j9 hW hw (jp
            (j6 (j1 (jn he0 2) (je hW 1 2 0)))
            (q5 (jx hAW 1))))))
        fun v _ => ⟨fun ⟨hτ, h1, h2⟩ => ⟨hτ, fun k hk => h1 _ (j2 k) ⟨{∅}, he1, rfl, hk⟩,
              fun k hk => h2 _ (j2 k) ⟨∅, he0, rfl, hk⟩⟩,
          fun ⟨hτ, h1, h2⟩ => ⟨hτ, fun kz hkw ⟨_, _, h, hk⟩ => by
              rcases jb.1 hkw with ⟨k, rfl⟩; exact h1 k ((show _ = {∅} from h) ▸ hk),
            fun kz hkw ⟨_, _, h, hk⟩ => by
              rcases jb.1 hkw with ⟨k, rfl⟩; exact h2 k ((show _ = ∅ from h) ▸ hk)⟩⟩)
    exact wN hW hMW hGA.sub hge
  have f3 : IsAdjoinedZFModel flM A MA := ⟨zb hM zR hGA,
      fun x hx => ⟨jg ∅ x, jy hM (jJ hM) hx, trivial, js hGA.one_in x⟩,
      q2z, wF hM zR hGA, f6⟩
  have q2Q : A ∈ Ms := by
    rcases v3 with ⟨aN, _, q10, _, hnm⟩; exact ⟨aN, q10, trivial, (hnm hGs).1⟩
  have fE : MA ⊆ Ms := f6 Ms g2.1 g2.2.1 q2Q
  exact ⟨flM, Ms, MA, ZFSet.omega, s, A, hM, gr, jC hM, inl rfl, q2U, g2, q2Q, q1M, f3,
    ⟨f3.2.1, fun h => u8 hGs (h q2z)⟩,
    ⟨fE, fun h => vR hGs (h g2.2.2.1)⟩⟩
end OMA.P_mo_222689
end

theorem OMA.solution : type_of% @OMA.S_mo_222689.main :=
  OMA.P_mo_222689.zMP
