import OMAStatements.S_mo_321267
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: Open Problems in Random Graphs
-- Upstream: formal-conjectures statements/mo-321267.lean:0 (declaration OMA.S_mo_321267.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/321267 (Henry Zagreb, CC BY-SA)
-- Bukh's problem via J. O'Rourke; complementary colorings as in the
-- product argument in Shinkar, arXiv:1612.04319, Observation 3.2 at p = 1/2.
-- Here the tangent inequality deals with different probabilities. See also
-- Berkowitz et al., arXiv:1811.02018, esp. Section 3 and Conjecture 2.
-- Crux for the second project: each optimal class has a vertex seeing
-- every other class. With no spare edge, these vertices form a clique.
-- With a spare edge, just seeing one edge pays for the entire comparison
-- in an explicit uniform range of the sampling probability.

open Finset OMA.S_mo_321267

namespace OMA.P_mo_321267

variable {V : Type} {E S : Finset (Sym2 V)}

lemma sub (h : SimpleEdges E) (i : S ⊆ E) : SimpleEdges S :=
  fun x hx => h x (i hx)

lemma upper {A : Type} [Fintype A] {c : V → A} (h : Proper E c) :
    chi E ≤ Fintype.card A := by
  apply Nat.sInf_le
  exact ⟨(Fintype.equivFin A) ∘ c, fun x y hxy he =>
    h x y hxy ((Fintype.equivFin A).injective he)⟩

lemma bound {k : ℕ} {c : V → Fin k} (h : Proper E c) : chi E ≤ k :=
  Nat.sInf_le (s := {n : ℕ | ∃ d : V → Fin n, Proper E d}) ⟨c,h⟩

variable [Fintype V]

lemma opt (h : SimpleEdges E) : ∃ c : V → Fin (chi E), Proper E c := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ d : V → Fin n, Proper E d})
  refine ⟨Fintype.card V, Fintype.equivFin V, ?_⟩
  intro x y he eq
  have := (Fintype.equivFin V).injective eq
  subst y
  exact h x he

lemma bestOnto {c : V → Fin (chi E)} (hc : Proper E c) : Function.Surjective c := by
  classical
  let R := univ.image c
  let f : V → R := fun x => ⟨c x, mem_image_of_mem c (mem_univ _)⟩
  have hf : Proper E f := fun x y e he => hc x y e (congrArg Subtype.val he)
  have hl := upper hf
  rw [Fintype.card_coe] at hl
  have hall : R = univ := eq_of_subset_of_card_le (subset_univ R) (by simpa using hl)
  intro i
  have hi : i ∈ R := hall.symm ▸ mem_univ i
  obtain ⟨x, _, hx⟩ := mem_image.mp hi
  exact ⟨x,hx⟩

lemma centers {c : V → Fin (chi E)} (hc : Proper E c) (i : Fin (chi E)) :
    ∃ x, c x = i ∧ ∀ j, i ≠ j → ∃ y, s(x,y) ∈ E ∧ c y = j := by
  classical
  by_contra hn
  have avoid : ∀ x, ∃ j, j ≠ i ∧ (c x ≠ i → j = c x) ∧
      (c x = i → ∀ y, s(x,y) ∈ E → c y ≠ j) := by
    intro x
    by_cases h : c x = i
    · have hnot : ¬∀ j, i ≠ j → ∃ y, s(x,y) ∈ E ∧ c y = j :=
        fun hall => hn ⟨x,h,hall⟩
      push Not at hnot
      obtain ⟨j,hj,hno⟩ := hnot
      exact ⟨j,hj.symm,fun he => (he h).elim,fun _ => hno⟩
    · exact ⟨c x,h,fun _ => rfl,fun he => (h he).elim⟩
  choose f hf using avoid
  have hp : Proper E f := by
    intro x y he
    have ne := hc x y he
    by_cases hx : c x = i
    · have hy : c y ≠ i := fun h => ne (hx.trans h.symm)
      rw [(hf y).2.1 hy]
      exact ((hf x).2.2 hx y he).symm
    rw [(hf x).2.1 hx]
    by_cases hy : c y = i
    · exact (hf y).2.2 hy x (Sym2.eq_swap ▸ he)
    rw [(hf y).2.1 hy]
    exact ne
  obtain ⟨x,hx⟩ := bestOnto hp i
  exact (hf x).1 hx

lemma inK {k : ℕ} {x y : Fin k} : s(x,y) ∈ clique k ↔ x ≠ y := by
  simp only [clique, mem_filter, mk_mem_sym2_iff, mem_univ, Sym2.mk_isDiag_iff, true_and]

lemma noLoop (k : ℕ) : SimpleEdges (clique k) :=
  fun _ h => inK.mp h rfl

lemma ontoEdges {c : V → Fin (chi E)} (hc : Proper E c) :
    E.image (Sym2.map c) = clique (chi E) := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    induction a using Sym2.inductionOn with
    | _ x y => exact inK.mpr (hc x y ha)
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      obtain ⟨x, hx, hx'⟩ := centers hc i
      obtain ⟨y, he', hy⟩ := hx' j (inK.mp he)
      exact mem_image.mpr ⟨s(x,y), he', by rw [Sym2.map_mk,hx,hy]⟩

lemma pullBack {c : V → Fin (chi E)} (hc : Proper E c)
    (hin : Set.InjOn (Sym2.map c) (E : Set (Sym2 V)))
    (hs : S ⊆ E) : chi (S.image (Sym2.map c)) ≤ chi S := by
  classical
  choose g cg seen using centers hc
  have inv : ∀ x y, s(x,y) ∈ E → s(g (c x),g (c y)) = s(x,y) := by
    intro x y he
    have ne := hc x y he
    obtain ⟨z,hz,hz'⟩ := seen (c x) (c y) ne
    obtain ⟨w,hw,hw'⟩ := seen (c y) (c x) ne.symm
    have ez := hin hz he (by simp only [Sym2.map_mk,cg,hz'])
    have ew := hin hw (show s(y,x) ∈ E from Sym2.eq_swap ▸ he)
      (by simp only [Sym2.map_mk,cg,hw'])
    have ex : g (c x) = x := (Sym2.eq_iff.mp ez).elim And.left
      (fun h => (ne ((cg _).symm.trans (congrArg c h.1))).elim)
    have ey : g (c y) = y := (Sym2.eq_iff.mp ew).elim And.left
      (fun h => (ne.symm ((cg _).symm.trans (congrArg c h.1))).elim)
    rw [ex,ey]
  obtain ⟨d,hd⟩ := opt (sub (E := E) (fun x h => hc x x h rfl) hs)
  apply bound (c := d ∘ g)
  intro i j hij
  have hm : s(g i,g j) ∈ S := by
    obtain ⟨a, ha, he⟩ := mem_image.mp hij
    change Sym2.map g s(i,j) ∈ S
    rw [← he]
    induction a using Sym2.inductionOn with
    | _ x y => simpa only [Sym2.map_mk,inv x y (hs ha)] using ha
  exact hd _ _ hm

omit [Fintype V] in
lemma nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E S : Finset (Sym2 V)) :
    0 ≤ mass E p S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _)

omit [Fintype V] in
lemma total (E : Finset (Sym2 V)) (p : ℝ) :
    ∑ S ∈ E.powerset, mass E p S = 1 := by
  unfold mass
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

lemma tight (h : SimpleEdges E) (ht : E.card ≤ (clique (chi E)).card)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : mean (clique (chi E)) p ≤ mean E p := by
  classical
  obtain ⟨c,hc⟩ := opt h
  rw [← ontoEdges hc] at ht ⊢
  have hi := card_image_iff.mp (le_antisymm card_image_le ht)
  unfold mean
  rw [powerset_image, sum_image (image_injOn_powerset_of_injOn hi)]
  apply sum_le_sum
  intro S hs
  have hs' := mem_powerset.mp hs
  have hm : mass (E.image (Sym2.map c)) p (S.image (Sym2.map c)) = mass E p S := by
    unfold mass
    rw [card_image_of_injOn hi,card_image_of_injOn (hi.mono (fun _ hx => hs' hx))]
  rw [hm]
  apply mul_le_mul_of_nonneg_left _ (nonneg hp hq _ _)
  exact_mod_cast pullBack hc hi hs'

lemma oneEdge [DecidableEq V] (x y : V) (hs : SimpleEdges (insert s(x,y) S)) :
    chi (insert s(x,y) S) ≤ chi S + 1 := by
  obtain ⟨c,hc⟩ := opt (sub hs (subset_insert _ _))
  let d : V → Fin (chi S + 1) := fun v => if v = x then Fin.last _ else (c v).castSucc
  apply bound (c := d)
  intro i j he
  have nij : i ≠ j := by rintro rfl; exact hs i he
  by_cases a : i = x
  · have b : j ≠ x := fun hj => nij (a.trans hj.symm)
    apply Ne.symm
    simp [d,a,b]
  by_cases b : j = x
  · simp [d,a,b]
  have hij : s(i,j) ∈ S := (mem_insert.mp he).resolve_left (by
    intro eq
    rcases Sym2.eq_iff.mp eq with t|t
    · exact a t.1
    · exact b t.2)
  simpa only [d, if_neg a, if_neg b, ne_eq, Fin.castSucc_inj] using hc i j hij

variable [Nonempty V]

lemma positive (h : SimpleEdges E) : 1 ≤ chi E := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨c,_⟩ := opt h
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (c x).isLt)

omit [Nonempty V] in
lemma pairBound [DecidableEq V] (h : SimpleEdges E) (hs : S ⊆ E) :
    chi E ≤ chi S * chi (E \ S) := by
  obtain ⟨c,hc⟩ := opt (sub h hs)
  obtain ⟨d,hd⟩ := opt (sub h (sdiff_subset (s := E) (t := S)))
  have ht : Proper E (fun x => (c x, d x)) := by
    intro x y he eq
    by_cases hz : s(x,y) ∈ S
    · exact hc _ _ hz (congrArg Prod.fst eq)
    · exact hd _ _ (mem_sdiff.mpr ⟨he,hz⟩) (congrArg Prod.snd eq)
  simpa [Fintype.card_prod] using upper ht

omit [Nonempty V] [Fintype V] in
lemma complement [DecidableEq V] (E : Finset (Sym2 V)) (p : ℝ) :
    mean E (1-p) = ∑ S ∈ E.powerset, mass E p S * (chi (E \ S) : ℝ) := by
  symm
  unfold mean
  refine sum_bij' (fun S _ => E \ S) (fun S _ => E \ S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro S hs
  have t := mem_powerset.mp hs
  simp only [mass,card_sdiff_of_subset t, Nat.sub_sub_self (card_le_card t), sub_sub_cancel]
  rw [mul_comm (p ^ S.card)]

lemma lowerMean (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    1 ≤ mean E p := by
  calc
    1 = ∑ S ∈ E.powerset, mass E p S := (total E p).symm
    _ ≤ mean E p := by
      apply sum_le_sum
      intro S hS
      exact le_mul_of_one_le_right (nonneg hp hq _ _) (by
        exact_mod_cast positive (sub h (mem_powerset.mp hS)))

lemma paired (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    (chi E : ℝ) ≤ mean E p * mean E (1-p) := by
  classical
  let k := (chi E : ℝ)
  let a := mean E p
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (lowerMean h hp hq)
  have tangent : ∀ S ∈ E.powerset, 2 * a * k ≤ a^2 * chi (E \ S) + k * chi S := by
    intro S hS
    have hs := mem_powerset.mp hS
    have hh : k ≤ (chi S : ℝ) * chi (E \ S) := by unfold k; exact_mod_cast pairBound h hs
    have hpos : (0 : ℝ) < chi S := by exact_mod_cast positive (sub h hs)
    have hk : 0 ≤ k := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a),
      mul_nonneg hk (sq_nonneg ((chi S : ℝ) - a))]
  have hh : 2 * a * k ≤ a^2 * mean E (1-p) + k * a := by
    change 2 * a * k ≤ a^2 * mean E (1-p) + k * mean E p
    rw [complement, mean, mul_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ S ∈ E.powerset, mass E p S * (2 * a * k) := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro S hS
        exact (mul_le_mul_of_nonneg_left (tangent S hS) (nonneg hp hq _ _)).trans (by
          apply le_of_eq; ring)
  change k ≤ a * mean E (1-p)
  apply le_of_mul_le_mul_left _ ha
  linarith

omit [Nonempty V] [Fintype V] in
lemma step [DecidableEq V] {e : Sym2 V} (he : e ∉ E) (p : ℝ) :
    mean (insert e E) p = (1-p) * mean E p +
      p * ∑ S ∈ E.powerset, mass E p S * (chi (insert e S) : ℝ) := by
  unfold mean
  rw [sum_powerset_insert he,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have ha := card_le_card (mem_powerset.mp hS)
    unfold mass
    rw [card_insert_of_notMem he,show E.card + 1 - S.card = E.card - S.card + 1 by omega,
      pow_succ]
    ring
  · apply sum_congr rfl
    intro S hS
    unfold mass
    rw [card_insert_of_notMem he,card_insert_of_notMem (notMem_mono (mem_powerset.mp hS) he),
      Nat.add_sub_add_right,pow_succ]
    ring

lemma sandwich (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    2 - (1-p)^E.card ≤ mean E p ∧ mean E p ≤ 1 + E.card * p := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have he : chi (∅ : Finset (Sym2 V)) = 1 :=
      le_antisymm (bound (c := fun _ => (0 : Fin 1)) (by intro x y he; simp at he)) (positive h)
    simp [mean,mass,he]
    norm_num
  | @insert e E he ih =>
    obtain ⟨hl,hu⟩ := ih (sub h (subset_insert _ _))
    induction e using Sym2.inductionOn with
    | _ x y =>
      have est : ∀ S ∈ E.powerset, 2 ≤ (chi (insert s(x,y) S) : ℝ) ∧
          (chi (insert s(x,y) S) : ℝ) ≤ chi S + (1:ℝ) := by
        intro S hS
        have hh := sub h (insert_subset_insert _ (mem_powerset.mp hS))
        obtain ⟨d,hd⟩ := opt hh
        have hn := hd x y (mem_insert_self _ _)
        constructor
        · have hlo : 2 ≤ chi (insert s(x,y) S) := by
            by_contra! hbad
            apply hn
            apply Fin.ext
            omega
          exact_mod_cast hlo
        · exact_mod_cast oneEdge x y hh
      let F := ∑ S ∈ E.powerset, mass E p S * (chi (insert s(x,y) S) : ℝ)
      have lo : 2 ≤ F := by
        calc
          _ = ∑ S ∈ E.powerset, mass E p S * 2 := by rw [← sum_mul,total,one_mul]
          _ ≤ F := sum_le_sum fun S hS =>
            mul_le_mul_of_nonneg_left (est S hS).1 (nonneg hp hq _ _)
      have hi : F ≤ mean E p + 1 := by
        calc
          F ≤ ∑ S ∈ E.powerset, mass E p S * ((chi S : ℝ) + 1) :=
            sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (est S hS).2 (nonneg hp hq _ _)
          _ = _ := by simp_rw [mul_add,mul_one]; rw [sum_add_distrib,total]; rfl
      rw [step he,card_insert_of_notMem he,Nat.cast_succ,pow_succ]
      change _ ≤ (1-p) * mean E p + p * F ∧ (1-p) * mean E p + p * F ≤ _
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq),
          mul_le_mul_of_nonneg_left lo hp]
      · nlinarith only [hu,mul_le_mul_of_nonneg_left hi hp]

lemma quadratic {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (m : ℕ) :
    (1-p)^(m+1) ≤ 1 - ((m : ℝ) + 1) * p + m * (m + 1 : ℝ) * p^2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (1-p) (m+1),Nat.cast_succ]
    have hn : (0 : ℝ) ≤ m * (m + 1 : ℝ) * p^3 := by positivity
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq), hn]

lemma sparse (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (ht : ((clique (chi E)).card : ℝ) * ((clique (chi E)).card + 1 : ℝ) * p ≤ 2) :
    mean (clique (chi E)) p ≤ mean E p := by
  rcases le_or_gt E.card (clique (chi E)).card with hle|hlt
  · exact tight h hle hp hq
  have : Nonempty (Fin (chi E)) := ⟨⟨0,positive h⟩⟩
  apply (sandwich (noLoop (chi E)) hp hq).2.trans
  apply le_trans _ (sandwich h hp hq).1
  have hpow := pow_le_pow_of_le_one (sub_nonneg.mpr hq) (sub_le_self 1 hp)
    (show (clique (chi E)).card + 1 ≤ E.card from hlt)
  linarith only [quadratic hp hq (clique (chi E)).card, hpow, mul_le_mul_of_nonneg_right ht hp]

end OMA.P_mo_321267

open OMA.P_mo_321267

theorem OMA.solution : type_of% @OMA.S_mo_321267.main := by
  intro V inst ne E h p hp hq
  exact ⟨paired h hp hq, sparse h hp hq⟩
