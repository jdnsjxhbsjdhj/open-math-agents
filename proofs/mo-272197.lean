import OMAStatements.S_mo_272197
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_272197

namespace OMA.P_mo_272197

section
variable {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
variable {W : ClosedGSubspace A} {S : CoeffApproxScheme G K}

lemma eval_val (l : List (K.Carrier × G.Carrier)) (h : G.Carrier → (subspaceLC W).Carrier) :
    (evalLinComb (subspaceLC W) l h).val = evalLinComb V l (fun g => (h g).val) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, g⟩
    simpa only [evalLinComb, subspaceLC] using congrArg (V.add (V.smul a (h g).val)) ih

lemma sum_val (c : Nat → (subspaceLC W).Carrier) (g : G.Carrier) (n : Nat) :
    (partialSum S (subspaceLC W) c g n).val = partialSum S V (fun i => (c i).val) g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [partialSum, subspaceLC] using congrArg (fun z => V.add z (V.smul (S.basis n g) (c n).val)) ih

lemma tendsto_val (s : Nat → (subspaceLC W).Carrier) (x : (subspaceLC W).Carrier) :
    Tendsto (subspaceLC W) s x ↔ Tendsto V (fun n => (s n).val) x.val := Iff.rfl

lemma closed_limit (s : Nat → (subspaceLC W).Carrier) (x : V.Carrier)
    (hx : Tendsto V (fun n => (s n).val) x) : W.mem x := by
  apply W.is_closed
  intro α
  obtain ⟨N, hN⟩ := hx α
  let w := (s N).val
  have e : V.neg (V.add w (V.neg x)) = V.add x (V.neg w) := by
    have ez : V.add (V.add w (V.neg x)) (V.add x (V.neg w)) = V.zero := by
      rw [V.add_assoc w, ← V.add_assoc (V.neg x), V.add_left_neg, V.zero_add,
        V.add_comm w, V.add_left_neg]
    calc
      _ = V.add (V.neg (V.add w (V.neg x))) V.zero := (V.add_zero _).symm
      _ = _ := by rw [← ez, ← V.add_assoc, V.add_left_neg, V.zero_add]
  exact ⟨w, (s N).property, e ▸ V.nbhd_neg α _ (hN N (Nat.le_refl N))⟩

lemma analytic_val (h : G.Carrier → (subspaceLC W).Carrier) :
    IsGAnalytic S (subspaceLC W) h ↔ IsGAnalytic S V (fun g => (h g).val) := by
  constructor
  · rintro ⟨c, hzero, hsum, heval⟩
    refine ⟨fun n => (c n).val, hzero, fun g => ?_, fun n => ?_⟩
    · simpa only [sum_val] using (tendsto_val _ _).mp (hsum g)
    · simpa only [eval_val] using (tendsto_val _ _).mp (heval n)
  · rintro ⟨c, hzero, hsum, heval⟩
    have hc (n : Nat) : W.mem (c n) :=
      closed_limit (fun m => evalLinComb (subspaceLC W) (S.approxOps n m) h) _
        (by simpa only [eval_val] using heval n)
    let d : Nat → (subspaceLC W).Carrier := fun n => ⟨c n, hc n⟩
    refine ⟨d, hzero, fun g => (tendsto_val _ _).mpr ?_, fun n => (tendsto_val _ _).mpr ?_⟩
    · simpa only [sum_val] using hsum g
    · simpa only [eval_val] using heval n

lemma lift_analytic (f : G.Carrier → V.Carrier) :
    (TakesValuesIn W f ∧ IsGAnalytic S V f) ↔
      ∃ h : G.Carrier → (subspaceLC W).Carrier,
        (∀ g, (h g).val = f g) ∧ IsGAnalytic S (subspaceLC W) h := by
  constructor
  · rintro ⟨hf, ha⟩
    exact ⟨fun g => ⟨f g, hf g⟩, fun _ => rfl, (analytic_val _).mpr ha⟩
  · rintro ⟨h, hh, ha⟩
    have e : (fun g => (h g).val) = f := funext hh
    rw [← e]
    exact ⟨fun g => (h g).property, (analytic_val h).mp ha⟩

def vectorMap (w : AnalyticVectors S (subspaceAction W)) : W1 S W :=
  ⟨⟨w.val.val, (analytic_val _).mp w.property⟩, w.val.property⟩

lemma orbit_inj (x y : AnalyticVectors S A) (h : orbitEmbed S A x = orbitEmbed S A y) : x = y := by
  have e := congrArg (fun f : GAnalyticFunc S V => f.val G.one) h
  apply Subtype.ext
  change A.act G.one x.val = A.act G.one y.val at e
  simpa only [A.act_one] using e

lemma vector_nbhd (α : V.Idx) (w : AnalyticVectors S (subspaceAction W)) :
    AnalyticNbhd S (subspaceAction W) α w ↔ AnalyticNbhd S A α (vectorMap w).val := by
  let h := orbitMap (subspaceAction W) w.val
  have eh : (fun g => (orbitMap (subspaceAction W) w.val g).val) = orbitMap A (vectorMap w).val.val := rfl
  constructor
  · intro hw c hc
    have hl (n : Nat) : W.mem (c n) :=
      closed_limit (fun m => evalLinComb (subspaceLC W) (S.approxOps n m) h) _
        (by simpa only [eval_val, h, eh] using hc n)
    exact hw (fun n => ⟨c n, hl n⟩) (fun n => (tendsto_val _ _).mpr
      (by simpa only [eval_val, h, eh] using hc n))
  · intro hw c hc
    exact hw (fun n => (c n).val) (fun n => by
      simpa only [eval_val, ← eh, h] using (tendsto_val _ _).mp (hc n))

end

open Finset

lemma choose_cast (n k : Nat) : natChoose n k = (n.choose k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> simp [natChoose]
  | succ n ih => cases k <;> simp [natChoose, Nat.choose_succ_succ, ih]

lemma diff_sign (n : Nat) :
    (((if n % 2 = 0 then 1 else -1 : Int) : Rat)) = (-1 : Rat) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two]
  have e : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases e with e | e <;> simp [e]

def diff (n : Nat) (f : Nat → Rat) : Rat :=
  ∑ k ∈ range (n + 1), (n.choose k : Rat) * ((-1 : Rat) ^ (n - k) * f k)

lemma diff_step (n : Nat) (f : Nat → Rat) :
    diff (n + 1) f = diff n (fun k => f (k + 1) - f k) := by
  unfold diff
  rw [sum_choose_succ_mul (fun i j => (-1 : Rat) ^ j * f i)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have e : n + 1 - k = (n - k) + 1 := by
    have := mem_range.mp hk
    omega
  rw [e, pow_succ]
  ring

lemma diff_const (n : Nat) (x : Rat) : diff (n + 1) (fun _ => x) = 0 := by
  rw [diff_step]
  simp [diff]

lemma eval_diff_aux (n k : Nat) (f : Int → q2Space.Carrier) (p : q2Space.Carrier → Rat)
    (h0 : p q2Space.zero = 0)
    (ha : ∀ x y, p (q2Space.add x y) = p x + p y)
    (hm : ∀ (a : Rat) x, p (q2Space.smul a x) = a * p x) :
    p (evalLinComb (G := zGroup) q2Space (mahlerDiffAux n k) f) =
      ∑ i ∈ range k, (n.choose i : Rat) * ((-1 : Rat) ^ (n - i) * p (f (i : Int))) := by
  induction k with
  | zero => simpa [mahlerDiffAux, evalLinComb] using h0
  | succ k ih =>
    change p (q2Space.add (q2Space.smul
      (((if (n - k) % 2 = 0 then 1 else -1 : Int) * natChoose n k : Int) : Rat)
      (f (k : Int))) (evalLinComb (G := zGroup) q2Space (mahlerDiffAux n k) f)) = _
    erw [ha, hm, ih, sum_range_succ, add_comm]
    congr 1
    rw [Int.cast_mul, diff_sign, choose_cast, Int.cast_natCast]
    ring

def affineCoeff (v : q2Space.Carrier) : Nat → q2Space.Carrier
  | 0 => v
  | 1 => (2 * v.2, 0)
  | _ + 2 => (0, 0)

lemma affine_eval (v : q2Space.Carrier) (n : Nat) :
    evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v) = affineCoeff v n := by
  apply Prod.ext
  · trans diff n (fun k => v.1 + (((2 * (k : Int) : Int) : Rat) * v.2))
    · exact eval_diff_aux n (n + 1) (orbitMap unipotentAction v) Prod.fst rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
    cases n with
    | zero => simp [diff, affineCoeff]
    | succ n =>
      rw [diff_step]
      have e : (fun k : Nat => (v.1 + (((2 * ((k + 1 : Nat) : Int) : Int) : Rat) * v.2)) -
          (v.1 + (((2 * (k : Int) : Int) : Rat) * v.2))) = fun _ => 2 * v.2 := by
        funext k
        push_cast
        ring
      rw [e]
      cases n with
      | zero => simp [diff, affineCoeff]
      | succ n => simpa only [affineCoeff] using diff_const n (2 * v.2)
  · trans diff n (fun _ => v.2)
    · exact eval_diff_aux n (n + 1) (orbitMap unipotentAction v) Prod.snd rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
    cases n with
    | zero => simp [diff, affineCoeff]
    | succ n => cases n <;> exact diff_const _ _

lemma affine_sum (v : q2Space.Carrier) (g : zGroup.Carrier) (n : Nat) :
    partialSum mahlerScheme q2Space (affineCoeff v) g (n + 2) = orbitMap unipotentAction v g := by
  induction n with
  | zero =>
    let t : Int := g
    have h0 : mahlerScheme.basis 0 g = (1 : Rat) := by
      change (1 : Rat) / 1 = 1
      exact div_one _
    have h1 : mahlerScheme.basis 1 g = (t : Rat) := by
      simp [mahlerScheme, mahlerBinom, fallingFact, ratFact, t] <;> rfl
    change q2Space.add (q2Space.add q2Space.zero (q2Space.smul (mahlerScheme.basis 0 g) v))
      (q2Space.smul (mahlerScheme.basis 1 g) (2 * v.2, 0)) = _
    rw [h0, h1]
    change (0 + (1 : Rat) * v.1 + (t : Rat) * (2 * v.2),
        0 + (1 : Rat) * v.2 + (t : Rat) * 0) =
      (v.1 + (((2 * t : Int) : Rat) * v.2), v.2)
    apply Prod.ext <;> push_cast <;> ring
  | succ n ih =>
    change q2Space.add (partialSum mahlerScheme q2Space (affineCoeff v) g (n + 2))
      (q2Space.smul (mahlerScheme.basis (n + 2) g) q2Space.zero) = _
    rw [ih, q2Space.smul_zero, q2Space.add_zero]

lemma affine_analytic (v : q2Space.Carrier) :
    IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v) := by
  refine ⟨affineCoeff v, fun α => ⟨2, ?_⟩, fun g α => ⟨2, ?_⟩, fun n α => ⟨0, ?_⟩⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact q2Space.nbhd_zero α
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [affine_sum, q2Space.add_comm, q2Space.add_left_neg]
    exact q2Space.nbhd_zero α
  · intro m _
    change q2Space.inNbhd α
      (q2Space.add (evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v))
        (q2Space.neg (affineCoeff v n)))
    erw [affine_eval, q2Space.add_comm, q2Space.add_left_neg]
    exact q2Space.nbhd_zero α

end OMA.P_mo_272197

open OMA.P_mo_272197

theorem OMA.solution : type_of% @OMA.S_mo_272197.main := by
  refine ⟨fun _ _ _ _ _ _ f => lift_analytic f, ?_, ?_⟩
  · intro K G S V A W
    refine ⟨orbit_inj, orbit_inj, fun x y h => Subtype.ext h, vectorMap, fun _ => rfl, ?_, ?_, vector_nbhd⟩
    · intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : W1 S W => z.val.val) e))
    · intro y
      let v : (subspaceLC W).Carrier := ⟨y.val.val, y.property⟩
      let w : AnalyticVectors S (subspaceAction W) := ⟨v, (analytic_val _).mpr y.val.property⟩
      exact ⟨w, Subtype.ext (Subtype.ext rfl)⟩
  · let v : AnalyticVectors mahlerScheme unipotentAction := ⟨(1, 0), affine_analytic (1, 0)⟩
    refine ⟨rfl, ?_, ?_, affine_analytic, ?_, ⟨⟨v, rfl⟩⟩⟩
    · change ¬ (1 : Rat) = 0
      decide
    · intro h
      have e := congrArg (@Prod.fst Rat Rat) h
      change (0 : Rat) + (((2 * (1 : Int) : Int) : Rat) * 1) = 0 at e
      norm_num at e
    · exact ⟨⟨⟨v.val, rfl⟩, (analytic_val _).mpr v.property⟩⟩
