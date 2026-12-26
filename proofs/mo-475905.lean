import OMAStatements.S_mo_475905
import Mathlib.Tactic

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_475905

namespace OMA.P_mo_475905

lemma meetLeft {T : Opens} (u v : T.U) : Sub T (T.meet u v) u :=
  fun y hy => ((T.mem_meet u v y).mp hy).1

lemma meetRight {T : Opens} (u v : T.U) : Sub T (T.meet u v) v :=
  fun y hy => ((T.mem_meet u v y).mp hy).2

lemma subTrans {T : Opens} {u v w : T.U} (h : Sub T v u)
    (k : Sub T w v) : Sub T w u :=
  fun y hy => h y (k y hy)

def vanishing {T : Opens} (A : Sections T) (x : Nat → T.X)
    (n : Nat) : Subsheaf A where
  has u s := ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)
  zero u i _ hi := ⟨u, fun _ hy => hy, hi, A.res_zero _⟩
  sub u s t hs ht i hi hx := by
    obtain ⟨v, hv, hxv, hzv⟩ := hs i hi hx
    obtain ⟨w, hw, hxw, hzw⟩ := ht i hi hx
    let l := subTrans hv (meetLeft v w)
    refine ⟨T.meet v w, l, (T.mem_meet v w (x i)).mpr ⟨hxv, hxw⟩, ?_⟩
    have es : A.res l s = A.zero (T.meet v w) := by
      rw [← A.trans hv (meetLeft v w) l s, hzv, A.res_zero]
    have et : A.res l t = A.zero (T.meet v w) := by
      rw [← A.trans hw (meetRight v w) l t, hzw, A.res_zero]
    rw [A.res_sub, es, et, A.sub_zero]
  act u d s hs i hi hx := by
    obtain ⟨v, hv, hxv, hzv⟩ := hs i hi hx
    exact ⟨v, hv, hxv, by rw [A.res_act, hzv, A.act_zero]⟩
  restrict u v h s hs i hi hx := by
    obtain ⟨w, hw, hxw, hzw⟩ := hs i hi (h _ hx)
    let k := meetLeft v w
    let r := meetRight v w
    let l := subTrans h k
    refine ⟨T.meet v w, k, (T.mem_meet v w (x i)).mpr ⟨hx, hxw⟩, ?_⟩
    rw [A.trans h k l s, ← A.trans hw r l s, hzw, A.res_zero]
  glue u s h i hi hx := by
    obtain ⟨v, hv, hxv, hvs⟩ := h (x i) hx
    obtain ⟨w, hw, hxw, hzw⟩ := hvs i hi hxv
    exact ⟨w, subTrans hv hw, hxw, (A.trans hv hw _ s).symm.trans hzw⟩

lemma avoidEarlier {T : Opens} (x : Nat → T.X)
    (hinj : ∀ i j, x i = x j → i = j) (n : Nat)
    (u : T.U) (hu : T.mem u (x n)) (k : Nat) (hk : k ≤ n) :
    ∃ v, Sub T v u ∧ T.mem v (x n) ∧ ∀ i, i < k → ¬ T.mem v (x i) := by
  induction k with
  | zero =>
    exact ⟨u, fun _ hy => hy, hu, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨v, hv, hx, ha⟩ := ih (by omega)
    let w := T.withoutPoint (x k)
    have hne : x n ≠ x k := fun e => by have := hinj n k e; omega
    refine ⟨T.meet v w, subTrans hv (meetLeft v w),
      (T.mem_meet v w (x n)).mpr ⟨hx, (T.mem_withoutPoint _ _).mpr hne⟩, ?_⟩
    intro i hi hy
    by_cases e : i = k
    · subst i
      exact (T.mem_withoutPoint _ _).mp (meetRight v w _ hy) rfl
    · exact ha i (by omega) (meetLeft v w _ hy)

end OMA.P_mo_475905

open OMA.P_mo_475905

theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x hinj hnonzero
  refine ⟨vanishing A x, fun _ _ _ => Iff.rfl, ?_⟩
  intro n
  constructor
  · intro u s hs i hi hx
    exact hs i (by omega) hx
  · obtain ⟨u, hu, s, hs⟩ := hnonzero n
    obtain ⟨v, hv, hx, ha⟩ := avoidEarlier x hinj n u hu n (Nat.le_refl n)
    refine ⟨v, A.res hv s, fun i hi hy => (ha i hi hy).elim, ?_⟩
    intro h
    obtain ⟨w, hw, hxw, hz⟩ := h n (Nat.lt_succ_self n) hx
    exact hs ⟨w, subTrans hv hw, hxw, (A.trans hv hw _ s).symm.trans hz⟩
