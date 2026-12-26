import OMAStatements.S_mo_317262

open OMA.S_mo_317262

namespace OMA.S_mo_317262

/-- 高型实参的唯一性由所有点上的求值唯一性给出。 -/
private theorem unique {F G r xs p n u v}
    (d : Eval F G r xs p n u) (e : Eval F G r xs p n v) : u = v := by
  induction d generalizing v with
  | zero | succ | left | right | param => cases e; rfl
  | arg h =>
    cases e with
    | arg h' =>
      cases Option.some.inj (h.symm.trans h')
      rfl
  | pair _ _ ihp ihq =>
    cases e with
    | pair hp hq => exact congrArg₂ Nat.pair (ihp hp) (ihq hq)
  | comp _ _ ihq ihp =>
    cases e with
    | comp hq hp =>
      cases ihq hq
      exact ihp hp
  | precZero h _ ih =>
    cases e with
    | precZero _ hp => exact ih hp
    | precSucc h' => omega
  | precSucc h _ _ ihp ihq =>
    cases e with
    | precZero h' => omega
    | precSucc h' hp hq =>
      cases Nat.succ.inj (h.symm.trans h')
      cases ihp hp
      exact ihq hq
  | search _ _ ihz ihs =>
    cases e with
    | search hz hs =>
      apply le_antisymm
      · exact le_of_not_gt fun h => Nat.succ_ne_zero _ (ihs _ h hz)
      · exact le_of_not_gt fun h => Nat.succ_ne_zero _ (ihz (hs _ h)).symm
  | universal h _ ih =>
    cases e with
    | universal h' hp =>
      cases Option.some.inj (h.symm.trans h')
      exact ih hp
  | app₂ _ ih =>
    cases e with
    | app₂ h => exact congrArg _ (funext fun i => ih i (h i))
  | app₃ _ ih =>
    cases e with
    | app₃ h => exact congrArg _ (funext fun x => ih x (h x))
  | subst₁ _ _ ihp ihq =>
    cases e with
    | subst₁ hp hq =>
      cases funext (fun i => ihp i (hp i))
      exact ihq hq
  | subst₂ _ _ ihp ihq =>
    cases e with
    | subst₂ hp hq =>
      cases funext (fun x => ihp x (hp x))
      exact ihq hq

/-- 第 n 位与编号 n 的程序在 n 上的输出相异，发散时也有定义。 -/
private noncomputable def diagonal (G : TypeTwo) (r : Baire) (n : ℕ) : ℕ := by
  classical
  exact if ∃ p : Prog, Encodable.decode n = some p ∧ Eval none G r [] p n 0
    then 1 else 0

private theorem outside (G : TypeTwo) (r : Baire) :
    diagonal G r ∉ sectionOne none G r := by
  classical
  rintro ⟨p, hp⟩
  let n := Encodable.encode p
  have hn := hp n
  unfold diagonal at hn
  split at hn
  · next h =>
      obtain ⟨q, hq, hzero⟩ := h
      have he : p = q := Option.some.inj ((Encodable.encodek p).symm.trans hq)
      subst q
      exact Nat.one_ne_zero (unique hn hzero)
  · next h => exact h ⟨p, Encodable.encodek p, hn⟩

/-- 将 G、r、n 打包成单个二型实参。 -/
private def pack (G : TypeTwo) (r : Baire) (n : ℕ) : TypeTwo :=
  fun x => Nat.pair n (Nat.pair (r (x 0)) (G x))

private noncomputable def jump : TypeThree := by
  classical
  exact fun H => Nat.pair (if ∀ x, H x = 0 then 0 else 1)
    (diagonal (fun x => (H x).unpair.2.unpair.2)
      (fun i => (H (fun _ => i)).unpair.2.unpair.1) (H 0).unpair.1)

private theorem unpack (G : TypeTwo) (r : Baire) (n : ℕ) :
    (jump (pack G r n)).unpair.2 = diagonal G r n := by
  simp only [jump, pack, Nat.unpair_pair]

/-- 若 p 计算 G，则把 p 插入一次三型应用就能计算对角实数。 -/
private theorem inside {G : TypeTwo} {r : Baire} (h : computesTwo jump r G) :
    diagonal G r ∈ sectionOne (some jump) 0 r := by
  obtain ⟨p, hp⟩ := h
  let idProg := Prog.pair .left .right
  let body := Prog.pair idProg
    (.pair (.comp .param (.comp (.arg 0) .zero)) (.comp p .zero))
  refine ⟨.comp .right (.app₃ body), fun n => ?_⟩
  have hb (x : Baire) : Eval (some jump) 0 r [x] body n (pack G r n x) := by
    have hi : Eval (some jump) 0 r [x] idProg n n := by
      simpa only [Nat.pair_unpair] using
        (Eval.pair (Eval.left (F := some jump) (G := 0) (r := r) (xs := [x]) (n := n))
          Eval.right)
    exact .pair hi (.pair (.comp (.comp .zero (.arg rfl)) .param) (.comp .zero (hp x)))
  rw [← unpack G r n]
  exact .comp (.app₃ hb) .right

/-- 将通常的单预言机计算逐条翻译为有限型程序。这里只需要保持收敛值。 -/
private theorem liftOracle {r : Baire} {f : ℕ →. ℕ}
    (h : Nat.RecursiveIn {(r : ℕ →. ℕ)} f) :
    ∃ p, ∀ n m, m ∈ f n → Eval (some jump) 0 r [] p n m := by
  induction h with
  | zero =>
    refine ⟨.zero, fun n m hm => ?_⟩
    cases Part.mem_some_iff.mp hm
    exact .zero
  | succ =>
    refine ⟨.succ, fun n m hm => ?_⟩
    cases Part.mem_some_iff.mp hm
    exact .succ
  | left =>
    refine ⟨.left, fun n m hm => ?_⟩
    cases Part.mem_some_iff.mp hm
    exact .left
  | right =>
    refine ⟨.right, fun n m hm => ?_⟩
    cases Part.mem_some_iff.mp hm
    exact .right
  | oracle g hg =>
    obtain rfl := Set.mem_singleton_iff.mp hg
    refine ⟨.param, fun n m hm => ?_⟩
    cases Part.mem_some_iff.mp hm
    exact .param
  | pair _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    refine ⟨.pair p q, fun n m hm => ?_⟩
    simp only [seq_eq_bind_map, Part.map_eq_map, Part.bind_eq_bind, Part.bind_map,
      Part.mem_bind_iff, Part.mem_map_iff] at hm
    obtain ⟨u, hu, v, hv, rfl⟩ := hm
    exact .pair (hp n u hu) (hq n v hv)
  | comp _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    refine ⟨.comp p q, fun n m hm => ?_⟩
    obtain ⟨u, hu, hv⟩ := Part.mem_bind_iff.mp hm
    exact .comp (hq n u hu) (hp u m hv)
  | prec _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    refine ⟨.prec p q, fun n m hm => ?_⟩
    obtain ⟨⟨a, k⟩, rfl⟩ := Nat.pairEquiv.surjective n
    simp only [Nat.pairEquiv_apply, Function.uncurry_apply_pair, Nat.unpair_pair] at hm ⊢
    induction k generalizing m with
    | zero =>
      apply Eval.precZero (by simp)
      rw [Nat.unpair_pair]
      exact hp a m hm
    | succ k ih =>
      obtain ⟨u, hu, hv⟩ := Part.mem_bind_iff.mp hm
      apply Eval.precSucc (k := k) (u := u) (by simp)
      · rw [Nat.unpair_pair]
        exact ih u hu
      · rw [Nat.unpair_pair]
        exact hq _ _ hv
  | rfind _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.search p, fun n m hm => ?_⟩
    have hz := Nat.rfind_spec hm
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq] at hz
    obtain ⟨_, hz, rfl⟩ := hz
    have hpos : ∀ i < m, ∃ u, Eval (some jump) 0 r [] p (Nat.pair n i) (u + 1) := by
      intro i hi
      have hmin := Nat.rfind_min hm hi
      simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_false_iff_not] at hmin
      obtain ⟨v, hv, hne⟩ := hmin
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact ⟨u, hp _ _ hv⟩
    choose! y hy using hpos
    exact .search (y := y) (hp _ _ hz) hy

private theorem strict {G : TypeTwo} {a r : Baire} (hg : computesTwo jump a G)
    (hr : TuringReducible a r) :
    sectionOne none G r ⊂ sectionOne (some jump) 0 r := by
  obtain ⟨p, hp⟩ := liftOracle (RecursiveIn.iff_nat.mp hr)
  obtain ⟨q, hq⟩ := hg
  have hG : computesTwo jump r G :=
    ⟨.subst₁ p q, fun x => .subst₁ (a := a) (fun i => hp i _ (Part.mem_some _)) (hq x)⟩
  refine ⟨?_, fun h => outside G r (h (inside hG))⟩
  obtain ⟨s, hs⟩ := hG
  rintro x ⟨t, ht⟩
  exact ⟨.subst₂ s t, fun n => .subst₂ hs (ht n)⟩

/-- 逐点配对给出两个图灵锥中的公共实数。 -/
private theorem common (a b : Baire) :
    ∃ r : Baire, TuringReducible a r ∧ TuringReducible b r := by
  let r : Baire := fun i => Nat.pair (a i) (b i)
  have hr : Nat.RecursiveIn {(r : ℕ →. ℕ)} (r : ℕ →. ℕ) := .oracle _ (by simp)
  refine ⟨r, RecursiveIn.iff_nat.mpr ?_, RecursiveIn.iff_nat.mpr ?_⟩
  · apply (Nat.RecursiveIn.left.comp hr).of_eq
    intro i
    simp only [PFun.coe_val, Part.bind_eq_bind, Part.bind_some, Part.coe_some, r, Nat.unpair_pair]
  · apply (Nat.RecursiveIn.right.comp hr).of_eq
    intro i
    simp only [PFun.coe_val, Part.bind_eq_bind, Part.bind_some, Part.coe_some, r, Nat.unpair_pair]

end OMA.S_mo_317262

theorem OMA.solution : type_of% @OMA.S_mo_317262.main := by
  classical
  refine ⟨jump, ?_, ?_, ?_⟩
  · intro H
    simp [jump]
  · intro H
    simp only [jump, Nat.unpair_pair]
    split <;> decide
  · intro G a hg
    refine ⟨fun r hr => strict hg hr, ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨r, ha, hbr⟩ := common a b
    exact (strict hg ha).ne (hb r hbr)
