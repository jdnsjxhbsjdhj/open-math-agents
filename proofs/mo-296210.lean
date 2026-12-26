import OMAStatements.S_mo_296210
import Mathlib

open OMA.S_mo_296210

private lemma mem_words {G : Type*} (A : List G) (k : ℕ) (w : List G) :
    w ∈ words A k ↔ w.length ≤ k ∧ ∀ g ∈ w, g ∈ A := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words, ih]
    | cons a w =>
      simp only [words, List.mem_append, List.mem_flatMap, List.mem_map, List.cons.injEq,
        ih, List.length_cons, List.mem_cons,
        forall_eq_or_imp]
      grind

private lemma word_count {G : Type*} (A : List G) (k : ℕ) :
    (words A k).length = (A.length+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have repeated (l : List G) :
        (l.flatMap (fun a => (words A k).map (List.cons a))).length =
          l.length * (words A k).length := by
      induction l with
      | nil => simp
      | cons a l hl => simp [hl, Nat.add_mul]; omega
    simp only [words, List.length_append, repeated, ih, pow_succ]
    ring

private lemma joined {G X : Type*} [Group G] [MulAction G X] {A : List G} {a b : ℕ}
    {x y z : X} {u v : List G} (hl : (z,u) ∈ leftTable A y a)
    (hr : (z,v) ∈ rightTable A x b) :
    u++v ∈ words A (a+b) ∧ (u++v).prod • x = y := by
  obtain ⟨u',hu,eqU⟩ := List.mem_map.mp hl
  obtain ⟨v',hv,eqV⟩ := List.mem_map.mp hr
  have heU : u'=u := congrArg Prod.snd eqU
  have heV : v'=v := congrArg Prod.snd eqV
  subst u'; subst v'
  have left : u.prod⁻¹ • y = z := congrArg Prod.fst eqU
  have right : v.prod • x = z := congrArg Prod.fst eqV
  obtain ⟨su, gu⟩ := (mem_words A a u).mp hu
  obtain ⟨sv, gv⟩ := (mem_words A b v).mp hv
  constructor
  · apply (mem_words _ _ _).mpr
    exact ⟨by simpa using Nat.add_le_add su sv, fun g hg => (List.mem_append.mp hg).elim (gu g) (gv g)⟩
  · rw [List.prod_append, mul_smul, right, ← left, smul_inv_smul]

private lemma tables {G X : Type*} [Group G] [MulAction G X] (A : List G) (a b : ℕ) (x y : X) :
    (∃ w ∈ words A (a+b), w.prod • x = y) ↔
      ∃ z : X, ∃ u v : List G, (z,u) ∈ leftTable A y a ∧ (z,v) ∈ rightTable A x b := by
  constructor
  · rintro ⟨w,hw,target⟩
    obtain ⟨size,letters⟩ := (mem_words _ _ _).mp hw
    let u := w.take a
    let v := w.drop a
    have hu : u ∈ words A a := (mem_words _ _ _).mpr
      ⟨by simp [u], fun g hg => letters g (List.mem_of_mem_take hg)⟩
    have hv : v ∈ words A b := (mem_words _ _ _).mpr
      ⟨by simp [v]; omega, fun g hg => letters g (List.mem_of_mem_drop hg)⟩
    have split : u++v=w := List.take_append_drop a w
    rw [← split, List.prod_append, mul_smul] at target
    have meet : u.prod⁻¹ • y=v.prod • x := by rw [←target,inv_smul_smul]
    exact ⟨_,u,v,List.mem_map.mpr ⟨u,hu,Prod.ext meet rfl⟩,
      List.mem_map.mpr ⟨v,hv,rfl⟩⟩
  · rintro ⟨z,u,v,hl,hr⟩
    exact ⟨u++v,joined hl hr⟩

private lemma adjacent_val {n : ℕ} (i : Fin n) (a : Fin (n+1)) :
    ((adjacent i a).val : ℤ) =
      if a.val=i.val then (i.val:ℤ)+1 else if a.val=i.val+1 then (i.val:ℤ) else a.val := by
  unfold adjacent
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all

private lemma one_step {n : ℕ} (i : Fin n) (a b : Fin (n+1)) (hab : a ≠ b) :
    score (adjacent i a) (adjacent i b) ≤ score a b+1 := by
  have ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have cmp : adjacent i b < adjacent i a ↔
      ((adjacent i b).val : ℤ) < ((adjacent i a).val : ℤ) := by
    exact_mod_cast (Iff.rfl : adjacent i b < adjacent i a ↔ (adjacent i b).val < (adjacent i a).val)
  simp only [score, cmp, adjacent_val, Fin.lt_def]
  split_ifs <;> omega

private lemma along {n : ℕ} (w : List (Fin n)) (a b : Fin (n+1)) (hab : a≠b) :
    score ((w.map adjacent).prod a) ((w.map adjacent).prod b) - score a b ≤ (w.length:ℤ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    let p := (w.map adjacent).prod
    have step := one_step i (p a) (p b) (p.injective.ne hab)
    change score (adjacent i (p a)) (adjacent i (p b)) - score a b ≤ ((i::w).length:ℤ)
    change score (p a) (p b) - score a b ≤ (w.length:ℤ) at ih
    simp only [List.length_cons, Nat.cast_succ]
    omega

private def sweep := List.finRange 59
private def witness := sweep ++ sweep.dropLast.reverse

set_option maxRecDepth 20000 in
private lemma sweep_eq_rotation : (sweep.map adjacent).prod = finRotate 60 := by
  ext i
  revert i
  decide +kernel

set_option maxRecDepth 20000 in
private lemma reversal : (witness.map adjacent).prod = Equiv.swap (0 : Fin 60) 59 := by
  ext i
  revert i
  decide +kernel

private lemma generates : Subgroup.closure (Set.range (adjacent (n:=59))) = ⊤ := by
  let H := Subgroup.closure (Set.range (adjacent (n:=59)))
  have mem (i : Fin 59) : adjacent i ∈ H := Subgroup.subset_closure ⟨i,rfl⟩
  have cycle : finRotate 60 ∈ H := by
    rw [← sweep_eq_rotation]
    apply list_prod_mem
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact mem i
  have swap : Equiv.swap (0 : Fin 60) (finRotate 60 0) ∈ H := by
    change adjacent (0 : Fin 59) ∈ H
    exact mem _
  have full := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide : 2≤60))
    (support_finRotate_of_le (by decide : 2≤60)) (0 : Fin 60)
  apply top_unique
  rw [←full,Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | hg
  · exact cycle
  · exact (Set.mem_singleton_iff.mp hg) ▸ swap

theorem OMA.solution : type_of% @OMA.S_mo_296210.main := by
  refine ⟨mem_words,?_,along,generates,?_,?_⟩
  · intro G X _ _ A a b x y
    exact ⟨by simp [leftTable,word_count],by simp [rightTable,word_count],
      tables A a b x y,fun _ _ _ => joined⟩
  · exact ⟨witness,by decide +kernel,reversal⟩
  · rintro k ⟨w,rfl,h⟩
    have step := along w (0:Fin 60) 59 (by decide)
    rw [h] at step
    norm_num [score,Equiv.swap_apply_def] at step
    omega
