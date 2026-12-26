import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0xa211144400c8288a200097d1445000c825f97c0009c2aa5b222a723002e1b996ac88009a26d3aa96003209b66d003209a26800296a5294002e6b86d3118496472100320b4ed300320b86e100320b9ae6,
  0x9d7209de8a304c100288c8289a24009d7209da76003209d6750032579de70025f79de7002e6b86d309c2a57b25000270a82ca5b22c8c0300914444681a45444da329b24002e168da30025f44d130025f,
  0x97ee1b4d0e64cabca0003040ac9c00a0a689b4cc33000c8282a08009a24190400b4ee164992002d3b86e664591000c102c0e0026897e6d02c0e3080b000c104326000c103a8a000c102e7700276a2688,
  0x25000a08fc3f0009a28e746f20028e7c5f1002e1682fd679a100320bc9a00028e9a2fdb85a0461a1299180002f0d4fe5e400a3a88bf6f83fd7a3f97929cfe00320be2f800320bf6fd00320a3a8e00268,
  0x79c00c98cd3f0009de8a334cd002689b4cd33400c900300914445e7920681a454094269de8ac980e44d9164a4133327ca0124a8590a579461a17c6f2188650d81355134950320849f3f20480c2e25253,
  0xc90097c6404c02612c4812a006519147eec14f2943c05ca80097e6d43d0f0025f9a0c3ca4003040cbb0009b51f47c00b4ee69819465000c82ec9800097e40900003040f7c40079c09984090025fc8260,
  0x681785e000bf6248900097e684350d000c1318c6002759a25f9b40bc85300440d03e00314c211c15434c600405358c6002d36699a002d366d9b003258672b002d386619002d3be19866000a4f21250fc,
  0x5d000be17c5f000c8598038c612c48190688ae00cb5312f72d002e6681a7cb400c86930972396c26660a925d9b1a0691519a319914372802727165cb686242a8650bd780b8cd920072924c95014cb000,
  0xa299a44d91ca0cc4a85904979bc8139508624c8f51c6e0029309b2d0272196ccd920072906e1b800a4c260972166009c9e46335cb12a00668476450dca0582a86e5f1785d0350ba54930141b800b9974,
  0x6625bcb409c9d47918cd12a488019a290476450dca0581665e8902f1b800c9c0900c02452481a677a28cc4a8125e65e2189323d4751c00c8598a4c2509b2396f2ccb409c9c6e00c02452481a06915277,
  0x51c00b85c36a400981a967c00ca19f3345e1f54733400b85a067d9f0006915062335471f5cb002608f547002e18dccd00321a4d98cac251b8270aa96c8803009141a19a44ca61b800a4f21cac6e09825,
  0x334009b4d635800a20dd3740097ed3aa2a4002d3b86e66dea3003208dea796c003063d930008f6a5a9a3d00237c82a48f4008de606c5b100320a8e370008b1f5a970c00681ac6b00051d9f22c7d261a9,
  0xa091d65c00b4e6065d9500321a4f24250fc9406e920af291cb3345843d472b0cd002d3b999551c00c8693c90943f250920a41b8af3344751c5d6b0982a9c36c64c1c47496ea3a9070aa727374d683418,
  0x11c55175ac1625e8fe0d235a970c9a108438a829334009b4f510c000c042534fe10c42001bc6c4791c474715a9269a9002e6981c571400b4ee6982f86f1bb6e4826f0006823e8340043d97015ac0026d,
  0x293c84949184ac90fc942482906e2bc0772ccd3d50d174471551010a5e1610f51da665cb110800b99a0699a6000437dc294400097e75440f500321a4f24250fc9406e920af2924672c4a01ccd64995,
  0x1220064428a744200321a4f24250fc9206e9184a108a4174cd17da111d960b4c68032710800250fcc914c7f42644a00658003041144800335102b4cd0025fa211244000b4ef8664cd002d3982f8658a4,
  0x97e6879196000260b54c47c00a4e403182631800c84471ba00c9eec44b2947cc61b80011c481299414d0f0040547d1f00293a50260a29aa769c1b800c8693a5324250fcca8420ac259029a53327a704b,
  0xbdc572e242b9c50028e7c9cb002fd895c50011f43592ca191165a11794c659990a42b0c9a96b1c30f9990028801401401c30025f9b4e26b000a09a0b9ad39b65f3c972588e22c5a9002d39821866400,
  0x178132924d160130000ec9f26a28290ad2a3180010b21a4e489406e6444843592ca05968467178a4160c60272747d99095c5935cb04c144f1df28e530b8344b12e0806e0028e77ddf002687b1cb00030,
  0x7800a21ca728009a1c872000685c5099cb00260881c50025f9d5e568400a3a45664009a0d23480097e683112e0025f4551500275485210028e9a282338ce00268a38cf33c0003a7743592ca059686f2,
  0x769c8000320ec3c4859929921002e1bf56d664009a28e3b1210025f9d5cf348009d6432fc00291941601e07c1533cce0041c45002484aa0119f4552e34859048bf08d9977d9b2b9cb0ec3a8b5c872834,
  0x282a392219c0019c5e290f565454078aa078002a80592d21685c5098aa000a465058654f5078bf34921027274e9c8050aa0153867dca72cb90942666d2a0a8bb8001e000c1035cb0025f7a1ca00275,
  0x4c47926517ec1e08401011104545404c0044df81619833421000255e42947c5956c36078675582e2a8a0244903d4b991cbf18832086128109e078009a0ee2fc009d4f82e4008464f2782181604248aa,
  0xa4f250982c0a84b1204a5441e0006ea2b2603b2704c4b1204a4d8130006e03b27c9b21a4d1f3194c094136519114c4743d47925fb2c45d6981300293c851f1b80ea2a7733012c9cfcc98420952a0a579,
  0x12c00a4e9404e980982509c2a0844a0029411444a6551a6ea2a76a1a7c2100293c841309c2a0b296c881e08413000211090d648a608400150532904200021450a766d9a25421000012a11366ca708400,
  0x4482100293a5013a6025110450984b0382154427922508000227aec44a4eca46729918169a31b8b7084009a1d31b8001884619c00a4e94a629909426a6e9da7827a81fd0a551a8862001e7026617ec0a,
  0xa60260944511021125510a467926517edf191e4f2802100293a5013a60251102611421125510a9790a44612eec44b2993ca64609d13a4e68dff2dc6700293a5013a6025110450984b038210a42a7f600,
  0x10a0818a4258a92dcaa81c3424c8f84093002fdb868e9a0ef0d97d5b4ec298aa0001311293a529809825114645604c07848545790a46e8bc3424c8f840a4002e15bc6e002829a26d4586700293a5013,
  0x3480207c1b2fcb94b0330d0393b2088189107c00a4e9404e980944427a1083c923b00097e75320d20025f328ca0001311293a529809825114211204b0381e8004619c645604c7edf194649545790a4a6,
  0xa4e94a6025110450984b07d12bb3291209d83890610822318124c8120400b86e6681bd24c009b65f9a0c224400a4e9404e98094210784409845121515e42912c0e802517ec467c467190661315824cca,
  0xa4e9404e98094441142612c1f44aecca4a62442107848545790a40e1984c2060629096208362488f27a07324182040097e88324c900293a5013a60251120f2149260492002fd5f482000131302119864,
  0xaa0a4a9eda8f4ec6c87a1ed833b8006823797c78b820eb7c70b7add3b000b62d729000b4f20b5092002e1b99a067062002e1682829b6fdbe28ea219e119226a847110621211d0151e1a1ad490a711c00,
  0xaa489409e08400b86e66741f00293a5013a6025110450984b038211201e07eec44b292988111da665c6213804118ee4ba506f0bc22c7d3bc1e002d3b85b83bc0024ad397f20306fd6823711045aa6d6,
  0x682e6a0a6d098250bdc709cfe4bc351043e3cd733c8b120400a225f9d4c70840012a93a5013a6025110450984b0381e08659124470780092250278470001311293a52980941e964450984b0381f54446,
  0x44c330a5c8388184c4e144bc1184945dd15449d0682981c81000c1a3a608dc4b02e509209e7cd2728cb26c0bc000c19a25f0942612c0c044c302c2f204fe0903531151010497cdf99409e20400a3a68,
  0x45c291185303dfd47836199f403c0003c104bc0f00293a5013a6025110450984b0384a802ec2441e919f37c7290112e090ce06c21062501d88923c81524a00840097cc19b68e9a025098451104b9440c,
  0x4f1de942011209e2f52469c64040001e87b570100025f3066d9a04b02c0f30c0c800461251703c003066d9a1f312c0b0100f120497f53c0a45fa88ea46aa0a780f00268306829b5f3014049184b02d51,
  0xbf68e982e6a4c2511045099510a829b544baa6a8a9e3db5ad8b68ec6c87a83a5c1ec0ba5299a6e5092200030114bc2f84c9e138517cd27041a52c81000268a3a88682e609a457442fa744614c1009c32,
  0x98457cc4a12c0e94200bb3290112e09021838a003c7d4f5441e80f00293a5013a6025110450984b07a467c40e12a00bb3297cc21838a00112e090ce06e99a6c0f82d401201003c0097ed3c80928dda0,
  0x4c4e078211104500282c81a08dd06624b411000c8275414210023798187078008dda0bf58804c008de60be1850440004c0f03c001101e03c461241003c009a26d45c100001311293a52980941e919f1,
  0xc13254a4290ac9e2f0009b5ed2780030481c0c8f002d3c83022040030492b587b0000fbbc761e8008de6085076000c112aee1980098320bb44a0000f078212d449003209d504120008de60618460000f,
  0x30c0003c109b0fc308c3310bc5087d4f6a33b0ee1d2b6adeb99aeb830800304eead4ee00268c82b43b800304ec9a8ec00268c82693b0008dee1ae8c40032097ebb30c00306bc3080003cfcb647b23ca4,
  0xa08fd280003f0294a42691cc3020b2280aa3d6309ac3422c7d3b1fe3bd3e2f88b000c1a268b404003f09e3cc290a8364a4f5098043e10000288400f800288404f50028e7c0f30002c30cc40002b09529,
  0x79e62280003f0bc308c42782991d00a3101324072b88b22c0022c270a82ca588b0000f0426c3f0c3278f30a4370d9290988b3e0a0a32fb0b9013d4c9504a32261022c00304aabe8f5002f8c82f92a800,
  0x2b82c064fda3101374de0208b0025fa20e43f400024bcc9e46308c3ac42b0b025066473ce8c404de374043e000a20de37800b4ef8594f30028e770c30026d758c2000c12f2b02f00097f20abcbc000c1,
  0xf04410150451908b30cdd3787393e0b3e2790a42b27845000c19da783e000b9a608e0de0023798231374009825830c0003c4612049138110405411464bf28d994661e88b024a0c9cf8918c230e64,
  0x598e52b5040003a0e4fa4000068282bf637a3b205dcfa2bc4e1458d424ae3e800982379d72061d052bcaf0026d75c9e000913301222c009b675750560026d90845000101485611410000457c5cb30845,
  0x2b481001e798081be288bf637a3b20616fca3661c0f04c1725c1b071c06f2a97a3fcaf13851635092b881001e72aa899840a026fba32faa2d4b2a800982e62a8c1be2d3a225fc95bb6e6fa1d2fb8b8e4,
  0x4b5050a0b541881002e16816c41800a09c941400246814100097e68a00c3002379827f2a80003c11bf0c3375009310496c81a92a9204008de60be2d3a225f616fca3725204701bcaa58d653903a598e5,
  0xdcbf20400a3a68bf6e13b56e5b4a630c0003c2904446120491381319025204aa54c350d03f30d062d48100268a08eb30c00b4e60be1632a80003c2a09481120469e8389f0fa9f4379f8aa30d0405012,
  0x3049e9bc9e0026dc826e2780003c1111848124691589e2448b0253715800114ee056b627829006472780003e6c04446120491a5f1449cb114564dcf822cee0549e00c01206b62040022cec0a4819acc3,
  0x9821d3780003c1104c6411848124699c4299ce4f274c3378eb604a63b4fa4107e0dee44146e25cc3002e68ed05000c1412e341000b8720b8904002fd88cfa002a324c793b400b9a3a3ac009d07330c00,
  0x440008defd854c30000f0041104c64118481246930cde3e83c0c9523ad100b83c002e1b99a05a5100000f416710a67393e474189d298eb9d0733ac00b4ee157d06002d3b86e6579050026d7b8fa002e6,
  0x440f8069150a42d0acde3ae6b0c8ec3e8d100c3b00268344d1000eb140eb001a0b9ae1545691402e548500000f1da7945400a39dd440009d5d90f00003c1111848124690043c1d8c34403b0ec00c81e3,
  0x255a33ac0003c8134497378008dd8e344008dd8f2040003c110ec4c154620ec0003c11118481244e04c640ec560ec004603c158009a28e4643c0000f044461204913813190699b2e5204562783b0f247,
  0x8def86311900237be2fd62d180000f1584e180de3acfa4410c00c01459170026846d16003204310c0000f440b342d100032042d0b0000f00cb5429102cd10002e169110003204290a00237640fa00097,
  0x5e24d8b02e2dcc07f0b70000fac5222f00e490008dd1b4751e484c1bf5a0b86cac5ad2c7255b2715b471b6fd4a1c522002fdc831a48400a3b20b411e001a0c831447400a0b20b211b00320a210842000,
  0x104400cc6e0400097ce739c00be2d3a225f594e42b4e4000250995112e490a979038cb8b0bd2f40097ccb32c0003c1f2689c4410c00c012a0b7c94f330041100332fcb7002d35a0c000025099510a979,
  0x3900639c400cd061200003c020850b18006430460000f0405c460131904c1581f1483b0000f118481241f0000f0403b18c5207c671311719118465081384d181242dcfa2a0972550c020062f725390e7,
  0xb4db74f473b0cbd000c118ebe29c009b720af46300046c944818ca729848003252dca739cfd10033418a7003253ccc01b8402dc00b4d671b80039cfd1244018c0097ce61240003c972541e204604290c,
  0x32cc908816328912989e29dbc9c6c0b08bd1f47e1cd42b0c9d39a4e2d822002d3b99ba3980030637c8260b9ad3b86689d65fa200b8f471a9ea8aa6aa50aab1ceac6e6ad1faae50c16054c71cc00b9ae1,
  0x9e8481ccb20a4b9398000bc303f8b20d4b200260b9a759b5703c1713c4b22c800682e1982e69d66d098270a9695c0f00b9713c4b21cc00b9a605c048001f1449fb1180003e7211848094262904b1ec0e,
  0x180e6378e43f8290b43e101a944000124e3380ad0c86e300953f80097e7538ce300268468e60000f08803004a80850b9ec60378fa2689c39b25390c010033380220025f9a0e0380000942612c46348f8,
  0x3c101704c07c521345bb64223f0e626c2509a463e84b119f309c08011f5ca4d20baec06d2c26c009a1e93e80003c5b1701f180de148e6440ab01117190eb68cfa2dc9b26c00a212545c00c945b17052,
  0x330c8aa24000225a90c88a002d3b9a60584890000f428e621c0321c009a11c21c0003cfa094262904b11910966261ec0e09c9c262286f02e2248722942574752417e1d400b861a44000b85a23e800,
  0xfc280b4e0418ab0fc00c94e445c3e0fd1c4946e0e09a8a03f002d398164494002ac9838e260e11c00325469100ad0645d170032522829241171b8ad39c493ec0546800a08fb3ec002ac98125782b517,
  0x27c000a02d3809d0000200ca908f253f4e7100331055008c0000c020942612c469640e324ca27ccb2760c08c2300320a090726c008dda0628750000f1341016c5cb644c07c521809b3e87521c3f0fc00,
  0x32404404c7a30c700288408c70026d9d65fa20c531d39060b7003253909f258972dcc02ac403f89f0009f41c280b50627c0027f25391170f8cb0e04b1180e4a5070026087ccb00325390ab275170f91c,
  0x25897100250984b11b237ccb731c04392470a423003253ccc010033105501000003c7526c4404454a349f0942612c46c8cb731c02391f30a40491c9f0000600a4610c1b0b8e439000a0a4439000038ca,
  0x27c00a0b20a0c9f00320a09e1104008de550ec0065191148230000f0405c0ec23ac6bf490bc29c7526c3f110f818115040009d65f9b4c50fc0003c1016c5c1343f1d49b110600468d15c5408ce627cfa,
  0xbd4421809f300111e91531ce4c66cf198f8bb0723990252042000c140ace40800a2320b3502000c139b1839800be320c5ce6002e168236390009a282740c7000c1302f43000068320bccc0000c127e84,
  0x735240000f46056190560010d648ab4880097e684390e002d3b85934780003c1010907460641945607c5246c0003eca1cad2488e49dcce41c003051eb44e4000c146ec91c80003c3b04c7526c4111285,
  0x3a4009b6823c8f20000f4790e2ac040a42a9c49e49eec354d31c8f80541b072cb9e9323592504801098d701acc3ecd70026d35cd70026da08d535400490cc027274ccd3071270026d9d4d334c0097e68,
  0xa20d835c0003e874380435ce9a189f3eeec9dcda018f10e0395654f0d0333d843004330026d3d8f6000f12242e3c4009b6753c4f100282368da00124330ce024194ccfb000f23a4283a400a0a689b4e9,
  0x304d7ba0d7002e6c82e735c0035c290aa7127927bb277354d33e01b0727a3593b38c20094265e5cc3600206c009d4f936000438e9a189f3eeec9dcd5369cb018f19e8f835cd805cd700275364d800275,
  0x4407c00260be1753c400981763a4000a82938cbe0982e5e0da002753dcbe0027abc0f81983f350d93680922c171c07c4ece92f87c00237981b03a400b9a60710da002d3b9a606e4d90026d9d4d435000,
  0x2e1682fd6fcf700237682fd6c8f6000c13c6ff3c400bf720bf8f1000c13a6903a400a3b20a3ce90028e40cda002e6681722f8002244809848000290aa71ba89e35c7c38cbe36825099793a4f125834,
  0x11052002fd682e118053678330000f4391ebc67ba1ef715a92c04600cc1b2c0081f0483c5962409d4694e0e41b00048094262fa86bd82e0e49f301593ec3e9dcdaa47003a4f13d8f10014a3d8f71c4f6,
  0x9b4f416c0009828414520000f040610446c07c6504c1e084441ac5519c5772327448b708c0003c1008c5c16c520441f15c55435924790e2ac100000f040231711b16eeb9c8524790e4885706c7526c33,
  0xa8cb9687c400a10a25292424072ec3387c002e186c7c0000f040610446c07c6504c1e084441ac52927274485c038c41700003c0e040610446c07c651546715c21bb112246414d0180a0c916c0217000,
  0x19413078211106b1546715c233e1151702991cc44482892423002687a8c40000f040610446c07c551946715d22010ab08cf81f1151f00003c0408c10184111b01f19413078211106b1546715c6d17029,
  0x1946715d2204c1e084441ac6d0a42a91ccb311009e8289f25c296522e25a1de7d37477002757bccb0000f040610446c07c651546715c2107852120be0e1743ac962a44010c2e2a40003c10184111b01f,
  0x40610446c07c651546715d22052b1afd152f0a73e03f0500003c7c08c082c010184111b01f19413078211106b1546715e722a4299c47791c9e3e1120fcd44e8140500003c7c08cb0040610446c07c55,
  0x2845c9242944a4f08c0003c1410410184111b01f1546d1f0289746504c1e084441ac6715c2329651bb1122a42300268748a9002e18707c0000f0406c1841f1b41119476104770e44100237858770000f,
  0x2a8290d5540500003c14104101846c07c6d04455478231707c19413078211106b094262c95528400c94731f00003d000f45c0000f05041040610446c07c6504c1e084441ac5519c571b65d1f02808c04,
  0x788a1002687ac410000f040610446c07c6504c1e084441ac761f023094262c95508c0003c10184760446c07c651546715c892a8290d55408c0003c10184111b01f1945519c571b4144784108c5c28489,
  0x8430fc0003c101b06107c6d044550510e99423170a1990a0b64a41ec6519eeb9ca71ba89e35c3f246a3364151f93f0540003c140406c1841f1b4111550e08c5c9286519c57244c772c1c2dc1c00320,
  0x43a6508c5c286642801c0540e0944109e8d0843f3250105a8c0bc1805400bf6f8a3a885e8ff2bc180000f08c101b06107c6d044550510e170410c8a10a06504c1e084441aeec80817058184ac1600007,
  0xa43012424074057201400288a38dc0c000b4ee65881c0025fa20e50600097ce80580003c140406c1841f1b4111550e08c5c284410a06504c1e084441ac150c02e55c150000f0406c1841f1b41115414,
  0x11013180111a0541ac151022926416001a06ac150000fa5442a5e9805000040140400003c6c184110782107e8d154651b46704c4415c6b0510e08c5c1064a284270c8150581800cb4a30fc1001c404af,
  0x74003051dc541d0000f0441f194160000f1d49b05089414326b01c2d0140000f04014c947526c4404c60044681506b0a4162be487d8183f67701435904e75503205000a09230600003c10053251d49b,
  0xc3c24002e1681c008c003041fc241f002e1c830807c0003c10225051488a0e0326b031b1c5db1856078605344d12c46038d24a5c30f81e000c107ac5078009d720b101e0000f416f73001dc5852bd88a,
  0xc81ca5507a5d1830c56a60540e94e0700003c140748941432071acc2f13058520788ac28380e41f0841c0000f148933dc832102325cb45d0212645e1771283d7f0906f6f021000c1093100900098320,
  0xc945e460641955b0783607c90084070190b08c00042487d9fa3f001084003810607c212ac1f002d3b85600840097e683841f00320a3909078009c2ca41c9e1c856332b63b81d0000f050161745e22505,
  0x338933dc1a212540680003f250840643040a28fc22c01350e33e27a08400041fd801121000003c1008c140585d0701dc94905344d0a029179084290b190033f1fd801120e0000400f070140585d07429,
  0x1050cb000629e483327707c00b99a810400b85a0bf56b0e00003d19420ab0840003c100501614c23b966c0705d07429c945e9eef7a1c900a26bb914d3b1041304d0e021191195691a0d686bd89f300cc,
  0x3e8de07c0003c10070140585d07429c945e14c1a381060846407d0a014013f1fd7c51272cd60680003c100501614c231741c077250a45e068e0418211914c13465a1c1f0d838a189fb04ab344de264ac,
  0x441f0000f1d49b1101c000161781a00010050161785d0701dc9429068561808707c21274e3124e03f9170c8ad5346e1351c0500004325010ab495061b8320a0ad535f913421000140585d068561805e,
  0x6c00040140585d159070981b31829920be2b43e5f01b0000f05016159070942608c4d6450d9caeb1901b06c000422b12c462b40e73023000251cc310f54f0840003c1a04c1c1641f1881a0000f14c54,
  0x98e6405400a09db0f0009dcba2ed350e00003c10052b347881464680f1161806b0582309426acb23558bc0b80e102480a43f0c40003c761dc5c08c00070161741b3e8de08400050161745641c212601b,
  0xb644d08821000260a42a7dd780b8210000f0411841c250981b2b4206604d08000be1ae0800003c10461111344b1180e3281b0000f04014084312601b04c750cc6b044151a0af48a650e03c78020324a0,
  0x100891341c4d0942689831000100541f070161741426020190210891341c4d0942612c46038ca08400a3928088000400f0541f070140585d2602019055018ad0790709426085742f8950b99b54843,
  0x50250a42a7e1790d00005026094385d0290d5f80c40003d18078650840003c140541f0701617421464d137855190990c40607907094260e2275d0360a4da0d015002fd682e10b8345ac34002f85ec38,
  0x30425292d6030270a8733a96abc0a6bb9bc0300030660b9ad302e50801fd03029546c0b08bd1f4716e6c30300003c14098250585d20519344de1906589d0c2d0312c4340d4f20e4310026d9d4f00d400,
  0x3c1066ad91344b1180e02f293e2ec9ea001f00c0027597e6d304c50340b030260b7254a40b0006330675b9ae1b4e6d97cc5034c8af80b03325719290a42b578326a4e20f9c30300024a6d9a2e6b844a,
  0x140585d0300d030000400f03507460221900d000100942606c64089131344b1180e3280d00006085070300c0000f040140982501816176f19ec15180312b40c19020660b01364912c46bb32903000,
  0x4c7526c1c0cc6b044181a002054421ead708c661ecab6f002000fc09426c8c5b100290540003c10052b30540c04c7526c1c0cc6b04468656d92907b6f0661e82509ab2c8d562f02e03a481003f0a40c,
  0x4041505400042480c02a392d205400041110444d04400a2126044000400f17404018211810709426045192b5981304d431f3004060000f0402119065430013f1f39184d025f14c0110000f0400c01014,
  0x8160185d0102509811460560846507c152cc81378b589c180bc3a36004002fd8881800237bf58d0540003c1009825176f19ec600446405514b644d12df902c733e27a0440003c11a35c30068c3f05b,
  0x90b42014acc131d41c1ac1f1a10e0102509b23ac9562f02e03a481003f0a4040000f068020701f438331d8a1170040000f050020580441f11b5d180907bc640639802002d3982f86ec060000f0500c,
  0x94040585d0680242eb3ac8bc0380b1582107c074280d920030142a16c030000f04014aceb22f00eb6426094040585dbc67b068024206442c601350a1180b00cf87ce7a0147cca600bb00b0000f0401a,
  0x95807000109325ba900eaa6091d071a8c040000203c581691800c0003c14068024200405803c46d7c64241ece6018020000f040040585d068024206442c1409403250fc918097c53000c0003c1005026,
  0x4c0e16319b3c1d39902031411d007002e695c0c0000f0ec04024a0c9e6301c701bc0c518d7036e9c380b01c003040dc340d002e6c830c0340003c3b010a098c9e29e70afc0b03000b4ee685c0b002d3,
  0x5180058883bc06270f55f2fb04400be2608dc7f1f9af058008defd8c8140000f0080709825139181604f0a827140110000f0084e460581444f9de8ac988b4dc0d0000f0083b01c4fac704138bc23d18,
  0x30a0a11c0d000020400f01c11c944e46069bf05107815942481d0a32b814600f3222fb060f5044008de60be1af060000081003c07139181a6fc1441e05665b6426292641eca003811942481d0a3214ae,
  0x43c1c0001a07c1b00003035910680001c2a09c2c060180000303722a5815060006519114d0f51ca8054000440f1785f04c1400003035940440003c0201c1013c4e460131606403411030290a9fd7c5cb,
  0x5816002e66823908c0001c100302a940200898108800034070400c0aa489419107c1e1bc471e02224ca305982088009b52008800b9a3c084003b48008000b4ee68d41e0001b0340351c1d0001b03403,
  0x25895269b66d48e0b40030521c6c2c00292c7691c782b0000d0402c0accf2b8178642d94c2e05c00682210b4000ac2c33c170b000a38df0b000a228e36c2b0000d040092d93109c00b86e66f82400071,
  0x1e016090152542705ce90ae91010700b32751a6b064ec0b54528804002683402d002e1bf56e0b00003c07a48e9c7e910ac820b02d0bc8d0ac00b86fd7082f001a0be2fdb86376c9b31e079231c16d1c2,
  0x9b5d806400b6ed905c0097e6d73816000100359833413002378cc0c0000301c1a03c100440d030040a855921186605f334040001003c0d01d946441e0326c07c290a9479424808182084221741308e92,
  0x2b89c864262917c1eefb3d40606488014008def8bf5b3064008de34048000080f00c1c01c0d04004940749d2739c49e05b270a46a064123541a01464079f747c2e4b0050025f7981e0026da09d506800,
  0x214865f80c04c6a0140b14816270b105cf20b802002e68781700003034070481d02c25148485d2f025c666c4160001103ef1048000080303c10034071aafc012501d2749ce489c49e05adc05c0528c12,
  0x9dc020000ec9c16000020380e0001103e7b04400030070a4130000b00c450300000a8a02c000101c004010000401c100349401400008fc0100005018008020001006c0f0080d01c1c074030125092074,
  0x3c07010289eaf00c8f81994d34cd4990082c66642038026fcbec063d4020000999c09001e79840a024701be0302400030010141300d992fc3701000010030341500c00038a005c000080b22c0200002,
  0x3010010c8010000200413380010000204c0138c04000020601b0400d534030000201c25008000140104c0c060022e4e35e402000110481006c180580202c170701d0341400c0e]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1.refute 10 10 1023 63 757 53 0x4000018d400000015000000054000000b5000000054000000a50000018d4000000a5400000295000000b54000002d5000000b5400000295000c97b7400000054000000150000002d4000000a5000001ad4000c92350000002d40000000000c92c8950001df7dc00000295000000a74000002d5000c8eb7400001ad5000000a5400001add9f1bdf00ffbe02000421bc2025906000000000200095ff008d0b8261918f0000000000001200000420020000af0000000000001fd0000000000000ffd0004a78b532008f008dbd607000090840002404000000073f07d74f11b83dff7fffff0880c000000e0057393ebf7ff000002800000000005cae60c0e00000041560606d6000480e61c0e0000044a0a000200000753879f3fd6fb69ffeffbbfd60002f23afd76ff001eeec00000000000ffff0000000000007bb00000000000ff000000000000fa093e76d75fffa25f7ff79ffd7f009c7bc70f95ff002d2bc70e95ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
