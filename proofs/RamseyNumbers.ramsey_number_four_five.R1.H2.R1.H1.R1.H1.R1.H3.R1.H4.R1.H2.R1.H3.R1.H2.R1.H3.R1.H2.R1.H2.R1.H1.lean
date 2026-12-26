import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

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
  0x2ddd76deb7800d8f61d90da36f65d9800d6659d9400d74db36c00d74da36800d76dd357640035ad74f8d8c00b774bd2c00b7734d8800d6b5d3df610035d01360002dd00b5f002dd0075e0035db76dd,
  0xd735bb842c0ae820ac00b782cb842c002dfd5adeb82de00310d5f59d27100035ad634ac4000b7f5615b1115800b775dc40560035bd70150585215a8214800b7f5605816002dfd581505400b7b56b7edf,
  0xb7c15d735605b5b5501906052b7ae02242ca08506bc1ba74851b5f7b780014838141f77dc0005815d6f5ca557a1b6e00035d05815d6f5c01406614890b2820e05057ede00052118547f02c002de05815,
  0x61311b569511854211f07edc8c4a8a0b85958ede003560541b071c8720000ac15d7016d6f5614ab1220630b1f0a0834111616bc5906eb25601ac4400b74160575cd6edf008f155186060191d2b1b8400,
  0x6554d2400b74160575cd6edfd58ba2f4b414ad8a54501ec895dc0255018066b16bc7406eb31504d880ab45647c4400b76dfd7415d702b15816d6c520040355018066d6ac4f1230741f2deb840601014,
  0xd0741002dfb74160575cd6ed7a981900954a9800b7edd05815d735b14b49d288cb5ea606402553490035d05b5b0180514ae15dd9314084b634a0035db76df05815d735b01805c44851b5f723993a2002,
  0xb5802b85540101955daf0681b086b2b704e16622a0cf0d1c0005815d735b15b410af10b76df1f08c14ad5a5446150847c1c8c4b4316f45d0b483610ca1f4600310d1b47d0800b7f56d0742d0400b775d,
  0x6c1c035976b817165afa0d2409e2269849b78002146d7df4a002df05815d735bb76ded24ba2d0522307cd18881842ca0850d1d0c0615400aa8136202acb98a747002ddd76df05b5bd5815d72822e8b4,
  0x7ec0005815d735b2e8bd2d052b5682224381434ad1a4b9346a2e5f88804d7e000274ab83b460002b15852118317c312c440005b5bd5adf0575c2e8b414aded26a61f346d1c890b2820e050d2a9d62b11,
  0x9fe29551863e0b9060203e65c565d63f4fd0035dd5adf05815d735bc402b15b410167f06eb3430188a2295509b393488db45c4b43d1c0005815d735bc4682140521604d7fe22210a591e22001fb7f058,
  0x575cd6edf06dfb162a800954062b01c48491e4d45f47003560541b071ae7ec00d5addb7f5dd6b5905815d735bb78ba2f4b41488c1d07cc46d5a09f8220610e050d19fb11e22d1edcaa01b070d8008f1,
  0x1c34a0035bb7c1505a4ba6c7005c19665b90974900347d1c00b775bd701505adfd5b5dd1c0501a7f5d81b162b30615400aa51c48491e4d3934700347d1c00d6c16d1edca74582108e7ff4700356b7416,
  0xd10a50be10c831fc7369c6b195895c00b6a0001565d9965021da400d042bbef44d1744002dfd590924636da000b7f5689e38427670035dd72dd2eb462f4b40140657c01d24842385d648d8008f189d86,
  0x7ac47d2b6892f491ac7000403889636040f888000ac15d72ddb7ed5199f011deb2108e175ff163671c368dab42d102fda76bc671ac731fc8210830a5da000d72dd5895c00b6b00310b7f5cb7768d2236,
  0xb5ab03c42163283046b0002dd0575c00aa5a600b4968371027c4400d716157d5c02eff000560af12bf701c02fd002fbbf6ffbf40005815d702bb775b3f6de2e8bd2d052c46d5a09f80e050d1b47199f0,
  0xc4b44d0b483610cb58770001505b5bb775c888781dcfdb7852b56821ec38141f7c0afd0beb0165ff23b11a6c0100d5c1dc00b7c1505c1965311002dfb776905eff006b0ac000d7015b7f5b05b1155018,
  0xc6b20c731f7dc00d735d140381495f5700538b6b8804d88800b7f560ad09246ba7dc0015b100aeddb7f12d12fdd0b02d22b93610c3590a9f0fd0035bd70150588722e9521c0015b10b76df14ade1dc31,
  0x3590a9edf700015d735b0af560588ab6038148fd0bc31c4695180801cdea7deb091eba1a10e70df70008a1cc80922b0002dd05b5b0aedfb6038148fd0bdf77a831c44502962200719a6c7c7b447da610,
  0x35db7c16d6f565827c01417a75af06ede002dd05815d735bb7f5d008f15518306404b5d862324700016d6f41c402bb76df0575c1dc8ab6038148fda5460140ba2f4b40c42fd19f7d0f45d0b4824600,
  0x3610cd1e85014174359881ebe06c4d222dcd1c000575cd042bc42ddd76df05b5bd5ad80e0523f450a574319b45d0b483610cb7801d1e8501417a759806f49002ddb7c16d6c523610c5ded61408ab6347,
  0x495546ec1a479be9208c3898b964f7d1c000575cd76df05b5bd582b7dc521dc8ab60505dc05a5460d24382007321cba2d2856601906dbba1e9d06854134887c62020d236fb4a002ddd76df0af5614909,
  0x35bb7c16d59f71dc8ab6038148fd2007321e47d1c17d2ad706125231bb6f81a91c0005b5ba22850cb4a002df0575c05b56d6f59d775a7dc7722a9518349b60500e0b4d1c801cc872f4525dcf8d2818,
  0x360f13ad8692347454a78aa599465b528770008e2308193f47002df05815d735bb775d0ae4700c771cc802298301154060017de9518349b60500e0872e8b414960b7805221621504d7c62020cef61ade,
  0x61af0841b0e2952206620eb17c5c71fc4d60d9a0441ea79f7000871ec890b1f80b000c4342d214a000160575cd6edfd775ab77592f4521dc8722873202d8a5450181f791c035518306019010f76bede,
  0xb60501480255019061af0e2957ddf81907f7aeb11b06400015d72ddd5b5bd775ad641606e9d3e80255021a54d860cf7044eb96e9e9202429dc293c7a7e000d5adf0575cb742b05b5bb60501480255019,
  0x5b5bb60501480255019061af06c38a54d82e8b4ac6b31e8611504dd1a208a4b97dc00d5adf0575cb775d05b5bb60501480255019061af06e951918601804a75842207fac464002df0575cb7416d6c2b,
  0x191f71d4701cab11822e8b4f048e9e19000b7eddd6f5d05b560575ca542c3c4772f464b60501480255019061af0841b360b4a74067dc7f1806f7162e068f0a7ad909059a11a3119f700356b7c15d72dd,
  0xa78217e000b7c160575cd6edd0ac0255019060f1360772f4b4148701c9f18ba2d134f02acb97ddaf1404486df80002148e9e7dc00b7edd05815d735b00954064183c4d81dcbd2d052b6295141af0842c,
  0x8b4b2195f1af07a375c18b07fb7800148351359a691141184483a47002dfb775d05815d735b0ac2c1900255019060f11dc5222066b5eb10047f181f86100404011619591b8837c4357b1eab483c079af,
  0xb775d05815d735b009540841b7e02c190183c4772e8b414a9f7de9e0182491eded27681bd84618101b9596e01e91c00b7c19062b17047ada0001d87f70749002df05815d735bb742bd7402550183622e,
  0x1b980374f4afb6c002dd008d83c0118badeda800b7c19062b17f07a7f000b7c160575cd6eddd59f80b002550183c4d81dcba2d05206e473c0118c62e2e6deacc541444d882470007f1bd84b7800b7f56,
  0xae471480255019061af144447e1fc0b0f11dcb4da87f14288190d82f76c8b8b22962c2e62a195f10d76daa68a0f11184e002776c0035d0acdd3d2bedb400b775d0ac7f00402362de1bc043ad868b067,
  0x196de8ba277bcae87449dbda546d1ca7a59003560712a68e9e46f6f002ddd675bd775a05815d735600954010f704259564c230cf8081d35681a96400b7402360b23ae2eb7b6e002df0575cb7416d6f56,
  0x5815d735bb740255019060527e060186b17e000b7c160575cd6edd7e02c1900255019060f1360772f4b414a476bc50110517f07fdab6c1eb6e8b2597e000b7c15d735bb742b058b91fc02550188aa59,
  0x964680e1eb96400b76df0575b0af5c059540668800452062b1b5454119f01a1eb5e8351d5adacc209640015b41c4b4391c00b7c150ac16d6f5cb75540641816c5d18afb7aeb10b85fa217a005fc002df,
  0x2ddb7c15d735dd6c160ae965502114819061af142880065921ed51518601804a29840807d6b6540d4a558eba0f36e002dd21c023c0119506f1f584db000b7c16d6c15d702bb54465501906052ac5f0,
  0xd6edd0af5d0575cd58163614a7e064008527f34591e593c4772e8b4db29655021064186bc50a20015f86eb5454118bddb86f952bc29435dbc3c58c050195a071a546f6786c68db5630002b84e002776f,
  0xb5446151fcd164796487db296085af142880057e1b963dba541bc7d6198401064002dfd6f5605821064182cb6ea281c081116b61b87d1b125a3db800d7415d735605805018dd56a1b0711b6976e002df,
  0x575c05b5bd742b55019a6c7f1818c8b8041bd867a86e89c000ac7a185f07b6271bdf8003410ad63d0c5ad145a00056c4b4458c00b7c2b05416d6eddd735d3614a00954064183c4772e8bd2d052191f8,
  0xaedf529630c42dd182f0095cc6401b55540662711dec84369c831a4531ca731f18627002dfb742bd74160575cd6d4a58c2f0b4020c55c006d5550197e29c89df01d98c010105a15915c1eda627002df,
  0xd6f5cb74772e8b4148d8008f1550195286458c310b42fb56825702c14001c674616a272960cc836fda7704531fa7061190000aedf7b369c731adc0000af5cd744715e03851683736f00016d6c15b775c,
  0x2d222005fbc46d50b064149685d96b014e201e20a704d49687dc4000af5dd5815d7203850dc44284dbc000575cb7711b54babff69c677089e10830a584000b740135b2038114c7e9c18627002df05815,
  0xb7cd642a7cdc400b775d05b5cd6f56056820e0523f42fc44502eb46b542c190772d21011c577ef6f246227e001dc4060100955d59068266c1a0a1d151362084000b74160575bd735da08500e0bad1b6f,
  0x58c370e035d094ab6218af0914309db586f8cc6e787308401ca19a301b2f5b72e83000d6c16d76dfb768a69406cbd6bcba10000160575cd6edf190ba14ad5a08383f42f8405a528914320cdc60c002dd,
  0x689a30a4264dadb19c6e91246220837c5ce0035605b5bd735dd6415d69540701b3e409540f8971d53f0c04d9ce4d800d6f5d5b56b01b72000560582bd5b5db7f5bb74642f4b414a0c118540c6fbc48fd,
  0x575cd775ad64290701ba201905d75a08523e404025365bd500984c3e2d6b125c75947010000575cd6c16a085414b7239e887391a695ce00015d7356d6edf0582b070aea0ad814a885d4170650d4a11a,
  0x60063d013b588718a2e8c47020d8601000b7f5bd5815d735dd6b58d64162b838a08540d434a217505c194351a551a59f5a206c1c0a404568f8b365c401023f1da76cce34eb6add2d01000b7c16d5b5b,
  0x2df0575cd6c2b05b56550195916b0f04980a1d69d0e3f000b775b00cae39cf4592120f0d3002dd05815d735bb7f5d830641dcba2f4b4148380d035b628288e18150ae274ab7380400cd939d545b56a,
  0xa78d3002df05815d735bd76dd0ac01588055809d34cb42f62300d54062d6b606221c063f0e94b43c4da002454a8bb451be477b5eaaf8683f000b775d018d53762e8c47020d864d8000af5d80a123752d,
  0x127723a0e94b6d666887071a346d1ca793600015d7077490fca582c4b40049524a78fc002dd0575cd6f5db7f560589d2f4b400403589540140606160b588734e233f0b287449dca863a0e9071a546d1c,
  0x35400b775d1582b758d5c53338bb13cc86fcc5ed3540073b15c59d60035ad671873800d74050195b56c000af5680a1244547002df05815d735bd5a82150460120c19077148d3a20172f4b42c8ae87623,
  0x7588718a2e1bc7d6f01a6f86e20eab8c6b9444d30002ba99f07ac6875800d042bd0c5bd15470035605b5bb76df0aed83f6d66686206c1c661470f19c56d6dcbb2f356002454acce2ed17321be47cc5ed,
  0x1946751d4a246034bd3f7228a0140664612000914da6d4bd2f0009424e664d800d775605b5b37511a28d500015d7016d6edf0af56a085411ad8010523f60c190772d09d34e8805c194d8d54312552947,
  0x34e82118bd1521b354772d28a6940539025861b6860000ac528603581e0591a180009c2ba35918000aedfb74160575cd6decae49daee031e83cb5d7706402552180002bd6816d6f5dd721b35618b6140,
  0x4a0a7a29a580c050957766c3c86000d72dfd6f560ac1505a0ca201905cd3a08462f45486cd5aec041dcba2d0527b21806d28af87a6d9b10946f672540f124662180035cb7f5b05b5d0560ca201955017,
  0x7ac6834c0005815b775d0af5cd6cd3a08462f45486cd50120c1907714abb8600100d620176d580681e9ec5f83c03d64860000575cb7f5b0582bd74d3a08462f45486cd5aec048306414a8805e181a2be,
  0xb7c19c6000b7c17c5800b76df3650db5f150002bafac400162582b6adc00d7405ad8000adf37ac68aac000aebb91c000ae058600005815d735b0ac04148fd830ba2f4b4a0846150d386cd584abb861f3,
  0x9c8cf282783076195d8c514cf0035995e570035a304c100359d62789e000d5e729c800055d775c00401029cf73003579ce730002b80f6d000761f74395126d1400d7015a5b430035bd701505954d0400,
  0x1a2c4c56ab21cba2d2d75df16c62b6d05625b00b01f456336033ca58ecfe1ac59406db4942aa78cf0035666a86071010002bafcfe00361d07638636ddcccf4e0fe4067833c00d5e743f80001e733f9d7,
  0x35606e78000d314004830641dcb414a1891c4daac87adf5e5dccfad9014e16c164e0036739d1254b69e8ec271bc7d6f0cf002df0627400287516730035606c1c6c1450002bae5380002b7b10100247,
  0x433740005a51c0051c5aa545a0035bd701505a95a540034c500120c190ba148cfd1854adf5e5ddd6ad96c3a40dd1674dcccf000871dcb44952da7a3b09c6f1f5bcdcc00adf5e5deb6a1e859e31666345,
  0x5ddd6d06b621c0b5b0074b69e09e7f9506f1f5bc33c0021c601fe2e6f06f9fc001504d8810f36d4786000d70159fd470035643d0f000d314004148fd830642e8b433d4752b74d145413746860cf002df,
  0x34c50010523f60c190772e8b4d0b648605aadf45d7a7449577d06b636c0b838e04b69e09e7fdd6a82212d0002b7cf750035c056d57580034c50010523f60c190772e8b433f42d905a862b7d175e9d125,
  0x3804d58b7300052dd77baac881706c8a2a88a44d2ff76df0000adebdec00b7403de80057d77d7b790035c57d5f000523f774d144ddd90dddf4ade000b74d9ddc00b7d0d434000ae07dd80033c467582c,
  0xefcded67587fde8e202e858db161eb7cce123ce69e7f526108fe38800b7f38ce00005597df000b7737cdc000aebcaf0004b4cf118d3140042eb4675a0c190b414a74d077a5deb602f7cdccef83a20,
  0x522d064830043f4d31412dde14a0b05a0100033c4634c500120c19052de52d7582c2eb463f4772d373d144ddda20af0e20b000cf6d675860cf06f2e47f3bce2d0584c6360d29af619f720cf28c4e2,
  0x6fad9d61fc8752963168ef3898422b60a758620ce20035b05a9da74000ae09830000aebd8040033cd34292d0035c0567b42800b74d634c00b7d0a33c00d6f5c05416a08770002b818640002b8042c,
  0x16a017587f21c9eadc4daf06f38a74d05bcde80b822d76f8882306b600e20035606a080002c4b54a58c5a27abc830a042b1657e011dc9d1934a6bf7a9e0e289859585843c8e20002b821840035c58561,
  0x8233d20e28dcd6116442899fd3bdf71e1f7000773c814612841677300077a748aa7cf2050fea1059cf400d7015a12840014a58c5a1e8888da2929dbc000041482c274641190a453161115fad92d52963,
  0x805d61fc8738b5fd06746be787dc4db7088b5dc48233d584110515ea1049388001dc5910a8457b60cf4009d10ac59af086788302c2811457eb64b54a58c5a805d61fc6021c772746427abc1bdbcb5dc4,
  0x6104dcf400059bb6ec000559966400da770c6473c71eac68000adea7a800b7f1ac6400b77197dc00010520b09d190464b54a58c44388470beff38800010520b09d1904642914c584457eb64b54a58c5a,
  0xd4b52002ddd47510035c5db730007a22229dc000148641182c4b54a58c5a805d618320c7c44c682f830a0cf4fe4071cc659949ad71e86c8a33d001d61fc601488a1cdbcb5f16c637c665bb9e12609d9a,
  0x733d00016689a200016695a50035b05ad865400010520b09e2746411844758774b54a58c5a804871807f38b5e7dce0cf44716442830a0898b9d5754dc2d7631fdd8353a137382351c5995d48e2002df,
  0x5296d5a96316b5304cf491a311b9861bc757c7510035d01b530035b5a96a0035b5b56d0035b05a88d480065462228872bb184351a529a56896316b3d4a02991a311b9be1bc757c7510002b7c5f100356,
  0x7c80035d0b000d742f4135c00b7d0b42c00b74d735c00bf754bee353f86ec0c3f78705c1b08c1f0400302c0f04c0c001920cd4601d505a5290dddf52d540015b12d50002b99521c8a18b51d4b7addce7,
  0xe00000aebadfc006548ad52fb1beec7c9e00fef2baef1df75fba372ba6eddfaeedf4000599cdf800b7ee9ba400b76e8ba000d05649d2edbb9a568f3ddf400b7eeebb800b76edbb400d6d64590000adf2,
  0x9d318e02db68c1446ed9388006546ebede11a33021f06c6341d7f72840e9cf58cb6f60c18006548a21efdd52fb1bb03787081a3811f5f20ff05c1b07c1800e02dbd4f605b58c3a7810033d821a57111c,
  0xd665b96c0014b75c22591eb800002b7c3080035ad74fac1c00d6c16a2b06000166b5ad00004148e20e0340d5951dc641509dd542d0defbd51638054a21c8ac110bdf633dfc6e0fde1794681f706deb41,
  0xb1c00d701554b830035c05550e0800d591044000d0718d4b5ee097a5e47f5e400d717a5e800d0718d4b5e6548a1bdf27c5ef1ea445f8ae3a2255903ce0800d717e5f8000adef7bc00d936136a5be0400,
  0xc1f534738021c8ae05791bac7e1186a806f821f2e144c5e400059a9e14003a4135ab8400353ad877d09630c741c61add4b5e6545ad905d1b46eb6d1007e268bec7e08840878303d645a83c04df26186f,
  0xfc591cb6fb0ca317800388992d618e1000d92a02d4b937511b70721c2c58b45eb1c00d591144400d74dd3740086a11276a000341c60e2d096316804149951dc540c4d58689d2b4ab844356b420c19a5,
  0x179140383880414ac71505e27a0f43cdb51c5e00179140383880414ac7e104d1534258c5a860ad2545ee002f16168864dc17800d74dc37000d71685a00075b4258c5ad90731786f1fe2edc1f27c62c,
  0xa1f186bed70875ea315e0455e0017914038d071838b4258c5ad900414854e11d6b1e0f2789d86095e1b808946028370b5f5e57f639776530786003599765d0034258c2f16168864dce180043cdb51ec7,
  0x9be6f00359d62ccb3000d6758b3ace00359d62cbb2c00d6d8360c00d68c2308009776530787003564390e0035b0595856000d067466914b731875a20224881255e0bd5cd78e0a715e0035c5715c00274,
  0x17b86a80992d4b93749b4460f89adca1ca12745957831e01af8942129e8c0455843ab0404d1a564a1b85e0038730b41c60881807fb5d838a81403cf21b98251a6495ecb324c152eceb326f344d100358,
  0x35b0595755c00d66586a8009e02051d46d8d4b975355e400d665c52c00055aa5180017846110e2b1c040d05283c9e1df4258c993749b4478489859578d100341c627438b4258c5ad9004149790e050,
  0x4e800d68c330c001dc5927ac775b41c6274d0963d92dc6695e2248845095e1f6357f5e3829c4cc00b1c77d9307ad9aae055fd795743b8796cc2305329296e4e93b4ce584c80005ab896000d6758b424a,
  0x83cd14c8dc440a0a12251642f1615cda75e7dce045133b2087c6a271780022488a7133000d117846110e2b1c040d05283c9d2849ed0718d92265e5324ce1825787308c39ad3a3053e9293200359d62d1,
  0x26ca08942fc455e45133b2087c6a275e4000559457800b1e2637110a1132002c783f64c82b77dc7775b4258c5ab5b451802fc7f1a11c59a8273374d1000e2d09631680414b41c605e0d046111d61dec7,
  0x149d61dc38142b7b1e0f278e0346744c8595e535d8d47de6780bf1157994450dd4cedc34400381f775b11579144cec821f1a89d94002c7d914b977874d49588135001321dc59b1e0f381f775b4258c5a,
  0x3494d53dd79d6c57214e228628c4d20001676979000d138b4258c311485ed7f7a5df6336f644cd00ad8465b102012250e2a083c9b29ca1276269de764ed3b00359d62cd4cc0017b7ad7ce2d096316804,
  0x34258c5ad90611e888c208a1fe318b0a953c00d936136b81d94c353800d6d754ec00344e2d09630c44617b7ad7f64010525deb6d8cdb5b133895024013b6575235706c5b1886b3d274ae469db5e4ce,
  0x9608a18a6490e6f20df13440090c8d9bc003a7188c4e8972a9df83c9900047025a7a5c002c8dd643236580033d721bd1ca43000156f5bd000872146d90e270014fa999475dda0008775c00a998c1fd94,
  0x4d561144df17800d717414400148043885ed7cd1150511dec74c8381637983e25d8c9e281350100017b7ad7ce2d096316b6401052344460c4d214195d48d5c621aa809d2ac354ec0a5b3063a54e76a27,
  0x318c60009f282213440015050b1c4dd9038010524ca0f89459270a017b4134421664d244e184d49930daa4e8cc4f4e217800d6758b3ce2000156b0d2003189d37c6bd461601f6c0d10035fde977d8c0b,
  0xe05234535d8f795d35fc63413440015050b1dd6137640e15f5cb5e37ed7886181849c267705d000d71725c800b1f64317877ecaf4d5350036497787318c13150e518c50001674d460035a314c50035a,
  0x35000d62715c800d627057c00d7015a0d3d001d657f795cb5ed7cecd0621c60acb5c61dc13a00015754e20035a300c00004d150500e004148c3d8d3ade5724f4ec38a21330ac6a8cc0005e15050b1c4d,
  0xde6b6d8d3525905dd6a8220cc0036414038010521504d75ac7178d1838992c54e33133e1f6537110300c1a10e2166784eab6560d4416d609c263485e000871807f8ad050035fd04214f4f04155f5c8d4,
  0x405350034258c5ad937bdd6ab1706c8a05c001d617b4258c5ad9050010523335fd0674c61af9e0d121c601fd052c8da43a303508a33000d6c16a48d4002b3dd488344007585ed096316b641403801052,
  0x4eb64011054d53500096438dad90380105221c601fd358c8d41648e8c0b22a6194d400aaf084e800d90500e004149d6b1ccc4ca0f89459270a0171054d4cc0010e36b4258c5ad90871807f8c8d42386e,
  0x174d7ab75f8f06a800b7416d6c15d72df5dc023c154a5818064216bd7400364d8cdbe1d7200135a54cc11b4258c5a0e0524e88a18887013648c0962c8a98ca191b8594055f000cc11b4258c5a0e052,
  0x4cf65884c03065838b3e9e338cf2dcce48db185e00359cfe5800358d02210021a894aa86000d7015a5dda0015f4d69533046d0963168381493a2286221c04d9230178508c86e404595c9aa89a192a9ac,
  0xca1ac0002bca5aa002fcbf95f0002bc01350002bc04cc00311b1c953690e259578935e166ff25400d096316b641403801052178cc1193a21d35a548a18a3057dac3711026cbe7686e861aaadb63cdcdb,
  0x14b42d91631685e0c42f758954177bc08cc4d55f9931c9c047c20691da2b17800bff697df199c000d096316b2ad91aac7dacc8218c8a219626400359c932396000d6325c9a210035db772786000d5adf,
  0x178500e0520b2732bcb188a0e7df19df15e455150000414905c20691da2b1a40014a76178380137b7a9051ce3e2c8a92ce199dc0021c7bc22760012d35e739d4000ae009cc00adb53dce71000500e004,
  0x715c50005e148a80e275c45d6010892223e8f49c280648c8af23a228835e88800d6c16a6e20001d617850012242c4a013576224888f4b10035dd71fbb7005019765d800892202c0b1000b12a0642a000,
  0x169d614a7601302c70cc4d55f1a5152a0b32823e8f47a1d0b12a0000aded2c400178389d5d61a4522a0b19db11141fb012168c8a388a3e5d9c7134a80008e2306b205c5af1c7475c70001671dc700016,
  0x834a428d05dd6ab2206cdc2317fc84a75c2ad91951ca400016709c20006c1b6327b400c832271c00d7b7a570b10005e0e2755285aca9d69df022a0cc4d55fc7daac81acc8a18962212a000178389d54a,
  0xcd923074608e78a6282fc320035bd7015058300ca820c0000e0b1c46d77586117a755285aca9aa6b2188865871f1f220505d84d7ee71a7404c71ed2909f2837629000178389d4507edd6010529cd15,
  0x270a03d2286007e0457b71c00d5adf0575cb7416d6c2ba200355018b5a827c04169c1a11ad8af46d1bac07d5c03c443b69af09147002df05815d735bb740355018230840c9ca700f38a22f46515002dd,
  0xa09f0106d87cebda21a700c1a55018b591551dc74540071c9c2ba3571c00b7edd05815d735b71c0355018006298e0f43b180564f0082356dd1371c00b7401365c73c0ae602293d1c7002dd004d98d631,
  0xa085948a2445400c42df0575cb742b05b5bd76468a4bf8a348d1030af5f07ac2d0ba824544105c195500200ed64a1b849027afe356cd9e6a4431f83b5de385d40537d7f00c000aeddd58160575cd6edf,
  0x4148a8f8b20d20c110000ac15d70a62fa4600e29aee361bcbb8e0b575ec00d046ae5ecb54421107f7d9138ac4db50ed3a8df5ec3400015d584411834455976e01b110000ac160575cd6c34118447b197,
  0x228847fc3400061178500105283376288af2da371a7701d0428fa1c2a8690005e0e00414b7b21d0522a3e2c8348303400059142717edd61783801052c46755285a2a047108b1b5c611e888a74a4dec87,
  0xc583400016745970035b059565580002f41c6285ddc149aa84d8608561150035a4fced0035a500bb000ee48a9f2a000df1afc58a4002dd36069000881e86116450010525285a0d06c1b5ed1a4be2fe31,
  0xde6d6b5c0e21c2a65284d80a8000440bc59142717edd6178380105222176a744d0d12d35c2c250931a77483b78de6d62bc871fc8a924a42a23e2eced4d9444c13198915a7c2108f4155997de8fbd290a,
  0x2a2717edd6d7f41c62d7ac47f45530228735d98382360a11150001670d760007f21c5e1400414a9f19ac48fb152b8a6416372c872191fd109300001105158a120845400292717edd608423d0556d7f7a,
  0x6a48a6500d05156a1024821c42a0007587fa757619a087c6841bf6060da9001d61fc6021f16c610ad075e02d94228736ed8b82360a11970035b62d8b0029f19a3eb11f1c54be20e3265000164500e052,
  0x7ee711102f0d0a89d341d7f7ade6d7a980b4553009c2a56284d8034001d61ff41de88a1cd8b6ef608228445400164500e052457792a0a8000500e0522a0a49c5fb7585e01345b584d21c601fd97a177a,
  0x1b232110001d19465c001fc8a6ed940013d0e1619d341d7c5e14a01aa124135151458437d300002b8091500341de80414ad7a98871fca8228736eca8002c48f9262a0004b7740b044001d61403814859,
  0xde745d2ab602c4dc5b110a955584a8405f21b06f6e8a8000ed2ec672a1ba50d31741cd3eca800016055cf2a0000d1d6178500e00414a74d075fde6b602d3d09c445285a2a0612213021d0565e30404b3,
  0x17804de745a16b60344d0529d229301694a4b4d9454933ba0e36400b7f56b742b4274a3660a8245236400405f21b06f609300035f02f793ec00758881e84414038148a49e03408423d05c27075fde88a,
  0xd13d14038148fb7588818444292781780421c7f364114c14a8ac5a2cd831cc6fad1f2134d90008a404b32cc0021c8a1ba3e8c8b32cc004b4690b130000a80d13d14038148fb66716758881e84429278,
  0x148d97587f18050290340135f4c34152905c6021168b3b5d3db10113c9833f8733ec00dd6d616930528d90004414038148a49e0347585e220a86653d366d6acd301354a3485a804f04558444ca8000a8,
  0x9622129000bfdf79c31cc6b7b134000d1d6178500e00414844292782a0d921c7f3ef79d16b6134b31694a4b7150b115940b21100018087b11f1c546f416372cca6a75156108327e322cc002a04417838,
  0xade744935ed07435d00b36400d7cf0d07439d318085af2cc001a774d144d0002c83064270440005e14038149d60d0440bf119d4b15285aca84d290612a2200d0000ac5d181eb2a0006ab1f6b320c8a18,
  0x14834118540c4441354a3ec5a0d0000d0311185e0e052110541404d0113a21cfb1fd052ca3e228734c345d7ceb60cfb00274479bb4c0000d031118381493a21c5e1105414004a548a8f8d93ec002cf45,
  0xdf7d1780018062a5450000341dc5411804148380d7550b437d51638054a21f7d35e370e0000d077118520b0440c6fd58f02528cf34ed20e0001483817834bf5633f7025282c33cd3b48340005e14038,
  0x14869b58346548a14087250d70d47715046013548de3e1bcb2795e0cc2f2bc45e7c4681d4621321f87417ddf5217800b7c174a1266e017000341dc5411852dca10bb73dbb9a3188000d4341dc5411852,
  0x2d2079b5343dc00d74160575cd6ed3a0841015500d4546902408e935481303d754f40005815d735b0ae820da072bcb48760a1044c151a4ad0234c400d775c7215301406644fb0010dddf52188000e374,
  0x575dd6ad816f12c4f14c5d0c36030b589325065500679f0fb1987f4fcf706c1c544f8731d53e52eb6c5b0035b0575cd5816d775a0ae7cb5ad822c8aa09533e805019504c686069d33ded31056b4f60a,
  0x6796c0891803a9e80e1b2452a8c0fa000160575cd6c2ba08af2d0a2926508ae0a1d4941521daa44c3e0003df57d670e3dc00d6b58c3cf7002dfd58d8c28d8002ddd770936000b76df738560ac16d6f56,
  0xd6c2b5501c06d5a02c02b6005b5a862288b1fc603e2070d84e125983e860000fa250bd2f2303e800d74160575cd6c2b5500b0161d2c8faafea9198fa0035db7415d735b0582b2c95402c020143c10d9c,
  0x4ef16c605bd040902b06005c8158000575c158d8d6cf7b74160aedf00682a2019180520c04a82afbc4b0b5bcb42f6bec333481e1dc343a2c8913599eaeb351d3368ee3578c6a00400d76ddd58160575c,
  0x8de3e1bcb27c9f1130681d61f87417ddf5205c00178341dc3118838dd0521a6d66548a250351506519c56d7b7a16f41c59ad0801fc1ab6d4d5b4c4661808b0035c644600003465467194770c4381534a,
  0x1dc310e05414856d7b7a16f41c59ad0801fc1a86d4c8b00016d6f5d5168a014065e0060005e0d0770c438dd0521a6d621cd70d4460108b8dc171bdef05c000e37414869b58346548a21c9435c7715004,
  0x1f375178000d4380d0771504665404148d725069dd2d621c8a1783118817dc80622e378fac43606f1e8687c83c84ce85fb43d791bd2b7ec601700038dd0521a6d621cd70d077118048ddef1bcd800034,
  0x6d8fb0035c0568e3e8000ae07814ae3e0000d0771504614b75e0075d7f7aaa13b028f7000341dc546545221c7b1b659dd75fdead64ef529d00ac588baa07536000055b122c0058c341dc31169951488a,
  0xc1a1b3d13f00017529630d0770c45a0d4d8178048f838296373dc6f7c4687c8b2414463e0bcd490cc584c3ee1d4993d00017529630d0770c45a0d4381493bd48ecc58fa3ecdf0242a8d6864910c00015,
  0x2c8a52f2373dc6f7c93d4fd0c8744c3dc0005d4a58c341dc31168350e05411852ddac41e87c1a10cd797e03d6adc8ec4300005d4a58c341dc31168350e054119950137ad0780c608722b516b63e080bc,
  0x8c0d71a774137719cd150f10c000170e0523f4341dc311193a1694a1a774b58f7000380d07711995010520d41752963168f7c21ef21c502287d8fa2b2c81700017529630d0770c45a0d4380105e3623e,
  0x3a3434fd400a92402686500000575c9f152491400035c63d3f000341dc54118524f40f3c3724f400deb419d35e0d07711995010525fb437b51b4a5a34f4003dc346548a1408705c38148fd1dc3115004,
  0x695a3cf551000382f0a52c817148fd0d0770c454118044ea4721cae8dec48746f7bc4950069dd04ddcb713a2730f2d946da568f3d54000140382c817148fd0d0770c454118044153dd4b16c6341d7f72,
  0x5484915b5ede85b58b41c5ab6d4dad1802007c66696b456c2315800540170e0523f45a52b741a771296730d077150311343c24d9519cbc11b725455284a1bb04b6548003a11bb6552000341dc5411852,
  0xd78f25f950000f721d0c0e0b2140048ac7d52817148fd168346548a158bc294770c446876c41a1011303c50213500000e0bc294b205c523f4341dc3115046655501686519d4a1a77413462dc61d9cc3c,
  0x5c523f4770c40418b7154c60b11381a056000341dc546546519dc8c1ab6d4c601800021c7f1ea5054c00430382c8f70d1952285021c17148fd1dc3115004d7c69d0505c60d9d4940540be1ba3254800,
  0xb7e06296030f177008f05529606019085af008000d077150462f0ae86c600010c0e0a53dc346548a1408705c523f4770c45411804d14565285a500be2ba32db46e0f10115800430f70d195228560e0b2,
  0x35446148602ba1a0640005f4258c5a0d077119951488a17b08060000d07715046654041483805cfd0c4f72290c2c95215a7449374d0505de8d9d0f525000bc58ae1800266d2805c000aedd05b5b0575c,
  0x6967815a3021c60c20560007b1b47917860000156d05e00017d09630d0770c45a119951485017708dd6441e85600341de83405f4258c770c752c585a119951485017708dd47a17c8b0e00005c341dc54,
  0xc6352deb8021c508c01900038d077a0d017d09631dc31d4819d900415a3018056000341dc4605c543561b26b4258c311685221c5cc2035360600031606417d096316b640d07715046654041489c468ac]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x15718f7003180d017d09631dc31d4b7a16846e005021c18013648c0562a505150d5148bc87f6e1274303cf0dc860000170d077150d51185286a1b2f0560001805f4258c341dc3116b641180406456,
  0x13648c0562a505d7a74150d5654604315103c495fa1f1b89a8c8600035b05a7d43000180520d077150173543584718d09630c752de85a11b801408706004d9230158a98ac7d4167446d123dd9a08060,
  0x90d400035b5bd3d0001906017d09630d0770c45ad904601052c6352d7b7ae008714230158aa2a5058ac7d181f27c5ef1a17e03d640f2258713d13060003180d017d09631dc31d4b7a16846e005021c18,
  0xcb8d800060d077a0d017d09631dc31d4838064181685435764118041493b3600a8c16d158e82a8a9d0d4e8ac254f77e5004c0f15189524064000d060d077a05f4258c770c53b02854c1818169f2aa47e,
  0x148199d8768c22b158a90640018341deb5f0e01805f4258c341dc31168543576411804148190d53a21e30158aaccca953b328ad3dcc47d12772360e8503434fd510292458a1137819002dfcbd40002dd,
  0xbe7505c00148040d0771185405f42d90d558c5a0c418183410e35fdeb520670821e30158aa2a54e4162b4f47d7bc35127723a3434fc25029515892437a11010001803806017d096316b640d07711804,
  0xe038000ba2d12f0d4c00e038000b82e66b0e000d68c40d40006017d505ad08308314add06933cd3dc45b0b8340002b8281900017d505a52b420c08f437771882e0b069dd28506000d505a52b420b431,
  0x16b420c20c52b74d493dc5b6016dcd004010006287452000041dc1805f5416b4206430830bd2e8b4528d7952522c8aa8776d1044600004194bb06017d505ad08190c20c2d3762f4ba5292f3b654948b2,
  0x4d001000043b41805f5416b4206430830bd2e8b49b776528d79cd2b4d8c818c2e1dc36dd0692acb9db668104527f8b25126332801d7b7a16c56c5b60182868200100016748600035b598560001805f54,
  0xd505ad08190c20c2d37652b741a4bd2e83b4bc35300ed72146a1e08d4dda0e000010731bc3821c652ec1805f5416b4206430830b4dd8bd2e94a35e730b8463b5369b5434ac0194e61510c9988b28766a,
  0xb8ed18c669cc3b4bf453083c454b2ac24f945f92e6619b1419a7614d038a8cf600400d6d8d0e0000101805f5416b420c20c52869dd2d621c34064b4dd8d719c010e1fa9cc360040001067194bb06017,
  0x134468a8c250a66994c0134002e446e1c46000b52e49b2ff7652e1cd9534118000adf50d0000adf4060000aec005c00d5001004000105a0c342528d705c180660c2d0ba2f469dd3760d2d621c0165695,
  0x16af4622f3bb6f0bb85b000166e45a0000101138c08cc4d6fd57c300b295654871fc17060bd1a04d920b24c11513f45d7ceb60c4d000010108706295220172f4ba2d07f6546f1ce388ec342aca913e51,
  0xc0afd0bc30aac2cd7f419d318ace78cf4206bdc018c3c3b0344546a3c238b651b19400d6f5c0541656463000010c23616f5f1a741182f49d2edbceb3bc33dbb9c016c00d6d81180000c2d6aa274dd353,
  0x6285b000014e302bf42f0c04ddd45b1b04d0000400538c0afd0bc4d0c375a54884eaab3313557c2c6545b1d065b5aa819a74d4c59d05880d1150286a49063b65203a23816c00aa2a7d4c660000400538,
  0x16442ac9a88206700004004347c86a2d80000538c0afd0c3751b2952213aaaccc4d55f0b2d69d374d077a5deb6d8e9d16f3dbb465bd0e6bcd33bc10040aee9c9db5e4ce19c008a6282d8bfdd8650035b,
  0x6544d0ec3d19c871fc17060b42f468222bcdd86f8da482b93045459515c27151813400004044e30233135bf55f0c02ca5595dd6ab4e8881b067d7c69d04659d318bd1afbce78bc1c1bb824bb4601d0b6,
  0xa56bcdd86a1aca705c18dc0ba1a088d1a311d0671fd3a104b82ee744951e169a8468670000101018a5488b5945b869dd4cbb000abd1a0d104b80022c4c145709c5460670000400538c0afd0bc300b295,
  0x6542f134a54544f164670ecbb21c7f05c182206c312b5b6d25d4d45a744d0033d821c531000007752206c2e0669d35fd04bb002b3514b8000010104d4e302bf4300b0a5455951644f288910bccc4d55f,
  0xc08cc4d6fd57c3019c911d0180c7112c620244000040419c17288a52ec918ec6b1c2313233da7753390f65a49100004acab5494c8000040048719c6f1ce3b2ec000adee19c00004044e302bf4300b295,
  0x2a6401ca9d312415152a9d1a1328000ae0432400006011a774b589100001a55954e302bf4300b04d9cca52891513c592ec911aa762263b11f751b07432753a773d516ac9d04d002a1a9f5f3240000404,
  0x5951544d0b9635289121c17a547fbede3108397a44f3283f0607a2206c2324716e9d8d6463a4e85160c3f0ca00001011951544d0b96352891a547f21efb78c4213cd7bf4393277fc17031ce35db4ab,
  0xd0583c60ed5d90245400b7ef640800b76f53b40000404135950b96352afb0e69513c55244871fde978c4205ccaadb535e35f1a4643383f060d8230ca00004004188306c918d800004595693a4ce00004,
  0xbbeeaba45abbaed62189d4d15000013284d654390b8ed58d4abee958810d8f2c42503340b4793de11d915000b22bd844080000404bee9521c7f7a43478c73232f719eea4577aba18bba4ed651023b400,
  0x244d7bee9512848454b60d0fe8ce342274d24f747a11a4ac3d8592fcf5296dcd207d29000156812f002dfd312b001fb9c69d46800006e8deb5f3284d654390b8ed58d4a35efba55151e888230747877f,
  0x4004ca2d84d6542e58d4a35e33d374b4ac393b634253740d295226fb7a07b324b44c33d4bda114d2adda4d9193400004a54891ee9d6ddc20281d18da107d30000040074b3284d654390b8ed58d4a,
  0x2dfb8d40002ddb893400004004ca0d2952244d6542ebede81ed29deb5f0e4ed58d4a2d9f28d1024d0400f536a76b6029734a400004048d3749e33d56d895fc075c360b6e8d1f829905ab4a90d06536,
  0xe8c9dff05d37034ae34dd0942c9309e33d4bd5b684535fc294a93418e4d5000991805b101b000056dc05003560575cd76dd0581b0715aa64051b189a3db50340e35885b668d0a52a9064d1f91b6fc05,
  0x4004ca135950e42e3b5635289135efdd7f7a06d150e8c9dff051d071c0e2064a34c590dadb742d1b58ea781c29d06c0001001d2f5f3284d654390b8ed58d4a244d7b92fdbee950d0fe1ec897a129,
  0x9d163528d7bee95d4cd69207620460786dbbb6efcf6eed24d600353ad8741c62064f77d1cd6000040041bd07183284d654390b8ed58d4a35efd3277fc14741c70388234d7b771a4b45f63aad8705fc1c,
  0x6f41c60ca135950e42e3b56352a208f3771d800070ca135950e42e3b563528910e81bd07189d0692510235a9d9e33d1d8741c5c91c400d067458d4a35efba56481d881181e1702edbbeee1d800d0718,
  0xb124f0cc40784c91f8b48e87100004004ca135950e42e3b56352891bee950703a1c489220177a4762d083af01c0001bd06743284d654390b8edbee951c4761e88c1d060786edbbeee709c0cf47100001,
  0x1400004042d163528941a434a54891ecedbede592c481d9693a58920c1312000d6d8720c0001353d817f6256701c76000040041c328fe2c84d6542e58d4a25034a5489bede81ec1bd071835c3988377,
  0x1400010692d376ddd36a69c13d95b0928912000004041c46c135950bafbc7b1d070ca3f8b258d4a250690d2952247b06c393b49135cc91207e90405d4f600e0050000101034d06745a4053db195fdf7,
  0x56eee626ed04c00a69c1d4eee622ed04c00004041c41c328fe2c84d6542e58d4a1a434a5489bede81ec1bd07189d0393b4911b0050e8400f5f24687e128c490448067774da9a706b6d4d5b09173a3413,
  0x222392741932440788331152d06c00005951342e0e6fd58d4a35cca3b491070058d3032d83adff050140000404070ca0d2952247b06f419d04d654390b8ed58d4abec69015e1bbc130140004e78cf5c0,
  0x29592e551e81c000010100534ccf23c9035e95654910c055beefd06c69dd28fc083904c6c1aec48e89e2bc1732747224407a01b00004bede91ec8978413bbc1300001010910c2fb0148f35e958f07a,
  0x223700ee478d8711b08c7d9f91081c000041204d58a9d3812ab687100353390f66184d0035f3c58361b6012000010010169535c9023ccf34c1b21c172789d0706f19e361eac40bc3fbf4ed0ded2c081b,
  0xcf69dd4cf6aa876000040041b529630169521c5005c9e2741c1c47a6f2381bc1c00001011950b8180bc31c44b188071000040048705c05274a127a951fc5006d4a58d950b8300706f19c2f0620cdd87a,
  0x1d8a51d8000ae0b1d800010010701b529636542e0c37bc08cc4d55f80405a54171c49e2747a223701b2282fc76164341d0678d82f137762404eaa04d0000101375a54883c6e1b6b534aa9d24000010c8,
  0x141b529630c02e07201dec4d1ec6a1da382409e2886c327750bc05000011341c06d4a58d950b830dec6aa547bc08cc4d55f016388a09f24000004041341b529630c2959d81c804052749c0642f11cc9,
  0x358000077b3280013430c5805d282f0c42db59d69d47629087c70902a01b4507600004004172a000012da24000004a81d8000072a134007df194d14058ee4c6d4a06cd3070000053806c000100165695,
  0x4a4000c35fd2977c590202cfb3e86f4fc2a0268645400c5b1822d0200150d4b16498fb3b400010010d0e4001f7d7b16c641c0c0763902e0b7521d800014d61b4902a1254502c3900006cca21c902a114,
  0x830ab48926191a61052d001242fa0c894db4c00001274d077a09f63ad94a58dd60c66f23475561bdd83610ab65d48ef166aa4b400758310c295141fc1745fdef5fde82eb5b529d31622c5f000430f36d,
  0x50c000599e4d800010eed0dd60d0a32a8db4a4173beda48c182dd4a58c3017d2d2c91f83064498416992d0014a58c304b5afc582a499986c02e1321d4b400d8d4a58dd60c4460c0274b631491305cb87,
  0x4b5443e041545523e0005485518a1d548006bd0d0aa1d6c05954800dd02750d51003434a647db4680f97e1935e34cb42cd244e0f8a14360942a68cf8000b247d431284219144001a6c610d830550f936,
  0x2a8b7ad8344a4f81e8881877091e361091fa7c2918d2d1485516545dd24c8307f23de30b02e2dc00010b29307f1bea38e0ea4b400545522c91f50d1f000040d0a32a8db4a4173beda48c183b8b775b43,
  0x6bc59898b948e31ab88d822b54b40040b52d7b7a5e91f00004005d60c4870d0303b4be54059899152df415dd6ec60116bf43488f80000428caa36c182dc7c1d2362dc00010db05cefb69232e41828cee,
  0x5f80f051785acb71061c51000004042d1d60c4870d11f16515d7b7a5e943000ba0c115d0718a15af3c76c0874345400004047583121c180148a0d0171403083246190413e2352788f2823b1bc7d4091f,
  0x2d543000040048705c052292d492354b4000127449741b6b5fde8e05dd7e02d2d00004005d60c48705c05228304b4b42e9431be54af1440d84e364d90000150c6f2e8b4951d60c4302ccb221d15d7950,
  0xd7f7a5dc0bd0d7e4b60c50c2e165384c0e01d6da22d1422c0000405228879d34102f435f92d831442dd3089930000040048705c05228508d4d328231898b9510000040421c181411f188ed1d46f8c62e,
  0x300140706cca37887228902a0e44946411c438308b3650b0000400487060881e8170148a142463646f8e09e2d5388a42e188d9000011e9bc8d90b36400004040148a21c3405c3075831060d99d341,
  0x299318c280993555c49030b662078510000119f4d400990a4290006a9ac86221960a4c7cd7c867329000005354c000004cc330004b52d0012d9d2d6acb5f8216855f604b400d052fd7e08a9d57d812d,
  0xd094a245510004d0bc310b7112c4cac092d330571613057ca4c7144b5b5fd055c7df19669999e33d081ca18c120415155c49088b6700781600001167544002c7114b4ca9d34157b5fc65f75876b02f53,
  0xde95158c58598414d56fc596d5dc3d65b850b975000046a16f00208cf6b603958623605b4000070859800cf552545635507c1a07a0b91fd4875c582a6e15900001aad540000117c6154c000077554800,
  0x55c1104051124002c7114b4caacedc1e2742dab4d044909c0a4d4630a049000b1c46b3b7274adb53d055ed7c0ac659318df71e0265858855c0c1e000d7f41cf420700630881055d7600208cf6d69d341,
  0xd80516216101c4d00077758cac0b112c6fd3312d134584c0595495457c882931c12674513415784ed7f197dd611455709c26348490036003188144002c7114b477166d6d7d5c7df1966576125c113822,
  0x551521b4a8330c8164e41d0844b6d6729c03c424240c800274495be4b4000053a3480000601330000128929000b5a74d077a545631615959a08cf56d5d5771dc4f0b8491343dc582a66c780016f55c42,
  0x5c8db2be26134003300554563758770b8ca1b86d160492a152550d2220c8cf6084b6d69d125d0490de84dc590a01d89623531240054888d7cf1d04909d318da024acdaf0f52d0015158c2e328051b858,
  0x57800d7f41c62746bd0f898b4d9087142304e9440000400764d7f419d318515af0850f898b43c0b22ce1e414aedd770220dda7d3a000b42d626930ab4c000004040c0181c4310b532decb41baca4b400,
  0xd718e5840000430dd553d7f41c62746bc2151764220d18c55f0ecdd30b5ea769f821ed21411ac97ba907e51800260dd26d5831761308c3518c20002f0ec3d5cd5f0035fd07189d1af43e262d3644ea30,
  0x5180000430d7f41c62746bd0f89821d9087dd55351276518423c2d95100021e95215ff8a9611f9440000400430d7f41c62746bd0f898a22d2173b0af137645137554d3a57946a54857fe2a5847e4e800,
  0x5f961000042b9d60c61e130422a8303a15e0f2252cd6b050dc5dd7257800758310c15ed056459674c604f052252cf4a578000135f38d6b85cdc578000114a58dd60c6951644c878be7b550d4b16498fb,
  0x45a1328ca30009a26e1353916d077ede8220955745800852192955e0000452963758310c0ae2aa1e1084c57b4346d6113c3cdfa74459a385d102a800d0d4a58dd60c430a56252cd2468c2a442857b75e,
  0xa55ed8657e5d35e5b400d0d4a58dd60c430a5561899727b5745fb5e58400758310c0dc440be895242ce865840001343758310c295578dc441da28c6e1f84f5f93f02169d7e865e12436e252f9160009a,
  0x1d60c4305856d370be894f05e16b03561001d60c430899723c1745e0145b400758310c0db586193c1745e0145840036d0f37110a0561000aa529634583c5850f36d6d37110a05160014a58dd60c430,
  0x2a800010175296375831060300d2958ae30518a310c41878be8c9727b47e5416e5dc110413f28c000123005d4a58dd60c4180d0aa8ac304596113c3c19d5e1d49a26ca38a6131a0e33ed64c580fd48a3,
  0x6c0aa43cdd26c995c9151fd052d1165df5f3c741da821a7d160035e6017b050115e11600001d905021ca32d115d7b7a5f97a5b46f9511500004004870608d230500c2318b07f28cb32d28645414d797e,
  0xd905021e74d075fde977d8d15438af2ca7f8c125458001fc50414468b115000040076421c182348c140305151630a312ca2c2a87f440a32cd722ea804550f2a800004040c145d90870608d230508210e,
  0xb286c2337b2882d4c000010010c35fd07189d1af43e26288b485cec2bc4dd913a51018b283454c6c108a32ab081e8a200001010870608d230500c3642aa7445b41d7f7a5dc0bd0d2409e31444c22a800,
  0x1fd3a06048120004b5301fc50d7f41c6274d90306bca243c8c1d08a89a3212048003640c02f0c42d1dd32254b48ad3a001d6a5431228a24c0000c12d4c1d6a54312888c211ff4b400010010c07a22130,
  0x5dc86000010c35fd06745144821ca20c42d75a71dec89a746d120000044821f5fd06740c145c63646bca2dd50f23226315ff2d0af5252d4c0c128800d665e4c000d665a4b40012048000040052d14130,
  0x304c755dcbc584d00004007640c04d12178d4c8628a74b5945a00502bd0f898b4b29058ac8128c48000da439582bc000c178d8341de9770bc310b7114bd57820a20003021ed6a967421486d051ade831,
  0x9e0860035c0555a31c00aa0d5c1f8121800004049d341d7c30c237554f64dec5c1b46a1b2f4a9ef3d4ef06269dbb73dbb9a12042820400059bf20400d077ad7f64120a2adb635c8db2bd4b974da43a78,
  0xbb16d4866000010127413430c2043dd48119c341d081000019d341deb5f13430c20810b9951df521b441c58864f48ed82a72040000674d077ad7c30dec2e0b4771053dd80da5c8860f5368202731db8,
  0xd077a0c0430f04fc2077df831dd7521e87c1a316094fb4b4000128b4680001170218000ab169d341de9595495158dd61dc492202e44199198592040000430c23759d3411375fde8810f4662306cdec86,
  0x214ca64c2e4eb528a127290000101920400b5a74d077a545631615959a08cf55254c78240a40a881104864d760146a76211a1652d657855dc6d0ef662453a194891d5021e000d8f61394e6d953a00001,
  0xb5a74d077a545631615254f3d821591e02818c0a560a4d911030a28e054e30c35318ab43d1a4c0cd1e000055d4468001e2d60a0639d34102b3d82158d837a54563161596215254c0533091494a82046d,
  0x545633297f0b8094ed3000189d91d6a55da104dc21a2801ce95fded468001dd3d104cd00078b5a74d077a5456316152d8366768c75dd932207a9e10f4b451538dd30a9d09c84b6451000881d5bd29000,
  0x54ea8626ed46866a9c4e4d4b61d1babbaf0bcef41737026c66000591093d4d4001e2d69d15158c58548a4626edaa16614764d077a54cdc8a066bd04ebcef0bb9ba1d1302d8591093d19800b5a74d077a,
  0xa8250b9366744119800147641e2d69d15158c58548a4d077a54d663342e32866adb533757731dda623704b678bb6f4bcef0bb9ba708741b4e41440059851b5a74d077a54563160cd0b8cad9078548a4,
  0x9d12d0c1d6a5431dd5531983d468341b4853ef7b178270942e9e3856944146800a54841f08e1d2288bd022aded4680000404758310c375a54661d0674086d1980001001a55d6c5a740c0341b4fbdec27,
  0x210e451000144783215158c58b5a74d077ad4b16548a45507c1a07a3edda09753d8130aa0cd0d83b6751a00078b5a74545631615229341deb64145541a07a0b9dad4b53371300d84d468510000400716,
  0x1d50942400d7185424001e0911e000d5adf424780015158c5854953b5a74d077a1e0a4144913211a598cdd82a762144ad93aaa065138510011a598511e0c8b5a74d077a54563160cdd80055dd934b485,
  0xb85834851d7f41c62741644310ab26be080916f524000054751c001475f545631615242544bd1460015158c585515254e2832851d7f419d2b38a49b2fc05330652046d138f14694400004aa91a00088,
  0xbc2eebb5821d1471a843109496bcb64650e8720d2706a0001669cb60035f608741a8b60483b138831a8000116920c00608743906d1a8831a800545631615432851d7f41c600551c6d524e451c0054563,
  0xd7d5158c5854909d07189d153329543486a9e33d6bdca701da31c43ad9440145b51aedbceeebc06a00364446f4dc1460006d210e45100054563160d2550ca1475f54909d07189d1531e146acdc1512f3,
  0x60874392d921411728564643d8bec5870f02fe31518008a2291949b194001a95158c2e1dd951475f1615242741c627454c781a06d598e4104742d982822edac9c0bb836bc2f3bd2288a46526d4400051,
  0x16051d7f41c6352d7952511465987c1e8e45f9da1e411cf60851d58ad8790035c5f1470006a545630b87765451d7c5854909d07189d1531e0412da08ac9da0d87a6b5c008022acc65bd118bcef0bbaed,
  0x4f0c05255434032003589b95400359d6279524003052e97d2e000791a95158c2e16051d7f41c6352d7952426741f0681e97e768fa0440fcf60807eb3511ad1083b591460035b05a7e510001a95158c2e,
  0x5c47900360d4f3d821581a8001475fd07189d15158c58549531e1091a82e65477d487951966104432d9af82278ac9c0acc36195184661c39cae2b09c0c9828c4bf29f878bcc3508858c0b54ba4a99d3e,
  0x16dc0bd2edbceeebc05c00032d83531475fd07189d15158c58549531e2b21644c657522d8561e4140f43b6be78084c31f084700d08a0f3370ccdd8812d0d0001184661c8bcf334000a7f43220c30035b,
  0xc86a343531475fd07189d15158c58549531e05c349ca8bce743c1432352170009d1ca8bc219e0c31f1c08a11939c0021484390d2000321ab531475fd0674545631615254c78656950142e2207a170d2,
  0x2ef6f190a5170000c00501d0b1b85d1b432468902a08a494e40b05734cde1460c1a0a08a05800004004181440016051d7f419d3180cb531aab23405c37005330c834b52728f39e081c18b413b760c800,
  0x21ce41401b34cdf3785c144c8340bb1bce73cc648307a10c423e0d000001d9cf3003632c8b7d94e7000012dcb7000017a8d000030b5805228873903cd148b0ecd9dd8c80000522887390300bc3115c47,
  0x4643cd15980ee780912e30c6f0a9ba34000006bc4b80021ca82d0bb9cca546400b5805228873905034cdf378f88a10b1bca010d18ddb450ecf80000400467460000064742c00006383e0000c2d60148a,
  0xd4b164a0fb6ddb309cf80035e3d17e5fd7b0453c000f8d4b5e3d0fa5fd133b0633e000c59283e9b737d2018cf800030d98071d80503361d835e162d621c8a240a8390d01b91a15c51a1468c60f80b0b4,
  0x23c7b17c038a46f29e361ec000048d0148e1b86100dbc1bc7b00004004300148e1b81721c91dec2ddd419234f81ec6100c19000040041721c051b830dec2ddd48d0642e804912385f3b6313e23b1f93c,
  0xc37b0b8192861d27b760d9d68308ed48b6d791e5f8fa514144501a06800d582bb5ab37c0541060a6a0b43c41a81e8d1381a00001010871bc670edf60b902d4b5ede97a3e0000041927a38234052386e,
  0xd075fb5aa84951e0ed9f3e00000404ded0121c6f108677d83b15000004040c20c0649edd87e284052386e758413e37b0b836874b23f84306b16c60fb3eb410ab5e3835f4f6d6d8125a341a000010146e,
  0x10d456bc216e11433e2940ad62e0f13ac3b59c1a0000421cbbb683b3db064080000404d077ad7c308301927b7691ca10148e1b8771061d2c8fe10d77ad80b600d3382293e0872eeda0ed2ac18f800004,
  0xd48eb00004b59b7d7f1650169d49340517e3ac003c4e03d97f1ec0049514b58fad7f5ed0752c6061000010108d064a1278300148e1ba478e07e1ef768301a184540b8361dcf810674c621dd48b2de8fe,
  0x234a1238eb8744184ca58ee311f8b91ee2ab68853ac00004040c091b9c1a1e85f0146eb9b7bb9601234192788e2ca3b3fa311f87b3af3d3d9a14a5173ac000133d515a19d0f6000eb9d11ed05b3deb16,
  0x8041a1e8190146e1877b2349e23b760d8eb0ecf6d075fdead6aa352adb165dcfb0f1243f8eb00001804052386e9d318b58b8d483cd78fe5f8f03d800004040649edd8051b830dec36804910687a17dd6,
  0x47c5f21c6f0d23baf0ed830a52c929874b31304184c3b01a74493413ef7ac5b5206800004040687a17c8d0649e0c0052386e24601184eb3b63b8c47e2e47b4f2dad4885c59288a9b76cd1e17c0000430,
  0x21ce42a3182f4e7294b214842db77e97091000872a005228d950c7b000018d461000870b4512a005228500b80734cdf3781a46836dd92e2806f8a1bc1a14317c00010010687a758192849e0c0052386e,
  0x21c502a05117c911b868468362ccb43860c1893a194b91d491000018d8b90008714450d9b60dd92e1886f4e9bc8a1da49cb300030b580522887390a80b42e1847b830b4247760f0360ec06244000148a,
  0x2d85643d0e0f43b45cd100004004347c8851fac245c00330f83c102000013f8f8000019d8f600001344d10015158c323ac000c0871ec902a20c494e10000ad7cd00b82dd7b520c3660140cd876001ed6,
  0x2342e23ad6d7f41c6352d78d16001103d025ec7e45d1e0ecd5b22c93c0d100077590561051e000017c917002d6d7f41c60eb1b8ca545630b42ed4b5e238e434877adb5331d479e021344f6b644104502,
  0x58c2d0bb52d7d523ac8d0d83b1991f1e8f60a0cd18c0c0298919800011a147c009d341de8eb1b8ca545630b42ed4b16d7d522347723aa8d4c0a31c639e0266e3850944169502000eb1b8ca545630b552,
  0xc5866b6427095284d07e45c3baa102ad866001b26ce784d0001dd36df8414a00034674d077a3ac6e3295158c2d0bb52c5b5f238e4349522340b5f5021993b45c091f8c79e1b86cc27198009d341de951,
  0xa351700274d077a3ac6e3295158c2d0bb5209427ad9522387856156d993a3301a49061408009d341de95158c2d0b8900a1a233766330a8494d1000eb1b8ca545630b5522342e238d234674d075fdeb52,
  0xbb52c5827095280ed3b020d1215341787e178009d066545634b741d7f7a3ac6e3282d5dd029e02ed482509d28ad952236a80ed3b5fc084c31654c78abc5e0a07a45d66625354eb663cccc4805e00004,
  0x17800198eb1b8ca545630b552235530b88e1e274d052dd7f7a5deb6d8c0b17b431e966624cd4eb6606b7033003184812c846118000040300c009d066545634b741d7f7a3ac6e3282d5deb65488d5fea8,
  0x479c910030206c5d0036601f5f1d805d8c0ad8760d78303402e0b7522445e1b85d1b432468902a0510d9251a0b3830ea2d462d965b4e9230d4c68a0e249c3500030014e10c8465488e2373d0a9b8,
  0x408e59a6604b0fc000b7830d82f92989924000d7d9b63d8760340d111c3fdb4e6408e59a6604b10d0000191902000a8a145143475830b4dd836a1b3d0a9b83440000633340000d83716462833762d0c6,
  0x1845512cb218a1d4d000006344c000bec87228911543e12d274db364a12c002dfcd5280000478d27002ddbe10d002fdd985d58d4a35efb0176303361d815121c8a2a0913191a1b861434fc49047190e6,
  0x9e1426defa22482792420e8e6db482002dfbe542001635289435efb0151a23891184550f84b2ca15500004c16352b7435cd001534215b59e1b71d535c553e00001b1135001635289435cd0bec511d091,
  0xd7b63d98051d835bf563528d3174fc2086e1b4a8468360dc391475218868c63764b0b43a94639a69981410d4000063951800bf76617563528d7bec0543762d80d0d352b4b130dd0934f8370cd40215b5,
  0x35c05d8b4bd7cd0d352b4b1304fb740dd4021592a519323678a6949002fd58f421754a35c05bef4bd7d5121c8a240a8244c6399781b8430f12913cd04734ddf92b3a800011e939800d8b61d8007d2f5f,
  0x22887390a80c01b1842e0b47b5df52830430f3182f4a584f7e4715400362d835fd7afbbf563d094a0147634c5d3a9491b86d398370e7521df181292c49d93cd8d24a03e4d949003603aafd58f421754a,
  0x1b432468902a08a39057165771475210c3c1a318df90b4705f000071d830d785fb5849328310bb521785f000050c007d7887228903915434cdf3785f17058320515dcbb10c025685f000017e15a00005,
  0x2392d0aad94b4000c0872415a0bc31460771cce415c4f5e15a0005021d771455a13ce422880a562b2229d8b12a5680021c516575222b18390df0942430cc7cf55a000430f37e37c000c007d780517c6e,
  0x64a9464c8d9e1b720800d2f5f3f0822080058f42016fb1b86d39949000360dc394ec5f0000cd8007d7f5e028355243017f643695a0c92d3286e1b1528802f0c7110d4000c2d69d0320b82d657525dc46,
  0x14300b82d17f5217ad6a188722b3d0a85130c5e0003018c6e1b432468902285f0a0293919a15c591393b3f0000d762d8007d2f5fd7afd58f42528051d8d734c5d17d493434d4ac823a92c4c37450085,
  0x57d772ed2910ca51105e0000140501000053f0300b82d4b45fd487b3848722a8646935cf42a235b849800ad8071d8050c063d785e1601b328d337887228902a0294845c32285144bb30ce749a0c17800,
  0x347741ac00cf6085605e00007d7f5ed8361030352083017b64d98da2955a0c92d3286e1ac6c498350035b641260030737781294000c06301f5e014763f05e4985806cca37887228902a1010a5216685c,
  0x6d52222642208000dc39218771295a00163d0805bec87228914b4001544b1dc861e45349800bf563d085d528d7016fb54487228902a0913194946a86340619d3741ac330fd9d1911c208002a0c635d24,
  0x4fc891c00018c5e58f420155121c8a4b46f240a84fc280a5211fd58a1d2e4898c0ec4230d9d0896100004a8d22002b617afd58f421740552afb209263492d56949b6e844f93023853dd14024ed93e1e8,
  0x18c5f240a8524280a52134061a1f4d1bd2b4b9610ece84bd2914d772080058d4a34efdd085d35c07d7c76016fb0d74bd7ab64340b2080917d493434d4ad61498d24b530dd1b59e1426defa1c1e623891,
  0x2095a524d0d352b4fd30dd1613488549940d4c7000192a50759e1b758400568874b4901543e12d2651086d4e080ccc7674244fc001c163528d3bf742174d70143501f4bd7f5e3a951d4c6a024872292d,
  0x68d1c50000560e42085e21851108c368c224fc000148a21ce401f5e208304fe86160580000522887390300b82d2184ca1adb3846e4fc0015c4c218820003501f4bd7f5ebf563d094a0147635cd317470,
  0xdeb5f10c3c13c67dfb521bc258bb433dd5e3a0280996b68753d833d56167003643e4dc9755a0035ad74f93e4001783001540b5846500000145e0c007d7887228902a0e420858024630a0294853f11c5c,
  0xf04f19d641d40fd0d7e1b9ed1a2282d4ab3394e8c7535611b821a352c00a548a7583114274d075fd903059ca2d8cdb5a54b974c58b8f95233db6d480017236cb2899690000101295228870d0509d341,
  0x1fd67c1f5337781a1a083515722b7a0d0430f1680c418dc14f52c00004040c2d61fc5021f64a1caf0f50519cb51ce2c0d08813c181dc3159c00004040c2d6140871236475a950c48a0634a0d35ede843,
  0xa18633e7600264a4117175a950c48ad281441d7e059de1b94d720160001677c1600001010871fd6d0d08a1c43822171000010105021f640c04313d951dc310637053d6d0000101030b585021c48d914b,
  0x97433ddb81b9ed1a2282d5212ae316854e3a2085ad58d4d070000400430b585021f649e33d4455ba1b605c5d6a5431228180d26f10c3c8c5a36855e2a51c28d0400030b5848d931852e78cf4204455b,
  0x14087228731c5bb2307a822288c85aad51c168000040412030b58870590441c7f59f07d4cdde06865b6080d0d42281600001010161210452f160c2d614087d91d6a5431228180d0430f04f19f7e1bc75,
  0x47104000010105021c169d341de848d9030411d6a5431228180d0430f04f19f7ed486f1d716094f76e028099207b6da30a192ace95396b56353410000040421c48d905a0d16d374b52bd05410000107f,
  0x309a18212000341d7c3028969480000040421c341fc50d91058c0da438b22a6d3864423680001001140879d3640c2952283452048410430f23028d5e2a50700004d075f0c048410b410c3ccf619675a1,
  0x603126c9614765234c03062c3887f1f6783dd5809c5a0000101274d075fd903021c5041c5a0d0da411208b86f19c2f0f0182888836d1689818000010136416830368870d12010c3c13d6d57b7e4451c,
  0xa1d5f2ece33a12917177160001c0300d407d7f5eadb6302c5e500db1f6d60c8466542e3286c54a200bc31c447d000871f48a202951c4382207d000872415a3905a2087d0005021f6417830a1adba1028,
  0xd7f5e01458b58491183156486598411600001f5f1d8051f4700c035d788722890390821635302978468fc13d541dcde0c451068580000522887390a801c901f4700c035d7f5e179401600918c280a521,
  0x2bd7257c67300731bd700d22e11d5e19c0021d181bc508b8e4208864fcc03a0c1000010105021c671cc6f0d22e1095e300000133d514200a5a10f09600178a18c713c430f2740937e170001c0300d407,
  0x20816d4c0a375784685c18d6d1ba0807cfb55c2a0580021ce401f5e20890d90301785c37009060632581607a8757cc10c42d11dd619da33691c058000040421edad7b640c050d4f603700918c280a59a,
  0xd400d7f5e0d4700c016b5832161950b8ca1b1528802f0c711058000c0321186e3282e0b4cd5656616000163641c03521c5005a951c47f220d40e10e3762c0580021c07240581f4700c035d7f5e228e4,
  0x12cb28547000163547420153e1446e1a1881c00058f4201762d80871712cba4671c067002eacb5181c000b7f2c19c0021d63d08a80148a4b6fd1754a35efb319493996b3406111c431ad7717000b772b,
  0x70d734c671c06d2147d34130587740d400436b658d51bf7421740552afb1b4854f9300df746d67850956a6afa08c89798fb2387d00163546fdd085d528d7016fb1c0370cd493993023894247041543e,
  0x390a80c16b468431b88b3660c49685a19450a8c31d8001d8e42a35e35cd31ad1a164c618a730b03cdd0b4d17761386b000d7390051b81b340611ac6b0005711d6b19c00d80160d6e8d7f5e58f4252805,
  0x871440bad805228e42a0500d430d876005b5fd78901ac7616752c60821b868244a4a4025470c38a52a1ac00cf42a30c910000522887390592a0303847b830b439f762ec363208200087240510148a]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0xd493b2ec2c464911386e0f1dac1b451fc29098c01ac00012ae300000100105d38380bb0008714405228e40c16b10c421d86eb6f3d82091559a65bc24208000148a21ce4108430c06122cd98321c2c876,
  0x3ecc0000017bcc0000870d430d8016d7f5e014a8228e419c6b5dc4f10c3cd496b4331813136820c709090020e017c2c4646b0000bad80522887390a80d430d8016d7f5e1446b020ef38063208591305f,
  0x5495923589118000c032014492386e1183132b3d5482e23752c582a6e02a000350c36005b5fd78871af66294c022a951c4881e85b1ac0021ce419c515dc4f10c3cd496b4316c463160944e1bcc01a07a,
  0xcc3f5b12f14c5c0035f1ad771ac001448d35ce4d7c0b49374a14965569f0946b0004f0f0df4a51f4704600016d7f5e0d4301ac32b582a294466542e3286c54a200bc31c443500030b58321b8463282d,
  0x1ac000148a21ce41403505b5ebf5630714a34c5d170550f84b4630549d3d513031fc333ed0c0885c00163528d3bf45d35c1c0148a21ce42a05005b4bd7f5e170c6d4c6a025493986334061d352b1186b,
  0xd7c2e13c821b8c1078280a598554240a000012b5304000148a21ce413c2e144a8d78bb06c8b2189d1e84242c82000052288739035d786b170302a016d7d6b10c425e086ad80b3bce020871000591313d,
  0x2a03505b5fd78511ac71d4c6a024630a0cdd493b0a56cc603b02d1847ca21bd211188238c28000018ec8200063337524ed6c433180ec2547cc30a42900071024631ab530148a21ce40d75e1ac5c0c016,
  0x772d353008003641408a2007ca54d42210e16e2c3745b000870d416d7f5e0148a3905c0c0280bc310b46715c77c47531a80913d5718dfb0a42655424240c12ec6e0a000055ae0a400170300148a21ce4,
  0x3ff16c6158556871342213cc31dd087645a4e408000157605a00087144350208a2008c352db8200800016d7c28d09630c16bd90870d75e390431097821ab6d8cdb0205e1693318edba190041a74099dd,
  0xa0000c02ab58180003505b5fd78870a342d91630c0080bc310b51875877c447355ce44385919c4f414dc4cac72ea24020000a34258c30d90870d416d7f5e1445b3906b023533e4dc0241892863a1496,
  0x5b5fd7805062fd58c1c0a14a544d734c5d0dd494c0d0dd02a2147d584160016352894bf45d0cc3735efb014e6238e4c10550f84b2ca150a8000140805b5fd7afd58c1c5295134d3e1746d5245f1c009,
  0x243600411a18c6e2341e6e035000f13802c0a00002341c635ed4805228873904f156746bc2116545b5c5007149399b8234160035ed7c3502016d09630c032b58586542e3286c54a200bc31c440800008,
  0x18c200d42268d5649807024006e0fb1d4721fe4e0d400004280a0002ba46248fec0c3fc177f0a0000148a21ce42a008d07189d35ed4ad71545913e85515af084160b828240240d55721a08109a305800,
  0x8901600087023419d005228e40585711c3f024300c42d1dd6813c6a6c1a309090304bb1b809000160148a21ce40fd1811c572a008d07189d35ebf56307149528d734f6d184ce2a4282af53d806a02557,
  0x13400d09630c3419d318059af43c215176414087d4cdc30c48898f08c22e2e8f1b7b6c0d400d09631b0aa0a00083e25898a008800d09630c36421c2f0c42d461d61dc733905713d6825532b1cdc414ba,
  0x21c4d228732008c1f06060c07d811a134000240805b41c634258e74d7b4ab5f520c0873904f515af0844d044a530c4d000873900902016d0718d7b5213f4258c309d1af43c2e08ad70a34a55c35822db,
  0x140702341c6274d78090c16307149528d734cd04c0690aa98214756d5b79e04900151125630c40900008d0718d788702416d4ad7134593908a1cc802307c1818301f60618070000902016d0718d7ad7,
  0x1dcca1346c880490000702341c635e0141c12752134390c2fd58c5d528d30700007007024370c2fd58c5d528d3124000140702341c635e127521343058c1c5254a4f8d307000544eb58c6e0b8ca13400,
  0x524612a4ab2b518d04ce9d3531a9a3470903a56413c083d6268906914d6c0700001d7e6007f1ca4002000d7808d071801c1cd09630c03212752b5c2e1b0ca01c000734258c070c03202341c635e0c42d,
  0xbe00070000575c0b4319ec1500005228873903f46050bb04715ca858d49bad4a35f6d274ab184a90735fba2e90c86a19ce93a0ea022b60200047d9d4703200163528d70148a21ce411c3fdb4a827457,
  0x1dd5c13f5f5801c19c0e468d61b80800007020311dc05228873904f0b43f5735f5800bd8c579c5fbd2dd61fe752c5181bca8140f9d806a4bc294ac21d38c3a7f4f63072d40ef8b41c9749f070000ac2d,
  0x1fce413c95b1d608a9721c89b8b00800007140870148a3905711c3f4606fbb0080c05512d63526eb49d4a1fcd73e97edb4cf184e85910cba11b076e93dd1f07c08000070148a21ce40fc57020310b415,
  0x35ce4a1469361241904249d6e1fc115f815000079d145c60086bc2121c5123405229b833c6135ce4d4f606017b0507fa1469361240096e10802000071408702342d901658f5f0c02f0c42d461d61dc73,
  0x140e6020512354958d4a35c05228e42a1af514216e0cf184d01bc0205777830692d0b2a19784ba08ad8b7562dc6021c0303b109650080001e7451549c60086bc2121c503985123405229b858d4a33c61,
  0x600170000752563528d70148a21ce42a00814741c600213c430f129d48ce058145f80200001010870d0430f1952207a1435ede96403d80d4c15d90dd8a54f058000100105e473381500007d07189d087,
  0xc5b522db7a4a056d8802001635280522887390a802002318593f4628300200163528d7bf40522887390a802051141493988d00b5fde8175dc4f0f129d4918274d8c5b1817774344461a80200007ad80b,
  0x721ce402051d4f601a8c330424ab5561080d5740d00005228873904f0082e0c0a8020511401b22c9d2787f2207a3677642cf31501c000070148a21ce402050bf4021544b0f927463051ff36c0cfa,
  0x7d4c146001d00007d07189d0020c00522887390081442e13daf514210706e1a00db6d1a426080a67c582b60396ba44420756f034000083021ca8020500a4f18302c2809c8a029000698302c23c29,
  0x2a0b4ddb41c63529d005228e41448b2207a0742ba18068203b2d815108060000222c0821c512200dd0718d48052281d9d030515af085b81ee0c2a0b4dd8f10ac83091234503b1d9a40ac00240a83c42b,
  0x145af514210ac0d00353050c30ac000180821c511a0051b80dd0718228e42a2db46a082d842a890b3a4150000703408d0718d48020c0052288739051018430f0165917e03c060000d020021ec3083087,
  0x2a008d806a3040dc5a7ce0d2509c449e8420340001f7ad7e8555c27497830b11403400008300148a21ce42a008147419d0061b8680546a3040d10d0b68d1c018000540d02341c63529d0020c00522887,
  0x5dc0be0c2521c51ad8052289168d0c038e11b868ab41500006d7c08de8020c17702eb60148a21ce42a0510b81c1b80db6d1a82091038efa156b088424956f0340001c1c0146e0082e01b5f0c08a21ce4,
  0x1b7a0344f10c3cd4918c5b181d4df0978302f829e0246e09047c6e1a06a42ea23a40600006deb5f008300148a0208714577ad80b037522441533760b6c6e234170340001c0d02006deb52c5b5f00830,
  0x2da087687f14509008302a050318366b4650546f4b8b54762c07000619823a4150027400830c60086be7801805228873904c164a81447b22e0c1fc882d0bd4c7767d84e0340001c0522887390a802051,
  0x2a008147419d3186bf522da78086080ac0d1b868769091fc1c04160ade7cad84ea7dad03d821bd2e2d1130b00d0000701805228873904c0a490488110438318c1e04000d07180180522887390590204c,
  0x1c1002087144680146e0377ad7c020c177ad806228e41675202c91c5b830946bd8290c60a42a050318361953a088000377ad7c08008305dc05228871448b05c880400001c060148a21ce41305900830,
  0xf043018595904c1580c008302a0081447b5fa0c1e8bd42e1d3940e00007018052288739059008302a0081440dd7f7a1af525df60c5ab602c91e0c250406e1a2900389008ab79f04e494b30b09e03400,
  0x228e400830018591300d0f00ed7f7a1af52d8316c60df4d825e0c0b030c00286317c269f0020000d0148a21ce40f0430184c164020c0a80205115b600386e1a01c42c444649d0380001c0d0148a21ce4,
  0x2d09630c00821c510a2db469103140ed8cf15e01000004b280e00002d09630c3419d318021af0867821c51d4f603702b0d4af5c977034000080821c51228732029560c882969d0180001c0821c05,
  0xd905050c7f4562c2fcf429cb530d7b3cb618bacc1bd038fece2753732e570880000b64140874141007000004a30400000b4258c30d0674c60086bd0f9e36421c511400d042258991026cbeb6e312340d,
  0x1cc80019839e33dd836631c0600341c627400b4258c30d900821c51141af9e02143c063900d1644cd48b60ae0843a1c07022425da1fc7a8b0bf2d628054ae1be2e0340001c0821c51234e4165951b802,
  0xa7c060000dd07189d002d900821c51140e413c430f195d496403c161b868072db4400e8a0ce0580000b4258c30d905021c6a371a33040e8a11c0700001c873904f00b4258c30020510597e058000088a,
  0x1d78237e7808c246e09047c6e1a06a442a203a283a40d000060080821c51adb63d98db1795ab6c6c23417034000080821c51d0718034063901613c430f04cd4918590b61580f1d608d8366294c79e021,
  0xb4258c3002087390591af52d836629716c60c05df8237c0c08f8303000020871440d2288023295220c4b6f53d80380340001c06deb5f00b4258c30d900821c51140e40357713c430f195d4918c5b18,
  0x14d2214470fca8db49d4c02a0180001c871400814402d0b6458c3001b5fde80c2287320195a55180b888035770f562374a58b0d4438020000c22a95020871448820002adb660e00d0000703406deb5f,
  0x243058d4a0300dd040e0000700b7ad7c08dd28fa63160340000807c62740243058d4a014081a493a3ccf1842a215c95f678ada9a2257e908ee03000009300208f020000063c02000008090c163528d7,
  0xd80140703f1544b158140000700b530243052563528d7bec05349013e1e60cc8d5fd807a0693d4404c2140589d07000010c90580000807d4f189d0090c163528081a698a3d7f050cf5f82a2241400002,
  0x391010cc217a17f14c401a76f0593027414000071d488b80210003f1544b15814000020243052563528d7017410500c0702111c3f05b6d3380c002fb349e87988d0840014c405a01c00002d04090c149,
  0x784cf0cc454280c0000201c090c1490180e0335f5f40b05d7e2200b00002024305240ebec0c0501c088e47a02103000008090c163528d711c3f4a4163382200007008090c14903963528d7bef53d8014,
  0x180001c0202430bf563528060df02176d233c06000020243058d4abec055240602c8e79b3bce80c03408d04060000201f189d00872469ce17dcdc080000201c0b0148e0243052563528d7bec741f0d0,
  0x7c1e45c0d00002021532340606481184035407a03000008eb0208d0144d01b41c63520755158ccc9d2d620cf106481058612980b000021b9493ac09024000c00900002019524d430c55635280800006,
  0x58d4a03469a3ccf4d0850857d5feb602c0001c02020064c0cf23cfa2047a275460340000b41c627402006015511e0ebb58cc13563237520740b030f10343c0f466acf3d02c0000b189d1452e1b70edad,
  0xd021e81a3b64400c0000807020060140902f5fde81858d4a544d703774a3ccf4d0d0214741d57d05c09000070080502408d067402c8e1d0eb5e83004d635280d1a40b0000700b419d0080180502c30,
  0x1c0901803d075fde81858d4a03774a3f1633f5206c3900c0000807024069d31800c3058d4a034692528f33c1b184392c8771484a00c000080902006015511e0eb3304d32963237520d953030ba2d376,
  0x35c081d0010eb761b4a82d07c2e4ab212562c07712a1c0f753d8079030000080700c05238eb0c163528d702074034d0dd06933e8f02c000077f004000080500c6e1b4eb390300fafd46305c0c0300002,
  0xd080300002014060200900c8e210741f0eb0c2fd58d4a35c012e43a02c6dc08a80e4ab274771884add8b4958b003015d7f7a64d3dd8f619a660504010000202c030148e3ac30bf702024390196352862,
  0xde8140000e654130000900c2e03800030062340d0000b008055480c0000900c2d02c0002002014ca0240001805008031b86c655520b82f0c4b1c462002000014023ac06000030c0050000358c0300001,
  0x300354c1c00001d901b00018034080641d0680001805008032388c655520b82f0c4b1c46200640005c0b03b520600005b1805c0005741058000535f054000140d01c080040304c02b597f9d0a5d0458,
  0x840004c070201b070190040b08404270a007572041472142100004878040000b0381c06c190200203406274a18741d3b6318b93c1f8210001b0301c004060640801c0d1eb703ccdd1f9805ec1107400,
  0x4c0b03819020ba2f4f12d21d2408508c1d3b64408c000701906c08018ae2ae2e9007e08c000080104c0e020070340602c1c0641b91498376276009003c110496a5ec431fa1c3ca308b8b50880044c21,
  0x100002c0e0341c06c19020013b631910990940004c0d0701b0640502001018852b8ac8c6442609b3da405c8431f824a90ec09000b0ac31f8240001c06c0c064070340800630040f02bb70600dd04000,
  0x80901341d7f7a5fc5f02804000090200d0140204c0b038010da74c62d6d49ad081b707c1e1984c2d90e0840401000018010301b0700504c0b088230101021424094f6dc01d10c9826cecb0972a907e,
  0x301001005008133e9b7dc14fcf545198430400005a740400005c0b038140541a010636b4120ec83028000041901c0d02005008130601a01015444c22609b37608899801983c10c0f594090000d01c08,
  0xed1e028000701b0340201c19020180500b0540e0040401409b200a9141044e315f8ed03c1188d1e268970f62602800020020580d02c050701b03009b200a0801091768dc1120480001c080341c06c01,
  0x4004dd0040000c0803407065800100006014024150380300404020070341c0641b0180f044f047a313549b3743d1217b8b87e00c000240a0240003815050180640801c020140db20125f80a03c11,
  0x80102c0e8740100001024b20040000803104020000e1dc03000030140259802000030307a00c00004092f00600004004ae010000041906c1c03631004000040c06c1c00f700100000c19020075f803,
  0x1006]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.refute 10 10 1023 63 1451 59 0x3fc0000189200000000000000000000000000000018d200000000000067992000196e4800000000000000148000018d20000001486256fbd200003e34800000000000000000000000000000000000000000000000000000064912000000000019539370000000000000005200000000000000052000006f48000003520000063480000005bff640000000000000fbc3068850000ff00040000008010000c3820a110400000c3820a110000000fff203300180000fffb010801a0000000000000000280000070002978005b86b5500097e9bfd5bfdfffffffbffcff6fff000805681a8ffffd712009742000000a1ac3094000000f8efdffe000000fbffdffe000000f9efdffb000000fbffdffe000000a4ac20f00000001008108040000000000c5006708600f108000000800002004040938ec00063e0636f79279b721006440614200000000100008398063e0692f79a79b700e240404000000008038308fe007bfffffebfff7cfffbffffff6ffffffbffffff01ef200d33830e9437200d33830e9434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
