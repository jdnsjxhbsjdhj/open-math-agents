import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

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
  0xbbeea0080100c1104d5204c0056aee00c030015abb80200800566f009425001590a6f100001baeec09023565590015abb8010040008eebbb0240995a56800bc2e909826002f0ba42409000bc2e908c23,
  0xbc802baee9096f404c260923e9002f0c17b5d415be00056427bdc00bcc1bbd800bd013098255eef5002f3bbc12bd000bc80300402ba952bcc008faef03ef200024bb2eb0942608c13bbe3e5d0108f800,
  0x3cc9d785e7376fc0015abbeee0942608caf384b06b8b0002f404c2509af3baaf20080398af906afa55c3f12afbbe8005680101c0a5b6fb0023ebcef4ba8150698561c34be80000aea00c521564abe400,
  0x3ad1f49db0278007a5ea7ac8427c0056803bb6e901d707049e27dc579d0327800ba8030915908eec0942604ef4bcef200aeb55c1a06175900270a42a5717b0181b542fd002ed37cdd714df002f0ba6ee,
  0x8ea47ac00bbc0156823bac25bb2ed566e900eea008130982461d7403d5206a4a9884b60414be4b05b0070215b0c42e5ec1b540189949e11565720363d502939e77600e18cab1b0fb904300b19d5e09f,
  0x38daa1b800441128a2234f512002a4a963ebd02508ef0bb67c2c2a7a829e669973f69ba769ca7c00a7a9fa7800a82a1a8000bc2efa96a6a9400bc2efa96a5002a4bb001a8aa4002f37ae3ea8ea400159,
  0xeeabb6e9bc2f209002bad59096f4098138f82306a7c2c2a7a829e98a4a149c56041402a99bee9a0fc42a7c36939c6298ab1ac6aa75c8785c4a706e40e9b9f5a406175900293d82a5ec1e5dd129a8ee,
  0x5013f4ea1e448004a11f49dfd4480008d590942604ef4bcef200803bb6ea98af9995a49f2fd6683f714270a5a59817b0d0410686e3801e92a4e7197f2ac6b4a11f49de17f45a1b800a92a5bcd5abbaef,
  0x98af99f0b09298712c1a60575052fc09c290c1975ee656903506c1e37efd0a97f54177278451b9c83f0fa180aa79c694485a7311d4a11f49db3830b31680056823099e97a8b3475ab47400a96a744a69,
  0xb02a691120015a0080101c0a02c6e5b96f5ac4837c00004030dc335b06e00159092f2bd01309823096f898af966afa5d42909da5168341680000e3e56423096f3baaf200aeb04ef4bb4240995a90278,
  0x9aef00403ba95a08c24bb2ebba40209551048115ed740555437c0f5755c039120e0370cc6e92a4360c0811c480515b0c42b905a40b04800023bb00100824bac2537d5d0395c5b96b0c8471216f03161,
  0x5a0450015900801ba42509d6e9f8360c8470c42d99da311445002ef0042656823092ecbac25ba803ba402544115d55437d53064185e0125d00f0e0371ba6492a430205211d5b9964d0c42c03a4144800,
  0x544120457b5d0155501b03cdf54c4809d755e018065121156a5ad7d15055024360ca670c6680b1610316d93c08024000082508eec092eb03a7b92c2c0a8095795f030090002500801bac4503a7c0e447,
  0x9f2f866a65be9750a57b1681b078095400611400bbd59ba423bb2eb0940156aea00c2609151044129883f1284d024280a42f56e650216d02953068185d40900023096efba95909803ba402092eb0055a,
  0xc27b0d9615ec1bbe84809d5c0667c0c42b905a3038349385a002f404c2509823092ecbaee9bc80200eea1141906262be67c0180556e4f0c4549064e0384800023091590942604ef4bcef200aeb98af9,
  0xa7b5ecec4a128000244a11f6c928002f2bd013094269884a0fef9765e02a140002ed449063f1c64e800bb5cc724a84480056423bb2f3092ebbd01309ae9bc80209403baa620fc4abe6fb55c4506265,
  0x7003156d990d11b68c2d575a52e5206b487002f0ba55a09423bb2efbb824baeea008030b09c3ce779540f33c9d90157748e73e607824676640008c25099996983454c00801f5471510002509813bd2f2,
  0x9883f12af9bed5711418994195ec1bbea7c09c309ed610d8480255c1695b0200d59d6c5b46e9056b0d1a34e8f33c49d33d403dd28544e83a5bb21c4800026ba424baeec0942354c3d4b9bf6cc7721d22,
  0x3b1ab4e800ba803bd01309426bc802006e956823092ecbac489883f12af9bed5711419bea7c9ed610da7f0380c9056d0c40856c5a002eabd01309823092ec56aeb00ef200801096e9566f0bba3ebbef3,
  0x98a4a149c55b2c6b1da468d03761e117cd9719ee7b12d78000a429169800ba559bc03ea30f33c5d866400a2e8d0f800baeec08c240dc3e9483700013bd025090265ed3a6fdb37007754c008f823098e4,
  0xa5dea3cccf3c9eca620d2204e002e95663ebbef03ccf133cf276298838fb7b000bd013094269884a0fde0a2dea002f200aeabc2a58f82604ef400403bbaef096e9bceed5ee7c2c2a79aaccb2ec9606c8,
  0x1504e002a5bbaf404c2509aeb56af200aea00c24bb6ec08ee98faefbc00856c3116a620fc4abe6fb55c45062650b048be97854cb24a68760a889f0b0a9c371383b9299d4ba89a2999a3da6a4a93a5295,
  0x12afb55c191204e5b06e1505a9fa4c0c43699c48002f20080e0367f92c3616800bcef404c250995a08c24bb2ebba6ea00ef2008489883f12af9bed57114195ec1bbea7c0215b0c44e9f80e9fc3692a4b,
  0x1684512c3668e670b42b9f84e13800bbc23ba80200d5a004255641309837988545d00fbe4160501955c0a5bc3f61a6012c276097805c4e002f30942604ef4ba80100ef200ae95ec1bbe84598af99f03f,
  0x9298712c360601993a6503a519f80c0c56156c30022675b04213800bcc2604ef409559bc8021217b06efa116629f0540d1a509c5a139869301913800bcc1309959096f40d04869427988545ec1bbea7c,
  0xae6dcaeaddaeede7b1e5002a5a9ebcaf6e1af9ea7b000b8a6c7a800bcaf404c2509aedba662be67c715c640cab7846e002f309813bcaeabd025ba40208c24bb2eb5680100c485ec1bbe84598af99f04e,
  0x408319284b604149fa415dc1e3b0e63ae656cdb04b8fb719c57b9d84993640205498008faf3bc81309825bd2eaba402092ebbbaefbc2ed721871141898af99957b06e7c2c1e71a502796670c161ae2db,
  0xba42408c2509813bbc01baeea0080356aedbb15b0b831989745ec0f54af906d504985492c4b4da7e730140658255ce0029c959834380000dd36002e9bbc2300eea0081309426092ed5d00f98af90b97b,
  0xa2289a2a8ba368ea3ce000003baaedba64e72267408fb79de32ace00023e00c1309825baaed08c24bb2ebbd2e9bc80261c4506262be66593a7c038192c1c8180667945e2acaa27d5b380310b24117800,
  0xbe66593a7c03981bf0195ec1b5b00856c319042c5e1532c9e03749e380e0002a57ac02ba82508eec00403bbaefbc2ed03e4a12efc54aa3a88b0a9ea0a7a9da71a568e94a6e93a6a99a49a6380425b287,
  0xc0100aea070215481c002f204c2600eeabd159096fa11662be67c1204e0dc330e1876064e062fc9946e3745e108e02782769433002f3096ea0040308c24bb2ebba6f2008130995abd23e61c4506262,
  0x6143407c00ba423092ecbad590055a096ea008030a15b0202f0fc4a1356d5b00a0d01f086650882055c1f0001c08400566ef090290a02107c105d81f00159ba4250902f0a4289941e05d805d81d08400,
  0xbbc02ba8030a42f0717504017989749940f1485592810002e909813bbc0200403092ecbac2508eea0bc1c5d00f5481a07e526683a0f587070000080100eef0942608c13ba81c5d00f5481a0566207d87,
  0x981b048115d01503e641083f99d860ac3297c1f002ef08eea0080356801566e9098130957403c379326212e7e0c45454af955c0a5bc3f980270b5a40bd7b68c1506c4199c1c00159ba4240982304c25,
  0xbb2eb0941309af200803baaf3bd04598af99f2fa0cc280a42f0415b995780180d060095515761c1c37c34045850240008eef0902509812045740501b0540f5d41907c361004461a62150110002508eef,
  0x982508eed8f81202597988540def9668fd731ca3f86c9f9d23501c002f2bd0130982508eee8faef0259798af966a7c274cf749d03f412002f2bd01309426bb15a02662be5665940a04000566e908c24,
  0x58420002e9bd0130982508d5956aeabc80200c24bac2702662be59a0bc45029570667e0b56057c0c07c00ba6f208ef404c2509aed8f81298854026f96682f5ee7c0341c721c72a8d37401c002f2bd013,
  0x527b9784b03c00bbc23ba425ba80200d5a0041309837988549f0060217403ef90c42e9fa585ec1605019559570296f0fd860804b5e1820780f0015909402092eb09e7c981a503819060469466503030,
  0xb72bab76bbb79ec3c4cf738a8b941cb80876c9bb48020002e2b8c1c002f304c2608d5956801bb2e98faf200825bd26215037026f96682f5ec1b054459f19709c100200d0701f58c4199c3103e7e0b02b,
  0x5b8876c9bb48021002a5bbaea00ee900aeb08d5abc801bb01309af4096ed566f08faef0927c0340f9883f026f958c080dc1f0184abed5c6682c0bd610317b05554ba162b9ee694928ae2b9b6d6e2c2a7,
  0xbed5c0b1610317b0555458a524a0f1274cf500f7084e43a5f5084008faea00ee900aeb08d5abc801bb01309af4094249f00d03e620fc09be5630203707c0612afb5719a0b02f5840c5ec155516294928,
  0x11419025630dd9a0be7c020060341f9f95c0b161081a3085123f1c5710a807c00ba80300824bad5a006ecba6f2bd0130982309559bc2eebbe3ebcc2002662be59a0bc0f129a39f00d0fd630203707c06,
  0x948b0a9c2c0ad6168eb8b6c05b72b958954b76baba128b7abbb9decb98f33c4cf738f92a2e5072e021db2489206ee073f41c002e9006ea00ef2bd0130995a08eec00824bac25bb40f9884a0fef9bed57,
  0x4c52994962570fd834623ca074a021002aeabc20002a5bcef2bd01309802bac25bb801ba80308eedbb2e9566f08faef0901f56c3103e621283fbe6fb55c45064379fa7c038540259a0bd7b06e4b58c15,
  0xaa5cdab561aa8f2aae0d812ac3f4673a5bc8287c08000bcc24baeea00803ba559bcaf404c2509a3ebbc0108eecbc0cf03e620fef9024f1738f30704abed571141907d5b0c5776682f54c545ec1b92d2e,
  0xa940108eecba803bcaf409813ba5598faeebbc02092ebbc2edbcc250700f9884a0fef9bed571141907d5b0c5770259a0bd531517b06e4b4b9314a56394ab2ac6b09f0b0a9c203ccf133dce086a828405,
  0x424baeea00803bcaf404c2608eecba6f30941c03e621283fbe6fb571571141907d5b0c5770259a0bd531517b06e4b4b9314a5639f103400a183467362043a5bc2c47c82822002ed731ca7146608400,
  0x802140c22584055895c4a0fd7a60d1880f002f3092ecbaeea0080308ee9bcaf404c250982003e62128540def908409669030703fbed571141907d5b0c5770bd535ec1b92d2e4c52940022834fd08800,
  0x1081c042410341c002e9564250c4270b66768c41070008faf3bd025ba803bc82604ee900824bac0108eec02662be59a0bd7b06e521167c2c0371500f0fc4a58efb55c1907d5b92c310717754d294c52e,
  0xaea00403bb6f00942403e4a9884b5b28760688be6fb55c096682f1167c2c0ee39e8f6668aa25a36c1b14b41f002f3ba4238faf404c2509aea00ef20080f92a6212d8105009be59a0bd7b06c159f03f,
  0x7a4cf7dc2281c6f1c92e70022000221bc726f8220020d81c62088008fae9bcaf404c260942300824baeec006ea00c0998af96682f5840f5ec15949630140c5a9544a0200023eba423bbeeebd01309af2,
  0x4c2509af200aea00c1c03e4a9884bbe6fb55e94a4e929f0b0a9da6025636682f5840c5ec159382707d6c0215b0c4203f4220880000aea00ef2bd01309423ba63ebbc2602662be59a40c0f9282f9f0b0,
  0xbb41c03e4a9884bbe6fb55e94a4e929f0b0a9da6025636682f5840c5ec159382707c20604220cde9714dd08000bcaf404c2509959bc23ebbc0998af93c4cf738330015a566e9092eb006a5bb0238faf4,
  0x80db089c50cc0500024bb2eb00aea00403bcaf404c2609423ba55a566f002662be59a40c0f9284b5b00856c316042f3e4db54dd82c8f17802200159ba424bac01a96ec08e3ebd01309426bc802ba803,
  0x3f4227843f10863275c808000bd01309426bc802ba803bb6ee03e4a9884bbe67c715e22741c0023eba423bd01309426bc802092eb006ecba803bb40f92a6212d81026f96682f5ec155841c58c0503154,
  0x6067c2c1e10416cbedd878157364b23b9ef4e822002f404c2509aed98a7c0fc42720102a81000002ba8038f959bcaf404c2609423ba6eebb40502662be59a0b0270bd7b0557803e4a12d819f0db07103,
  0x2662be59a0b0270bd7b0557803e4a12c459f0b05b008b195bb1c3168d53278b24a5e93b0e66c0360023e566e9bd0130982508c01baaf200803bcd5a02662be59a3f5030142c09c2f5ec155e00f9284b,
  0x8c8c30e000a96a75213f8b03800002ba803ba6f2bd0130982508eedbc00998af9668fd40c0f9284b60422b2ac9b20360fc1079c2200002baa3e566f204c2600403bb823bb2ebbbee9096f45682408005,
  0x55d5ba22930c69254e7e6992e2c92928e8f8368ca2a890e0e43b1f701400a96ecbae3e00aea00ee9bcaf404c2608c240940998af96682f03e4a12da39f00e5ec1593a522c2a76c1b947c798147c0e22d,
  0x738f404800a96f404c2609559006eebaaf20080308c24baeefba6ec56aedbc23e0800502662be59a0b0270bd7b05578a500f9284b6041494a7c2c2a740d003f4223c49d33c127843f0ed6cbedd602287,
  0x730a30400004c2509af2008038faeebd2ea03e4a9884b60409be67c0141c349d2274120fc1061cdd01400bc2edbbaf404c2509af200aea00e3e564050700f92a6212d8134809be5d29f09db2ac9b2036,
  0x9f8a3be6fb55cdd0427c0399a0bd7b0564ea5a95a4e922c2a7699e927c1f414120023eba424bb2eb56af200aea00403bd0130982508eed0140965e620fc0f9284b5b00856c31604149483b9faf907033,
  0xa2805025970fd6ca1d81a2289be59a0bda30215b0c4149483b9f8a37081249d1f6cdb02c812002a58fae9092ecbad5abc802ba80100ef404c26094230140965e620fc0f9284b5b00856c31604149483b,
  0x8fae9092ecbad5abc802ba80100ef4094230981304005025979883f03e4a12d6c0215b0c581052f96681236cf95dc120023ebb2ebba6efbb80108ef0bd013096f200aea00eed0982456a8b03e4a9884b,
  0x92ecbad5a00aea00403bcaf404c2609423ba6f3bb41002662be59a40c0565c3f03e4a12d6c0215b0c581052520ee7e9f00e0bd7b0564ebed572c2a7049e1761e017cd8364ee7126b7bd454b67004800,
  0x8368a36e8975c3804000092ecbaeef00aea00ef2bd01309ae9566f08faf309423048f10400998af966903015970fc0f9284b762fb55d8137445340cf0bd7b948e43a5f4481ac1cdf76a8f907000a963e,
  0xbd023ba5590955a04c26bb6f0070123c41002662be59a40c0565c3f03e4a12dd85b00856c31604149483b9f8a3bed5737696a5693a4a7c2c2a769a87a202f5ec156f0ba7012e2c9bba3c300b100a3178,
  0x9a3e5edb36a0e403c0004ef40942608e3e5edbf6b8e402400bd013ba42508eeabc80200c2409a62be4450259a0bc0f9284b015970fefb55c1c040e74a5b301400bbeeea963e092ecbac0100aea00ef2,
  0x5e8e76edbd2d410002f309413bd02309ae98f959bc8020142f03c091dc735ec1bbe1b76ac313901009c305ea7b39d2f6ec100023ebcc0504c26bc81b055b84d66499ef913042bec100002504ef409023,
  0xc42b9059c038349381c00005bc80208c24bb2eb9ed2f56dbd2e4120023ebcc2509813bd2e9568020040508c24bb2eb566f20bc0903d219497b06c15be0070402c9ed6114d2f0c96795c430ae6756c27,
  0xbc8020155904c2608c24bb15a006eb04157be02f03ce706409486525ec1b0542c9ec530c81c09e646742b56e670204259c1f0023e09813bd005bac2508eecba6f20082400eea9ee520c8535ec1557412,
  0x141309801bac2f5ec1b056f80240f041211cc7755ce707db76ac313915b020200c1b84d66499c4c109670400056823bb2e9bc80201424bac3156c0894a7b4bc326ee570b4200023ebcc25bd2e9ba803,
  0x7da572142b3de026b4810ec00564250142909dbb6f12f0e000bbadb0d800bac24009610cc0000af29ec220023e07c200015abbaef09023098af384e26a01f002f3096f4baaf200803ba63e08c24bb15a,
  0xaf38f825014239ec295ec270e0e9391f46b0734841c6a81c0002604ef4bc802ba559bc2ef56af38f825016ec092eb08ef8340cf3c4f30c27b040295ec2701cb30e0e9391f46b073485aa7d6523e432,
  0x2a5a9edfb86e27aae3b90400002504ef40155abb959bc2efbaaf200803bce3e09023098309ec47042f80a57b270f133cd00ed570641c3a07f39dfa7d0e46c1b24b91b659cf3dc3b0002604ef4566f2,
  0x5f95706427574460c55b0195c040b70340806251030b844956419c33e4db7b4ee201bd120008faf3016f200803ba81309a7b14c1b056410380d93a500dc5498c46002efb7045002f0b7442002edb7841,
  0x574300a57b1183156c060ec1f102deb7561b6edc9ec47678480f43a5c048002e908eecbc805bb802baeef09413bd2f08f9590902656aea00eed0a43bbe01f102de5eedd0c161b6edc6783c0567b11c53,
  0x568b31300009813bd159baaf200803096e908eecbad5a090309ec10be0295ec2755d5d064460c55b2dc484b9b46f4e712000016eebbef0bb63ebaee904ef40955908eecbaaf2008240980355ef806427,
  0x624893cdd2749e002ed721c729c9d00081214871a881002ed71887002ed71485002ed710810000510c6e002f2be46c0000511c5f0000514c5e0015a01c550015a0285200023095ac138008f8e413400,
  0xbec6e0fc812789f28cdf9ea480ac17974df000221785fbd8a82a8ba02cc3940370109d9146436cd437c00bb5c235000ba803938c300002bca412e8008f8142a8008f8152a000ba43128c00bc97a27c00,
  0x11448130381344e37ce0384e23dcfc28c3b002ecbac2408d5a56da92dcfc0002669cf700005484e2000050f0e1000260919e38000120521543bbe020102f1106f5108300cc36114221785fbdaf71b04b,
  0xbd8a8bdd120180d47c6e4812607a660f43a49d28000035c127000135f9260000511120000015ad1f002ec08c2557512002ebbb02408d5b37c000143912000bc6f5bdef804030080220cc360ec4010442,
  0x7a660f43a4d8c34fe610c94052152550dc52000bb5c755000bb5c154800374a621d4800003baa475000008d984fc0000eea00af292936002ec08c25579350015a0212d002f1380e13dca337c480eef5,
  0x3dca337c0d0184847d20bd4a84981e1baf69983abdd3f0f5360c92d5014857954370db7a1e34196b002ee5689c57800ba6f03cd54002f1380e13dca337d2d1203bbd6f62a2f7149350180d47c6e48126,
  0x5e5800002604e635d80009823659740002366d6b002ebbb02309252520000eef1bd6f62a0e0384483dca337d28149484d5540180d47c6e4812607a660f43a30d6b77ddc29928001281483b4d6f1380e1,
  0x2ea60d870013617c3bbdd825d0524d58728c2b5d9802a9800013617cdf4fc061b98561c0000c015a985002ec08e54608004a03bbc6f52a0370d04f141485ac4828d265d1760782b2a98060400bd025,
  0x695a6000236b5a5002eb0915f69000bac2495da3000dbbc6f5bdd9a3599b0e0121344e67000bcce839cee7e99b002eb00824bca4066800774d457999001593d9970013617d1249c066580000c015b16c,
  0xdf0caf1bd6f76ec2a4e9bf131a51351b8313a0015a2ddbf002f503c094e8776ce104e80037d2dbc5a3691a61300f024e26ec00bc6f7699ad831b3698000152f6cc00095bc6b40037ef1bd6f7134b5,
  0x749e000005159dd0013617ef1bd4a84981e30ef6bdd800c9872a97628cdf4b56c6586e985bb740dd36dd26000077152551d20008778d54740001483b4d4aa5d8a317ef1bd59729906664dc6713a405bb,
  0xb1286b16697a800015347a00008daa79c00bac249e1e50000300af2ba957788001480b909e1001360caf1bd4a861c5f30c3bbdaf728cdf9859614935781d065ca6419d23719c4053a670004d85f374db,
  0x56423bb15a0163e02827574b12ee4a4bea775925811f5429eb38cc030a2e300001e0896d5eb00159090266d40f0a5b5002a501559a9d252ee728b10a42800bc802ba8030164a7584775800a96a7a1285,
  0x2a5016f2ba80300824bac2508eec56aeebb6e95663ebc2ef02827574bb030295864a11d5707ea7a02bfa06c0a0ac1a0ec27a8f33c4cf3c8d02c4c036ec366ec58aa2c8ac9826000a96f200aea00c25,
  0x65ded748d71a19b750c06b5ee2c5e8804b100005495ee0010165ce179536bc6f5bdcdc36cd666cc06b50a6cde81a2107b400bc6f76b60c6cd0a000e1521360c9e5bc6f5bdc4d3b04e79c2a7a1a3260c0,
  0x55d5f064089f95b0c5f7001280eef760034141826705260000bb0239599c0003bbc6f52a2f74d8c317d2607980385dd5203261caa671e17891249c0e11a42780b174180001e0385484d8327945fbc6f7,
  0x942604ef456424baef2006ec014230e4295ec1b09d5b5e8060c162958430e99866000ba424bb2eb08c05004030e43c060199fa510c43d0e95b6600610d6a5a800baaf20080356823092ecbaee90280c,
  0xe5621104394c3c038297dc275a9980c67e0515701d5fae17bae6db2c015be43a69d7eb72ba07addaed79b78107b0b72cc9c33cd073cf8744a67e9ff485bc6b0e42dc00564250a4272d8bb6f1fa002f3,
  0x7dc275a9980c67e0515701e7a57eb85eeb9b6c392c00658a5310cb7958309ec4b69edcaeaddaeede7b09c33dcf3e0f974cb700024baeea00803ba559006ecbc82604ef0bd2ed56aeebbc05094238f806,
  0x3e2f90f43a69da19297cb72ba07addaed79b78100c1ec2cc9c3c4cf73cf90e0e93912c7d83900001bb00558d6610cf80002504ef4092ebba803ba5590040508eecbc80209af0bb55abba3ebbc3c03829,
  0xeef6bdd485d03a67052031120cc2a690394b43c0e400bac02bc9500f00004c05092ebba426bc80200eea096f4bb55abb959bc2efbce3e0f00e0a5f70e4b05ec275a95701d5fae2dbae5980c67e050b7,
  0x812055fa031e0896d478000688306a5f800bbcd05e400bbe3e33d6a002ed715504167d57c00bb5c5718ad54000bb023570f80015a2e0e40003bbc6f5bd8df9992d1b96c2dc006053617ef1bd4a830d80,
  0x7a0787d8ff1e0008f8e33fc00bb478718ff1e0003fc5d1720c3fc00016f200803ba42504ef409a3e56aeebaa4a11e051a17e832037ae0d1a5043fe0e5edc01f8152bde95fcdc3fc00ba559bc0f33c5e3,
  0x805bb42759dd6bec085755b0383140a419f83015a42728ad158008f8d234800385a3bc6f5078b70aca354c3b9f4e414af73e16c794a830c0c0cd12789874d9d057d972b5015a97966cc06b5b37b8bb,
  0xc161ae2dbae6dcaeaddaeede7b01f002f30942604ef48faed092eb9e01f5ec1e06e7d998ad72821198fb196574080f024e61de081940056825014b22e1ba7cd3440800564015682508c24bb2ebba6f2,
  0x5e4c03a0e77d9fb46cfa002f33a0e80000cbc4333e82b14af73e0a354de24d8c06b5b37ba041948830000374fb3ea0e1940009413bd15909a3e01402092ebbbaefbc2ed0a57b078f69e19e1581f10c65,
  0xe5814d83217ef1bd4a84981e2dca361caa5d87836cfa409de57878002ed70d0200039605360c85fbc6f52a126078b728d872a9761e03b9f4c303033385a33e8db3482b54ce45b1e5149e265cad07d54,
  0x385e50ee7d30c0c0cc52bdd12788a2348dd36dde65cad4041f55179758fa300b26cdee2ede8812057ac667da0e134884d01f00026701340015a094092e0b26e8b2000e839df47ed1b3e800568a228800,
  0x30c3bbde7d1480c788332dca35d8e17941f7415f65cad405545a9797659b288c07b9ad07c00bcce9300001e0bd391eb026046cca2001f680cff1e0001e039605360c85fbc6f52a126078b728d872a976,
  0x1e55b001970e9e52aaf1bd41e0eef6bdd2a66c78788671a86b784a34189f4e923002f10244e1319b788e9002f1bd6f76b44e1344e002f1bd6f7301ee48dad2dc000e5814d832bc6f52a1872a85f4981e,
  0x7ae421e0ad070000955a092eb08eec5740801a575702a02000605366cd970e432bc6f52a1872a85f4981e30c3bbdc52785bb4d4a3419e804a0540561001970eef1bd6f6bdde2784a34189f406047ee05,
  0x66cb76cd617ed12020773980e37e0528c68162427a4ad370784292c1a0000e5814d8327419707d800e9e5bc6f52a1872a85f4981e30c3bbdd545a979760b73a5b348d5b585120700e2ec08404df810a3,
  0x1605b28827002a556423bb15a0282909ea754d5c2e26e309448440a0001309aed98dc2418bb0001c07d800e9e508040bc441bd4424a0450d8330e5814d8327410165ca861caa17d26078c30eef7750e9,
  0xa5e15b1a316d062dc2a2611d2c8ecaddad58427002edad8b2002f0ad498002efad05b002eeacc290003a794d640597080aabc6f50793617c3bbdd120200e37ca3908ad0282a68cb26cde8261852de05,
  0xcd0109de2154a67856c28d062dd3a0a46a370782ed2a4b1306b6057a01c0023e34c290001c07d800e9e508040bc441bd4424a0450d8330e5814d832740a861caa17d26078c30eef71a0d7358bb09c55,
  0x30d800eef6bdde2155e15b0a3418b727d99404400244e13055001b37a20510000baaf200803374a655c270001f6003a794200e5814d832bc6f52a1872a85f4981e30d280eef774197070401044211436,
  0xe9e50803bbc4091387f390fa1a1790ac0a1a800095ba1a0004059707039605360caf1bd4a861c5f498db07d800eaf728d0637d99020400244e1305b0019707039605360caf1bd4a861c5f498db2a81e,
  0x61c2765c5f498db3481f6003a794202a81e0eef74045b5d9e144808038df908ad1a9b37a0401980a8387e7a5f55504d81134220080003a79420bc6f54a8e73e8ee7d9791340a2602a02800091b026000,
  0x4a03bbdc080cc0a0d8a9030401153516c4211866104a3419ec665791a86b1f84e048080012a4ae061f800698fa1a800bb6bb19800bc2ba16c00bbeb910000bbab80280015581bc6f52a0c3070394d832,
  0x70db021027795e0200007039605360caf1bd4a861c5f498db30d80bdd9709c55020c02dce86b5d60e1b31ed018320e1a40800055606f1bd4a830c1c0e5360c98709d9717d2636cd207d800e9e5080aa,
  0x5383600002bca4c09c000eef74d5121481f0003bbc6f5bdaf74a008179200d4514d80a6704f120520481c4480602000bb0015881c00002bca4b04800bac010096802800bc6f52a1814d85f498390c987,
  0xbc43617c400206c0eef5bd8a847c6e0fd826583496c0c106452a81e9a26628c4100003ba95610400179200e03910000004025b8390000515c380005278af52a136088370a827690aa0640c0d836002eb,
  0xf052788190ec1837ca30206c9a0371093612ca80e18717c4130c1f119e02c5d0114004d85f49d850fc42002ea5fc410005207c08bc6f74b40d018f80d84b104376596c0fc360001f01852bdcf80352d,
  0xf0a30601911a680e0373853630c5f12c4161c421143f139977b41475954050000163e092ebbb6eabc80200e7805c1492847be55f36c560fdc1374a655c140013617dd036d0277d54138000daf1bd6f6,
  0xba80200d5a55d86984070c82b9e846000015b445000015bc3c000140ec081b27dbc6f5078a80e0374d84117c38000140ec081b27dbc6f5078a84d85f178410d80007c081b03bbc6f5bd8a8149e20d8df,
  0x7c060352d0d808150380503b1b27dbc6f50799cbda449e4aa11832128221442a0605511800bac248fc55002f26185100036020540503b1b19c9f6f1bd6f6bde5a1143f0a8466681811800bc84611800,
  0x902604d7507c00ba42e05000bc6f5bd8080d8540f0120505e020000d808150380501f1b03bbc6f5bd8a837e5028c0e9701400036020540e0140ec6c9f41fbc6f5bd80d0f0460fc5f12051794180f000,
  0x2b5021803c0f000bb5cb0f00004c265dc3b002ec594360000837c14bd6f60485e2a02e12c6c9405f28c5202efb93c3607838104110de7e04400bcc1104400098135e038002ec598360002604e640b800,
  0x9fa68168100b1124b83b0f1541196a155793e8574905b4c60d3f5d976c641680061dd87805b0000807d79154460b8567ed311e5878144e2b857001541185581056002f03c855002f0564f11180008550,
  0x2011788df052f52a01f062f60485e0b86c93e500303312c5f28c36168373844161c60139e00a8ad54153550465a85516ca249036000246746000008030140cde2bd4a807c190605e0b84b1b05fbd8a3,
  0x2efa207e002eea1c7b002f0a246a002eda28690000817814bd4a80b83f7881f0641812c6c17ca3550461545b0de7e9a00e041124b9311912983466000fd765db19064000465504161dd6760db16c00,
  0x4400564f51a800ba5031a400bb5cc12400014490d800045dd37c1428c5413cf704800020df052f52a01fbd81217c5e9402e1b04b045e20624f030330d83f199500f28b0dce11a5875b0601a87b1f811,
  0x2a2f699c5b000114b4120000837c14bd4a804936178110b84b04400020111b836774df052f52a01f28c5e9fc2e1b054bec4161c5b7881e2a84e9fa682b810350494b93236cd619c6b1a5d81aa0e7f8e7,
  0xcd2e49057084d419ca027c41002ed7209f000035c8880001212d6c0fc6e5006c1785f28c5bbd47b1f81a788881481d96a610b47e002ea5f088002f30681a000081785f106670747e002e90bc7b00008,
  0x1700009023bb2f2ba80300801bac05bb41309a52929680d04471e640fcb1002a5a9e8ea3e6aa40ad00024680a2000120201112d402a96c0fc6e178881b05f9f80b788420680407c410604e9a0ae1ec10,
  0xd400092ed0080304c26016f2ba975710340d64a93a6411ef95fd5005e7d0d40008eecbcc1309af0baaefbb801bac05092ed566523d8da1745c2c4530ca64675c4a2a890d183a228759c430fda0720f5,
  0x9af2ba405092ed00d5a08d59712520d24a11d7f9e01760c1d938af2b43e172a767d9d0d6f94b9c55410319c6b760430fd246824f771c88102b164a07ed70398792ce057be6b1611a6a90f41e139c538,
  0x2de1130a62e9d2370db3583555046154567ee0c224e61e44d79c5843c5d44e1d8ec8e0780056507174000fa318a85816000244581722016000ba517170005650916000a96a70f800a96ee00aecbaeea,
  0x78842659e0010330d5d21ac672156a158782241e001593d06b00011021bf2a1e5370d6280351196a1545666c898387819c350001104808178605b06e2882b051402a83b54dbf13af5078a8794202205f,
  0x1b05f115cd0305a0cc6610400020120681f064179fc5b99c1d0d6480380c0ec0e00002bc9580ec0000ef4ba9550d400048080444b1b05e17d6c5006e0fcaa1f841384a2180140aef50ed531392e4901e,
  0x681f0645e9fc1e0dc5f28e7e104d4408ae10400020a37881a07c190783705c6c9a0104c52e052f59f85e9fc4b550461052415e003b0e610841000246c842000080496a118147881a17a7f078540dc4b,
  0x16a04808623ac581751386a734e40e002ec5905a0000804811034350401a9fc1f1b1541185515d9b4920d19057000120401e4c52e1503712c6c1785f0f02121c4519c691883f4909f8106a10800021e2,
  0x564280a0008f81605800020121481f9fc1702e48944aa0cc00020110481e1503712c6c1785f7881a07e7f080170640e28c141067e9a0d603410448356fd2e4c4db109541196a15d9b0cc0c010450fd24,
  0x8c26095ae220002a2f51ec524d4790f8288d07e2d1a521c008f8e51f8008f8b01e400bd47b14935314c732c6b1e000bd18f1ac00044c6108ca15c66002f404d9415c00568c810800bac02bc94f10400,
  0x112a01606af57887b1493503406910330001204408078540dc4b1b05e17c0e14afb0fc332a01606af50a07b9f5359681703406668419f82a0b659984661e0876fcb93b4882387e03800099b823800,
  0x5ac3491a7f07c197887814a5c99ca247cb56fcb9104f01f88846c8752d494fa3a21c000203821d0c42e3d2b4af21c00ba5192bc00ba98d2b40004d8b21c00471221f87e0002608c246a07e002f33a841,
  0x381e0dc5f0cc1f0803e0e05e9fc5412c6c03406910aa0667a7882b0a85216ef51ed6b970340b6461987821e342d1bd6951b1e00002012044060783717c0d03a442a84b9e8330e02b1505e16ef51ec6c,
  0x9a1120b45e9fc0c0a05416d6b0d24912c3c288200f8ff46d1c1f2348bc42330912b4b000013628ad000bd1a0e21f0ad1587c000246d0ad000872b4e43888821c0008c246a4ad000236bc870000804412,
  0x288200f83821cff46d1c2c07c338cd2c4e72d04252d498c4b59d85d4308c87e1a1887c002f264cb5000ad2c90c2d00004d952c800091b62c400048080447b1e135149e20381e0dc5f0cc1f060352a86c,
  0x383717c3399c411e13512e7f0f0465505b0d4aa0e0b452d499ccb52308c001594208c00012020111ec784d4527880e0783717c3307c180d4aa1b2684482d12c5e9fc540f16a119540302816d6b0d249,
  0x99d6b4d4341480c0f1e244a49550465a979062680b47c6fc413bc7e808dd3788c338af450cc2c27586d0c39c8b7d0b48b4700f000091b12d000ba98c2c000048080447c6fc7b0a01e1506c5ac5e2887e,
  0x6927f030784d4101b04b115244c52e52d494fa3a1f8000450d108ad1f0000201f0803e0e2341710d2c070000b62f9be1040004811020780d4aa0381e0dc5f0cc1f0803e0e05e9fc5412c6c0a07b2885b]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x6900b0300478912115350fc100b05a6fd2e4c5240d0411c0ce1f07e2b50e8cc828c45d08481578465a9799cd394f219038000488127881001541a42108400048080f2f5078541785b0383717c330e02b,
  0x1782e069e2148a8bd47b078e117c160ac336727d0c8179699a0a82a0002668833000135f42b000240999f07800020120445e17c6c12c1e0dc540383307e7f0e0200f8780d4aa0f2f5bd85b28c2b9f860,
  0x27800568c423000ba51522c00bccda1f8008f8d51f000bb6d01e000bc2cf1c000bbece18000bbacd1680000d7112c000200e1782e069e2148a8bd47b078e10583c1403467041000136243c000080480e,
  0xac4e22c1d069e2148a8bd47b4d40d0ec66288a927866002eabd1922a400bc99128800044081045f0385e0b81a788522a2f51ed350184b298ab034160eca9078e15d8af22cb22d48c27a2522c000154a,
  0x788522a2f51ed350184b034160ec5a180e10f0701e11f1b8280ad760c9400744e9847c1f8ab299d21988c175142c93851e1ab445957a198708b074000153b22c0004408048415000e1781e3845f0b816,
  0x1e2d1b4833000110201d0385e078e117c2e0582bb68410cc4b069e2148a8bd47b4d406138790f859b4ed40cc00b56d616400bb2d7138008fad812c0008ed910400044080482a0385e0783a1045f0b81a,
  0x7400044080cc1d0385e0b81a788522a2f51ed350181e3845f0351f1b82a0e8284fc165d8b215caf4509e0ec06002eabc9900ec00044080cc0e1782e069e2148a8bd47b4d40d0583b16860078e10f070,
  0x5816000080181d04412078162a81f0d41903428100390b83f05800bc9840a000bc9880780003837074000387b0a04f140345ac1a000064d80e000081780e0b8a8069e20cc062301d1ac9e01800bc98e,
  0xd42a000270440d034000641d0182709c0007c120441d06808018282a8190d40d100390b86e0fc510640005af60a0000680807c1f00006088220000e068080186c0f42e0292007800058a806800bd41a,
  0x1044b139ea578465a9cf738a10e400bb6c213800bb68312c00bc2c110400bc28210000bbec00f000bbe810ec00bbabf0e800bba800e400bb00158c37002ee568bf0d4000803e0cc0007c200800003412,
  0xe8374fa38508219cc461aa6d0ec000341d0641f4d668148187883c0000e05811081480f4420d45b5ad20040376fc3a392330ec00568c90e80003819074205203d1206e150370702b5d0390e83b0f040,
  0x2766a374210001f1196a5e5f4100000180e0741f0a054144104c54b4813e8e142084819cc4008400bbef334440000025cc3d000190440e07420108355203d0e43b28d760f14b041bf4c6311e8821fe33,
  0x91601380009c11074062b041184a73504b1204b002eb0096912c00bb5c9104000740e0a00607c12058110802a0ec341083528c143dc3c150106fe311e9292084c1fc510f63339c3a0844550a2d13440,
  0x15446084420d5bf041350f05278912062661b850768883f8ac134ff89e2d25857000054cc500000e0440d04808080270ec341083512e6d859bf2f0104d43c1483a44a170b4fe19c4e9be183383b002eb,
  0xe34720214c008faf309413bd2f200aea00c26016e90bd7b06c157d5511be4a759c011c5310c3177e6741447000110801f020420d4520e9e28cce720cb10e8000880d07c280181d09c110582a0803b,
  0xaea00c01092ebbe0d066d572cc2f02521948731d47601ccf3ce03808473e5b76ac311bc539283259e5704c2d04c008faf30942604ef4ba402bc8050904410c2f5ec1b056f899c309ed7a4bce76c813,
  0x3419b55c072cc0903d211cc7504e5238df86ac2c3e67b7d8324956700400ba55abaaf200eef09023bb00500801baef83419b55cb30bc0901d21948134956859c3204c00bc2ec0155abbc2309ae98faf2,
  0x220801e07427044420d4554026d124ac00c0004422034200a8420d4210ed541185515e310e935040012084c8cde22689b3762600800ba6eebbeea00d5a092ec8f82309af200805006ebbe02f270cf,
  0x680801820231e20611225c8f250420d63300d350f0a30b6661385413c0c2f42e0f63451403000110802a0d4428cc10208862240301cdd3f40f88403002f33600f000270441e0760e834ac5506912407,
  0x581f0cc206fcbc041350f05228de244818998540e4500b8884784d6d63239d148c0030000d07c1109c1e0a020058350088c78912060036fcbc0403c28d1499a321404d220020001107c0d078280480e,
  0x890150000d078280480e068060582a0201f0cc2000c024d43c148a3789120602d9984e1b85413c390300a0b83d21d1e134ff2c4e738a301a145392348f01304c000154c04c00044270341e0a00e06808,
  0x1380c0b038040030848021a338ba35244be2c4e61dc243004d8de365353916c3748024000256e424000220801300c07155f012c210002a07c160407b3b8e73f0981341b0000d4491444c5d788fd03cfe,
  0x3b88206e3943c1b0000d02012038160791204d13175e21ec2d4504e6900c0541b0904f0d05b0dd20054000cc20038130407b09131224e08d5221c8fc090000682204833080270201f03816078131eda4,
  0xbb5ca0c400038330801344c5d040300d021200868b90f25424090000181e04412088200cc0a1201344c2c0407b00c370bce4011a443e2e20007155009b830002ec08e530bc000342a44913175e2040e8,
  0x9c110881e0391244c5d788dd3f40f88495890ac0c5545a855869d34e48a8881b0000d0640e0582a074270441e4481344c5d78810055761513116d2006c24374fd03ddb766212b0315aa1a7393705400,
  0x220380804811151131742c1ed0f139a40100c090325202f120320000e08806044340c900799e429c320000e078340c84b0c43200022039541196a1561a4e48a88832000120783f12845090000342a,
  0x6d120c9130d4104c43d4a424084e42022e084000440e0883308013041311502c0102f0d0351543a4a424084e42022e0d40001811799e429c3a0000e04420150130400312c9d7c1290d4005202f1202f,
  0x28d761501b4483244c351eda404131175e200c304903a2180719456402140c000068080880e074190cc200442a28d7604c104c42c0e0038ce2e170c13ae370e8000340e07419018330801528d7615013,
  0xe0038ce2e304ee3ae2a084000cc200881304003208869ac0715407000220341d0640e449e204c2c0405d44c1528d761501b0c8210d02f0c0e82083a054000480d074190382a088330843404c2c0bc15,
  0x18435000225505589832002e9460210001209c110cc2007c08010131eda4055e200e33084cc305118d43039c842c4040001a020220cc20058130b0388c22a3b0300001a020220442a0cc20055e204c2c,
  0x489ae8108608c0005829371f501c000881f0a83308011055e204c2c00c2f010dd03cd766e310c0c101000038220cc205204804c2c5d0104c42f0540701116084329ac354a40400033520480e6155489f,
  0xe0039ae1512cee3726d9aa11244230001a0200d07c2a080160cc22038060103405512788130b03800cdd3f40f35d9b8c2310c0c0134ec2440784d545a855015d50140001423014000942608df47d921,
  0x84000580e300ec54407000010040008c46004010001a020220a83308016038050101504c2c0e0035516a006308c4303004d3b093545f901c63894010001a020220382a058200cc0501034055e204c2c,
  0xe0db3480501034055e2040030866b12e113b8829b5f1244698b407004000682a07c22020330800104c2c0e0db3480501015788101ec03550555e4078c0e83b8e720a2d101fb26071440b10c91108633,
  0x33229350dc01c00568a401c000381e068080581d080270040b9fd20148370d0130404c00c460104b105f02940500001004000cc1605405004460121500400bccd9010000381a020220a8330800104c2c,
  0x15579768ac295f98384d3fe308b5414dde68641523401000330801304003200868ce2e50c15000220180e0781a020330801109c1d0580102e7f480520dc340284804c101302c0e0030084b7c26d29407,
  0x448180b6661385413c391400c0b8880243d134ff478682d07439c8e430028b145008000fa2a8c10c00800068080481e0881f0741109c160a833080060080304c100045202c4c9fd200dc45014075796a,
  0xe0780d04406074220680809c1f02e7f48055119da2b0a55a8524d410131bf7e4374791c8382c0e179550e61f5ff83c6d00c000440d078280480e068060582a07c0800433081bf041350f05228de2,
  0x881e0a00e0641d0e02c0f0a3998361502b0140007c0d0881a0201e0181d04427038160a9791556a119541480b4d67f0402c481bf1303802837768ac295f9134ff4711e00e07370db7f20b3886d83c03,
  0x252238a0b83c6d024000881f0180e5e455521d50d009000270440607428068080780e0882a0581f00de20600515446550ac7686e4802e99ca30503c04131490562020236cfb81cec3989801c0006808,
  0xde20600515446031da1b9207982e0fc0c0001f0582a0880807419038558396a7e4713fc4d5e5540240b6d4b17fca31b5764c60783c7d0300007c0e39a074891c5200b0001f0582a03979550dc36dfc,
  0x7ec712d1b50b5bf5d8b1151293ede601c000880d07c1107828038060741a0582a0200378818015121544655007031bf0403c28c2d9986e15039141da0b8884784d3fcb40240b01c000881f0740606808,
  0x375791199b06005550a30503c0401b4c631160c6264eb6927444405000220341a020190181d01c03448551182e5d9203f9da024000880d07c2a0441d064080380600d12789791544601ce83b8e766c40,
  0x2454154460140716cac481da014000341f0a828058330801e0740e044010180700de2375791199b061125a8540166616cfd06d2074e31190343184a0f4070001f0780e0cc20044010a8121500700de2,
  0x81e0a26d26490248c60b920028480ac175d8a37680587e2236e204404e690ae1edf24d4879991e0e407002e9410050001f038110782800de206009150056fc100f26628c03000220381609c110181d,
  0x2b049769d718805000190181a020030781d0b920028480ad7601c090144975c620140000433008200a80307a6d2649024a1f36c62880850c5430240007c1906811004330181d0a8220201209c030800d,
  0x28c4f0d2665d02c02c0007c190740606808078280882e4800a1202b05d7628c395d2660b009000060680809c030740e0442e4800a120ac12d990d0a0070070001a0202704403078060742e4800a12005,
  0x28c0a01407024044d4871491e788b103ce77c00400019044010cc160741203427008030800b01404104079b4c65d87b041a40b5122944c7c0040001f0641d0181a0200e078280882e4800a1202b05d76,
  0x3dda01c00078020800500c04040313f5f027d29028000182700c1d03811028482b04b350342801c024000341e0a00507d3599852061e201c000100e150050001a074190180d0201f008030802e5d920,
  0x140005008068380200002c220b01400007050130000c038044c4100000b0400c0000b0783c02c0001ca302c000581e0880d0100200c200142809c060745b48007040090c40a401121484c091f0984a5,
  0x781d02c0700c0e0040403010124690146a12c095193d49273004000781d02c1109c010341304833030070202a0100200c20018050a0491a66d028c63309224099449a4848521311136c247c2201440f,
  0x4050102000c027c001000050304c0140001427004a5004000140d448050000402c0a014000041109cac01000]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.refute 10 10 1023 63 728 86 0xff02a5be2480000000000000000000000000000000000000000000000000006296b892000000000000000000000000000000000000000000000000000000000000000000000000362480000e892000000000000000000000000000000d8920000062480000000002a58a248000000000000000000000000000000000000000000000000000000000520000000000000000002a5b224aea96f8920000362480000000000000000000000000e5360010410048002ffeb80a482000000080000a30002ad00f478037800000008040000000a0100c000ba00010fffae00fa113126db3d8fff57179eff9bffde11dd8fffeb5601fcbe6000c25601acfc0000ff8e0000000000bbff0000000000484601802000000189de139380000000001c4a700024a922580000000493da68c31a58083b7c700d69ff001c0416de7980000dc0c16d6388004c2000004a6987183000042487187987e2e0a9862000010e3e0a9210000030e280eda720000301134f1828c16001b5db430ff7800e4bb59b56280007bf5bf3dfdfe00846048c700012a060812a30e947560973300000150 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
