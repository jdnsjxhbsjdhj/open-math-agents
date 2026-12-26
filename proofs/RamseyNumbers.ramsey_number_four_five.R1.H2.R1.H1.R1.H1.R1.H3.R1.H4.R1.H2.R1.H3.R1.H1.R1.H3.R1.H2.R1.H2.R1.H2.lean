import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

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
  0x86b3983306e6ff3bc004e88df1c2380008dd39237c6f0013a21a43586a00273c6e8690d0004e79c804c098009cf3900a0140011b8014ee0011b800ced0013a2014ec0011ba494eb0011ba004ea0013923746e0013a249ce9,
  0x6da00272ce88dd0d637c709cc75a00ce180138a4c0013ae0a6394e33c9260004e59cf3a009c6e86b1c2734e1803002710153acf89bb0033ae0a4244e33c9260004359d11c64cc7100139e374988e2002384e88df1c637800,
  0x8dd3940a01390c02a429cb3aa9741249900020c3587d4d49a80046f86b1c2730139d11ba728013ae75814cb796d2d41e1d88e40e0011e4459000023f6804fd6029dd3b60f821cc83cae7d194c701f0180ccc50b8db5b5879,
  0x86b1c27336d9df260e9be23ac0f0241d83c80481da244d49a80046f8e339a7446e86b3900a4709cb3be4c1d600275c148380791ca5bc9b3b12da5ab6d0770a8f2c2901f09d35499704f864e062042170eaa15024db4004e8,
  0x769a8000140271ba72c709c93a2734354d521a42b6d9df260e980a6e800c042170de1cc3905c4968840f86248edfe4c86c414824084c800004c3c87b4b7264004359cd1ba72b6d9de9a8eb80342e89037a6a0013940a013,
  0x4521a429d699075c0400380a8ce7081a48af9c0e852394029109e58eb1ce7100086b39a7282705475a708009d00a41c403459320004e502804e374359d11c27336d7c53be4c1d63a69aa4300a90b320eb829070121161e5,
  0x44800c059d73b00f1350009cd3943586f41938c004359cd1ba728139c93a1354279df26214c00804db5f11d690d216641d7006dd90b86f0e617125a5b80c07c3924793338a154049c40021ac6e9d13900a0139cb1c27346f,
  0xc022c4524f44a08c0c81046a0e41f1dd6da0000a0138e30d6734e54d4de0eb0290700f24db823b1270090590b885db68009d1396370130280a41c03c96f2da5aa560de1cc2e2634c600272c6e86b398eb4ef6da9aa714e3,
  0x5275c01a170c122d27ce33a20864281b03321d1ac8907677519811020070e336d00139c09ce68dd3a00a824035389199c2809002014e30013a00a24c80d388004e50273927346e9d00521aa6a6f0759b90216da75c01a24,
  0x3920540d49949efe80046e9d121a42c20844fd5fbc237f4e5dfdb970010d6728130293c12b21711622901a5e0c60712fcf10011c2728820de1f50b4f00013940a0139c91ba744359cc9a8eb3786da20837a568b11662d4e1,
  0x1000dbc3fa0147b4ed47307e0ce3aa3c47a0542525f4cc1c831a216da00272c359cd3a2370139c8759352633ae00c00b6d90c02242cf09e21cd2f01f7f4171350008dd39809ce59cf3a00a48690ae5e5d4b896c9225a9c1,
  0x9cf3a238014027399b6b97050005f102b9c321a42a5e04407c040033da76a3983f0671d4eca3c47a0542524a4cc1c8332214f8028361d3422011330009c93a2374359cb1be738130291c1cb828002f8815c8690a9781101f,
  0x20213320c42f3c4372660013900a0139cb1ba73ce89cd1c2378017c402001c8690a9a83985c974979cb81f05091d334b896d2d4e51c139202a2301a02b11d254998921c9f3c4b0a4838fc4758e6998004e48dd1be1ace5,
  0x7f600273ce68dd3921ace802721a42a6a6da99a53b9794c18252a5d02a96d1642a85309ce11c3004088efa2d4bc14c208784e49c8000149c93a2374359ca09c1a83145407df5a2d7d40f4ecb6d0013a2374e69cb21a42803,
  0x4d4e75b6a720500acef802418db2790601149780f81d48ee78342720011ba744e69cb39c09b6c41921a42b6d73a9753e21702a1692dbfb9e4002374e802739a7239795501a7082b95129a529c280002e011c48080880ea45,
  0x8e13950606e90d2152e8154b61b278be24cc9aa7082b0509f0198343b40e67925e1001e10b27610c0fd3acf30013900a43503e0891eb6248c104091e19e4002734e541885e7886e9e20021ac6e9cd39409ce49d099a43485,
  0x28769c003306477235c6a7328f0340154f897c31cf40010d672c6e02739a744e490d2161042294f2de11ca63b5294191c445207e118009d11b809c6f8e10d672b6c96b2da79c7296ee29c00629e600273c6e9d139a1a813,
  0x9e2049062799ea9202d85a4f89e4004e49cc04e7381f4bc710450174ba9040acf50010d6728690d080d3e2790c69e4004e88dd39e1ace5026050198323b91ae353994781a4340154069f12f86373200272c359d11ba73813,
  0x749e41a0399ea978450804bb3c90b0157d697df50863e69e01fa790013a272c6e9ce04c0a3780252d65b26a8460a1f102b9c299a434854ba0552fcf27f69782d0800f09d9ce03f9e40000e4f29ea002734e50273a00a378,
  0x90afd5fba6a4f2009ccb9d84609c1a83145407df5a2d7d40f4eca790010d4ef9e00a108c004357f00ce709e0732002734358e139673ce80260523726690d215353e2418db25acb69e33cdbc00a02508e7082b0513d1cc9e1,
  0x2e64d4952bc2e600272c6e9d004e434854badb1f11409e4b787e2e2000b896f19a5bc00009ce56d8f88a61405c2b90cd4f200004e72b6c7c44d4952bc5805ce788002f860963ac626ab1c000130293927446e86b39533486,
  0x4d05cc0046e9d13921ace50273980a3e290d215fabf77f00ae709df6d80252f01f044071b124647a96c0804107ee14318644ba85dca80c0727093781a0c4eae4cac79e2b88b9bc63465cc000139cadb1f12eb33469ddd3c6,
  0x270d672a6690d215fabf74d49c9fc0349c20a0b98023be0ac1c3a27009c0331730011ba744e69cb39c09a7290d215fabf77f09a8144e10680cd3ca667c4831b61731142012ea1702a96c3c3fb0b49d81fa6e0729d432086,
  0x48efbdb123d0140401f8327dc845f64aa0d21a1f54a84d09dce74a60c405a52a5b382fecf6bfa4e40027446e86b1c27281302939e434857eafddf139d0040d1cc9df0120181c04639c7b51d01603c030ea26f0013a237014,
  0x9c20a123a6f05677c012720689e40e01d4b6905cf4060d101108c02021000e997300005009ce58dd3a2730023947040844642311e25c494f20021ace40293a273c6e02739a384e572e0a270c8690a9781101f4de0acef802,
  0x9c90d6741736e4085350730b8894080076f0d88e683403ee09270674e40000a0139cadb0e50730208953780086a052374e804e0d418c883b68a9f53eb4cc002724359cd3a2370140269aa434854cc5cc3985c4bce5c0f822,
  0x94ee01c54a60c5295bc1c50229c8004e4027396734350291ba7426a05077cb9b72042f893920c58e044081c544b1184508088f1262585a4ec9f01f8343b88f5f53eb58e002734e50288310c3620d81b81a27c58e00009814,
  0x139009c7186b1ba744e68e1394b9b7290b21c10be24d49c81584894f26e444a63bae0a52a6f9391600d85c8b27162d0117148603104800139237c358e13967446e02804e731736e4085351df4df1600dc594e4b1e2d472,
  0x7e104fb2464de070240009c91c009ce60290d6374e8448889b90217c4de1278100327d9b483f0d08f50246a8d6b1c000130291ba740630cc97d114929268880043502804ceeb82020199bc2720011c61ac9b911271c1218,
  0x8c894ec80c08a104faa250011c27283808c14cf6a250011ba1a80200277cee031444002370139cd3a2724700285cd353e26e408642c874cc12001a240c022c452254300a015a720660d1112684d2b1c363690329340fa3d,
  0x277cf003808c0180780c700765021f50e61703a86808281d070128eb1d015ba103e088e6a72000052724e88dc04e1ab8206809c18a6645521c0fbeb90afa92f2040f89bc0046e86b3963803300422c453864d201911038,
  0x86b39413835062999154877d7215f53e14447641c26f0011ba1ace58df1c0240020025cd3538240c0cd12a6f3be7813903808c03cfb3800501703ac748ea885128008dd3961ac709cd1bc09ce40285cdc126a06612001206,
  0x8dc04e384e544a120b9a6a4e409c1a8314cd26d1548793807e4285c0c09790a8804cc0021ac719d11ba384e59ce008009dd3be0cc1a03808c780f680605126e4449c90e17030485426855b986202a9c64ca720000527446e,
  0x4de774ef833068118f000f4cc0add10670c4839c686c090002384358e20527446e9cc04c241734d49bc011dd0667813300c00277c231f506889653c9b9108c64aca693921e4a4a50c1216491c34ba091330008e2052744e4,
  0x2b21ce8c8544a0021ace88dc05272013756e89f41df00404008a2507e77235c6a47a088109d244a002384e80260513bb8f0b41a0322484be081128008df1c272c728b4e28b98008dd0d40a0139cd1c13517309000401225,
  0x139009822042749330008e13980a4359cb1ba744e10901f437a0b0d62093503344a9a02d06849080a3546b44a002384e69ca05273ce80271b9350330901bc4107d4161ad388397440ae70a250060050b8600c722d2fc89,
  0x48a894000139cd3a00a1d26ee710450194ec93c2d2c70011c272ce49d004e7346e86a052708480fa1bd0586b1049a9f43a2056894ee8020209993901f7d6748e23ea03276dd583244a0027401447a0fc192770b41a124272,
  0x5d60000a4359cb1ba7405a0d09210146a8d6b88000138dd3a2730286ee710454a54ed2982d4a8954b1c004e68dc05009c358e13942407d0de82c35a561049aa7082844a0d0ee8027c4de0158103bc9982538a074b1c0e01d,
  0x44b3c0044e11049a9c50293be009f1378020b1c0f8225d69c81a2c70010d67446e9cd394098148e01203e86f71482c35a568b1164b98299c2896780083be009f148690a025350280380752fa41076e3cfc0647f6b8830276,
  0x89abac9c2fc24048891ac40c8e14a08785a400273938282b49698f928200273c0f8210457c1235f9049758009c84bc9a92a5744a8004e428a530a02df280002744e68e13961ac6e02804e720480fa1bd0586b4ad1622c973,
  0x44b3c0041dc8d71a802ce13bede00848690a025350281040880e01d4e470d2f83409511a52a3c88f2980d44995093e264ab0c01690aba70a4d8ca012a5a4dcdc026e0c81e1caa720011b8b21631baaf1b98009c939e1acac,
  0x3bc712c05705c2490002103e5732dd32f008000b216a3e5743ba00139c0a8164788fc1cb8f00004c0a4e74dc1e12f8154780cc1a27170c002720138dd39a740148e10d672be258e0fc2407d0de82c35a568b1164b982b,
  0x9cf03d78123256aa8958008e1396374e8026052738154be0fe35c6a7388552b4588b25cdb9c0f8210467085274e9a032402924af4bc0f0244af97cc122523017f0c000103d622c02f03817cbc31805e0001703106095eabd,
  0x580ae0b817000103dfcc247f9095fec265eaaa8004e88dd1c27281302939e723ba42a95a2c4592e6dce07c108231ae3501007ee6dce0150341292f8c04ead9c32141256380712c32f048060000561048703b275c3e4bc000,
  0x823384292bd74e9a032402924b49600f0244ae57cc122524197f2b900028c502c35a40027446e9cd1c272ce70260510aa0b0d695a2c4592e6dce0785a8d71a81fce15548f00aa5f0f0e70252d26ce14934064804bdc778e2,
  0x211ae352726ee7104544694a85623ca68932a225c4c956169c337371e97c3c39b7383000d04a2e0ae53ab670c85055e92b1c4b48600009cf3907c0f95d0b649b2bd0013a2370130291c272ce742a95a2c4592e6dce07c10,
  0xd695a2c4592e73841422590c02242ac7180008ef8464c60adc02424e005431a5f0900021ac6e8e1396744e6026051638480fa1bd0586b4ad1622c97344b21a42c20844fd5fbcf0010025350289c2209f13780560fcef9dc,
  0x95493845215006300ebca80512993b4a538804803be839a7701a02107e908958008dd1c2728139c8050018020560a416b8a08c1252135f042048039cd1800002404800005009ce79cb0d6374e89cd1c1350480de1f67820b,
  0x86b3982405e49821d278204901e83fc018008780101541712e4e49b256070e0bdf3931181480388e75e2492b00139e38c709cb3a2374e60290d67201309017a4e49b9c21952608749e0812407a0ff0060021e0040580aa0b,
  0x6020e8c8503321ce248900e76c190446a898c0046e02739a1a8023ae504191c43b801d12800027396374e886b398e09c988c00e239413af128149700013a27346e94b29a23447951120a08009cf1c00a471027396374e8,
  0x400c91e23f7ec0ec293f53f27e4004e402739a719d104206c0ca356a8149350009ce052384e58dd3a21a8139cc1203fa0b0d621c2f24f91712e55216498056008208009203d21e0044adc01708b00722c9739c20a534225,
  0x9cc008eb94144a0c80e1dc384015128000293a2374709cb0d409ce68b1164b9ce149e82e55216006004042150c6b893426a050504198323f276ce10053f20027381486b3967446e8030000b0154ce9943008b0de93d34380,
  0x180002744e58dc04e734e78b1164b98023840541001c1803000001486b1ba384e502739a73ce88b1164b9ce149e82e552163f275cef941004895390650c6854061c202a0581001c4b49383c1f9000b89342720011ba1a813,
  0x8df3a00a4358e1398148380791c9cbb984c477828054020048ee9fb06a158079e53f20000a4709cb0d67446e02739e7324f4172a90b4588b25ce709f90560a4169d6700e28a086308c8540180c18077643485484054121c3,
  0x72ee0a4e2720011c2740149cb1ba1ace67be82e25caa42c93db71703f2004031d74447e4004709d005272c6e86b3982407f41617a25caa10e85835a4f4c6301efb6e3f25c0008063ae8893180002739a729c12e0068b8000,
  0x11c272c358dc04e724e88b1164b9ce1002008ef829056e28230493bb21a42a4303e07523be40f4004004708dd0d409ce69ca82e552167be7e4372150069c8eb941382019111f90010d6731d74448880047186a0a41c49b,
  0x4c61204385e0fe7e50586c5c430095ac70011c2738139cd3a2374359ca98c240870bc1fcfc8018b1164b9ce14172a90b02905a0aceb3807147bca086508c030e101502c0712124e388fd8450127ea9f0ee87a11801d0a2b9,
  0x9ca04e730589391ca4d20b95485401be33be75c438020512a10b27c94c03023ca56c4704e10120387117f0008e13900a4e802739a7287f10e8582f3e104206ce281101a7540e24e38822803a7c0f42310a2d20011c2734e5,
  0xdc1b10aafe044710090073e07701f9f000139a7446e8e13961ab800901943fb8a57298c4385e3f31622c9739c277d05caa42c894eb828282005690344e21b8362155fc998090073e07701fad20011c637c358e13a237014,
  0x9392aa4d2fe0cc1b431a4f42c930100168030010f36e7c2024041d738b2a252ca65fc00237ce78dc0521ace60260080b0158e411df423d0200442003f3b0d7df48280380e51cb6e0011c2720139cd3961ab8a70077d05a71,
  0x9cd0d6384e59d11b95ca6309021c2f07f3f31622c9739c277d05caa42c894eb828282005c038a5a521a429f0068bf8360c02567c0004e49d01942f07f4f8bf845022496bf80046f8e33940a4e78e10d6374e89cc82e39058,
  0x2ae5639f00060210a86e25693dc12680669a8008009d11ba1ac709ca04e734e758eae53184810e1783f9f90031622c9739c282e552163ae77ca082844a7c1340652568553e00c0727080a8167507c0000630cc4ac95800,
  0x2e7386393974c481d03033020008eb1ca2571622c80200139a7446e02804e72c354d0e1025833004758eb92b8b3160e501041481c0417300116a2d92b00139a374709cb3a00a43509021c2f07f416859319f98b1164b9ce1,
  0x8e0881100009ca04c0a1ca39400237003006002734353ae75c004e59cd0d4eb1d60013900f81f0013a125a250011ba429f90013a2431f00011c64d9730000080100086a00932b829c2e5c010008df0d6730140271ba744e5,
  0x527424c4980021a9dd3ba0022e8029385ce709f03f2e791281f03a92c1427c0c692931a424780c81fa774d400009a42484002738154c60027424a494000eb2723ae00e768087f472910066022885258008e088510800,
  0x3b40022e8029385ce70a6a3baf86772b94f80a0169d63ae4ac01ac7442b48089ca4d4002374585a400272ce88b2b1c000630cc93127816032938e081c57200272ce6026704e08009d0939270009ce0580b0000293a127a4f,
  0x4ee768232fe03edb80ea3d74e0fd5cbe49dcae4002fe03ae195cba60347bce100c57200273013384708004e53de7bc000630ccae526225038ae400016038939c30000288f51e8009c8089b700044a9380dafe0013961a9da,
  0x9cd1c106a0d0013a200bfa0013857f3980509d8231df7bebf8003df9dcf7c001ca3825065520e022f7c004e68e08390700086a77cef8003ac75d3939800000e76a2644272808afe00000a4e1739c2b4963c5b3ac0a019834,
  0x48e07d258009d091d238008ba00832c9c2e7385352b95fc7c1fa9f97ee8940fa4b066f7dcca77010118ef8020013a1fbbf70011b9fabf5001270b9afe0c61992624f7f53a906a1e95512e773df2e07597f0008e08790f000,
  0x9c939c901200011b87a0f400139c9c1380011b86d8db0013a20d3f60013a1f63ec0011ba0cbea0011b9f53990000511da3b00139010afe0013a1fb2b900005274248490002742494920012724d0469a8004e849a93400225,
  0x7e4acc6d9632462ac9c10b28cbf56618b15600273923246000018287caafd52bb724c23c6d946156a94002cd5cc3d0c50ab5f62ac0012d2484c159bb40013909692d00063ccc0f983eb71670db2c44e07a3b45f648167000,
  0x3942ac0024902c92d7f0ab3ac42d3903908e8f52326d0822ac0001448c918004e68e0e1c8580041c92411ce1572fd57f0280660d1efbe747603d390393828f4efa78006869ccbea7d8fd9f741c7e3079673b454a388b896a,
  0x10e00437873004004000021101e925a6a03e9245581b00400125a6a03e924118164901b15cbf55fc2ad6737f0660d134a3b0740f1230ab00139a1ab7f6fe0021ab8259c0024e1739c292d5cbf54901b03320e15677677011,
  0x3fe0021e9618020023746a8000027446b76e000008481570e90106f0e692d0223b48ce1c0046e840918004e88428ec00435408810004e586a809010000050e0558000050dc2400086b3a21a436004000008010001203f85e,
  0x42c002731e83d00021aa0740e002728136aea9c0043540c81800249490004240ab8750f20086c1187fd0086f48eae5faa041c24b4983b4566f78b12a71c2002733de7bc001572ab1c2384004e686a805008009cb39a1a9ff,
  0xde1f435a0b80400009be27c40012407f6ba1bc35a0b6ba00272ce68e082d058000fe38443a4902c004240ab87409523ab9036fd5022069dcf7c039ca54e81cf40111141cc1d22142cd5c0635d00004daeb5700139638216,
  0x50eac1e001398e1c1a001396382156ba000008481570e813025490925aebe29dd00923ab903608dfaa0440c018460e139681e3a8128327b4fb02a1c2002381f63ec00272c703da7b40046f8e7064004e502872ce5800,
  0x3c60b8a0c3438a044708009cc714e2800026051b0434001396731e33c600272c70714e280004804c0a41527c4ec0e4173636c404610800028d89b10009dcbf82402502c06dabc1a83ca9c179410220a4f4c20001398f49e9,
  0x50e69cd000004240269dc094f78033c6f883fab97eabf855c3a022040e2a072821ce5520b70e000008481570e812b8776f001240e180423523afe572fd5034ee00ef890387f10e22839b5d4168580180c95508210b8a,
  0x533b812be210e1fd7f0263950d16903005cb1d3ba768b622a2ea074161b92781946a0d0191fb47c00c0582083c8d4004ee00212012be210e1fd5cbf55fc2ae1d0263de00dc3c3405ce2839a0700e02ce6c1e03e08126b87,
  0x268e91d000572fd4008481570e812a069dcf883f88746a06ce501040e22839b5d4168580180c9550811a80000212055c3a572fd5034ee04af883fafe70e8d4082071141cdaec210068d4000010902ae1d2b97ea819c382a,
  0x7c403c1181b02c2ae1d2018790041327a71c0b91d4200720ea1b26d066f9c3ca5041aed15712f1d0a995916286e0027212f25e00009a504a000009ba186c0000a0134890800047071ce380004804c094f6a3a05ce1c00014,
  0x70e0a8fb4191171d445800036005c38480548d47087a04af8a770263ec0b8148230d02ae1d1ff0ea1f17f3ef41c03e1b88b4d4f9c0fc38732fb11ebee116000240257c53ba768260520a9ac9f606410135c3800083824025,
  0x3fcfb017bee47c8e4004e538e71c000134728e40001f090098e6b99008fb20f3ee4c60711ba3f0520c1b12370008d47087a00212012be29da1a055c3a0f88057f01611602c0941e1160000da351c21e80084804af8a77026,
  0x3fa1020c82e0729b63ac20809019282a655caa4922a60004bc742a65645895300003f3ba76afe7de120132398347500c81d70e0a4151fe3ec0be0cbe947d1d40784241af9c3cc3700007c2402604a98c0e23938e0a415399,
  0x212055c3a04c0957f2350f41a03e3e23fe80676cee0ea22d272370250dc022a63da7adc384003a9ad3d82708cd84458009ca7acf58009d53a675cec0902ae1d20100807c12be29dd3b55cbf55fd0f2008260520a9ac9f6,
  0x26050e99d300004daf245000db80181246e8dc000010900981288a0e62003e0786ba878094ee8680b93b38a0542280004804c09674cea0173ae7624a80c1e202225840db8171ed0520a9229f603b3b8081ca46a00070bef,
  0x28d5f784803edb91b8879db3b91c9d49330680eb870520a8ff02f6c68f807bee084fb1f3b9903471c4380000212012be20fe21c3d2a610e0002402604a914f7a6305274ce835702002817a206c602153000026740e8000,
  0x9dd07a0d1d4024075c38290547f8fb02f8320ba3aa3d7dc109f639938e069f380f3d2506551ff41c1c8438001c2004240ab87409812be23a6740e107f0f40400900a46e9140d24f0dc7fd070724720023821f46e000458e1,
  0xfe2023a88a4030640fb6e0d32a90500f00c7380b41a282794f202f0fe002734703c8790004e68e0794f280086a82905000026978450003fe8043987300022c70bef00212055c3a04c8d44522503edb8438169329291cced,
  0x1c2004240ab87409676cee0fe8d43c8784148950080f00c07db74aa0d07380b41a3a85040eaa605c8ea1002905e7a43f800472788152a6001396734703c47880047071a8e40021e41a1a11a8009da21c458e100212055c3a,
  0x11621c398690ff3a6754eb9d892a0307880881d054200120301802e3f01cc004703f07e00008700212055c3a0e72a81287f552d64a087f000704e21c2038d64004e6026710e20003c67a0f303a552002731e63cc0004388b,
  0x5c118204203e60bce30009dd3b41482a0747f92200038a22db71c6001398e308b000aa5ac94110e002014f0002120130259d33a80600d9d73b03f83005c7e03f800026051d12440bd0127107f000384008481570e813025,
  0x2c0811faa6000120130256ae7993181604009d228128680c01723f4ee0c8f3800090098128879db3b80780646a1e0e30192820695324208c79cf482f38c002731e73ce0027684804c094e3016047069b73e6488091c5242,
  0x6ca000240263d27cc139419928e5f241a70e0b81238d7d0049b29c703cd94000147d0fa00046e98ae34004e898ee1c004e8928d780004804c0955302e86804922a63034709530003ce0bc240267140a91ca77020108e9a63,
  0xe62083787d9e100905a4f5c52a83f9c654d3b4e786f00082e550481570e97124f38d32812cee01e0191ac976ca73c1738a4720a8e78007d10800926302c080e79cf0001201302f92cd7a75b65052e28173e84e2048211f4,
  0x11b86e8e10011b86d0da0001bc3005e0021201305c04a9c0153e29dcd74fb39305c1683f9ff0c42080006f0c01780084804c17012a700541f60120b0fe168172760fa000098147441fc000137401cc000010902ae1d0e1,
  0x144b018c1bc80400237110220001f7ca2946fbc004359c9291f780071310a21b8a0010d6724457120027338970e0000a0134acd940001402697d2f8008e3268e78001041bc3005e0021201305c04a9c1f11631b43855e1c6,
  0x80303e50bef3641802f02604a9c015029074a8e1fc4171504208c1382819039b1b80449a0ac1682f0ddd9c18546000b789e56f0dc0007d002120128260de1802f27a0b89c2012bc58c5b6010000de1780084804af88300ea,
  0x39f2764f4138281802f02604a9c1f141582d05e010ea56e5bdd9c181d4000378600bc004240260b8095382bc56a5be010000de1802f001090098128737c42a4932b756a3a98d80038c1bc2e1ff002120e7c9d93d28055c3b,
  0x5c0d0323874d6f7a1fc9e94110650b8a7de440d9a9c546c6c753b3114bf8ac1246c2c6492958001390ac1580001bc3005e0021201305c04a9c0150297c53ba76b6e03ad85d980038d03e084110de170ff8010902ae1dc01,
  0x4c697c3c86458c4920a8ea79a6bc750000fa1bc3005e58cafd640a258c001c4c446aa00273355366000401c681e2083e8010900941306f0c01793d05c4e00e4150290e698df14ee9da73c5585a3ff0ee4e8628021fd2fb65,
  0x1d449a0abcd1846bd51b1b1840003785e0b8d95d987d1002295cbf500212012be29dc561030ab877004e343f81e73e4ec9e882e29aac1082304e0a4360c00993824410402d7f0299da1fd3d0343661cc0d03905c79407b7c,
  0x326eb4b6aad55c4ccd98005acb5ca50ea000560401c681f0420887d002120128260de1802f27a0b89c01c8290e698df14ee9da73c5587f4bed9417034766794454365fcae4d9bf540d0ee4e8648030fe4f441826e2a0a355,
  0x2b0818f81f9100228300260b89c0153e438d03e084114f41cc91135824ab9d896d298529d6aec326a8c004e7244488000c20c41bc2f001090095f14ee0fa561031f03f22004506004c1713802a7c871a07c108229ea090ea,
  0x4f43a8c9aa32b000101ad31f6a8c004e586a80d018005463083106f0bc004240257c53b83e95840c7c0fc8801141801305c4e00a9f201d03e9e98dac62daaf15c0df1be00272b6b636000610620de1780084804af8a7707d,
  0x38d03c4106f0c01780084804c17012a700540a5f14ee9da308311ff3664806f869406030ff1682b04d8c72f1184002724e726c4d8000df1841883785c3fe1a42f001090095f14ee0fa561031f03f22004506004c9c0153e4,
  0x4a9c0153e29dcf9039944290ba57394b366002721442880003785c416168300010900982f0254e00a93b07d4f4b18ba96d574560000c238d03e084110de1802f0010900981287326d0486f920244eec9b8009ce4dc6f800,
  0x81e004240257c473c5580f00c8083243b93afa6009b358d27a1fca0883285c53ef7a26c8d90000de1710585a0c01780084804c0953802a7c53b9f207325c4c9612c4268b18004e425c4b80006f0b882c2d0600bc00424026,
  0x291c272a5642a1890a8000de1780084804af8a774ed0c00982e2700520a8ff02f0fa1cd31a0b6ba1680927643d0781736e5fc09045078364858d98860849d4ff000028da0d98006dc1f57f06f0bc2283c1580b8181ae8e1,
  0x1041f53d0390533b50b00f00c0304021e364d8e0d01e02e7fa1b3950c8818751935463a8004e50e21e1b59fe0001bc3005e0021201305c04a9c0150734c6f8a774ed4887f8404366dd078ea01203a855c99ff0b420000013,
  0x2120130250e64889b9c681f04208c138281693802a7c53b9f22639dadb89ac1a24d0557e14529852973a56001390a294500004d2da440004dc6106f0b882c2d0600021201305e04a9c01527605c1cd31c20074f8a773e4,
  0x1ee4dc004e8852b180046e84ea8c0006f0bc004240257c53b83e8c20b882c2d2063e07e4300260e698d220ea10c1a53d2700729d41527605d0802120200c0ea768804acd981201a83496c000ea1841bc2e20b0d25603005e,
  0x7c53ba76a064047c0031f94882193a84226ed88d982410c0012daa30de1802f001090098128734c6b186105c4161693802a4ec0ba1042b7c53b83ea063e07e52242d38d0b8750692b020873a0226f03c782f61f84256a2ea,
  0x5c8ba9760b4168000430c20de1710585a0c0004240260bc0953802a4ec0b83f8671d41a43ea7a0729d56fadd3304dc0008210002c400001d43083785c4161a42d0600021201305e04a9c01527605c1cd31c200fa9e81c829,
  0x90095f10605c8ba87ba5b0001bc3005e002120130250e6069f14ed4c60920d0ea184171058692b02087385a4e00a93b02e052d88781c681e4247f2f626e000750c20de171058690b41f40084804a0983005e4f49c09b993,
  0xce3a83487d4f40e53a8734c708021158074f8a773e438d03c4136636607c0ea561e0c6c73a5b2123f97b0e70003083785c416168300010900982f0254e00a93b07d4f496cc999c5be96c000ea1841bc2e20b0d21f42f001,
  0x900941306f0bc170303e20e69c276cee4c60a83ea7a0722086120b0b49d9f202e0ff0801d0860ce2005a1371ce03c0300c7d2e550f01e3fc6c80bc1a002000400861841bc2e20b0b41800084804c17812a700549d81707f,
  0x1ce1a075000002308738009cd0d5000c2000004430b40010d5028860013ba7686f0fa2003d0760c08dc2c8634981b841000002200400009cc848400000028703e8001101943006f00000676cee0bc1800043541017800001,
  0x1847fd008030ba04003c5d394b49c32c73a64ad001ef3da7ac1fa050013aa74ceb9d80a01bc033fc800000149d08b8ff000002f8ce30000520a8ac1b200000676cee722560000620cc8dc9b8000c819d2f8fe0013b4300b4,
  0x2c49595b12012a58491ab249c07db72490f41e5f102b07ee951e8520949a52d8000023086d962550958002084390663acd08ef03e3c4d17588b80021299a870004709d084a662120011ba724cb42400237c7241000000cee,
  0x6d000272c703dc7b80003309e901b1800026901200000905cdb1000002308ffa050073b42ec5d4b6baa2431b6c2705692c72571712d8008dd119b08009cd3a223b1b00009c141f65d4000009ff0ba30a76a088331d5170db,
  0x139908a110013961a9d93b200272ce896ceb40046e96ae240000304e77c158296d003cf003309e774fa9f09d27e675b636d6002381f53ea0021a9e03c000000be254e1e9c33685fc06d2725903eda0003633dc030049d0,
  0x1182352d8624161764e36239e0a1070664f0e39b5cee40a0ac14b684920000086c118236772050c4839058110ba72a2ecba938b49c4b8658eeb4e992b972034139cf3b40cc191d976e012002110f49d12484f03c06d20a05,
  0x808ad40001348690c002a77c4e183d1d34ea034191da84e001b436b3df0560a80054ee1a0a9d382a0000680b3b47f1b1bb38050540046e9b5008004e89b6ecc004ee01e774f01f03f2d8d212636d6000050113bada00006c,
  0x8bb2ea4e12b97209ce79e03be0c8019d93de010292114e81ea0a80000282c2ea2e4b7271b116239e0a013a0e0920a42316556cda20ac279db3b8078da3ba780f80323f29d521a420f4db931ab583c90097cea1d2aca76406,
  0x86f06dcb3960013a1cb396000ae5fa9f984e0aa449dd3fa09a1b80091122a148009d121e138000021b0461ca3a6b49c4a0058eeb60a8c23fe8040185d009174959ef3da7ac1fc15000005002050d82304686241c82c0685d,
  0x912e5a0d9fb3da0ac1f9eb7350e1c6b960013a2634380000a0131d68360015cbf53f309e45c299da00dcb4374272e8384b843aeb408b89394e58004e542684c000015fd22e7680376efaa003f64901f841a214b206ce5011,
  0xf44acb1c1558e029b42d20660e4e09e04e8034e82fe72ce950d3b4246eddccc007d8fb9f8c29598fcd5298f330ed967946270be9680b154a001fa2cc59a519660000023d0c53b685200000c8b9da00d7f2b93f2fd613c29,
  0x39e9255282b07e814ef8039daf9531c15014da0198343c0035069d05fc8f40fab54d4e643cb8c40a002743eb56a00000a490d823046a5b0c482c2ea2e938d88b11cf05009e2ea0e0ccad5029df0073b46dbe57c47bd5b263,
  0x21b102a499da00c46a6c598b35bf86241c82d67c5d11a002709d60724adb42c7394b496780004c0941783048b08131acd0008215290b8eab300046f8e8a94004e67109240006c1182352d8620cc8390585d938d8813828,
  0x3ecb40170390fee20443b6000005c93880009012183a5a00002402640a0002402511a0000086c40a2356785d5980ac149e33ad3b4558c28741b0001ff41618967800002814362499da2342f85d418234004e59cc83106000,
  0xc67ac24208806888ff3b606e0d5c98820013aa74ceb9d8758f28389900f95c9dd7eaed8000ea1043fa768800fa1a27713776d06cf69eb7d60fcf58000fe97c170639c2e4df58009dd3b41482a364888e306c11a815b72fe,
  0x758ec83576e8aa003f30000527422a4540021ab847080003407c6fe7fd2d8757e2000f59eb000004f58680f4309f14ed3d6000008600bcf880187646e7ac004ee9db3aa74ceb9d803c0300c1043a87f07d1001a09ba5f,
  0x10d504a0900139a744a6886002374a58840027281339272400435706e0c0003d0aa7651543871b0a40020809078a2d03d07cb1cec1e55a47280881201489a0a8009cd0d4ec1d800012224031636fcdb0cb7382eb5c4bf4,
  0x4d21c97f1f909ce9613c883b711222c4650256d41a8722711c001be376a1e2300021c6bd424450011b88710e000534a714f53b110004e729e53c004e729c538004e49ce534a680086a76ced8009ca04db636c00004dba374,
  0x506a1cef1138720021a9de3bc00001439004001094ce424000eb9dc06aedd154008b00021a9dc3b800000a0870699001ced392728e0a636c31098dc438912a5bf9e53b12a82d86902202904a3740c0343b0776e8740f236c,
  0x2b256400001382d858dc48410794e500a8731a9d2afe8d60000b2085030e62cbf87eefd635439000821409c13a0d867531b9d9122019e54fe462350004528b40fc590013a116a2d0013a114a29000ae4fc95b7eb09e441db,
  0x274bea2844e32a0009112387acc86dc3e2f66147a33130a00220c4066200000985780430c2800002f046dc0f9a2bccc280030a6009a3338103a06db318de5e87a10378acf4d0980000005e03c12191bc00014748e90004e4,
  0x1a447e13ba5748a14fcc512a67427500d2313b1bdbe780657a02c0730061597b326330204788f0005b4bd985240290ca985000004ca8f477ef00d5195000004c2b192f6656078f41b6efde01aa30a00198ca187f27de9195,
  0x29ebf9d288f0000042182c11b16276c5a58eb48e0b6163712028a083ca7280883d88e5ce4e0590068dc311c94c61612f80a44c8543826c8951313a06942533c3b9d803400a1dc9d88afbdaac6b37c6ee232884fd220ac8d3,
  0x300000b9973000004f588d7e21802f384007385fa04346e75a0ab7f8521dc4786a0a09a4b9800002234160430a20f5041738b4b1d694479381602cc580073b4e4a15394705b0b1b8907940880a44c1c13188f29a6b940c6a,
  0x4241800c061533a65097221fc0384d07581a1957db1b4d53ec732854f83f53f2fdd0a80084e810fc87b3d6854000136e47ac002b5800e64d51aa0013a2361aa000120eca2a870e34ca800090601fa4ef82a6140006c,
  0x2cada15b2693dea9c01b5f7f4e1a750714209a4004e6420840000013a73a87480b9d8ad0fe32f80c7c00ec043f2905af800026d7d97800002ad8eb20e9db3b807b6b3ba880ed1f00647e53aa434841e5b72636eaad074a69,
  0x3f27691e0524c674de93a347c0791f00041cdb9f30716f6250972c27a400000ab65683a5bd8000030d0f783409400df1b6e5fc90dba8008dc371b900000277c01a6746e189af8000033850702b05a0a53b1d645c12423162,
  0x47c0cc1a1da47a0253323e0000053b1ca5a4b1e2e92b3acdd41f9d976f0011720e47c1291eb6e5fc998e223c012069319da3a61493a0946f61c43ca4d47c0004a12e584250000014ec759ba83f3b2ede001ca41c778f8009,
  0x6dc94db0b1b7f50196637f2c294c004ed0071201402b0527be0300000248d29b61636e94b4b7f4cf12270bfa000b3e2e9800ce1883349c41cd88e7ce14d2d7e77011394b496392b3ad06d3b22e2c4dc9ba83f3b2edc03c00,
  0x717529a2e216848142ea3daf7c95ad258e8480022e81ea95094779a11e268bac424000008c29db1746da53120abd5a16294f10e20c4258e705692530004ae2e441000b31bf961568000008c21b6aa15b095246ad038a4e,
  0x28f9679804241c906ce99d61c1252fe4a2d858dab97ea81930017185174e422e4a6dfe70a6780c720000011b6dc8b0aaf4a6000008c200660085a0004e9d8f688e25680563807020b48e41c80013940a1c8390000008c2,
  0x9748f8610039da7223a88140284a0ca4a050ba8f6810970729d6b89390000008c29da00dbf9e204cb341512b3ca7d9638115a472925000410a95090000028f9679804241c03920d9d33ad252fe4a2d858d9c8890b30e4000]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x7c6ae401bf53ec811038074a2000009800c072035caa0dc09c142764f82041983447c92801a517c60ac14c343dc0480608754a001b72fe44a944000010c07b4148394ce7e012811868928000015d417801a3e00000567c5d,
  0x7e0cc1a2633b27c4e10053e2002729f13e2000e406b0dc601288670c5270e7ce14ec8e60d8289dce6001aa56ba72a2ead2256b1d2880046e88408aa5000004e406b0dc600302a53c40a41526704c0953b3e21021d928a4b,
  0xbcdc95a0262c29f157846128f8d6600000299d3284656800000a518331d5171c80d61b8c000346e7c529ce14ce994231f100000d28c198ea7203735d8bb3b435caa30019e4e2a539e72a70ad258e4aceb41b3de5053e3e5,
  0x4109d9338544e4988eb07b2820d1002474627081021200005274231462000009c80d72a8371804a3065174753e2b324e1cf9c2e60141414f81181a35f7c73b9b71c400e040ee43407e7c4000605980a8160273c6b3000001,
  0x709bceb2120007c1fa9f97ee7c4001803901ba25caa0d67c42420872ed8a4e06059c8490c1e28940e047b1b48ed84e40009cc04daa247000120a0831382fcd6945a58e86000001090e5d0c4273f2d8a4e0603d6b3909475,
  0x44800df19cd0a6048ef021000854e40580cc120c018506211421ced9dd260ec22604202c108000271ba7439d043216430210010d6720148e0e09f0a7b0c4084461d543e04810800410122443f83e309cfc9eb9db3b911239,
  0x39a7553184d0870a62c8210000050c42a58ca8d042394ece7a7704d09c708e9a2d4ee05d52b6e93200db784d0013a11621800004dce9d500004d2e9cd0000050a9c80b0188c02120cc820243e13b6bfa369aa0428e53b4ee,
  0x800fb1f6a2a09a615f98354253b41c1d704200010bb7800e65f63ed452ae5faafe454854e40580cc120c01858520d676cee3bd2611300b025079090004729d8038370ae7602680042a7202c0660c419c24180424084f81f9,
  0x86b14d160008dd39e2a21f0001b0269850428483f2150000042686c4ce82010a760d6151bfa684001e506a12000005338600560a5f11d63b21ec1926830a000360609c2fd010b7f0d6134001800908210a8620cc085dbb99,
  0x55a4cc92afc4f6000b696b5f505a0c4174f600000a6f1beb616c9044e400173aec3389bc0013a27664176262000530a294a5ce974004e63d47a800014026e4dca00e022d80070000023d07a9895b09440046e1ea3d4004e8,
  0x2419b70480520a8363a34ba98c1282e840720901222d0b087693324abd95919433240255aef5f2289818be60a29c4f2f559c67080000821046564ae95ebfc904125f4b38004124f69ec004134f70513d80003a180e0a7b,
  0x74044080700e4cbcf51f44f8db819ba303a705b0941034c6df3c494ba989391064f648091168200b09068ed26649655c4c5ed13cca1998a0bbc5130317cc144f2ce338bd453af9178b9cd84518a4288003db7aa54d73800,
  0x17c78c13a764f8118173e36eb081b70110200bcf9b2f0822f80000109009413029054f8d3b36e05d0d210010074cbc5f0000027222b8488ac87d1602504c1b0300034a6945f29ef59ad75c741082298c1482a05d0821a00e,
  0x4f8e98233e36ea0440826665e100f982f4fa1e10537d0e47a8fa13e27eb609b2e859c00169ae026c7d0001081f69bc9fadf26c67d6b9ea0000042402504cf94f7b8e4c60a4174207c70d01d36e020cbc8000000212012826,
  0x17c0000086c0c085424025144f882f0760068dc510000021b03004804c095f107b0ec2886106b17c059670290550853b27c6dc0b81cc34022040f9b6708028800001090094303e20ec2f80b2632001ec131e354e09c0e276,
  0x78cf42a90753a6104eb5c00002402505409cf1ad30005ce771859c2fd0eb45a07ab1cec2d2020728c2800002fc4511739dc854c2a674d0820280547c49d83b1850001e43487b4be2f907aa342a0027442841e0027320f,
  0x90b69e2936312bfcc23722c2abcc20008210449c41224048d79aff00005130a610000041704804a098248407487cdb72fe05e9f6100784c6059bea420e00cd389f300000414ba46dcbf9979c40800ea1026371ee980bae7,
  0x6309671f365e07db701c03a985d21ce840e983c04605e828fe3950181c043b592804a938caa6c2c6e24c4c3083ecc89a5352c0e26aeb270ec45216814400207af46042907209a57629000001090dc8b096555ec0c00001,
  0x3a30a1026074c1ac1787872a8283800c2804a9388879572b2574af148b69e293631d048bf2f12402900040f1f6694d4af5148390b42b1148000009739dc2890a98509009812be20f41d969a7605d0d0088105c0b9cf7aa7,
  0x562614001322504b95d184000005d236e0900993892a034e980f23f05e9f43c0726fa500000147564a800001090094b9cee7c41d83d0265a69d8174340221ec51007052124233033dea9d97a7c3f903e0841145c00db701c,
  0x822cbc202fe54f0d00887b76f00019a7c47898e103637241c10198430a1e0d21682fc5f6093b25f8ebc8419f27cb7c61000002b2d650ed34800101985348420d2b022884f96f9850007d09f3023486396d1a40005a0bf17d,
  0x9dcf883b07a04cb4d3b02e8680443d8a276f00003ae7748a9db732f388100a00c26e45844a2af1840000084804a5ce773e20ec1e8132d34ec0b8523a46dc288039c46c2c6d70449282b9cf78031852aa2644d9572b207c10,
  0x3d4be5778e234a000728ed5907a8000ef1c23c17c9ce0009bd6c8df34a000f51f427eb657413630a0000084804c9d81702554a00df1b926dc0bd3ec200f0059be984000e99d38242fc0003588341c5000000114812012973,
  0x81e6143939005e8fcd29081f69bc831f33e8488990f0562abd778a32000013790681e7a9de2ef2ea381619f40003bc723bc3e60000404804a5ce773e20ec1e8132d34ec308174340225016640f2001ec512bd4f8694831ce,
  0xf09f41783a47e7bc120037ceb315e9a581e4207da6f3e6418fa1222643c157aef1c040000001090094b9cee7c41d83d0265a69d82002e144ede000a447a30a1a0112809f003ae00661ecbf01e4cc6110500800aaf4802cc,
  0x4c49753dbf283ef9c901224e4b08830ed5de29000001148120129739dcf883d2d314401c8032f6dc075d19000000046104804a5ce773e20ec1e8132d34ec0ba1a0112809f0510075c00cc5207b76f0002023d4cc5f80f100,
  0xec9d81710054e291b72fe65e1001d38f840100000012005ce771c1090095538c27c41d83d0265a69d8174340225013e0a200eb80199c81481edf53b7800fd9ccbec746f8d1e8034a6944203ee8389160841165efc20e81a,
  0x1487622402705699c610000ee1d88018400004dbb900000101f88a22e601e773e265e1d8520c20002905200014938422c29148000008a44ec99c298a4000005040499c299c52000144ede0017300f3b82402604ab4df107a,
  0x76f000b98079dc760c28770f0695339f37c41ed3404b0a80c8ef2763e0820fc829478a9d3181d4c030800001080fc4b9cee4ce0ac282124d0854f98009c2fd0d280086ae14c2800002101f88a22e601e771c46c2c6c61184,
  0x9d08bcf98009d08c0b980000207db70a21840000a258144000200400005ce770a200e101f88c21481dc3b2017c41a4f9ce13e8100002089dcfd0289d63cb16808ac7394b48fa00000299d340503e6000008c26dc101f88a2,
  0x4c400104040460ede0022a4b0758f744806e0158db9b6c298ce12620011681c2c78b2b480c9c14b00021ab8146000000a674c81b2369aa4901742d05f4188bc000019c2134288437e630a14a640705cc284590467cd09000,
  0x3ac7b84344800aeddccb1b800d85f61c27da98dcd8530000f0248533da9c800208080848282624627cc6106c0421ac3f37f4ec0dd37800002820202627db1b4d53ec73221801b704c60900d0a23841b01086b0fcdfd3b200,
  0xc2b4905ac78bb16d39000026dd95d0000f21ed264984f600000b7f3ac0a4ebced0060a9242b573284e2e92b58eb48e49ca4c69303226c43a0e4050113ba9c80005d0b417d0626f000004202124108bc2826f0a69c81e003,
  0x60a9bfa670b41a17144b9549312445d0e4ad495b9958e875691ca2e002927a1a0d4aec000014e52aa259d605275e768030541a034a6749f38cb82ba5a418563b5d8b71753d8003ac0a4ebced006dfd3927b49f38d5d1c9,
  0x498300600003ac0a4eb8031801a8348c2490b0d5a9f07327e509a250e2300004ed0069215ab994341a9cb24f3a338d61800026744e880095512ceb0293af3b401a4f2e138d692ba58e1846045b8ba300000013ac0a4ebced,
  0x5a47051780000299d1280000299109000002e0ce48000021010905305699dc1a640d800c1fa6f1809217502856a7b5cca020eb1750e92b022b1ce52d20a6000eb0293af3b401a724f69215ab9942717495ac75a472531abb,
  0x7ea7990300d0d482532000006aec242083ace10f683506c8c5618009da00e0d9ef7260b15d800028dc53d800002289390000268d11a00039200c29be20808951786c4de22060248050ad4f7b994041d22ea5b2572a963941,
  0xa6f88201c942400d17ce109a11418a087db1b4612343ac6a81f2484e4fb0f2b994f6dc00881a4c8114000580bf3b401a370ecb0d3202a726e10132640000057f36e090821c203d07c8b4f98387f00cd323f76fe79421842,
  0x45e7591a2a7890b498dac76c3170e245d0bee10038104609ee369aa45e00272c357008d00045a0780e163b2f486b495c9ca7ea040eea2f001384269a518475923c5a07a0e163b2f486b495c819394fd4f98120a87ec26800,
  0x46f9485aab607c2300001142984009af886122f0520b4eb2343de00c5a0e776f001242720bebf9c200765e8c01a0335869a02086a84095d31a2f000051ce2c300010132a420e01a931a686c60c93aa3000030826be2,
  0x784b916b1a05ac0000085e10cedc7c4005ac95c6fad6000005dfae4000005bd2df00001d039f03f2ede000404aedb9182ce6fab68d1ae67883e0be123784aac701a3000b91760f85b400091132598b380000155eab0702cc,
  0x8689a0c2a07022224f81f94ae98e100414ea68d6f97c244b30c197955c5f000040168b58702bf5805f0be0000802d1dbc004aeb20be1795984816b2eb26c37c9c30b5ac0016a2e8340bac000015aaba0002c82f21005a0f8,
  0x5a61c00704505c0d13b1fb0fc7c0611f95a0134000014d8114000400a611426a2f0d85f1040210fc1ac522766fe1501ba314c40dc0022f0d81142984009ae11f102905a758f780316839ddb8070d70015a2654ec0d019881,
  0x306000e418008c11cac3e23c70d02c03914800dc9be502098cf44200745f0000010bc7a4088a4000004109c83013841502c04e098f19e29da180230660b0f8d380736dcbf93188a4881c42980040af953188d3de12014acd,
  0x5200d5d3e242e98c1f86b3a69d1178390761480d24136605c0e84a7c0d980223100139809b6945e000098146f085c004ed00668c2c1ff4061a8f48009ca85cd18000033b401a6600e84d0d0700fc9b0c186a30a0000a37e,
  0x4c40953385842e1ac3f10b71c0a1188000028c43805d3e07e40402a0533b401be286816133826060f953b2630fc3096803448e9b00d06a306988000010e0174150299da8c42c26704a0ba1a231000006769ca3e07e40402a,
  0x74abf8122d00689b02dac20ec615188e65905a4000010540a6768033e0020fc9e90ba1c11880a43a8843f0c24c499c2c2ba7c498d2f87120001cf00520889d11880004c095f2b944c60e568262000004150299da00c2ea31,
  0x26c5116aad833641de3265000005832f31be52083ad84c4000919692d200000ced4c6d5c06811394b4963c5a712eb65c3e20069f4b48580c218e5d35d2d2000009224c6046769ca5a4b1e2d4347c43b890267157004b4c3c,
  0x2404b957aac1c0ab80000126c5116c2d51f0994000110420a4c0158394e25d6cb85a4b1c95c108227222f4bb8bf2f132c1212e3e96a2d73362b80000175eb556c0e315cab555afa12e25c000016dc0e8901222d2b00ba262,
  0x746e940f0ae00000408821052600ac00304cf95319d301a72928a5304af8903a0a1129d4573a374a0795a00007404410829300561319d3006db8572134caab9559222d2b01798de202bc45700059838d56aab1c0aac00001,
  0x2be1e08eb6a800000baa246f19e08eb606002093ce5d6002311b05ae000008890e4ea53e8425ac00000ba303c075d28890e4ea53e842568000008110420a4c01583949452980304cf941283a4faad003a1a426e30390ae,
  0x24448d31136288414570000024156c105000006008ab87809812ced006914911203de0a531be24a69459781000e414e9c3405c7e08380d606d50918ee74abf8122d00689b02dac20ec2056aa1330a1c518a5c4f650c82800,
  0x5b43f5730f859cf11e10ee15c000099d220a000f1021052600ac0257c40993b07648e7944086239000cfb3e502294d2881a39504208ad2712b1dd692b9702b8f4007426e322f4bb8bf2f230461568db96b3aa888b5d75920,
  0x770380712b05e4584838005b43ed6cbc2312dc8702f257e39083800002601c98030bce443386208c9e082800002084128260a6600be1e24ec0a41c862102560f2be20ec2b82f3e310cdb97f3b700e416000094ae82844a30,
  0x56d0fb3403f0a1bc25b0dc8700ed312afd7c8e428600000ada1f63f07a8f8770380712c82f239557af92c250c004ee042095f11c80b001c17826300db81226555c8c16726665eb69dd8411029d444b7c1f641c7a8f8,
  0x1beb617b9041820027702104af88e405815c0d21a00706609829980052118f7a763dc205038fb1ec424841ce3d43917c9612cab307d8001c83895f8e40011b87b0f60000a67702504c7bd6d0fc1f650c778e11e103d7c8fb,
  0x9dc01df14340b041c7dba3734f8c208034a694597a4a01d0420881d1127040d3e701081c408a7244b30bc0ec1020015e8c11c4afddc17514e37d612f05a83b45d2ef14e00000abd821044bc120584380769335deee0830c1,
  0x11a7bc24434494b9c080860000053182104a2b81a42005e098299059dd0d0083e239016019980102219012040067c0041ef01c7e41d0890e4cbdf3a5c03a068e0881000005dbc004c6084128ae0690801783304c14ce4180,
  0x2842b80000174629c000375a6815c985e006218000010bc1780003711af8969a05090100739ff006b34f7b937ca0a53184d4f82044302e0687e123845022068449d3306034268001ce00cff83708013569a054f8f9440b93,
  0x8bb178242538bf18128b8975b2e25dcbc8c2b5e084117ca98ce980d48e068c184d0d40a42027b40805c538ba1830497589729a538a434d12e00024120182304001222c317e5e2621dc399640c10004d8a20ae5d02e8004e4,
  0x48e068c184d0d4729c4bad3c72e1692c72561022ec5e97717e5e09776f001390ba18225c000014caab95592260c37ca42d55b03e0608000033b401a7b144bf9331d100898ce98ba0000dd69a05726044e52d258e234f192b,
  0x59cb687eae67883e0773c212e0001bad340ae4c08be54c674c0688d48e068c1be2112134351e30900a4200c212e84ddb8078007a1390ba0749955723059caacb4b0b5b43f44b80006e12169a0572694c08be54c674c0688d,
  0xe998f40090742e86086a4068283885e000025dbc005fc1012b81a460b38c1ada1123f5733c41f03b9e10c10000053e8ba0000dc469e30900a52384d7c4b4d02840726f9408a6303474c069830d42244b8b438c01d33230,
  0x1c23c207cac89aaf97912725051ca4b021820000a2551480010288d0600d13e2424c6b41200414dc9d4380970000dd69a0511a17a1a2e0024041c985e0000dc469e30900a52384d7c4b4c2002e0607944b8031687182f0a4,
  0x2832ad392ae4cabf846b2f5a6815618320830813181674c95d2d06a0e04a8522034e2304730f62124217193d27e3bd5c0e01c4f0c520002c649d788ef000398730001cc4fde10e0252ae0730005bac187c129784398000ef,
  0x4c6038520343f6b41d9c0201c00000ba4148001f2a635fc091680340660389508901c0002f0401842181bad311a00c5a3b700f00197a725fc25e1a0a412e00001840168218038c2388d858d83709017a24bb780092026c4c,
  0x4de221242b57322d1010038ba1d1669ef7ca8749582958eb48e51c10140690224f0d496c2280e0000dd69a050801344300e0d69f040be50062d1db8fb8007192bafe01c0001b88d7c4b4d028480803082f09759a7bdf2829,
  0x902350287f0e69c0172630520a82f2d010c0cc26800002924430008e07dc2f000080758ed03206c9b8268009dd3b62d02905477c2000001c0dc0004001d3b4300b41ce1b02d3b7491000070000800dc2408d40af880706c,
  0x2c22c711410b52a82680000284071000052101b12c7938b482f85d6ca30400037090235028ab87417c2e85a0fe1cd38263052718432fe068b405a00000286c4b8009dd3b4613b700d001242720be1742d2fe6cab496384d,
  0x1820015ab990060304b87d3840480501102e998ea0c10000de4e36239e301242b57323090988b024710a0caa4168303088b0013950a08b0003081bced9dc1344b8b4444304eb1d90620c8f000f0fa2203a86442697c0900c,
  0xdc6104d4de9224e2b56c473dccce11800a045c5d0e81d5270161824ac14ac75a4728e08170303980187d3be0442680006f271b102839f385c621d06402808b6443477c06b963a0398002b5732764191da1827bc1f9ed,
  0x9c2fcc7e8009ca8647d8000f93b42687a0d03981b86410003c3ccee93893db11cf9c2300f04230500cc39b680483bc780000023bc77800028de4778004be38907aa31cc0002687c0f41a137a1545e85d08a4f0240695d07c,
  0x9dc4dd2f8631fc6ca0d9ed728e4df5851168000414e99d61b026a5f0c6214420ea4140103e00006e1343407a0f93b4730640f2200078f00bad947dad2014b1c7e84811a8145a2706dc0a4e304d0013b8201d63b40cc191dd,
  0x1384160270fe7881710400020a774ed9d53a675cec09100cff0f00aa0d4ec0fd000398f0423096900eea3b48c3c000001722398004ee9db3a67586026e3f92f863168121040e640075ddb0b40007b5ca39307c39800060,
  0x2925a4bc28750c6e0278002226d9911780010c204c2f8165a4000f31ec51ca48001b4385de9470011b8798f300103e0442e79450c00116372a548b0002525080040d8184a4001073604414b10d0011b8869070010d607105,
  0x352beca100081f0fd989160001f05a00b1fa6c8824ed9dc39815ce99d697c300638369c0388730fe3f840082546b1a754ec3ac7687803406413e0242b4f8765cabe94eb38a03c2d0d441424c4421a8822314222c50c6d162,
  0x626320c00f31ec51c798007df2864fbd1352d119f8b1300000a74ed2f8cc61f9652c4c4ca9980312db8be000002614c48009ccda8c2800026948c000081e3ccc50da2c4ed4be00052ca55498ce19c000e58ef0485e400191,
  0x3c40c9f79ed0e6f886711e29cd548b1652c452650c9f1423606c942682d119f992162bec5080029cd548b3e2292588b297c1e6c4caf8d536c3221b318142284003ef94327de89a9350d05ea192142bf19a987142000b2962,
  0x9d53b011c0485701e168b304600059c3220a4a4a48da2d30c4bc42f530cf08f33e212648d68b628ebf1808f7140f3c5980086b0cc598002929014fa9e046578661116f82cca33386803dca61470460019eb3c66c2cc59800,
  0x376a608f160682f50d692c67ec60658230003394c11e2c0d059d0b615ccd85700036c558abbcd5386488f34119c00272b561660027687c9dc398058fd056180319b28369c0dca7c3705883c90d0e21cdf20825473a675ac6,
  0x1f05a00b1fa6ca0d8609d33ac7f4ed10020a7725f0c6410733e40561fc39a700e213c559cf05c0c21d43b93a7b8f127672afa486c0106412c0f4447de9d53e3550f2458b29622932864f9422f2284dc02316607dbe0ae,
  0x1681b03d05f0fa9221c38d046000414ee9db3aa74ceb9d81802c1c8939389b11cf809384780b40013b674ceb0f81805a0fe0162007e9b283608c358620cc13c5702c0a69e8118009dd3b47327c08c2b80041b3c49d81384f,
  0x1392734e702804dd00153860901105c0ba89c38a5e4a4e843506b6f8e88090557260540033366a35882800674535ea0a8666cd4690f6000e29aa8f30003bcc182419c00276b686d63bd3ab6e0481e5be06f0013b41186f,
  0x6e000a703706e0008f0376823646431306e0001b8587c4524708da01e04839909324430a3bc45f63c85b8f620a3a45409c02abf40d0b1160df19e95d2be0894e037001390ad0220000dc2c0734c6f8a774ed8340557f015,
  0xe20dc2304905c7602586f064170004353c212c001b22093b6770e605618031c1b4e01c43987f726f90f71e206412d3e06f15673c1843a8772753a90d8021e5f78ce1426e0dc8f322c594b114994327ca1037540a894c0d0,
  0x524a88a98d9000544dfa8d528464dea92190000dc155544c64a70b0000005650a80010f48b0a100004dcf89c000db80e989474068171cb6d01bc0007c36506c304e99d63f8118829dd3b52f9040c6399c982b0161fc39a70,
  0x7c82b8158460921ac39a7021a3cc37c364861c55ca50138fd40d0173bad985582e05e10a1da3a4eb004509656f6588921251502c0640f61b24154a2981bc3118b89c000051ad9050003206ca945304787b00037aa848c8d0,
  0xa514b9111b2002729ec19000035bde0142c0622945304785800037aa848c8d0222a48a9950664d60968c40001adef1bf190a514bb5c22207dac0b00001703e0609dc4dc058620cc6c8279c88373a6758fe04620a768e6,
  0x180310665850811d2700e73b89b8fe08c1253d06b7bc9ac0d071160109b336e03a31058000002980620000d6f793a8b03706e95091952454d4c0c42225400510516000035bde1603206c9c037ea848c911524a60a98b0,
  0x1027681b036001395c588100012046a050fe9c01702a3ec1700007c0c13a6758fe04620a774ed36506c2e1c80c41989ba2009e02c4e4e105809c5582e0e69c21dc2021b004178f322c598708b038c1157f06a0d27544084f,
  0x4448dc1b1d64be0e26445a0e2ae563a6d7eab49131db0d410e3681386c6a80c9c77ce1502e0815402708382250604c002a053a4644e00029c57ca9a85102000df1b751ca3c8c05c00004d19013000d95692c79dc170201d6,
  0x710200388780a4d943e9da76e0e41dc004f89043501e7ce9680d0230013a6758131681b03d05f09a921262b50c6e647501300008c414ee9db3aa74ceb9d81f0300fe09e121043628063f64e1fe1e002c020590aa1581a937,
  0x1a0574410f41eab904100096020a569977aa20800340670cec59082000438d70565161f00046e21e158004e886b2c8278008dd39e5983600004d0bce99d697df108d0560b1128fe00602c061d738c77d0036e5fc044801c4,
  0x784208003d57b26585a0003766d8410b200054ca92a2160001b702b38c234162250f92d01b04f37c6e0db88296303e26cac95d2c04e0006dc0ace302c14e23512cb406c13db91642c636cb131e63e4818914e35c30d4e4b1,
  0x3763419132426a4bd90895164f59eb93616ebec4a8002744ede10b20000d1b702b05829c5804a2832ac59082104000b136e0567186d9632c8dc82503405829c4688263e53469022624a249111c1aec94c43272e82d09d13b,
  0xa4f9db702b38c0200803411a77825361637126261419560b13e09c14e2c25a03609e8943e4b1082dc8b21631b6588411b953e334660951682dded34a31066cd6996612ce0c608200065cd3b0016e000b118a95b2c05a000,
  0x2668e74ceb4be1c5f108d0560b1128fe42ea955d4b406c13d0039472614808211200db8610a414e7183c83403a9f0e0a796c25040d31b956f9e24805011130ef1db0947b43e09c1612c44140f89b2b2574b012a0000d079,
  0x4cf000130a2726998080c80000051882a0533b40185d0e0a943f0c40b099c130257267ec08839728320000019daf881280357498c1502918497c38900020f91c99dd0500e53a03f0887942f00d3a07097f01714431000023,
  0x29e3c07a800532a40db0f0000a2d4428418c378001d83ac0a4eb82a234451451b529ea7d491521b20001d8527ce0681223319800001ced34685c610c8188229d9c0219000000a310540a67680319068d09b5d0be161db87e,
  0x2c858cc698b318c208380081f1e268bc81fa000eb02a052378da94f1e03d800001180168eb02905499c2c1d79da85c0500893097c019a30e2190640697c4ae9b73a4746074e081a7ce148221e57d2e502504709c3646f1b5,
  0x1caf006c80077ccfcd311e00000676be220e59cb20db2c615c14ba42b24390b9963564288199f21ec21e00a534c4659d10f0003506b116232000b2167660458000011e25dc87b3d1f43f1e0111000658d599f60c43c00167,
  0x9cf3607280000218c600583ac0a4ebced42e028040033461c43205d190a95f12ba054795363e97290650e03f1eb1da67900020781f204e03c3d8e090e2344506c857748564ae0fd2c636cb216720e4448791e67a4647d0fc,
  0x8f1da6790011439487bfc748040889293c01387b10e234450ac95c2591f87e9632ce41c9bc7c8f2ca1ee1b9358ce59d0bb232cf5ff3ff1b20023dcd28f33509b8009ab3589600086b1fc9480086b35c888009cf20087800,
  0x62c2609600063cc4890111000a6d471521ea000db8b0160000dd9bc36ca387280000218c600583ac0a4eb8039da68c388640ba3203ca1754af895d4980547c1fa8080147e5fb8cc3ca9b1f4b941b30650e03f1eb36640bf9,
  0x1eaa7d4802219a349921351642ddeb99a318ce05b80063e444a68d2508518000f52226d4888006e4040ec1d60766f8dc0f536a45d4611c2ba444488b22584819489864e6209b9361bec1985997284001a1b4232c4dc00315,
  0x720acebce99d63f81609829a08944a8426e4708d8d226c37c9632b77a480c41a76164b0000103b07581d8391ea6d48ba89258470ae92026eca49b0df130c199399732c620c3bc61300001f88d3ac0ec1c82b058894a31b9,
  0x2008cd1ce99d697c38a110560b1128fe54a75c6c8c40763953323314e290800c00f80e4292ba0f23311214216e2445912c3723d54fa9004433469146692d28d3891000530a53c228c000488137c4234eb1632c8040ec100,
  0x5124448e15d2def2ccb19b35ad304c00081e5345ba893366b48e33716e002078103b07581d8390e2498928b228c2dc7a9b5372a244c15d2def2c4c00081e53411289796470ba18761c2dc000137c4234eb1632c8dc81fa17,
  0x728e4c660520720ec0807c00a7c9089003b09981f8a414e8cc728b012303c4c1be3703d4da917518470ae8b72225bde59963366b5a609100103c93125164519a1bcb26c4bde40b700103c081d83ac0ec1c89816e3d4da9b9,
  0x2c6590b3b2a2220005bcd32eb3499d1a1358699860b7000ca0651b916e670ceb3d678ef45d8b7000f719d1ac16e000ec2660ae2904c00012a04df102b11a75ceb02c44b3a675a5f1b23f90b8233463103ca241801c552aba,
  0x243801ced346ae814c1943811e3b4cf748998ae1592343f4b19642ce41c5b8d41ac46488975372470ce19d67ad459e0bb16e000839672c60a01488d3ae468ae0d4232ca0bd1b9178470003397b82f07fb0767a64c5e000,
  0x54aae8d1a5f12a758eb8d91882444c0103ba4701c89100004df108d9d33ad2f8d90562610b8100587743c8fe3cafa5c38471482ec1212a23800009be207e23674ceb4be3641589842e040161dd3ae300eb0b709c3d85d800,
  0x9891a5e50c3000ca19332a13e27c004e7982528004e78ca508004359804b0004358c8470004194391da678fd2c6590b3b2a194458ba97a12a634c598c6102f0000bc33e6719e89500008c09be211a0ac162259d33ac7f217,
  0x202d006680081ec41e58f21d23fc852f618a000da9ae29c5342ba630747f819ced11a30c62aa42342f14da8e1ea334631c15a4e2563bad8b72e22f4bb22303e2fcbc8c12f630cbe8c72fc8e12c28452a33cc28d130c4f922,
  0xd2091278774cc534a71ae36a30c7811a19a58c6d9642ce41c5c0f21e2cb85291923c658d58b914a001edbc419455080b3c382ce47a99c1720000092c676d005c8b87802e000001218405e03392884b00040f18a3a1e50ff,
  0x78ece8bd1191860002ba630747f8839672c858c01ced3460ccae11a172ef88f1a6232f14bd0c30005641d196356f6c5c9b9172000008575fc02801ced3a298c1d1fe0c47400681111a780221dd0729d03b25f0c668c19a6c,
  0x2b20e85c0d75365dd9432d194240518956405e8db32c120000b39642c65641d033654550dc9c11783d4668000aebf8050039da7453183a3fc41cb39641b6570aca5f3a00340888d3c0998ee8c31e31bca214877af10d310c,
  0x17000207bcb18a3fc8511f230cf84a8009da0293311a5fc00ce895c0ae98c1d1fe0ec68c3482449e97c3b9d001a044469e03ba58c6d9642ce41c618f21d23346b09023c3fc8510361a240001591206e4de32864c28048000,
  0x36c2f04f8000740cd4828e2342f05e0002b20e8199543727045e0f51860020780d022234f000a3ba0cd330c3172f2d9f8f11d06b1e210c202bd85c80081e3c8748b867e684d61a667aef465096302c586180081e3fc852f6,
  0x4c6090e800d3c00cc2226c4e81a5100760c41dd2fa4f75418dc98a588a3788d09012a5bcc309f0d200000afe01400e769d14c67400681111a780221dd0663793311a2b85641ca6c88a15c1d1fe4e81d8d18b91ac30c4f9bc,
  0x16e7047a91836a6e4de28f36e282078951e23a05c3402184057b0a500058cb3911650c986b120140c758d17a140001f486913e0004683f088794f201101a780480000033b40188f11a99c0880a7c87741cba56dcbf9331d1,
  0x9da00c150290660995d3e540a3002f8584ce098000330060a9318a5180098129f68400b813000002091318335fd3b4018390540a53221734697df10900141743908d4e8899331d04cea944fbe47269b07b01e21c570ac91a,
  0x2343942e05714a54c5040f12a3c4740b867a689e62f623e405a00230004688704e0500b0b18db20e2f08b0d21ea6d4dc8a0140000bd8b767a428818b917800000bc0172000bd17b326688d0b0a16e00142a9229e29400001,
  0x1741c43c8263e08c4fcb9e114074130007c42351206b42242c0383f3b6098000137c42341582c44b3a6758fe4be85c119a3574a944881101a029b40e67c8e4d131e05763103481e0502602205209c704228261ec2ec5210e,
  0x45e8440d0077cee303c86900008c09be211a0ac162250c53a6758fe3ae00cd1aa53940982286b4487c0fca440e2229b701d14e098000137c40ac469d700608c162250c53a6758fe442035529ca57468ceb35f3903301c83b,
  0x4604df108d0560b1128624ec0fc290691740eced1d900a1a4000137c4148132000460ac1608d6be894314e99d63f834803016030e31da6dc0e48027c0e21ad6786900004df10524ec0fc469a35748843880d3b40e53e06b,
  0x1d22ecdc114624c8cda8b80002ed453132342ec0014e36aa894c3221a02ec001209da00c33062574b08910b80000055b0a000103e0440a2870ba0640b1300000e81703c415d504a12a000098030167188036e12200013200,
  0x1b6589b90b814054c748bb22a4514c9bc18ccd04a800544a60630bb00004df102c04c8013e0230d61a44682b44b3a6758fe0c49d81fa750f0845af80745ea94e50953b67c0fca4107477110aba346590b18db2c4dc8500b8,
  0x574a95109ca01a25423833366090538b803c2540000174a2e0000137c42341582c44b3a6758fe046189529ca442ae8348264009d81fa750f0d7ce42a358d3aa7627c0d68bd088073b876c3e1f03f225520c0485701e16898,
  0x8c6310000db2c4dec620000273a675a24488ece010c30001a409be211a0ac162259d33ac7f02640008c3127607e9d5af8781228844a80d3b2768038334229f0358950001a41320004604df108d0560b1128624ed3a6758fe,
  0x18a00144a87224314000ba0744ae5c45e97631062000175198a14e99d6471128c438c7706280718c310001626e4f486300081f04208c5f97918230ad78c66b82b2eb5164809115c2b2ca0628000f831207c5f97918230ad7,
  0x240334001bd224334680a81d226d8809b0003b84eb101a00001602b11a3414594d29c334668002b8564668d0000ca0bb32a1a2c3d888a619a0014ca9a2b83300013225cb11610ee194000538b803c318000c529ca894c112,
  0x4c800118624ec0fd3ab5f39068d5d2a544272806ad2712b1dd68c30d68bc621d93b401c19a1118a6fcdc0c64cc3288ab7b2c4498b60cc37a4484d9ae516570ac8d419a3407709d588c74900c3000b098e1201a000194316,
  0x2204ce538975ab496386b59e719b700b388999002250c49d81f9dc0189d4e40ca188deced16224c5b0198c537e6e08a8cc37a4484d9ae220a2cac8d419a3407709d588c749009b000254348137c42341582c44b3a6758fe,
  0x4cedfc2d2e28972a926c5d2e04ad692c704c00009be20580ac46ce99d6894118660c697c11800026f884682b05889674ceb1fc08daf8264001a44a8c3006244e33885fc045221ca136e99d401e0460000182b7100b046b5f,
  0x9c300e02ce20b216dbf86900075834ced9dc75e64038572775fa869000006779d60d2984318856fe16e25caa49e5c1692c78b516c14c5d4ceb88348000033bceb36e5fd3201324c4be1642fa670d200000cef3ac18c42085,
  0x9d33ae764033fc04d00448068c6d0c3615fcae4e08a738cfd40e8033fa71008095000820310210d68bc85b61890c6c48800026f8846cea9d33ae7602b0461b026a5f42e1a4318847e2848488c207e4017501004600277869,
  0x42af88469d68b4b1d691c13ae00d5d01a7cf3a675a5f6c5272754ec80701603aa358d0b2168987de68d37802877275041b537245d422801a63484d89b00026c9112626ac504d80028c2c9a49371551024fc3e94226c004ea,
  0x1c08c0989142ed8a4e26f12af88469d68b4b1d691c13ae00cd1ce99d697c388fe54aaea754ec806a8d6342c85b016039fe4100440807c3ca76108900130148260576dcdc93e0a716026d3fa8237c26c0000e04604c488c2,
  0x1582e5a910a154001a2b506a62b4550000468200989142ed8a4e26f12a795f108d6d1220054273f33a6758fe08a75a2d2c75a4704eba5f9d53b2018f58d46d62289d00075c508987151144c00011a148261e03ba02026000,
  0x410254eb1d78b400d63aba54ab48e089b7c8e4c0b8573b0010261e508a27c4800d014da1f005e4483942e0981b6274a6c451bc9f88d0d22bc4614295315424c9131a632c5c51802000cc998093126000b697b16e2f0550f4,
  0x8067f9040137c423500448068c6d0c3686c2bf8e0ad2036b1ce2c5a0067b42b80001c08db149c0269bdf108d004694479d60040000702302624674ceb4bed8a4e4ea9d900d51ac68590b602c0742e9bdf108d0050ec7f1fe,
  0x473aa74ceb9d900cff208026f884680e12285c0105c34a144218553ac794ec038014010ed802000008070230262450ba087c42342b9d60b80e00836876c170004ea9d33ae7603c071320ef23b48c170000239d53a675cec,
  0x10014511d35fc98ce880500084daebb70fd001240510000380105839013674ceb498195db80700b00025a480a41e0633e66dc12c000e672600c118000273aa74ceb9d8f88468230041a4d2c480aec6d0bb610dc8bc01000,
  0x7ea00cfd8050000380105839013674ceb49818432a00026f7c02aa502204001a0e38cfed33005000b496380e004160e404d0c29d81fbe809411d3e04b3b87640292b8ba014000019da00cd1b5d0c21f83b2020a2edcf4c00,
  0x31174e092b5a4b1c288000053a6758580c61992604b000800010139d53a675cec01c160309c89c41360227600a0a4158460927bd2000b5727f1fa8050000380105839013430a004ec04e74ceb04601610047480bf95c9c6,
  0x7eab1ceec5a3da00c259c50223bc1086b00a0000080330a709b700b38812c002000273a675805096145128290567bc0180b01839c3686e0b68292608400a00025a0000404e74ceb0d81e82f8884909315a8c110ae6527a02,
  0x28022503209010154000482c29582880000a120e7802036038370e700604d0008d3de1b274ceb3950d01a1fb3e07e56836e03a29c258000b12700d80040004e754e99d73b002a08807120ff31b068d850c1c15fcae40dad2,
  0x26b342e1c181f0420882e11b3a675c20402db9d509012a4b9609681d25ca0909876052c4c00081ebcd78198130000498a82d02540000155e24c00125268ded5b8eb1200000e81e754170000014e815c0000e0dc39c3620e,
  0xb87040b8981362404e8a2582480b8c1275cec1d88b50ae00207c10822120e78020365a051412296ec05100081f0420884839e0080d9681d25ca093c65e0ec05a8a20003ac740a813a00000a59136000241cf00406c73803]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0xa21543f2060100290488910afa42e1c10ae4949a0a056e3ac2580012a38d56ac52d015c0004839e0080d80e11c1b83605501a15d048850aa00207c108220b846ce99d7080241cf00406c73803026b350080d4121ec44857,
  0x687e0fd8113e0728fcad06dc0745381d00004e74ceb86908052010074db99785c0000380980301671873b6e0b6712551410aa0000284839e0080d80e11a80009ce99d61b03708e1ce804019ef59a12c083e45d40ba1003a,
  0x39e0080d80e0b614607c1082204e1a0981362885416a2d6265dcaee2182bc5b2dc130001bdab225c2a0000955824b8510002d05ca093ae136000cc98f330b6c4c0000029cc480000960144684840004e74ceb3deb342e02e,
  0x26cbc241cf00406c4e895264289789943326387f9015d0be0a43dc7b6d2ca69be2da33de9b3012c258001682dc5c84dc12760ca1930b529a33de98a200103e3c0fd9a31ea3ec7c1320001708d9d33ae100489d53b2024e2,
  0x5d0bcca40f213c2758313212c00000acb13a000241cf00406c28c0f821045b7013400234f783a65e914b40e82dc5c84dc1213a63c990a2650c988194d19ef4c4d800002b4451000002ab04e80081f04208afe6dc2341d243,
  0x19ed1063b43320b51a31be03a0017f36e11a1217502e9d33ae100134007bc1d2430669141212a39e0080d80e10a2243dcea9d90127105b0a303cffc34439064052061311da67c789a2264d81b13682584daf1328664c7101,
  0x406c2a81340023522acd3de12c074ea9d33ae7601d1ccbaa0ca1c05d08052404074db97f0249c4cbd2185b0667fc2892a81e1ec4489012c839f4c7699f1e2688995fe6c0d89b4136bc4ca1991feba0a434d69cd2ca68bd,
  0x3e0f80fc8174b8034000020273a675a0000a120469cf0360380e8293de00c0580c1ce1b43705b41493042005000014241cf00406c0708d9d53a675cec0960743d05f110309264e210a2120226a8409001a01d000014241cf,
  0x9d33ae7606c390160070690dc2382408d1ce7fd009e300601014acd08a22439083174034174340208250300803a0007380302603a74ceb9d53b03484859a234f182908a7fc3900211281522bde0347e08580d0ecf9d02042,
  0x1ce7fc01acd08a224390701740e8f400401a0b82e20940c02002000096120e78020360390288d03a01409ce99d61b42da4c49e21271a450160310500b000074028029d53a675cec0d20382c01b180d882580000a00809cea,
  0x2827080280009a1b43424f490080020009d33aa75cec026008022d334a1a67080e6c406c010000260142584811a78c020290080002584839e0080d80502602c73804006221668450080002584839e0080d88d026014f181d,
  0x20e276cee7c6db97f08a0e8231b2ad258f168151df04a2ac3f8344921697143a01a000012ba54a98ce980c00000967a0d41c1c408a113a601d319dc57400c05800004894e486c7e33b537a4856ae65010740ea96e55004,
  0x7c6e0cefafe022735c92630c89100e800002f89b61a35a400d63be38b4bf81602539a99d3186448804c000010700e406813006f8db72fe114734f588c0e898d0ba0c4be02971064724034002243467c02e8743f292c09800,
  0xd8720330670c4560118584ecf881f80b0d69f00600338c771b72fe00e710451cd03498dba0710f09b80680b000005f100d0700e5f1b6e5fc228e69eb4c6fd5223f70e2fe00982a04a9d1c91d703a1100483436603400001,
  0x8140230165610b8106b2d858dc49282045f145543e8b0d1aba4c6069ba0fe0e2a95ca21120014a25cab898db8610a414e7190a8340f8f9d3e00816077a2904a3da2700688281f2b226c5089e034001f218a03400002,
  0x5fc73612bf97f903e08411959135fec26096690972c11c03b5772c9774609552c415212c0004b24f0497d04b00139c9084b0004f49f13f088110000015da1100001447005000001720094004e88440740000241838838813,
  0x5ba6680a00000405d2fa630067197f1cd02c094141dc47e8f1c7b9b0a40d00a2713b41dc9507008812cb13721c25904a2c23484c49397f0aa4e89e3c3028000902fa6004d8d3ae9608424840bf614c14530550010912fa63,
  0x960022945108800207cac89b142278250006b82b28c512a2c6a01d000008019c66dc5601402342e040800136b2d858dc49897130a0cab4cc9197f01d3e2f892fa6302ce98e68170d40501fa7630896838365088b7884ae1,
  0x5784a02b2de212419e101d0004f89fae40ac001b28555bc4f82b0f90b83e1b90e10ba5917209a5781540046e1b83756405d000156079ce3d43917c85c00000572856000424830fc5d8154000528aa87d160396e607412844,
  0xfaede003887c414838b65026998ed0550d45f80e81e4b40740000205008c0595842e041ac81a01a05032003022e21f105238cdb8800716ca1e009b6163712625c4c2832ae2aa1f458e9d388344f82c00ec5204adc870964,
  0x17c1b65524f282081aca480240411aaea8eb064068000040a00595842ef8811810022d65b09416371240680338cdb8800138972ae260140c81c43c3880969b80e80d0000341400b028190019c66dc56011a170204003c011,
  0x41a9310f06d95498d27941040d640800702800d22b5a0640fd3b80d000008ac0237be04e551416b2708080074c6e19f280302825c3c013000005140140000090720b41a044389d370c04c000022b00a005a1701a18c2ca5f,
  0x9a02c0000500a0000280b00a00005c48636d8406ced9dc77c05800004d8a4e0590362450bb5938404931aba01a00001028016034268630b29300201341a184058000042f8714ed02600001028016560068580ca18409863,
  0x96000010e70061810288d48a98dab85181e481fd168566bd0b51995dc0fc0000201c1b8738030c081446a454c674c47201020d5ce104859af890f07e44615c0400a24a82444be92682815b8eb03a0021d01b0b2f88ac06c,
  0x5c29008800004014241cf1562340586001c814e406e11c39cff85140200e07acd48a7bd319d3384041f223e02e0b80e8850e4824041d040cbfa1b87e47a2e2463b491d23c1f84b1d63b15881d00012c4992509600000aa8,
  0x486cbce8033010029f388910a839f4ccf9a2bfc1f8eb1c612c818fa5ea044000a20964e825800002b602580000439c0186040a23522a636ae7084a9252682801f80000481446a454c6d5cf783a3a612166810022cbcfc36e,
  0x11a02c072050c0f880e8110da16e5524f28221ce12639d608122b5e49000c0907602879e4bc960220000101d00a120e78ab11a02c303e201c8147385100703d66a453de98ce99c26ae0681d0117c88f90e02e45c291b72fe,
  0x41a9d9073e24c61c4230499dada21b41e6dc044000020d81343185949801009a0d0c202c0000500a00001005090234559cf0160380886c03a16e55068008505241c256a3a9cc8050007fc3a0754b60740000200a120e78ab,
  0x4f89539ef0b0194019c8954504439c2024e180a0710f018c4582000001415828022081f107f0273b6770340c61904036b6d01cc078ce3c01e419275022000010580ca18506a0b0c69a410000004720330670c4b3c2c073,
  0xf911c84986cdb92eadf0a41557e13325eb082900024048d620550004d86f9385d21480036e0481342880086cdf0208063b2134004ed1de339b700686c7642084b00000a774ed06618c3106b4722b81f80000289c19800,
  0x246f599099e29e579ec28c5123502f80029a088df28a0ba001b74ed5bf3b8ee9f03f298c029d900c781b1b95093112230550ac15c9785c000c4d8a0cb1b0a542b80079af589b05600048091bd66424d8a295e686a70af855,
  0x99e17c1112f7ac4d8cf2fb044000014ee9da0cc319491c2190328df27051de2102268518349367b2f58110220007c0fccd38f334a3e47d8fc4a487c82907211a414f2bcce98cb131a81a4002fc5f6518588925f419400120,
  0x9ed84a081a160c6e55cb1893130129622ca3845a05209adb8612df0b80c820b950ba0882b1202461559094f0440003185725e158a71b529ec819717f0ac0003285726c37c9c14e29ed3c2b8009dc780b29dd7c90650e476,
  0x7f3ba768330c6e4c3f8734e00d1318714f8774351f03f2900258120a3068a08229540880000202201415829050082774ed06618dc9a7021b1550fa2c0880fc3f8343ba7c0fc8734c69013e06a0e212c050120c8f925a036,
  0x1e0183e8780407cdf322d048fe01c0347d07c4ec8128da730d50060000f0209d9040000010050500a4158110413b6770330c60fc110580c32a91c94115c118351dd49e7c0fca424c60920d011000008088050560a414020,
  0x7c93b43103f41c8e4078460921be1b00d00000802811410d8a2401b636d8406ced9dc0cd1c9f50c818a4ab5e9d7069b72fe00c1fc1a22d08208114c3871a018000029dc820fac956bd3ae2431b6c33b60d2fe6dc01428423,
  0x6264ec591471244d1891b9196c50998a386cb002097d1665e07bbcf03c0000100b00c120e781b11af8a774ed06601414a051570e82ca700e21cc0687f0600b9318fe72603c1b85e0240c8672750f2044002631fcf8a7700b,
  0x2c407a0d3e4040f44a41476269f0dbb6e86c1045d8c923a40811341324080000415f6f34d41b7176bf08e8c92b861cbeb4766a354110002b85654ea9c2bc080000027c53b9f201e4f8e4c708da9da0cd380710e605c583cd,
  0x94327c0687f05c0d0181f54f8044403e90d51100f02019c054030000040440580609073c0d88d40a2ae1d0590e698c7f3e29dd3b4198050529c03880d0fe0c1f482e888200fa83472643479c3b14252600bef9432764f965,
  0x1129ed2a08e00a0000100601c014140290567bc018e70dc16e5514110e708092637d03bc1a2fe4840140000200a02c0304811a814559cf0530ea1d81b93a16600be24e01ce76cee4c60cdc98fe0e2435f78f3142588b2949,
  0x9da5cdb0c5802c0e20d36d5fc0180000500a0000100601c0143601d0d01680206d49093d5a818732708750050000080300e0c001424448708c6db09c2382d640b01c5a404003ac78b51711a1d98bb1b41905b3549a11787b,
  0xe0440880000a008eb02910c00c060c00b085d060130c8364388454220ec1c8103f40440000b39019c310580180300008d39ef880d80700000809a0d0c20180000500c0140000206a0c413995454122243f407c0f40fb1b,
  0x49493124664074000053b075c5281523453d48815000014ec1d750aa108d015000004e81f55fc11dd20010000080284a074790098009d13700880000401403064022121043623ac7900d83b0748313687100c00003063,
  0x3ac0a4eb80b04041cb38db044cc9960a30481949b1386760800013b272f74120002604b5970220012341002000103e084119c123a094900406b9e4c91040000029d788af4248820000014eba8c51646c0f00036e5480e81d,
  0x5275c01806016030600587c485e4c1a35747087f3740e20686c8c83a08910aafe80429053811026760080233ba1321b8019bc27e4604e9be781d488102a6bcdb9b62a40740f14d29e080008000404809112365c08000005,
  0x410d88eb1e40372701d89142e164f2c986d002a6e9d00230080080000a018058073ac0a4eb803002198318590da2ea25caa49893c1d83a4c6058b82d2038b1d1b12b033174e880842c3ee3a80a83279400800004014039d6,
  0x22656d438070013a1158060000080280b0033b8ac006090820eb1e40700f01d9dd3ca7c0049f90bd16421001000008028019da02e770330c6560d902b05a758f11cf05c06c3f8734e0034388060000040080000401400848,
  0x40140080b5a675a7083e07b169043623ca7616381b938b49f10910b2729b28433e823c28415930048052580707cc3837446e7400f85d0e20193680735c53d40807000014eb45a58eb48e52083ca028ed9d88726bc52a8f,
  0x45adb80500000a025040210c41ac8580c000008028079da02e770330c818c0082c9c20a9029cf3c406c171040e69c1318718400bc0486b08a9b42480900000800ce139e06c1510440a0b003ced0173b8198634f414c04800,
  0x5a4d967680b9dc0cc388640020f81ea6d410794079d80c7260eb8383c916516be17da1080fb6e0d4fb20f41a7cee640901a39803400005004024241d60020f9041e56c406c03ced0173b81986393075c1c03d3e0028fcc1e,
  0x3ae7900d84007c0f41c49858e794ec2d201e031b28714da02806afe83d068ea01254a0640ba260d4f9c2a0500841ccf943600c2042e811002000029d853b110ada8a53044c0880000a0080500c012d880d8483ac01c202c7,
  0x2c2103924e00400002801004234f302f552f89028e73fe114018881121c8382454c674c0820944602004000002038038000033b4300ea1ce1b03405a76e922000060000080280b00201e76cee06618c32009090821b11d6,
  0x2015bf8010000082400300001801003004002708030060000080500e759bfcef05216d129c97e2012768c24980980180000a00803a0511a91cf1be25520a40406d0dc16d27ce3030915240030241e83b1c63a60515336e,
  0x800400c02806002024b800100001000c4b0020000200500e93c0280000201c3680700000c038059de014000025a40080000258e0080000900516801000006014eb00900001000caa010000008070b601000003]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2.refute 11 11 2047 63 1445 86 0x7c000000620000053a80a96bda2000000baaa29257e202a4bdf88003677a2000000ba80006d7eaaaa5bffac0000006aaaa595f885a9677e2000fbffa80032b5ea0000053a800000000000007388000000000000000000000000000000000000000000000196594003677ea00002dfa80000000000002fba80000000000000000000000000ff5c0000410047bff5effb0413a01bf602fff1301e000004556820588552ff00eb73501da980000fbf1801e29800001e802f48995ffffea17efffffe028480f9e7417fff5cebfe0cffa0b5fef9ffecfee029dfbd6fae7ee0fc5eefabc8fc0090ef0f45f0000fc7ef0fe7f0000fc7dffffefffff0005ffdfffffff000ed0fe7f20000002000040a698617f2d6c6f7afde614fa56eefdaf9a717f0e90086d061f48006d048613f3d4800690486c1f1d5809968d9038000078fbe4ff058000078bb68bf07c0000781b258cf8e3e004ab73d588890883088a76f69331aefff7fffffffffffff7ffffff95ff100922b3271e00e6fc1b000001c0 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
