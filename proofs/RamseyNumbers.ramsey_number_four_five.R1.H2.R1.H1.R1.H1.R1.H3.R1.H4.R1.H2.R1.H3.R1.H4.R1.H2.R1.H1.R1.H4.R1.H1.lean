import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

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
  0x564009464c06018002419080000804766410001505a408fdd9764008fc169123f002400563f90e3f002400563f90a3f0023f056419000094a518fe408fc0094a518fe3f0025193016058009464c05415,
  0x93c96954000902509945950000541805d3a94c005625105c1700024054169023f561580024f25e44000260942488c04014075164300159948240900056652094250015994826098008fc180541690159,
  0x8da3890e2300d3a2589781639814009364e284a2702590009d2a0ab732580015893e512f8be002339589d95c002be56958008ca4d93a342b89e70e56002328d2330024e936328ce320024e936328c800,
  0x980002f98597c0093a4d71a5e002229100100a54954b62ce5c974002f9a49700093e4d938be2e8ae89497258bc962598165a279a76a4b726dc6628a496c002f8982658a630a59680093c17060158ca34,
  0x96e5d9826298c9e294a98165f96499260b26c6600024e935c398c0098257976229100100a54954b72ee619665a988002f9a79840095e5d8880100a5496e449549d2aca8962082ecb226e5e6c4a52665f,
  0x20083996662749e98e67002052847899a66000ee61a66001599364e2f8c03d9c71ac7864878002519324f300c000099261b1994003b9a5990005664f948ee3b8000942652a6200222912570040295255,
  0x601686a4388c034e801011f37e8335e1e65a44406d6a9a4000901706159098258fe40058155624d93a4388c034e801011450a82b5295a290b6334e071e6800260888020066291257954ba2ecb297264,
  0x9a9fa0c6685dc3590e2300d3a004045146b1a51e7996a10d1f4bcce38419739ca2cd2d2e1e59ac0093c170601505a32094248fcee8d21a90e2300d3a259789a51e4ba099a800092400563f0982505d58,
  0x86a058d2368e23a8f23e9a9fa0c6685dc3590e2300d3a00404514969ae0920c8b4b9e65a84347d2f338e1065ce728a2474a67966b0002609424900158ca3f05c18059589364e86a058d2368e23a8f23e,
  0x9364e86a058d2368e23a8f24388c034e8967ea3e9a26a0c4355de6b334e09b2091a51e71d6a204ce728e000018059589364e22d2e71d6a1a8e172a6c0024f0982509240056328fcee05c18059589364e,
  0x287f534a12c9c0704659b000900158fd5805c160624d938260961a90e2300d3a004047e869479e69a44c1156a3381b5016902833535f6284b2701c22cd0252a6b0024093c17056320923f3b81805958,
  0x90e2300d3a25a34826068140471c6c335887395a144ef1e9b7879a770138434a13d1ed3d0008c8158fc163b95893c17060be3024d93a1a90e2300d3a25a3481a059ade69a44c1151f5a98806c51501b7,
  0x6688600232060158fc16560173ba4f2f8c09364e3821a90e2300d3a25a3481a059ae092388d22e6c0fcf419065288cb7911f620516dc7e1fdcb238008c818560ee8fe400581594a4f300172fa4d93826,
  0x930be3024d93816560179001594a4f86a058d24388c034e80101145259fa38206239780c4355dc2a0acff5295a8240f290b3334203d60871d40218e63aca56d1c05a167188a10643357151538ef26d0b,
  0x56017930be3024d938160621a90e2300d3a25a348188681401011457e9780c4355dc2a0ad4a5680e03ca42cc2333420821c7500eb295b57189b21d5170033285674f01d238008c824098258fcee56418,
  0x93c170963f86a4388c034e8968d2094155a08140004045160629605718876d1c014c626ddce620ef878434d97a21c0005c18055590982590e2300d3a00404404b3528e00023293c24564260963f90015,
  0x1b5c4164008c817060158fc16300ee93cbe9364e23a1a90e2300d3a25a3481a059ae0938208219b521c5971c6c739881f47a145b87009218c6d71059000260924c9023206015059599364e2f8c03ba52,
  0xb0431111f620ef5215d0242150010295547943108dfd5e41d0b53c880a14458668c99164003ba3293c17060158fc162fa4d9388e86a4388c034e8968d2068166b824e0218591f89371c6c7387a70063,
  0xd5779ae0920c804b9e65a84347d2f338e1065ce728a2474cd299e516400092322f9580955994a4f09a4005417930168fc183ba1a8163490e2300d3a00404514967ea0623a6b16465288cb4754a7902a,
  0x79a691112f114315a9793841b3e1405a40a2dc33535512858670858260992e9ba18c009024f09825056320923f3b817060169364e5621a816348da3890e2300d3a00404514967ea3a8f0598fa689a831,
  0x5826564250923f86a0590e2300d3a004047e8a25282a18d785dc3118c00900242fa3293d59098250563f56017058183ba4d93a1a814a288c0490c034e801528f60a859258978d1a569083699457e92e,
  0x545ba2e8550024005815094248fdfa5e1770c47e0024f09825091598fe4005815930170624d938be3008020dc790e2300d3a00404514970acff9a15a36820500b77186e64854155b11b4009001706015,
  0x798590024093c26094240563f8c8ee56017058189364e2fa1a90e2300d3a004045149625dfa8d059691a520c806986371c6d1f92e79a691112f114315a9ce06c6c1c1405a5c06140a2dc33160541554d,
  0x4b54a7902c10c44551e55e44508c1d0b5e00306312df10249d881c34588c7206300240054178fc160624d93a1a88c0390d404e8552780a011fa5a56c0cd16545c82748c70c63000170624388c0310c42,
  0x2609424060158fc169364e560171561a90e2300d3a0040451410279c62d8de4b5e4794431b4009002405416061580982505d598fe4c9364e7f45586a4388c034e801011457e9400409e2ddc62d8de,
  0x8486569e6878420bd6b0d4377ce1d7d44f0700b7a53d0306d001588fe400541805c160961a90e2300d3a005fa18c1a06cdf5686d219e6878420bd6b0d4340ddf553c0918c005601606c1a10c445ac86,
  0x3e8fb688f36b09b66cdb6705669cb24c14e248009364e719c32f08e0024005c180563f0582586a4388c034e8017e8350ddf55500e21c005624c8fe40054160982505c1886a4388c034e801011fa0681b,
  0x66862188000901894a4f900155602605c258fc169364e564ee3024c2fa1a88c03878ef90de65013a1549e00404514100289625dfa5682f21d6b065e45c00d0cdf35444b275e908960238af40da42cdc7,
  0x878ef90de64e80a004047e9790c062529557902c0d84f066204f409031f124c009024f05c158fc16060be9364e86a4388c034e8552780a25897011fa03a204f0365449d238af2eda469cb3260997018c,
  0x4f0b32c9c069ca1260996309200240098240541606017930258fdfd1b61a88c0390d404e80101145040637e9e6878420fc9208c1d24c3521d7a0bc87002400565293c168fc2609417565580621a88c03,
  0x93c17060152fa4d93a4388c034e89625caf2eda469c982658c285c07047c24c0093e3f0982505e4005558058189364e2fa1a90e2300d3a1549e2580125c040c02d5214a570092741907c8e5acaf075a4,
  0x2cceb539ee0d8f40024f05c18054be9364e90e2300d3a2bc9625cbb69dc0260992858c3ac00900170563f05a4c0621a90e2300d3a1549d0249e7e823076204f11624cdb0024e93493719c37208c24c00,
  0x58260961a90e2300d3a004047e9f37d4363d40093c24060265615905e40054258fc162fa1a88c0390d404e85527801011450400a258977e9480249d36d5a5ac195702c57422875604fc4509c8e2bda4,
  0x260942405c180564d938ee9464f90e2300d3a0040451410259c670c8e22cba2b93f6a8bf39499851380023f058183d5fe5a42e12df94b400900158fc1686a23011fa539ee0d90d0024005c180563f,
  0x274db5696b0a4193d5141150d03093184604592d4e0af2eceb1c1a469cb35809979422439ea1c0002f9346a0574399e4380093c17060152fa4d938c090e2300d3a258af2ed0440da7709ca2607066c70,
  0x21c4311179248f41c1510cdfe5a42e0fc4f7c40c035541150d0753d7801918c00059585ade50650d00026090170625293e40055582f8258fc163be1a88c0390d404e85527801011450400a258977e809,
  0x5682086a2300e435013a1549e004045141008c0f0380d258975a16a0744b4f1f70b9fe0cd512748e2bcb73ada42cc7000240098250901505e3f058185621a90e2300d3a00404515fa7f4631b54002810,
  0x8fd5890015094175682086a2300e435013a1549e08c040054a5140f039fa5e8355ec700655c0c220779160d8225449d238b736c93538451196f1180093c260901793240054250623f058be5e9fa0d57b,
  0x7e831868595e82b90e2300d3a004047ce6913c3387455448325149625d4a0340e7d5560bc9e879485708e110192bcb75ada408cb37b0eb0793c1c0008fc165661a164630a82b11863000240981893016,
  0x1c0868782f3d40e54d540406300024054260955905c188fc160b2690fe1a90e2300d3a004047cc4f874595144421940041540340e87df90882d7fc860024f091598fc250981790015560162fa4c06063,
  0xe435013a1549e08c2a010015294503c0e035787e8311183579a1e1384b3bdf6545e90c09d239de2dc1e18862002400901805416098258fc1786a4388c034e801011457e85918c310c9f39a57a0cc3f,
  0x1561a90e2300d3a004045149625dfa18d781f8310d42a0ad4a568460380f08c205009e18845141e7139515389d238af2dda43acb3118000924c8fe40058155641894a4f09817094631f82b5682086a23,
  0x93a4d1f82a86a230124300d3a0054a118a225d787e855451452918b2fc2b56823039de03c350c5f65443089c9d5718a066305a22f8a2298aa2b8b22d8b8500024f09159098258fe400581593017060be,
  0xdfa0681b5696b0ac351f8f51102f8786200017564260963f900160564c0621a90e2300d3a004047e8591f82a0ad4a5680e08c500d84e79c500024c090250623f5642605e402f95805416946529424f,
  0x8c817061582fa1a118a290e2300d3a00404514a4154978d4af8dd408e4df83063002400563f05c18560161405586a4388c034e8017e89e44d400681b5ac350dd560dc005623f900150595905c5086a23,
  0x1c05f14d8b1680093c260942405c18054be90e2300d3a004045149669da92d8700024f05c180563f05a4d938ee2f9c311a1a90e2300d3a25897710751d1c563d912085a6a05a0024f09825090158fc16,
  0xd3a258ba2b8bc6a4740024005416090258fc171421a88c037e8355e17a3d4440be1e18c00098250924f05c180563f05a4d938be86a4388c034e855274970040451446290a26289b70c6316891221c5,
  0x4b8750024093c26094240563f56017058189364e2fa1a118a290e2300d3a00404514a403c55258977e9e69a4450c435535e806d405a49e0cd512758a26c981d1c32bcb72eda71d00093c170601590e23,
  0x930188680e0dc5a90e2300d3a2b855274970040451446290a26289b18c74034507e9f3875785e8f50d84f0be1e2195c0656b08dec0793c2607513c0093c17060152f8ee90e2300d3a258971c0b2691a5,
  0xb84f00240098250901505c188fc1693cbe8680e18a2300e4350037118a24e8010114529055258977e89d6289b168ae2f04f4518b144536ac701e889691d22dc370024f2f826090258fc179001556016,
  0x8fc378680e18c621d24388c034e8010114503c0d7e83112d510cdfe13c2b5e5f10b84f000260942405c18900160563f7e83186a230103790c034e8015140f0386354433189fe1d04b50010034505edf7,
  0x9002456417060158fc16098250de1a88c0490c034e8015282a1f850515fa7ce690d8330fc8654d540404f000160963f564261421a88c0400c0e0dc4f5e8f50ac2f520370024009825090170601505959,
  0xa87e0fc5a0304f12c2c7e8317c455275fd1b540278bb2e9c31880009159098258fe40058150615805c4f7e8310de1a88c0490c034e8015282a7f47e1b54051410140354341d0293d065e47804516800,
  0xa87e259a76a92e1c000564260964005c180563f05a4d93a1a90e2300d3a1549d13dfa0c437010015282a7f47e1b540278ae2bdc318c00901590982505c180563f05a4d9383786a230124300d3a0054a,
  0xfc4b434231680c7c409275f9779160d8bf5546218c7026099631a128464445c11d1a24e4e547dad8412e0d8009364e715c3710911d00093d590982505c180563f058be3b83786a230124300d3a0054a,
  0x54409798455340c7a1790b42c77dde0885a000245642605c188fe4005815930259464f9364e3b8be13dfa0c43786a230124300d3a0054a0a9fd1f86d5005527945040355e4463e02d450f60b05025897,
  0x1b4f85000a0409e0d9e67a169114190cd4d5449d168237953f474bf6558b180672847439cba7043600159098178fe4005416060250d84f7e8310de1a88c0490c034e8015282a7f47e1b5690cd4002835,
  0x5642c118005642a0ec00098250903688801009450183c0ec3e554370024005424098255663f05c16061589325193cc02fa4d939fa86a2300c0425e434e80151455118500dd4a0a87e13c310d5147f579,
  0x24f948ef1b400300be6d4630024e935c118800564f6168008ca36154008980390e539800404a6299e57956549844f14263200832766613c003b9aa1400093c1706015890050193a2589e2a60713c00,
  0x2482d604590fdeb5502312220025f178c0c0753d24c0005c18054360982588c0390d3a004040f44b7cc920000904dee22000560e121c00560cd218000d8382080093a4d7087e000ee68c750001787870,
  0x1805500217983f12d53555650ccdb00024564260955805c180da22008015282c0dd45018051304324c1906de54fd400e8220521f334005642609417054160924c0613b88c0400d3a0054a0b02a7a221,
  0x434000d83e43800095f543400094267ccf50001505a408fd5a3d00009959094249301706009888010094501805528370b2207d4885f5ee08ccd798db12c147e4e10024c098250901805c158880100945,
  0x1180a89a55025cc16865734621fc7d18dba8f8831b4582946a6b07082c751f882218f121ce13d10d44511000150902505c3606146890050193a09c2952e1e0283c131e87e44b4440088802004f54350e,
  0x4747e4a0ce4b5d024c58491347e481000ee9364e564e01f081761c86fdc23d86b3c46161d34000ee6b52d00158338ce000364a528000177911d00158379160015940501000364a11200257156388ea3c,
  0x101298a6795c0a954099501404e052851144881490634e0f5555391310224c7e3384f00025099f37d84c4e4000d92a4e0002fa06490001f062814661ed12404558e23a8f04690e530dc0a8f916204a5,
  0x10129525a284982644f99c8b23111189461a06116d4f184003019d53c0093e4d938c02622525e5a285c11a06666d46000ee6fd110022600e4394c4f2749e98c4f0004f89a44994982640390e5398037,
  0x669195e00094c375a46d1a5b21c16a1fcf55ac4c21c935dc00300be6dd6b000364696a000be300ee64c651a869675a316c690024f145690003646118000ee855680024e935c059c008980390e5327644,
  0x1f86a17d7b85057184002f9945ec001862600e4394c9d9100404a54968a199d6798262168992796813c8d194621d5182604695c0a9540905013255775e1ab554f15e57a000360f43e7e579000362665a,
  0x87dfc0bc0d604597ac400d55461400060177997f000ee6a97a4cd7b4cc000d8260917f5f83d5ec002f8ee69daa4b97a0022600e4394c9e2744f9800404a6299e54910992625a2846159c5a191682357a,
  0x5641790015885f8064270a55c5802c0895d618009315806016091590982505c36516240141b4ec3e0f421068066142c5280d039e97a8381394c614009323f059580d817900150903e0f41a5682106d5d,
  0x9689e70e5b2e94a6a82c20133719e73dd943dc009364e721c339d9400036098240963f058185601790015565390f03851d855304e618441321d601f40bc275781c4f4190895c5742c57800560258fc16,
  0x279c396cba5282c87d337e5e73dc2357c190893f3dc0093c260942405c18054be88c034ea56004045149625e5a3dda7690b23dc0093c2405c15098253b9599364e0622300d3a95809004045149625e05,
  0x24f2f8c0098255664d938ee0d8a1464148c497024960043c2649864d9b2945870e5b2e94a0b1f91a5c622da54a5341a40005c1593e4d93826095590624c8fc16560148c4970193a02496004108165a,
  0x2cd2a46919289d66840093cbe0da2325da42c87869d1996934000363012a4a6191e0000da4f2f8c0098255664d938ee050098c4960043c28469648a570e5b2e94a6a82c200837e5c66a478194f166069,
  0x4e809258010f03d3dd1a1a5341a40093cbe0d826095599364e3b8c00f4148c4970f134690512c92a4a5a7845b72665a2605829612465a12354a7602c3d86b7e5c61f1bf3c45b679876745f4d0000d929,
  0x3c85a3dd8728461000ee64587000ee664f700036060258fc165615993017900150903c0e231018104e801025390f55e050694ed4376c1908a1f7b02c08d5c7a82f0a4435f4690024f05c18054368c406,
  0x2866773065188959800404a62169cd13c8d4625581c98264460280995244050131d5775e1ab554f15e4800004f8980390e539800404a621183b99e5702a55952442749e186614cc505fc801a5a9978f8,
  0x9800404a620ec0a951cc460801f86a3e0951a56a55480000618980390e5395e05286677311895607262600dc0a0101295013200a54909521d6a24cf55544c20000300be64c95000618980390e5395e05,
  0xdc0a026549101404c8022c8c99111189461ec811a06d16d244cc705dd4f1a534310ce0b4f5135f916c000d8180e44d12d6d134000564005d5d5dc002f9a84cc00186052862600e4394e5599e5781c98,
  0x93e4c564170624d938363b8be1442c4ea25259a7690576a12b1ee1f70021190653d940704991f52c6adf93c5a365ca5200003ba091a400186052862600e4394e5599e5781c982644f9800404a621183b,
  0x8f08c8f9f9294f11d455000364ac8c000ee6208b0020528607264460ee4394c370281422c8c990694446244881168711a12420134294f18510d881794c9785557b334810024c08d78000c067d3400015,
  0x988460ec3799e5795409952440501313c61814a181c9916c817305a46064195cd1888d155114755561cd35e5910b44f000168fd5f644005601961c000d91944400156381188b5a5b26f07f1f63a5add0,
  0x5ecd37e04219000061e734c0005a3f095602040024d91130e51a87d000258746a00015584640024c084610003646c5b00118190651a8551887e4747d24511740550015832c550022600e4394e6001012,
  0x95013274a8815242005559d011f1121ec69189331c4721a0664d0642411d31c550001805de67a492240004cc460ec824a12d7406d1605b5de0b7e461310c72402d190635ac7d0886a4fc81130315e103,
  0x59c651887f18d6b234660004f8980404a542dc0390e5399e6095c0a05055956619125a28409988802625c118375fc702486d7e5464207f4b4635ac8d190008980390e539566126244970370101298809,
  0x5dc58188651a1671ed331c4931104c3d4724e02d5ac7d18c4f00024095801c800254ce3254f1c400199284b661160991183b0dc0a1f07f59c635ac5a1948f735ac278753c50d881325e17b3345800101,
  0xb071000160613b1a00093e512fc660023f095431900005a3f095db160008fc2409541154000501204e2690c030124494e540265502a5798267988370ec4613cb79865c26055968a1200644a0664b46d,
  0xf080000821f47f1f40005de91fc000d8391f4000250d0dce18807b1f00056426094360602405c37888020054a0b02a51406014380e5e6604750fc1f7907b00240055fc808311d40005e40055595715d,
  0x4b0b25197a3c40093e320da4d93a2225c96274a88d205470e14b0b2704f1000be3b9a46952e384009315909a4005d587b8147a9f90842c609740cc355c1eb06419000260da2200813221ed0f8c900036,
  0x7984212c195001b085eb5943506400090170d8260963f06016888010094501406798420fc4b024190f9ed051ea3c5db4ec220640006252098250901793c36888010094501a1e3bc057989625cf1958e1,
  0x5f0c9000c98880100a54014065fc4b064f1064000924c094170d8265641805a220040251405019e60fc0908c20881de5003e7b582050f10b21f4ec223c40009825090185624c05c15888010094501406,
  0x8f5410015805c1837cb750132002269552c275248291f4b0004712c3392c000be83d2c0024e935c5470000998246c0005564460000d83d448000d83a420000917d3c4000250d2010e064c93240009824,
  0x1f4c93a92c4b000898061f47c0250d61c711b405956205e0f1064434d9ea4b5084493746d016ac9b4b132518772752c002635851c1dc770024e935c4584008c8364be3682a3847d198f941518008e63b,
  0x65c665ae2060a554709d2a1241f8a547cbb6660a1cc8a678730024e935ca6780093a4d7219900066338d965d97000be84197000be6e1910024c3b182002260180595e554c9462749e98d370002289806,
  0x1f06d19a579552c4dd6b60991329971cd02425ab4b49b148941f94f6356119c52002269549d2ad247391f1f80013dd902812156260146816022018141f5871c4131902f0a4c93c409434191b53795d2c,
  0x3024d93a4c260991cca52a593704dc1cc001cd9a1cc002f92247e14840b71cc00235364b4670004f7640a04855898051a058088060507d61c7104c640bc29324f10250d06443881787a9124211b00939,
  0x6ac8e8509b3c8a4264951f8a8609d713c00930dc2a000301b91f8001484f7640a04855898051a058088060507d61c7104c640bc29324f10250d0646d95e5519cba1f0bc9622019a611cd6b60873000be,
  0x5601b1cc005601a19c0006017500520001204e260504f7645516064024029540a95c05018661a187088711b42f0a50d1f07d324f18801910d787a908449184e51b148ba2f25819c734c8875192f27914,
  0x855d3bc968d146818a747e0a621074246b7286b00159900159323f058235682b57e0107c1c4fc7e000441044054c400015909a40058150963f930360602a0ad4a5694308c0d038900f1e77b0921f400,
  0x574ef06dc2728fb668c21584d6721f2a8a90024f09825090be8880100945258a029e0629c009364e2b8b1714950025293e4c060179001556426094248c8be3ba4d93a22004025140f5282c0280601540,
  0x595805c360541809424098e30695a0ac1b890050193a798387856d588bb130341118055c2f025482c40093017900159364e2f82157507425c5728ba3e5a7260a92a8005625293e4c05e400564d93821,
  0x494894d55d6b4ef2f0000924c8fe400581556159098250695a0ac2106d4587dea0b013529ef03c2e884c900017054245624c06016098255642106d45890050193a02d3b0300e87d4a0b0bc001598fe40,
  0x2c0f5594a1202c5757b0a43f86d530e03e0024c560240d8188fc1694426094be3015905e40054ee94a4f0f9452c44e068210f5660cce937c1b890050193a258bc55835120c90313b76c0f2fd4a6dc2c,
  0x9a22008012e9c37143e411832c40005c1509825091580601b51624014064e8e30f80a2ed3d0f8008fc1693158090180982556417900150d83e514b11381a0843d5983338d5a0ac1b890050193a2f13d,
  0x4fda33208d000be099a740ca9245046a18326979244005625293e4c060179001509825091593b8be888010094503d4a0b00a0180550021574ef06c963e8f93ecb1689a730856135a887cbd158009364e,
  0x9481805e4005426090255664d93a4c2f8c09464f3b8097b898888017d620220025140f5282c02806015400855d3bc1a5682a06d4b2587e244aa409c3719ad6ac8d3d8f2674dc721943b0756dc4d2fcc2,
  0x52c1a569ee7d4962a821574ef6b5051588d35ccc2461126094649c91bc560024c560be300d7331932440093c1706026094242f97d888010094503c0a01840025ee52c05500962c5a72348d0023f05958,
  0x25888881f55f5ee1007e2a9ad414561bc560024d938be715ca2e8f969c982a46f002523ba4f8fe4005815564170602609424931582f8c09364e5f622004025140f02806100055001b026202207e5282c,
  0x721b93b02a0024c05c180982509222004025140f0dc097d62002806015400847b29c56158008fc165625293e4c060179001509825090ee56622004025140f5282c02806015400855d3bc1a5681b0254b,
  0x159322e52f715ad2e883709ca3e8fb0a92e1bd6d0a8005663f05836900155682b7953f0e81c7f2020c46f0025293c1790015565583ba4d938c09302c0855d3bc2a06c1f1d44d379ab3c8d0719a2358c2,
  0xde207d47b2217d1007e36c6b0a89d0a80094a4f8fe40058155624c05c26094243ba4d9395906222004025140f0dc097d62002806015400847b5f4db0695a1001b2207e1aca010dee5282c574ef25895,
  0x1207b10000098245f87b000187a075000f55584a158007adea131123d440002260180594c0203e62119770bc290a82a0002605c185624c8fe4005815094240262200402514060140a03d400681b0855a,
  0x1ec000994715800060220793d13c0089a4295006016530285219c613d02a0a8008981213e54154040480013c1204e260140614a5319c7318409008f41f42a1a00c1009013c001a080100591584c1d44e,
  0x328c653ca86649e2952429c000d927280001997a2510b260b765d91328c66354f268a8188980003645c9a001bd328c6254a83754f2600018999480950003642894000175c08d000159015b1f80005d6f,
  0x73898060145294e5719a55194e53a9354c51c140ce374d9250981889a194002f98b260001ce260180514a5395e5526130280e1250a74b8872a08e6505a3e06574c650009e2952097ca80006665d91,
  0x29d322d92e255994b4891d88a75476000c02f99529c003b4a7250ce4786922ca81b19e25000565052a0003b4e7608ca318a729c0019865608e73b51c338dd36494328c629c65000c06eca7000be65894,
  0x15865208807b865001871c42f89806016530250d0a47314a571b466954125fc4b1207b071dc86c7e1197b0fc8d1949d2acd5350941d91e2286922d023a8a81b1d5194003391e1a48b2a06c6788a00124,
  0x52df50b84c87de812c8b0002552c8a000820aa26908123d54e130760002a1962690a540180594c702402f0a40d1f071001590ac6c0005889a429500601653024121a04f61c731c452040641f42f0a47c,
  0x250000613d228002288809c880001556017060240d83c0e17d1662300e435001b1101a7ad3a221ee22c0c220000da4c5663f900160555805c260941888c0390d400695a0ac2106d3a004040f1485242f,
  0x93017300be9364e0d9b43080d890060f4217a4970153a259b749536690b32a5c0340aa46919758b100205639142a80005c180564f2fa2425c050193a258a428a0662d142a4000d91a456052540005566,
  0x275c3174cc64cb10002609415120497cdf25983315c000601509825090175624c93cc02f836564ee03545890060f4217a61f25c054e89637ce90f9b42c45114c576d4ae691a84a5066b451000180564f,
  0x5682b6ad2f2117e6b04e271eb2c40093e3f900160555809825090363b95988c01011452d81a568962c491274ab815196220a3e88473cab0024f2fa2325c91238a42898a244008ca4d939582f8c08d0ae,
  0x582409a4d9389b4ee2300d3a00404514b64c95a0ade82588e70cb9358ae5f9c81388f7adac2708f0024f0982509017060159364e88c034e80101145259324bcb670dab2b8b9001598fe400581509026,
  0x2748f23c0093e4c098250901705418059588c8c00d93b88c034e801011452d80d038210f1e8249ec0689626c8f174cc8f8b18d6372e9416811923c00290a28fa398ee3d2e80093d598fe400941705418,
  0x9395888c962ae34498ae4549d845c3330b10024f0d8ee2f8c05622325da44a8b34a5ad4d5a18151445611750cb2ac0093d5809825090170541805a324ee2300d3a00404515322ac9b2d81a7a0962c634,
  0x340e22e1f0b85723d4e5f813165eb15c000d959900255624c05c16054184ec0d88c03500217a09287e210b81a4e801010570394b0c02c5708b23c3c139eb598130cd3d558512c48f0024f8c8be3024d,
  0x54c00d8be88c034e89625d923088f8452a499a423c000982509017060153ba2300d3a00404515324bd2e6f88f00036931598fe400555805c18058240993b88c035001a5682b085e824a210e13a00404,
  0x14cbd000363ba052c519479882f0008c8be0da34816064652f828b10024f05c18055583b8d533e2300d3a2589723ccc4791f688c2660c61e0b14bd2e8608f000be9364e691b02c0e2704b10024f05c18,
  0x1383d59833072230061d1215a0ac3c0e096010030240e521ef0bc2e5f6040fcbc27cbf2f51f6519b37ce90f8c16d03e00158930be300bd27d15650df3a6112fc00560be3005d3319344d523411464995,
  0xf83e000240da3f058189302609417900154ee23011474f43d0f03800d3a005450741c56a1d131e8139eb041400843e7b82f0b54a5700d07dec0f80093d598fe40058250d815098245624c2f8c00841d,
  0x9448f9188f002529464523c00560cc15c000d9589323f05825564179001509018099e84ec928843c0e22300d3a004045001a0855a0ac575282c0b55d87dfc811810a40c0fdee4f5ed0cc95548488088f,
  0x23e33490a26865d2e1a673c9c2b091144003b98423c000a86589a42950060165315ca423a5e2765d23c8e0008f92c8f0008f056409288f0008f056409248f0008f9364e9208f0008f9364e91c8f00252,
  0x10185040400007319c6c0a86589a42950060165302412208880bd7711a6203440144f55384c1000020a2690a540141201a53024805302a194921cc8a19e449544e2503325556130510f969238a748514,
  0x5149625da4694b74d5d21f000901741c4000564005d5c144001b02a1962690a540180594c090487120880530921d84e100520415e1440d988460b5771f029100007a9ec5e051000711d82a89a4295012,
  0x93a2300e434e801011454c8b67189e5001a5685d0386e7586e001590924d93825098be301452d85d84c2b211c71b8f97014b2242f751481709b64c6e0024f0982509017060152f8ee90e2300d3a00404,
  0x1144c5b4487c17e04c597ac450024c8fc16560170da4005426094180695a0841b90e2300d3a004045761f0a4390f5fb7cc3512d6d0e4005601806e43284d04f4840023f90016560260942405c180564d,
  0x275c564c790681a0024f8fc1656018900150695a06e2325e4314c546c9b3308fd4f5fb11526068009323f90016560155642505c1809026030390b2230124300d3a0054a5140f0695a0ac2106df3135e9,
  0x2e4ab845260680093cc02fa2325d9b1e09b680a428a0c1f01a068008c836098250901505c189364e2f8c088c0390d3a00404515320e23e8d2358dd410340e03cb62e9c62785e175401b8847019222cae,
  0x8141d2749e4501a5a4aa29cf3219900680093c240d8260564c05c188fc1609559900be3004e4ee23010034e8015280d884920e14525821079405821d0402e121f778c2b5ec3f2f1744509e0691f64c9b,
  0x58c4d0017861c1f7ac2110445000175b821000257781b000400482a89a429500513c61204271582e0185294e570406a1b0659125502482200761314c7ba1b138480bc2d5ee621443f385871c5a17ac95,
  0x800093020068000a86589a4490a540180594e55024121b0401844f1486a2041095c271582e0697f1c0480bd7b06c191643f385782817a430454fc4d2365d42c53814aa27819000a22696714c0005417,
  0x148105e01294c090801d1a88106c480c0211581e128281642c1003507800900245cc40000267d82c0024c05c1590159098258fc16061470a586569f4510230d5655d82c0a14a5800e0793c078000613c,
  0x8811213820131f80b662035ec7dc4f0b88104800095f408000064f406a2690a5401805148105e01294c090801d0a8655fc920784f1ec901204911c0d5501e0022690a54014065fc2a194921c0193d01a,
  0x641a0366224c3b61e1c5ed3f0743f78019000127ddf11b01a0002e0a056064008981201c1200007020070001706015020014e80800226908129500501a530242a194193d178068520401e208801d94c,
  0x99480a80088c07012430ec6c988f40397834c280001288c07012431182e9881e0386c34cf45e02100012132230109212151138190301a0b81e7e06c06400099490780004a23011511389201e4320082,
  0x100798a559524427c9e136649710120d3221da6978c33e19e3448614c5414c00300be648540024c36853000b52c88c1884d3484d0024e935cb134008ccb02bc9f2799912800061710b8000616c0b000,
  0x122002888c0400c2a0c06d03061208f45e02c8802e135f714c590b8000918114c001862300e4314a5312a55010079524414e0528d1116c4d82989971364410f4c9b2134001862300e4314a531280e,
  0x1740093a4d71c5b0000e88c0401e6200e4394e449545427d992d664970a84052f69a5e6acc33cc5a3e0f2834f728456002320d8be8d2054660a4bd29690540024f05c1805624018054e896278a52c44d,
  0x3c443158d35e5f95e151420314602e0001209c822002888c04078030a8303c46d01e541364490e53954541314d0384a27e62335780b0562dcbb40e5c984b54a0991892d344a13805b1745a158003b98f,
  0x25c96959c32dda42a4b33ac230001805436930170f038890060153a08e0077c1d0253e024009321f8100c03423535e50fc5600012132230100390c8020861148810654d1d40c61c210a02a078300b827]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x602493c25054269364e2f8360e03c5f44410e24018054e8960081104008574ef25c560e83d7cd4e05009795640c5f096c4d1509d9582370d102dda86912b0200093c17060159364e2fa24018054ea5b,
  0x88c0700e43200820b8090389361c734fc815e0190b14d0740c06c09000174f81b000120ba230100700e431f41e0a830132542008206d783d029220f17b843031eb7a9871cc4b02081084090025290017,
  0x8ce12c9a15ea052649e2a82100233499254502308c003021608c0090175084000480913223010079500390c8020a6224c3b119871cc220a81e14830020293d1788111212d4e0b00c0741b064000484c,
  0x1dcd40e00019a2300e4394e55254230b0d436121450690b8365842e001593fc36001594182e0022300e4394e5d9540401e54910a79a0a421a5c4d05b4e0c5398630b00013a2300e4394e559103f08495,
  0x94e440e09e0e82c5a98e1f098264b24e2680f02c000c02f9b40f00088c0390e5327a5d95644350d817c740d8fc14259264f06303a0022300e4394e5d19a559120528a594456a685ce3f0bb3f82c97085,
  0xe0af27a370f03d3512148a630d8e43f1d8965280e82c0022301007950a79a0a44d25e31cc5390e80f43d000be6d83d001231816a666394003a98d35171d20f0003ba0e0e8008ca350e00019a2300e43,
  0xa4f110deb61c220201b1181c1f808000120640d0388b02466132230100390c8020a2034c92121ec5444f0884e885e37ac1a0c02d0a8511b0210b82c0d81a00240091720d80019a2300e4394e440b233,
  0x10f54486a00e4394c802090d1c80e10e6224c4661c221581a0001288c07010f50bc300801e138280640088c07010f51b0280804e0240004a23010079500320082130090640e0348b069783d06c0a82f,
  0x15901fb0680005a3f76809000122008288e4300c0401e53950080280b03c52988671843b118f40a82f0a50d880f17b843031dd0e41f1bc080001288c0400c80020090a8191c81a110080000888c07,
  0x8008fc255081e0001220082021d9888019045516064014061b0090a81c0bc2986c1a3c60010c445e01f1f846078681cc221481487d123d5510c40800222018050280f149e51cc3f06c1e000185b41b,
  0x800f14341f110028041b1ad14454a708c572991f478133cc1685d364d52d008002a10740dd8058003b9a204c0005d598fc1690015090260615a0ae24014064e8027ed7c0c4357c16d04c420fdeb7940f,
  0x184f41b02a1b42f0a4f110c440f80b03dee436209880c119dd87d7907d0804d180c402000267c0130001202080209d988801956411545801406040661481e19c733d0681b02702c090a81c1b42f86c1a,
  0x441090c035fc3f164921cc617ac90030350355404c00054175940c0000290e2300d7f0fc592485219c61250900200d02c0088c0400d5554c3302000048822000800a2390c030100794e540405219c73,
  0x4c00278ad3e5d10600000a2300c701b64394e554b5ae380c76ac160000202e2301007950110424300d7f0fc594755461c357ac150000204a4388c035fc9294c0e0350d54048038000080b88c0401e54,
  0x228130001778815000120080b88c0401e540441090c035fc3f16653954921c2443d02f04c0e9883747554055871200c7ad50114410522080c8a128e12d01641c7a5e8c44cdaf4c9164b8f30625e5a05a,
  0x1007950701fd5018448148f504011438191c80e0000204a4388c035fc9201007950701640b040130340e5402f1202002c000081204c0b88c0401e540441090c035fc3f164924755461c48540150501d,
  0x18060000100c5802c0002007014050000100c55020000100700401000048880700003764040000288e4300c0401d7f9509202c0e036620ec465ec401204911c085501000c000081202e4388c035fc92,
  0x4011050641a04f1b02f0a587030090707e118535ec3202400018021c0160000d018130087f05400038070051212cf504c0001e4101c00014020197f0380002c060140302061088521a0110340002007,
  0x41201c0e1a1871cc8d0d0333d551120010000d04c020300b000090383f0240005413024090000902400010070040805803014060245219c733d0680bc0f98837118530240002001014160081200c0b,
  0x10080b0cc010000301c06008095540200003018010080954c01000010100a004000040803c030000500c090080b]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.refute 10 10 1023 63 582 83 0x7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001924480000195200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df79000000001000000000015628930000000040000000100000000400000001e53404b340407157f00800802300468500f07103580000000eb80a48600000008040021000a01007c000090de0fffe1987a55fff000f5f6faff74a0000009df4b938000825601acde00000000001c4a7000bbde000000000024a8a1520000004846008020000001174030c6fe6004013000046fef8001044201c00200003e0a9a6200000000a02d22000000000002c002000030940812d879800009c0c149e7980000c000068e600004c4000000879e79800000404c79c79800000004c600000359a3f7bdfd200008af9399fffa0040805bc00800803f21ac3dfffe0060953300000150846048c700012a000002c70e94ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
