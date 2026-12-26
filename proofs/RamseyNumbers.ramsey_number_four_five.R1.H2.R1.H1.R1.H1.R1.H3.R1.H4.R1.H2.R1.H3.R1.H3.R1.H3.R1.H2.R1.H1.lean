import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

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
  0xce192b25000ded9c338000ded92324000dedb3388000ded91b87000c11b2b86000c1191385000df802384000dedae383000ded8ab82000c11adb81000c118a380000c1001002000c118db7f000df982304000ded8e31c,
  0xd2d832c758e001c2b8670ee21c5b8c000ded9c1c2716001c0381704e0dc4b8a000c19a59ce712001a537b696d2c003046fcd29a500060aded83306000c11bf30560a001c2b87648e19c4325574c99930006f6ce15d2ba,
  0x646c89ca8006f6ce0e3b9400008016838724e4c0037c2e8e480034b4528a40034b60cb116200012a22c48b8d71ce3dc83915862440034b60cb0d618006f6db9c88006f6ca9c8000608db5c7800608ca5c70006f8df4dd38d,
  0x738001be9a973600163891718e29ca3965888a40e02a72ee25c5b98732158b4819392e680037b670724e4800670deda5b0638e74824b99000c11aa398000dedaab97000e51c5395090e58003386f8ded821c70c0154e1193,
  0x666001d13a30d8e91d28000d419cd3ba4000df4d39a7000c1000ba3000c1001ba2000ded993a1000d2d17a2f000df0ce99d000c1198ba00001d046082108e6dce39d350e7843a4173e001bdb7473c0018237373a001bf005,
  0x3c40018235d6ba0001f03d74ce9c00306696749d30006f6d79af0006968b1160001221d114b977302084239f73610c2085674067517ba174aaf19a800740ccdceb9e668af19aabc000ded9c2bc5780019c334668001bdb33,
  0x7486c114b9872ec1c003056fadf1848650cc6c0d8000696ce182b0860a0018337b60ac1d828000da1a435ba90d6001be37d360ea40022972ee611635e0a2e9daea2f0320ecf128e0fc259d41ae3c4001bf006750001831e2,
  0xce1bdb39672001820e369e001be97769a001be983698001be288510001bdb2b656001a5ade5bc0019c32c658001bf30461837d86000616d3da5000616ce18334d616001a5b7b694d318580060ac2d840000d61a83386c,
  0x6984c00a25c69ad3c113ab3b8d100a9dc000decee1dc000ce9a833c686cf9a13aa7560018334b682ea800306696d019f000678cfd9e000672cf59e000608df99cb4b60ccec7b33c686cf9a1340682ce8003386f6ce59d339,
  0x5c79841084736e71d01a874221cff1a8000c18f31e6000c1186a88000ded871e2000c18f09e1000b1c3a08c122e31c52c4452e4dca39a66a8b0f1051098e9ce4a2f71610021b070586758434a65ac31962de656491c7288,
  0x3d2001cb38c714e4d639a87161482a074122784f1288118b799abad086104479a274ce6c108367385d54d81275c001be37d344688003ac66a10dd68006f8df5573ac000df550b35000df57e2de0001d0489e13c4a2046024,
  0x6fa659d88006fa68dd80006f6ce0e23af000ce1bdabb65acb40037c2fc5f800396718e29c9ac7350e2c2a874118245d70843ccc7014b7f74c7a43184146cebc3f0967506b9d700058e1d04588c546785441e275e001831e9,
  0x35c770003063ca6b8002c7122e31c50743b8e59d71a8726724f08183500016388c122e31c53967266a1c58550a8149d71c90780e8bf3923d2e940f32d75ecb195b8e76003c0a3b108e8a04287e12c6b8d40006708a114000,
  0x45a8b40034b45c8b8000440a4100c4228000e58d41dc58e1ddc638a726244f082e030e2d618523ca00163891718e29c99dc720e39c68843cc6c98e37f3b8001be1b236400163891718e29c9ac4586e442938f716e3412084,
  0x718e29cb3933b823c3b9e13c4a20f29c9450eb84222b3cced01282945c7f8f48963b8000260510c0eccceba2768000260480c0ec9d98006f864dd90006968ad158003c27894439b740e84ff2bc130e911722d0c4eb80034b,
  0xc414ce2bb9000ded9c1c538a001be98977000001380702e29c138308416ddb1e2510635ce3a0334e842c3af76e0018334b394ed80037c54aa94003ae0caed400305612eb80037b6706f95d8006f6ce15d9e50006a163891,
  0x4721c03887a480904fc86203e721de8006f6ce0e41c8000d2d83064086731de00075c1ac332383241c5d41b5776001be1b536a001d73070d66c1da8667121082dbb63c4a21dc05f4721c03887a480905c6bb9020621dd000,
  0x696740e80003c40554439908416c2fbbe77e001be98c77c000321c5722165c7a3971a1e9de800638dfdd706654aedc35aa4774eedde06477a74ddd00060cd2ce99d3000c71bfbae0cca942d84260e1acd81e202aa21dc05f,
  0x782f080006b60e8bd20070782001ca2bb77ef000031c6feee9debbf00012030191712e01c13bd000df0c8991000ed5d7066638dfd52bb73601ad83bba77a8e038a3936a129ce3bf08e115201d00f609cf71fa0eaee800306,
  0x530f200037c552aa4003c478cf1de30000840fc2f99b38a741e2ba80141882499278e001be19b336001c802a71c744209c90840fde2bc6000df0cc3c5000c19a59d13a2001ca3a6392189e20006f8df54b3c3000ed02884d,
  0x104f39e7bd0000df5bf3065f8f3c7e10f428b48aabcf000df57e2d35b8555e78006faa5de700075c1983886e798f340037c370f300019b78a644053cb000ed56f05f75c628c585b750f25e50000cced554bc80dcf240037d,
  0x7a6ea0ccb020041c43a86b46af40003b55bc17dd70667a266de68020b6f2035bd2482204413cf7a6000da9b235a1e9e90006f86b4d680009e178cd3d1000f29dcbb55bc17dd71c5092f2c2d18d0041acc93a879a8e120881,
  0xbef45e68027906c035bd20f4b31e62a30c42003a19079ef40003c4794ed56f05f75c199e81d072214dc7b4c71af4dd401431ebf801307794001d7199604008388750d68d5e9800794ed56f05f75c199dcbd0722e3da638d,
  0xc15853ca000ed5d73070ce1a9c01ec7047b0003b575c19811bc35bce1dc2824638dfcf1015036a21e205f78cf29c802a71c745c6bd0750f21e98710dc1d43123546c1ac4b3a27a8f180037c36ef50003b575c199c6ade,
  0xdf1beb4b60c6097e0390bc749ec0006fa6f1eb8007aa74ce283f7ac0018334b398f54003b575c198373d4746e89469b00eae35c738f720e44fd1c50f6f54c90460928f51e80077815954bd5000df546a8d000c2da73d0,
  0x7b6eada8346690f75711305caf79efad22aaf740037b410f7c0010c2b6bbdef0001e8b91ee11a13ed253420c284f740030641883000338488f7000339676f6c0037d2d45a8003041c6389713da000c11bdb6e6da161ec3d9,
  0x40c001a21cb7c20018334b39672c003041c4f800038770a671d198a7bcd11d5b4f7b4b897e9a624810d2e09e4b80018237e0020180a1717bc00024bb579c009d706b3d8199e1ade794c31e81d07327457f03f7b2e8ded16a,
  0x26490df200067090d21800092009d706b3d8ed4333c3794c31e82e27c0f6dd5b507c2d10921305caf88ad9422969d08d16a414e61ad3566b2d5df1800670d5dab8006f6d59ab00060c829050007be819060c37c4001bda06,
  0x6feea11ebc8056f59eebbc0c4158ceba37445a835bb203e1192e3e6000c71bfba878c08cf638770a0911eaa676af5c409ee332008c93ae0d61c1e402b794c31e8046092f741da5c7c6f90903e07caf740034b4a2f9400120,
  0x7c8f8c0001f0765a97f3a37d4000f63ae794c31e83a1740e1dc299c4b8e8c0f96a7d2001c3b857781882b19b33a17dd13a60d6ec81d8464b8fa0000027146682fbe7000e85d002678c08cf63ae794c31dabd070ee141231c,
  0x7caab0003eb5c43c5f6000696955f58007cce1dc2bcd742e80133c60467b1daade75cf29863d0048c71bfbe8470e0c233814821c04108179c7b9f4bea60617c22ba6602f8d589a1024f8c000233d80918e37f028665ed3e3,
  0x60607c1db8976cf1cf60007cce85d002678c08cf63b55bceb9e530c7a00918e37f7d0e1dc2bcd470f8d56002744ac5f18003d8ed56f3ae794c31d0ba004cc71bf992322fa9ef05a562bf956070104c0c2fb017d8f90903e0,
  0x5bc0998e37f7ceeb835b8770af35d0ba078c0902f99b7781082da387aa72d2082a104204f63ce78ef8c003cf790f1c003e676a08d6f026638dfdf3bae0d6e1dc2bcd742e81e31ec794c31e80247d0f8c2f04933616920870,
  0xa013c25b8a728e983584d02afa4f600076a08d6f3ae742e801338770a0918e37f78cf99f3be37287b0e4bbc0c4158ce9917d0118f60000d6198d82a90d41b9203c80f6051e73e8000f8c120267280acf61ec000f99da823,
  0x3d6254003063d67ac003063d07a00037d526a4c00394718e29619e50cc6c0353c06bc1442684c784ed1aeba647ee2cdabaf0c87b1ce1c93e206c1dbe3780001c53070d68bde530c7a0e2d2e3e30000981202375ced56f1ec,
  0x3ce09de000060c79cf380051ea3c003c0722e3d47bae76a199c6a8f000a3de039171ee50d731c6feef4d922c12aa3c003c0722e3dca38c6bc134263b46bae2d479b2046a4ddaac73d0254478771308a52084051e0004a095,
  0x3eea004a8e3f2000460937cce29d0ba0372e39c7b90722b0cf28660e2f5dc20097361cdf4b94784aed1bbba0c0fb4000250647c5f48006fa6e4dc8001201c163be6000f01e0000780eb8333b571af00002c73d021042a93,
  0x740f31e13bd556f442d23f3f0001bdb3857c7e4003c071ee4561b8a3607943506b76a198410733f27e0fd3a1100e81cdba337af50081e5000e3dc8ac37146c0f286a0ccc71bf82304ee2dccbc43f27ec260567126480dbed,
  0x5761442684c768e991fbaf716191d09c97400ec0ca5c3f00018e37f728e31c53c03cae3cfcac7602e44333b536004c090080d47e011827716e65e21fb098e24c881b0b45b1d781f3ca001c506b728e316f1fa102200fc3a1,
  0xe31c539451e794fc2c75867a041084722215c79e7526e34dc83612a261ceb9e3f48fcfdb950b2904f28003f6aec22a3f000ded9c1c03f600028bb44807e80028f3cae51c638a75cf29e83b53601ac3330c0d4e35c7b91,
  0xdecef9df000decee9dd0001ad839fd5260001028e724a3c0003907074d4700060cd2ce7a370001342d2373f40001281e064aecee35e6ba7e00037c2e47700038c714b1c489a83b8b11c9b943cae68150737168b0261a8,
  0x526af045000716e21c33e67140f01d17e724e8c0f16b030a4cfc9dd1187780037b3bc7740038b710e19c51d351ef98e4853556e481908a0d6b10ff071114000ee9df44c22845000042079499dd3be898452ab000ce113226,
  0x71ee44d806a0d6e2cba84b0428f8fe87b44c000d43ae0cced5c6b8e720795f4b8f722ebcfd38c714e4cd806a0d68dc12029114e98fea390f6178ef08a000e351f38f722778001d37cce29c5b8870ca3c4503c074779c901e,
  0x71ed79c83915762600034b60cce1bdb046f8738e3b5c064d6cb91dd00074c1702d11824df338a3ba1acff07112eb10f4821712111172c3130e41c6b8e1300015e1dd372e41c71dd0006a1d706676ae35c73903cae31c5393,
  0x510e6c4c000350eb9c506b0cced5c6b8e720795c63935fa04980b8f7226c0353e975ee79ce9fa114d79aea260480b84c1f336aea0c283674c7f42787b47c2280037d30a614001d311824df3024130e840f3a03ba6e5aeb8e,
  0x56c7b40038c114ed0d43ae0cced5c6b8e720795c7b917147e1c99b00d41add31fd09e2051f0980006a1d706676ae35c73903cae31c539371ee4435afd024c04450820e62601281e0648ddaf1dc6ba228003af3dae78f139d,
  0x6fee2cfebbd0a82051f0980006a1d706676ae35c73903ca2601482144c2600035e6bae30453b4350eb8333b571ae39c81e571ee45c51f875ee4c359b07127702383c3925cdd400979a7f83e0813da778218543168980037c,
  0x3e6ea0c283674c7f42787b47c228001a875c199dab8d71ce40f2b8f722e28fc3af1307e84538c7266c03506b0480a5c59fd0a81ed1f08a0006a1d706676ae35c73903cae3dc8b8a3f0229c63933601a835898576c7012029,
  0x4a68b80037d560898000f41e4b9cfd0006fa638fc0003ca0c81e1fd3e41ec3aa343e2001be2903ca00032866758260001a875ce28d806a0cc1addab8c71ae39c7b90722795c99f875ee79ce8983f42295d9f10787c838bcd,
  0xa2260f882404ae2cbe9fd7461eddf3b83f0cd4238740ea7e8d9a260a6a40908f077a9889b1f100061ce4aa0556af9cd13477a000ae9595aee680015d2b2bbd5f0005b8b5485aab0008b92b2e7164a400034b4ac9580034b,
  0x396fb1e13c2000069ca13122af01e1000696935e000060c839070006fc3f1310006bcd74451a87146c03d3ae0cc6d5d41f10740a4109733e2001af35d1146a1c51b00f4eb8331b5750e71c6393794c303506b76ae99d384f,
  0x4bafa4730b24ae95c0034b4a4fa4000470b2ebdc838e7cc4c492a5d4b63bcd098a7463bc0022e4acf0050be6000c05d41a8718f35c49c9114e28d807a75cf298606a0d6ed44c2de0860d94db03556128afa625ac42d07140,
  0x8eebc5a13169e8b92b3db756d40918a1164d11a2b476929a5f70cc19a9c50395f68a001bda0740e0012ebed190fb800306420fb40030641a974002e57d6fa45a1234b62d00037c33e67c000ef316a20f11cb088a4098925,
  0x33a67d55bec7b4578af9317b6bc4998b568eba8a295e000ded002012bed1c00021052e29af35d0745cdd41a8718f34ee032726eb8359fe3e2209808661146c03d3cc100e24e4bca6181a9e83c209e12dc5a5708010cce99f,
  0x7dc1ec0a2af7dc001beaaf55e001d706676ae94faa260dcfb80037c0740f14e3450007c5af35d718e29c988a3506c03d3ae794c30350660d6ed41d029042725c49dc2e60c9d43cd7987f840082602d14240510981917e898,
  0x444000a094027e8889f80077cebdce01d606fc40037c524a480015e74c13dd39a875ce28d806a0cc12831bb8392e8da2bf0000579d305109ee31c5393350eb8d806a0cc7241e02e68ae49f701e7de00035ba53d27f5da9b0,
  0x36a20e33f37e80019c37b6fcc102c8400a670507b2300ac88c5bf3000ce1bdb04382c8d9118a41e001bdb3838c7180037e608c19bd9ff41e3d8ff800288518a1a1f7e400180ba6350eb9c51b00d41aca093f5a8b617e90b,
  0xbf408b82700ea56f35e6ba0840f1fd0e01ed669de03a0dc3a8743fefd9cf04e73ac04be812028fd51301b7eefe0003a60ea1d180bf75565656a2d81a8fdc00186534051fb80075ee45fa38f7eafd80037c2f2fd4001e2,
  0xe81d4e1b03750899fe1ff20a0f1fa9077fa8796c8bc20a001bda017fa000ff9877f2fdc8281a7ea41400017030c04c3bf97f452885bfb7f8001bda037f6001bf30460c3d87c2107f4001f6a1e43a309fc8006f6ce0e19c3,
  0x55e779dc0750e8128223f173ce748281d06e7fdc5b01710e18be81444cfdc1e3f571ce3c8332b20eb619636f6e0504acb2e6e2cc1fdb72294cbdf6a2e17a4709b2765da2705e8006083e5b8000670dc1b78006f6dbc83800,
  0x28e881482575c194333ca3601add2b356181e8fe8750f68994839a20a4180011c26c48539905000eb9e530c0cced5fc0bd17a00010b5e6ba2f5d3017034741fab9171e2f4001e251007810820704e0035b5e6ba13d6f234,
  0x9eed51a08a0eaabc410bd130198be8141e4ef4830007defc0af3a609e6a1d70980a2e9cf8b8c714e4c451b00f41a83306b76a0f017345724a49c5ba303c20029bb866a7e1f887473ce74b5a227e42f4830bd0000f1d19f8,
  0x9814539afd3b408966bfa7fa9d8ed000670dece21ff2a09d8000440c0ec93980003cfbdf808a350e28d807a71614c8339c73ac0dcf01d75e41c0038b7de14caf3a774c144d43ae794c31f338c714e4cd806a0d67f4f8881,
  0x5fca48a6ba374cfb59732f27885c5f8fb7facc01b8bf000df4c0330000df87d8fb000df9820f665e0019c37b608148221c1310c8d9132e000c15beb7c6121983285d0c2ab949000044084e43d54ecd11feb3a4ec001c1380,
  0x510b34f11da0889ccf7a1d390c493b30f62675c003041c0c3c003c04964713b00069692d25800670c410e8006f6c3ced000722e3dc3b85704e01af35d7eafd0ff9da4ec2fc1ebd53ae0b8a6a1d38c53ceb8003fee45c79d1,
  0x2efc0001c675ebf9d33a302edc941b4f738f6d81b477e0001a5a524aa4a1b900009e18db7b03738dc40037d340dbc002fd59afe9a3b10000e09c01b00d4f29860660cae1dc286b722e3dc687a3ae074159c60a6fcc2c840,
  0xf4c41f8048098191d91d7000ebc159c603ac414939071cdc4f9b8770afc0219a27e412d5486e100fe1fd34760672010ba66e4d3c7a2e748e495f800067091d238006fca694d8067f0001be2b47e4001d781d7e0085ea9d3,
  0x5fce99b934f1e8b9d239257fe001bf0fd7fc001bda007f8001c838e09c135c3b85704e00d13b255213c238807e4c0ce402174cdc9a78f45ce91c92bf0000e09c01b00d4f29860660cae1dc286b3aeebdc801d056e38e338d,
  0x4e4621441e23b47bdeaa1d4ecc4987b134e4000f9bf0056c41c838e73ce742704d08ec0ce43a804261cfebfa0f6ff1fe95d7fc3706b3ed5ae501ff84f7604285911c4e44d1390002baaf8562724e400136a565ce2c859000,
  0x73ce742704d0d49c825bac76010e00047606721d402130e7f5fd07b7f8ff4a615d7fc3706b3ed5ae500850b224a4709a274164001c13800d6ee1441e23b47bdeaa1d4ecc4987b13800001c13800d67cc2686a70ee15f8043,
  0xe09c03b2087000c404f746bfa00800759000218e600013826b8770ae09c006b7200adc738d0f4c40590530b2100221c8328622002761cc13df58a71640012b27214e29c0034b49e9c80039071ce343d02b704e0035b10,
  0x73c135ce9c5660e45c7c0100075c26b827006c0353ca6181983286b1647fe008700f47f5c682171e715c88b2000e79ce84d70ee1600847606721d402e30efe9fe3fd1ad0040038270039825bb280210c109887aaa20f1401,
  0x7fafdc0039e73a1380e82280500c170373928f8001d773ce742704d704e00d806a0cc194358b203a088ff9fd0f70081740306ee981e84f55e8d1fbb8d47ce3dc88b2000cc16f38f09ee44e8403000138269d38020de01000,
  0x6e4fc1d18a72ae5b57492e5c0001be96d2da001fc9c9722e3dc6bf73fe05cf7875598fe1810440a4fe9d43b27f8ff6019574c4372022ef14e4a1358ac156b81749531560009a9344ad0100037c2f900c0014d5fab35fd150,
  0x7e0e3dc89d007b0011a0470eac0d133a8468001fa981034050f7b020eafc00002e09c7251f3827001acf984d6bcd75c801771c7bdc6875598c09d440360701023ae055f0000a03d5fcb800001773ce742704d09e12ca9afe,
  0x46874ce43005c00acff9c52a0fdd0f0b2000fe5701ff38afdd7000072005dc71ef7aae343a83d604bf80a2e00008f82704d70ee15c13800d6d79ae82e7f22ad702343a013d1a00009c725cf39d09ae09c006b6bcd75579de,
  0x102c0557814532aacacad45b042ceb80017a579d305109e7c5af35d718e29c99a875c6c03506b76a078fe882102c05579070482c8a32d45b042cbd29902841c000b23ae1951f04e09ae09c01b00d4f29860660d67f43807b,
  0x714e4cd43ae3601a835bb56bcd74f895e74c13c28bef17a41ceb82404a5d4831fd73820840bcd55e7754ca9a0282f4003a6350eb9c51b00d41ad559595a8b60859dd000e98d43ae7146c03506b76ae30b99dd7507f5e6882,
  0x724d43ae7146c0350660d6e318095e7a8a64371dd2bc001809c974c104451a87146c03d3ae0cc1addaba320e578ee87510eeb51aa320a8578002fd5341d443bad464150af000746ea00a19020e0001e02e7244180038c,
  0xd6ed4af02946e7ec220365bcd35e18547500c9c599f79a10cff1f27cc20441131268c052babe5aab4ca99dd000e99c638a726228d41b00f4eb8350660d6ed4e48412bc1d11b07b3fae84193a03aee6dd195e000df14e1d7,
  0x8ed70e035b0626c03486a0f47c41c1c752416d1cab600c5dcb983647cc00400813e87d0002340188f80000f01a5f51a0006f8c119c37b2e8bfdb285b6cc708f8800718e28831c97122f5c988a3506c03d3ae794c3035066,
  0x5a820885ad84ca0018237b696c19bf37d03a735ae35b0600c4e7a57524a69001d21f80d8bbad3000c1906a10280a68003046fcc187b20d4202e52b80060ad2d83304670dedbe37e6faca994b090ca198dd01c05e0a8e6846,
  0x5ae55df78006fcb55fd29b30e01970000670dece01bf68eb54003056f8d2d83304670dedbf37d3e873d95329612194331ba6e8dcce6a5708ed714d1c06b60c4182d33606fd000690d41e8611591f8304bb97830e9941b1fd,
  0x6526e8fa1cf4cac540eb143806c03486a0f4b80158187defc000b546aa730302ae56817932800608df98337b6e8dccb716b7f4045009711fa54908202206fc00037c608dedbf3060740f1a2aff53c004b73fa4023f487210,
  0x60cce1bdb7d0ba17ce7a403800e03d83652ea5c0037d696c199c37b0f46fdf99be5961ecd58755c07482e9cf0700a9801c10acfbc003386f66fc1802f380fe1a3bfa5c000182b38608deda5b066fadf1ba37361219832b2a,
  0x6f8ce1bf37b6fad55aa3090cc194dfbf308210cdf2ff55cca9949ba3306900180f3601a43507a7dea5e029cf0a87051d3230dcc897019309071c10a57400a68610fc4025dc1b23a000ce1bd8380720a8e39c10ad0140034b,
  0x3983800e02b39e7042a8e0000ce1bdb396fcc11a59c06a8d5586b0e3887fc2285852e54100b3b1ec3dc702684982687000069693927a681409a0003386f6c11a5b066f8114291c16460b9911cc3261814b80060ad2d83304,
  0x1762f05ca640d21a83d29b1c0014031c430e2e4003386f6c11bf02b030705b33652d85ac029c4000c119c37b6f8d2d833546aac3587001380380df8635fcad01086439838000304696c199c37b6a8d5586b0e002c558a345,
  0x6fa074e6b5c6b66c18486a0d20c4e7a575a6a68a0200282b507e0362ee2ec00304670dedbeb4b60cdf9be32a65273c5cad5056060e08520a8154d19a03980340283c2f82e40037d6f8ded823066fcca9949ba1ec95dfd210,
  0x37e2f1ae35b360ca994b090ca198dd07a0d41a4182d3054705b33652e90141c2924801ed800e006cbf8078142e65000037d6fc5dd7e0060bea8c3a07579e380003386f6d2d83056090704e782a17800182b04696c19bdb7e,
  0xc68e51a8740ea5f01b1f6100c011a17300c61d59a1a4003299d8f61f038976a6e49828c51800608dedbf3066ccd940a17d1f843ca615942887c84987000df4fe1770f6f3d8017c000c15beb4b60cce1bdb046f8074e6831,
  0x1c4bb57726e16c2d80034b60cdec1881d39a28ce7a57534800610a3000c15beb386f8c19bdb396fcc11a581d39ad71ad9b0654ca5848650cc6e83d06a0d20c4df8bc060c298602a382d99b29752e90141c292398c3986940,
  0xc6074e68bc6b8d6cd832a652c24328663741e835069060c298602a382d99b297480a0e14923946a1d03a8b606c7f0bb87b79ec005b0006f6ce5bf3046ccd95ae35b2ea18cfb0806008d0b980630eacd0d200282cec7b0f8,
  0x37e2f1ae35b360c2435069654ca4328663740c0a00b639e95d4929a4005f07e0542e65e10780e280001beb7e60cbf15098e3180d83a07501ab3980973028a65558fc2b284d6a10b2f800182b4b60cce1bdb046f8df4189bf,
  0x6c05f00037b6be50000301714dbde100e2e63f000305696c19bdb044cac258530c0cc1941502b4742e40e8bb146734a035c1f8d6c5c80060cdf9068310608687e1732f001c7e0006fadf182b04670d2d8337b6fc074e6831,
  0x4207c8408ef000df4d5a10000b79d68365107bcf1187000775c484a74c0a4228bd5760c8d40b9720e39c638a7268dc23906392eb9e530c3601a83306b6023f02a23b1de1b8219f233af145a35d69e501b117c6c22d000338,
  0x1f861c3a0b40000c8eeb89094e9814b8c714e4c5ea3720c724451a83601e9d70660d6ed45a07430e1507797833cea1d181479a840ff07b16800014845576e41c704a75cf298606676a3bdcb843730675e2aa901c03c3739b,
  0x9411c22ba60528dd5db9071c2d0778fc06c10cbb39c342dbdd18543142d00037c53c5d80037c5fe3f00037c6fa5d8778003bae24253a60521145eabb720e39c638a7268dc23906392228d41b00f4eb83306b76a2d1c5854,
  0xd4d145a01e042528abad76e061dfd8ce19c001bda0230e001c5b8870c5adde8182bc0005a02174c724310632bc418000bd718e29c9b8920c7245a0480ac8ddc5824168001c638a20c725c48bd726228d41b00f4eb8331dd,
  0x46c1d03334520e0f07e39a3ea1b9d1bb57862f42a2af770fc47939e444e74af2bb2424146709c2ec528670001f8528abad45ac438a50005aeb648714a000b51768cf5d627097bdc1380008302e7160f0d43ae0cc3f1c51b0,
  0xc6105cd05346ca403a11c26cc04672fd2bc8dd66818242ebdf29dd4443c482a7713842c4e000696938ee8007aa72c1015e0002d010ba60c66a1d73ca6184181738b0a61884538a3601e80f38c7261a8359fd0f6a409b041,
  0x794c317ea37470e7c82b01216fec690d34043c5f291f242ba8690005d0bc09b202000c107c1050001802a3ee19c0008302e350eb83303c7146c0350b40427d43738b1f8ed5e181e718e4c359fd0f6e985e88a0f4f2986062,
  0x756d41f0a6922e8880005e2a834c78be05d04d89baea7b847d098000d6bf41703c7dc178698f15d09589b202000b8d721371a60004e10605c6a1d7066078e28d806a168084fa86e68ae8ddabc303ce31c986b3fa1ec5e88a,
  0x7a0e31c98bd1680840f3a63fa1ec8303c05cd15e18fc7167d5d186e1383391c39f1a4c056a1212ecb588709c0008dc35afd74607810a0209256109bb827a8888e136242964908005fa88869ae32b44dd78a220003c5f02e8,
  0x4f22dc002e85c63c4830006026a1d738a0d6271cb2fd3601a96a2d8216348003ae794c30331760365b0f8288730769cba1d396c485eb0f626338000b44964685e8006969305a0001146a1c51b00f4eb9e530c0d419835bb5,
  0x5b475cbe90b036424e5a1727a2dc0009c732e29c5b94098e591bb1c6fe649d41a8718f35d706b32216920bbb104c057e9060cc228d807a798201c48ce26e0c40fbaf74cf29863d06e0561efa0629230c6a98744435c580b7,
  0x4ef84f79215bceac3a0750bcf8180bec5c64c85b8001aab3435921000ded9c2bf1aa001c589c728131cb237638dfcd43ae7141ad7e88a3601e835066718e65d3389322649dd85a750f35e62411002086730103e348ac0b7,
  0x350e28d807a75cf298606a0d6ed580a0274c3482895846e7b0119fd5bc1ecaa2d21a40017e8190767bc9087520c4c9f60510bc8dd6f023404000d43ae7141ac4e3965fae50451b00f4f298606a76af41c584c46e2dc0c83b,
  0x518e8d0100075c1a8333b578606cf728d0f6e8dcc3d472e1b840233470134690001146a1c51b00f4eb8358b70563483a2020320ecf78b7000271cb394350eb9c51b00d41add305146e7b1df9fd104808000b7138e59ca08a,
  0xd6e303a0d2058e2c2617f3c40640da883eae7c372382fe001c589c7281304507472c6a1c51b00f4eb8350660d6e310106e470e7c403983e0e5cbf8824665fc003a3716271ca04c718e282305a712644110072fe5fc003d4,
  0x350e28d807a75c1a8358d35c64dc798d45b084d760da1e6001d706674ab5d09800138e50451a87146c03d3ae0d6560ad3705b4bb9030d41a800050113234f94500003ba9c8500a00002dc4e396728228d43ae7146c035066,
  0x6022dc4507a794c30c93a819c07dfb3af1402f47992c2349c8ee8f1154669e8a5f26e35cac15a6e04f578a06160525388a00006a1d70661f8271ca05a75ee30bf38b7146c0352d842635d0fa2129235c003a62fe271cb08a,
  0x7281305501b718e29c90b72346c0351f60dc1adcb2381005f9d30181141e80f91d1a635c6a0b0000d2d2724f1d42a8000192fe6a1d738a3601a8fb06e0d6e2c4e394098e591c0800361987e05a7185f9dabc3724e99cc818,
  0x670dec018016e8dcce13666ca5ac0d9745fe0802d1c7160001c589c728130bfb961146a1c51b00f4eb83506b7180640db9974c7d9c906e4702005037f6382c0671fb750179d88a00002800c89c7325fd809a875cf298638b,
  0x1e6001ceb9e75eb6084a1f4425246b8002fe6a1d738a3601a8fb06e0d6e2c4e394098e591c080732e245b81c74c28180866718e8c5816b75e3516c10943e884a48d4000e2d8089c728561b82da40c424a49871a80018237c,
  0x750ec46b85e1a8000288490c47ecc931c6fe35c0017f350eb9c51b00d47d83706b716271ca04c72c8e0403997122dc0e3a6140c05c60d42fae75cf3af1ae5616d1091e64f46a00040c4f59793d000c190913d00052461a15,
  0x6feea009999342fb1ed3e42b40001dbae794c30d806a0d6339d41925642a9f611b19c000248ce750ec46b85e2120003a8874043cc0038b138e502617f72c228d438a3601e9d706a0d6e31ccba63ece24372381003500f8ce,
  0x3501db8b138e502623f08c280bfb0172c6a1d73ca618e28d806a0cc1addab8c08a5690116c7e4e8cad000638dfddb84a08e115203af38a740413a10c809c0aba05bc17dc59c9602e21f53862b45b1d18083428080031c,
  0x72824dc738f026e41c8b01656cb19686b60ef8de0a400982091c893000e29ce2027827e4498901186e44980074c0641d38a750e706a86b60e8bd20066794ed4d807b71ac30f8074602f8c260563f6699f63e4240f81f2a02,
  0xf6f5c403de7a8240000b70383501d8a0716271ca04c2fec05cb08a350e28d807a75c1adc61f00ea8e0848ce08c56848303120001c53a873824c6b9d30780b9c5b8870ca3dc901e5f64844807058e2400038a738e981d019,
  0x7d84c848000140228d43ae7146c0350667183cc35b8b138e50263964703501d97f6022dc3d01c120e71d039d798c0dd0b9e100ebc848ce08a240000a01146a1d738a3601a83338c1e61adc589c728131cb2381a80edda890,
  0x2642800009016e0b04e3967286a1d738a0d66c1c60d21141d4333b578606cbfb01794c30353892d4e6424ba3562419f6132126000bfb01138e59ca08a350eb9e530c7146c0350660d6e30500d41e6241c4969092e8d58906,
  0x58b79e18d20361d4498ce732e982885e1a807c6991a4e42a8789067a22400039c7505b4c2b98056e5d983d571e029c8baf8021182d19120c0006bb037503500003b1401786bb037503380003b140ac5593de140000833ec,
  0x5808c1b07b5fa484f9a37620208a3b01556b6caf88a000271cb394350eb9c638a1201883205674ce2dd90190760ac233e3738e80cfba10b2ebc48000138e59ca08a350e28d807a75cf298606a0cc1addab8c16e5fd80890,
  0x1c8001c338816e338692471be001bf0e41a4001bf0e519c001bf3041be2dc0033862e2700037b62c24c0004207ef1448000714e30d43ae76a6c0358660d42283d09c728e58481c978818832056552fc9c5bb20dc119f4240,
  0x638dfc0b08a120395e28610b663484ba07423940037b6707048480002c2299338570ec91c338864ae01c1093702e0c4e002638dfc2b85833437c720e11cac6993b19590394000e11ceca1238e5000c10708e100077525913,
  0x1146e40034b60cb04d4000638dfc0b01511451ce819b0c61782e15a212e81d097f000df4d295a00022830bb728e001c338870ae1d8e37f1ca4844808a050098b690973ae7872800700e05c138376c48400386710e15c3802,
  0x742ebce30183967c15e1f0000e41c70180d6c1de0a4045e1bddabca360c303d9f071a7e43aa023e0001beafc25a060993bc5c28080034b5c4948939f9000688cab8e090e4195b2c65a1ac4c30745e7740037c6fa654ca800,
  0xdf0d79af0001e43e9e83d00003907654c8880037d2de5bc0015a77cea1443033c4769e0a1d75cc4509a15000d2d832c0426001ce3a0606e85e0abc4240002f85c0b0774308640847c1010003e0569b7bbe0127c0003a0,
  0x6e4308423960708d3e2296508ada047f69d06c8ae4ea2b80037b4088100034b4a88e0003e4264481f025a468000e5a1242a6e4281fb638dfdd7213622874ed28831aa14b516f022ea00e22245e254f43a935a6bc3fa33,
  0x1b2000dca020c21682121242a140fdb1c04e055bf9cb4661ad83bc14808d517b034721bddabca7a0ea1ee881786c30c91a6386f3808a3d6048d11c1301e0f81edb5015c5a5443983b4d590eb57624d6589b5a4d2828a10ae,
  0x2de0444922f12a245529eb1aa1f4490007526bc3f8d50007ed8e37f60e8886aa8d1242480020275cf29490660d626183b0c1f8141f91fb746c70138152dedfdef0d933211808bc147ab3581234470b949814200003c0a192,
  0x3140fc1f1fb63809c0ab7f20cf14f638e720cad9632d0d6c1d178920006e5010ae1241402683e32a12109215124000571b9284808fdb1c04e055bf9913361202339c7506984939872e8cc35b0745e248001fb638dfccdba8,
  0x5221bc4108176af28ef3ad6181d5012fd46ec40a42dc5b457c852d61240000c01c2b65cc0a202000ac57f1f92844545a15b000d2c938f04a6508001c5720689c70ae0006e5010920c8158e1b8770a674cfbb2746e7024046,
  0x1401f04e5bced4a41de3e0ed03085715c5200006b60e8bcf8000740af1d09de000ef9d1a88338788263d5290000dc89239017c2e05815c71430842720f54f838e3c40600ab6f760a21ce3a001ae855e06b60ef052022f,
  0x73c718ad8640ac67c2f8583ba56c0039d73c779d415b0840fc5705f0ba7c1e08663da56c001de0d6e75cf3a0742e10a43a87aa7880abf4510aed0905f0ba41cc81f060e8dde515b42a56c0030c42a0016f0ae76a184f8212,
  0x468001cc356510789abbae6b084d1980069ae11d4397084e60cf96a0ac0551119f000ded9c1bf4440016f21276a118241f03ba0fddf288730789ab2136aed60ee8006de7740484277c7740037d50c84800384750e81ceba1,
  0x3ba17ccfa3a0b6118cda3d6fec70cf80060cd2ce6a3d000248110361de0eda69b92b67742e85f708521d423a2d46280a8564448e8001b9290e8cce056444c71bfa330d67c183bc1480ed4d83cd54e2083da34474001e3bce,
  0x4ac001bdb3857293c0033863c9380037b63a92c003847aa7880aa884448e9df18a0be14c839c5342e41c723a000f54f1288708ea02e05b20e62c299c53bae41c723a000df0d21dd000248110361de0eda69b92b6e10a43a8,
  0x7e8779c81f071c184d119f000df54499f0008dc2e8610aeaecd139071c56c001b91240ec1b02269a3bdd438429056ccfa3a72e1081fb9838a2b8b53900be1740ab8e336dfd25a4e4ac7c1da9b00cce343d1ed12400127b1f,
  0x22a15dfa1cb22a001af35d052084ee032074138e30382e6ea0cf8362f60f8283af720e39b79a23bc184321cb3e0ec1e530c22a8e1f48f0228f008a8002624b48aa5822a0007783806456daf05007c139aeade3ac67dfb3b5,
  0x70e675c29ca000e05c1bb63c4a21df1f801667c0034b60cdf5bdb0439c0f8281ca318c398698c0006e44903a052084cf83622a8f4ad9fb47ee4c1c05f0b8161c83843b8e38bc36f01c24800021052d781f04e6ba7701c032,
  0x706728e731c04e055bf92172e1081fb9878af2dc700a0bee416f32b76acb0d42c365a1e43507a358fc834092000c11bdb4b60cc51adb156b8734e7000124e05c1b80704e88dc85007c138c612133ee800c84c74271884864,
  0x4e054ec16a72ee60ec00047a84813a12000248dc802744e01c09ce704e0d8e02904e055bf92172e1081fb9878af2cb7b8e01417805b905bccaddab2c350b0d968790d41e8da1bd108204f59ca0006e449002744e01c0b82,
  0x1001a1ea212000728491b9424124251d82b67ec1d83669a88877ade750e102083876a41d1d23f4b0204420830fe791ea1b60fa778068683368a4309d8000c18f21e4000d2d832c24b0001a5b0658c8fc0037d5168e800029,
  0x720e39092585f293de525f42a7600034b4b449d282531d297c0034b4989448a0e94a69680034d708848ef23a102214401b6424001bdb3857a8e8003d53c4a21a6b843721ad83a1276a6c03338d7a81e8400e04240011fa29,
  0x1007ac003ba4589900015b3f60702c2bb2b6000e509237276024a3d638055bfbb6322108ec0003947601482702a5a9eab9872e760001d83721742f9ca12456cfd83b06cd35110ef750e10208387aa41cf128832062c29bb9,
  0xc272c0e05b46602435b074c87adda9b00cce343d02760609c0031c6feeddd73070d6ee9e530c76a09c0aade7acef02f85e324e24e4a407080895608279af7980ab17d83c41380038c4c971ae81e23c4002130d01cdea1eb,
  0x704e00458006bcd74e401d03f009fb1c90000a40abd52b6000491b93b00841115b04e124251c804e000ec022042728dcb1c02adfcc8842778649d4027770a142f827000c71bf9ca322054ec021778648113de708ea0dc842,
  0x51c77001381706e24179ae7ea1e8051b435c000ec1ca0d2799af35d07c1382810933e7701c3d5036718b9853750ebdc838e344185148683646d43d1e3000130269093b0001831e3394001c802a71cb104a9b21161e4f21ad]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x720ef9c71de3441ac30ac4594ed4382de59a0d8e480004e2481e8512b6d79ae9b909c141ea9e2032a20fc3be74002cef3a1770719fb04a7e6e40e49c815ce38b98360c20516f21276a22cd708b000728349e66bcd74ec1e3,
  0x2fe485c0b83700e09d131c6fe108cd85f0b8260849a87420981286a74009ce2afe2b41884580037224813b5e0a01441e84e6ba56c4583a04267cee1730700c9d41c60c6724e59d60c215c1b1a250a024138003c4fd1fb288,
  0x91dee0e51502a00033849439400121702e0c5b8e11c8384003a2050058131212dae71ce80b73c5bc148242fc5b01e03038cebc20092000e11c2b8670ee21930e571ce3c053907225fc4588a050098b690973ae7845800,
  0x75e6a1618253d01a83d0e13581d04580060c7a870800004c71bf890242058673c50c2edc2d81831ae71d000b7cee85d81c60c8338000e124222dc0b837440098e37f0ae160c7b9c750634cc85b0a6674310a819c39c720ce,
  0xbf9729fa2fe0005289a2b4294003db650da9333fb2a2568000fc5c8b9898147000f945a1131ce0019c3681ca001bdb6719c0018e37f004e01c0b8270622c4908a04e339c738f014e4195b9128ecb0e819b65a1782e098,
  0x1c2ed5979b92b2550a08b85b8bad3794e2a22893d0a20000540b0e10b6c984c04670ae1c2b8ec78044df28ad392cbce53fb2aa538a8a7a1d8001bf0fa39400070bb5372550a0aea4d4344e48005b06e4a71b9000c19089b9,
  0x2aa544e52e94e0314510002b2550a0adc5d29bc629c90000540b0e170ae1cfb06e76ae102d8fc036f21c33880b070c97b261302888b113170729fd95529c5457493d4f437459aeb144000dc959282b713514e1a24f45c000,
  0x70e7d8373b570806de4386710160e192f64c2601c0a21d86e45c1c92262880038570ecbce51877f65447600008c16c7e0386000540b0e170ae1cfb06e76ae100dbc864c261c33880b070c2b92f2563b0510b42607256c1b9,
  0x7802a49c2f65e63789d2801440000a9133c65049c16422458d4027f2744480037e224448002f54fc580b20002c85949c27c2700010fa6c6d4264f18002aa538a8a7a3920016c2dc2b22e0000571ce16c7e13002a05870b85,
  0x738e19c40ce70ae1c729c3648c959308b60e1adc201502c634ccaa25faa902d8680e66447e0e13ec1180d83876a6c04c06e64eda44038d0f4f5de42a060051c9793014a5fc51129170554a71102a27257492b1b431476112,
  0xdcc9db48b86d4568a89872564e80007310844908138000df4400813ec6a439912000a95160661bc001c338848ee15c39c314a314958da000ce1228c5000ce1bdb7e60870507b2300ac88c58a50001606f857638dfc480e7,
  0xe19c40ce70ae1c72858386c9192b2611615d8386b7080540b31c6fe241ce0df1ce28875be002291c6d05b2743780d9381f8384330a2000c1c3585b3221186f1381c27d83306e100c087e3002740e0e893a000f6c709f6,
  0xb014ce1b9c3924acbe9fa2b49b0acb7040e5680032f18281cad0006f8a1c9d0001c2245512a40e637c000580ae0558e37f12022dc238570cc99c3b247101ad83b25144668cd8110b664032192092bf964bda64eca06d0a2,
  0x78c3546a8000b0c71bf8900ae63dd41990a6289ce18d0b64e80d9c35f422cc884602a05835aa25faa90340737261fc400d51c2eb1c6b000f4f29e486e28ec30978e72605fc5c15529cba4ad1271664f5758dd1aa000a894e,
  0x2cc71bf89011663dce3a831a6642d8533221186ab0775c3743c02447425442aa5110001d7091274be80d8861102246fb8d2b41e03c0006968a8ad0006f67806f800544a90390dd0001618e37f12015cc7b9c02a0586fbae,
  0x7b62a1a812f2c8745c99306005fc3f8000a6160e18b82aa590948b3372bacac964000544a70530b070dcf39d3924acbea071e8565361640001e8469632c6001be9b12c6000708914583546e8001c28a4398d50002882c057,
  0x7e6629d0ba0150000358580ae0540b31c6fe2402d99b1bcea06abb50cc1fc7e38d036f4c3f8000a616c9d01b5f41ac2bb1c6fe3784007f0b070ccdba8322119cf39d02a058483ca7a01984c06e792c31c6bd71ce58c413e0,
  0x26c001ed9654862a49b14b1b6fed759551520016d2ea2aa4d8003e035245de01361e0c008b8002ca90c898a97806a400338492594001116a65900037e60844488800336379ce3a81aa629da8660a63f1c681b7a64e800053,
  0xb00540b31c6fee71d418a77c649e981b030e48bf3c33724388b8493a2e4c9611a1524d80f93718c524b0136000d2d8337b608bf8e914e406b607c960000f6cd493d18c52d7a2672c02b57a8c6000ded029a90008116d94b,
  0x1c83189b8a915200054ae11520016d3fb296580000571cef81edbb50b00540b31c6fe649e9a260360608bb927866e42481f3a2e4c9611a1524dc632da7f652c6c0007b6538d48c61b0318000571cef81ed88b3601e9da8a8,
  0xb00540b08b0360608bb927866e424958770390aa11d14cf717511f14c001ed8571ce2a02c01502c22ce8afe72605083bce258580ae0a938ce840fba0724ef8981555d22a4003937b6058b00571ce0540d8187246e40f91a,
  0x638dfc480a80d61602b81502c4e9dabca7a06c03330c71a39c3d3e04728d5edb5073e1d5a89f66a4200b2136316c0c6c0a914c719663a104a07dd0234724ef89613018cb616e2da1b61fc0015c2aaba4630000ae39df00a8,
  0x3202007011d000ed5d706678606c6c3af7e8360003b575c199cf39d6602a4c2b8f0e0ea1c89ed38a1686c0006faa50548003a20a8e83917e8e3dcf33073a2980005702a0598e37f12022c3587f4583543f8001102884587f,
  0x5467b4400730b416d678a6000e41c73b575c199c682a5bc17827b8770a76c311d33900748eb9c23e668c81b57980087008023a0015e06676ae34380710f47f0d802b016d308f8003a6ed5d7066152634c2870004ea0dabcc,
  0x610c3073be03bc1c841885420e6c54a2934e3c03e1130f298130a431661e40034b5ba2a40005702a0598e37f120375d707f0487b0118a60fe000f128870ee15d706676ab79e181b14c1786c11d73ce74549850e0ea0dabcc,
  0xfe001e285b0c28e4da85f738dbc3f00002cc71bf89011615c2c0a21101fd83bae0f214c541880b6118418780488e84a8850fc6b43c0004588a43908300022d838791062a44b879000ce1118a9000ce11208300022d83bae,
  0x2cc71bf8977a6719663a874209581ba02c08d00fbbe258e48631301440000d818724741d78d403e25c003ae794c307388b0d6c71bf9177a6719663a804a640e294212a000c79997502200005f6deee1d004a742740e3018,
  0xf0c71bfbc50c20540b0901baeb8333b571a22cd807a0d616c3fa351108e43987512a7d84007f000eb9e530c0c239df03db1166c03d05b02ac71bf89512e289e998b7502540008b3601e9d73ca6181847386b0cced42d815,
  0x12a060510f00fc0007805f0c67e0e89421e00011a8730ea7d8400b37267456681d1b05d478000170aacac90b5a8360003003903c173a2e2522cc0018d5fae709399a45c25c318ac3f22880034b4a025c003af38a0944a800,
  0xc20540b0901ba1f8121ec0462983f0000f0c71bfbc50c20540b0901baeb9e530c1ce16c3f386710425d0ba031aef9f00eb0be3683f0000f0c71bfbc50c20540b0901baeb8333b571a22cd807a0d61f9e530c1ce16c3f864,
  0x2cc9f57a96715abc83f8000720d5e187e000c1c3907664c2a45407600016cc88467aae4c1c3261f81a03c800638dfc4808b02c1e1e28610b61f983bae3bc20cc6bbe12217c3c86412a0606f87612c5683c0000f0c71bfbc5,
  0xdf1be982144000138dd1060018e37f12072c0e15e726161d73b5794f40d80660d6c303f38d4c83cc3d0744821ec3fbe516827d1c0d403e34ce307f00009cfb01c234f81edb502c0f89a89b929c52c648d16a45917a162,
  0x7e4c31d5bda15200015039144298000580f0c71bf8901161fdc2b8664cc91c406b64a750e1ba104c0940fba004ef55db18d092bf964bda64e3699407f0001603c31c6fe240e5af81162a0b4a821100703f8830500e45107f,
  0x7a21f00007c562e8c3e00076ab79d70662da5bcc7b9d016179cf1b0480ac5d787c028fcde62b20dc1f0003ae57884cb6b11510874ed0ad0000a8159cb7c2e5dcc16d2dee755e00b73c1ad83aca3b6b117e86f778105e53d0,
  0x76ab783306b70ee1428862092178c885a75e719c8b8f66047dd03cc192c0d9986e1a6cd120be0248cd9edb376f0314d4a66292350003056fcc11be37b670c24330056e66e1ba86e6ec905bb8c9000ed56f0ad242c1c3587c,
  0x73c1add7b917e6e3ce30a6588bf565066794f41da91f3601edc6b0c756b7946b3a7c01d46fa065a44f1060c04300ec699d10bc3000039d73cebc8510842e6a49e0df000f54e58a671ee45d7c0108c169db191704e006d000,
  0x5fc0898185f602fb09912023696475800670dd86d0006f6dd46000020c3001783005672df0b977305b4b797073aaf005b9e0d6c1d651db5881bdde041794f41f930c756f6837800180300000da72ed11cc16d2dee755e00b,
  0xf82b4909cb7aa351daade794c30d806660e1ac37ba073accdcf0c0668ebd200da0e0cd9bb87b36af31e71ee0e61b875845336c0c321c607634d7f3e0248e8dedb376f062cd4a662921f000121638dfddb1910c8648e3014,
  0x4c095d00277aaef1df1920be124e19d0062c1c41ac96041b8548003965a4af01c75ee841301f74009cb63be3a0ea02f8d70fe0003c31c6fe240e5af81161e43b07f046298419ec5061f03e00004808c54b1c6fe419c3b85,
  0x1480019c2480f80003c0780001e02e8610ae6883c0000f0c71bf8905f022ce58790f82a41202314c0a9ea96a15a09dd79d003e17c6ba857501e00037d5082b40007c638dfde287812072d7c08b0f21fdc238664ce20ea3a1,
  0x2fa5d5d28203d22980001502ce39c832b71ee459632d60e1ad8e37f106f283330c1ce291cf05c0b6e74c899b1bc3f0233a802606ce2825070a4c412a00dcf18fb0a4000055c7b9171ce40e83af12a1247209a14825c3e11e,
  0x656e3dc8b2c65ac1d8e37f5f072c3cbaf742099d008331a7b00807f0fe001c7390656e3dc8b2c65ac1c35b1c6fe0580a9d0148108209911bc1282499b38ae71d4013048094cc810726299498661043f0fb01b0dcc0852000,
  0x464e5dcc1aa11e384363a4026000520a9000e90360a40001e1c7b9171ce4045b1c6fe2903f842322255cf05c08ce74cd9c57500a4129d00826641216b0201fc0038f722e39c83af12a098248273a025400078116291c7390,
  0x71ee4195b91658cb43587f0baa4830995090254e2b9e052e74549e9070e4c100fc1de0403402835404c708820260018e37f78ae39c832b658cb55286d0d08ac12025052ebdcf05c73a66dd400a026299c30107106cc4388d,
  0x73ae79d79703901fc8510842e6a49e087000b6d031500fe001c8b8f0d85b5ceb9e7e6718ef39c588bf5653e176af29e80660e0e356f3c351ac31d5875078f80b786f0225b0110d33a21783c00005e0e45106c00022c3c38e,
  0x7080901596f1b22345323f7a4f50400780001a0369e114c000ef06b738ed5e506623eb79863d27a821c4008d000f3805b9d73c15084b8770aebd39bd572ed11cc33a2d421c112fe53237d032d229a5516a087000f55cbb98,
  0xd81e00031c6fe04c4502802c098b6b9c73ae783c3af7200bc1838e388f14e30430c8ef0eb1cb50a56c120540bc764098000262280b02804c5b4ef08b1481adceb9e7385a98e37f722fcdc79c60d81e02205232264884860,
  0x2b6f541210973ce759817d060e10e19920b22340039171e04dcc397510788e587811422c2c08d000e61cba883c472c90a3360e1aced21d74609c41afe76af28d806671ac303d1d746a0e1893d5092ed85eb0f62622c00028,
  0x3ac7502a0bd0002358e37f78a04dcc397466a20f1121746c1ce587811409c4585b5fc17c2506376c6480e0a915200021058770ebc04ba16dee8054800026e61cba883c4485d1b1c6fee45c788d0ae1102908a3220a013060,
  0x11456dea82804c1e0120bd73ce759817d30c0c1c3011710ec0e185e08e2dc3c000708059eabb6704e018e37f324164508b71a435c941221a82dc0033848c35c003724ec29c4c89f142350508006709086a000730e5d441e2,
  0x11a04dcc39751078890b1c6fe72c5482804c0e5d78ef2bc1182d19115200009b9872ea20f11cb2428cd8387871ce400488d746c71bf827106740331d7070f54248623242a40008d026e61cba883c4e8d8e37f78a2a430860,
  0x1002000013746a21cc1e272e4851988d0f0e38048087202a45b82804cebdcf39d30a2f4adbd50480f0be8ef020080c30080002a409b9872ea20f1121638dfc240603222f40008a04ea4961a130ce1d14e8b70001e1c7390,
  0x7107d51123e70c20069a9f7244680718d7c0f6da83216c4235350a911a001fd98718eff418baf3fe5385480075e7fca488d000df41682c30060c06878000160041fb07ee45c79e2510739fb3f503e06cb9a227082a009800,
  0x6121983283306aa58548001140fc2c1e25100211b9ce14a235c439370c2340008a026dfc0424b49c958f128839c2901f883360ed43339171ee343d0580d68d43a075472d74a017c6c2c81e530c7a07ec13a3714afd1f9878,
  0x6fcc10e11be0a66fdb33653fe5245bb6e6dac2432866374c29860360320e8e01c708e5402d1cd40285957315676ce87b93c0bcc51a32f82d86c1a40670ea01834b49564264712e217a0019c37b524148e10b7000c15beb7c,
  0x6f6df0e13666ca735ae0496b671cba03c1a400182b4b60cce1bdb043846f8299bf612198328bd3a4348e001f39a119ae1c76b60f0f88bd000d2d8337d6f8ce1bd8470bc7355701e0b471c6900060ace1a5b066fadf1bdb39,
  0x31ad202f0e26929504c8bd000c15a5b06670ded8237d6fcdf0e11be0a66fcff9496dcdb5848650cc6e9993313a43480f01f62a71ce03142a0178d81a55541a83d0060f6b454f2db10406cac2d842c30c6a000696c1982338,
  0x1ee4f18a2145f05b0d80670ea018348d432403c61800608d2d5890a1c4bb52a1321a800182b3860cded9cb7d608d2ce11be0a66fcff94916ecc998b09614c305e8d406c064e00452a073500a1662aced9d0f7278c51a3189,
  0x60cce1bd9be6dcdb4ffb090ca709b31490a6d94df8bd304bf01c01b30630dec1d23803480f8bd000c15beb7c670d2dbdb39608c19bf1bf37c2ddb736d612194331ba3fec298603b380114a805e39a8050b3156763d8618c4,
  0x6086f9b736d612194331ba3fecc9988b717a1601f94e38007ce6b5c27cd6d06a1b3603d85f0fa2921a43507a400be8ba2390762001c01b1865a4230490026705e800696c19be1cc60006d4e17901e30c00305608df1beb4b,
  0x43830c003056f8df59c3046fcdeda5b061522f4161be6dcdb416983304c24328663747fdec9c003e735ae04427cd6d069b01ec1a43507a7320fca72354101d16c10c1b6bf9000490367305f00060adf59c34b60cdf9bdb7c,
  0x37e8043486a0f406d9db3a5a2d10690060286e15a06e1001816d90f1a82f40034b32465c038aa3102684d8524a83480034b60cce1bd9ff37c7342293e3800ecdfa1a29e3100034b60cce1bd85829c7000f83b39a6fc9f14f,
  0x696c18df0bd39e2f82201f39a2f40034b60cce1bd9cf37c7fca69c043c5405f00060adf5823386f6ce5bf37c37cdb9b6b090ca198dd1ff614c30548bd6460b016b22304bf0c18be18671c6201f62a7018a05908a5402f1b0,
  0x37e71c1708d0002282c0083f60fc13b9171e789441ce026dfdaea4b280938be2560d629041bb57946c03338d6181e91ca356c21d046ba103e2f5d023d6c4d8cc6be07ca2d1b209f65e8e0dc900282a75071020260019c37b,
  0x29cbfd5b23507006c030740ea730b59bc3ecb61b287b1f2d99b3ada406da0ac3696d438d712e513c2780037d696c198237c670ded329be6dcdb5ba37330073d490440a47358ab1417c0d81b98138400591b2231064c2005a,
  0x4ca6f9b736d6e8dccc002c06a2dd848650cc6e8ff9810066c03486a0f4278df85908014ca7a353848003a14e1f2b600180060adf1bf34b60cdf5bdb3860800cd836e6dac24328663741e8350690022ddba3731601602d83f,
  0x8c279838854742780000844414dd439e73ae45c7b3046e0b01398111416c1f85839c20dd73b57941980186b71a58c8930c4788d4a3b000dc1d07a09e170538a893d4423444f0002fe8e09809e000c15be37d670ded8208d,
  0x3e2c983306d0d08a436800026e79ceb9171ecc00423705809cc088a07e160f128839c279bf80f4969392b06b14820dda9b00cc00dc687a2008e49c11253eb608109e00004c4505b0b0e45c79e2510020e72f97ea644cd81b,
  0x46e73809b9e0b6e743681f13cdfd25a4e4ac1ac5208376a6c0330bd71a1e87e2353da06c3a8747505e1eb9020f6b60688385b404c0000839cfd4cd81b7505cc4f000026e79ce88a07ee45c780846e7399802c13c0801c393,
  0x6121a40f8bd038ca9948650cc6e83d1f30d473d491c003cc298605937e0ac0c0b73de0cc3aaff53c7dc30006100731802b032465da205e01e2a99d29c23046d00a551fa5407526b036000450580107ec1f827722e3cf1288,
  0xd41e80d86d72a0cc0baff3de1d5de1920c0278de29c0f603d8001b000c11bdb7d696c558a2b032465c2f0aa23046d2909e000df99c37b6f80180229e06671c300553261b400305608ce18337d6f8deda5b7e39ac558a1b0,
  0x664cc58530c03c07c0e1c039e11425047524120d09c706605d4f1cc688ce9008fd686d09a0b406e438d9eb3f16000182b386f6c11a5b066fadf05eb2a652c2432866374cc998b0a6187340f01f62a070e031439e6c149069,
  0xca198dd07a16ea48e38324aea68618311768690c8c1176001be37b6fca79008fd186001be34b60cdedbf0300660bd4f1cf4aea69008fd16e00182b7d670df1bdb7e696c1982339036d71ad9b017aca994b090ca198dd07a,
  0x3805a4250013422dc003386f6114299c037e0c45800060adf59c37c6f6c105801b6b8d6cd80bd654ca5848650cc6e83d0b7524120e38321760a8e11746ccd940d80060adf5be304670dec0d848160d71ad9b017aca994b09,
  0x25cccc006028108c80bb000c159c3066f8d2dbdb0437e73c1c1b06121a834b2a652c298606636e68437080082c00e630e61a634a124c4a29688b11413e5cccc2531eaaf9002ed1f027c003386f6c11ae35b654ca418818,
  0x16e700189bf2e6018022b61a4108ce18a00227c0034b60cded82049082730c530e61a3480037d08a17cd00b7000df1a5b06608df59c37b39e0a99532939c5c8e6af96cc2c1b29a016e6fc2b1c713e17c5d89f000c11be37e,
  0x27c9b06d80008a128690d4000ded8234b670ca9949a13f238c7425148449c69000608deda5b066f806ce78a9664cc45e9ce2e427c1909f000d2d833056face1bdb7e6f8c1195329612194331ba39c6c03d1cf0547344f9c2,
  0x662c6d8eb1e08a14c1f9c04728d4c53201001d02d8e05680d86da5124e4c060a004343d89f26b1b6000a7a6b4f030460800696dec2083108e11874b2149ab9c4c91425636d0015929eb613d9511b60018237e60c3d9068ba,
  0x3f2ad0890e32663a1220db000c11a5b06670dedbe1cf05e0e0e382a6b8d6d9532901e030ba8072d2060df8db4be104219a401e001beb06670df1a5b7b608df8061cf05ed71ad82a2ea01cb481837e03cdb838654ca4dd332,
  0xd20a817b3266271c07b000f636c228b007e8e51a8800eabe8de0041b6001be338696c19bdb7d608df9801cf05e71d9532937468c2f9c04720c4df8db46a7303ab0e378c34031901b6001bdb7c608ce01502f6aa10421b54,
  0x6436dcc8620ac1905b8d2592ad82286e00ca602280060cc119cb386f6d2ce782a05e114581c0472708188366400fcdfafe002635ed33b6429110025125230498045000df18234b60cce1bdb7d6fc73c1c32a6526e83d06a,
  0x1f25716b801000d2d8337c6f6ce0e029c5fe73ce695d432b5ca08d27b453da83214889ac948b0000d2d83305608ce1bdb7c6fcdf4df89f636c758f0bd654ca5848650cc6e8e71b00f406ce78a9054cc9989cd0d41a58530c,
  0x17ac24331bf08abfc0084300200185b4b60cc15be37e670df5bdb0437ec6d8eb1e654ca5848650cc6e8e71b00f473c1506a0d2c298634e5fe5d14e1f50c8011b280c0021b8de36631c6343d9c20be6ad1c8746402c1002dc,
  0x1fe409fda1b4402e802000696c1982b04670dedbeb7e6f82f595329612194331ba39c6c03d01b39ecc9989cd0d41a58530c13e350e003137e0041b2962ee36c0306456c00400305608d2d833386f6df04f81b39e2a599331,
  0x816c2304575ced5e51b00cc7d04c06b148e358607a3e28f11ca3528e7b41c06e1001d09492b750f218017325e03c809c95b403c000270109606e87210a568228000108882988a07e09ce7109150e11931732f029041801,
  0x25eba40980060adf19c37b39c5c81c0b9026704d83090d46fcb98566000517f09f0c67000980016c28c4f8004ca00c620130000211bb9171e03c1a86c01e001c8b8f3c4a200423739c2282c03f3f604c0c02a0388891e853,
  0x360e19c99750268f8073005f61ec0980001e0215da370380a8e73927260bc229b076aeb83339071ce343d3ca618789440a40d606111027114be4b9bc5750f35e608060004d010e00c67ed1a99a0e83c05c0b45c857068116,
  0x71c2dcfd9e2510ef8c681844409c151ce5f2770b9bc5070ea1c20643201145dbae76af28d806679a6850906b148e348930c0f42cd1b0b45c81d08b12f1703182b00001e0215da370388f40c22205e09c151ce17842422b88,
  0x1e0215da370388f40c22205e09c4539071c0a8f128839c04dd0ba016e159bfa4b49c958358a4106ed5e51b00cc005c6b0c0f43491ca350c44483a8744be2e15b9027505e009800026e85d000f010aed1b82f1140711eb90,
  0x3c4a20e70a40d6e79ce85c0388f423027054115dabca360199c6b0c0f47c52fa390704498005600003c042bb0308891b82f114e41c71e251073809890084105bf9a249617d272560d6290f83c1794198f6b0c73834809800,
  0x7c4de8a596530e998930130000211b9ce3c4a2007abb7200bc0c38e1148880985b0b8f15bfa4b49c958358a40ac104ee9f076af28d806671ac303d1f928e7b47a00f00004c078085768dc1788a0b6e41c73c56fe92d27256,
  0x7a07ec13a377ea0e1ea81374207c00ba047a63424afe7b4f6da83e237234409800722e3c043f546e0e04503f01ef542c08b5f07383b08376aeb83338d0ea6c03d06b7a07edf98a5506888443881a6e19f00c97b6d41bc379,
  0x6c6f54c68327c0159f29006c86e59780d000df0c2056000021d081f17ae811eb6231a1257f3da0920004503f0b0fcc52a83482e200680e0f6e194fb9301a0004503f01e161c8b8f116be0041ce0ec20ddabae0cce343a06b,
  0x6fe92d272561481a0418fc76a0e1c6bd50e81191e81f0061e0c096b2003b0dc8030002281f80f0b0e45c788b5f0020fd82746e7383b08375ced5e51b00cc1adc6b0c0f41d43a239026d74a017c6c2035d081f002125d0362,
  0x62888b99781a44085c0010000211bb9171e00c1a86c006001c8b8f01e0211b9ce1141601f9fb116be0018310540700216947a16d930460d0f547e0380060004503f01e161c8b8f116be0041fb04e8dce700d73c16c3cb9d,
  0x82038f80d2794854008000060215da370388f417827720e38e700174622d1984a60ebf8008000060215da370388f417827114e41c702a01e738b4af8708e19933880d629034109106e8400bb5794e81c6b0c16e1d43a1fb,
  0x3e0bf9e53d0618eacfcb4f00200000803010aed1b82f114171c838e1160a80e1ce01e5a59323d08cf54228380cc7c4020000060215da3705e229c838e0380a8079ce002e5c48042730688b485f708c98fd86b1480c511178,
  0x34a21fa8a26fe0d41ba4b3f69382ca564441ac520193d2159da9b00cce343d1762940100000101015c2e861576689c838e006000041ce46e03c01abb7200bc1501c71c228138010b87ec458312d28899306b148011a2041,
  0x302750feb9c0261ecf68604ec8d987b126260c4001de0d6e70f49fd76af28d811f0f6b7986087026000020010880211e852006228e732e5f06201981e64cf54340601f803c000350d80340039171e00c45001010738f1017,
  0x7aa1783019501e001a5a3008400007a337460100188a002020e71b00cc1a818859444a5da28337aa3f030031000020e71b076a03d19866722e3dc687a0d4f29862880087690e86b74600c4500d0021111e8523f60d01b822,
  0x19a428d4a172781140000f08002111397730e45c7803114034020010888f4291ce0680dc111092da0b9a60131b204c0001e05c42418800722e3c0188a01a010008440108f4e700f4661ac18a583c21c8399e9084088109fb,
  0x1ce841986d740fd47e2ad0c01ec3fb0020203800008722e3c0188a01a2f8fd80f002148221ce212e1dc2a73328114072fb0f61fd8010101c0000439171e00c4500d17c7edcbb980800100084439c649d417b2e2f304007f,
  0xbc655d8860708f78233d41000380034b4621180000f72ee60041ce14804c358404440042223d0a40c402344722e3c0188a01aed5e51b00cce358607a6747ccf780e0ea03800008722e3c0188a01a2f8fd80f080004221ce,
  0x6e7ec2ca220785d8a50130000d01bb3001e000008440108f4291ce01e1011103101ceb8ef24f64c9cd1f881100aa00700001e100042220021111e852062e5dcc39171e00c4500d008738358a40267ec072583c229839842,
  0x73ce75c8b8f00622806804002148223d54e6181c23853222607e3870180cda608d06e3fcfd859092178cbbdb7e401c5510069e5b84d2ec20a158001874085482480001ce79ceb9171e00c4500d0021100423d042078c0b30,
  0x1b2f5d8007b0ba0000739e73ae45c780311403c041fb0b20345f004002110e70492d63fdc21920b80000739e73ae45c780311403c0400d17c7ec008520887393986070a645c38ff09216c0000839c6c0353ca6181983580e,
  0x3e67bc2b075688ce8228330dafd47e3d70b41ec3fb0020204c00397730e45c7b8d0f4039cf39d0062280780801a2f8fd85b0b8e1dc28450baf504007f6004042280001ce79ceb9171e00c4500f0107ec2c804002110e73de,
  0x1ce79ceb9171e00c4500f0107ec2c80d0080042223d39c1ac09a5814c784338733d21081085e32aec42d3847bc8fdea080026000041ce0d6039cf39d722e3c0188a01e0345f1fb008004223b57946c03338d6181a83d013,
  0x62e45c780d008ed4d806671a3f03d0603e67bc369f70ea898c90800bcc006c80c33803000004722e3c0085208800c4500839c039cf39d01e7ec2ca22026eb927a5664c93939a4b6fefd4c903c7bc8fc428811006d807000,
  0x4e62011f80c0000380188a060020fd8594440ac00852212e85d0033722e3c068040887383580c4b0298f08fc0ce1cc3004208c17840880762aa1c200c000020e706b01c00c450303f61651102b00214884ba17400cc2223d,
  0x3e61a9e530c018e79ce9fb0b288815804002148222730c0e10c88981f865dae807154178199402dcfc93297c2003fdb08496c4cbc82be01369b80380001c00c450300107ec2ca220560042223d0a47381880c75c93d932ba,
  0x6606c36bc33ee898c9197100178553002304644d9017d6b6c971522a05593d013000031cf39d01c00c450300107ec2ca220560100084439c994b58497083fcc9013000ed43339171ee34041ce3601e80188a01a1ac07030,
  0xd60380188a0607ec2ca22722e3c068040021111ebb5794f40d806671ac303507a3e67bc3a8070260841e3452ec5280380076ae45c7b8d010738d807a0180380188a0607ec2ca220560100084447af55cbb44730ead9d013,
  0x722149c780401a038181fb0b28881580775c93d932ba4e6200230910e6784020000180380188a060020fd8594440adc8b8f01a0100084447a148e706b00e960f08670e67a4210210bc655d885a7088fd7d08000e000041ce,
  0xbc888073b10da030003386f6c11beb7e056060e0b660a8d94cb16c00c03800004010aedc838e006228180176e4d3cee9a1778e81113a138803000003114004041ce090154303b21f8e1419b8721201c00003114004041ce,
  0x2ed1021bab3bad3c0d80075c199da804010aedc838e71a738d807a0d41ac0188a0600bc0083c074d14bb14a026001d706600eed402008576e41c738d39c6c03d3ca618f400188a0607ec0b8017aae5da23987560302084a,
  0x7104242280001804c0200857600c4502f75c199dab9071ce34e71b00f40c0358173de1d4ff07b794c31b90070d4005f30ac26225d7f128746d3c7928355ee702a16c1ae4942280075cf2986004006228042bb6e4f41c838e,
  0x8a0000200857600c450303f603009a2208a18c0600001804c0422275c19803bb5008aedc838e71a738d807a0d4f298606b0062281802f002dc80dbe6262bf8228332ec5282280001804c042220361142280008ae15c3387,
  0x8aec1580c73ce740188a0607ec23bae794c300b9ce4ca115eab97688e619d16b092e107f9920ac00004004576031328031140c0fd84775cf298639071c004e70550c0114d13b21fe17824b723baf6da7845000180ec191,
  0x80215d8031140c0fd84775c199dab9071ce34e71b00f41a9e530c0d60bc00856066018bb1d72940180037d608d2d8337e6f8ce1bd9cd03873c0f9c003cca9949ba37e0ac0c1ef0ea2780329e06671ce105500c00004222,
  0x57600c450303f6004e73ae7946c18606a01811d1e8060260840f2220c606d7f0a17461542298870ee1403000018010042bb006228181fb08eeb83339071c05c009ce00cef0319a21f806c2a0337aaec822b8570e0180000c,
  0x6228181fb720e380b82f0027382a8607646899305e0d6030f0872036000030084b00115d8031140c0fd81705e0042404a0181c8429e108c2440980000c0212c00457600c4503002e0bd16842118244399ef01800002008,
  0x60cce1bdb046fadf8df01c6540ac0c1cf652705b30546ca680b600500a000098060080215d80311405c1780139c154300077642999300100006c030084b00115d80311405c1787210a7842309108a00009806010960022bb,
  0x2015110630181c8429e108c2440080000e04c0423d03c084022bb0062281802b07801418ba37105f9c30050000040980847a0192c00457600c450303f6e41c701747ef5442b97018e602085e444dbc02ba074201c0034b,
  0xbce41c701b760005cf39d0268f40302f39c88815805042078f486b64c364be801000021110045760ac0d81300c9600188a0607ec0b9ce47ef5442b97018e602f3b1750e10b600500001804258008aec0188a0607ec0b82f,
  0xa2135d0826740228138505fce8db783f77c01400001098134f101602aa20453a714a141d0bbe740010000036ba00c000016bc00c00008006228022bb060004008003f6114060010c600400045018010042bb006228181fb,
  0x3b001c12004000004019d870e08dc2ade7681403788a00e0000080475c0142604d742099d008a318a480f9ec3860180000109ae0c24095702c1c029d800c0900280000200dc1b81090144ec387046e14a406f11401800001,
  0xa6530e82070300140000176aeb82685100801802807742099d008a04e631490080387440200074c7402c008000004ec00704801c000010a2135da9e202c0554408a74ea48281d15bcef8163a03b0e8403000002ed402006,
  0xa000f128877ce81d0baf738c0cfc0b45c845097a2e4bc3b8038003c4a21df3a0742ed59abae0ce199fa3f33ae89883806000789443be73863dce8c0740e846d1093f002dd706b76acd433acb5fcddded1076f0f6d13187,
  0x3f0b79df33501608c339b00d6ee04ab8d0e81d43d0050b0128e81d15fc7e47922e78045003000002228281e2510e9c273be740e8484b8870c7e005bae0d6ed59a867738b79493ca61863c0280675efc40c17538c36003942,
  0x180000085007cb7890bd539608dc99d470ce20060000020180200776aeb9cf04e73a228142de2da13dd1b9872e484ad9b05fc1a8040000020981288a7aa0f803800002011d73ca618199da9e202c0554408a74ea482804e,
  0x2b782590909ebf80a3c8056ebc0a9082186a56a14d036001ceb9e75e818a693c41885c7d815000e61cbba30a8c71bfb87048e15ea86076866cce85e0260000080300c011d706676a030450280fcb782784b3a24241486f,
  0x9a011fb1d802e0a8450275247440300000200dd73ca618199da80400c01c0400c5242281407e5bc13c2590970e091c2bd520cf35a20136745b54696f12419c3596a036088b8015388f20e33de7786740200002a37c0a800,
  0x260000088a04e140e8ade058030000010061442604d008eb8333b53c4a20033a174001c4507e02e0681a3f58063f1d400a0c019035b073a20200cb0200c00117a400cc1b8f2a3b104020000010a00f9df00700000c00851,
  0x74674e3064018000009d870ee15da05176a031d70660fc018e5b97730744268137c2f29863d07560f8260040d6c1de0afd594970f9bda7c0209ce19e33a8e1e68641e2088001cb72ee614517073807c00030076ebce33f3,
  0x7c2796018fc07ceadd406434c00835b073b8901ed00803c209810a056a0180000111409c1f007242e8d83afe044000008060a213026bae794c30333d076a761c3b857680303f1d1396f85cbbab73004c0f8020d6c1c113da,
  0x3a014c797305441c6c29d00a0000080375c1ac0b88a0a00f8f128800c7e149027008f29861d1404020003ae0cc030032920c02287e03300c00000803018e85d00060a21302680475cf29860667a0ed41107e0680cce89cb,
  0x180841e84f3fa75ddc07029411d66805000021fa82171e741c880c000715fab9171e0200000100678944006008eb8333b57ece400b81871c228139c671aa482803e00efcdd68740ea7e1ce0670166c035bb80f4021b884a,
  0x7ad11cc08a7561f8e881303e009f006b60ef051c2ca7b47ccf78827e4ad4218121e2e343a81200000c03004242f54e595e0707700c0000060040300475c199da9e25100142708a0fc05c0d3f57860201bc030141ac521dc,
  0x19a344d4ad429a0880008a75edc80f8000026c1d706a5fce8c09292114199da87e0d67f402806794c3141b2e740ebdf3333720dc99a38e1e4d3d9b3b066e12c6287c21248c0e800002014023ae794c30333d076a061cb83e,
  0x794c31ea82176c111f301f262074001b075c1a835812524228333b50fc01403004794c31e81fd5fc1c03dba303ad11d5b3a69e07dc88527e6e3c849c671a0ac170bf6000881b80f51a06c3a81b000720110220007f43d87f,
  0x5f66c03d8066001c009292114eb8333b50fc06c0eb97730014b701339008da23ca618ce8020447e6718070190fe4ec850cd42e038001c8056064ff9c57aa541a23fd67406400109710e18b616b73808c00012524014033ae,
  0x8607df934f01c0000181b03ae5dcc01252422809805688eb9e530c674f41d59b00d4199da87e008039ce17b2e2054e21c6080ef00fbf269e0380001b03a015a23ae794c31e83ab024a48073af03ee41a7b8e34203800001,
  0x9eed56f0125242281b80502ae8c1e8067aaeb8331b00d4d14e30630fc011e530c606e71d41731cc111d7b6f720e380d80000213c1ea83770e702528502a000d83ae0d404949005794c30333d0036075a23ab01c0e8e3040,
  0x56ab305001200000401805008eb8333b5024a484507e01c009d112172e0f5cc16e7385ec1b81351abf83380e00000409292114eb8333b50fc014031b00d61a80703d09ef556f03702ae8da281b0e01c4ff00e0000040180e,
  0x756f69f9043024d1410acc2e61c4373a8708f300900000ceb8333b5024e35c738f720e44e28120000040281872ee600739e73a5b42708a06eeb83586676a1f97e9b00d4f85e530c7a0eaded3f20867440207a3e67bc39875,
  0x7ccdc9c80f271c7e00d84b0eac09c210731011c0c0006fa6ec0d800360eb8350440a48ecc406e708c080c0000066c1d706a0d60103340329404c000010066c1d706a0d60382708a0cced43f005008f29863d0030f857e9d1,
  0x9607423b47310511c2a0770e57c24ad62060600000175cf29861d001c1384537200cf997f0f27467e0258057aae79ce96d06ec0ceabff03a000292280b2e14eab87036000009b075c1a97f3a309c228033ca618ed40c1d0,
  0x2dc1ec031c87bcc0023bb102212cb5a3b0dcc08159d00447fdfe950036000009b075c1a97f3a300a039cf39d2da138450370cced43f06b3fa1c0090130087ccf78732dc1ec033ca618f541e018036741f337269e3c9ed9f8,
  0x26ab942192e0087ccf78730f60182923b0dcc09c2014156abca213b28a85d749570360000081800ad11d73ca618f41d59b00d4bf9a780e09cfac453a373ce74b68370cced43f06b3fa1c00901326ab9421b3a0087ccf7873]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x8f541083a76c5cc23907036000009b075c1a80704e114015e530c7a0bf80c344756d3c0d9d06e40600000300206cd83ae0d4bf9d180501ce79ce96d09c2281b86676a1f8359fd0e00480983c030d11e530c7a0eada7beb,
  0x4033a300a039cf39d2da138450373900600db4475cf298633a0cced43f16e0246c03506b008e442938f71a1e8f99ef0e68ec403000225ac158190fe5109d90a42e07c0008a00ceb9e530c38adc80e80000603802806,
  0x445cc1500005a0e4e9824000f0c1182c046000ee40304408c0037b6fcc192ba011fa3f9068220000040c01b00ad11d73ca618f41d5b4f746039cf39d2da138450370d6199da87e7bc075c884003ee3d8138d0e21d4f781f,
  0x3e000330656bcd741181a09c134122577faf298602e7f83086b0dc4bafb4ff8c8720e39c682a2f6008d806a0f4c0c2382c07ad11a1b42754cf818b3c136d3d392fe2504c536823000fad36128062001c4bb60340b0003a8,
  0x8090b58492767286620c048000e43d57e0e5dcc02400000c008180246c1d706a01c1384506676a1f9cf39d00a018023ca618f41d196d06e06da23ab674d3c0f821074770b9c04750e117296c0465109da0742e434abaef,
  0x2da13845037390eb8333b50fc5b9a23ca618ce80c0123601a835804722149c7b8d0f47ccf7874476201800112d60ac0c87f2884ec852170320000080600af55cbb9801ce79ce96d09c2281b9c8688eb9e530c674199da87e,
  0x71a1e9fb9ff02ef54f783d6881d59d1fe7f0c09fe3fd0f69886e300062428539284d69b45602c000005d4397730e79ce96d09c2281b9712884ed03a6221e830150000480180c82b38a0640000100c015eab97730039cf39d,
  0x2620c1f5be901e3b40780000207cd83ae0d4199f906b01c138453b50fce79ce80500c011e530c7aaef1cbb44730ce8b683739011c1238770af50370196040a9fe82c7f8358e281d4c429c9422e4d62b00c8007f274dc8b8f,
  0x2e7011d438479a7c8ff070104ad407b97688e61d5b3a2da5ac1b8232884ed03a174c455d050c804826498a6901e000453ae794c30333b57d6bbc970cf5d2090000010420382708a73ce740280675cf29863b608811df3303,
  0x1644d0a32d45de55c0a00000203c27bb55bc0382708a06e0f5d70660fc014e58067aa6c03506b68a0f01d0133fa1c009000006004d83ae0d41ac0704e114199da87e73ce7402806008f29863d00240600fbf2032d14109dc,
  0x76ab780704e1140dc1ebae0cc1f802806794c31db4000300000180102403c27bb55bc0382708a06eeb84c03d0cc1f8029cb00cf54d806a0d6e79ce804794c31d181b2dc7e1dc1fd022050220470e01ecb59737cca14fd013,
  0x60040a01201e13ddaade01c1384503775c2601e8660fc014e58067aa6c03506b73ce74023ca618a54eba990e01ee022af0225f40c04408e4fdf330324aea0b98b22385196a1574e8bbca18cb5d22745aa470280000084f,
  0x9c01c038000060140201e06477007000002eb8333b500a039cf04e73a2283f00f004484b7397730014000010060382708a75c199da87e00a0180206b01e0f427bd55bc0dc090140425cddb3a870811de6b033fc1c007800,
  0xc00806018f541f08a00a0d00200f720e39dabae0cce34d807a0661f8351d15fc04c0980006605e018fc3deea1de075604048001c838a0202c0333a603c0000300ae85d00060087894400711405c0d1dc01803000001,
  0xcf541f08a00a0cc02034806eb8330fc39003dda87e688f298633a7a0eada781d0304ec0c95729ab65ff0140300016b0197fc06400306416064000031140141980406900dd73ca618199fe8c32a00500c00069e43818814,
  0xe41c739c028dc8d0b4f028000a984b738110a6814338e18670e56d207df58312544a0970ca4b606db61662d04e5b5a810280005392d2544a13d26b18e2b136904036598b413950207c002f55ee444b0a7d03600001801,
  0x7ae1ed80226056f0da233a7a0eacd08440284eca28192ae5356cbfe4183346881b0620500013225a29d7592a2503593d01b00000c0088a00a0cdd7066720e39dab8d0f40d0fb804806f0c3f006794c31fe8c3220fb40a014,
  0x76aeb8333c300cf29861522a05580dbeb2544b89427a0320007e2d95ac55c0c000006004099b075c1a8060067aa0f84500506801007b9071ced43338d0f41ac3f1ef0ea0ccf2873806ea07e043570f2986012140061d0ba0,
  0x180000180600805c0d008024000008030186c1d706a0d601403004794c30333b57aa0f84507e0680cc079c83ca3f1e1c0372010dd438e71a1e8f78120e61d55c2260262800a047030548ab0190360740600008e22802833,
  0x6740d0078132f64edd417a056051020181980380037b412060003807043f9ff20a028000010222e004c0007e71274dc18387027700900000ae85d01e2024a204500701c00000805742e800300e0180f5ea9e2024a2045007,
  0x2f64edd40142f40b9a2a040e4214658cc4c60100000301c0141900c700e08013a1740018023ae0cced4f128800e22809017068fd4bd80a01e00000803018e01c100200a018023ae794c30333b501cf55cb83e688e6045012,
  0x770e70ef06b1480151486800c0580bbf600a0000180445209c708d50e8f48f3b8e720018000010a01202b86115c01400001006eb9dabca0ccc300200600a030013a2700e08070323ca03c90b9707cd11cc08a024ce81a013,
  0x60cb1403000006010009e2510015d0ba000e2280b017034fd40438e71e14595b91658b0d9686b1487c0210607661d07e01035423c0280000a014000010060144501602e069fb00809a0140000100800cf12880a00f827007,
  0x3c4a200280c1140580b81a7ea771c738f04008595b91658cb4358a43d201400001006014f128809c01dd03a101809c148177ec03000001008789440073bc29035ba07420f8283b809c014031e9094e4c52b867100300034b,
  0x3b0e1dc2bb43e01bd8434a3bc0d5863ab2dc671f034f47004c0000101a0d417b8f802ebdc881200000401bd53b0e1dc2bb43961bc1a80f000004020050a00f9ea8510187c02406032a0380000107c7791980701800001804,
  0x2401407b97730d1009a3f028c20ef30c2dace8140373900617d819288549fe813000ded6801900000c470810f66b40c00000800c0286b148298f08420e81cd169b2722e3c0a00000200c0200e11401407b97730d102684c,
  0x4c22bc0800067089409800696b7c080000060040200f01c228198263b8e85d000d05e021c738f656e45962c365a1acf80a40c0ecc210fc0201d0479aa0100000e0200100200000101c2280280f0260f4078000080040708a,
  0xa021cc3977aa84d198683e03f0300080000100780e11409802808028c980823f026784f30730e4108040001122503e9af02600000804610c319334a742e804504d098ed0ce3e1588eac48b4f02004d1c12a10c22458a5b,
  0xe01a9d704e054000010081382800507c75807a1301819c358087700542503614a7a5c439370c040000010080f802a1301819c0411500c03c000030100940f0323b80380000100a0202883d7aa0200000401e03845033,
  0x2a0019c227020000020910e67980780001c0244500800a0801a96a0180000200100603c1f005426030340670d6138280083ac041d1b4502a72cf4857032184109733440240480009e144270610ae689c739075e71412819,
  0x180518434a3bcc998616d2dc5ac1402e02ad11d5be003203c08042030258ef8100000104880f3c203c0000109a131da19c470d3c0c8000020100600e012051930053bc5ac0402e2da22814213506134078100840604b1df,
  0xa84c2785101c024450080182b5dc1f80500dc2500f50a119ce3a82dc044b581305c798b98720427a40600000800c07009010014083a3730e5d09a330ce1a0f804200cfc8398290c079407a8e0200000200e01222804005,
  0x8030d400e000025c100c000015c0009000021c1808000015c08080000040180400a020070091140402883d426031d1a330d619c343450220a4109dc2e60e1c200f3ccf502308000a000eb9e9072044000010060100803d,
  0xe6e74231bd10201c00005018024010100220042803e09c01ccfba0098145d0909562e1dda38500e000070080d204400005744040000050040080000801c1a80480001c0218c0080000240409c0100000480c12602400008,
  0x4c0cc1a00f8060340500300004445011000040048110081080980001c0041f0110000380083d020000038052420380000501c00c00804012008080113c4a200388a02c05c0d3f571e029c8c035860d03d3f63686b1cf04d,
  0x586e35c8b8f01a0000301106a02c000060220bc0480000a04c0380f00c00001005052014000100120100300500000c01002000028038050220080981201e5b81400b2de0080000a7300280000e72e0280000702600c08805,
  0x700204c42001000008020080060300280135c004000060040b4010000120280380b02601006807000a343b874]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.refute 11 11 2047 63 1307 79 0x3c0000d52a0000054a80000b52a00002d4a80000000a000005ca800065d2a1de4937940000172a000029ca80000172a000005ca80000172a000005ca800001f2bffb4000010000080b0267f000000000000d7e000000009100ffe0002000000082b060080100ffbfdfff017c0580000bff5112a04a00000023410024e000000001090001001000100000000000381ee0e3ad028000820400000000002000010040021720448fff57fdae701e8fe66964256972cdff7fffbf701e2ffe94cc010007cedffff6dbf6efa000000bfffffff000000ff7fffff000000000000082086104000000008080000bf9fcfefef8e000000102000010000af9fcbefdfde00000000000000100163e06b6730019b323e0626710210b700000000002000f4dd9ffe2cf774c25fb79c9f01f4ffffffdfff9dffffffffffff0000ffffffffff0000200d33830e9434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
