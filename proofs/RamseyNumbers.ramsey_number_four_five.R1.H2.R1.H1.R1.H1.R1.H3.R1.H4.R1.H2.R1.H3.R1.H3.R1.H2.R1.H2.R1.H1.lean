import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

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
  0x48793003363b3920038de3d1be4400e378fd691bd6800e381404c019c3900038fe34140500004c01bd33700336dfc0100400cd78dcdf360038fdff35cdb350038fdff35cd400e377fdfc00e3f8d04c13,
  0xc181404c01e38020133acf33e5473f00800cdb8dc1b39c1800cdb8dcd738c1800c140104c14e3b06c1e700a705003050ab07c1800c178de3f06c1400cdb7fc170500392e4e6de5000004139b66d0038d,
  0x16c1505d9a010000bc300a5c00a4000b02a0a8000a8316e02a0000104c14e3857caaf7a1c2a0b031169b815c0001057003050538ecab2bcb404cbf3016331bdc2c15800e381404c0115857a1c040037f,
  0x1216ca80001219c1c0016f1c17000c16fd16c00012ef1680016358164001638de3f5616000cdb7fd545800004bf0570030501359158000085601004000010538ee3c130132a15c5c0aa700c0299d859,
  0x37fe3780cd400c172ed372e0032ee378fd332e00336dff4bcb8000132ecb4000132ccb00016004e3f8dc151bc66fcd6b59d61bb7042ecac00c15b76dc00c6457e402c1544bc1eb8ca89923df1ae000,
  0xcb72ecbef0cc331cc400cb32ecd72dce339cbf4bcc05bcc74fac0e7cb800dfce739c00c16b0ac000c1730cc000e378fe111bd2c00c172fcbc0001383ce4000134ece000c1735e0b3500336e3f35e0735,
  0x62000e3c1305c150ac2e0c184e0800e3c17e0400e3c15e0000e381400a8bd5c00c15b9d5800e381404c010c42f9c355003056e34f0034dd3800cc72ed334d00306ceb4c00338cbb2e00058d5f380032c,
  0x155c41b9c30bb95a4b80e5aa19c818a8400e34180600004c019ca72003360179600002a4a9200002bdb9500355d3f90d58871bf57e0381e0988e0c23131a271074e1000051a268800c15c1e0c0004d88,
  0xb8186479a63b42d0341e6c0004d8e63800e673fe6800e380104c14547990001809272e5c0ae6000e380104c1455b970038e008145538400306cef3b0033601806000025e178000025e97a00390e104b,
  0xd3b901474fcdc7b12d787100603c40e6e6761ab006719c6b9cc6c5ce7793cab9b0038d4839d0038e05155e7000e341906400e44e7ac2b000013619860000104e6799c00e405115780d333be5784e633d,
  0x3056fba500390e5783e03811326761b990679e6279fe8806c671ac6c5ce4f98e7199e8c6ecaba4003363afa300391e83a17708ce8800c15dc77000c15d4e8400e3d1ee800000968e7c00dfc03e7800,
  0xe6c00cdc6121885cc7a40bb70003057036f0038fdc34e0037fdbea10000159d67003900df4ecdc851474f1ec86a84401544b5eb9b1b9b70f795e9380e044999d86e6599e9408e7818e60809a9a708a6a,
  0x121bea40001372dc800e405512f19c6b73c6c5ce9ba77c5f32cfa80000487ba70038dcd9223b6fae9800e5791e92b5ad400c16b5ad400e3d1fe9000dc199e6f9b003370f8390ed860659c184851b3a5,
  0x1b9b7cac3d9ab9559f806dc00e5b901544b59ea161b4e9c818cdc8521b4dd543ddbf951ef81e6eb5c671ac6c5ce4fa3ea32a1a86e6916700014691a400319c6b1b173901544bd57a8dcb71e9ba9ea000,
  0x12f9414455cddf17cc932cc5a21967e9db700080e4051cdc8521b1915c2c6dc6ad5e6ae0381e0a676136f025671ed7a59c0004d8461000e38025fe6a00319c6b1b1739012f9415c2ccdc852182a1eeb8,
  0x88218776f7a81104029decea80001215ea000c15bd6f400e381404c0121088a1c88001b7ae272e6c00cd8edae000e35226dc00e471915f5a15859e40556dfa6255671696700391c6457d685616790,
  0xebc0059faa9cbae0038d4f7aa0033641d670038de3d394e400e40511544bcdf5ae479415b1915c5959f9b7c5f324c8f2cfaaeaface9cde3687a1f656947ad3608f000048ffad0000485fac00004bb7ab,
  0xdfce9ec80000559564003a391474e74726747000e3d1c47000c15d347400e380104c14e3f7f3a11d544e80038dcdb48d2000e3736d2749003901544bce05b4e7ae7d7afec26dec400cd906ec000e353c,
  0xdfcbfd10bf0038fdff432fc0016f90157ae4e42c1444bcdd1c0f6b51d885567b0840bf2efb3ed0d11ee0d0abb5100bb0036f6f464ed4000123ded0000123aecc004703de405112d59e7ce7ecba156400,
  0xd1f76d2000d1f8de3f75d1c00cdb7fdd347003439c99601c19d13460038e0528dd1000cd80701c0004d9665800564186b743000146b5ad0038d069590005b4e74ad27482ed59d1cbb000bfd19590038f,
  0xa2fb900004877b800004863b700305765d900337223742a375ed80023fb1e402c12ca625de1dd4001ec87eb34a29374000048734a00338cd739d2c5b4e6c359faabeac300004b0ec30030501378d2400,
  0x1445512c44e0bb9ee89cea0761d357748872700023fb12ef48d2779c671ac6f1ec83900b05512fbbdd7ab378da3865580a1039b219949c27000e405512df1e9ca6eec0022077733ba000020538e22c89,
  0xe0b4847357d277917fb67649cb66ec003192b0e1284a075a1033ed900004bae1000004bb1d600305758e100305b64ac0008fec4bbcdc61273a8e54762700023fb12ef3717461edcadee0aa2b31916b90,
  0x852d90008fec4bbcdc5d187901544bd185f1446274b48d242c0f444e091cde6ec727b67649cb65c9001cc7246f7240014ec30c382cdf9023c7612cbbd5c5f74887bb2ec000440f737e408f1dbb12ec2c,
  0x17461e405512f4617c51189d221c887242cc649c2e6dc344d330bbdefa023789c0000490bbe00004907bd00305b72dc00004ba3bc003a2ecbabeec0000a73eac00e85dc232ecdd40026896b66ec00004,
  0x668f0855399c08220289cb965e87668c6bedba8b67bf2c7b60000484fbf0038e0515354c007248fec4bbcdc5d187901544bd185f1446274b48d242ce5476dd7bbc67b6b67bc273792700023fb12ef37,
  0xadda47cea9d8ea0038fe370546ce874c2d0b9d4768e90b400e3f7f3a51e47cea9cce900381e679ee00e7e8a68f000027381e679ee404b145c9e7c0623fb12ef371845d1574617c6274887033800b186,
  0x61019e7b9f0180ca3efb0a0210e67254f9602808e73975eb981d991dd5a31006bedbc03a42d2aafe4794550d1fb73ad2e88f00305b5d1f0038d4ed1e0002d0b4000b4ea0b400e3705e3f7f0538e46c2c,
  0xd9dd400004b01d30038fd99c9000146358d00336415430037fd94bb0038e009612e800e381400a762700023c53b0c3014c00cdf9023c4b15451ec4bb0b061177461885f749c92208727380e066761b99,
  0xe444b1579fb0c060b3c061d1d064399d6fe0008f9cf550c2c0b0000e83b23a39123fab3a780f01dd474500e98961c19b0000c15dd77400ce34d9cc0023f55144470f338270ba16f812ed3950d8d725d3,
  0x33c10000104d4f53c00004135394e000370d3b1ed800e380259bb100391271dce936600053e45d4156c30b2fe773a1232fe00055b0c2c14f91753a2ec8e9b02fe2bf65bf800c15dad940014fabe00e8,
  0x3a391f011d0e83961d89067c2002fe14f91753663a48e2abc17b6c3123c1002fe14f91753662bcaaf07c1002c023ba0ecb9123c300b3ab3a5ede03817743f12399ed85002e7506559be991028235394f,
  0x11c4e0f2c39cdb20db15270bac5381c458dc48510038fc4b120037fc471100004c5715000046c9b20003a0e79f01bc406559663c50038e05278f1000bf853e45d4d9ba027273b03c0f08af0b7c300380,
  0x2205114400f0efe14c9ce0791753663a7a0ec8350d3c577451c50402e98de5818be851000e8e44e16c92cbe58f3e81857407e5b9cc50000518b6c800144e8e441956598ab8413858c4b0510008fd5451,
  0x63e2500305ac6b10038e052f7c5400e45d41448ce90e927395ee7a112c2c1a3388845b2a539bf9d9101f4ebfb09ba6e000029ba6e00336e341400b8e4153b552fe0039114dd4bfb66ecba03a7c1bd765,
  0xe45d4771f52bec0774347d400e45d4773b2e83abf08358944b0b39fce05b4e7b07d567eaa747d400e45d4773b2e83abf083477435bd488e048e144e823f15f146222eb11ae252b5ed0fce16cb144b159,
  0x9b9dcecba023af5eac88e05f5e67652bcaab01dd0dc33ed850c55ed02fc41886a22c48566b588a741d80a895d40030604c01cea7c894006f625772280d0a1ade221ae22003056f2b700305ade250026e,
  0x75c3713af52222722a228a26ef132c0030575dd700305acec400391230a9886c0000046cdb30013988a289bafb9f000cd9089b800e353e8a000012c488800cb32dce32fcc34dccb337d4001479123dd4,
  0xc548bb02c4885b300338e445b9f08a3a2b1cd1f5cb222898972a0a689e21292210008a1ba338b07b89c00ce05b4e67375c3713ab42222722a228a26ef122200305ad2b400338e445b4e6733a3b2e80af,
  0x705c0220510008fe44e8145d40f4440c04f387389ceb1cd1f56cc3475e21e92c0ee43d00338e445b9f080228e8ac624884af1be26884007508f0c338e445b13e7c3a03dac46e14480cd1f5110e16cc4b,
  0xa6a2700002a7626000982c0af79224003ac8d3a488800c15ba6e800c671ac6c5c15f55019b35797ae8dd450d0d7d62100305b1df500004ba5d40000603d5e6cc0016004e3f8dc151bc66fcd6b59d6355,
  0x39588a242bcb026381e64f302cfe898370d033c57c47a9598ae9009d2cb022b00014642c00029d18a2b8a7a51b22b00395e0799e7a27220671ab158d26a3ee22890fe0de26a7400e38025e63400002,
  0xcb000e3523b1c007adea2dcb7000850f71915c8f0c395e0799e7861c6b1b17051140430a47b21b558879f0e9ba1b86c5e396e8faccaa2b29bbfb10001ec88e56222c0af8922bed851e0ddc187a4ede2b,
  0x35cd4359d6ef4a938f33994b635800771f2e4b3300004d8f320003dc65d4eb05723c30e5781e679e1445010f55cb42c12e24e7c066cd5e5e9434372f938d4cc000c15fccbc002dec7cb3c4cb400cd8ee,
  0x12c3a6c8e34aa65ae95f12007574d60038e57d5f0037fd82650038fd84e3000851848f0f71915c291ef1ac6c5c21b30eb0a6caac41d0a875030e5781e679e1445010f55e7c066cd5e5eb9650d0d8af2f,
  0xe047b10c50e679e35890e8f9d8d17aae9b3e7d7812c3a1b9b2665a51aba72dd2c2dc00cdb8d0538e3b923556ba002c42143dc645723c30e5781e679e1871ac6c5c1445010c291ec86d5730d9332d88d6,
  0xd8c00368d931205d84000f71915c8f0c3551a067a76ead8000012eaba800c15f7d3400e381404c01a1f340011fc8730000d6176c4000721edbd358000f71915c8f0c355c6b1b184852185ce542914780,
  0x32f60f0dc70fc88767c5890aaeb3c600319baa551acad2da30f140071dc51efc3000a328bc2ee3b91d380a8aa5066a20000428c96857c20003dc645723c30d546819e9dd83bfd84d41df63f04000123c,
  0xf1a46918000f719c6b1bc725c15f55c542cd373423fc371c3f221d9f1fc5752462b46f1afc8918000121af2000350cef17c50031915f55890aaeb3c70003dc671ac6c5c18b1515c2ccd06317b5523cc7,
  0xc542ccc09691b22c92a2c9b2791800c9e5cca329c9c00c543dc64570b04bcd35528ca2f0aa2ee0781dc67d82349ab6144363a88000f719c6b1b17062c54570b31cc7b20cc09612f3418c5ed574df06a2,
  0xe5b270003dc645723c30d5461183a94a399e78f4a8980e7c070644bf12a200001601800000104e85a88000f71915c8f0c35505b814a09c65c4b4a000e3c16058000f719c6b1bc731ec805c15c5e18c62,
  0x2c85aedfb8397602b6d476464101c5f0400010de33e41d8000012eeca400c16d8ca0001043a386a20009a0f6ecc645723c30d54a328aa2ee0741e073ea7274a087e6627e792800315cd34315476bea34,
  0xc6c5c15c8f0c355f045dcd05fea7c3745c6193c100319ca457d54881e7a7890b2ba85a36fc30003dc671ac6c5c15c8f0c355c9c5ff05d171864f0400c9c3dc671ac6c5c17fa9ca45723c30d548821fa7,
  0x35763f18000f71915f551cd00718881e7a7892ead87c5ef6ce33d0000004310c590fc5000730f7a9cd31915c8f0c3551a464e9f95a5dd189079f2135402884000004c01a228800002a5e970003dc671a,
  0xc671ac6f1cc7b20cc09a25a46bb05c15c8f0c355ca25c0ebc118460cd3a9403c61a464e9f95a5dd173b8140487123995e80ce5a88be828970000f719ca457d548f711c60fc88767a7f1cb38c46bbab61,
  0xe9cb216bb7ee0e5328adb51d9107c1002460f719c6b1bc731ec833026ba91712825aa2ca457d55c6223a7890b2ca250938dbca0000f719c6b1bc731ec83309185c4a096a889abb3c1187c6403280003d,
  0x19065e5697e9f814049b2cb9989b9e43043f06d42b1eb1854b15500be97ae59000003dea71915c8f0c355f07c371e27193c10008fc9fc11d864717c60fc3a387c10003dea719ca45723c30d562722087,
  0x200f53d780365c001afbec0601d807ac00065594a1af000136bd28002460f719c6b1bc731ec805ccc2ec4005f18334c9c5d400000f719c6b1bc731ec83309185c4a096a8a5c26b29bb05723c30ea728,
  0xca0000f71915c2c23c3027381e679ed540601c0be7fb1a5c410e8351d9b2be92a4dad9b5000e5781e679e89c88edb83899cfce02cc5790ec46217c3f11a5c01f965797803e9700381e679ee02fa57428,
  0x4002cc545f404616bfc40180760100001000f71915c2c23c3027381e679ec571ac6c5c17e46d55eb176d4a7328bec874dfb8edca22a4b82b6a2ea3a9e9fc1e7c764062640400140437abc10008821a9c,
  0xc6f1c15c8f0c2dcd55dcc7b20cd1af407c412c550b1d2cc08821e46e7a75e7c0ca213375b4a390d38909790e4ed86d40000490e4300399e68166274ccef3d9180001807601010003dc671ac6c5c15e46,
  0xe780be7d82eda97ec441221dd1d83564a91a81413e8aca4400b503dc671ac6c5c186fb01c064031c15c8f0c2dcc7b20d573091b9ee7d8212c412231527192504ac25f74f0c0005192648004003dc671a,
  0x1239f180001240900000f71915c2c23c3027381e679ee015906755a5d4e01f9602b282eb97ed84809eaef0c0006559a1a97002d40f719c6b1b1706117500c705723c30b7355bec0601fc30b09ce0799,
  0x3cb28ea7a72cbc90003dc645723c30d5406a732821fbe390d335e43903c6cbd161d84389bc90003dc645723c30d542cc549ce054ce67b4e7bc301a9cca087ef8e434cd790e40f1b2f4587610e26f0c00,
  0x17c60c57341545dd0efa01f965ee910038e5ed7b001000f719c6b1bc705723c30b731ec805cb505d1869106559f0f30f244b156aaa44000643dc645723c30d571527380e054ce645aed39ef269753807,
  0xc7b20cc05512f3417863d0d0023c30b73557717bd101966016e679eca3c7716d42b3c334dd4d8cadd865540000578ac437c30015a578efb50000f71915c8f0c04010dc573c68714000f719c6b1b17291,
  0x189001431cc7b204aadc7754125ca671721ea72a3325b2b9c5003057e5c50003dc671ac6c5c15c8f0c355a445e18c62d0f1512c550b10001807e7e6fe781991900002910f719c6b1b17062c54570b31c,
  0x1403dc671ac6f1c170570c35512c410eb152706217f816c9c5a89d92b0a12754195691364d097640f1cd8714000123bf1c00c1600a4400c15ff9540012c3dc645723c30273811043a6cb15c6b1b1705f,
  0x293cc00391b67a8257cb00051abc4df2800e5780d6b9197456c645aabfb716490e8f9d8d3c9b28e5533296706aabc00c16cab2800cdb8d0538e4213e557c900004abeaf00336e34ee48efb974004008f,
  0xdd3cc21fcf001c5d68560f71915c590e8416eb556f46badc4b23c30273816cbcb4b08808f99e7bccf372c974b0a3c4a143c8ab8f9f395df30000615901f96e73ce003b8edca4f34000f5c5f2ec7ee3b7,
  0xf408b1ab806cbcd08ec7687cf003810f71915c8f0c09c12f550599707c19e57b91a1a1cff4cf400005b81ead97e781907f3f6873bcf73f0003dc6457d5441b11c5d68561644bc548f0c3ca1d9bdf2c88,
  0xa634317e98000e434fc6f5000e3d3a4e8000f71915c8f0c392f2ec7e8fb87b0a9f4c0022c81f4ba9f4800243d1cabd200336e3413004ed488ec48557f44000f71915f55b10b723c3012c3af3dc5c549c,
  0x23c500f719c6b1b170570c35501807a6399e780be7c4b10715273b11885f12a9b4055d222a0970763db743e8f60039e0f71915c8f0c35501b9fa8ba83d8f6000070183dc645723c30e049c12c55f42fa,
  0xcc0551810023c500c35563e98772a2269497cfc2f56912c8cd16a98003057ebd500305b7bc200305b6ea20003dc671ac6c5c17f1515c2cc731ec83301810023c500c134775d7f08a11d474d2a9800100,
  0x1a43fb36000001400b8e00413c16765981a44cd9a25ff52c1a00002e3c0104f8d0538ec16f49d96605d135468902c1a52e788005006800c15d8f5c00c16daf58000f719c6b1b1705fc54570b31cc7b20,
  0x450103dd76450000538e01305c671ac6f1cc7b20aceffbf2001863d36cdabba598f0621def784c2c25f21b5fd800014e380104c04c1719c6b1bc72fca1ef41882f0c2ee768c50682c7ded7364968f1d8,
  0x3172183c9a258c293d79003050538e013d82ba1a76f19c6b1bc731ec82b3bfefc1863d36cda8f0841de13452395e6f717e3b864cf29a5745000c14310b055730447689ac86d75e40000b8e188895fd79,
  0x2589a45255d34c530a4f450000f719c6b1b170603d85f5ef96d0f15156faf4344065c515f55662984003923c30d942cc731ec833025bd7103d6cd050364d4751145e57f45000012cd8f0665fc00c64c4,
  0xf08968ed499ec0f57577100761d5cf18000e39775dc000f71915c8f0c3559574d318c293e3b0003dc671ac6c5c180f617d7be5b43c5455bebd0d101971457d5598a61000e42cc731ec833023c30f5b65,
  0x23c30739c41a064b663b000af2abac7f8000136b7f400c15fe66000c15fd450007150023c500f719c6b1bc731ec805c15c30d545f18315cd3433d8550b17bd1330e5819be9989bfd0e679e45098265dd,
  0xc70ac384f48410c343d538400e3f69acc00dff68a6000181c54008f1403dc671ac6f1cc7b2015f55cc09626898f08d98ec3f764ac275fe340c395c88b46ce19c4874a6f000391244a7a2570003dc6457,
  0xa62b3b35ce2eace3efd59bc00edfacca8b2f540004c852287169ace0008f0fecdb012ab34007143dc645723c30d549ce0799e7b9fc571ac6c5c17c62400500fc48764e174839223d77facd00319c6b1b,
  0xd5397b4acc00f190e3417690e6fa60002226f00381e679ee0319c6b1bc7057f1e40354d8f5914b4598db14b395fddaa6f2207f19a27bd6d3ef9441c19951000e0719c6b1bc70577f9dca8a6f0b3b1,
  0xe679eb47c690141a639f12c410e9b2a6000e0b554eb81e679e52ce569bbe1c06f89ed100013699a60033816456d690023c500f782d553ae0799e785d185c5180f6e7d44a60e5acfb316bd6340b0f0acd,
  0x4eb81e679ef52cdcd05fa624752ece69b6c89c6c21e95eb513a600000a95a540004c01a276c003344ebd4e0b55e0799e7b80f1a40308d1342432206989ed391c7091c0004d9ab4c004053af5382d5781,
  0xe4ac7e8d59a4222751ee09d434349be5ddf440357edfb003057edfb0003dc645723c3027381e640ca2006d571ac6c851da8f566fa120baf4c5cc710012850a629195514366980003dce348d2779e0b55,
  0x9ac50e0eae17c22aaa980038e0526b9ac000f71915c8f0c09ce07990328801b9ed569889c881edfbbe959f128f14061e0dfb0003dc6457d548f0c09ce0799e7a27220061229273dce10c50183c4579b3,
  0xea3b82a4a47b3b7100d6a60000f71915c8f0c09ce07990338053e8801b9ed55fbe5bce028bae5c40123baa6085a3c27aba8e141b37ec000f71915c8f0c0ba10048d57ba27381e679ec56271ed7a021b3,
  0xa3800e042368e2b0003dc645723c3027381e640ca2006e7b15d571ac6dfb1885ce4a9889c512207b10c50abfc46cc805ea8ee5ba309dd48af97ba9107ec000f719c6b1b1728815c8f0c35521476a3ec7,
  0x9adb23e039caba92acb9d95fb0005c1805f17734180000f71915c8f0c09ce0799e7bcfd579fe0315b10b7d6b9215859f4bcd7eec79742808c506c8510e476addbd1ac88dd22b25cb01a9f0670a3e7629,
  0xc9b2428000004130538ec1670b69f6b60c4308a07ea5e130b57bca00005bce382f5acdd94a92e3a4ca6d935476802000030576ecd0003dc671ac6c5cc54621810015c8f0c09ce0799e7b55e7fcd7ec23,
  0x2100000413010020538ebd0618e63a18a8b38068821c7150c700004c14c831e3a7dcc4c84c225e5e2d400004130538e0130576b19bf0309c0310b82bc6b1bc72da76215ba04476ca031edb7dca1c8722,
  0xb78f1bc06619e3c850791929a31c00c1402e3814dff8f769d82592ac86d70b16664368da4b50000104c14e3b05011dac66fc0c2700c6f4187820b82bc6b1bc72da280b57d8c43172125e5ebb48431cc2,
  0xbf0300bf1ac6f1ec803f10d625e6d77dc9a258d9b78f1ceaf019c64850e00038f050130077fe3b0501002c66fc0c1da0bedadbb6ddaf6ac6b1bc7b20054172d5510fc4300d615882c5e6d77dc9a258d9,
  0x289db96c415a0f4bae1b33cdc4da0ea24e417639738760140000814e3b05769d82d4969db210b2d72d400010020538ec1719bf03076adac6b1bc7b2031ef69d82c381d825b21b5cc700002c170601319,
  0x850db3907390a411fc0500305d1c14e3804c66fcddb78de6f718aee8501a1d877175cf38000d1c58cdb8f0538ec14020041301005c66fcd6359d69daddb78de6dab5c2cbde765985f188170415142e5a,
  0xe3b05bf6f718a70c66fc31cd5442ee584b82683f96dfc338c70035531c0016347c1404c66fcddb78de758d675ab6b6edb76bdab1ac6f1ec802f0c1da31cb50fc435e405268963802c7dcd983d7f1eaee,
  0xe7976c671ac6c5c1745f60805212d9ea4f82ac002c4abedc8400319c6b1bc731ec805ce0799803d6211c542eec0140500365e785bce355e7f30c865a0b0f428bb1aee5b014d731c050000104c1401002,
  0x380f40038e05282380000f71915c8f0c31ac6f1cc7900c8050cc09625ddd31c00f3c3dc6457d56c42dc8f0c31ac6f1527381e679ea385c40060189fb21e2774848128baec7962acb100076e079902c85,
  0x15f55eddd4b1f2c58487758d835cce829660000104c14e3a87a348558400d68560f71915c59d55bd2208f14030145f27f9f00e5ba1c06bf37c8ba895290a1750d5b8e56320c9ef90b00088eb374e8f9d,
  0x42c002dc3dc645723c30d56c42c42c154c7d68561650babe5d1dbb76f4a4598b1000b10f71915c2c31f5a15859157cfd56c42dc8f0c050144766f4f42990b2a56642c0059ba3e74e0ae887ee16600319,
  0xcb095584f424bd27b0a9758d835cce9599092cbe3d000c16c9640002c440598b70f7b7b1f1915c8f0c0431472c58495750413d0a625dec2c0a32a48775bc83606bca6291a8f4003a3e76f2598000130f,
  0x6adaa2062905b92e6582e79fb000041f48186e29000146adab001a968c1683800e3f0c82800dff0b820007616fe79fb001755d80776000d68560f71915c5923c302c44314476104402df5559bb7752c7,
  0x585ec8a4a9259d677c2c270bae052ae65536ab9e0379fa614a52190847b08e8000f71915c8f0c04314441101fb01f96ae1625839203e295de390000258160000025896200391224707ee0882a0e565b7,
  0x270601045d73900d55d212bb12acb1000b11044023c430f7102df1915c301447642f0e3d07b8e63ae8f9d292baee0f40003dc645723c308ebb8294a97b23a0035a1583dc64571648f0c355b1f2c24895,
  0x7f45723c30d95c5c7b20170b92cabbea467da8622d7151002c711fd0010023c500f719c6b1bc70570c05aee0c8368db21c6fa464ad13b95323a000f431c3dc64570b08f0c0b1100bae5b15c6b1b17062,
  0x3f15de7cf7384f6001ca1bc6bc1fc8284ad75fb72ca4a00039129cb1bc6bc1fc8284ad75fb72ca3a000f60f719c6b1bc705c15c8f0c3d6d963a2e5fde9f4a18bb9d11377f4000f719c6b1bc73d6dbb6d,
  0x18b1531c002dc3dc645723c30d571ac6cf41706031c5d0b315188b1220f6dd087770a6f37a92e4b1000f60f5fe3d800714f64008f1403dc671ac6c5c15c30d57d52b5fd0e44a8ea4a18bd00fd7be6796,
  0x714c73d1d11dba83f31518ad9748b9128a0210c70003dc645723c30d55d10b055719d21a0fc0003dc671ac6c60220f63d0000f719c6b1b1705d714602c4b715c8f0c355765dc101ce1dba82e63bb642c,
  0x2dc3dc645723c30146af141d1000c7d68560f71915c592c4b723c30d576f1d9bdf2fbcea040107d01a32c24b990ab9e2eb9f5dba34390db90f4000b12dc3dc645723c30d571ac6c5cc731e4006017720,
  0x2c4c7d6856164f42207b74476ef3a8b1f2c24895f2c68587d2f41fde649ce785512fab7cf9f7f80cefe981ac254cda5d29342c400e035a15b1915c596727e6879d08dd454cce47909911fd000f41ecc7,
  0x2203d8bb4a25cf4003d0e679e2c7341a8872203dc645723c30d57bcea2c7cb092255fd273ab1544b7cf9f7f80cefe881ac254cda5d293431c000f71915c8f0c355e780ce7cb70003dc645723c30d54b7,
  0x3d0a924bd0c645723c30d552b695f212c410e9b23d00031cb1cd0870f7cd24c6a3d0a4223ac25f197532cb1fd0e679e15c8f0c3554cca1eae2ae01fd1ad9cecda5514daef5a5000048e1a5000b1cd087,
  0x2df9905b81ead03271e20b10300011cd08722103409718d46b40c00e47a76deb8db0f4000b1cd0870f71915c8f0c355f406ae679e31fcdb1f2c3d28f6840ce039f2704b31c0031cb1cd0870f7cd24c6a,
  0x298a825cb02572940e88695d10a36c6986b5faea44cc7000015f97e001a5e679e0f71915c8f0c355273ab0b02578aba4cfa3759d4361d10003dc645723c30d5416e041f65da5000b10f71915c8f0c355,
  0x58818094489d1030035a1583dc6457164b1cd08f0c35531dbd1004159bb7752c724895f49ec40fd01ab990ab9e2dc9cbd688e0025670c700319f2f292a4d875903000b1cd03dc648821cc7f2cf4f37cc,
  0x538e1f48ba0a3a000580138fe370546f19bbefcd6b59d635548899c86ce70088704490d2e18a800cdb8d0538e4ed054213e555550031dc7dfd00095278b095dd100305b21660003dc645723c30d56ba,
  0xc953b00058cdb8de3f050111bc671ac6dfdbf35ad6758d54bc4153bbf955ae817e0aef8aaee229c0221c1124348ea0b8fe41350c4815050000104c0422319bf355338d782ee710caf2aaf485c7b82c00,
  0x4151bc66e9c6b1b7f6fcd549224c9548c9e2c2514ee52554d04f1062f6ee8e07d1ca3fa1e853246a20a6298e25870b637cf0b99561283549424625250038dcd813005074f13d4195755400c865fc8f26,
  0xe380446f19947d1bbae91f491bf3559e02c7909894a1c2949f93cc3814cb38a628140016004e3f8dc151bc66fc0b35ad6758d56e680c55131c2814000538e20883a35560038fe37360101404c01e3920,
  0x4fa3e94491f46ee1f63f55a052bc9d94a1c2964f30e57bee782286e0b32b1320332ce29892500058e3f8dc140446f19947d1bbae91f6fcd6b59d6355814391244a6eee61b8cb876e327e050038fe3414,
  0x46f19420ee94d080038fe351b82f190e44a8ecb094cdb368c8826090038fe351bc665236a532549e7a23b00004c66fcd54490d3618925282c00e3f36e34040538e4810546f19ba6fcd552594d082f8c1,
  0x7a8cf30e02109c00030501319bf35570088704490d1e4b9c98366ed910000138dc648ab3aee4f63b0038fe350546f19481258250882d234fa534940001014e3b19bf3559e02cd862494a0b0038fe3736,
  0x93cc380ccb38a627a800e3f8d46f1948d3e94d3e00058e341400b8ee3f050110546f19c6b1b7f6fcd6b59d6355552ba05f82f2653bbe2a2aa3b70244221c112434792e7262ed878df8ea3f870a4943c1,
  0xb224949ea94c9224c9527a51554d04f1062f6ee8e07d1ca3fa1e853246a20a6298db9870df154b6b989e0038fe340446f1994afc0b13e422e9d54be3063e945561b891f461e1f48a8fe1ccac9f2944c,
  0x1638fe3736c140446f19bf35ad675841525700eb4213e2783912609746532f8c18fa5155bd16ec6d1ba3f8760527caf95c9e00058e3f8dcd814e3813007050113e4211bc66e9bf35ad6758d560bbee78,
  0x27c0001305c66531d4838563829a51340ca7e90500305378ca7e8bd0038fe340446f1994ee9bf355948de8fa51f45e82749f2d88820ebc8747d2d8001638fe37050111bc66fcd6b59d61bb8706d2d800,
  0x260af8bc68af1223b6fa33000013056ec6d8fdc2338d77f1ff110b600058e3f8dc14047444a124392791bc66fcd6b59d6355826532d8af2f63e94505f44a66ede91b46e8fdc2874441044027e0db88cc,
  0xbbcbd2d89d00004c14cd396c61b63f338d78e1fc84875105c22d800c146e20dbb20c001638fe37050111bc66fcd6b59d6355914b622083b261835e3f3307de99e8af09d274000138fe373646f19bf355,
  0xbf35ad6758d549d8f8bdbbcb622086b26f435c298fe5822878e9a1486ca527400c140104c04c663e2f6efbf2cc6ecd01c638941c10c2f41ca17858a62d80016305e3f8d0111bc66fcd6b59d635527483,
  0xaa1d9c26c2903f7a49f000010538e04c8522871a1d9a72c69278001638fe3404c15d1128490e49e46f19bf35ad6758d549f274d4b2488b31bb368c4bbdf71c42b7049d00058e3f8dc140104c0446f19,
  0xc1402cd91bc66fcd6b59d63550e449129d1274903ad202a95405417e095100c512789f221bb1be1d708a47a4417cd683b00300058c178fcdb8d0100104c14e39203ac9046f19bf35ad6758d56bc1a089,
  0x94c9224ca386e512048286a1e2a6141c8648c46e924c9398cf97e6026cb60030536cc1b209f003b00f71915f55100487d55d4389d0035a15b1915c5950d10ba96600c0300058e378f050130078edfc04,
  0x244923b12194e85368db320829064f9889b34ce28443a1044b7982f00004c66518648226e41908da2f400c1736e341300719324dc33e61980c53925f26e52365ff419074f13d55c9b00004c66ee36cc5,
  0x368c815652795e3298500fe0777c3b24400163050135ad6719bf3586faff0bc952e253868da2047894a1984ca60bc0016305cdb8d04c010135ad6719bf3586faff2d88a22dbf868a22a6131caf40bcbd,
  0x1043a9d9bc054171c86467d8b08c910005800413c1404cdb8d0538ed6b59c66fcd61bebfc2fbde870c42c1d87b215b86f2131a09629ca9246ee36e533b923a342f00004e3736c66fc0b095488ed94efa,
  0x580100104c14e3b05c6651bff5ad66fcd609f554c594c932442b0b8307da707bcc912df826c0001319ba42f2449100058cdb8d01002e3b05e3c130535ad6719bf3586f8ee24923865f0584816fc4b,
  0xe8c039450cec09d7b0a3b88390bd663c0b01125f00c00c64c4316591100016004c16ffd6b59c66fcd62e99461926eee1f5bf1102f245f094c410e8c82f9bc7e475d802f0000104f050c044bd1bc1c844,
  0xbc00f4399e78b1cd08b0f71915c8f0c3552df9fa239200fa8ee0a42a52b7b1f2100484cfab6442800c00f43992dcb131c7acd08b5f86a8940a0243dc645723c30e7b55e7f92a235a158592565d14103,
  0xcd08731c7911288220033d3cb4b399e7ab7e9b032465d74450ba98f5189b0031915f5516bb836cf9eb55d46491000136b844000b1cd03dc645723c30f406a22c0312c410e89c6cb8008c2f00c0004d9f,
  0x27400290a97b09f000b10f7b88d65d7449d00003f2cc7d68560f71915c592c48f0c35512c416f4881e4f4adc9726c48128352ea5d783a326c0012c3dc645723c30273811043a6c823d6856167556f4b1,
  0xca4d88360f33cdeeccb00009d0f71915c03f2f1042f0e31cb1cd0878e4a70009b00fcb31f5a1583dc6457164b1cd08f0c3556f48821c793d2b7298a8274a42a49f7c8482bfa6c0eea354db947b3ef8cf,
  0x2b49f0003dc645723c30d55352e09ceac554cdf3274002c43dc645723c30d57812739512c648973f26c000f71915c8f0c003f2c9b2744029cb02949f00c002744023c4326c030f71915c30ee1d6257d4,
  0x2c39f12392275f24cfab0a0236449d0003dc645723c30d579fe489d7b1f22b4b00003dc645723c3012c3a2738108db229c0000cb10f71915c8f0c35510c401045119225cff99e78b7e7e88e489d7b1f2,
  0xbf6c1a89f0009f274b1a2003d68560f71915c59cd08f0c3552c3992dcf512c3a273800bfb51906a147cae9b031407979c91974b60003dc645723c30d5416e07ab2c0000f71915c8f0c35529da5e679e,
  0xa0a72dcb6e5d7e1ac2abd7b1098391298f2d8002c42f8ba250f71915f55028f0db2351ac7abd59c094b60004129ca70000326f99e78b1cd03dc645723c3027c9da20b72d84b0e848270ba63780e5818,
  0xc9b21c78dbc0300003d68560f71915c592c48f0c35526f99e789fee2c7248932565d14051192258b8b6273ab1544b0a9f32234a3c5342f49b000029dcbd0008f14399e78b10f71915c30d57800bed3,
  0x31cd828dfd4eca300305b30c700305708c500391c6457d54891c2f5059a2207a960b922f800d6b91f2c56c6457c4059d550b6f70e2d80060a37e489f0034c99c9b0035a1583dc6457164b1cd08f0c355,
  0xe679e52ce4b46ce69b6c89c6c21e95eb51331c00e471915c2bd685616755dbc2ce4315c02f51d8856f4330fcba28fa328c002d9d88220af2f19c6b1bca4be27c82317a7104a625cfa7b2f92a54975bb8,
  0x138fe3705004130538e46f19bf35ad6758d5488219b8a1c6916000e471915f55d685616715e408210fa7314a625c41788cc00391c672915f55a6c2c0ac35270a331f6cea81a450a300334e0b554eb81]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x35400dff5b3500028f91c6457d575a15859d3c9fa6f6fed4645d6d98231042f0e828be33055353a7314a625ca813043784cc00391c6457d575a15859d3c82160666accdb1c4aaf4d4003056fccd00058,
  0x8d883000b8269e533000c6457d55e2d7c9a371f2d742e0c18426cd5350a300391c6457d569bbd416d68561649f28f4f3302e0c0546139026cd43575d3735f7925d248837884c27c000135e37000e3f5c,
  0x2eba32d89ce0799e79d88220af2db725494839ed1c0a9ee0cc00391c6457d575a15859d3db7db0902545513083dbc64214b6af7b7129fb334c519883003d125791c6457d575a158590b854af4cc21483,
  0x14ef520cb34d09f3c5e3778a13880000a8c27c00e471915f55a6ef505b5a1585927db7db0830b02be436f1d8856f4cc0fc83001b7db3d1e471915f55d68561674f28c83e40300a7b5190850fccc20c00,
  0xc16c63b0000041355ceb00391c64570c02b26f90d575a15859d3c2ee0853d5c69e9ce2e7b99e68e605854918196c0813144c61f3bcf4e20000156ce600391c6457e0b570af55d68561674f1a43026c2e,
  0xac30cdc9b38876216d93baf5a6c835d4543be5d795333e4f53880004c019c4f500391c64570c3372142e0af55d68561679ee64e6152469770406559305403ad903b0061c29f3b5173b800c16cb3b400,
  0xe471915f55d6856165bd226d9e2903e1c70f390641d085d56fe79060038fe19080037fe1507003ce564891c0bee7b9941416215aa4180000572414000138940c00e4582ea7923b800e4719ca457d5453,
  0x2f0d83b51300083e471915f55bd4e2d68561676fcdf901d8850b2d95d4b626e083be0a2f913ee1e324cbe001333e4f544c003bb91c6457d56f5058e2d68561676f204701e10668975b3a082da0a43000,
  0x6f7b51db6c0bc282f800e4719ca75a158571651324b55dbc2a0b3b5190430fed93145816bb8394ad2a6e516800d6856e471915c59d576fb1f2c24961ea482204c510c50ed7c448092000c5d583748000,
  0x15c59d576fa6d0c2f855273803b8761936c0bc282f800430bee471915f55a6c55c54ee20ba7bd4834d08fd6856165bdb657510cfabe4ee000be3b88338b5a15b91c645716755dbc5ac549ce008231443,
  0xc731e42f20c39cd1509c0b3303bd244333e48400c1b3c43000e7b99e075a15b91c645716418ea906e10ed0454dbe1060009ce471915c2cd54551004bbe99706393e13a37b1dfbb0ee000e2d6856e4719,
  0x16a53c00c145ced1680026d88cef3d49000e7b99e049ce471915f5a158590ab55dbc64ca506059a9b642c04011e5ef80792b91bb81289248923000015952200208828b6e6781e6b19c6857b671bd5710,
  0xc6457164b1cd08f0c35521c8b2076f1e1bd100413f09c2eb81e5ace169b724800e471915f55d68561672938b6f2fb9ee679a05b812702a0b3b5190ee41afadb1a9215215bc7044d23e139d082f849092,
  0xdb0a8000031c4b10f71915c8f0c015228f424b5505b812c09ce785512d05e9b0369597b6688e4ca8465f38c5d62841700004e340100814e3b8f04e8746f19bf0581a42c9d81505d9a0540000f5a1583d,
  0x15c592c48f0c08a1c4153d017e66cef39b72a32925ca62f828a20b71043a6e815003cee783dc645723c30d549ceac2c12cbe78933535d62f800e785512efa5a5590180ca3e88214be00391b67cb6dc85,
  0xcd08f0c355057950a451e008810c5005c801aab70bc342774af2224054002c417ae1b7db01700015d68560f71915c5923c29220b13d030e578100ed9ca4a6ea46e69baa52eca05c0024803d68560f719,
  0xe0799e781700cb10f71915c8f0c3550a0a769b6ce7c6eae392ea49d0009200f5a1583dc6457164b1cd08f0c355228801ab950a451e978022043140340bc9dd2bc8890170009200f5a1583dc6457164b1,
  0xc549c2eb96414872f8761c9ce73c411360c41800e0799e7b5538a271d9050035514c881dce22705512dd23b8006bd01e0b55e0799e7b8089ef5190780bcbe09796e70e200381e6580db00c0a2882f800,
  0xe9b1c4031e143204142c12f3074899269ddd94970e65072cb21af07374004008f140eed5453c549ce0505e6487e7917405af2fb96e70184a2ae51d050010023c501d872899c545b9f45c003b85315448,
  0x2dc4b0eb2d6cb644ab32c0762504e314e6552d5edb0071d400f188f0f453c6857ca71b374751835ae9ab86dc9524094158551236c7b8591d850e0c530003d15f55c6b1bca45323fc6900ee90cde37506,
  0xc001d4031c415190b12503dc645723c302705505fa6c0c2cd6856166ceb4e3b4fc9d05c00c16c527400e0381b4c940001705492d68560f71915c592c48f0c355e54291478122043143993d39e27688,
  0xc671ac6c602c45ccd0626bd014008f140570c35505b812c09c1544b3f1a565c8821e8804784062ae0899154c4003960054002c43dc645723c3000c920547519071894942704b05cb06979e0bf9acef3d,
  0x273ab12cfc2dc8821e881d4251939c8979624b6ce5d7e0746bb4c92000b10f71915c8f0c00902b6ca80281549c2480005c2cd57a2c671ac6f1cc7b75c8133cc1d6bb3d4b7075002c39cc3805c0000c3d,
  0x5e079a5444028245406c001af40640cd382d57812208790cbe340dee5bbee7018b39a64a06cebd47a57ad44bc5366f9d372f0cc6c00015e679e00c3dc671ac6c602c45ccd0626bd014008f140570c355,
  0xa02329f6c54f9fe580fe7162094401219129c0000d0023c500f719c6b1b170b1cd062c70570c3551b114956913649d00338e093ae0799e7b80cd0c717e40405af91ce221c6c2f94ae582fa239c19115,
  0x170b1cd0621831c15c30b72914a8e12b18050bce63cac0009d00d00128a7057990f719c6b1b170b1cd06218057d54b774a8821ca700015e679e00c3dc671ac6c602c45ccd0626bd014008f140570c355,
  0x21c391284b104be6cbce4a18f088030001500d0023c500f719c6b1b170b1cd06215c92e009d0e44a278a712c416c8ac504532c053002d1390b0000a712c412740340039055b212b9923c500f719c6b1b,
  0xe718a0944100003b0f370c355e0799e7a27cd087223803162617d016bcbee5bcee71a64a2ae1ac2254c0854025090440540023c3dc671a15f1bd54302c73400c5c400601885005799e7853e5627274a7,
  0x11b61800000f81e678056428628370dbb6f100b14c00e0799e7b37cd2c3d543089c87054501045fad719c6b1b173a6ca45359faadb015000033b6ca3905300003d5781e679ee01016bcbe9d7c4e582c,
  0x106271404a2206b89a951b2d5b49122740005453cdeb5c671a15f1b1045c1405127400e08369cc9200003e0799e7b37cd05f208813144e1405369b6c1b807e5a9fa70600306b0c39f3344c118ba14c00,
  0x14d016bc922776c2f9800602821c0c9ea27d544705c9e6343b05400ce335ce74b16d39ec09e27800012c12780005492e0799e7b37cd396f39a62748789f5511c172e89d0001514f81e679ecdc9dce355,
  0x45255a44d92b00006399e7848634ac0009c0a3900fc47731bdbd44811b381667915826d6ac02b1dc7753412000e91364aad92b000ce09e2743b29c00c15bb27400f39b71689200003e0799e7b37cd015,
  0xccf65e780ce80afbd5dd1f07b140b10f400006992c4002702ceeddce848c2c00000c151c38169bcecd08160399031016bc289eb37140941a4a7d579e21ef51e17503ea01284f277481b3492b02ce8b79,
  0xe0799e7b8089ef51c2d31a6f91cf334d1dd3d073000731f7a44da29b67a7298730005c16d390f71ac6c3d0005bec1390ec9e0183ead4b0e003df1d43478bce72400646866c3d0003d0ec390fb81e9399,
  0x5781e679ecdf3421c811e070405af251a61a418f3828249805d40c03e7a1404f9e6a0128a7d56f509b972b03d0ef481b073d24050e0482c6a8de544a454701400e83662c400e8b75015fe014001f07d,
  0xd5796e73340f781e679ee002309553bd5500206b02a9e2dc0c31c000057c2dc0000f81e679e1cf55e7c0ca229e08c0f54cac000046d47300381e679ee033422069a282f094480000317c823143d00003,
  0x17340f4bef3815e06cee59016bf9c121a631c441af99e7a8aab12808b800bc6431473d234913cac0ef55731b21282c1b3a2de514956913646c00288e079903396e739ee00442dc24029501100000c73,
  0xa2ce1b00011005405af107c405c410000301415e0799e7b80cdf341404f0f5016bcbee5bcee71a6b3848314732b059d543b15b5a31c2fab0641106ba286c0fcba0b3754d1ddaf9d72884400003cdc50,
  0xe679e017340f44ee7c4c10c5f11015e03c4578195654e69acedb29fa700a1afb672064247912b0be3e41500305ac8be00305ad8ac00319c6b1b173a6977cbca4912440000c4401415e07990180ca229f,
  0x54430dd921040000c07017341ab8022c2f0a0063ac19e079902c620f4c52dc882007a6819c0941500003e0799e0337cd0051104114c3db0c300540702f6ced9590a18a0140000c6c10453b0f370c381,
  0xe0799e7b80cdc411103d3145322019befc41c42c1b091278b7c60410038fc5cb70037fc5891000026046c00013674530000313834334801ae9c1100000c05cd06ae008b0bc230a062d5b37018073ac19,
  0xe78051886a22e250bf560a0231045013c3d3141514c880644422848a299c1e8cd0e44a6303f6342ccd491ce749d2c5b2b3794cd3239e2d01400d1f77244000a6b5c64571100000c05cd06a22c62d5894,
  0x25000d579112048000b00ac2e0c11c1200000f3713c05e549c143341886a22c8a31625d583d220150b3352470ace7491074b14c5b06779680e7e822011000e3f0910400dff080540000f37cd380e0799,
  0xc6f1ec8330bb2dcf50b0278c62dc00f5355903c6308d027a432982c22033e41cd140b000305804a6003057e09e000031133713c052701712319c6b1be5450cd02a1906931481170f424bcbdb0a6ae3a9,
  0x9569136514128e1e5bce02b84aaf97090940029be7918570e1000e4397be3740089444cdc4f0149c05c48c6729900f2d536c600c749cddd4853384c70038fd44e10037fd40dd00004d4cc700003c671a,
  0x37729902433c8de603be45516a789400088c66dc95691268d9e9d142603912aea72c6b388001133713c052701712319c6b1b0b355e5450cd0941674817c56d275ade71ec83302dc78192257183b31cdd,
  0xc71278e5298c4f19981e0eeeb47f1fc000e44a72cee0009e298c33940000ce43189e38c0000c44cdc4f0149c05c48c671ac6c2cd5795143342508821c3d31459d2056d275ade71e2df2019330894e2,
  0xa44d945039128ee2206938625e5bce02b84aaf970907f000032533713c05e54711109c05c48c671ac6c2cd5450cd0e3ca47ff50781903dd585915b5ac7b20cc09a31ce5718ee9bc7f001ddd949839400,
  0x139c6b1bc72b859f291fc00b0c58160009cc170d89c1600000c05cdf341404f2704405c2c12319c6b1b2507fde71cd2458d20c521c92db2b859f29110002533713c05e54711109c05f55143341fe55,
  0x27355cd396e10c7065af208810f44c65c160945fe645c384c700391c6457d575a15859e7af83140c1339f38400f3807cdc300149c0b395d544491afbe7aceeac1631c004e71ac6f1c1ff6cea9b7ca494,
  0x16048253370c09c0b0e3db159d544491b9eeac16c671ac6f95cd05bc7adc17f20405eb603301c40cbb27a1914db4c9e4fce300018565b7c7b20cc09a26527d9585118f2000030145812319c6b1bcdc30,
  0x18ed418c00ce063187370c0430fd62617960636c18c0000f19d69b738456ca54d164ed3c80000c0516048c671ac6f370c09c0b094d5444cd36c566463cb2938f5a2485622087164e13b54d2480000c05,
  0x881322362c0140000c63cd06a22c62d58440149ce542c228600140011005cdf34163550c04827319c68940b31b31f6c2495991b9ea6c8821cf216f1e38c5fc832990d017ad8090330d85163409949e4e,
  0xb08920009ceacbd1489100003be0f59e7b913858eac30228009cf0a18c00e3f7b14c00dff7a1100000f34110631886a22e25d58150142bcd491c2860ce74910480d2c2f3345b2b034de4730f4e722053,
  0x2509933832000039cf380dc34e40cd13c80180340000500f35ce339d2c5b4e6730cbb9bf8ac248991dc730dc34e40cd13c80180a500335ce339d2c5b4e4be250a52a4a433cd39909900004afc9400004,
  0xafb90d35617461189c8d0c549c807e597b0c8001a868d5c3400338cd739d2c5b4e4a5e0799e783222c891f634c454374f13c49a41b46ff1c6cec0320000301735ce339d2c5b4e6730c8ac248341cc77,
  0xdf0dc22b5fdf891173a3977b7244001674815b49d6b7947c9100004df48a0000505b802281f2443213c58e4355bd48827e90be4855641d132fb1b0491f40004d941b0000c8301604f00003014320c382,
  0x1d859d204615b49d6b79c7b20cc2ec3c0ef2807d0000500f55eac4fe402e0ac32bd448c671ac6f961306c12675566fa11891a7c61d585cd77a3e48dc77f5f244000147b12319c6b1b21c6fd5dc32175d,
  0x17113e6f292a400c69d4c6fa3170a5000051ec871bf5769076081a22500000c050544118f8012319c6b1bd544414cd43540de58080587d073abbd43213c2b0b8881ecf507c91a7aa021c6fd5c9d72885,
  0x21476a7f43150492f8a92440000c5917c56f575a3dcfbb66cd4e0be00005d56f51ec88e03ab0ac4f0c848c671ac6f960709106675152fa2a459d2056d275ade71ec833049d26e9c9100003c671ac6ca5,
  0xd575a15859d3f900c029ed4762143f330cc00391c6457d575a158590b02be436f1d8856f4cc0fcc700003d5780037abbd44f220f525091a78910000500f80d57ab13c0d3d6f51ec880c848e589127e90,
  0xa76f26c2e150d41118435453d777c3708ad7f7e795e0b84a14cc46b7ce3320ca4c2540a40004d9538c006df6c33391c6457d569b1549025483bd47621575ea0b6eddfbee1333e6f833c0031f91c6457,
  0x34f50ac3212319c6b1be5859d206115b49a7f5ade4541271ebeb46c80becc07649c9fe9d262840001432a6c54a70611705a0a48300083e471915f55a6ef505b5a158596dc95243d1db0c7d3ccc154cf,
  0x871f1a41f00000f8012319c6b1bd540de584f3d4832209428e9e13c0001403e004fe404c034f50ac3212319c6b1b2207b250a1d58a51735d44fa3e48dcca7acd7ca32cde128c0000c05e004fe404c,
  0x314111a466588c7048120038e5d0c7001032f8be000bee2b8b2f800010be2f800c678ae30be2f800c66e8e20be00399e7b191c07c5d60882a0e68881608f8ea6106dd38ec10e28fc6534a300305b74a3,
  0xe10a31d75a2405ae8c56ca48816513315d410c7bcdc950009ce471915c2ce54bed575a15859e99b7254901576c217b71ecd62d829e1dfbe7bb8e679a059a941d2b4212410c3f048900039e5bc70d5af8,
  0xe5c0b33000017951db435ece0018073ac196ac216874ccef3de6b9e02fabe5c24328000c8a30000500f951d89c12319e5875d6ba32a0567509516543435f525400270170b355e8b1042f0ec6416e5425,
  0xd23491845dd54a30d395121c81db19c6b79c6f1ec8330328cc585770640dbe16d3bfbc426cfd34cb520cf65c3b32800c15f633c000140332b96e5476d0c063ac196adad086f868411d333beaf3d0939a,
  0x1ada433c0013050618d60000306743e58ebe079903380a9023bc3153300833fa2c671ade71bc7b20cc0efef3a843537ed2dc530cf0000361ea313088a78cf0038e0527f330000140318b150b05915b5a,
  0x8d17b1d80601dab3ac1933c0001403e02a408ef0e0799e7b15d0f9633f446adad018770979f5484c03408a78cf0000500f96e02a408ef072381e679ec5743064eb030cf1d87789cd6a780f025529a825,
  0xff19c6b795771b12b1ec83302a9d9f5dfe3280025c96e0799e7b80c645716456d69dd7704ce7c062aad410f3761861066fb2a800c645716456d69dd14049cdf65174aaeb0aa0000301780d0ea408ccf,
  0xd25a4d6b79204b733c00014032702c1ec942543432b562540001403d54a3167481746118856d2743c575a0b0cae0381e679e33c671a26a8d22702f9622344064eb0329fbe0d608e9e73c0f0255299fa2,
  0x38c50060bd68c1b13c0001780ee4881ec87d0da2a401b2540001403e54762702ce5825254e33c83432b560d0001d45a0a4f200005e54762149c0b048c671ac6fb91c0cf1705a0a4e3000051674817456,
  0x4718407f19c681661b1bbd44c2207ba7aa021c6fd5c9d728851d859d204615b49d6b79c7b20cc2ec3c0ef2807d0000500c0de5808110d405780104d514c63d547d2444fe54851d834be0f5ee4702569c,
  0x5834c6ef83d7b91c095a70e3140182f5a3828b6c731edd7204d330776ec254000147005876217962207b21c7c58743a4091dd7a3b1fb7254004b934eb091000030175503796020320c02b0bb82e40f5,
  0xc761ec88dd49d3a3c0238a08c0ad23800c15d52800001476c5719c6b1b1731cc7b20cc2ec2aadcef09d27400cd0851db81f5141689ab1c14cef89d0000500f55037968204827395eaf19c682c21476,
  0x23f900b188d576fe082ed5fb9610810581f6c4d8003900b08f2a8e43189e2a800e402c23cbc3609e2a8c62f00023f900b188b2b820bb57610872041607db02a8000147b2156123b91e8ec7edc8e00005,
  0x62a6e1299830400d5452ce38330000c6539e445b2f000cdcbc2a939eb955300c1ea8d83d0e4318df2a800e402cd548f8120612854e9795dbc7ee04df612030ecdf000041f8798f07e0007b21e4c3d000,
  0x721df57e0799e7b1589cc1186b5e0f1aca44cc6f9f1700ce9b92e8c55caaf81d0c100243e5b57e0715c9f43be838307beed0741bd43901a727947f16866611611a267384c30400c5438e00da53344,
  0xe0799e7a2790c72e58c10a2fa154383184ce7c0636061ad71ac6c5ce4ba37532a50c743b4c100381e03440654c61fbe0946f690d8003150e055d5e2673f831186131bb450c9e663c5318005311ad10c6,
  0xe00d352bd41d87789e4336315c9e340b18837bb4533446291a142263600035d434474dcbd4f42843898de00243ce05915b5ad545f21e4037bb435cd850d11a8af83d8d8001785e916360001df1530357,
  0xd5f820b3551dc7230301e93292e136268b9be855794a0147a3f444c14222789e12cc510007790c72d5f80c54c0304d3528d8ad783c6b290df1b173a6e8c5575188378c00006117738e0b554eb81e679e,
  0xb3558984c61c1962744140612a8bc144550031515781e679e05c2cd573489c881ee438d051f18d230cd0900b3c07d4504c6811a21406d1af61eb451003c6e92ecca4b8282e0e8cce750b300396c5417,
  0xd2061d26afde71ec83303bfc3765d44b8aa00005c544c61c196274412461203a5200000140321c7b1bf8169018c542c223550379602290be88e89855133a224425cccf51427a4dde4f04ef1540001715,
  0xb059d20d615b490675a5877517caaf008d281e14c88d003792dcaa0000500c7b2200825781d540d21c6fc55a40b05522626203a209719c68f5c6c5010caa8845c1d3a3e4b2a2000001755e8b19c6b1b,
  0x2584c966152d0b27bc96003192cca53000001403c67441446144ca51440000c05335d01845fd10b9000bc2ceb5294b80000350ced444d7be255528b30000500ef80a35521476a7e2b140491346be40cd,
  0xe3804c17198f6da36a3c19a70bf0311f82c71ef41dcc836f6edb76bdab1ac6f1ec81da2d496101db2b8ad290a296632b60b42c83b7bc1300014e380104c04c663d36a3cbd07736e70bf02c5ff215e49a,
  0x67a22e41304c00014030a396be87bd57901318706589124b904f91ad7c0e9061283a1d11322b45f8cc31000051ef55144c01841304c000147b22059d205f15b49f575ade4fb04fd6440130000104c14,
  0x16c85bd7b42205131450144008a26ef105100003014cad54a3c542cd58671a0cd9ab6fad4881ef19c6b838d31b1245ca77a3ba9d4440310000500ef80a07bd5796be88d2e061a7c501244de402c61831,
  0x7ac50298da313b3278d13402c9341a068004eb81e007619078cd337b4c2f17c71529ebef998140da2982f0000500c4f1f40825755034881ec80a7813328312f0b31a851480670000500f9029791ad4b1,
  0x770710000500c5dc671ade71b06a00c79143c0f33ef204413b0bc00ce13a0bfd46601a17461acfc62c0c217c9ec542c068000bf38e093ae0780cd05f06871b3ad352c69903c690cd006800cdfd466355,
  0x2578119e27bd4851da9c1c48932868be0bc6f4b30a825e40510fc7a634cd0e44f00005d579e89c8502e9cbd796a6c4a1c4bc0a6b4173a01e0710031bc68780005a0a429003551674815b49d682fe93a0,
  0x264331cc88883a02b68a8a3b34265f920cb13c0001436ce0bc15eb521735ce74b16e7c16017b0f81e939012b65141dd2bf6611dd37d3670edc96347e002730c836b0c360000500c0be784f03408d547d,
  0x47053c647820c881ec9e2529e130a15a66dd58a515019df1439d48a3b548dfb4d110000581f2589e00002560960000500c0b2ef9e13f38cd6732f33915f4b3a0e716d43ec036ad4851d87e22468248ac,
  0x2cc6ad582ce43c41443b1eec4bd43f0958d1100000f8002c7104c88a787100355e78532248b89f152204c898530035502c71220871bf150b04c23a2614c0001403d540de5808110300ac2ee087de40f5,
  0x22868883a0a2819564eb110002201760b152088a00005ce0bc15c36ad485cd739d2c5b9f0e82247005c7eac715ebc3b206f31f40000c0513c0b037960239ed54442579fe0453be0283ac191c4ca0c4bc,
  0x15627bd69b214761c026a704a488509e4288ac5500003d54300ac2ee08f5473191e0832508707b575844f0000500cbbe5b9e02c4f11338cd6730d8bcce457d2ce7ad45b2147650c7d248ac264331cc88,
  0x4888e0000301755e5f960c8300ac2ee0922473191e0832207ba7849a7c61214a927c46070271548000185624241540001b55e5c0de580813c95e00552008989c4f0000500c06e5c0de584f02095e0355,
  0x171a41746d0000500f55e5c0de58080184fbe080257800a03122077ca227bd426238ca1a1bdd582a0cfb19ec3513c00be8f212bb12380000f55a7bb6238ca0c7561a83100003e5efaa402609d8912850,
  0x1a4950000500f551b79f25227bd47622470058240998238c81c55a2130239e46d000052207b21f15132f989827214766af43088eb2500000c05d54320c02b0bb823d51c27b191e094bd5820a4242046d,
  0xbe095e7c312207721af50582409834e00230a0eb065ab1a4826718217ac41eb560cccd9ec3513c0000ef8a784c273800a0310c400017550c8300ac2ee089e6101d070ebbea9006421150881dc866adc7,
  0xe81a0065593ac440000500c5e1cc88ce0bc15c36ad485cd739d2c5b9cc06ec07e1a220e828a0655909d9e9ec3d0e3151b400cd738ce74b16cbc15c36ad47d227b01f85e0000500f97037960235513c6d,
  0x5c57902c4ab1f80001448273190b0781731c174b75ec811f400014881ec875e97b2146d0000500c08e7815e58bb1139713f38cd67318c362f339ed84115f4b39eb516c8550c5e1cc881b48a1a220,
  0xac2ee091ce108a06083be8881ec545e885a7efb030193ac95003551b4860c02b0b8834708a218001e08a228002ff452280001755bd627214762269c0a69b1287d1f82ce8b191e05cc705d2dd7b20486,
  0xa5fd5d279ce74aa29000014035e876d579e1209ceaf842842c130e12f7752449100019564eb28c00014032207b5e885d56f8a7a9f143900b0a1e008d32868d58a2003abe10252840001403d579e0c830,
  0x5eca20339f28efb134c524462244000140a02c440239e218952880c28c881ed7a216fbd579f13693e70183ac3b1d891e0690088a40b3906c83f2440000cc516456d68a43a0e7474a4000035ecc50f748,
  0xf5511008e780b028862549189c85a70a429af80339f28d82135610f48600005286271daf53c829a6cba1f8462980001476d54ca1a1bd0ab902e83f29000014030280b11008e7886257552207b5e885,
  0x23c0023f900b1888af551285425016eada9e78205bf84034104888f0008f6218468c3b08586250001b40601f9f2506d00005d5432e0b8406024bd4881ec871b57a018072147628ceba41ab0889100005,
  0xf3a9c68e2b828b62500ce7c3b1358f12bb10b3a233c8a1706d000033d6791409400005d579e89c7022476216f50a48f60881c54e00b05de885c2288f00003e7b55a6f84e00060339ca71598ac8f9e450,
  0x25819bec546381f6201cbe44d1240124400005630040000e9f48a9e1249400355bd4880ac300ca74a405409c1c23c91003550b9896101623c0001797d579e2446dbd62705824098851d8891c38423c07,
  0xa82933144616748ec456d242cd69890ecb2274aa0f4b4000e839d1d2c800ed84d624b0000051ec8809026a0cad0039e0180c288a60000500f97d579e0c02b0bb82e1018092f52207b5e885244072500c,
  0x3802c3cac46203f2380013442734b50000500f9e89c76216f5e5c240180ca739cbe1592388e0000500c86110088206d24797d579e2207b29b9f28cadeaf802d0b0328c52d00001403e017a1d885d54b0,
  0xbe2f589ca10582409885e039ca7c19292f9588b4b103fe41220b039610a4000e01a48266cb4003b613450618a40000500c86110088206d24797d579e2d2f589c242147629384e008ee7d822d5620f715,
  0x288bfbe5623143d09c59d22fb15b490ef5a3002ce43b10fc353b8b91aebec5131f20a2000051d8852c8aa3000000c071344c10a94ec4462e7024650fb40bf001043e6b92e4000140324797d579e030a6,
  0x21b971b49123807f38a4e7ca2bd62705824098851db84e729c2d7800643bbe58f2d04a177b13342a1982a0000500c082207b5e8a23286831756ed8a20000500c881ec085e88501d7be5cadd57abe0476,
  0xc6b73c6c5ce76b8eddf124c91000025908e000046d0860004e1480013852e404e00005cd738ce74b16cbc15c36ad4859f0e82247005e1fac715e40ba0ec811a45011f9f29c6d0000500c4402208e7b55,
  0x66e7201f965ec82204c50f8000f03c0003c67019565960f000e40189c99601f96067445aafbe600a680876841f08799639530f8390208ea840cd39220f191101620df31ac1c424771dc83c000189cb19,
  0x2b970e9a0220873143a0039012c190798e0ec3a0b06021c8122db10e80061267cbb55d3f371ec40dc199a94180667261807e583a5ef5621c3a00370a95c70646f619c80e8400003ce404b1319c06559,
  0x500f35ce339d2c5b2f0570dab52167c9cca1e9028773a0bd674220381cf90140380000500f382f0570dab521673149621cc47117902183805c661e83a0e800e403c1304b0f8189c807e596a5ef98,
  0xf9e054081102ace3359cc630d8bcce44115f4b39c6d0e838ed873222b4bd7a00a800014030ab382f05739c44e786d18c15104080eb35ce74b16c36ad4859f00b02838be00ce7ca313561684731a438,
  0x5214765dc3c0000589c851d8897603a00355e78320c02b0bb824708a0e0060e975608740e0000140328c881ec871bf5721476d0dad330eb083420892469f40d043a0000520c87d5c851d9770e000,
  0x9d4611438311400eaf801001909d87132a673c3b0fd5e114002243c69c06088eb1100005b81eac40000030240be582a0e355e788821f150b03ce5626e00530f81954c236218a1403e000d66195e10c3e,
  0x5a6fb1505200003e404c0caf8a7c54126fa56553085861b01d1480001403d57960ab9e0e03a2207b21c6f0fb15e5c2c1007c06024ead52e00236204411406e7ca33ac4c62822a983b0f8000171511744,
  0xa78c5a803d0306115297bec600000500c0b1ec884708ac67900cb9613052184a92945c15143443a3e50edeb32a8906e950ec324600000500c322143c14a9ea803d03054a5efb14c00e439e13052030a3,
  0x66d15046ab48faa421074245486c0000500c851ec880b82b0c11c228320fb55e582a0f053148c50f748f5749e8f79c7b20cc0f1afba72b8530000301488e082e0ac300c83ed57960a80b02453d5c60,
  0x2180001403183971ec880b82b0c11c22b90e08320fb960ab9e3508514c0628c6c130c51674815b49d6b79c7b20cc35f37074152fa075886109e14c0000c2b0c1c823f5d354740000328f970ac30d5569,
  0x1d35f37002000025f4020000500c53183971ec880b82b0c11cc67820c83ed57960ab9e148612951350e433b51135c80d350a1480000f570c8520f486152fa56418075536b1880845200003a7efb030a3,
  0xc83ee582ae78d42207b1839714c52018a3008612a4c517054133a3e508f007ac0704627ddf3c4020000500f9628f82d5c7b2202e0ac304708ae40321b04c3143dd23d500b49e8c6bde71e72f2015330,
  0xc3ebe0091d802d5796e7871123abc6475d6ba32a0567509016513ca4530000332868d585200005d57960ab9e0c8300ac2ee091c2280220d750a4061d85c60b5717c020000500c2e0ac304708ae4382,
  0x18000014030f8521d82ae78855d888e58860f002d540914c503143da7859d200c15b49e7f5a0ecc014c00014090f8521d82ae78855d87b2239621802d5440e40530339f28c4c0ed53be58406c5300005,
  0x215761ec880fb962183c00b55148531b0503143d1674815b49d68c0dd4aa0e4e9777652bc530000500f970f85221402d579e10396e40604880ce7c4c0ecc50f51cd23d5d27a33006c0003912984be81d,
  0xe78400fb960a8851d83c21976220530b390140c51882fec4350e6fa574180fd8d0bc0000c2ce40500f8c516456d6b48d240227355e5b9e0269ea800c0d79f0bc3b3a0ead99d72bc2f0000500c760ab9e,
  0x182f8ab00c09b9f1143b17cb2f54fdb36be280981140008c2854da709c6000003e5f9e10060611220ec0ce7c53000050bc02d579e89c7b0fb952e061e588632888024718980c1379f0e4000140300b55,
  0xc76216ad1d7ab627800e40001402d57960ab9e0be272207b0e4450b3b6e43b173c350fd5d0bc00014030e7970bc02d579e89c7b0fb952e05915b5a18796218ca223801002a14c5073c3f5744aa546b,
  0x76088d56ad114c516456d6839270230a2800e4000147621443132a72702311400014030f8521d8850ab9e7607b2202f02f9701b9628c02d579fe404c3145915b5a0e4531b01d070cc3aeac0841d00005,
  0x94456343b074000519311400015d8be87b062a96343b0e400014031d8850bc0be5c06e58a300b55e7b9f0f82a149d82207b074391343b31459d2056d275a300b20f5ad27424eac1d0000500c521d885,
  0x1542809afa69c461ae951140000f9e89c88e5780e5c40620530a189156fa0984669e951ac390000500c2f01b9628c02d579ee7c0b1003e0a8851d81d0b3b6e409cec7800d55d0fc3932868315a1222f5,
  0xf8020bc0602f9f28c1de56272207b2e348184cad24390b3b6e43b173c350fd5d008000179e89c7bf28881002a0e4451343b899cf2c83f22b795771e12b20cc0e53c49ae9c390000322395e0397ab589,
  0xab40628c2f000051d8322179e7607b0e08701d7b07400014030ab9e057962ec02ce3359cc630d8bcce44115f4b39eb516c851d943178922b0990cc73221755d86801a2028fa06800200005e582ae7b55,
  0xbd7970902f0000500f8200b840602e0ac300c82ae78851d9d82201d0bc0702b97090390309606553bef42080544918ed03410740000f97062f848a9f0804912953ab8270e40000c180cafaa005408086,
  0xd542ae7afa150380180b28f9723c24cec1cbd552cf4881ef4208178ab46e69f41d0038000030cb8200b84062fa1502fd542ae789502797091529d42028ef8030380001de0b5700b84d542ae783821c0a,
  0x7400017550082ae78320c02b0bb82e411ce101dd5c2f0e0070287fe5c24bd4881ec39030965e0190f67513049004010000500c8ac66f80e461170ede7545750390000500c2f0778200b840602b0c032,
  0x1403d579e074851d9762202f2843808cca14af1314330bc002842808e800e000014031db9e215762201d21af8030a3e7d53e704d062ac3ac220bc00014400e86f2207b1f0878d0180f076225a301c44,
  0xb3902ebb10fc35574390000500c01d54020ab9e074400be272207b8d17aa48090e40cbe03e3286a31756ed82f00397223950a060be86b11a950f8000179789c7b8d395e00a3e7d78e703d090b00e400,
  0x17395e0c4cc57b11a846e9afaca7aa52eca11000014030bc0b004020ab9e0e79701b55e7ca3074851d85276038222ad1343bab03e09bab0e000014033145915b5ad23491d885d54b22a89d0f43e00355,
  0xb5dd8902d0004c1084d57c390000500c762157622397d541dbe29f284238af80235531ac27a5aae128380000500c01d54020ab9e0742f0180be7c390e2272207b8d2925e05fad444d582f00319c6b1b,
  0x215762201d3145915b5ad23490f03de5c2dab027becc00ec2d0000500c2f02bce01c010082ae783803355e7c76215761ec880f397074a108d53bc42710aae3143d0f859d203b15b49a535a2a84639fa4,
  0x1ec880f00ae5fce007550081d100380339f0e4c50f45915b5a0b42ce40baec43f1195e9aeae0ecee088271ae810f8e8c51d70b400f55294b7bf0f800014030bc0af3807004020ab9e0e00cd579f0e476,
  0xf100be5fb6ec4551183e00338e0799e7b801404dcdf90e7c610b0060300f61819d115321c23a3c380000500c2f02807007550082ae781d214765d8880b4ca148c5ed82d0000500c760ab9e2142f01d76,
  0x8c6054c6b09e95ab84609c0001403e7a271ef9501c380e6b5e7c7f030edb2af85283800395e0799e7a27e00380f83310c4261b37e7c1918406bec3800395e0799e7b806cf9f133151885f5e39697297]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0xf35ce339d2c5b2f0570dab52167c1d81776390220501cc270000500c020ab9ed54010742f0282d89c881ee3409cca1a8c5d5bb60040001403e7a271ee922217a8d395e5fce01c1d100380f578032f8,
  0x38e5c01500001e6b3bcf402000050579e0a80200738cd4630d8bcce44115f4b39eb51b4851d8271a02d221768800601fa028da00040001403cd738ce74b16cbc15c36ad4859f07348050e402d00005,
  0x1d8700e1a9020870f8270038e5b83e00005e6781e1018ee4161d8706a4881ed710e000e0416d5c87205b00bc00e6796040e6e5c5407a460a8000175500799e0416bd49e1ec871bc06d5c150f04f19c27,
  0xe6781e5476120be1c0852702cd5440ee48a05b960416fe5e080201e5ce46221aa41e0a420b6e1f1cc7ac47332012921cc08426b650bc0000c0500799e07b9d5416e68300ac2e4901f09c2ae10180802f,
  0x1401e678112016ee427e54851d8700bf84060150f96f21c8101db11f793ae3a9054000142f09c01e6781e5476120be1c0852702cee48ad56080203841e0a42387b101521c812d8b7c70150000509c01,
  0xa800018073ac270000500c300ac01e6924e641f0b832057811208ac675505b960a8e6bd49e150881ec069195907b97024675ce905486b06d870e4c51674815b49d6b79c7b20cc0f0ba910d876306c00,
  0x60300af9a4901f09c200c8160202a6a4761dc725e82a000030147b0201b220015c46b5e885e6781e10180c02be692407f900b8151217b0a80ae5c9403a6d1303df552f4b7c80a80000ce63ac5403a9f,
  0xd5440046f807c16e0597043970789c0b2460ec4ce5831570bd2204a07296a8c660700000c0500799e079a0c8300ad2407c1be1018080270a95307b9702809a00761dc725e81b000030141b00799e0784,
  0xb395d575a15859eaf9ee641207d97130c521c700f9733e8120039ee692410c3f314121c0fa5cc12000051674817456d25add683d2a82e000032206b314c7167480f456d24aa0a82a0035a0a80000f99,
  0xe77492a80e00003e049c059973ac4c03a9e038000140306c01e67812702ce541514876217551004822816e5811042f8e5c1f079971301c0216f0a9aa0802e171bd048a8040002405a22391e9c9cc6457,
  0xe101b2702ce54151487621448d54881ed711ac0e01c0a1fd7be5c1e918110f45f124cd02000f54b7e74110000500c7b22018e67812702ce54521d88512355e6a90038190881f919ab490500f4c5f5748,
  0x6c9c0b395054521da8001c0a54f970780a0000500c1000799e07840601be5476120be2702c054522175510016820086a6ab41c2082921422f82db87dd6c4735022104ab34080000500c0804001e6781,
  0x885d09db15ec5f04800014031ec88e6781e10182702ce54521d88512355e68204900eab0c508859d202715b495ef5a2a85f0440001403e07952149c05850132ad65c19038000140804001e6781e1018,
  0xec8990655907a28c342767bb45d83d1ea080260a00400051a8024000140300801e678105b9ad541506c9ce542c2147614810e10180200a080114900e04aa31a46631c3c024272f4220200000c05ab0c5,
  0x2800004300ac9b028000239e024000239a02000004020233e02000004024300800001d30020000500c01e6416e040202338cd6730d8582f33927395ee46815f4b0dc851d8920b4e716cac22220bf9a0,
  0x103960443a220871bc10c5418094240b14fe5c0c02f9f28ceb5684c0ed5308aa60440000402024050354f02b551003409428042271d8891c22b044001bc7c0400000801027559a2f50b087c540e0000a,
  0x50192dd5604800014891d885d57a2c649d1e081c70b705000014090040203b5502ba2bc26704440042271c0891d885998cf0ffb504800014081ec870423409085e5d7b02c1000002020010240e02b55,
  0x482ce409c2e8b10ff19b11bd73059d203515b49ec75ade47e8001af38ffb720eb652a038000140902002004110380ad5440042271c0891d88507608e888a04818094248394fe5e0a0300b2d94ec707d,
  0xe4f1962416e640be5c5599c3f09824e7b9f01ef0be44cc549cec5921a84608e90e995da6d4f013290362451a83ba879044000121b8788201000220656f410000090140302b551000e0441089c7622470,
  0xc35562404e47a0e85dc2300400331d558905b999a40be5c5599c3f0c2f0ed410e7806e7d4e01f19c6b1b1739304444190680104c12cc56287021c216880400315ec446e995d012d93e804002690194e,
  0x9a00ae888ac7b20cc31999c0e1404a388e53749aca41100009008010145915b5ad2349187559a00ae880e2a87517f15040000080100e67010c5140040010ccfb9ae7b31d5404568190194e0100099f31,
  0x9a00ae8b7916456d686199f9610012be00c0379f28ead0443b576fa0fc1860c140000201401024082200e01348d27559a00ae8b7916456d6861100101db950a2fa0455a0180b28c45048000240200755,
  0x8140b00a27028e5afa0d7b102c23e43152200ed5440034133169e0f46103e9721b9f5403b095b26343f04c000140e02b55184852e0150008803804050ca050000140102003024022200e01348d2755,
  0x30a304c00024020040800c0504c0ebe00c5380ad579f034140b390e587b220401403bab0229ac3f73d8d1d818a0016000050502c0289ce43961ec880a02304e809ac760cc3f73c13000030140800409,
  0x1400bf100f0000900801028132eb900ff55101b29ac0fe7d4e0ec196480f0000804c0e028a603c0f000050247b0380ad54140b09c04cca2f0b3144130000500c080502c0289c1ec15e580e04c16be2ad,
  0xd34c40440001402004092200e01348d27559a00ae8b7916456d686199c131ec40284120a02309407998e056a840fc5f04419632aa0ec120000200403020880380a0b3902700f08ef80314e06422ab3b6,
  0x22b9603429be05c040110000e2200f010113280f00005020090040200c7b2200e02b5599e68e8804c648a1674818456d275ade71ec833004af80339f5381962850044e20eeac72cdd1af29b5884526ea,
  0x640ad579f03e27214762d41114af5e8859d205d0b856d2424d68aae5c5f02d7b02c0001409004020440f02b5589c0e14af099c76bd42504266ed43f040000140900c0f02b5589c0e14876215d8bd7a2,
  0x14040b00a03f55bd4b127390c5627a6c290d4abec4080000502403020020040f02b5589c76216f503af0e8852229d882010be00c5381902c04170692d9ab82804000090080100c050201003af80314e,
  0x502401d540a0380f89c851d8040b31501cca1a9bd5b0330183d5ac04000050040900c040b00a03f55bd4b127390c56271d8850380801f961fd6ca70ba1a4500fcc57303506a55452913640700009,
  0x140730400003c0b0127c040000380616c0f0000ed2c0e0000e01b390380001335038000127303000028051d8050000a0148502c0001c0801ab502800010360200001c0415c07000062f00700004ce006,
  0x10030485805ec3763a4c57900d765395dd11fb12bcfe2ea202ed430346917a9e00c000444e048000400901c060381104400bd6b4e80110000c00c04028880403705c73224100001000c0422315e4087,
  0x20040803812774010000101c8c004000080125c020000101803038108800100001040060380588c020000101fa00040000c10008090067d0040000c0a1a0030000b0140901c0c044080400e0180f]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1.refute 10 10 1023 63 1322 63 0x70000000000000da920000000000000000000000644c000000000000000000000000000000000000000000000006248000019920000062480000d8920000001480000189200000000000001892000006348000018920000000000000000000000000000000000000000000000019120000000000000000000014a548014f74d2000000000000539370065df79400000052000000000000003520000063480000000000000014800000052d663ffb40000000000000000000000000000ff030000c1161ff0088062810026ffdb23000890004ff80e10804608760000ebaca6900000000fe7907580580000fffd010c05a0000000000000000000000000000000004104e0150dfff202481c1084fffc85448fbfd7fffe07ed1f0fff108e3be87fe7ff000c25695adfff6d0e89fdfff000000e98bcffb000000fbffdfa8000000fb7ec09000000064aa20d000000000000000000000000000000000000000000000000000023e0446d10419a123e0236f21679b700000000000000060606e4a61a39802060666e79e79b600000000000000ffffffbf9ffe047f9fffbfffff44ffffffffffffebfffafbff7f01ff200d33830e9437000523830e9435 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
