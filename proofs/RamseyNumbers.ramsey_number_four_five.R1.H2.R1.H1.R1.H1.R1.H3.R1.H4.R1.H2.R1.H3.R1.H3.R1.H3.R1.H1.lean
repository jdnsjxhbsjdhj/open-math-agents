import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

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
  0xbf000d3f0ac2800d3f11c4400c0f05d5400bb6f445354002e7ba353002e6d3ee7b9c00c0f04d4800c0b4fc0f03002f4b9aed41f510034fb9ae600302bb6f444f500034fbd2f40034fbb6ed0034fc0b02,
  0x1d0732a21a0022186a202a0a80000902aa2d6000bb711c2b4fd5a5c1796ec4357002e6198882257fd5800c0f02bb6e6bd10744f0402514048c9339d83c9d076000c2b4fc2f0b0030ad3f44d1000d3efc,
  0x9746c3a39b94300b83c0f6526c4041094746c2b0711d76357d60682308d5e21a1cd791e5e6731d8000f0731cc00303c0aedb9af441d13c1009450f13e1ca324c887dcc2d1cc002f4b9b581a08d5e17f,
  0x7071715831e66b00311c29c49aa6b0122116f579ac00c0b4f19c645b757002fcb9b0a5f1791ee2100302bb43d1394b88000c4744c0f02c2eedbd2fcb9b0a41d13c10094500210041d15180041202b0c,
  0xbd311c0aed100414610744f040251400412009d88826bd66a61b88121d8376000c0af41c8802158cd6400c0f11b9b0abf2f4c0aed41d13c1009450020041202a6a9af562246622004019785e51cb9075,
  0xb9b0a5ed791af5b00303c0af4c46edc2ae6760401051841d13c1009450010480ac165bb625c1d0750f03d6c442d686017d7ba99b81a45b095c4d6800c2afcc0b4f765680c07c5796cc1f09d6800c0ee6,
  0xd7800bd2e6c46ed4f13e8d842d7400b9b44c0ef4bb702c470ad3dd81004144f04d151841c094500102b5ad6f5d6616e1775a0006719b5c71025d19a1aa82ed7400c2afcc0b4f16c645a16c1f35c002fc,
  0xf44e8d842a757e5e05d1ac741cdd9790301255ed7c00b9f11bb7028dae80286719b5e0c15e154497a1e51906ba769d00302bb6e61083057855a77580102b4fa9d00311bb702d3e364d6e91575db8404,
  0xf03d6c6a610881d84664e804d8195181d8002e7b9b4fba1474eaea0d82bbb35816d3a002edb9b021d176013601817e65489d8400c0b4f5b1d92242eb876000311bb6f4b9b02d6440105181b46ea99c9,
  0xa9b60206ead86ec76400b994551801d8000bf2e6c285f182a6d688119579d6800bb7020040a60c02d85954e804d6800c0ee6bd311bb702100414610744f040251400412029d8d6b59d7e5bb625c1d073,
  0xbd311bb6fcb9b0a760404610744f0402514004120f03db8db12248a1f0427646d641790113a76400b9f03c0ae6bd2edc2afcd3c420f43c1004141d13c10094500104ae802a5b1d35a5a16a7675900830,
  0xbf2e6c280ad8b63b8c7c1b579d8800b9855126e1794041f07b5ff63002e7bb6e6d3ee802b6215449b85e50107c1ed3e5c6e90ac5bd63620030abf2e34e87c1b404643620035619806d6f5fd6800c0f02,
  0xd7c3cb8c701b06d4e97976000bb40201950d7c00bb711c2b4f9735f6616e1775a00303c0ae6bd311bb5d84610744f04025140041248841029d9b623610b5ad8875d8dba76400bd2e61a08d1d578d8c00,
  0x510300baead896ebb221d90001745e7b36200302d3f06ba5357675a002fcb9b0a0ec3c505d900302d3c2e0fb064d43e00303c0af4c46edbf2e6c291841d13c1009450010484176122766dd97042d6806,
  0xbb6e6bd10744f0402514ba364663640030ac474fd996e6605d66000c0f02bb6e6bd30abf35b41d13c1009450010480a19b5cd9474a540466d901af66002f4bb5ba96dbb1c765002e6c470ad3c020193b,
  0xd68300bc3e76012d93591b46e726a6d9e920d76051c06a4800c0af4b9afca495e01b56a7b661d07b19177a4800c2afc0edd95603501356d9b637a1e41e767002e6c2b4f511380b02bd6366002e7c0f02,
  0x23400c0f02c46fcbd30abb6e64610744f0402514007050f9d80480aa491d4881cd9ee10136691825aa91b234021a08c5f88d0034f1c45e1c173d9c00b9f03c0af4c46edb991841d13c100945001ba305,
  0x5b1886176b6a002fcbd2e6a490a42c15da369002edb9af441e92da0000340e67692002e7c0f02bd2edc470ab991841d13c100945001ba305d68300bc3e760120288d10db1584397654701006b8767,
  0x2ceb40e93a400304c7b336f002edb9af4d602f0c29241c0b0319da880fdb800bb711bd2e6bf36a519470084246edd0976bd5d77db07ddb400769db22f6c0034fbb70a1d0755ca5f9b06016c6d76f6b,
  0xb742590f560f7716c40ddb400bf2e6c2804d742e0142fc6030da40a0276e6eb7012c3c50771002e6c470ad3eed45c04d7405519470084246edd094741d5c490d7297c721b86d0f441182a0dbce9aa370,
  0xdd00016f57dcc00c2ae69f6801b772002e7c0f02bb6e6bf2f441d13c100945001ba305d683e0480a47522d9f6db877100302b9aedc470a0142fc6030da4090101ed751545c12071d951947db4021091b,
  0xb9f11c2b03c0ae6bd2edbf0397650744f04025140077210ae8c175a0c16100b73dc406d583ed606702ae15042f04825db51b9a06b1edecd67742f8e83ded43f4c8ae76d000f73cd01734f7002ceb2cc1,
  0xd5913c13050f9070480a025d9dc867dceaad94251d2e35c86dd8b72002e7c0f02bb6e6bd311c2b4f1090744f0402514006e8c175a0c1610083e0480a0e5d9dc406dc867dcf65db474b8d721b762db400,
  0x2ed0080662265002e7c0eedc470ac0af4b991841d13c100945001ba305d68300bc3e760120288d10add6c5b05864314002db55f01356dc82bd6363dceaa884251b6655fc7423400b9b03bd2edc0b4f,
  0x2e7c0f02bd311c2aedb99d84610744f0402514006e8c143ed68302365b970741d76d50d61592ea108045db56d9aec16c3e00303c0ae6bb6f4c290744f040251400412028029958898122010259176d,
  0x7603e8d84210c8d0111c071a0661411284650d4b0083e002e90ad9800303c0af4c46edc2b4fb983e8d84310ad87611841d13c1009450010493e8e1504e01c0082f663591b46e6f6a67246b0d57ea748d,
  0x51855b845e1c16cc269d00303c0aedb9af441d13c10094501200a207626b76000bb6d85406e01ae476000bf30ab9b02bb5411284650d4b0088d002e7c0f11bd2fcc2ae6c0aed41d13c1009452e802918,
  0x508018e000b9f03bd311bb6e6c0b4f0f9130882041f0402514ba00ac16d88d84210e3868198234404f401011d8a77660c308d785e1c16cc25d800306c230800302b995d51855d9800b9b02d3f06c1c30,
  0xc0ae6bd2edbf34f41d13c100996f6d6dc75da96ac077200311bb4741d985db400bf34fbf6fd00303c0aedbd2e641d13c100945002048019ad47a7406b935e00302bb46e2048760e9d002fcb982d12b5a,
  0x39b0db000bd34fcc731002fcbb6f4b993f4f1400ef6b002f4b9afcdab6bd5d77db07dd5c00c0f02bb6e6bf2f4bf711c294241d13c100945360008120291db92fea77009ab721c46f7136cdcf7200303,
  0xd3c731d56edd400bb74fcb32c00311bb420095180076bdb02500302cc711b9afcd3eed42732025174541202b5d76547b8c4211045b75462248a1f0025ab6c6e8741825f1b5c4081b10f43f7b36c0000d,
  0xceb3cde800bd2edc09136a80bde400d3c0801d72de000bf34fcdf37002e6c470abf34fbd2ed51632b7d180247204d684686b00aa84500eddc00bd32cbb6e6c602f0c53cd62a2cb40fcbd08dd800c470a,
  0x311d3f49d2400b9b2cbd2edbf302d3f75c6330dd93d50945cb72fddf680340fd611411802de96a5b47ada000cb337b9aedbd2fcd3f30dd6e1c613d50945cb738de32fddc0d03f7941d14048024756a,
  0xb876dde3768c986025c45a33cce9230981746a5d008260034fbb70ab9872b7c05011715c86d6180250d4615c3c77d86002edc2b11d27180340fde420089c46dc7202d8561daed38020f52a59f4cd2b76,
  0x7642245011b776c00403508464d02e0988919888ab5761c411001ba0407517e9c09800bd2edbf2e6c636809b58dbaa24fd3c03c100ed084359e0541000337b9b0ad3efcbb42b0c542c6338119454f775,
  0xc470abb702d3d0745412cc80a027057676000add0802290f5710411d94741d65f5c85f17a9c004260bb064d4110002609800dc2e109800bd331c2afcc4702d3eedb9915082438d83dcc80f41c126bc41,
  0x1d57217d881785d46ee204f5d095c51b46e0453f50047120014d2434602e0f6e18f9a6098c331ece09400b32d239c2600303c0aedb9af4c470ad750744f040251404842045b190c3d04400c0f31b9af4,
  0xba305104400f638d8002d794211936dc8060966aa75c7da96b190792017a50000c0f02bb6e6bd10744f0402514d800208820d5c2509400c0efcb9b02d3f0ac46edbd10744c12c100a027651d114d8002,
  0xbb6fcb9b02d3f11bd30a7603e44c2208107c1009450120294090edc9194110c3a1194300806a75369be660bc2e1d4729169c01140002e7c0ef4bb70ac4702d3efcb99d87643e44c2208107c100945012,
  0x6b44061b600b43ad69420054000303c0aedb9b37c470abf2f441d13c1009088206b43d7651404802d7942ce03a61a6a0940647772ce58600311c0b4fbf2e6a76e4a9006dab575ac641e4805e98600303,
  0xc05c518586002e7ba198ba42c19b73d614000303b9af4bb702c2b117603e44c2041f0402514049d950044114420476090c060f64a04400b9f03bd2edc0afcb99d87643e44c2208107c1009452e8c1540,
  0xa71a6d8d86002e7c0f11c2afcbb6e6c0af4a743e44c209a81141f04ba2e90b198028096b0410c02f7602245012a70671d48a2457a5d7651ec791c58b799a63c4f03e1ca874ca69800ac6b2341a60007b,
  0xb3a1d002f4b9afc500741ed7750000c470a9aa21501a6002e7c0f02bb6f4bf711bf2e6c290744f040251400811ba2e90b1980283e081ac7603d1042f088120191db92fea766a9ad5ac01405e47b619c5,
  0x283e080096b1d80f4126bc420f0300beea0891400986b89a6a76e4a91409706dab61d8e2ec16d86002f4b9afcd3c6da75771dc761cd7a0996a30c5edd2e18e000c4702d3c7f1e96b1845e09ae130cc7,
  0xb9af441d1304b0402809d96a31d246002edc2b11d3efcb9b029726a1b46ea91a68756b1e480c257ac1c0157a38002e6188615fa9a0061d002ec16da6002e7c0f02b9af4c46ed0450744f04ba2e90b198,
  0x57b639af071f3099bd7997400bd2fcb987c5df591b57ad866f00302d3d5e5b307c266b002e7c0f02bb737bd2e6bf34f41d13c12e8ba4094500a0040356940ce2e20211cceb3c5dd6a1d65d00303c0aed,
  0x2248a1f3585e57718861a746e2069a00f61ac400b9f03c0aedb9af441d13c12e8662e90b0094501202ae4a925d188618769a2248ab86aa3a76f3a400b9f03bb6f4c0afcb9b0a41d13c12e8ba40ac165d,
  0x918e969811002e7c0eedbd2fdc0afcb9b0a41d13c12e866246ba42c025140480ac14e9ac65d476feac95ed8e6bc1c7cc25799bce9002fcb9b0a0040356a9dc0179c06b2002b1876b10030abd2e6bf00a,
  0x1916b5b35c1b5d8002e7ba2ea0b198bb1a617358618000fb133a400c474fc483e002e7c0f02bb6e6bd311c290744f040251404ae802b050f820089d8046e9ba82c6602f0c1ac1043c0f5af109864ae38,
  0x76000c0f02bb6e6bf2f441d1304b0402809d94134506e1b7591cee47bc661d2aa3f0d20791c400d13feb7af8cb91800ad6bc32d0000276afebd348d2000fc402b53f000a90691b9c48e000c4702d3f6a,
  0x174779ad6c5c573c2408c1d5c574558e000bf2e6a697a1ae3800303bd30ab9b02bb7110c02f0450704d13c1009450120298650f60514410f001b623968420089a21094a141d88e246711c51c466239ef,
  0x41c1344f04c4c0945012ba00ac17658e2d80ba465ed79180785ba60c5c7cc55610f0039ae46002edb9b11c0ad81cc726e020089b71dc749fd9466081a91ac0f646002e6d3f11c0b5b1b86d1ca380057e,
  0x754bc2d4b888caa00303b9af4bb7026e113089b996c7498107c1009ab9ca34caa2ae232a800759cb3c1cb002ed982d8320cb87aae3be1e002fcb9b0a5ed791f65d002e70fb03c0af4bf2e6d3eedc470a,
  0x8e21d5dd781e4015ad66c5f150f800b9f03bd2edb9b11c09d80c02f046469750704d13c100945012ba00a96ed80b8731ca605d5b800c20089b91dc745fa7fa5d941f99810c816b1e40f6e4879cb2a8f0,
  0x4682246c060491d079220c02f0286eb92661cc72b959c10c391d14d769d9aaf73198aa32abfaf5012ac00ad6b7ad8bc2a8000fb03bb6fcbd2e6c0b4fc44300bc1144f04c4d0702514c15d891a5d2a86d,
  0x44130480a468200891b0191d079222aedc106e556a398803b0bae459e521a871109db712ab1e54029dcb334d02a1cf3c4a7000ca3261f86ca729c00bf303c0ae6bd311bb41141c130f913c100945002,
  0x8940c6f1d475a7a99eec7cc311c6e10f2154364a9f22c99cc868c9338ab740ad3ca2b8bc99c8f25c9099000ba2b0b0734ab00318c64a800303c0ae6bd30abf2edc446b1b03e41d13c1009450020c02f,
  0x2b2809f5d9106392b400b9ee80b198d60ac002e7c0f02d3ee6bf2f4bb4a741d13c1009450011ac6c0f8020c02f2a31a0441304ae8028796316c17c5b17b6a0b198b86a879804dd03546d7f2f8d83a01c,
  0xbaa8d61ec7986ed647add2a62f8e83ded43f4c8ae4b800302d3c6c17b67dd56d0187a5c4b5002e70c02fba0092b4b5660aca905e0e775b94ad002edc2ae6a01da767598e67d104b50030ab9aed1b871,
  0xd94ad618b52e0731d7751a9c417c207baa6108438e620dc76426400c0ef4bf30ab9b02bb7112650744c12c100a0276529d140043e008b51ac6c044132b5860c02fb967510c41011415111b11c1c0894a,
  0xb983e41d13c1009450020c02f044130289996ed89802e1e075dd58217c791e9857b9b70044210c1c949a9010495d9476189900303c0ae6bd2ed0f90744f0402514008300bc1104c120286c1aca700499,
  0xd435202754008300bc1104ca72b4b81cc781d7752e85f6185c2f1ee764cd004424e80429c00bf30a640cd002edc45852f000c2ae6bf1792e800bb6602e000bb6d82b400bb6f496ca700303bd302c46ed,
  0x351d4352027540081104c123a043104f03c44611cf7680060710744c00bd2fc47507002e6c29443dc00c2ae6bf1413c400c46edc094a3c000bb6393a000d475004b520280923078d94d3000990fb51,
  0x4e80026750d4b5134d862e9131ccd3002fcb9af45dd13000d30f9134e8d3000a72643ed4750d4809d50020c02f04413767710191446c1c1091d1d7757b85f4e800bd2fc9851d002e651d1b002ed46d14,
  0xbf192488000fb51d4352027540081104c1229cd308914019074681e29c00bd12246800bb51a34c0029c990fb51d4352027540081104cd34e9401781c50514010a7002fc64d41002fc9a1400034fbf16a,
  0xd54113a43ec1b14264110034fc0b114d09900011d4413d4352027540283e0089929c0134c205296a1ccba1a375171c40f800d475004b520280944f651a16a00351d4012d480a025224e86117f6552800,
  0xeb4bce51841d1c08022022e21dc741db6d5dc6e1b47371de7488795e400c2b119a977002f4bf11c47000bb7114611800337ce16a00349d293f002fcb9af44fd34002edbd23529c00bd2d90f800d4352,
  0x38e24b449f318a47d9f0368a4002ceb3cc66500060de71b193002edc098360c00bd23c648001f87d1e5e7640001cc755dd850001129c3ed4750d4809d5012d4c0ad5706ba75a265347640100d3f1216a,
  0x7642d529902906b1fdb7290005e41129c2ed4750d480a025a4d4d98daf540040352934119d90b5904602208031d81920f81264c7a6ddc5b886c1b872019db71ee4a71071983daa0aa3f4ec3d994360c2,
  0xd4750d480a025a4d4d98daf54004317642dd81340f81246020614a4120c2360250f40638c25002f48f8e30030ac464336000c46dd308005e41129c2ed4750d480a025a4d4d98daf5400518088034d046,
  0xd50110f8a75e42d0b9a4660314d36b767601180100c2504cd3080224500641ce30783d2929d1cc72528b83b0f66406c1d066aacaa32abfaf50104400b9a7e3d800c459c3b000c2adc290005e41129c2e,
  0xc9d790010f4b41300e7752800c292d4b400b9b0a43d0f002f48f50a002f4bf23a40400044a70241b2e0ca002fcb9af4428b800025bc02500025bbca7002edd3eee094000441100350d47520240ad4c12,
  0x2e6bd23166000c0b115715c0001129c0c02d344041e4294a6510e019520d45a6b9480f50a00302bb6f452148002f4bf15254800b9b0a4390e0001129d7903353ca5980b1a4650005e7285e400b9b4f,
  0x43d0e019520d45a521ae0f10a000490ec473c19c0001129c0c4284811d9c264f05502e0159242800bd302551540001129c0c02c4811d5c264f00b992691ae0ac310f59859c13020079dd9c0031159d67,
  0x6710a5715408c1c431074701301c054910a002fc491240030ab9afc4310c0001129c0b4d1016501c43d0e428061655272800044a702c0f0890a130594d1526510f4380668000044a70300b4299c4d194,
  0x33553290a08017681ca4d13cdad6a1304811c2e57192690050c6df17c72de1cb41f3cce90a0034fbf30a5a1cb002f4b9aed4f13c0001129c0c0b02b691ca00306c5099680006801129c0c7284c12047,
  0x13d1fb7c05734000f81129c0c02d0a7311e13c4714134405520d01e0740847c057340f02510b7f7817d0a002e644110000116954a05dcd002f4c091f47c00bd3024791e002f4c0a3b730000f81129ce9,
  0x2f4bf18a628001dc747b9a50001129ce90303e428771d076735a5d55a0729344f04c1202e7b9a40c50a0001129c0c7311e11c504d101548346501d021a543c1769400044a70300f024ca2e1cc4781e,
  0xd3f115c170002f498dd00001129c0cda9ba1705e5d1cd002f4b9aed5d1740015c044a70300b695cd601cfbcc88176a822000c0b11a3dcf00302bb6f4601800001129c0c1e88444d8a190076e93a171cd,
  0xd3f025b56d000667b1cf191f00006919970612657b000bb71161184001d83d9760480641d2107801469e7002f448521002e6bb5765d800b9ad776000044a7031cdbcd805d065191ba740669957075800,
  0xbc82e221d679c607b9daaa066758003c01129f553a5a00b825bc888571d6032f379df0b87787a06519170868101f0050117179c00d3d715c400d3efc5a61a0001129c0c02d6d7a002105216b8177a000,
  0xbd12048000d3f025b16c0034fc0b115ad6b0001129f553a5a00300bda9cd182a5b81da0805c71aa80b9df1b9e7da41204ee4b94077c000004059c1e7002e6bf14250800044a7d54e9680250300b570f0,
  0x534200887b6b14a0f40659d4a002edc454d53400c456659800bf28d87400c469686c00044a703001015207c000044a7d54e96810a108451100c7584714307508f1105e47c3095ac7c5b0010152075800,
  0x59400572e0c1c6b1ff09609711f22300311bb70260982001725b47a87c00d3d725c80029c0c02e4b56e5000a1e002fc56d5b002df86e1d5994d0807b1f1ac5c43d0196787400044a7031f0b7e1b87566,
  0x87400044a7d54e96800c52a1d8794a0021e58161560020113a87e1e002fcc295856000c2b11585610030ac45605800029c0b105e48780487e2300a245303d87800bb7115314c0000201d6589000c4565,
  0x1749099490000130a10b0a000b9af442d0b002df53420875aca7041878007581129f553a5a00ac2c42842114440940c5296a11d5c3c2f2bcc88875724e9870133c4733a52800bb58761c0000a245803d,
  0xd3f0a5bd4a0001129f553a5a042842114440300b7582c0ad4a242e01805d18974a885c24000044a7d54e96802b0b00c879f00a090b94028754c24000044a70321e7c00b10439581ac0801605ea5a991a,
  0x29c2522c825b1807c2f3536f288c00044a70305f184636ea1e0001129ce96815c59961c1df010428d656f0b1d617dcd5bc00c256e72d6c1f1d60034fc2b115b96e000a70300b942aa010632394a5bc00,
  0x72d4ac04068ad675345a0f5ae05d2141c028bf005095a0e490002fc5695a002fdbfa2f0001129c0c7c0044701e4690b04a2b0021e044a70940c88dd06e8025b709203075b8f019af25d2f37400087811,
  0x6947a8d639002f4c0a628d400cc7338c400879d07c004d654a87c005296e72c7b528005996701807681d00021f4e9a0000a70300b168506a96f0010a108451101129ce90300bd55a02416f879d01c876,
  0xd3f114e539002fcc2a3f8f800264f00ba3d002e65fd7f0001129c0c475bf183567ba3c0011f044151156f1084429e310323a4763bcd847cd7793c02e8e800bf2da8ec008e5711f06c7bd6b5d8658e800,
  0x114115bca70311e1084487e3a47c158f2390580ba96e07b87cd597f702a81945b8f4478f841b940201e249c539a80a8c68fc294d739ce6c6e2a3e8f373800044a7030ff3cdce3cc00b32cdb2ca529400,
  0x20c5d62090002ed621880010a108451101129c250300b2411e5be1f7396653567742f101c2e61c5e176a8240002410a114115bca70311e1084487df00111f0a0158ea3c8e5ce1747d181766e85c73800,
  0x2c0f024ca2e10a4796f0551f015261604f6a926001b067442120375495a01d2600302c452642800044a70940c02d0a110451089003c09328b84796f0791f016df5994d59dd0bc40601c5f18c2e8d6a8,
  0x8f000044a70311e02d0a8e5f00111f054168ed2a1ac7f009888e800c2b114a92a00159018076821e175878e400bf1595640029c0c02c5813daa73800044a70940c1604413da452031bc4440001129c0c,
  0x44a70300b1219c6c23e8f4204a9ae00a3f904008fdd08785d61e3f000f02641129c25bca3d7c1541055f87c04221a06205d8fc00c095f57c00c46498f800241260456f73a3a120478f23a00302c4641,
  0x90c008e8904981129c0c02e3f16a416c0f00803d6ba3f0001129c25108484d14872af1904008e8904981129c259063f10934521cabc63f0001129c0c02db08f8f08f4204a9ae0083c8fe3f0023a24126,
  0x1983d0f1dbaa42b055af430128e8008e81129f55241268fc471430690e3910a390001129c0b309b08f82008a394a8d87c002106461f46b1fc7c716499969d0f2a08e400bb68692400bf28e918004d1ca,
  0x308a70300b0baa82246696c34765db96c0029c0bb82246bc173603c106a9b94150510c96c000440201d2a484178fc008f33e8f000c0b4fcf63c001261101129c0c02e41309b08f0993c23d082a836089,
  0x398003ce268a8a33cc00088e52aa263e6600011f9d82292800c464a9180029c0bb800c91aa9198167192ad6402a74a5a802639cc3b3c26002e6a02460001129c0c919e400a1f481e4000200911f09000,
  0x42c150980024126112398e84790c421401196d4d7c0a702db0090c22a31ab823f030343c769105e41f07b09ae505246019a0d5a1edaaa83f1c6a74a535f1b928e7980f33e8f9398aa0980035ce739a2a,
  0x44a70940b498448e6e08ea3c11e3f09b3fbc4f33e4414d1010dc155351f7c0260034fbf1333e400d3efcc29323cc002412611239044a702ee08fe3a1404790c426c25b535f009026361af106e5050b8,
  0x479cc17c0513edf24000044a70300b240261144c165524d101054fa03c093290b4291e7300501c4f4c95a0dc2600311921320004513101044154d0a70940c11243652f142d487c034535a4150fa00090,
  0x29c0c02c0f024ca498b84796f7381e6750b0164db7cfa0fa3540464200674cc42de63d4980011c345640756837105e94cc00b9af495d010037517cfa00026044a703045130fa0f90103c0932b750550b,
  0x7bc17168506b8f00f59400067229755e000b9af45e17500126110900981129c250300b536f1bc82e4ce1b19c7544d6f1aef317aa84cc00b9aed5d56f0012609a1e3eaf360174200675b9330009009811,
  0x49800118344d090000364f2f10b8440001129c0c4982610848152414d1a40d02600126099337c044878fad65785b8260012611090099941e0757b84400133499f0110900981129c0c02d787b88c245bb,
  0xbc43190c2d7296a12f6b661f0049264cd45878721d9cbde33c41f3a514005201129c25bc42d7300c6483e0980bb7c22081ae0f4e302007b89221dc7a64d45000a70300b1e3753e9daaa05c4cc00b9945,
  0x29c25bc42d11145024b80550b031920140b03d10660ca68c350de2f0f82664edf6504d6b81738c0801e9f68077172a869000b9a596500017c721d9cbde30154b0064c000f81129c25031a46489073148,
  0x52403d7d4f548e31344905ca41cc72a7649651223b06c1d066dceab3a8bf31ac811000b46d23a8ea002ed53d4f002edbd14952400044a7094445140903c3e0300bbc42d69078dd4faaa1b3171a400011,
  0x5171dc7d450031bc731e514001104e0d522319370034fc2b114dd220001129c254f0c6bc4ea0001129d3c6602e02545318000f826044a70940c02c446494503c09328b8661a3054370d43442c05441a4,
  0x31800c469838c0024044044a702ce35953905cc6728d802402438d8000444e41129ca8c68e305c900f826031ca0b00f025922e3200550b01567134a436072a741d650ec43c66dcd4535ac8b24c536000,
  0x42cd601510890e3b881d309321d44d64d724e5941705ba76c8b28c70f800c2a954e4001d874b7d94134d81ce9d681ed16ce30030ac4693360004dc440f81129c0c02d39360c61dc74728e332884249c0,
  0x8a5431800d1345110000f83e000443a83e73099329ca0f800044a78f0440940c5e43ebc72948b3f2e04d478155350b0143e000c64dc901103e0981129c0c02ca8c69ca0b00f025922e3200222f05545,
  0xd1ceab7e1e22800c2afcd3f3cd21683a8000f8410b030570f00ae1d57c3c0f41129c0c02daa3282f09986049af04ee5319f00108aa79751d9a5228002288673ce32e87a22800b9b0a5f0e30016793c06,
  0x1932000ca0f82f098b842c1c006df8788ea8c8288d6b5b4753a8000f82f044a70307623a236e88e0003e0c15c3c02b8741129c0c02c2c6a8ca0bc440f44157c8a2e0150710b01567568065a90fce820,
  0x52cea0003e0c01129c0c02c2c6a8ca0ac2f094f0572f28748a581ac0801605db03a98604d327c11a01937a9572174605d08a002f368174dd5720021ed654a4dc003283e0bc26492df93c1c23839b8967,
  0xa947a21024088ba6ba541cc3d0f0132976f94cd7394e70571b515fc7fb2130c9f37322c8cb78b22d338f2acc240014babe19344b32ddd52dc002a4ae2be18750b352c0029c0c02c5d17aa84c800bb702,
  0x21d861a0b86ec1c05d0f090000f830044a70300b0b1aa3282b0bc26878242e0150710b43e4c00420b7c240002c0f8300453229c0c02daa32a1e01c8a10d5f3a82f2a31a099860496f5d1767c07418182,
  0xf8430c01129c0c02c2c6a8ca0ac253c98604921008ea5caf23c800528ca098112e0150710b43e4c00c176829ddd4f23c800bd2663c8002283e10c30044a70300b0b1aa3282501ceabc8246814a5cb75,
  0x3282c0ac3e0c01129c0c8793252cb80550b7c16f2f06616ea23c8000f830044a70300b0b1aa3282b0bc26090f28793252cb80541c42d0f93001082df090003281129d860496f41df00551a52c000908a,
  0x8feded3082d396b64800044a73503e0c00c02daa3282f096df35d7cbcef23a9f5008c4b7acb1f46f6457c002fc64591002df044a70300b6a8206b8ca0f96f52cbc1983d19de8a6c655f000bb68452c00,
  0x300b0b1aa3282f090063c97c6181241d218bc150091a7c2b256a1ac030109000090060f830044a70300b0b1aa3c88a10d3f3282b0bca8c68b8c822f0554542df05f19256b00c053a869cb21d7c00002,
  0xb802608820b890e1dc7f6191364c003283e0c02f044a702d7c0801605e4d469f05f0003283e0bc1129c0b4392b61812d31074874e8bc155c11aac97c0030ac452b4ac00c095d574002283e10c30044a7,
  0xbc265f00852b1064e4d7c15e4dc49661a305b0e42d63619a48e0775d88a0017444c6b69000c296358c00c2f0c68c00044a70300b4392b04813a9da9dd48621c156f198003025795e0003e0c01129c0b,
  0x20937cac6517d8e09000bd18e63800b9b0a9613700302b6d360034fc0936228000f81129c0c02c300ac2c6a8ca092e022932180625d2a217024000240f830044a702ee00b15d228434fc0c6a8cad542b,
  0x44a7096f10990b0f80c03c09328b847a2f012ff4d8f11013e002e68c936002e6bb53e42c000f81129c0c02d7909329ca8992e13f10e2f0574b22aff42c033cc44103464392a01c0f3291e4d805b7c80,
  0x3a80400920728006603e0c02f09026044a702d5c6f126329f0d995e011d942dbc00302909bc000240f81129c0b2653f10f4b2293e8fd0a4ada30830d4c0f37c0494d5980034fc09354d400c45304c000,
  0x23b3aaaf3c215cb21400b9aed4f53d000ca6f1980f8300bc240981129c0c02df0da4127284110cf78f4066b91a059ca001f06f19809026044a7031ca0b9d946c044815f009ca001bc09026044a70310b,
  0x22000728246603e0bd42044a75a93d76425bc82e329bc0c02602c85018073dc410f4c673022b888e220f686c67214006c19d04dcc0002e3283e0c02f0981129c0c02d670f5ae0801605db0b7d070761e,
  0x91980f82f4f41129c25bc8ca09ae23192d048133da1e20c76bcd801d8004f4f6484671a86871cf60030ab984210d440f14700c01a7121002e68d0c60000201d21238006603e0c024044a702cb867815,
  0x10d425a8ca6f0261da54b94064ccc67347600020044a7031980f830728240bd3d0b80b6b83d764880488510d425a8ca6f07601813b90c6a761e73577a70751d80041ee4cea9dcf1cb3180008022215ca,
  0x6a82e42d3d01024001bc6603e0bc24044a7094ca7293dbc9d9214432201223876b7e4f878133d806529a05c88019d6b1d800c45313d8000801129c0c6603e0c1ca0902f4f42e02dae0f4227648804885,
  0x4cd741a8675c1210003e0bd3d0b8300461e7353261d33220000f82f5081129d6a4f5d90b8304980b41c15ce99e0248e1da1e7353261d3321400cf21a72e9d1d8000f826044a70300b091980bc301d91e,
  0x2140f0259d214002141105ca70303e0c02f4f42e02dae0904e59d3f50846096f2499218fc023a6dec576ac5ef3648bc214002141105ca70303e0c02f4f42e02dae105425a825bc888bcc76ce90c052e5,
  0xbcaf3529a05c87319e352f08048400044a70311e0903e0982502c0402085bc53e4f44d488f34fc435a849d2f39ced0a8fcb841c760501787ae529185a74868d51d3b07a19ddc474000f81129c0b0bc30,
  0xc0240d0351853217c63b21018d46520eca824a622000044a70311e0f8260940b4750b3def10b5d91011b01485498074848803c09674400011d0990b7651b044a70311e01425bc4853dc3e1002d49807,
  0x40635194646eedea881700c666b0bc106f353ef24b400200728d5210003e0bc1129c0c4780f024b80551f016df2214a202351c91d0001129c092e01547c0c478050f82f03edf103202a31a514d43582c,
  0x1d1001129d8652921090340311e09825014035bd2dbcef24c400bb54e4b4005292147440090340981129c0b2e01547d2ddd5a000e4c0750a8fc1d000b80441547ca70311e014400b03e0bc240d025,
  0x6eef25d417015316b14f1041d0001d1001129d865291d0b03e0c0240d00bdd5a04c51f0593300ae01dd765c46d4cc00044a7031ac0f841dd5a00c0260940b4b52abc813bceaa5db56248775c2e001d33,
  0xb4e2e2acab0001404c400901129c0bc8ced3b8dc2622774ab42ecbb001078ec24044a7030f83d1d1abcd13d0001705ba89310011d1002c0f82f09034044a70311e0954a075864ce355d113206f31b479,
  0x754980016f7c11f044152e01629c0c47813051073d09828eafad22c2b813000a70300b338d174ca30016f7c11f044152e01441c13058a70311e30cbb2de2628c982ac98000b80510704c1129c0cc8cb7,
  0x2e1ac2ea3b1cca577cd739f1b51721c881350002930a3398ab3bcf52c21c2a41300140ac0cf2a619888ee2ac0029c0c02cb2331d32a400500a70300b262b033cb42da22331d728c002a4ae2be1c2ccb9,
  0xf8260940b04ef1077294b444107462490e008130034f4ec920034fc293807400100240d035044a70311e0f82602ca8c682f0c02c4741d4ca1e4c56f5d1767c0606947447ee0aa2a510d82054162487a,
  0x1a8ab5bef32bc001001129d792a4240d4130311e0100859c3e10d4f5656a28c2d0d834938c603e1e2acae000a7031324c56f2ac000903e044a71342f3cca35a8a900329ce4b828c00100240d01129d79,
  0x22000a6d4b4c86ecf1cb2bc001001129d792a4240d4130311e010085656a28d670d83e10c340954f0b6f22b8af2233a2e0096181487ae5bcf755d0ae001212c088878880033c72cb0000a7b7e9ba700f,
  0x4fc130311e020045e43e5656a28c302233a2e00961a3fd30af8799222000a6cab5bf4e1b96e2bc00100240d413044a70311e010085656a5e4a30f8300d2240d93f09488b7caf03ef28ff4c2aef3d38bc,
  0x20a959d594fc365a8a32b830222e042a4dd300f2be9b2ac6fd38bc03c002b840044a75e4a9220240d4130311e010085656a28c3e0c00b9340f429674ff4c4861e5bb4e2bc00100240d03589036044a7,
  0xd57073282604df0011d65b07c1b5801dd76b8840070b88ed860ec8804c00b994622000bb6851000003c24044a78f33f0f8300bd26b7d6664d3f10c085f013000240f81129c0c02d1e101790d43404c04,
  0xb02e42d3d019f08add65b23f1f0864e8ae0000f0901129e3ccfc3e0c02fd57073280c02c13940a30b1a3498a9c39f0c41d604c00b9b0a50ca90030a4b8a30000f0901129e3ccfc3e0c00bb8340d056b,
  0x10740d056bc5ccaa71d08ff153a4b0000ae03c24044a78f33fd03415ac3e0c355c1cca0980c02df07596c1f06d218894e980aa2e12387701023b88af0000f0901129e3ccff40d056b0f82fd570732826]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x3c8062c00003c24044a78f33f0f8300bf400980c02f415ac132b8afb7c22081ae138b019cb21eee2dd56f69006aa29b1c413002e6bf17a2c80004caf03c24044a78f33f0f82fb7c20030302b80b6b84e,
  0x8f33f0f8300bcca0980c02cb016c666e8601d2a5aa0220b02eb893d018047c11cda4150491a2c00004c0f0901129e3ccfc3e0c02f2c1321742c768b00001303c24044a78f33f0f8300bd741807476976,
  0x338220001303c24044a78f33f0f8300bcca735da180b4000b004c0f0901129e3ccfc3e0c02f328260300b16c5c6e860a96a87b8200b02e10dc442d3d1cc068adf077f691b81271cb30001303c24044a7,
  0x4c0f0901129e3ccfc3e0c02f2a31ad00ca0980c02cb02ccb40d4340b0f22ad32018077c1746097618342694841eaa510cba78c22080731265443ca594c28048d7394e70571bd0d1c898b7260eeabeb3,
  0x29e3ccfc3e0c00bb801332a1ed03415af4e0bc260940c601ba08af31bc6b88c8bbc98a4fd6c0234c0150b64d3008800bd2640880003c24044a78f33f0f8303280c02c1308ae017460189746e85c04c00,
  0x4c0f32a1e0901129e3ccff40d056bc5c3e0c02f030671996d080ae2bc078fee1214e90d71587c220001303cca87824044a78f33f0f8300bf55c1c0c02ee00887272dd61f5f07124d080200000f09011,
  0x7c003b79260ac0b0002204c0f32a1e0901129e3ccfc3e0bc252bc263e974406f304af22394d53c430980004c0f32a1e2bc24044a78f33fd03415af170f8300bc0c5b4078fc02214e948035c561f09800,
  0xb0440d034005b96b200130000b0440e0380002c1103c0f0000fbdc0f0000b044110000fbd811002f4d3ef503c00044a702c3e0923c03ccacff400bc3004e1ed042209ae0081a423cfa1c96c5b65d,
  0x13f00b88850208b002f4bf15121400bd28b0f800b9af49f028000300b54809800b9b0a5ec2400022088000440e0893fd2d0ad3755d3b085af090880003811264208f317cff16428e908800d3f119e420,
  0x8b0920083c1d4a72c0409ae05746b1502c0b9e02a5481048f000040154ad648e0000e02c0d0442204f173e8675e11369174c047bb80241b8300c82d09828524350b0030043e4c0e90641ac55245362f,
  0xc45172b800c29642ac000380fb80220b02e2a53cc3af9c42fb72d801aca50008e088262615d2942e2600003c13520a5be46bbedcb44f591980529ca5002f4c098b29c00bb702a08a500302a40980000e,
  0x4c300c82d5253c00c2cd648572c4c1f07ba8d6c208b00001108813d393f2bf4c2bc00038112382242b5523c98c1caf0c0320b54900f59758af0000e0452b68c22294ab9430e033102b9d600caf002ed,
  0xc0320b4260853c6bc352940002c0e044af2382204c19068b0b815c8f0b429472690a7198a50001103ae072c7b1f46b715b968c0c29650294000381108b4120083d01cb2cc6b031b92d000c09272cc00,
  0x2bc20000af57161134af000110882f0c4130b4264f14c13d8600f5972f5b9747b778af0000e03411935303a420080002bf1408316c5c20000300c82d5254d00f15d67175b8af0000e088af2963e4292b,
  0x450a2cc190680c6e4b6000110383209ade8f001d010a2ccb009cb4003024a0b00000e0341102d303a419c54a50c82d09aa35344f2bc000340e9355c5844d294000340e0442204f1729530440203a715,
  0x524b70b898002f4554b70000e2d0662dcb8200b400302654b80030a66cb7002e6968b40001372c801c91329c662bc000381108813c5c204e96d1ef09d04822bc8e2d2e01acb6d548fc1d5c080000380b,
  0x5cc8b0030a66422000110340e04c8b080094408e2bc7b088200000d0381122c2002510238132d0221acb6d5498c248fc1d5c098220000d0381103c8b080094408e04cb41ac7c088985b180006fbbe490,
  0x208805280623dd84dc18262fb2bc2b0b2f92d0852d802004470d6e52e1eb148b9002f455cb8002f4c09532d80003c2b0b2f92dcb40000fbe2fa2bc005d574004226387126000198650888b0048f0034f,
  0x34fc0a7835c00d3e7a33c0003411008070ac2c2dcc60bc416861d0f53fb934c084ca33000c46edc091532800c29623180003cafbe4b47613c1982e2dcbb240bb00302a44bb0000b03c8e04c7b1f020,
  0x240b70000f0473cbe0cc4d16ace73b3300003c112befbbe08e08179ca4b95b4d729d8001c351c43e330000440e238131f020d38092e56d01c022eefb29d801986b1c5d86d01f0a50c058cc33cd70d4bb,
  0x1f0e53c446b7a4b580821f45529ddb198e50000f0440b061a333ef9bec2f0c02004f0e1044ec42e501cdc088a7208e50000b03418199a45d1db1c5d9b91a105cdc0030a4b0d70013c0b8b733c002dcb6,
  0x1580003c0d0381102c131ec7c33ef90c02fbed9d028d7060e515990398e71ac6676c56002f4634e7002edbd18139800035d93c04915842155a8ab1ab070560000f0440d038cf0bc306740a35ef9bec13,
  0x280c6d0ae09c850000f0448e04c7b1f0202eccc15802005a05b759018822e48f5d6fbbe76b0ac2c2b0852db6711c357adde2e03c158000440e04c7c158b40ac2cbeede92c821f40a030a72b86609db4,
  0xaa04b15cf156da101c17370b9138e93c31521400c452f2e4000380d045746908e08013d382b0b0b73182f11041214096d01f0a50cd1c16d21a15283d019652613f20b4c29cca1c421b908f0001103a4b,
  0x110e96d3462081f4301f0031191c82000116908e08013c5c8f33dd80c02f0240a76cd7765a321455530f012c573c70e13b1052806260dc208a715c0002c0e034117600a024d7060cf0c1a476dd90bc85,
  0x2fc48c850000f046f8209794d16ace73b208000340e2befbca72a15857cac15691b420800b9afc43457002e6bb5081580003c11038131f317238563e8675e1a400457be0b70a0365e49948b16ca434,
  0x19c66b86a8de07d2176e048466a88e001a476c8f000110380d07c57028131f33c2087b081344f03a0b9d9238287707211d4a6a806048852380003411038570287b19c66b86a8de07d21758048906a88e,
  0x1f6a2260d62ec00bf34f23e0b24e081ac6f5a60c31c980005d1820882c9323c000441f04c7ccf082c048e8bf004d1420bc8e0000f034110381f04c7ccf0821ec2015c0a23af90c02fbed3d5082e7648f,
  0xbcccc33c0915cdc2ec000340e159b4054dc0001103425bc94d4fc37d314f01c023d92a05ccf0001102c0d460cc3a41ac54d3874cc002ed8dccc0000d02c0e0442c0aca8c686661b2015945030d5b86a8,
  0x394000340b0440e0940c2381f080132ec7ccf0820b02b2a31ac0409c80575162f06cd5350d6c01f30b6f26aaf30d4cc5494a018dc000801c9803300003c110347ccf0820af17d3af90c02fbecbb69174,
  0x98e50000e0340b0442c0ac350e5486a83d049ae3d8183a6e5c561d3b8000440d548e75a802ce924214143b400bd15639c00034110380b0302c15e2f05700548350e426521aa0f41c6b9b50606719aaa,
  0x7c2004cbb1f33c2082c0ac7bc074e03025370e5bcccfbc9485243513c4d009ac060174922fc015201b5fb8837065af33c000440c2381f080132ec7ccf0820ac7bc07173314a018e5619743e8ed0d4ee,
  0x784560c1321c8000440d0280c15820002f4bf18907c0004c13000130801f72c723306e44d8a19c0601da004c000440b0342004f17cf07c07c822382b2eccf460e906b1534c028754907c000341102c8e,
  0x1746317c1f2035901420703551caf8c18bb33c00bd302a20bb0002004c5d17d131c8bb1c8000381318c5f2088e4f03a0baa82ec00bd2fca1c8e0000e0c02faa13d0b882000110341318c5f1842b0b186,
  0xbcf2da40a71aa80602eb950b10c418f4f111cf40001102c2c619323bc19070ca3c800b9aed424ef0001318c5f1876b0ac2c784ee0000fbe2ff238ed0000b37140060e5002fcc2a67370000381103c13,
  0x3c1317c61be08e2ec9011de22481d14c530030ac45973d4000441318c5f07d133d0060118aa7465395838bc723b4e50001317cf46018820cf4000110380b04c6317c1f44c5d33ce58bced1c8053b830,
  0x4c6317c61420c784e0b37d080000b04c5f1860cb1ce042000bf30aa31070000e044302a31a04c5d018631844611f5f0bb584caa8dbb203bc355142a366a4b20d640400798ea0b8fa00043104d83e000,
  0x3e2e24e419110c270c37d193c0b8f2000110380b33c13184e517d1319cf51746a6280618c1f14c72014ee0c02f3e0fa4063b41cf2883690240a711c0aa01807012951c7151082f8bdb19f136c530000b,
  0x186307cf20d05424b5f0b8340000b1505a30819420fa15000c2a6c3e8002f8060d092d7c2e0d0000340e1505a1623d309ed11c900d0f956830674bdb19f136c34000f8238f2150478f4f20000b0440e,
  0x14c8333c13184e517d1319cf51a98a0186307c92d7d391c83c0f40546c2bb2ac831c530000e0341104c5d18c5f07c61239e12404a12d544caa8014560284a0005320ccf04c613945f44c673d45d1a98a,
  0x3d43412af80c02f3e0a8c6872aa0530140a2fb69b3b20365450d00003c343941317d131a98a0186718c6114c54be08a241e114c000381102c131746317c1f1c8053b83010932aa0c2028193bc5400034,
  0x25c000acee240bf7f5f225c92002edc468322800114400b6f11140013045238450000b128540645a002ed97c540001102c0a030ef1281914c00bb7119704a0000f038113941317d1319c6307c61174cf,
  0xc697705c1671c0967b20514d5260d63c80012042238cf0000b0441317d8020c0616861398cc308d8064fa68c1622b0d25c970000b0380d3081a360131843c0f5087b4be0ac31678923e24f2f6047c4db,
  0x4c5f62913194021848e2ec4511845002f4a2445000110381318c5f07d13394671a98a018346008314c5a0944525ccf100f2bc6a80b8340000e02c1104c5f60083168253306318440b89390f2f1064a8,
  0x2ed464e50001317ccf0d002184e618c1f1c8053b84314d0b4b42b14c000380b044340081317c613987218c1f014a8c685d01d8a44c651a82e799e5aa03b1180a46edec8145354d935a0b14c000d007,
  0x64340081317c613987218c1f0145d01d8a44c651a86eda409029c4396a86fc2e8f50b11d07105013050828a1183cc42880002c1318c5f1861382cdf420003d4c4b0df5375010000d039b0811f136cf5,
  0x1501705aa41140914c00b99111140004c6317c610c0320b5e14f02c0c80003c1318c5f07c610d00239845be0720c00414c340000f116f80d00214ca20ad4c874530000b0340f0440e116f814c2f6c01a,
  0x2c08a070672a900794cb3febe1c800b9a33150000380b044ee0d2e004c5d17d8044c6520ccc2a31a18c1f1845333c40b89390b83d0676ed610ac8023516a435498358530000b038115863e5704e064fa,
  0x18c5f07d13186e0174e6600651c8f419cf233ca55855c228051343c14f600ac530001102c0e0d2e004c5d17d8044c6520c61398cc18c033b82f14c2b150a9d8009028417644b710ad42e3b06017058cf,
  0x14ef80d01317d802ec5d8f085cfc34003029a485000110380d02c5304c5f3b62f0d06307d130200462930440202146a1941a049c21c8000383404c6317c1f44c32b8053174086018a194530000e0d013,
  0x184e314c72113463e8850641c4ad773280219c0c621c6174980001104c631850c0240a71085001221c872000f3074481c800c299a14c000441317c533b62f1c834200dc68f0d4881d33c340000f0440e,
  0x34832001318c61be098215223cd3f12448d2deb24148550a2cb91801001088850032ccb4a20000f0440e262f82001317c44d18858beff4d179ca50e4dc061943e0d43d520850000b0440e20c8004c63,
  0xc2a9432c00214322001317c924f0c40b36224800bb6f4a04c40000b034853b880290180c88304c6317c610b83bd89e1260e60ac0400ca934c92420c5824de85092000322f89224800bd28a2600003c11,
  0x3e042235eb24800bd18f33000b9b0a9f4cb0000b0440e034922142f200a40603220c1318c5f187627a8cb5d0e60ac46010654d8a908009009aa4924f070213e0aa19cfd330aa00004082beaf0d033000,
  0x2b5b71943d0aaa42a80002c0e044d504c63186a8a888f358aa000852001318c61248f10ac2c7a8920000b044850c8832003404c6317c612482f2a82e0b13da48a932c040240a01865089e73307c1b08a,
  0xb805600804a64d00000b03411038d52143220c1318c5f184e60080343ae01141823c166a0d66dc1e0710a3400056d5a010cb00011214322a31a20c1318c5f1842b2b320514aa030d9b20d6256ce175a4,
  0x2142f340920c88004c631876ea48460240a6a9c4b8421020049393d0f4460000b044850c81318cd04d02fa494202804b84d0000110380d248850c8a8c681318c5f1842b2b1e1c802f1054532cd017532,
  0x710180b93c248416841605d3d79c04088830d2a4b9006b83602cc5d12c553f1a82281c1f0d212c000d01317cd05d46c34000b9aed9ecd00009204c6317caa118980a13c020650f43e1180002c110380d,
  0x6c0f0731c4064473c441684169d87c1b08a0cc0002c11214322001318c61248460b82c0cd3c4f692104040240a089e73406512c4e8823d00b66118000440b0380d118850cc2c0ca92024800281318c61,
  0x383311883200e32143204c634f10b0bc42a48f07300a11ea83c45d1048aaa867138000cc8504c6317c610c42f7844b000110380b0344604c612008314c850c83418c2e0b0334f13d42e92004420240a,
  0x17e92d8009009c46201819cf2169e750a4f120f825cd80f83d0f8000440b0384604c612008314c4e764850cb600083318ea81758838c6716a92025c405817196e13c8ee10897362550f45a0000b03411,
  0x600341b03e18ca701420175c0d56f8c18bb11800bd3026303e0001318c61200850cc3e0acaa7a8330000b0444b21432a483e0283e0000e0440b034850c83304c63aa05db844e7644620c8038c6518453,
  0x146816edf0816d136a82a47d1bc0762832000130c8130000e17c630d03329d801746c0f805080460c84baa0820b93c0c8000383304c5f600341b03e18ca701420174320b2a812c000440e03c3304c5f,
  0x4f02e0b4324d03b0cc3417860609db224340000d04c334f02e0b4324d03bdad6bdd4742256d77003120472dd5c0161db7c310d000170665ac33000280c85c1996b0c80003413038bb240286036b29de1,
  0x34344f02e0b43228b6b180785ad6dd38032dc05b7c200c4101f4080f84601e1d39d3f0f74c6b8f605c080000e034114c0a5d313f11800bb65e0f80004c0d0440bcc06fcbd911591802009064e502000,
  0x690081958a289d9cbd1b220cf01db073114064320000802000034130380f022f90bc30b7ea5041806906b1743372c1f1b4055b008002fb180100000e4f36b0b42e0d008aa020004052dc08000130440e,
  0x298a0d02e7651b220cf01db07313a06467219147bee30f4166b83e0001342ccf3c047141e30d00003c0e034130bea5be410690081946bcc03242ccf3c047141e30c80003c130440e0340b0bea5be410,
  0x1180004c7c5b88a2184377c4b0017142c7c1088a1180003c0e034130bea5be4106900819065b7c04528323983e1fd711f0865c3782a760105d977c320001103c0d02c130394a0bea5be4106900819692,
  0x440b03c130340e0c82fa96f9041a402064196920286b1fc460bae1940667b16e5c086019711180002c0f04c0d038110bea51aef9041a4020643987f0cb09196920284612c8b01b60940b3157553c307,
  0x6900819065a480a026df0c801015e73998e35c661aef368d6e0fb100670e2a4060d0e5bc8250c800c466d0f80002c0f04c0d038110bea5be410690081969202832119cb6283ec40062a4a3c39a30c800,
  0x13ab7ae0c80d00034502af04e0000d0381302db0b7c4b304c7b160c3804b0000b82cdf38202854c312c00034131043da9def19c460001102c0d04edfa48bd2f8f50f80003c0e04c0d02c110bea5be410,
  0xb8c3e0001102c0d04e9202adfa9c412a402622750103e0001103c0b03813034320bea5176f9041a4020643985ca480902adf79c6507d8a010340b9d92211b008cf6c1cc065140f8466b81712ea619ea7,
  0x1943e10843a480ab7c46025e70b85542c880100212e2004aa613800c092912c0046c4076440000f7012e10b88d77846000110340b04c0ea480902adf79db0730196dc3e19def2283f0f5d96b8d805886,
  0x14b70d00003c0b0381104c0d022f90be92b7ea50240a041a4194640c85c175e7398341fc3e10c4211840012e11544e2201400aa6880320001102c0f03813034340bea51fc32176f9041a4020643985c,
  0x20300b53c020000441302c0d020324f36b2882e76434b7c3e1003102758b780310c5c198462f01acc32f34c08003119b846000135bcb21ac7076c430000e0359e15c5605440000131e4642c83e00001,
  0x7643a160314ff4b328ae025d8678544302968c21c370f074320185c16ee40886a1b9b807400c2afcd3f10cf1680c80048899134310000f04c0d04408be13c28b2eb7d183a714488991342e0000802000,
  0xd0b68f035cfcb84280608800020115e41d0000f02c0e04c0d04408be0af4d13cdac3a0b81da4aa50240ad4c10bac28bb1a6171e70200003c0e044130342e022f8dac344f03f014014d16ace73b28b2e,
  0x2c080441303b292bef8b7c22113464390c8beff0a1520180743cf90641c0dc520e0c23280c09415bc54900756b8c7c239e30429d71829000080d43d520280000f0440803af8488f31c93f0d8490134b,
  0x19c6661eaa874370b000074080ac2b0001d0202c0a4000741108b1a08800074a80880007411037290a4f30896a15f390740003c1d02011034290c436ca6f813451520b64d4a20172e158290000f0740d,
  0x34080440e0a42b04c1d0802d6b8180b0251591834d863a4b21aee0aa0078745e1c4ecc57170b0000441d0b4250baf2094000a532bcc2e00013074110216f0b1860b0000340e04c290ac0844194080bc,
  0x3413074110202b02c29039862c96f1ac2e0b2df0bd4900809081ac060d3058179d06c5204f0d406d7c376bc19b887b1e8d85ac871cc5eab4980c4ce346ba0c40004c0dae2bf3f831002e65f42e0000b,
  0x440804c0d0ac2902c31618b25bc6b0b82cb7c2f52402024206b01834c179cc71b8432315f7800df0c80002c2903413074110202b618b25bc6b0b82cb7c2f52402024206b01834d4813df4804de0c800,
  0xa8879704363603712654b8c322fcbe81e103682e0000e02c290ac1d0440804c0d0c5862c96f1ac2e0b2df0bd4900809081ac060d305e731c6a21e46c059c19d087884755e0322fcbe81e10368360001d,
  0x802f0b148524350bb201599444145008d5351f3359ac060179d0681aaa4080000741104c0d02c290ac0e0202cb7c2f5204f0d54908009619ac5bcb20606b1b02e008d39d017058313d9529cc191c487,
  0xa9c671a9c90c8000880e0200b0442b0a42c1150e05818c81453542031960010373bd630642e120422b9a9358d97dc310000b0641c3282e000290ac20004053182c0001d0200e088110a40b034130aedf,
  0xe0ac1d8f99f0b43f000380e83e0000d038136c9b31ac3a002e6bb6560e00002c11074290202b3542c7dcd924df30b5610dda9125540d4b87e0c70d80003c1d0380803413be42f0c2e06c0100dda4,
  0x5b0420001102c0e0742b0a445438163bc193282106032d542e6a449553071002d2b43a4c54ac246d5b0400001102c0e0ac291150e058ef064cad5418b80404c45d0e0400001d04c0d52a6b1b4866e040,
  0xc8145080043bc190b8ca084320d8d60f83f0dc40108d90d800044130343232b55109b812867108000740e034131082db806b1bdbd108000201d0ac29520e80d7073004216c5ea92d01a8420014ac246d,
  0x7ae12cc3e0cc5ed03410c4000880b0200e034132b418c81453283f08437688e80b83e101c87246f1000002c110ac293546719ae1365f7b40c010000bb7118d83f000220380b020110c42c1150e05818,
  0x1a2de008011a8670603e10021a91c70d439064ef0115f10800bb70245840000110ac2902c0c05c164c5c75c019018360f800b99120d800044290381d0b10e114160c436560ab0c02d0984c2b63c10027,
  0x4f2051494254d6081ac10ca44300c36402a742e43dad0115811c4c57cb6809fc0e42f286cc10c00c2a4410c000a42b0440b080681aade004426b2a14300c218733300643c19070ca108000ac0802c29,
  0x6800201cc62e405064361380002c080ac18108463bc19328ae08402b94370e5af1180004c0d02c290202b061b808004018c600402d9ee5101411183908479196a411800c099611800088110ac290201d,
  0x3bc420000b04c0d0740e0ac29044d5a942faa1f7364420000b0441d0a42b354300b5f77cc930f800088080442b0a720514d60804210c4603017059311380431ae1004331a4661903e0cc000a42b02c20,
  0x11821365f7802f90bc30a9410139b81a06a8220c26c500000d04c6b1bdbd13800bf1251180002c0d04c5c1a4665c0063bc190b8ca7250c0844300022020130380d02f205143e1085c1a4665c1c801819,
  0x1400003413329b61ac6f1761a7240608cef14c0008808074110ac290c4430cf20514200100631958142e10096ace8d91dac816c50000220200b0442b0a40f0740e04c0d430180c433c8145354c600840,
  0xa40b0441d6cda4042f91e0600e00c0c4c60e8b6008188f04b5b740d043a0030a9143a0000d038130c4500e1b30e86b1bc5d0ba1a3bc060e00002c13034310cc42140ef0642e328534302319c18139b8,
  0x38220202b0a4110743a0c4330e00cc81451403e6b81808004018c6560025a87611b3a14c0002c11038290f8d516c5c23ea8140000340e04c2c081b3690601dc3a0117f5d94a1b43a0000f0340e04c2b,
  0xa40b0b320514310e00c0e8330f9ae05c16140530d848064540c4000341319c6a724540000b038110882b0200d04c290b03a0c433c81450f838031ae05836061a00096058c37122a76a5ce070480000b,
  0x15431618090b06b1b0585b0792b2de2d40216800b997e160000740fbe4570001d044080c5860b1135d1751b0550000b060530002b0a5ac1200002011075860e8000440a0e000044090cc00020220440e,
  0x6e0166182c0816cc248186807160b01df555ff07010265745f0000d04db816c000200f0382907411156fbbe7750c5860282c0805a72d3a1b86d8696c01f41160775fc042ccb6d023c168000441d0202b,
  0x2c290ac110381d168310240a6b018157756e016beef96182c080b0d5461011761dc74b816b09b09c1c0900029076e12d889c1d6bc24610000804c0d02c2b0381107429157754e9cb168310240a6b018,
  0xadde184000a4b617c000a558060000285a157750c4331f0091f96b5b80f1e88199570024000aede03c0007411020290ac5a157750c586081cb4e85f0240201cc686804205765ac74028000200f04c0d,
  0x12c46060370e4120705a1841e672e3070000aea3184000adaf16800020390e400020370dc000a65202800154310cc38120530e82c082fbdd4571685b0580a0256cb8c791e97f0101817c470ec6102400,
  0x742d0b400074300c0000a40eaa0690000b064190000d038137206300009154310e04612c021798360875168000a6e112c000ac293184600055024600b0310e8580cc3812053080791e80f5fc020100a,
  0x380850000b37c83000260d42d0c0761f480270820002b7e0800002b7cc7d000290adf71d800020350d40015409180630c43a080bd2f8701c4db1c80004e061c40004e161c0000ad491a8000742609800,
  0x20883214870dc492208d2387313c900700015409180310e069098350c152360370b4630cc480808321490848c131c9f7e9f53749000029b1090002fc9008e002ed5408d00029aa8880002b7fc870000b,
  0xc43a0cc200706c1f07e608631e8195d86101018130472405f0bc1c0001d0bc2f0000d04c0ea949000055024600c4330e04814c3a0b0201601c168045fc7b60863178191a4300b4261a80245016b8c72,
  0xe04820c8521c5f0002b58c4600055024600c4381a45e6081c0e8ba20433120531cc5b05c900bc4c0806118c190582c1181817c0211c0a94c370ec8a060000100617ee40d4610000eb804c0005502460,
  0x4e17248002689c21c8700013814870000d04dbe200000a40e6a87e0001815409180310e069179820703a2e8810cc4814c7316c172402f13020184630d44fb904601c72b943717c76200c7118000c433,
  0x21c900bc76119480b1540ec9325ca00ec000a60225c000a5f924c000c4330e0481d89320c76000290ae0024c006081c0c43a2e88115409180631cc330e04814c80080c121c9224ce221c0004e0d24c00,
  0xec00070310e8ba15473024600cc38120530b020130901a42f1785b05c18d58041845a2041800055024600c4381a45e2402f0cc48060461f8870ec8339093060000a5f624c0006055024600c4381a45e,
  0x70310e8ba1cc330e04814c2c1786d220580dc722085f0b000070310e8ba154380b0201d03b12c045d97f1b43b000180b4301a81c0c43a2e8551cc09180330e04814c2c0805ed588916c5805c021869d,
  0x204462087613c832145a2989d248090002b8045a0000d04ea6118000b03b0602d228370c4330e04814c1c0e8ba15473b945b0c06a200202f4c0b08463742000013838460003b15409180630602d0c06a,
  0x2b788350001c0801a14c2c0c4000392b0b00002c1a0680004c0da9c2000009134510995e0700000403060030001361c18000310cc380e84814c5502460070ba1cc180c0260d43b18c2c16d8205c20,
  0x6903a194641204613c553ac5a17e08258611884313c000a42bb2062000113506100013b345f0001102cd51680008945154000aeca13c0002320120000240260c28550b81340699490680841dc620d43b,
  0x1d8270641a0787e16c80010161fd7643c3a16c00038299407e0000e035b01d80003a511c800024520e44100cb80dc3b9942d3108a1d03900013036df188000243100983b96490b43c0ee2015c2f24010,
  0x78000255413462310ad2280c1d1880104b2048905ae32100000c4f13c000244f0dc4114954134620e45b0b43e310ad22855030741203a5d80412c8122416b8c4f0000e28c81000110300c0006213072,
  0xc0004ecc1d80004ecb0e4000244f00c37104520e41c0785b188c00b4bd1d8c42b48a1840c1d0551203a5d80412c8122416b8c1e0001382876000095504d189832102d1c87609c1a0787e200041e988,
  0x1d8000243c1445f1900004ddf17c000a4b713c00078570bc90041a40e43b000e6600640e4000c02d1a81e0000300c000240313c1e0c4022fa2060ee5924180b43c2f43b15c2f0e45f041a4194461d8eb,
  0x31a85f0bc5f0005014000024500bc4d55050000090c4030805f2401a14c3d4a8331210c1541b1d8ca030505d0101dc6015c84de0b81400000c500e4101dc57213782e05000008074b421000044d6,
  0x1349016c5f6903900c002405f1837817c0004da517c00024500dc030ec282101e060a501c180000900c3b078641405f0f434210870603a01c89140000380d44089000135bc870002b39c84000290d034,
  0x6034140030e4900b4ad0e86819c48610550f8bd1845b17c0004ec116c000244d145541400002428230911e0350e40000c87060670600004cbc0600000c030000900c1e0ec4f14028210371481801554,
  0xb8d6e21815000290ad3109000028300bc9000c786903a12055230ad1845b07894078000aec007800060030e434140900b4ad0305f078c41cc752e82418d821907a0081a0dd76028040280004ddd19000,
  0x181f5c07f23db71d803000090540a0c02f240031e03b060015e04a065a40e8ef0101e0f0721f827078000241e0f40a0c02f24003244460f0786903a120551683b060015e08c0306105e084307605424,
  0x601a14cca0fc1e4304906c2e2b8ef0083b060000a4cb0ec000390e07800035a10600003456054000240a02800044440280000c180282f0c03b24001230911e1a45e03a1205516815128193bc0407843,
  0xecef0b82a430541385310863200951ec7c0f29e0c02611c591403d0a800035a70f4000a6ce0f000044d90ec0000c3a0541bb8c431b06d334040d8190b82a3705414c800d8000384506c000243c14452,
  0x1a4371d82d0a8230002b67c2a0002709c000243609cca0a81c0b053084540c8200a0370f0270000d6c43c000030e81510c2a010060ec570bc302406b0401f0a800024282e03b000030e8430d82712055,
  0x782a054000283a0601509c230782a070193bc0412c5c1996ed201c000090e81809c2307853070ca084540c8310a0370f01c0001dd1c2a000030e8481541510c4b010ef0642e3290c08c531504e22042,
  0xd460270000500427004000ac2992c270004c08c300d023000130380d9c823000130380d6cc21000031ada4070100d05707c0004cb20700000c0a0e81507034014570bc302406b0405d07dcb10f48,
  0x1d0630641a4501a00014048400480000c380340f18815d6c6d1b975160461dc60049710700407000038b3070000bc5003c000241507c2108c330e001188270704d1441a099900340f0080d0000d34c0d,
  0x241a40400d000030280d05412084181ac5d0e43b2eb484e82a01c1e04800024280340f188330701213cae0101939412000030e00d03c15008121186fa741a2e812000030340f188151b1752d44b0117f,
  0x174394e8120000d00c0903c2f0c041240101ac6f8680601c8d880ea11c1201c0004de3048000a53204000014050000c0341e2241606c34014301f8050000d0300c0000d00c2503c000540d03c1215c30,
  0xd03c09030031205516861014075207d134761880104821090151b16c1947a22d7101801000090340f030030141208407120551845a1f4760906a0082872d3a1b868dd4350540003c0301c6a0086b,
  0xd35b1606d020000240f00c050280c5204d188341a80700b5b1b748161750a87720571010070000701c000140772d3a44c7301c00014030046b1b0585d56c2d4790180700008074112b006000010e805,
  0x8845d18c081a8be2f4711c0db05000039c004c00039c6048000240c03c03014010206a008071784b5204d188040d0281b46e5d57f118731d01402ae50dc0a000137bc0a0000903c0500c071754813462,
  0x14090300303c0d05007040820285e12d481346201221174632141220e1227c08058342e86cb8c521a802234470a15230c53239fa7d4dd0600008b1b054000240f0300301401028071784b5204d18804,
  0x140d0300903c03061481346201c5e12cc10285d048160d0ba1b2e3148040206a0088d11c140408288463214838489f06453238dd2782005c28118e3419044163005c00896298a0b1068000a5fb06400,
  0x5c1b3ec1c038010000eaec0e000010140903c0d00c0c0200a01c5d1781205948134620d0ba1b2e31484b0106a0088d11c28548ce32414040828846321483848c30f81501ad6b5503070000ae0306c00,
  0x773401000004020080004631008000040500c0d0300903c281a948134620d0071745e0400612c0402002028ba884121b07918c5305813b8c5223447239520503e2081520c85848c327c18304193841a,
  0x200405690010000400490004000042f0040000803cd802000040340304003000010c00400002010020000b]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.refute 10 10 1023 63 1272 82 0x4000003d4000000b50000016d4000000f500000039c000000b500000035400654f74c000003d5000000f54000003dd000000b54000003dd000000b74000003d5fffe004000000000040002000000002000bffe40200580000ff7cc0300400000fff010000000000e79ecbe77f7bb4a73bbc8a3ffd3b00ffbfd8e3df57200000000000000000000010000000020000000810f7cd24410204c2000eee660c26020007deb68c2700000fdee61e0e004003d316cc2000000feeee1e0e40000fcaee9d06000009fbffffffffffffffffffffff7fdfffefffffff000a00000000040008000000000000000ac4c405ae986188000000000000000a2e0002961871fe000000000000000b79f000000000001f9f0000000000000000000000000f9ad5a3c020a00c009c4384857c8ffffffffffffffacff7fdfefbfff84df6bc70e95ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
