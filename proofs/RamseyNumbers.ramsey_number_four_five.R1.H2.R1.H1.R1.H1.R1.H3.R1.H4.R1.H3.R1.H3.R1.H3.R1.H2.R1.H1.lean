import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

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
  0x47d1f0039be37000039bbb2ec0039bcdaffbd51846000e6ef5bd400e6f94bfc00bfe4892000e6efccdafe92248002fdc02ff002fecdafdbfefd00336bf6febf800bf39bbf6fd0039bbf2fc0039bcdb36,
  0x4c531002ecc02ffbd51d47400e6f36bf2fe46b94000024600147c0601d2045c220851e46404e3400e6f36bf2fe46519002ecc02ffbd51e47800e6f36bfef545d17002ecc02fcbf92048000bb300bf2fe,
  0xcdb9bbd6ecbff00d775ed7f6093e4bd9b6792c00bff36d7764d7400bd79bd8f5d00300cdb5cd775c002ece6f5cd7000c02ecbf2fe9324c002ecc02d7e7400c02ffbb2f592f9c000270a0294c531002ec,
  0x4600147d200882347b940100b4651d0481aba1314c400481180893196c24519470cc325442c101374c400bf94751c00bfd4651800e739d9324b120450c960d825b15a5b002fe58760002ff581600035c,
  0x4beee4bc00bb39bbb52f0011f04821ba117020280a0009213509c28e724c4bc330a000bb12f4bc009211f04b944601c08e5b0914651c33d8d354dc2a4d4009202447c21048310c1365382bd8c0092002,
  0xce400ce39e00c014665404c11479180173900300bb25495000cdf39ce000cdb9bcdf38cdc00cdb9bcdf37002eed9056e7800c02ecbf2fe94f6400300bfeecbd652bb8004bef0bb4004beef4d400c0336,
  0x11f6d967210cc3e9614905c17002ff525490031ec7f20db400c731ddb000daf6ddac00bfb36daf6cdac00bf39bdaf6b003005ad6b003005a569003005b16c0039ece33947c1004a54464020111847814,
  0x39ed92ee15d691916c0691f06d3509c2405d4711d4be04030bf85e0817002fc4978200249e138100336e6e49e0a4900336e6f8192400bf94b52c00bf2fe9244700364bb8571916c4d76b09c24dbb6c,
  0x519200554500118ce40fd9066bb8574d417e782709004478225045c13945d9c0d5191705969003005a9410035dd981700364192ee15f9e5b16906c1ae511f5ac5c05f38044014604703c0f002ec50447,
  0x3005b5440039ed92ee15d405140c11d43002ec501400011803f64192ee15f9e951694641e4794550423e500b5114303141002ec50d43002ec511440033903f6419aee15d3505c270905c13945d9c0c,
  0xce40fd9064bb8574d417e78270911f50402015409511e0681e075195100d13917d9c16519410011fce40fd9064bb8574d417e7827091185041a0711de500b501434781e089195100d13917d9c1651941,
  0x92c451344e5c9440035cd782b0aa4b1144d1397250c00bc44850400ce40fb99404700f002f5bfd1c470009278350000ce40fd92ee15d3505f9e09c2450403005195001e4780c480470544e51b6703c00,
  0x952d55e42a0ad889500092c451344e716d50024b1144b131c5950000b02d6224900303c17085b400c26da5b000bd6ffc9ed85ac00c97265a800d724bd7b1cc7445c7f205a400ce2d551400d735e0b42c,
  0x96659002fcbfad9c9c0003ed592c454d424514df51143bb54109ce0bc78bc70e73a2a4c740092c454d6ed5042709277e331c0026864543bc40092c454d6ed504270916c98d6d1cc74952d50035cd7a49,
  0x3392c4e134451ab845c03fe300014a4b117835cc39e100092c45148535d383002fc49124001350902703e4b116ed5065851781e1787e278a5a722c8d6a5ad4400c014671d4792607832c9f8218837,
  0x3b59d0bc39976619ccee3840021486778ed003383b4e0478e0003383b0df47f3700337cea590000f92c454d42451569bb54109f22c8d6a5ad4450e58e078596528490040178c4ff9f19928002fc4ef9f,
  0xcff3d00300cdb3acfb3a002ece6f3dce80017e61000390d97197400d735e090310c3833b800c02ffbb2f514c5f9485f0011903ed592c454d424514e14a337512ed50427382f15a722c8d6a5ac4d13943,
  0x1d4766233e002f5bfd2fbfafcbb30094eef0a82b5fc649485709c24adf3ee16696088dcf8001c07172785002febf2ecc02535fc64208731ca73621d11fb3e0012f0b830986ef09ef0504555eef00033a,
  0x1543494a53cf85719303c17087d742d076cc796ce86b7e8c829cc791f9d1cf8004beef09fa27247fe8c000c02e63193237a2003a01f4b8b8ba1000701ec7d9a5d72088683fa00012fbbc2b0a824cf870,
  0x7d71f1c0751da49c81c5749dec787223f6c60b67c7c00144645e7200033a4beef09f3f09303c1708d0b41db31ec7d6cc83a1c871f0033a4bef5bfefebf2ecc002e0c2ef0ac2a09f3f0917f144685ed78,
  0xd076ed0b3eadd891c46f7457c001350933f62585231890013509c2420c9560f3f000701d4766233e002f5bb2ffc02610baf09485ecfb1fce8004bef5bfefebf2ecc035db7a61bbc270925294f6616457,
  0x5e4b02c4666f1ab800af4bc00d92ee15df54d76bcf4240a82b5f17f5c82f0e31ed9b6c80341db866d0b3eadd891c46f7457c000ba2a8b96af66001350ac2ad92ee15df5daf3d09064195735f31e0d36c,
  0xd9b204be00c8466a236ddb341adf42e4c701d476284a72a2154bc004d589cf741e4742e48751d9d2adc006279062400626eccdb8f62400c039be39890012fbd6ffbfafcbb30094e5215df5bbc270927e,
  0x6e8b52da26cf8001344e77b1f0002a0ac3867aef003621beb70024b115350916c95303c1708950004d6ed50427090751da5495000d735f5f000cea614d427cf424bbb641785915df55f2dec7e850bc44,
  0x37c320cc40a15796644e18896759320013509c24d7cec5001837d1d95932024df002fc4c9320013509c2451d4f3b0ec002fe53d4f0015c52cecd7c00bf95c570004d427bbe7e5e831c7d790b02d67837,
  0xd09322394f9f97a0c4df0cc406e9792d4b61344e7ae042b8c18749b1fe0b820cb26c00c0e610e0349a578208861646882e0f32cbd329f953c001f47b4d73e279320ac34661320009e1f47b4d4275e831,
  0x31ccf695a500362d8800e6f36bf2fecf91a38ce439527d88003bcf03c552cf8002087488f42a14009a5c91fa560012f4d4245a6ed50427c8b23c97265ad7c92f61cf74011455cea61950701ec7dadf03,
  0x1cc921f34287996aecc33204031db85a0004d4279597b0c4241fabae388388f667ca2b2c62c3996800168e50e3394e64fce6000f13c8ef5a1680007e0c6de4d42b09c246607cd8abb680af101a5e3800,
  0x5a000d735e0b42c92c4512c4c5c92f002614d427cf424bb73a4be4b5057c5a45511740d8722c8f25c996b26ede0a9430e0345e0685a16c98e641cf03c170826c004d4275eede0ac2aade56a15689c597,
  0xd5c001fc7e72ddf217560019d1c47f1fb4272ddfa14966561e75b2cd6f5ace800cb358cb000bfb36cb357cb000bf39bd5b2c0013509c2f0c57bcac004d4240a82bc17080024b1144b13172c1400caf2c,
  0x9ac005aee48ac3120c8d675d339328663290c93dd60005ac4b0d839a819d20c8d39b5774ce4ca199ca4324f566002febf2d9ca93d0039bcdafcbf966468e3390e54f4e4000ef3c0f1599660004b161d3,
  0x93563b669b6d8f0dc326eb5f3b0f63d800cb7039ac004d6ed5072bb557c92f61adf080916909f22c8f25c984c12f3dd012fceb56bc685215de5989139a6bd5d66002e0a90cf7796bd607c39a6b67435,
  0x20a735a0001f47b1c0b52d9eb810c1279a01ff31209d78845832df9cc400c0e0e82caccc40020c9e8909e0013509c249ddb02bcae7cf2d00269b6c37cd5bacd0b52db337af32cc58f0007d1ef2b4d427,
  0x83a6b0018fdd98f002ffcd98fdd58f002f5e6f7463c0026e614d427cf424bb64b5057c5a455bc12f11568d004b13361c8b23c97265af08b56b7cad661c07dc0f429af2ecbf303d98fcb7316ea0f0dc36,
  0x4d427091836088823dd7cc000bb93563c170932e1d87509dc5779d21188f1cb6760b2f0016dc256c11b67da777dab78a432e002eed90574d427090701ec7dc0dd77036cdb72172086209cc83e0b1e8cb,
  0x6f1b431735002eed90577d1e127f58002eed9057dc893ccf34ccb357d1e127f33000ac32a27cd4006f1b428773cd000a43326f1a6dccc52a215ccc00304c0b033200135092ed1caf45b6f35b046cc400,
  0x9272f1444b19367dbb705df30cc5cd2298410442cc8e461f7224e92d6334cd4bda4800a4292304c02f5fda4800bbb6415f3361c9adce90a47322edbc784c52a215cc800d63352ef326d373000accd627,
  0xcd400c5b115b70fc2b0ccd0001bf30c5800c4f14c5b1400135db024db427c844b11aee63c17cba63cc730ccc001cc7474b30000bd304c07f72f00168d9135daeee1645e63c1726e6109c249af2e1d476,
  0xc330a5b4711bf72dd000bbb6415d3509c247d3582a76c1184bdb7217c333c5334c3b0cc296d1c46fdcb730035dbd6ecbff0094b65b5c24cd7306442a0ad72dc800d76f5bb2ffc0252d96d70902c0b572,
  0xb340027f932a718dccbb2b32fd9135daeee05c276273d090b0c3b74d0791d9f6e79342e498219c661c5ce62c7c6322b0c4306d2e327495b8904438fa416cd8d10b62400b46d4411040013509c4612f33,
  0x42e46000701c46f89710002925a2eed9057166614d427092db8621ac84512609924f6d7da19db0a7b3467199d9b5000c63732ecacd909fc51898621ac489826493c4219dd2cd19c6676589000ae2bde4,
  0xa4968bb8591789b987732ecacd90574d58f05c2709189b530edd367ddd82de0711bf1062e23878a1b349519c667647c2498ce8a46b8ed12d1f6b491225400bd6ffbfafcc02ecb5e539490e3e90591a34,
  0x20e11b34005a2ee1645e9872fa4b644d76b63c1726c24d9f6eddf781cc741c9d2734511b0646262b1047125184a682a9d0004d4278ac83918300b994a957810441002749d42d9180024c9a8a18900318,
  0x6b8660f177254004d4240a82b5cb34002eed90571e87c735cc20b1400316bbb6415f34c51f62d2cdc4a238ac7ab3400c0c8220e1120485b5312002d27444d139d2b500012c4c74ad2003031fc7e8aced,
  0xdd367a658b3e9058ea3442ed100208c5a1ac3ad10030382208002ccb450bb3400bbb6415caa2b1f46b800a4968bb85917b6426e614d42709318cbf732b0bb25674db04612f33db735c86cdc5334cb6a5,
  0x3644d76bbb81709e2bb3608b444b1b064d9f6ea64303eb751c46fdd90562e7520ecd0023a8d10bdd8004d424cfd85dd400822ee4d41709c24b4733d9d821cb30b4400822eeb353505c27b47161c46f,
  0x5a3644d76bbb8591798f05c9b09c24255aeb3693cbb33d9f6e608731d07261249749cd0a85119093269776544224c00bbb6415d3505c27c507a1fc7c7386619202a4c46cd734646930036778a9328e93,
  0x2f4d0b71dfa1ecb800b477bb4400bfb36b477ab4400bf39bde6d100093a4968d9135daeee1645e63c1726e6109c24cbb33d9f6edc182a40731d072cbd84925d27342a144645dc42a9b323909500292,
  0x1789b98716c50511b064a6298002ee4d417d9eae0b0275dc420a82468764daf6ea619d204862144110ccf2c6b1a60004d42709177b84c76984210d9410c004d42409da168cb428da40c1941cc84abaae,
  0xdaf6eb477ddc33dd06edbce92cb8951c6ee05f6724c591789b09c24a62ae62da30b4b4695a4a4e990c3320013509c2c0a98b63471dc6ae00168d9135daf6eb477ddc33dd06edbce92cb8951c493bb859,
  0xdaf6eb477ddc33dd06edbce92cbb101bc93bb85917a6109c2468b32cbda60bc315fc749d2b133e74003644d76bdbad1df770cf741bb6f3cb86f1c6ee05f6709eae62d8c0b5895fdce1917f00168d9135,
  0xdbb70bb817d9c9524e9215c5917a6109c24686982c4a22c2ae785a468c300b8c25fe9800168d9135daf6eb477ddc33dd06edbce92cbaee05f672549315c5909c247d3109d0bb687329d00025568d9135,
  0xdb8246982f0c57f10c00a6168bb85917a61cbf644d76bdbad1df770cf741bb6f3a4b2e2546f1c417d9c9326f16c50511b0641044100135090731d04110c2c0b594694310c225d9841002745a3644d76b,
  0x9d000315bccac671999469400308c57fd940009524e925a3644d6d1daeee15c591781798427cf424bb6f3d0767dbb70df72e1c674a632f106ae62c2d10cbb7857f28a191040029ca86a57f003644d76b,
  0x1789b9853509c2424c951076c1184bdb7349e1e9cd7219dca32d0b569674a61a66ac3e10400d913509c240bc31cad7819c359edec0f8cfa6aa52631462e980013509ea46f0711fc7e0c5923b60f8a094,
  0x5c24ccf67dba9aa45870a9ae0c5b38a000bbb6415d3505c2422089ad5cc328cb8ac7a26498ccf31d9c956cc310c18a28c004d4270b02a644950022c8a08924c0022c90245d724000a4968bbb6415c59,
  0x684930009328eeed90574d417bb628a4618879f61bc4bbd2f386000a613509c242c4b8861a1c509f8ac8d8c2101ce18002eed905732cba7d298002eed9057d9f6812f6a7db162c618a4400d9135daeee,
  0xd60515c8466b00030aeed90577d0c531935daf3d8b22e69741dbb58d087185b3f8580031b644d4270936c1184bdb734cd721695a500090bbb6415d3505c2709093cbe182d4ca7d0b87c321db76cd9f58,
  0x9c24309f485b2f2d4b8695f0d9f21db36d69400106925a2ee1645e26e6124cc2d90577d13509c246b1a5d61e1684a269400106925a2ee1645e26e6124cc2d90577d0c54d427090b52e1ac685f00b02d,
  0x2c4b8d0da16b49f0c4307934561c67198717387c8ae1a23083919e400298bbb6415d3509c24db04612f6dcd1f680b35c84b12e066a01b15dc2f0f1956b000106925a2ee1645e26e6124c90d90574d417,
  0x1c98328c0088eb1232180013509c24685adb6c311c87461ccc1c4cc0035dbd6ffbfafcbb300ac6db94e5215f65b5eb2744ae3305dabe8020c2e918cc002ee4d417d9f69dab64daf6ecf741a609009c24,
  0xaeb12a1a36ce73789ac410fa43a3542d129150b000ad2ba256b0004d4270bc315e1b3108cc001a510568bb85917a6124292d9135dac5705c9b09c24a60a36b367dbb69da9e47d8511b064330b68606f,
  0x4d4240a82b68db39cca927d048c2c3d18fa438738d61ad2cf9d2b48d250400168bb93505f67da441dab64daf6e28c5917a61242928b08d231d7225a526c9315c247d1f630c5133187a98711bf101f02a,
  0x7a7342a6a6b882f28c0028c415a2ee1645e98490a4a2c2348c75c896949b24f644d76b05c27cf424d0767dbb69da90bd0d0460d871cb300bc51b89782a44268d04000711f22e31d04a9aa50c5040006f,
  0x8b1f42308d2271bc6b19dcc46d05e1d08a2411de1446c192db7c1ef20cb72a2c1104004d427090731de94864950ad7f410001184b7a446001a510568bb85917a6124292d905726ca38b08d4104612df6,
  0x784a67f9fd3390b002fdc05040039bbf336bfa5028c0092f582ac9b0008cbe08c002ffcd88cbdc8c002f5e6ef623000e6effbd73693c46002614d427cf49b5a2eed905e16457a484124093694a3cbcbb,
  0x2421c5a0004d42a28f02412d1df76bdc04615e4bbb6f309d68dfb71bd2ad6361f20968001350a8274398d254942587184d68001350a827c0ca62890e63495250961c613448001c874ac50e0004628c57,
  0x1066109c24144641950b324bc68da10b02a5dc42449685e490144004d427093422c5a6dfcc3e018d654732422784a93240004d42411af9231a30a827684a3c0904b477d5a0b669b7edff80635951c873,
  0x144a3c093541046be48c15c5917a4bcf7411066109c24d0b43241e1298a229604684bf240004d427090c92f1a36842a448b0d15a4cc03063495648982400028f024d504b477d11af92305917a4bcf741,
  0x1b88fcac900ad4f0e03465cc30013509cdf5e57a10090002f5bfed823c00106614d42411a4bbe45e1648c26c519ac8aa40be2fcbc7f4510008a23c8e75c8a0004628c571664b10451241f47d8c914400,
  0xb52d9eb42c0014535db024c7ada1ee61db427c847d72070c0e77cf6ed9add722af2156f0d008620af4caf4283e0bcbcb532cb627a089e87f0b5a0228001f47b1c0514d76c0936d09f219844c1784e,
  0x228a02b4ab30e545b2ee5b4751d912178750013509249d936cc7827ccdc5997200ad12000701ec7d830c3000514d76c0936d09f21c7841986da9dc7d30c8a164691a2ee23f2bbc10b6ada833837b888a,
  0x902c0b572694004d76c0936d09f21c7a6112c681354fc9c655cc2d0af205a0000c9785dc381017a53c00dc84b135d1448004d76c0936d09f21c7ad55b263bb96d178731d1122280014535db024c7841,
  0xc8722c8f1e44855bc325c996b5a1a569af1448001448a1bc711d535db024c782744b6dc8722c8f25c996bbc0555a1a5cd261cad9d104731d1de3989174c59ca0e4ca53d0cc32b70ab9dda842da600135,
  0x35cdd36e3b900d235c001f099665500012549400bfb9bcdafc4951a3bcf154125002fc38ce5495250029ca8f6271400bf883235996807cd5eb415859cf96e588f3698001448a1bc711d535db024db427,
  0x17aeebc06e9872b23c6f1c475c78415e6e10a82b0e034bbedf60178294cd324c56dcbe33dee2d5ab2b5a6714334969b541da348f93fa3e8fcdc900d835c0035e3d440fd8fd068ea3b348d2000fa8ea39,
  0x138852188b2d2bd874be7b800bfafc89622164581597172a6f5ead9168731d08b1021db85b82f84d2d2bd790005add7001350936d09f21c7a776acb5374004485113935db024db427c844c22b851d073,
  0xb5755c84e131c95e873101d32208b65575002258884d12dc95e8731d0405d460195ff2d2262fa1d2208b65575001d7ca329791ee0b02d7bc4b5e8405d72a790005c970169ef0022588977675b86444d,
  0x792835eee20c4307b82c0b4406d9762f8561821d5d68a5c88d50cb4131da7e8635d4008962292ee16e04d139432d204674be22e1d7b800889d70902e0bc380dde45d6e1675911348522dd3790008882c,
  0x74f28ca6280008822e9b848000902c0b5721304e1c4706b2052d2252ae221f2e4792c3102836d9762f856875fa2346376976000300ba8d7bc00d70711c1acd78245a722c8f25c9a4b114ac2be228947c,
  0x2d2c38b626234be89d760002d0b0711c1ac7bdd7092055c8b51384c724731d17631628660838ac408b9b52ca2088cab5d8000e037b78aba769c2ca2e0028d5e8388ac00bfafc75c7cb9031102d9caa12,
  0x75dd3ca3294f4fa2f9fd7f0563e80092d983e901b1d009010a8e8d43463b3e80092ecc402444190a8e8d43463b66000bfafc1c4706b1ef75d761344b7262b1cc74102d9180655e038b78abb72841f0b3,
  0x5a722c8f25c99d70e02f675912188512dde246e474cfa161773e800d735e09169c8b23c972675c380bd9d64486215ac7be4b8ad79b784d138ab815de7b8b4244c53e87ca7e2120cb2881000024b1384d,
  0x815de2d0b5245bf314fa879ba2c9fc541d31605777083664e43e800d710092c4b6b2052d42f7bcb46fcc5d78245a722c8f25c99d70e19d644862acfa1f221404b23e800a7e2020d010035c92c4cd7824,
  0x3c19920d0a2ae25b7a23d5cb23109987cf000221880b2428002447cd5d79b784d74c56165003bcf03c5523c000bfa60588f340000d71ac7bf5e09169c8b23c972675e4b0bc380dd9d644852190012c4c,
  0x5d8fa5ed78b8831bc4743c0f00035c1c4706b24b1175e1ccf00ad43b85502adb62d8b22f9a642a241f0c5d8ae5a8c590ceb4848f00015088c836647caec8dd5d50000b2312e087c4c542bb5400067491,
  0x266bc7ec91159d45d4001344e1aa70b803f2d8b2808b4496c4ae48354000d7052d782492c45e0c2f0c439b91731f04e66597b857d20d50428ab3e800d70711c1acd78245a722c8f25c99d792c455d5ef,
  0x5d4390ac366757a5c4914945d1a9d40fee120c996f8c542a1e2ad75001505dd755d400bfafcb91acb857520c8d7505d16c565e6d90a8336fa862d4c52c9fba74ab5d400428ab88cb231226b821e2d44c,
  0x3e88d175d3310000c0fa9c85d0fdd32208b659950e5750026e9c82a3e800d735e092f114c526b169c8b23c972675e4b114fa0c02eb907c5d69e65cab0ac36895b95e8b22ccc413229b049931000b91ac,
  0x15a86b643d0f4002749942a1e2ad0a000ac2be225d8001c47cb926a2b0af1cf626da722d84db08fa0035c1c470d78245a722c8f25c99d792c45bc4731d0c42b0af88ae11f04d139431a9e4773840c175,
  0x1c470d78245a722c8f25c99d792cf0148533102c0b5444bdc91cc743b97a0e03d6783d000711c1ac3e9766f8b42d6060f4c50f4005dae4429d9b103d245d40f400174560f5fb2c8aba743d002febf05b,
  0x2f8a5cf740cac6f1c4752b6802d43dab366d0c83d19c5370c57e863ae099360d5d1d060f4008d63a8e4d5354003e4fed1e3e8fcd841636b4cde3600013135a6c99768d23e4fe8fa3f360dc900dc0035c,
  0x418de002e3ab06339970b88373700023cb57ce802e8d00dd76aa07c20ddf74d9b244d8001121788f0e2611b8d74d42c600401444edb024db427c844c22b851d073bbd25c9c34b7c413342d326eebc1b7,
  0xd0f46378dc8ee38368d9b423a40c3d00116442d037000c9c4e133851d0731788fbb86e1bc719847c37083266206574339b46b8ab60dd70378d5344f04591090cd1002368e10c3c000424d18ecd100347,
  0x9ecaba12b60d0e6654d7000ad33a7b344004485113935db024db427c844c22b851d07317aeecf740bc06e9872b1bc711d71e104d70b02db7ca5334c9374ad0f57a100d8345df74c912359b655da22220,
  0x53f27196eebc31e9ec412adff2bc8ae14738b5f02d594283200b57a1d5da1d33dd032b1bc710ddb52f8d2ad21288343d18de8ee38364d2002248b766360003447c76483264d7336242c3667ccd7000d1,
  0x5e8757683d1a04e1788f9854fc9c6522b851d073bbaf0caf1e1067b280ab7fdf0a10af8b5942d4d266c91392b42face408fcb3e3c4351442241348000f468448511384c1788f1b935db024db427c8661,
  0x4d76c0936d09f219854fc9c6522b851c4d220c8d750d20003d1a1121444e1305e23c6e4d76c0936d09f219854fc9c6522b851ceeebc32b1bc41360cd324d2a1034348004d4274486e1444cdb024db721,
  0x752ef234dc0003d1a1121444e1305e23c6e4d76c0936d09f219854fc9c6522b851d073bbaf0cac6f1c475104d2b0eef368d8334c9375ff2bcd200083765d422c89654da0003d1a1121444e1305e23c6e,
  0x334c9375ff2bcdc0013509c2d0af20348001448a1d535db024db427c871e106611c46f4484c1784e1baee23f85caef01cc740f46853f27194d135cd245909371da36110294c990df02d43d0008f20cda,
  0x53f2b36083b8cf0368941fac3824c8360000e0345e0f0002ee14535cf7400f742d12edbcaf4c0f4637855db024db427c8661cac8f5a04d1a04b1d441839dab2510434dc360852120fb8cd03224736000,
  0x3680014535db024db427c8722c8e6112c68134d8c9f641572553f2675cd80005112c754d76c0936d09f21c78d25cc5e1b8d8728d8000511346812d35db024c78413443dc0c8a1d76d09f21986ee23c55,
  0x33dbf874cd2587eaf8fb002f4bef42d42c740c002188266d02000fce5cfc000fcbd736e58fc002ffe6f953f0003eb533e800bff363eb523e800bd79bd44fa000dad38da002ffcd8dad34da002f5e6f4c,
  0x9f2172b64c8b23c97265af270cc8c368fa3f33dd0342d12edbcaf4c0f4637b2bc78d13c14f139445cd023ecff66d9d2507e75903000ed2149174cff00342bd399d534fbeb9ad5503820fb3fecb8d8d0,
  0xc78413443d2287572903165050a838a2980b8a8038c401f8b5682a320ce5002fecdb9bbf106468e33953b38c00bf8ef3c5525856304106001cac9d7a408405e44e3fd9b674941f9d6414004d76c0936d,
  0x3e9cb75902394002535666cfa00135db024db427c8722c8f25c996b230da3e8fccf740d0b44bb6f2bd303d18decad9dbc4863fcfb36800d90514d76c0936d09f21c8b23c97265af270c83315661cacd8,
  0x1e47e4d76c0936d09f219872bc78d167485246d474c5e5ccda368004d76c0931e694401326e3ec00360514d76c0931e104d10f48a1d76d09f21c8b2398727d9055c972bc996b0cce51312fc21733687e,
  0xdb427c8661cace5b476b3631e104d10f70322875dbf7c0cc32dc77e8247e3682a0ac38cd0fba2a80131c9334c92d6e371483368001344e5c8fb0008a1f935db024db427c8661cacfb644da408da0008a,
  0x1d44c1784e5e42c421954288920dd442800c0d9b83c37a2a802d50a00085245d342000368d814535db024c78413443dc0c75db427c86610a838cd28ab8a80130cd2d5cab8d2520e0f40c0014535db024,
  0xb8cfa248cd6760c0b0ab9e4da001033693d14535db024db427c8661cacd822875c8b23c787e1e50a5cda50d99d40885422d4ca725ca326428001448a1f90336935db024db427c8661cacd8c78413443d,
  0x6accd368003b481218e47350a001cb6447e40c0036051228754d76c0936d09f21c7a6140cda72e671f84c645a53680040cda14535db024db427c8661cacd8c78413443dc0c8a1d50ab89df0dc8521195,
  0x3600036855bb8e515c661a4d814535db024c78413443dc0e61b8a100bf66371f637000394d814535db024c78413448a1d76d09f21c8b239872b3696b23c5e16457cd1a540d6a4299d1fac3d99aea61f6,
  0x2eed9057c0c7936884372af83a0f2e8da00303234dc2fcce81cdc00280a28cd2d71237000bbb6415ed474082368001448a1d535db024c7827360e5368551b866bbb34694573707e1e5919d483211d0,
  0x5eef0d90661b83dc0c8a1d71e104da12cd2959d120479202e29ccad338827b211838d0348004d4271476c0936dc86615ec695e06e0f70322875c7841cd1a56490a6744236ae29c4ad338849dd0b844da,
  0x936d09f21c7841984d80c02ebc17bbbb641b86615cd21fae264cad33a779e1ec0f8b63682d0ad7912ced83e1120cd2003039ccda21a0f36800208839ce11494da000d80b93509c51db024db72198430,
  0xdb427c871e10661cf4691b84c1784e7448fbc34034742361790b0da336059e5761a4009eee32ac83880da0002a0e034a28cd3250136000caf346959d3b4e61b800154691bb141a4000f7031448a4d76c,
  0x1a04d745d972455bc16a2132b5acd753c69000d21448a1f07f0f56dc0c754d76c0936d09f21c784198469b6c95c38d19e4cd3267b82e0d0b89d9a4690030ac30d1000d21448a1f07f1e83d1d535db024,
  0x5b71e334dd2b4d1a02e22d70f1f9bfc446e674afc5491c5e08c60d200135db024db427c8722c8e6112c6813465c9f641556a53dd71a0001448a1d535db024db427c8722c8f1e106613487a1fc7c1a44b,
  0x6a0d2001350914450c5113b6cdb427c8722c8d6a5af3dd003dd08559872bbb6f2bd2f01a46822875c7841348d79dde942c626a3270cc62000ad816e2810af1f8be342aa8749135c004d424db427c872b,
  0x21211188001f2611f99d420e4164fa000da370e500303334c9834dc0030320c8482e24324da000ad816042bcbe341bf320d76761d3b49136000c0c7e3ea0935c001a4511a135db024db427c871e9dd0b,
  0x398cd2d60f8448343000a2a792b5010017b5e8383600014535db024db427c8722c8d6a5af3dd003dd08559872bbb6f2bd2f01a468c0c8a1d44113943510620dd02348ad360cd3947c3eac377cedb00d0,
  0x13509c240e0375e42c10170c9c634300014535db024db427c8722c8d6a5ac559872bbc0691a03dc0c75c78413c14f5e7270b1a518c5e5c037404cd374ad43280b89da420b52761127400c0ee2a028a,
  0xbc0691a30322875c78412745943110404cd414dd20c84368ad9c47ca01082d60f274004d76c0936d09f21caf1e334dc3747c2b5120e0375e50518c2c5c10500280b88b5422ac448004d4270b02a5e510,
  0x1889d4d4244bf081444cdb36d09f21c8b235a96b15661cac691a03d22875104ed6747f77c966572c0cd02349d62b75a35f5b3480014535db024db427c8722c8d6a5ac55984d8cf7400f742caeedbcaf4,
  0xb4467cd1a5c510acad9d1f9df25995df37e8260a2b67742c3d00069144680f48a1d535db024db427c871e10661cf6edbc855d02f4caf421889d133084bcd21f8fa1bae1674da37086216bf898cf18800,
  0xf4004d76c0936d09f21c785e0b02d694fb131ca7247f178004d76c0936d09f21c78410a82bcd0fb132687287f17800645031fc4100069144680f703228754d76c0936d09f21c784198462bbb6417859,
  0xdb72119c6812c4d958680013509f6c0936dc86691fb1e1a04ecd1a5644680013509f6c0936dc86691fb1e9a2566944c1a0000b82f5d067000511880015067d90510026114475228691a03d1785519f64,
  0x9eee05f6768764daf6edc2ae68cb42d5a465030631891e87f738d2000300f53509fa264d8c1e491abeb9a632f2c5ad274001d58edc4711bdd1228001f879744750007a1f1ce1fc690013509c24db31e,
  0x92c2722846170561a6f9230572742464d8eb8831dc5811c46f0b02d73888248d278e8ec10ce2dca18957f34800c18701c4a028625284000f468118a315a4b1a457a60b8cbe277d1ac348c9348004d424,
  0x28c561f9ce257024d504daf7009c8a17069be48c15c9d090882498b6302d0c4daa632f85e972d4dc0004628c5692c6915de3a38d7d98b728a8b868a636800c12b22857f35c000f46828f024d504daf70,
  0x4136bdc24b09c8a1185c15869be48c15c9d090dc6342b375e3368d70c49f6317f246c22740025446be535230a315a4b09c24a632f375a186b582acdd000b12d4b6ac9a3a2cae37400348790f46892c46,
  0xb361835c0011af94d48c28c5692c27090ca2d758684d20003d1a0a3c0935412d1df76bdc046be48c63f7715c5692f3dd06edbcc243487e2549dc0f2ede1e126cc968c9d000d21f8951e43d1a0a3c0935,
  0x1a49d0b82f6042c11287a60da1c76ade2081a00011af94d48c63f7728c5692cd7cbf781706f744da0004628c5692e981a7024d504b477ddaf70be48ccf741bb6f3090d268f582af2e8686f2c4b67445c,
  0x1bdd1170dd43ab22a0fa0013509c2427ca2684dd00046be53523017da4a315a4b1a43da60d2274711ce2736a2d20cdc001e07648b36800daa08274001883d4d468118a392ef905d8f158571988cda777,
  0xc098f158571988c41069ddcfade0711bc737445ccbde340c9f289a22ec442a1fd7f8b7414000f53509c24b09ffb84b9318b70b23069d25110440010eac8a840c0011af94d48c28c5792c3d371e3c0c71,
  0x201e0ae6c4c0ee22520a2dcbb7d11200135db024c783dd92ee15dea159127d2af2f0bb20a0187ad2130927351200135db024db427c87132a680b8b111d70f13374448001a0620f53509c24118a392ef9,
  0x1f9144684e136044ec00469dd0c92546800725dd4591a0017838c614580012c4c81114001054d76c0931e0f46219c68bbb641586644b2f3044cb887544800d92ee15c564d76c0931e0f467448811bc79,
  0x5a1680003f0a9735e44c5a0000d432b952558c004d76c0936d09f21c8b235a96bc783d188671386613543587270f83f0c8fb0e6e56e9023b5012f0be335c5b04830f8005d1730e561000c130280b88b5,
  0x2bcb7885bbd720011241535db024db427c8722c8d6a5af1e0f46219c684ec3e1f91a133084bd61b843058d77187270cd680fc395c9ba5ccbe0f8007a1fc2b973000c531dbb5c800d724b1175e4bf05,
  0x7b572001124ed725c8005ca7313172000364ed3b0002b0e5ba4ec001d08620b0383d12001054d76c0936d09f21c8b23c783d188671a33d4497cd016ad856badd3b0fae22fe855c84b130ed9cee50e43e,
  0x322f48790200135db024db427c871e9dcb52d97642e7a12c2bb797600135db024db427c844c13ade4402b6a57600135db024db427c871e2b4ce9dde72d4b67b04c1385a442786a4365cc00b89722b4ce,
  0xbd28588e26250857550200176b88ae2e135db024c7827bb44b13334696736c0822d4b688df8bd2f25f400c4135db024c783d09eed0b42b0e4366c2dea82a45d1022d4b612c4c20c7f250307e2c1a96f2,
  0x5d8004d76c0936d09f21c786219d765ca802c4b52d91446adeac1435d8006b0b85c8000f9054d76c0936d09f21c783d188671a33dbb6e25c8b85cd762bb104097db782a3c0fb185f17deba2d4b6bcb40,
  0xc1439469ba408000f6e5245350906709d01324cd71483acd1a00135db024c786219c2758f6dc8578187274691613ae5584390fcfb458004d76c0936d09f21c783d188675d973a00b52d9144684e13604,
  0x9f21c783d19d127a916b88ae2a4ad80f1012c4cc0f34694ed7da74859160007e1e5ceb50e4211e0458000f9054d76c0936d09f21c783d188671a1021f8795d9635e061c9f640cd1612c4c163085843f,
  0x18468000620f53509c241a105db31edb467c8722c8c3e4096b23d6ad906119857458cc2e0b1a003e0016b4d76c0936d09f21c8b235aa98d908f15f1e0f5f4328cc7d97412c30441b3330004d76c0936d,
  0x32e0b884823b0004d76c0936d09f21c8b23c783d188670f87db89783316a5acf00d43237f5f3b04b130f8060195bccc00135db024c783d188670f87db88b8306eed926b19857130cc7d5733300028dc0,
  0x5a96b0c9970e53b9f0ad408000f870c0c7d1ec620f53509c24bb76cc7b6d19f21c8ae29a723304b833061c9f64bc96abd16b5cc320ccec3e1b90a82b6ed973288282ccc00135090310c1743e000c0cd0,
  0xb55350936cc7867b6ae22b8ad2a5f7133331a0001883d4d4270903e1c07b1f7031a36c3331edb467c8722b8a69c8d124086119978e804c4160180c5a2b88f9f0350f8002b4ce7b5050003d4d424c9f64,
  0xbee2438ce438000fad5d90661883d1a2ee15de3c0f04c1ccc1cd124d42492502a302fb88278045c9cc2b2910e00303818b7438a46c0a400303c1307c24a829e1540800c270bc353509c24a3f0e33000]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0xc7b6d5b3215b4721ce49b49105e5880ad1600112b57644d76b0f42709303c1073c1e4940b095b28cb871e0bc9cdb214db925458000fad5d9066bb8571883d4d4241a1e3c0f04c1ccc4487392502a3206,
  0x4696ddb367db98260c88225ccad4ca21e2d1dc97368770009821cda21c000fad5d9066bb8570f535439163316d46b6c78f04c1d0e0013509c24c7b6d98f2146800b56eed90570f53509c244491678f6c,
  0x734942705c6182b5f82f0c66cb8842304d26cc97002d5a62eed90574d4170f424c0d6d5b31edb36770dc178769268bd2748700135090811c880719c3c7b6c20000b5698d9135daeee15c170f427090cc,
  0xb89b2270b1abc9c000310c276584004d4240b82f62898002d5d9135daf6ebb817d9c270908b269850c02ea6525306e222c000fad5d9135daf6ebb817d9d0e19861188771cc74092490f480a6057731ce,
  0x19dc699b21494910fd780c9841a0004383eb57641846221c661dc741cc3d202984d76bbb81709f67db89722de026161270c12e0d25bc8b002d5bbb6415d3509c24abe26250b661dad0c56f002eed9057,
  0x7131edb367dbb5861cbd0c5ad0f8001a10e0fad5d9066184621dc830f480bb857abcb12e08474135dac27090ca7c049dbb58688c6650490010e0fad5d9066184621dc3d4d427090871cc8bdb068c7b6d,
  0x15a9815c3e78b030f5351a4701c46fb91d10c43017181cbc2c3e8d7188004d4270931edb4673e3215ec490003d4d427090620fad5bbb6405c57dac611990ea60772006820c84732af2c4498b61326899,
  0x8005c188000f935118a392ef9c085715a982310478b03188771a073188001df031d304c1f094d427091021a0ca2d5ff688c61a0001dc74c2468854b61a0004d42709077c2474855a1300680024b28c46,
  0xc8b230fb2bc78620f46518d7122d6aa6202328b57d1f02e0970016bca033ca53d22c001883e118a392c5719456a6202788d22972f8005c21c000f83d4d449db04628e4b1885715a98191e2808d22972f,
  0x31a054504d53c9a000c62b4c6001b910177135eb2bb102776a1fe1d318004d76c0936d09f21c790b69c4d1b110270004d424db427c871e9ddf3a04ad1032d26800328b59f498000874d76c0936d09f21,
  0xf497c9f64b556a5ac8b3c0325c5781682e2609a340cb9f6dc7f49c1ecad59ade25c0025f6421d35db024db427c8722c8d6a5af270c89822f1e0f43ecad7116b2f05f683c17cd86d5adc62268b12d89c,
  0x2f4ac2adf92684d1b090260000c93509f6c0936dc85780b8f0b543eb707b268ad451fd53c4e318000f966b789a000b54d76c0936d09f2169c9c0b04e5dc98000874d76c0936d09f21c8b230fb2bc7862,
  0x26327188634d42421f6cc783ddb427c843ecad7125c8f0dd7b0c0b5196027a4af2c6ee5f361b56b73c09ac407b1f4ec7209a000b62d49723c874d76c0936d09f213c2eeb543ecac620cc325e02e260c6,
  0x6972d2600021d35db024db427c871e0f897bb88f3c0989dc9acb67e4bc97000ab2b5f02680025c8f21d35db024db427c843ecaf1e1883d2d4b626327194637a5718083732c9a2b501451fd4404e26000,
  0x6a76cc78fb2c76d09f21c8b2332caf7dd7cb556ad87105aeb75b4d80d0d10c30e6dcec3207b87a2389494268004d76c0936d09f21c7a77261f29f8af0a82b7c4fb260004d76c0936d09f21c786c13334,
  0x876081fcac000871883e260b62d4b14d76c0936d09f21c8b23c782a0acfb6a49a80063c9f645f2d55ab615aeb7360380c0406f4aec42e1c0c7f1fa0e72ebb20932268004d42b090871883e260b60a8b5,
  0x26ade37c9013833270ac31890000b14d57cb57611c07badd6d3b0d1c38c60009a4d4270f887db024db7215e830b7862260b62d4b1c8b2380063c9f641017cb556a5e7611c16b1384dadd328108e304ae,
  0x218858989800097e79355f087d86d5adf3dd036c0936d09f210fb2bc7862260b12d4b6243084bc6c130584510b304ae7e4c68973ad5890000871883e260b525f9e4d76c0936d09f21c8b235a96bb572b,
  0x268004d76c0936d09f21caca02acad30c377ccb12d4b626037000ad2ad35db024db427c871e2a8d02bc982d4cda002e0dd7118f270c9b86dc2d0dc004d76c0936d09f21450980a82b0e1bd2600099e6f,
  0x101b75e42b21c00d939e194636ba02188000f83d4d4270906221f6cc7b6dc8722c8c97e797cb556ad856badc900de772d4b62682d0ac362704c139790dc004d76c0936d09f21c79a99e82c0a84c13979,
  0x2a5ac21c004d4240ab0850c3880dbd2b89000135db024db427c843ecaf1e0f4379f322c8c49280ab2b4c321d6b5ab64e78656ba0521c0045135db024db427c872b12498360aa0c1f3814b013465c9c32,
  0x2be0525c4d1b327a24320e2e21f4e3958980006518e0225c004d4242428980d43240004d424c212f6f09000135db024db427c843ecaf1e0f4379f04918b22c8d6a5aee521d3b242891b04c4512fd58f6,
  0x21cbec8b235a96bb94d827267448852a44dc7e05244aa8709c001105fadf10065c9ca90013509c240a9430d038406e29586538c9c00135db024db427c843ecaf1e0f4379f04918b22c8d6a5aee5240ae,
  0xb713d0c86e00135db024db427c843ecaf1e0f4379f2e5124625f361adc87260a02acad2f8c32706c13205178ed2a8852461c1880026135db024db427c843ecaf1e0f4379f0ab280ad30c491897cd86b7,
  0xcaf1e0f4379f0ab280ad30ee51246e5acd8179122145ab8b1f4305a0032b4d4243990822d7118c5acd1003c4ef21c5a002fe590870016b4d76c0936d09f21c786c13356178ed1b885244ffd5f2839329,
  0x1256a5ac5a240ae2bcc57bc5e1b04cc212f598f616800805fb18c5e0016b4d76c0936d09f210fb2bc783d0de7cb9449280ab2b4c31b8d81684d197270c8405e438b8a5638c5a00135db024db427c843e,
  0xc843ecaf1e0f4379f04916b64e78636b8411304e80469280ab2b6c330c7510400d903e0f4491979e4d424db427c872b0dee5c7b346950a9ac411040018935db024db427c843ecaf1e0f4379f2e5c8b23,
  0xb125aa42e16800104a3118570dc3d78ca52985626f03c1307331121ce15124000dc3e0f53509c24db31edb449c872bb967c106d5c251ad916d4488121465cc249992d2139790a84100135db024db427,
  0x68cbf2f1fd17800c0c6fc109f2845a0004128c4615c370f5e3c0f024d504be48c15a4b0f8270920126ca6294491c0711bdcf744647da02288dd2e5a22fcc716895a55a90b43e0013509c7320edfafa31,
  0x1c4700f85cbe5352305692c270909517843188a2a52190ad7f10c0016b031bc711c2257d0a72eda318800104a3118570dc3d78f031c4702543e172f94d48c0905e15a4b10c9310c0028c461589b298a5,
  0x44873cc249408641968c4582fb8a732902b0dc000f8411185c28c570dc3d78f03c09354105692c27090701c46f16843c5073c5864195033e8a2688bb110a87f5fe2dc430004128c4615c370f5e316b03,
  0xae88298a58544100303c13074d4245b037140731d10228f0241046be48c1585b1743d1a20145a06298a533a2f104001d086209c20f8000f53509c240dc41118a392c5778f03c13070f85c10ccc12731,
  0x11856a62f94d48c0f4270924910cb16b4310c18110c0011af94d48c28c560dc5b1764b09c247d62626cb668443000a3c0935410460dc5b1764b09303c10731d072c1d02927095b050b8441195d025186,
  0x28c461583716c5d92e9810443785e22f46637044003031c8701c5d1198648020229443000a31449778a0029441000460dc5b0f43e28c5692c4178de1a60ca2f5e2144662004321473211c30f80092ca3,
  0x135db024c796c1116d1d04900135db024db427c871eb556cbb96d174731c8441384dcc044001350924909d105e5880ac44000370f44628e4b1745b1583e1120178c9bc0dea1c8701c4507443e0003e,
  0x9f21c8b235a96b1683d775108071e7a8ab15cee9b57a0b59e495630ce8218506178623cc63002fe58862002fe5b85e000ee4d4270938c50f275e86616800d735e0902e0bf8315c00c0f0416b075b051,
  0xd863000330fd70180004483e0dc441c4721c073b5135db024db427c8722c8d6a5ac57c783d7aa012ac5a441dd18c34bbf62496dc0cd7018106178623cc5e001120f837110711c8701ced44d76c0936d,
  0xc783d9745e12c63133841812f15cee149eab84682bcae4946eaac7c200004d427494ae2beabc9d96265d81b8611b8002bee44d4270912565c421b0f23be5e1b80096a623d06c002b9780831a000c1570,
  0x15cee149ea2bc5380950b90c52d1961f09965ec4109b421e5a570f3108003c8ef978870035cd782492c452b8af6ca800c430148535d053001120f837110711c8701ced44d76c0936d09f21c8b235a96b,
  0xc9e5d2006610aa42acad18d9658daf311502a8420006374ddc224630007c266228a8aa2c1b218c002005e0f84c44837110711c8701ced44d76c0936d09f21c8b235a96be104bc7860c9c660f65d18f08,
  0x2505e000ab2b60ca9c882fac787494b76c93f4630007d1f92558dac8960f2ac8d6da1d2f85e001120f83711135db024c783d7ab6d09f21c8b231cc721c071b50525a8ee15d6b1785d12c4cc212fe1060,
  0x1105e0cf8cb756881a01440ce335be6f4c82f8631f88d8745e00063824630003e4d73dd0042d0b44bb6f2bd36c0931e0f5ea1474637b6d09f21c8b235a96b9743715d121105e658632403565c7b88e25,
  0x19ac4808cd18c000f935db024db427c8722c8d6a5af3dd0342bb6f2bd03715c3d16910775bed88e518c000f935cf74010b42d12edbcaf4db024c783d7a851d18dedb427c8722c8d6a5ae5d0dc5714912,
  0xbb6f2bd315c5cafd1051d18de1f46380623b2b0823507a9718b147c350d38e0630003715c3e4d76c0936d09f21c8b235a96b0f563448441f87d17b1e7a8ae2bc521085118c4b13384183274960f1a083,
  0xc783d7a851db427c8722c8c525a8575ae5d178af2b863aac7c831972ac350c834806e56d32712c4c4bf053146e80866178001783e4d76c0936d09f21c783d7a83715c531096d448443470fc473dd0342,
  0xd939e1946d204856b9d28044e2acad30c631d442000424483e0dc444d76c0931e0f5ea1476d09f2117aeed939e175ae804ab2b4c318c751384d19b345e85e002108307c18c00109120f83711135db024,
  0x275f47d768328ab68c630039ed9135db024c787d1f8791d5cf1384d19882c51d269734b90850c59d17800d9043e78742188276e0e1ec7a730440003e4d76c0931e0dc3d449ea144441085e0c4ee3e2e5,
  0x1083e0dc490f6eee785da604410c731c8701c6d410c000f8371279e10a98bb85d17b6410c631384d19b1480a10328b87d0430003e0dc49e7842a62ee1745ed90434d417db024db427c846944210304b8,
  0x18c0010c3e4d76c0936d09f21c8b235a96bc783d9757cd8437126b715cee108731d0701c444169107759e494339e1bb5c8b56c85e000573b935db024db427c871e1744cc22e0300b6795b26c4ad11000,
  0x936d09f21c8b235a96bc783d974573b8521085a4406330573800532d4b61949a20a852ba0e2387f87465003032d4b689ae0b2c8521115425e0b187f194004d424db427c871e9dc537c453001b26f8b5,
  0xc8d6a5af1e0f65d5f3610dc49adf3dd00521085ec0f42d13463786512c4c1138420860b760eb27271f07f3f60b328bd80a24b1c66184843685e0005e10c3e4d73dd0342d117cd8437126b7c0f4637b6c,
  0x108cb2e8d010c3e4d76c0936d09f21c8b235a96bc783d9757cd8437126b715f3dd005212c4cc2384b827a1807421b273b07b1f2852b5b56d8c80d5fe6546124888d5c52000430f935db024db427c8722,
  0x885dd497620c8420005210c3e4d76c0936d09f21c8b235a96b0dc5a4405e108ba3431e0f65d5f361126b715cec1ec601948567925d88321800076ddd1f8947559687ed1dfb7c194002188276c600005e,
  0x358d99023736c53000521f47e495dd148006799621484259e0148004d4270b42b5e4430003e0dc494d76c0936d09f21c8b23c783d108435f16a15f615aeb79745e340ba32c5216910180731d0701c59e,
  0x824c05cc5e000420dc5b23c320cc6a0f935db024db427c8510bb97cd8449adf3dd006bc783d3e0671f47e77485d889175083a869c670ca308c92660314e23b78a72c342d0dedd18ae378d53e4fe8d233,
  0x32db63057314c00108371a83e4d76c0936d09f2110d1016c8f1ac3dc7867124520c85367997214731ec927576bb445e148001083716eee0f935cf740d0b035f361126b7bb6f223c6bdbf7cdfb2e87e0a,
  0x209121ab6c0936d09f214417cd8449adc8f1af1e0f4f80cc3214c7b3b29c6ecca14c001083716c8f0c83314882448861a83e4d76c0936d09f2110eee5f361126b7cf7401af1e0f4f819e857747fa88d0,
  0xf4f819c6adb427c8510148742191220b03d0b44d18deb251114f274345e7747f1f99f8389632ec88d63231cc83e5ff5e86114800c0c7b3b220838ca1fc9e7805e000521d0420dc5bbb83e4d73dd0342,
  0x4d4241083716eee4bf080f84c5f361126b723c6bdb31e0f4f819c6adb427c84d02ea238807c668330dae09e8862bcadb867f6d8b50d6246549614c001083716eee4d57c0fb61126b7cf7401af6c0931e,
  0x19c27300b65cdb2194002e0b16c860000420dc5bbb9355f03ed8449adc6bdb024c783d3e06709c531807c880b82c5b214c00148420dc5bbbb0823c6b0f935db024c783d3e19a0d8441d3038386000052,
  0x3221f224947505300053208831483e130420dc5bbb88f4d424e130812d7cd8449adc6bdb31e0f4f819c27110390d9b918065b0621338cd18ebd0fc8524995180001083716c8f1ac3e4d76c0931e0f4f8,
  0x2c03588d9720d2578060000521083716eeec203e12d355f361126b7cf74023c6bdb024c783d3e053328bd32de62ae856e4440d853000520f84c1083716eee4d57cd8449adc6a1ac5320c82180d02eac1,
  0xdc5b23c36bb93509052c143314d124bf080f84c1af6cc783d3e0671a849db427c85b1a947c1fee11806e7822c20c60000420dc5b23c360cc5344aee4d57c0fb61126b71ac3d0936cc78671a8277b67c,
  0x931e0f4f81485bbbb08a94491fd2f1aae11f08f0db050cf2714d121304b19f6d09f217e5e61846e7662c20c730008f0d8336d29a0d49965de0750911c8002acc92f1e61a000b92ab185635dc6300042,
  0x264d541d1343e421b800148420dc5bbbb080f84b1ad35db024c783d3e0686e4721c80014d1214935090420dc5bbb92fc206b0fb6cc783d3e0671a849a947c1fee11c8c52ec731c800108371ac3e4d76c,
  0x414be18c7c1fc6e799ed33460000524d4241083716eee4bc6ab846023c3614d120f84cb80a6db31e1ac3d417050cf271cb085f361126b7cf7403e067db427c846e7819d20c3583e205df4318746b90de,
  0x20c3566c6c3c8ef551473cc74001e0674830d69c1cc007b4b02d221798be1b80066aab20c7e235d418c0014d1214935090420dc5bbb92f0f84c12c8f1af6cc783d3e0671a849db427c84330db27b8060,
  0xf4f81485bbbb086e4534142719db21c91212d7cd8449adc6e4bc8f1ab6dc847f1cc740ca9ca7883235d41b800b84f84d42419f271d079184740013509c2449487a786c0d479002e13e13509c24766dc,
  0x18063a32e10d4391fc7e5dd975a196c9c921857514c004d427090af33e777b5eb2d06300053148420dc5bbbb081ac3e4d76c0931e0f4f819c6a124606e50518c7c1b86000060108371ac3e4d76c0931e,
  0xdc491f47b149350904216eee4bc8f1ac3ddb31e19c6adb427c8512182e59f28c1b0ef5825c3d060000350e597180001483e130420dc5bbb88f4d424e112fc204b1ac3ddb31e19c6a1276d09f2114d12,
  0x14b0812d7cd86b723c6bdb024c783d3e0440d9b91946888436000530f837124701085bbb935cf740d087d1ec520912f1304b5f361adc8f1ac3ddb31e19c6adb427c84ec44863a30350e5971300014c3e,
  0x4d4270faed50424109c99a12f108001f48e64dc71fc420007f1f9930f8000dc3d4d73d0f8491086b1a85bbb97cd0361adc531c34218036218821783600060130530f837124701085bbb935cf740d087b,
  0x16c5d0d93509c24bb64b50569b5445b6f22c3b235a96b22c5a9e0443456d124001e07672444000360dd3509c24bb6ee1188f506d5114ee15edb2d43e1084ee306a1354442f27bc4c619a0210800bbad5,
  0x9c241a444c876ddb367da77712c4c2c4b57d0bd275a31e076254440039e1a53509c24684c1de21b1d87513000e7a98d609b2f5f5274b11da1a12c004d427092db1111010cb52db0e5b5a93444400037,
  0xc8667b6c70c390b5b4d1110000d8374d427090421745b12764e7a981106419a02800ca2d4a5b6de1c876cdb442000421279ea603716c5d0d9351111a1df6c10444000421279ea603716c5d4d58f05c36,
  0xbb44f1746dbb8673e141b552f0fa6811000108360dc3d4d427092ed1406a1105dbb84623d4113a5db6ee02d842000371a8500d844118a392c5619066a620078a02294440013509c24db04e1376d46b34,
  0x4d76bbb83716c3d09c2410f21db76cdb841dc0673e077228691f59310c004d427092db98d1010f852d4b6c39a95b4d110c004d427092ed506d5b6d1010f852d4b6c39a95b4d1118000d8370f53509c24,
  0x11b9e1a53509c241d61b868c12b5a113000e78b12d4b67d1f56a4ab12c0010d350931edb0421103611aee0dc5be7a98104771a417d9f6909e96630b1da9f41c0712f49535c49000421103611b9ea6364,
  0x10800bb83716c3d05c448079e0d93509c24b6f21db76c78c9bc0e8f1c0711bdd1104000d8370f5350904211046bbb9e05d8f16e9810f1edb36710769ddc771a4490c4306042c0b44b130702777805c00,
  0xb54453b857b6f85c883ec396dc8dc93456a1ec7d9f16b640350f80005c360dc3d4d6ee16c413311a5b76c78f04c1c41000410db0ebb83716c4405c3d4d42410b035b5e33476c7ab1e104001c0711bdd1,
  0x3bb8c977270d8663a6e40d80005d3509c249de7a2c8360013509c240f4370d8170f8501a9ea145e3db04e1376d469a5cd321b6f0e3456d1c071bc667dd017000170d8370f53509c24bb4441064b50569,
  0x9dc363d411002ecc01210d8004d427092ed03e4b5044550d44515289673b0d81204d1f54d1ee073cc7786e2b8903c004a00f92c454d42451569bb54109f22c8d6a5ac4eb55190111e05118388e117c6a,
  0xb57373824b11535bb541ce259cec0f09c2404813478114bdc959f81cf386e278ae2f1c0dce8ae811003383cce747c370001347b38015180441247c01ce6d53824b11535bb54103c1709c24b865c3a0eb,
  0x511800813b86573dcf40de773a8110039bcd91b0dc0004519ce004478144600200d1f04339b57373824b11535bb54103c1709c240b52f4f8139dcb22ccea6a8360c02e3d55504c000dcf4ae81300339,
  0xe5023070284640447814ba01709c29e724c0f4320a000c01570f4009225b09013519475483205c004d42409c1151d460cc2f0e13604c0003c174d427092edce33992d41b544538011464030111f47810,
  0x248b9ee851d460c83302b94018281081c06d18474050211e0794c0b03f4d043000289381f07917479510200510442002480b0404dc410039c930330c83e0f800bb12b0f800922e7004024638d4c40a,
  0x4741b0691f00c0a04c0547822079545343102800460410895304c009202b0e13302800920280183e09c0a018000281102800922e7ba00ae50060914710d1900c0404c170701b5551d0c430100084e40a,
  0x51c330c809464030111f4781d0dc1a4754c0202c0fd3402000920280f824b9ee809d47518320cc0648042028090239445c2306c1f4614c0142c0fd3402400920280f824b9ee809d47518320cc4201920,
  0x921463f01bbbb9ee6047db04ac7a5806c0092c481165806c00920064802809026e700a9303204c17002ec4b41300248098250900401519460210880902800c015b02400922e7ba006480280f82409d46,
  0xe6010002f5bfe4a024000681c4779402c070000601800920280192001c11e724c0cc32020170402d0ac0906c1d01800c015906c00bb12c05c00c02ec93408000060a2e7ba2ea0200745c17bac1b01c00,
  0xa8009202406c1f02f94d8c184a54c0a81f0001b460230579407c0b0a0009202406d1d0614d0c5294dc2a07c00c8410040000241b00248026d63f3210400900010e764b1201000248bb4245076dbbb6c,
  0x5740b0bc390302c4e00b0024803c244814e0302d95c280024803c024600147c0701828079190113e95c1f1702d1625f07800bd53a07c009200147c21090020181f0791e0102a5754e0b41e000300b92a,
  0x24809002460010180b4902b0e00de08220111e02c00bf94a03400920fc0400f0900606c024600147c070cc320780b0842005919530040b25702c00920fc0402406d1845c0d0a82808c22057945351e,
  0x4600147c070181b02f9c930330c820055200f42d0ac210b00c02c00bb12e0b000bb13008400c0156080009200147c020182402c1e0c14908420464230102c0a00b002f548828002ff52023002f548c1e,
  0x18019579e03c2400c044f9264bc0200001004000040247d1801c12051194780400400920024600147c0702c270a79ce764c92c450cc32120200f41d0541b58360099441596501c00c015806c0092002,
  0x24013f010008350c83452d24064184800d4742d03a5745c050301646037070030000f004069579e0092700c570179f07c56008009200600655e782449c2a0bc5700d3f00c0092c45154545d00300248,
  0x9006024014601e0c43052d490641c05920034360b40c0a0070024800c8f0440f0900602401cb0070083c0ec1e08c050613ce78561664b114620080092024bb7215076dd936cd6407002480440f09006,
  0xb9ce764cc903e3f0330c81002323c89690942604c040140c49d184803a070220540a5795f0683f00c0200300568030024800406bb40f00c8f00b27158070153c02d4100800bb14202c009200200c11,
  0x8030111c004000073801000006e600c000054000800920060040209c29e739d9303e92c32120170301309944baf8807d3c15803e0404e1c01003389673bba73cb9c04002fcbfa5100c009200101809,
  0x1]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.refute 10 10 1023 63 941 64 0x1000005a90000000010000000000000a8a5000a97b900000000000002f2900000000000000629000000000000000000000000000000000000000bea400000000000001ee4000000000000016e4000000000000016a4000000000000014a4000005290000000000295bf2900000000000000000000000000000000000000014e5191292448534e595214f7df7fc00000000000000bb400000000000005a9400000000000007b940000007bffc6003e622c10c2d800041effd4866c000028fc7fdcd80598700e55dc80007cf9009ff0500007871002440100007489000000000001c00000000000038200030000080038104020000068000032f02075f80000004ff37fff1ae27ffffffc87cbeeb90fffff8786c0560fff40079fff800fff4007ff9f800f180007f3e00002012d85f0118008511f87f17f8000202b85e400000af53f87fc0000000000f8000081f0345518c400007c08042481fa00008000000000000000200020000044600a00008000050600000000000000000000020000005600a00008000041e00e4f50440000140f3fdfcdfffffff1f3ffff4ffffffbdbfffff40c3ff05dbfbff0003ffffc00000f9f0009a800000f9f000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
