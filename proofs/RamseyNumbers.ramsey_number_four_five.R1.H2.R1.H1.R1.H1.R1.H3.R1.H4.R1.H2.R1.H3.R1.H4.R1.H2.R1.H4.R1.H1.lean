import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1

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
  0x95e5a930009b60792c008266c82249002489aa098240092a47932480024799e4991c009a66891e4891c009a66891e470026a9a64a92e4a0026a9a64a9280095e59960009b66c95e5895c009b66c95e57,
  0x9b2228880080802268619ba6f000541b0f89b800278a396400808020049f288d728c009ac2b288009ac2d27c009ac29278009a66a9a26791e4826c9f28df426c009a66a9a24891e672889e269f226800,
  0x99e47920a72acaf7d0a7002482a0a42900091e679a26a9a4ac2c1f5290009b621280009a66a9a26791e48270a0291f52700088a24894009b1f188e240026a891f17c4009a2699aa2589a277c6287c400,
  0x1e47f605831922700202005ba468896e8009acaf808026e9190a00636dba001675782e8980026cb00009a2bc009ae1f2b000808022a09a965381866e2ac009aca429c258080126c9c37ca8002699aa68,
  0x6d1a1ff7ec909c0009ac270e55e8a0009ae6c9b5f92c0af80802005de898350d83936803018d10a02e359e35982989de018c6d1a581698fa41e341862f8cd8f8c539134566098323a270026c9b5ba,
  0xa1a6028009ae6c9b5927e6020180389cb02bc02005de344280b8d60a5651bd8118c501793c640ed1fc4c60c6a3ec0a08921028009b26d8080600cb02bc020048d60e704f0561a86f3ed82028884706f,
  0x8621c4da1986c0a00092259c01bc009adf92c0af80802028db368281055e028009b26d89df92c202004030180a230926e98147d1d088161f183194513dc0a0026b7e4af8080277992028367895e1846c,
  0x8306f97992980546426147c0000c1643cae000a62a8009a66a9a24899e472a8ae299f22980080a032c00029caf0026c9ae6d779f980801008af89e28028340d5e2578280b86f6486c184546b4f864069,
  0x26c8266d9ac0a2be0881e052c20471caa098250441243dcb0100b47d181bd921b061151ff524900a56d47c0095e6c8266b9b42702a0881e052c20471cae2a8260965a96cdb0441243dcb8280b82d18,
  0xd5ad59c692598e6380095e6b96a5b9718f1c06e189c77e5c587425098030100b699ff3ac11049ad460692598e6980095e5a96e5c63dc51b87000c04409a60000b0501534d6d000ae36cda0101343d21,
  0x4842a2ba238861e87c25639825205660c8e26181699178ca2f248968c57c80c0045115059a60018e1358e002579b2099b66b8220796a5b9718f1886e1c1a680a0300402815de774270a02e549ff4f034,
  0x15983638009b26d9aceb18c6d60508536348be338c627002099ae6c9b51f028af82207814b0811c72a8264842a09cae80ceb3a863604871e56880c007c6099b26d9ad1f028af82207814b0811c72a826,
  0x28aa2900a0026c8266d9ad1f028af82207814b0811c72a826484270956d638040250e80caa001f18266b9b26d47c0a2be0881e052c20471caa099210a8d6014ae88e2187a1f80d9245a276398252098,
  0x7c6099b26d9ae0881e052c1c78121e88e2187ca70982502a5a96e5c72caa5b4272bd821d478605155d6328be312a8009aca60984d13c62548af0026c9b66b460741dd81455758ca2f8c4aa0000a02800,
  0x2a5a96e5c8220788e2109a05298a72c1c78121e87caa048130591f3680402c2a3580563982136273a8aa001f19b26d9ae1e88e2187c751d878605a65d6328be31638009ac1204c16344da09d1f00257,
  0x608751d878605288ca2f8c563590390280095df19b26d9acaa77a238861f7e6028789b268020040a96a5b9704c1344f604fd8d0748be338c53909c2c0e56778837188d34080380c007c60995e6b9b26d,
  0x2a9821d5818c8781d9c47e8bc8be3158d640e4bd001124a0022f0002d8b7002699aa6899e47920b72f4c37d8b6002699aa6891e4899cc22d8bc7d4aa001f19b26d9ae238840a2a9de7e61f8080287a03,
  0x629491b128001f19b26d9ac0a2a9821d5818c8781d8b760e23884bd8761e87d618c62f69801009314c003018c2251660f83f5894f224c32f4009b26d18c5e614c30026b09c2a0b0d0308009b26d9ac0a,
  0x458965d58e0026c9b5836088e449c43fcfe0757d0026c9b66b028b760caa60a061d4761e1818c8bd09426814a62c204639128be315f57c0a8944a1c43fcfe074bd0000901417359c40026c9b4631405e,
  0x8c8982f4270a98e8a15e571fa584451f21d8c54e8bc2d0f1a60089a26cd64bc064bc007c66c9b66b0b02a09c0a2dd832a982239818c8982f60688e2109a05298a72c2045f61e6996d2ba1f8bdc445e31,
  0x1f19b26d9ad2f028b92dd832a982239818c89888e215395b87ca70dc3658d6559e31258bf8be1e2f0b90022e8c0bf000b32e4009a66a9a24899e472e4bf2cdf42cc009b26d9ac0a2dd832a98223981,
  0x6088e60632260bd88e212e4a458d8e8c4400c0bf53d5e8be1f11c36879120089a26cdb344032e4007c66c9b66b4bc0a2dd832a9822608e58d818ca312fe2f2f6238843a0ed6553a1f0d61e898bc2598e,
  0x49754590f2580b45cb90026c9b66b2e4290b52f028b760caa6088e606322616363a312fdfa638009b26d4bc0a2dd832a9822608e8bdf56997d7e8000089a358db019f5001f19b26d9ad2f028b760caa,
  0x26b9b26d58c26298a75ec916286c550a92b4009a66a9a26791e482a4ad2c5f62a4007c66c9b66b028b760caa6088e60632260bd81a238852f2e42d0a58e814a629cb08117d7ea1e699212ba3187dc4,
  0x9b26d004022689b285041b18a250914b8a10009d284009a66a9a26791e48274a1295f6274009b26d2e40a2dd832a9822398117863260bd2b4b18a1612b4009ac2c0a82714026298a44a148250395b8b1,
  0x284a5284009b2348d4a50026a8d8a1284009a2699aa378e2397ce3a284009ae6d9b00a2a9822dd83239818c8ad8c4a12fc0a0026c9b66b2b40a2dd832a982239818ca312e45e18c988bca16991228400,
  0x99caa2cd092d0ba30048410b52ecc17e0b70000a455122c4b7048b92c40016059175012e4004551204cb700115448162c4000285d16458585640e436544352b4009b21d8b90c294002866d8ca3328400,
  0x43000270bf0000a2c4002866b2940a16059174ad8c62f2c4010089a26cbd2e4b600c063bcc21293c0f93b1506c3e0ad0026b17458004022689b2749c410b92dc6c00c063093b0b4290acd72f40092247,
  0x9b66b820010089a26cb0274bf2de078150c4bc58165045f4702fc005d5095f40016c5740403018c27847f2609349d750026c9b4b7629881685c4bd094bc0095e5a96c4c17e5c63d041c12f000942452e,
  0x4c122c4b9620a587a2087d8a18c4b171993ca0e82a0d82df3094a7509f30026b6d55f6e43e0a8cf7cc009b26d9ad1505813048b9621a624c7f4318a1684b170f17f00b0ac2c0951133c05638009b209,
  0x26c9b58762059638009b26d9aca52c4bf4551204813059a6260932e58e168b3629f92442529ca45f8bf0026c9b512294b16381501da624c981fd1504df3245fb624a72a9f9638009b26d9ad1544816,
  0x711286725a7265b2256a9704912994638002a8b35645b170486759c2259c0026c9b5f9585642a8b30e58958c987e8009ae6c9b4b12509163a328c5f37e561590aa2cc3962563261f60026b094a75e9f3,
  0x96a5b1684a1725c6598f1505d569960019c1685c6744a6700095e6b96a5b29c259714263dc509c5d00dfe674009b26d629941759c0026d9ae572962f7d8b163a328c5fa09426298a7291f324d7b09c2a,
  0x19646e1170f80f030d4350000141b4459d0026b9224799c25098a629ca42a5962a8b3564b42e8c0121542d4bb305f8658009ae6c9b4a9290a7298260959c260935cc290a9966298c160705519600257,
  0x7f04a01c08508270c0cf584290b96035000294d458d666dc3e0c003018c84441b350009b26d7e4aa6387c2962f7d8b116c5c63098351637f9f00f8030182f3211106df00026b294270a95f581b40e405,
  0x6441b4058326e1f00026b9b26d6387c2962f7d99d7e4b32a8b1881f03502b0b0cf00c06020c8441118781487cf15844a0bd8c59898350009b26d9adf07e4b32a98e1f0a58bdf62c5593509824d8c,
  0x9b66b294b1820bf8bcd4004022689b2c09d270b781e055f5884bde28c894246314c961260390d97b2c0002dc58165045f4705f4009acbf2962f2c5f66387c6599d351f07cc290a8cf3500057d600ddf3,
  0x3f0bdbb348760ee002c4009b26d9acb062cb12e4a501803308bd7e4aa17459162012dc0942c541b0d4320285492f585640d4b0000300c5a14bc009ac2d5483a0f164350009b26d2c18b2fc008266c,
  0x18d13ec2e16d3c190009b26d9acad620a5028010089a26c9d270b02d865190517898a430b14bd615ed620a43e4d8b000092259305ec000e4350d8da4bc0029403018c23ec5b4f1e12c5610dc38374b1,
  0xac3c371c4359f5480061140c37d0310c576c9ad13cad000390d4364bd3c00c2e344a50025796a5b9718f194009b26d2866b028a52b5882fcb619464145f9788012689b270b08be31584390d4364bc03,
  0x9b26d1900a7e5e2808010089a26c9d19449128a5628ad2308d5882d0a42b0f0dc358de0fc064d8b062ca50005114d062c0009b26d9adf92709d26c9a80802005e21900a628742308d63c49295620b429,
  0xc0d414632c5200a42a334310bd452c40057df30e1a9480009b26d9ac03294b662c642358a0285c2ccaa2b47a59d606e4290a83202ce0440052c40057d607cc380b9422c0008080126c9c424ad0026b,
  0x1704a1e8b32c0aa2b4b148003018083c4f3440132c4009ac290a8cf480009b26d294b662c642358a0285c2ccaa2b47a01407445102c4142c4009b26d9aca52d98b1908d6280a170b32a8ad1287a424f1,
  0xc887231ab5698500c541285c3b8e20026c9b459160b12e4030190d3bc751d04a630e20026d8a63b388b10026c9b464028a52a8b62cd8b1e88d6285c2b4b185e1d440a50026c9b4a52d98b1908d6280a,
  0x57c390d436544ee0026d9aca502859160b117464880e201406429201515f87e1e44c87231e766d607cc341285c0b942388009ae6c9b5f92a8a51900a38859160b1176206d1100a42a878120461f6e162,
  0x574031d1026306c129435f4009acb10a42a6d95a544091506c8acf88a8f30026d8fa3f3b8009b66b2940a164582c464880e23b9b4440298781487d115888c38800388a502859160b1174050180f481b8,
  0x9d4031c4a0118c358d71d090046286f58e0026b9b26d388641e8a5028587e4b661a2d8b0881e4aa174595897d544278a1401d04a6317d0026b9b26d6d859160b101c09174f37e4aa8ac348a8d70a0c7,
  0x9b66b2940a164582c63c388641e9f92d986220aa626403ba3d8b62c1e45d3cd7d0b42b6383c6e0130791335c073cc009ae6c9b57d0ac2d388641e8a5028587e4b661a2d8b079174593cc882a9892c551,
  0x43d0e0a022025097fcb42e8c02d4bb305f8424009ac59160b1174050190a6d8b9480541b02d8a9498ad7d0026b388641e8797e4b62940a164582c4f3014060400f6d9da481b80b4541b03c524f30026c,
  0x548741b18c3c84a63c009b26d9acf3388641e8a5028587e4b6618881e509164b18aa2d8b22b5f58e02407065b80c83635d620ad8f0026c9b66b9224799c597e4aa624582c4b900c083bc4a63074241b3,
  0x160b1191f92d8e21e47a61a2d2222c3cd7d4262a8ad8e63c280b4421055d59c74190009ae6c9b4f3388641e8a5028587e4b6618881e509164b18aa2d8b22b5f4aa1758f6d9130a42b0481135c043090f,
  0x15c586a5cb2cc480026b9224799ca9290a729826094aa2d8b3564482d0ba301542d4bb305f80b4009ac0a294581645d2c464004022689b2f4b92d803018c29b93b0b4290acd70ac009b26d9aca502859,
  0x94df2a0a92980a190da09cb9099a4168b3628651bc4944d035b4bd0026b29ca4094df2a0a6098d701024308da08ca515c586a5cb2cca5000a929ca66a1a467c532940008c22121a8690b6165cb19000,
  0x2f403120004190a4a0501bc742354a5bc3e2f400164b372ca50026b9b26d0aca72902537ca82a4a60980a190b9368270a8d329404034052f4576a45a2cd8a1946f125c93a05e190009ae6c9b42b29ca4,
  0x1288c628dd0001a0611521c8c190571615972cbd2f4002a8bd0026c9b66b6144a17140564272a9ab1945d190009ac2b2a0a9290a7298260940a37c640681812115374a56a45b1715109c2a34c0435c05,
  0x940a190da6902715cd15095901049128aa370eb084640026b9b26d0aca8290a7298260940a045132f4e16b0292a8dd1907019588130640005d1c10a524541c00021c8c190640026c9b4aa1605f19588,
  0xa19aca8098252488c259125f22f8c4700026c9b4656284a190009b26d2866b0aca8098250284801c0819059168b362865124eb055132488c259125f22f8c4480026b1200801c2b2a0a9290a729826,
  0x98541b1492fc009ac090140735c2a2f4bd000bd1605d544bd001cb19419124dc36d5108c576b9ad13cbd0026b9b26d1202b2a0a92982602859168a51900f04c1e4407044c19370203945362cbf1e8a5,
  0x37400120a5294001f495488a50026c8266d9ae080aca80b60712205810480026b1202b2a0a9290a7298260940a294bd369cb190131c113120009aca829ca61605d5442a2fcea00c06020c2368009aca6,
  0x80a1e9be59780022949a374012709b9325b388963cc80211254265c4653b650c212c4e030fd38800134553dd19002264652f00d09001271e2264692f00cf300202008012692649080388002047d25524,
  0x2e45d00d3b3086e00225961f99be59782020089c280ab2b21e294e21e4f34693b1b8553dc6e00109466285707d468009ac2a464009ac27424009624c96c721ce5c4659464c4b3cc00894a0961f92acac,
  0x26a9a25063800922475f64e5f4009224792a4d5f4009624992cab2a20429ca6388f3164583685d5451a46525000090140735d1a0026b094f30026b098e20026b814ab002587e6022689b006599bc6e,
  0x8266c9b66b82207814a8810a729a5a96d40971c583e0a8360b638009a97d63a699a2108464f95a1284d7d0018e99e479558e0024891d8e9518e0024899d8e94d8e0018e9a2699498e0026a9a58e9458e,
  0x9b26d2a04844c8a1c1851c00001407309a1002099ae6c9b425290a75660881e052a2041200382a0b63c5b728eb1f89702d8c4400544c7066c009ae6c9b4a829c25121c7609835b48b731842458f00257,
  0x2a2048517d638a9290a7298260944d5646a550ec3b0009ae6c9b4a7298261220c1399b3b027544496088b25c995e0ec0026c8266d9ac25290a75660881e052a2042998f16d51684da1c11f5b4ec3b000,
  0x1c16d3ac06020c21c0009b2099b66b82207814a8812145f58e8304800e0a82d8f728eb1f80b440700158f0026c8266d9ae0881e052a2048517d638a429c251244d63d591a98f0026c8266d9ae0881e05,
  0x7c66c8266d2866b82207814a8812145f4a929ca60982512223638ec544700a84a12c4e885c7525548786b87d557a63123c958bdfb64813150e91c0009b2099b66b63e0881e052a20429ca60955109da1,
  0x82207814a8810a4298261222315c60885c764a1e1f48a2561f5c5e90a44f5398e002578266c9b66b1c20881e052a2048517d29ca60965a96c48971c583e0a8360b509e415c601ed9250c8a0a5683b000,
  0x9aca8290a7098251304f135578c62f3a00301808309072bce90881e37caf0026c8266d2866b82207814a8810a429c251c0ec6395917c4f13462556318bce83a4086a50707870001f19b2099b66b3b070,
  0x814a8810a60982500c06020c26b5fc54809179c91f48a2549243578630761d8009b2099b4a19ac7082207814a8810a4298260944855e318bce800c06020c241dae548243a45818452649901f4e9000a1,
  0x2bc26122231d849885c760a1e2661f7a476002099ae6c9b60881e052a2042bca429ca609825120e912c76728eb25dee630923b007055131d8009adad0100907cea34c5e09d523b0008266b9b26d82207,
  0x2a204298260948b25c997297800c06020270a8d03b0007c6099ae6c9b60881e052a2042a4a42982612223885c760a1e22c972661f5e1790a88e52171604501f5923a4007c6099b26d9ae0881e052a204,
  0x81e052a2042a4a429c26094482bc7619ce9880493b1ee8018c250925548f6002952c5380423074eb3a021141c90240535c760026b1217687e1e44c0901407488d71ec29601550026c8266d9ae0881e05,
  0x814a8810a6098258805c15caf3a007021133ac152bc009b26d35c04024c2439521dc4f630e80026c8266d9ac4823c9529ca43b1800a60881e052a2040140644dca8787e87d702bc008266c9b66b1c208,
  0x9a23885c760a1e13e1f7a4e8001f18266c9b66b120ec1d87082207814a8810a9290a72982688c8f255800a4af885c7609928784f1821f51d5414caf0026c8266b9b44823c9529ca43b1800a47682207,
  0x2099ae6c9b4761c20881e052a2042a4a429ca609825120ec2bce88805c15c2a13d8c3ad795548a0a8009aca429c25250915f8eb0026b5515214c2a5242a001f18266c9b66b2bc483b20881e052a204,
  0x290a709825120762bdcc45c6725c937fd7e23c25000942456c2bc009b20995e6d9ac2a96a5b970a87160881e05810a60984802c0c4487a6351086805861138648a255711d8000a82a0002a1244d3a42a,
  0x388f3468ea184bf09800826579b26d9ae5a96e0881ca92a205812145f4700aa5c979c583e6082a0d82c257985363661094009b2099b66b95c2a96a5b970a87160881e058120a8517d83e0d82c0400c70,
  0x2b21e3a04f3a48b25c994b0030191b4887b3a0009b66c608e9002020089c275d340095264534a4f6014e80026d830760015154866198001ba589264b2aca88111909803020c20a800961f99264b2ae04,
  0x7e602008012709b48c7b1f47e4c9e1251094642c1196f35c9f554009b66c63112002587e602008012688b25c997852c425190b003018d03b0009ac2c0b0009b6203ac0096048891f98080226c9a281de,
  0x5c000960483b1f9808020049c2749b2691280155878ac5bd32249345880527c9e288d7554001207b23c9157d2d2788a5896f00258120ec7e602008012709d26d5501529254924a9322455500258120ec,
  0x13d761ec8f7fd8027d5c575192293c4904201406380e80026b0a18000258120ec7e602008012709d26c9a4c976228952492d650935d800960483b1f92709b8093401570278a35d8009615d589090b93c,
  0x961f926c9a8084916582638812191b4ac036380060a587e6020080126c9a190852317b475880300340c57179fc2882c4ed8e0026d9b188620009608220c6460800961f98080226c9a120e83ac4912955,
  0x2692f272024d4fc27832014e03f00022487961f926e020052e8bca1009190b1355e8521058a1bda80026d9b18a628009aca18c4a10026b82da4002020049b2691b4748966c002048646d2b00d8f000e8,
  0x1d98f66c03829a45792f2252b211322612d2598a3f061149384d49e224009b66c614fc002587e60200c9b2692f0049c224874c92e8bc0c28537131a858c983f0531498b224009b66c62d8b002587e49b,
  0x3a2587e6020049b2698e2248220d8a78c526452d4b99b0dc388982e34d2f00c89002587e6020089a4d49e61538860619b99b0026b865850026d86d2e0026c8712d0018e3a2587e602008012709d26c9a,
  0x181e027c9e28c3a4d5f501452425da6215c1e8d3000e888a587e602008012749a2245a19c6812cd328104878ac4dca18bd071813827c9e2883e7fd351bc9514960620792240080802274671a10034c00,
  0x2791957565690848291d20d8a6459b4b52e4c800961f9808012709b14c526298b214832353247588260031413378005278a328c003a22228089961f9808020049d268671a04b34d04878ac4dca18bd07,
  0x2687634c4a164a3609e2190854760a6915d27c9e2883c4d9be3704322400224e888a587e6020089c26c9a1d8a034ca34c8ac8791e3dcf613cd3000050192f57a26690838291e47800961f98080126d35,
  0x9264b2aca881025290a7298f35dc805f8885e8a18bdc84504c12c0602022361be2781e5fd7b6718a3dc5234c00204822196a5dd0928c00961f98089a26ce82248263c89000893a2587e602008012749b,
  0x46c190690e384961e49e645e81686939ce1000e81d9a48291f426585e8a10be2f7204c12d4c2785e6f807020e01780012ce89600f078e4394491642054c64371c317896065c91780014c5262ce800258,
  0x48135412f1780022658094a7298f30816a5b0800800022658094a7298a39264b2aca8810a9290e23cc76425a48290f47cd32117e260e8178885e4e103c1e434e41e44a438e506420370200017e22258,
  0x12d693998827a2f674877f4a11a557178009624992cab2a204388f31645a19c4b390e60162f39ca11a557164009624992cab2a2046458a4b4594b8e40161839d85184bf16400960ae5b5cc4605a19c68,
  0x2a4e23cc5e5ac7c5a1192fc595b52146012178002a06814c526159662a1819c4b435110100b030fd2fc009b61a1a000080899602520ca7298a39264b2aca8810a9388f32016e17859148e86098a1f067,
  0x15059468da39c5e0009e4655a164001da589264b224e2298a7290a92a0ab0960428c2020c5e6920a43d1f16453148e86098a1f06712cbf541880b88e5d02000020226580948329ca628e4992cab2a204,
  0x5b08038400961f99264b2ae04388f32fd1a35ce7020493a8da000a429c9e1655b134bf002587e64992cab810e23cc836098a12c4e39a2f285571a46b39d8b6747c22400961f99264b2ae0429ce23cc55,
  0x371fb46483608d6628a00384b138ac41950158bd002587e4201c0a7298a39264b2ae042a4a4388f31d85e72c897ec0f078da14188385096920a434e51e8bd62ce615a2f558a1178004350e1e4e50016a,
  0x2fc00961f929ca60991916551184bd002587e4201c0a7298a39264b2ae04388f3178ae2f455150e81651a17800154543a8e80005e961f99264b2ae040807029ca628cae87a222a4e272d1f0481301121,
  0x2f40301808308e45445816000961f99264b2ae042a4a429ca6388f31244d391590146a39c611b1543a80017a587e4201c0a7298a388a4992cab810a9290e23ce1e2b8bd1244d281592b06a521502fc6c,
  0x29cab1c204888a31785872cbd8781204d217ed1920d82628a0138ac51c5800058961f90807029ca628dcb178f3225fb3840f07909390da1246454485181ec2f40017a587e64992cab810a7298202fcea,
  0x636610a8008946e494a09624992cab2a204094a9290a7298e23cc2a198621842627859538522b0e48782600225282580991a00ce738e1e160ac1c873521941484e565501ac26000209624992df9388a6,
  0x8bd9d284e755c6019800298e24498a1889922d195c462000a6389126289922d781880099262178009624c96c2a718589865d97c59002589325b1b8a8098550a9c6162619765f0980095e5a96e5c97a60,
  0x1a5051b800960821ed901980009a587e4a629c2516462160a31945900056961f9094a9298e29325b1c8739725d1344997e6617862138665506200225282587e64992cab810a9388f312c4e540ac878e6,
  0x1b86816202008a826a583ac49129822b0481ec8f57c9e615708608a4906e00058808022a09d26a581b8eb129822b0485bc7b6446e00058808012a09b082581980a888832818a2b04b4d537278a14e22f,
  0x181a71bc0016202004a826c209604b621372862f414691ad3862c3e2347a5808d00058808012a09b082581b8708888220ca0628ac12d372862f414691ad3862c9e0f87c5806e00258891de280ac1c000,
  0x8786e1bc491297663c64215d74745700d011b800162028786e26c207ec02004a82749a1da581c22263ca0788ac0c9352358a215d74760a02da41bd3857450231881bc007ec410c8a20f11a1bcdc76043,
  0x134e922d1c46c911bc001b85880802004a82709d26c9a082583ac49128643b06f6087b23d5548d2a13c065d5db76493190005d98f1bc009602b19182215d74745700d011900016202004a826c9a08258,
  0x4dc6f000641b858808022a09b26820960667ed8f778360dd3d12c4e4e8fd2862f198001906e16202008a8960821ec8f199d34886813a186146f5706600076692587e602829de0b9091209d26c9a78d3c,
  0x158f14e46b0bd3c1440016202008012749b082581b8641980a1bdfb20d8a12c4e3f5008bc6b284ad6a44d0b1560280019a58160a8788641ba020089c2749b080410d832365a24d4d513c0542da314040,
  0xbc8f255616fd621e9f30a428000350b93d180007c66c95e6d9ac2a96a5b970257e60285a155f60f835dd82e0a26c011449d268f00084888cf1738571807b23e21778f287c058792214c009ac2714c51,
  0x11043584df2387a6315f17c298653a58a180f5ba09c009b66c95e6b14c2a14a5a96e5c095f980a168557d83e0d7760b8289b00451274f5268f00a02700848372016c467181de36457059cf24c94599c2,
  0x971dd83e0d82e0a0a85114dd009e2177a1f0ba1e4006778c942451d09c0095e6c9b66b0aa5a96e5c095f980a168557d83e0d7760b8289b00451275d00a0531489a3c21a09c9c15c5a73c93251660b82f,
  0x11c3d7d56636cdc0c8030c4d14dc2e0a4006298812c280025980802004a826c9a208813752b59403308270009b26a029600a194272098f028007c6579b26d9ac257e60285a155f49d26c020065a96e23,
  0x249bc15c00985d214c0009a589325b16602270a80080a9704d124291c0e987875294f714592140290026d9b181144001642602a589325b9704913602008a82709d26c9a1c87309de26282812c7580045,
  0x3b259808022709a48e1e1c0eb2b1622548a4905700258120292a0ec0980a9325b9725d97e59808022709a3a4eb129121dc7414c57141931f9234921e228ac5885300259808012a0299613b781190b07d,
  0x58c2225ed34c260002909a588089c2a001028531c9e109d190b1e23604509c000980a9624c96e5c96602008a82709b0a4483b0531304f15c7d1ec7e58934784396853a00ca14222f14c00960480a4a8,
  0x961f9094a7298e209a17018052088121977459191f4955c427002589264b0a4277e4f3298a72ac258102620881219777290946403020d00980009e587e64992cab8102529c29099cb194581c9ca00c08,
  0x2a4a429ca6388f30164c96e5c1cc4d125175b4e74a0e68bc0e030a134818800781d4287ac6c060000a4589624c96e5d97df909449998531546215c0098663994530002709a1701805960650a8e80a400,
  0x1284b13a66420538bca14dc394e825148270009c26e02014060950b4284d09400808022749b268611b1014104d1a8ad0940009a1701a587e4250a45815c72061fe060004650909a1701a58728277e425,
  0x1a507134000602685c02018781d53116000060a84dd3a0e457000279624c96e5c126669765f14c55134731c81809a170089a01912628782052c0a4001cc729624c96e5c9765f0602685c022a0067f994,
  0x14c681585e615600a44b1384d4021e15d370f83f381b110827000702b22228057000279624c96e5c126669765f14c5e060a81a02685e1861473580561544d1c8020049d014572843e0fe2f6bc584484e,
  0x96e5c0602685c022a09c0144a138701461e1d52974c951340009e581224c96e5c0602685c022a09c014701461e1d5297509513dd30a4009624c96e5c9765f0602685c022a09d26e18018051cc2712666,
  0x4a82709d26c9a014293ac493b04d1dc7477ca18bcbc5ee1e4d0ac5bc29000299624c96e5c12427120182a0ec2689b09a17018b913402861941f9126444f1a1086162f57ca14bd3a1340009e581224c,
  0x2709b26806015123a6001d0eb2e440584ac4be1e4f44d4a4370e1be24829002020089d20c912412a134000602685c020049d26c9a014a11003b8bcdc4317b27dc11000009e581224c96e5c0602685c02,
  0x9400028b308000028aa060009602685c050181826c27028200a855150524280a000270600a09820094200001809a170089a01a5809c480a4971e08b4b027000299624c96e5c12c4c09c1809a17004a8,
  0x1004c1342a002699aa687d04d002673184c0024731440002483102a0001808025098271c4290026d9b18409c009b66c624260000a0942609c29094009a66a9a1f20a40091cb809c00920b20980099cbe,
  0x25d103a4268780b3ac8f2b1114996224852000010b47d1f95d6dd0913c0027c40130000089e2891a100000282d0b400094202c4020002a02a022689b2749c004022dc010000a2d82a000290a8290002a,
  0x13c4f000010b402060201492013c9f28853571096dc8625ce9098eb23d5f2b1720ba1e581132484f000011f47e45853000010b452480cf13d095704f00020060020042d0240501c4c13d0d6d1196dc86,
  0x1684d0026c902411680014c4d13400158571604d1644d0026891859002699145800269910570026a90c560026a9085300018174553dc520004f13c000b4010084f00c060210d3087d1f90e5944c13c00,
  0x330610002d0044d008250800343c222b806149b3600083090d0ac09064409b95a17a3c17c607551d200600002d0a87c0ac8359c2f10d647bc79180000042d0d8323245f0026b8f45e0004d3b84d0004d,
  0x19c000b40185c06014a20b0cf198009b60d194009b20f19000004020b42b00c06020ae6cd0f3082214860438e5189642842f8bd6720c855ed1d0786000025080010b461544360c8c9188000b4010f035,
  0x10b46685c050192057109601b75c8841a0000b4010942085e145f4641940601467425a46de0a2190e43c871e40f654f2150670002d0042a0946685c0501920570791e9b64599a210861516e4f83c,
  0x5917c1b09f11c4156c710026d8b0700026c8b46f000010942d0806819a17018051fc7c459b7451971f5098bc80579e4284415f06e0006b1e86b000250b4010a86a21db66689f1b1ff1ac009b66c6186a,
  0x6009f5792f11d4e52050248000b4010800a480741f47e1b0f242a0a155a44fc892348e7e090002673008e002472e88d002482d089002673047e002472ec7d002482d4740002a0b418082178bc0e285dc,
  0x520b91a0000b42a004200602519a178517d1906501406480681ac6e1a86f200811c071249158a80f068932410b7fc546013e068009ae2b24c000042d062178517d1906501406480714540f2e4907fdd6,
  0xf1483305b1700b40c5b0000a2388d224741f47e7e06e0002d0041809617014064806c151490f43524d488a85b4086b0002d080010606685c05019206009f5755e33c960e445104cc5b5434605403c12,
  0x38903c9b51503a5245b0002a0942d080011a06a1bc7019a17014064815e6cde57986b6689616e2a24d404f843155b94280c03d1516c000946e85c0616d021545b000180b40109617014064813e0f435,
  0x3117068000b4010602019a178517d190650140648109691b782884218981fd0e43d732580f0c1123c8631a5ea1a0000a8200b4010941a19a178517d19065014064806a200811a05b425a433e0a74010,
  0x8018506700025080822059716c00004200942d85c0501a144817d1906519867068046cd09601b733c8643c0f240f2738d4150831754951c3c8981a0002d0041a85c050192016c68571b31fd1645096,
  0x210864350f1fc6a7406f1c0681ac07065cf3b46e155b01a0000042d43d804252033ce5288d7084ca0bc2e590d50f01236c6b0002d0041808002094090901e4810b3bc6c1522a524931a00019d7d19c00,
  0x50de41b26e1508305cfa4546921cfc0f40009418080199b83527c4111d5b0d4000d4350003536cd64643500025080189b83c0f43556d4e0c8b9354130d40019c2d0042a008251906506909601a46de0a,
  0x660d51b80b680ca15043505450f06b000020b401080686cc040695e0d43d1015d1ad1506d1820c96215987fc6e0f4000b4250815d1e487571950c85450c6b000020b42000425578076cc040689f1055d,
  0x59c835edce0783d000020a82d004200945b068686cc045783d481b41ac831f1e60d8cf8a0c902cca46043049439b836000250809f2883c35d4035836044d50d800008200b4010942a01197790800d841,
  0x61c1a0000a0280002820008250042d0685b0d803020ae6cd0f30980088520f409064403bdcd9ba3c2015a179cf3b8892348e1685315857161f71640a000010082d080c216d0f6cd0e39462590a10be2f,
  0x2435088000a8250b401008180ac0a1d9a48290d181b71fc6a6001a20d670bd6439488025126c04e068000602d00425080021346f1c026221640682f12d530e89333e2a0266e4055a8f05e068009b66c,
  0x1044705d5b4550821c8c30c1a0002d13402080010ac6c1b95a1785f8f00b75d1820c360002d00425480cf1889f2883c35da504435000020b401094600ac0a1d9a48290f0682233c620f0126941a00002,
  0x1802b028760680533c9f0d43c0e9b85796403da442a0a1b10e56087230c3068000b4010944d0082033c9f545521786c8f10a0d4000082d0941808001181b70ac84069b3578040d4070884c574366c102,
  0xac0a124606dc841d8051992033c9f0d43c5244e1b06e529fc7a03e1fccd038ff8041110d210d800008010602d579a48290e0d46e7a14b1e43059035000250b49f525470ea265908c0d4000b42000801,
  0x6dc841d81d024070884c43e0a6915d0e86e3e0f605c0b455182301700018004fb7440d1e5150e800094010b4180a92033c9f2883c67d491386c1b94a7f03e044cd3f8ff0741d000250b42a0040206855,
  0x602552d491b8190002d004600ac0a1d9b72101a124550d8176e15e0652033ca20d41700002094010b4186000901c4c0666e36cf81386e3e5fc06c343354e0c019000020b42500436068550ac0a12460]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x104110002506013049022e455520110002d0084d080180942a004174255e115b301119572280b0600ac9f0f0191545442a3c178e1564831f06e4081103c10461da0307945410000010b4c935c1104400,
  0x5795c1140a014070884c3615d034794540a0002d0604d0082005d09578458a0600ac0a040111b15b5385e1263c4280a000020b401040178a0cc425b302d5d578450102c464600ac1146083214965b1ff,
  0x45a48290d0150f03c843c9991a41200076194110002a080250b4021340113c0a62c2b00c06021b343d0d3087a1fc7c58c272842f2022f5991d8f01e1797b5fd0e13010000010b40218017425190b1b3,
  0x5791a2bc410480019c2a08002004180b41013c0a62c2b1901142580691b78287f2610d0980520d2033d125803e0b8121284b1394d04400008670602a0042d08109041b713c0a62c980982b20d121fc64,
  0x48056d119041b713c0a62c980982b20d122100749d0d0340904ccd0c44c5783205c0d00018080250a95b50c470ec4e550170006d1a46341c130002a0042d0081013c0a62c7a1fd146dc1b425190b117,
  0x10082d0a5b644c9e8795f2b0100026d9b183034000a40a0280000402094200b42a13c2b0298b040116cd5e035205707a1fc7c451b7458278bc0c0b080285172bc961057c02800080180a8010082d,
  0x8480447b23c8a22ce93ac10024051312258a1e2b01000018080250982722c110000a0a418080251cc480342609c8b034000282a094290b4021cc481dc911ec0d1a8eb22810024051312258a1e2b00d,
  0x30c480447b57d612783153c17000250b4020800d0a401040fc120111ec4a170b00492000c06020f14411105012000250080d0a401080103f05c128480447b23c09014074891102c143c412000180a42d,
  0x100b030cc450370e47509912209b803daa1b4633f40f000100287204800894180280d004290082a1201123c7b04012280e91d45130c172b21e440bc038053fc100000d028180a42d0a8123a47514410,
  0x45c6601426448826e01a3fcfe03821090de074001b46918d57068000040d028110a42d041600f89f6d0661e0755c9642003c5c4170001020811044000081202818034100a42d00420019b742517014c8,
  0x35b45806603c9f0f8174481d0781a03c0003429048020a82d0040f0f89f019b74251719805078ff32c0e078000802a02c145b4f210c4e5401e0001200a250800d040290b4010a818280ac878066dc39,
  0x900004818080290080d0b4010740f465b700d6627980108c850d5b0259d12c4e11cce3f416088000482d0a4020040d03d196dc0800d662781d600c80259d04c1d000631b41a5343807400004290b418,
  0x13a1e3f41d0000d00829048010b42a03d196dc064440800d662781d08824098de06c1c320f40b84b1394d0740003429048020042d0802a465b700d662780907cc86a8f20b83313950098000a8440e14f,
  0x740003c0f0002d004020a4120400a0940d0600f279196dd6600c060201d448fc1e075201634982f024c803c008940d0a4120042d0a80203d196dc0800d66278a0074a10c42f8bcc80241353d452b04b,
  0xf82f0fc22129415146d18c0404c07020c845d0802c5d1854609000008010b404024c8010000600d0940a04029048010b402448fc1e0752011400c06020c849809088000741d0002d0a4120356059919,
  0x330220dc4a17142088000480a0604d0a4020342d004200742403c9e465b758c03018081d5114484a170f18f01407c5e0999d32c130b943098000b401320cc0b826000250082d03429004120a8a18bc0f,
  0x30796d41700029048010b4180344d0082a0942003c1d090266d005018666dd090889f05d121285c06942178438f1414283c1754403c0003412008290b401080266d0066dd0945c660141d03cc802c0c,
  0x3800008120a40103c1803425028100f84c2889f019161e40e448fc1e0805f00e000110b40f04829004020a806131161e43e591b70e514038172889f0681e3d04a038000080d0480f0b4290040345d16,
  0x3c2d0080d0a4010480e6d879058c800d174500c05c00048290b5090bd63058000482d0080a03c110a40d004200602a27c9e2884c0f817038c74242e6dd63324081d4791e81635d124601f0690b76823,
  0x40f048290b4020a80305da1039651e5632862f6983f05807024135144a12c4e3f405000020b429004120280f0342a0602005c0701409038036dd174642c030d7450421d4791e91204def56c4600c00,
  0x30b401034296e4030000e014390580000c2d0a4110356703800015190240000c2d0a412035660140003c120a42d008180342502810038170240700da15947958ca18bc05448fc1e0804c00300011,
  0x600e0240205c1d0b4160040301c040781356d4e1044a1711a678cc02c0400018034250281004802448fc1e075201314c00807800008030b41600407054cc01c000142c07400038051141a0000542417,
  0x101102c14308064587903850151880140003c120a40101c200440d011161e4f2428281540e0000404c1a0740906404000040383c010000109f04c000104c01c0000c170042d0101b030c8010000801a,
  0xa41245808000050080801800024160b40203c29004120a80700c18034250281004c1d014c9019161e5140301c010ff3d00e1281f448fc1e080700050000404450151880100000c05008120a4070040f,
  0x100000c25034fc0100001803128030000400c070242a3fc030000500c1500c000100901c2a018f401800004030300600008048010a406450010000500c210240002004010000200f1e4080000600407,
  0x100304c1d020015f00100001284010000100a2f0040000c0a1e0030000303418448030000404080]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1.refute 10 10 1023 63 677 56 0x7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df796400000000000052524000000000000014e40000001900006db530001b6d5c000003130001b6d4c00000353005c96d4800001957cf920011000000000cf0a45500834cfd001613405924eff0116150008242fb00965f07d95080000000000000000000000000000000000000000000000404010d74dfffff7b9ecfffff000f7ffdfffff8000f7bb7ffffff001f7ffffffffa008e5b86a3e3fb000000000000000100000000000000100000000000000100000000000001f80000000000001f80000000000001f80000000000001980000000000001980000000000001980000000000001980000000000001980000000000001980000000000000000000000000000000000000000000ffffffffff0400ffffffffff0200e4ff7bc70e01ffe4ff7bc70e81ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
