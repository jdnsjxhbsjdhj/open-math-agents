import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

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
  0xda00367b51088401e9f304c2600f4f9824120071fb6010080367e6f4ed36600e3f6f67b30071bcdcae3803d5e7e37278c00f579f8dc8e3003d3dbe371f8c00f4f6f8dc60079bb7db,
  0xed8078fea0979fcde8138972620da6db22156b809e854219576f361dcf49eff02835b0160fc38623074ba401c7f371b99c60071fcdc6e5f1801b3db6d401b30084827e8da8844189,
  0x4bd5e7edfa3d2d70a852171515f71dbdd748036601edfa427e6f579fd1c70964c41b4db0944ee901b5c2815901508655dbcd8773d27ca82e1b6c01022e6188c222e6006cc27e9,
  0xdf459c600d9f9825eaf3fa027c7edfa402e6c988369b61409806d70a0564054219576f3a9e707c03be077dd2186b4a80a0627bba7b98de9737d12150d9c8077e829f2e52b8b6622d,
  0xe773db3d07180367e9edf1bcdea0979fd1c7098072620da6d85026730b722156b80b9bcee7bd0a843dbcea79c11df01c6066b05db0046cf405a00f579fd1dbf4849ae027638f7a2b,
  0xf4f9919b9c8803d5dbed45801c7f4c47c5110076fcde188801ffe6f4f49fe00e3f6fa2ff007182601e6b69e800f4f6f8fea0979fd1e609855ae0271811b0160fc95cc00e304c03cd,
  0xabb43b0aa43dfa90008b75fb2d000335a0cea43340157ac54cd86c007a7cc8264dbacc9664802e16f4120800010904fd02dc998cb0bc5f5c2de825e003cde9e12592e8c46e9b7200,
  0xe9f50773d9de60b8fd5e32586a0509b128aa4adc51b4f66d2144bc002a95ea25100355a951288008851003d1e7f504b8fe651221ac880004bd5e7f47a62ddb0135f73e5ea9e11bd6,
  0x20acd6d3a1d0008561d890a00abd6122c9003fe23c7d9fabcfdb097a027e600fa42c1716e4cb1230135c291d2791041b4db6df726392879cc26890a22ad603818a98fdc647c7e4,
  0xb6a74d600f579c03e809f9bb7e90905b26632c4943ce60bc495f154aaa928dc91809ae148e93f72546b63c89b4d19190aa23a28143713c236e9a6381beeb765b1ae215b19336766b,
  0xea0a04c160bc771f23929509e1ec344819b95e4fb102a64aa8d7e5ead211bd6a7b43b0ce43d14d600f4fabcfdb0084bd013f30582f932c48c04d70a4749e5431b2439b9221ad7d66,
  0x31961cc28133d004d70a1adb00402e3df4d60486036ebc33b216dc0d0a41f88768acd6007fc4767eaf384bd1e60084fd316ed8b726632c399e8026b8508820da6db6fb8c8f8fc9d3,
  0xedf1fcdeaf38042413f41ac5b9331960e0d80b4943ce60b89a24d60300dae148ec8c9e44106d36db7140ed793d150d9c8740071c020408be8e000edfa78feaf3f98261200fa05b93,
  0x2c3988820da6db6e28131ac06d70a1c1b0160bc7647256b1509e1e036e62b123a63e7c0a150d9b8e40e01f62fd23170fe824257abea115002dd685f20801c7f31fd335e3f80367e9,
  0x9fa3b620da6db262d2c110c7b7150944f32231767a3b9f150d674010a801e9f371fd412f3fa1ae148bbc02c046c1d001c6f579f9b8b3580367dbf4f9bd5e7e384c25e8008b72663,
  0x23602c178ca1401e6e3fa825e7f4631de1602b610a002392a6884000b4885d254d104000084fd412f479f278d23974000109fa825e8f3e4f1a4122003cfe8097ab1a2d006cc0212,
  0x500004a279925001e6ed84bd1eaf3a1454201409a692e301866e301e21f18e30b00a38d7780649f180c803cc12f579fd1c7ed811b0f20b831ac06763b806870079fcde8097ab8e85,
  0x9b2aa9f50488c801e90aaf801e78d2f00020140996c8743800763c9aad801e60babc01e60b05801e8f384bd4d8510038e0402003cddb097a3d5e9f3a1718e30b009aef00a13ccb18,
  0x6b97c01db010d4002a100a04c820c90486451906401db359d00432000a840281320908850c97cb8320c8004094da6d7719115098326650011441657a1cc265981b1793b190d57d14,
  0x360005445100a04c8221864b05ada198773b9e89e71bc1585c2e00edfa7cdc7097abcfe82210c8260309ac05ba76eec11187905c0ad60b803693c9f09ccc00f48502800f479fd412,
  0xae2c82e00358d4bebe0a484d92b3da42b5515423c01e647a3801e8f3fa825e6e39e91cd63d001414faaaa121565000122b2ab28001c70301801c702a1401e8f3fa824d63a003cc18,
  0x47803cf1b47000d6352f8517d21361d10a062bbb8107a007a9e4570006454201409904582d6d08243229ac6a5f0a2f82e67909b0e88503660763c9e670ae5ecbcae52a03d2391f5d,
  0x100a04c840ca08b05ada4d0c3375b0c0f4559e93c3a1d000755e6c5123b640442b8d40350797d1e1c0e803d4f150003cf1c47000e88e42818afb20ea3c1a0b7287401e80084826dc,
  0x1d9727a65180595e7442818ae7a1a80c1ae37a0317c1f47438621d007a1d08e0076c06030017ddc1404030f47a0000426d93d001448e02215c6a01a820beee0e03d1e300009c2e2a,
  0x2d1602e840ecea79c1f018477c0efa1dc635013a4626c729d00c020076fd3c7f304bd5e7f4009aeed0aef411be794540a186b00800171508050264206504582d6d04a270e99ccc94,
  0x2faf8286c0c8876bb70a8bc630b9e0b0933610003cfeac007401e7f404bd5820c80028172f8d43000e37342e00f3fab5a15006d041b5010176e02001108405000a840281320b6819,
  0x818c001e7838a800855105832210ab8c500717cf0b249313e45000f3fab0228007a9c42700008e8af3628808e31a97c28201309c78298608001ea6f89c01ea7009800af51011c635,
  0xf3c18cc00428083221daedc763c5b09cb835330a459339b178b800f5378cc0042a895e160306442152f850500b0623c382a14874600717cf08c49311088e4a8117000017e90801e7,
  0x249209734cc0e26a5e32a090e0009ca90400510582e5f5f0515e190ab8c3af4158b0153647924961c95e60a05e2dbcccc000c8876bb70a8d406170ebd0562c5f4d8cc4917cf02e00,
  0xaa1e7c3a474d4723642449281e330002601ca250001910cf8753c0a918bebe42a895e16030a0b262cc1291c420f02c4e391b4491c0009c951c00101710aa20b0082e5f5f2bc0c15,
  0xdbee323565a534d3a74ea7d3773b5590dc8d001992491a6a1c01e94699801e78288000020c8810aa20b1702e5f0a198622b1805000202e0190a023301d44160b97d7caf0c8876bb7,
  0x2dcae521c47829e99280234400046a390090b3a3401e64ca4001e8f384bd5e6e3a0130d840003cde94b2380087dbee3228d4824ea9a5a6205389b3c1a6e56cb29b91a00ed9e0f000,
  0xdaede782f25920be265f01144af3a018405e414a4ca8d814ed23de10003d3dd48803b7dc4680028020c8f87f360a92443b5dbcf05e26022895e16100cce8062faf896489a8e2613b,
  0x480011c804859d000009ca128005f6bf400a0e23d26000b970b8000c00832e30e81044a20babcb82041003d0010904dba200000840350bb8c2c045105c0014010647c3f9b0549221,
  0xa1d26fe761c803cca345003cca4448002babd62251477a3d0d9c77005cf8a9800011449c605f6f47c4b803cde94623001e94ba5801db3e9f400904e332c960b31cce600b3d96c273,
  0x3a170041911058603111a086a5f4985492461201c0cbe108711e0b13e6c72361f3ba250b0f2508e4aa01890e8039f08fa96e1f1174b9461e14ca54ba60d37b371dd9ed5a1221128a,
  0x1b12736360000426db1800030821a97c04190a8114416579d00c072e08c4822180c52646248e7622a0602c844725408c436ca8ccf59c1c0a800a2579d00c3e1b6706c000c01144af,
  0xa11b800c465aeac869002c170a6a618801e80964084001a97d7daecf820939b1c80030020a9288e2a410d4bebe0c85046241142c4c6c189d10a0603a8b3016328c3381e17448f59f,
  0x3a2140e5c5108c48220b098601e1c8e3340821188d277cf4a49e620006444231f0549421249627c6e399db58d468d1a8a8b3b8016aac52d28ec005fb21735e3980032210ab3da4d5,
  0x450010cc1b1a1801c2471f91879bb9e401db3c9e401db3f1f800813ed92c6c244800f07ba5d315c88007a1fc7a0004a4e770079e086900060ca36010647c3f0a9288e2a410d4bebe,
  0x348b9148b3732996bab398800191108c9e3e0a92842559f1b898733b6b1a2d3a2d04ead4a24fc666e002dd70a6a722c00a2428d4bebe3b9e88dafd067e7e88449e50d67b2b093763,
  0x3ae6c721c2486b3c302a9403c8a1c803cfeac19d400181a9a55e744281b3502041cc00245b1b800653105d6c6200060c4af010549465364889e821a97c36361f91c5419118904426,
  0x2ac842800f404c2401c98a00018152086a020c8842a361f8f8724e9f0a0925e3a4f15e230bccc78293485c0018310d804191f0fc2a4a238a904352faf8dc171308c4473176581009,
  0x38242c7425a88d26c0d9c05d0b479730c3e2786a7db12683df0360004e3e5c00005ee4b00004278f1c80002fa1b0003017142086a5f5f00832210aed4285cdb8fc7c749f1b0924b,
  0x1f6640e093a6595e38348a800182fafa179836018401700060041910a086a5f5f0a82e280a08c4822130c46d3cd7e7898551c9c02ca20a0003019188a06a5f5f0842a46249606c39,
  0x45d9caccb641d8964b0059f50c256df09600f53847200f44046c000c00832220e8d4be152312454282a168b8310d858e8a2428a800138e8c4001801064441d1a890461523928c817,
  0x49d4388f0505c7d992812d0aa20b2bc61290f05c001801064441d1a97d7c23cf050a8280a928a6240b8f8a23604e64a0083a8711faf0509842741cabd1089511a4f22e434e89c77,
  0x348d55e363a0210a270e8000419108ec6f3b120003014010642a23120883a352faf8559e0b950a2531b8fc51402505c001801064441d1a97d7c24118502bafcf150a253140d89408,
  0x9e8a8a05e1b97c6cbe909b0e8850309dec081d8006a0371bd40806511d15e37000a85400152f8be3001a35227a800185400094b460001523522361a80de82a004b2526c15000301d,
  0xe8004e39428f800181b97d7d21361d10a0613c08100c0002018e3040003014320082a470b86443b5db890953bef0e076542d0dcbebe909b0e8850309e04f8060ec00180c8843a2c,
  0xda3cd81d0105492143211c2e1910ed76e24250da04542d03e3c751c86b5c38348b0533d078002864010548e170c8876bb712128763c061503a291f0206c3501b8e000403288e8af,
  0x2483d0a06510583427044086a03073d070be0f96a480e007a1f6380000832211c0f2761a0007404152491828643a2bd4404718d4be1b07841f25a2c9dc1e000c1d15ea20238c6a5f,
  0x10541c4420104860f01000301707af86a5f0780030020a8501c282a1681e311a858bea25f2142e742306cb80e0004e401700004278e078002e020c8876bb70a0548e4a320903a46,
  0x10743a0009807601d000641c2b0d0001c180103c6a5f5f0505e170b28808853a06c323412898320009c24320009c202e0009c2828000084f080f000081c0e007a0261200e241c00,
  0x140001c3a118be5e2700074300207168a82413190d00442b8ce8353617d7d2124be422271d08c5f2f088000213c389c001d3211082432d0c84c000e9905a542d0c84800070844200,
  0xd7e7a7428056fc523ccc4a4665e1f3d80e3f00005d43e007a77c3c0076f7a3b00238fe390003830231167870000e860040e1084544af2d098c8270a0a0442c14ed67bb7188002713,
  0x579d00c687b190bfb95f0c448492d3e02d1e130e4c10240a0f487855e8b43543512c00138790c001386900001d0c08405b5136dcbebe18890926808a895e7403190c1021d969f054,
  0x31d8b6a26800301d08a883caf2faf8622424982525e2a1d00c687b193725a7c05a3c261cc0acea125daf4a4d3d9f3495937a56f1793692c001d32182d76a3913400180e95022a2,
  0xc008420e2faf862242484544af3a018b464343e02c548f0987260816d76fb8dce447e2f204bb3a43148f43d3b94979ec4b4f1374d6b06199248138aee9d69af2d55ca96330aea39,
  0x320d406e31c0117ca20b2bc3e7492034b23106803d0fc188003a1812190d0542d0454416188d406371c1257c1f92044000109b68700007060a8242faf862491c0e4742ccf0c4001d,
  0x10c41a11321806c092faf848491309df214020b14599578a4503700074300e108081a5f5f090924608898c8e307bd008221602945b518abf6e599e89c5228188003a18121248c11,
  0xfedce843030be013a48f7848000e8601c0208890c860231241a5f1b2f862091b96470141666452285786cee0d000741c3106844c8601b024484923098742399664683800074300e,
  0x9e8d04e000e8601c21010342226321a0c1af0a00c4436da8ef6f3d9d0a77e281e1b25831000d406f4180003a1801038420d08898c868302f8be301a80d1ae307810442c516d42caf,
  0x18886db51dede75bfef0f0552c28178d874142140c29513db3016048cc7c0a18be05c569880c000109e1462001389c0018010384e3a160504e000e8384226320c44627da95b6f32,
  0x89806db8c88350283d21e157a2d0d50d42a000841c1d34180480d960990023daedc2212988a09a28000744c68b0d9d34280004a4c1200074300e108084827068444c64341835e14,
  0xdbcec5c0d340ac185fdc8446db8c8d9c54c8612f74a7b3e29ea55959abaea2a000843a0e2f99047b5136df7211300db7191069a09b67640ab4a7b58d4b50b3170003a5f3209b6fb9,
  0xdc844c03615ee3222f1209c1a683a2140ca20b10086311487b313b964a466502f3d900282b0b8182a4f69ad66649204e2bba75a6bcb5572a58cc2ba83000210e83852643008f6a26,
  0x70083024018e85814018003a0e0c008483008990c036018bc18170785812a20681006000e838040317844c8601b0315ea2020401a0c00005ce0d0007404210717cc80311ed44db7,
  0x29040c61519050d84c0b1d27885038bc4a57188f816170079e301400014bebe1b040ce6c811d00c1100060c6672ac8420000600c421a07cda7c0502800320e1603c0019070881800,
  0x3e9fad2060004c038a00800441d02860421a070081e0322edcca5d2414820630a850d93c0b1d05e254281c623e2b82c1600060876a22000740a18108681c030103cbebe089749061,
  0x603c0674361166c102e84c26000e994e8af3d1dcb6130003c048503a88021e03800440c0e814421a07808060b229966bb70818cce55364f10074428180ea2800043d29d716c9a90,
  0xb282c001d110381e020c814421a0600c38015f0b4884a24edf713cc88bc1a04510595e1e204b2521214978b73b9aa1d01b926e9aca9d00800bebe0b82c0c42039d0261b030003a1a,
  0xe888421a0700807b15f004206333954d8744281d45290b17b345720edf70809e6445e400596c184d48708fa78d20040022060744241dba127233060004403dbee32287dce993c9d,
  0x20000ee304000023503800340302874bebe00b8de804052891eaf0e6c4100623924232b2d940caf3008000a2d359540c000e814065f5f01810090097490610815cd885100040005,
  0x4040e1780400040d00806219e00800020292404000208b6e04000083a41020000e060100002020203c8601000102c0400010021f0080002300080008a2020001004]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1.refute 9 9 511 63 346 72 0x7c00000000000000000000000000000000000000000000000644800000000000000d48000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000f8a448000000000000000000195391200000014c000003520000000000000000000000000000000052000006d48000000005982040000004000900080000000350121002100002800000e30a0400000000014540008400260014310008400660000000000010000000000000010005000230a893800008801f2004f7ea00245fa106b42a1000043103000880001f6000fbe6dddee009780006d5dea00178000e6dff000960000e1dec00097000010282200680000001200000418f005d065e050001d601b075e010101b60000000000064000e06060800060012e060200000440120000000009840040000400a612200c00000000410400c000000120002000802822800000100031800000001fb78febfb1fba7fae9feb1806ba6048321080e005c048321c70e0058 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
