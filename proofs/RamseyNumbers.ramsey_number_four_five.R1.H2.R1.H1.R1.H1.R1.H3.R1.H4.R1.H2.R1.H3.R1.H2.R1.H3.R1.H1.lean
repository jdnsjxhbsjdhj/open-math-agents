import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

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
  0xc7722ca789a6b25a6800e3309a6a9a00124c8b24c8800c278cc8f2200124c7788c7400c278ce1f1d0038cc8b0900308c731bc1f8cc271d491240031be331cc7000e331bc6c00c1f8cc23080038cc1f07,
  0xd3a9aa6313c932500309bef114cf2400124c4f4dc4c00bef8cd33130038cbeefb00323c4b29d7714a62980038cc4698a600049312c4f1200311e3312c480049323d732300311e335bc8c00e3311c4400,
  0x311c007e1e5a1dac00e3300c0000a246415b5cda800e3307c6d7dd7000c6e89a24004935bdaf5b00309e336ad6c00c6d4dd38004900ad340049009d3000c6f095294a002f4c6d2c4b000e32f4bd000,
  0xe4000c0307bd31b6318e1af8f002f5492f6bdef8beb8fbe000493290bc2e0280915055b078f002f4e32f5bd400e278d0cb8e002f4bed52e3400c02f4bed51e24004931b028090040552f880036b1af87,
  0xe382e0bef86f38f19390bbb6c0cf91e4c48db794e5400bef0958b9400124c1ef4c02fbc440a025b70380d6318915f92196c10c18d1695e57401122ede4c0015857b1f9200311bef005779100311c25a9,
  0x57f9a0038cc6d84e6400e331bc2583e6000c6eeaba80052a9a4b066e5797e21816a856e5400c45aa6a800e3311605810038ebe396e5c64e5c00bd192e5c00bd30763f960014aa6b5b4b34dd306be1f88,
  0xe33095f58c19f7367f72018074e57f06860baf71002fbe3371cb000cab2cca800bd38cd2749002f4bed53e7000bd3006379b0038c61986000791f07bba9d217398e676c0136de539a121d200309bef11,
  0x8079e00124c1f11c031bc240a0259e5a14b17c48006b4e78004931bbd311c0307e3309bed566332eca97d546e70c031dd03b03976555bd067716545d1e596008015fd9a1839d002f4c6f00cb124bef07,
  0xd2524c1f8cc271bbe32ed2b4bca80a0245f1817fb240204d49e7c00beef4c270754ab45683d1817c69c0754800d26fbc1d24bd311c018cd2b4b02951552e7e743b0f43103555e7805bb434122aa1745e,
  0x6ec1254c00d2524bd311bef09d2b4b0cc32be03f548040179f0f15357c43126038106354800bd311bef09be15c56f9f57c431260381063e7c00d2524c2711e32f8cbb4ad2f2a0c43de7d808385ee7c00,
  0xef7401771bc68207e6100311c1f8c6097f61c73e7c00d2711e331bbd309bef07c01246334ad2c0ae74335d956cbb2a5f5951745e1e59667c020197f564601fc43a92eb668310ec01bc41fa080d039cc,
  0xce616786217d9f83ba098400c26fbc47a00f44957fa000309c6ef45da6401853567a00038cd2524c6ef4c46fbc2707c02f8cbb4ad2f2a5f4330c9525597654e6119c6604d9f020075679f10c6057eb4,
  0xe7800c6e63e5c00beea6a9800bd2fba6e9b0012cd374e52a9ad6f4cda866e55d2e5f880139ebbba00cef8e2795002f464fa000064159861c39bbe389e72611039e00349492f4c1f006334ad2c0ae7832,
  0x311bef00657a600309bef1165fa50012cd374ee86f8e8ba31c004e93a1002f4bed8be9000bd2fb62ba300300bd2fb627a20012cd374e52a9aa6f890c833a9b970103fe71fe10060e7ba1002fbc26a4,
  0x1240441100124033a7002fbc02a2a88000c33bce80049339ceb39002fbe3339ce4004900be8400beee6a8c004b34dd394aa6b5bd33a174ba5e9aa3db0591c06bdb799ba8041239474800bef11a8ea3,
  0x3a152a9ace6eea2479ce833e27aa0bf3a003a152a9abb833ce73aa8a891b3894b2f8e443504fa7d3ba96f048a42c601038a93aa002f4c26fb62ea41b6a400011ea00f6dfa90012403c0f00124037a8,
  0xdb01adb5b75ec32eac00e3f96d700501186e9066ea800e97a6db0591c36da24485ef880133ae92f8e5400bd15bce800c257b5ec00c47095c6890014aa692cd339574aa3bba89ce833e9b891ac2fea9d2,
  0xd3395eaf3ae23ac0c834121b7eb5bba241a04b26113aee885e176c3e540016470c9ec26687beb800bef096699a00307bd300553ad002f456bac0029ad6f4dd302ebe3a216470e93aa01072e8c79e61d3,
  0xd37ebc1a52800bef004cbaf002fb4dd370038cc1d7feb800bf602be032cebace23ab00307bd300632fd00124bf2fdbf000bef8cbf2fc0038cc1d7e5f8007494aa6830e5c3c0f6ee0c52cd374ed6f22,
  0x2f4c6d58da8004931cc7b6500329a671f0031c74924c6f8cd9b1ec7f67a66990031be3365748005294a0012c52b4cd369ad39d20c031bbb970f43ce576ae48641a066bfd7ebf808bf3ab1c470eb986,
  0x191c1ed400bd311bef0962d971cfb400307bd309c6f8c639836107461000bd0741d594ecc00c030759bb2002f4c1d2bec4004900eec000bd3079dfab00307bd3004a3970031bbd3074ab950031b5e579,
  0xbd31b9e27800357ec3a8e1c791f86b017a649864055c2ed800bd2fb49926003b0ea279704041e064e9357002f49e67900124d5b57d5800c1f8cd5b5600395e5fab06299ec3b10bfb201404ecd84ed387,
  0xedfa7e84156dd2903c1c015b64ba790dc6bee184019b600300c1d67ee000bd12e4b800bd3004a52900300b9fb700300bd2fb49525003a8edb98612781d075010084981505dc35401aed800c255054000,
  0xd798170000bd12fee400c03115a3b5003005ab0a00124c230ac20006d9b6003b56db5cbf78f9e7960bfb201404a5fa8ec1c11c3a4618666d80049529056970038cc1e979e400ed756d602e0bfb2ed925,
  0x63b1007b0067a705944ee402ee800c1d4451000c2f0cc30006dbabe3f08e5b0b0b82f70125a5fa70165d70000c025d97400d72fd1b3aee3fabea3b070470eab0aed40200f5fee52c07c16c91c0c8c66,
  0x700006d9b6001b67030dc3308e579706299ec42e0bfbcd5c0501387611b600395e5c18ec7b0a6419c2bb50075feea75194646067ad7802c8fbbef000bef114d3bb002f49ea7a002f4bee759d400e5797,
  0xe15b4e61845a83dc9c061a97abcb2608f22c91ad003095e97a0031bc47006b56a1ef78683775a800c6d775dc0049352ddb5200300e3375d480049351d4b5100300e3351d4400491c0e13830031be3383,
  0x3004f93e00300c453cc1400a5f01c0f06bf7a2e6c65c1000c1704c0c004927ac0f0100300e33019e8006db55e5797eaf8306019a6751d4bb0ec42e0bc32d53a219464e6e7a709c10140105977e183f,
  0x356d63bdda3981d075ef9c30741e0872470ba719305e8b51d53be0001f058204d7be002fbc25354d400491d2d9bbd003075c17000307c6d6def000bf78fc1b9600775c0703dd800497a7c153e07375,
  0x9e000c2355c370cef3690fd7000e789e000efa78effc0f07a1ec010ebe78001240401000356d61c21e06470fa29d41dd53a7d4705f0400198751dd99f0000bef09665990001f08149efc00c6f0952549,
  0x6b4009e00570f8fe59c3001ad6db049e005d5b08c3758edb0c0bc320cd259dba7e8415dd9c21e06470fa4074086ed6e0ddc3003075b96e000651d7a3e606bdd800bd3009da76001add59b6ddb589e02f,
  0x4feb400311c254551400ea125e87a6abc680897e4b007abc00c0311a0eaf0038cc470960279003ae1827866838bfd64bfa78002fb5916400309ad27800307abdc300279c2db6001ad6b4006d9adc11c3,
  0xebb04bfc67bf97ee500811163c1000bed6358c0049415e87a70c83370eeda980f0ef04090224b6ca6f4081003d5f304003095f17c002f4c6d2d4b400057a1e9dbb10eca07945526b405f040030000807,
  0xbb411ea00f49697bf3a19e003bb05d9e72717ec7abc6dc1066a9b0bdd8176f5490f7225f32670c00c013fdd8000cc3201c085ed2c113655e320c2c00c6d785e000c21b60caedea125bf00f70f5cbb061,
  0x19fae4b97e01eaf003086d82f0bb5cc85ad0c83370f87a986b1e7a69e4671817eeb80700d7b0e205abdc30030be87b0043afabc00c6f07c2711e305517d7d60079a9800c21b60cc320bc2ed73216b5c3,
  0x1c370c0070f95e5fb1061c30035c6b7086d82e0bdc3abfa949afce852ec13ae180631846c66a01bfc37bfb9170c00008075f96b18c5e188390de08c1000c016b5ac00d72a61ac79803b7e9861ea3b0,
  0xef8000bc2ed706317867ebba6c1377de3040035ce1f0ba5fb0ea019abc1d07945c93a705fb618c5e189d1ed8005f9d701c60ebbb600395e5c18066af7341a1806375c1708f24c2c00beef449d3005aaf,
  0x36a0bd7970ef8bf7aa1c2a9001add71c301404e1f0bc22976db52ec02fed92c4b41d07b24e9c15c117e01fae1807f1b3bebc438116a9100320cfc180dbd0f5c3002fb597c100300c1ea9aa400c26eb,
  0xa6466c8720aa4300cc35f0b91e24370bfa9f0efd806f81752e60401f1000d732152a99d9720aa4330c391d7c35f08711c3ae00d8161b5e023235194551c29f0c00c454751c00c454651800bef0057bc2,
  0xacaae64474ab800bd31b643c80030750fc70030953d4f003a06045d17a01f1800f12ee0cc30e242f0d7a9e4437f0b33bf6f8cc52ecbc01cab5c1986760601177c500329cab2a0014ad9464158685fb5c,
  0x1b967bcc3960c00cb124bef00bd373dc93801404ab8661ad8dcb000cb124bef00bd3c9dcf724e005012ae4e4671981a6518d75c6df2800c02fbbd307e31896280462eae1b46ced17ff2400c2707c6ef4,
  0xc26fbab87e1ac7963189635801900300474cb13850f74059627404a076f058800bd524c46fbbd309c6f8cc1f00bdaf70b975028090bdb7039bc0641859af857430dd1bb5c41200bcacb1891aeae60c06,
  0x6166be38b5d5830dd67022ae58b72626a4f24300097660c00bd06719b2c1b39f00803651931c37200300bd2fbc1f09c478c6318d8046400c011c938bb5436001612874742f00772c00300bd311e3307,
  0x80072169aaa4001dc800bb833edd4a06430e242f0d7a9e4437f0b83c37c6004034b94fa43c7be31dc23c8c33851e772e438adc800e1983dc800bd524c1efbbd300c271b02809bdaf70b82f6dc0e6f019,
  0x5281609c66e1c6c6ab837375e07f23c93c5002ee0cc30e475fe8181a535e17873c8d88619450202951b830038c62188003a0f2066dcc004ba90be06bf2290003c4bb8330c3890bc35ea7c2f1465dc857,
  0xe4789a8ba705b5fee69451ef8c8f5ee94751b482eaa93e0c00f12ee0c0330d733f0b890bfa9dca9000773cc72fcabc5d7065e0f7200372f12ee0cc30e242f0d7a9a43c200773ccf31cbf2ae475fbe3b9,
  0x6adab002fbc267ef28000781a4ebc900300c1d3a4e800d37a79d7c60038cc2585f1400e0d4ac7f72d975cc8720aa4300cea3e4789e9c16d7c2fee547be323eab5ebbfa520bc40014ac7f72bb8300cea3,
  0x9ac4bc560a67ef34004931bc1c55bbc0c715c70a465ccef10ec3c5b7cd00300bef1175856165957145e05dd771400c031bc1d9e694581b1cdf3000eef2406fcb002fba0280002fbc027c9f000c6f09,
  0x4d0236b80049300c46fbc271b162acca432e1eb30feef031b40f60cf31339f82315865a35aef38066b800c4700ca458801a10c8401f1b9af845f380049300c6ef4c26fb156ef033cd16387ab2b30febd,
  0x302e152b74ac01cab2fcc40ef34636b9c50682949d2f018024d023bc8390dd746b800c1d24c031bbd311beeef032b74a9280612b007290381916387ab2b30c83f6e5b40ec3d6b81a0a5274bc0600a74,
  0xc7a29f05ecbba80682ebe126a0200824010103d0f2ef83029ab040b2a8000199d37a749675f2bb006c1a0a5c6723b91fc02e63cbca81ccb9aeab00049300c1f1bbd2fbc44554a92806418f33290beef,
  0x1a466697d200307c6da5694009d67bf3066f4400bd27b9ec00ecbbc5c03ff4000bd2fb49fcf003a29d46cd33cc1cc7271bcd0031bbd30763bcc003a806dc7ab000f2aa3e94791f07be61abca72a1605c,
  0xca831cbbd06bb14071c671800ca854cbf31f45c61cc74e95c600065ccef10efd100125f2f12ec3b9d4bd1c52a3a043b18ef15f87f155a5c5000bee81a0400f4af11143bccf9acc714cbf2a5fb04c5000,
  0xf1716ec19aa8c04019c651b4ec4a99c54300c7d171800c4572f4400f281aa02ace97cd66aa3ca72a15431cbaf8f3c0471aefc5000f281a06fb0a019aa8fa5d37c60a7cf1785d66401ee40201bcbf1729,
  0xa2573140450f2046f034d7400c45735cc00c46fbc0131c5000a019af2aa3e941bab01af345d66401c52fa71bcfa674ebe002be430ceb6a0f1c600124bd6f6d3800bed39a6400c53ca06a80ab3a5f345e,
  0xc854ac7f65c8372e947af1787f1ba4021460882375fc9d7416ee74cf369bda830f34000b82fb0ec25e452f340071b14c8fa5d76a30c4304974cebe8066801d7bca04f4d9f398d7c6ca05c77200208873,
  0xdcba6e885de0f651e075e6321e1c7fc83d4be3b909c16099c7f5400e0d4ac7f72d94711c3c41d875e6321e1f20f37d4be3b909c16099c7f100052b1fdcb6af4c300d4477f7d40031bbd30755bd300398,
  0x5e400c6f095dbd50003314847ee052003d452b1f0bc2edc979ef03011dfd5e400f1181e0d4ac7f72d975cc847ac8188aa7c30c033a8bc30038352b1fdcb65f13d5d7321c82a90c033a8bc4003c452b1f,
  0x14ac7fcd9b40451712c57d15ce8913d450014551d460a5450014ac7d7b9b72608b225166d0004813173f3400f0f831e3c4618766054ac7fd40b82f5e404021881787af360ac9c52f572610322ea54f,
  0x5154ac7f720c0330d6a3f0b89a8b91e9c0100f5f51a90c8c71d798251800e3311609820014a04422519790014ac7f72d9783f1181c5bc31e07661979c8321e6327514300cc357f789148470bc08ec945,
  0xdaa54c834cd37219c35ce6031f0c76e385f0068e950000bc31a6fc3001465154ac7f72e97a61bb0660803e0e54d334d4fa70c0431c0f89e0c00bd2549500052b1f0b82f9c30ad37a7c0d25c078300179,
  0xbb94651405951ad4b9c3ea00f08876c52c197c1718837b0e5f0031197e5f0034d5e654003a7045265e4005154ac7f725e546e0e540b82f9c34de9fc64b9251740171ab717d4600146bb94552b1fdcb65,
  0xc7f6597f6aeb320120320d834c8689ea798e2d4fe2b1d53c00bb946514059514ac7f720b82f97f4cbe3a2e8c711c06be3fa4e6076c3408c9eec9b4030c9b7ea419bcfc70e708ee30c97c0052b1f0bc2e,
  0x1645be8b2e1542e0bef8b052e03d2e0014552b1fdc8300cc35e3aa20bc59ea6905180052b1fdc9455180553c300cc35e3aa2f082f00fa9a40711c39f6099c0207b149fd51400bed9c67000519450154a,
  0xca42f0b80e064561659667600008334be680583871fce65800c46fbc1f00655961787c67e6d2b2ddb7cdd9c000b5ad82d26d00124310c7b5a5f003099a14f002fbc0196518005172a52b1fdca5451aee,
  0xbd31bc46fbc25334a8234a00e0641843a8e2a1137b0a8001ed798eea3800789f74390e00300c1d9e9a000167a61f3a21832acbaf81545b9c1961d59600124c1f1bc02fbbd3094a9280612b01005abc1a,
  0x42e0bef8ee60009c1609832a8d257186071e81e1c7c825c80fc3d0f01ab2573c914f0b712c8c1d102c3c575e6e25fc5f60d871965a682a10b460f8b8b1a2a000cab2ebe0f8384fc760f800124c0307,
  0xe9c6d20ba4a4c0430800e26f8f0aa3304c230e2283ca930400490c330c00490c230800490c130400b0ec11e882e954f001243f37e3f000c478cdf4fc0012e5172a52b1fdcaee1645be8ba651b2e1545e,
  0x8f0c9340cd8d8bc0027ac080d03acf760002e0bcb38bc002fbaa1b80035edff17d8380d8596c671a65800ca36165ae2e099600361e0596000a852b1f0cc300d7c24b801dcaa305bb9e26f8a894516694,
  0xd33a76dcc1f0804ec8452f08e330cd2ba278ca332348e000a92ba202b8006e391e2437f0a392b2d02388f8608e000b52b2172b000010330c3890bfb2390e0d3035f0b91d8d0439cbc760eb3d364940ed,
  0x8521a330ad864bc002f416458022a4884572d465651931b4aa8c8b50031bc0307bd0086398c63ed1a90ad2d0678b0b50021984ccc2b800c7c330c3890bc35ea6a305f910dec512b9e0e1ff120e3bcba5,
  0x2262322000c0311c6f07beef4ca42f2b96d5743759cb4164580202e578012b4b50e09015d8b2206d8cc8800311c031bbd2fbc1d675b4080655db246c640025944a5bcbc2d21984e1b240900031bc1d6d,
  0x65838d82f2b17183e8fb6e2c91204ad88fd23a72117b2220ca342d0224ac330880031bc0307bd2fb6e98e630581b18f812c912857a9ee61b4ca89cad2a61f22400c02f4c1d8c1618fca42f598ae220ad,
  0xcb145ec89100246cc89002fb96489000882200052b1fdc9454b8a80c0330d6a3e46a2f0b89e9c1605c37164580042fa53b951fa9d32f8c4b233f1b7f23150647f53c777341d304c2e95d6e7b5e1eb17,
  0x223a1a8fb04979c2b2f8087732d4642b000c1ee82d400bee5a2b000223a1043b06c8330caa3c51250488eb0c84b14246cc4380c64194726a8a8000841ec5a60484000371276a23800223a1043b06c833,
  0xebe892244120d8100d821b88521dca20c00208838208300311ac48900088e86a3ec010ebd25224012a0671a373be05ecb9aaca865d706800088e8410ec1b20cfaf004a85ce8913c45103d12b0042a000,
  0x4125d35b70c812ebc03005825ec601b84110326e8afd2172219074c3487f230c0882419f08bc2f22240820c00c1f1b50489002fbc253621c00c1d6f214009e488ec3a1c52981a03104125d35b70c012,
  0x20c88ec3a1c52981a0314974d043a62386915b73b04541a400c03116848e00088ec3a1c52981a0310c125d367920d8120875bbf5c19a7c1b7aabe36ace83c20c0020c88ec3a1c52981a03023a79c9c31,
  0xe8714a60680c4104974d6dc320c3af20c69004a8ae85a172c11a400ec3a1158599f0a8000831a4592a3901a40020c88ec3a1c52981a03104125d35b70c830164581b6ba6a882bbec101054dcfa42a000,
  0x1a714a60680c525d35b70c2efb040415072dcfc8bf7a41b06df28bc04c41b24c100309ad4bc003b0e8525d34102105cb04ac00069223b0e8714a60680c4104974d6dc320c3acaeaf81e7c820c00223b0,
  0x384e33909c2d8f03bde4270007cdf447cb6003282e91a93e4e270b6415de2700040d02411df3900045d16465f438c004974c384fa3edd938400c6f096b0e00036a6f02e30800220a820fb0043a1ebc01,
  0x2b0001a488ec3a1c52981a03104125d35b70c83004baf2a083004ac304571567cf23a01b082f28bc04c41b18220909c27000a8c310c0c20f03debe7ca05c800c7d1b470ceb5d380bcaf02e0e1b7b0ec9,
  0x500ba00307978b60009c1a488ec3a1c5298c8f5ed7c680c1730f36a496f82b2a9193b3ed0ac0009c1a488ec3a1c5298c8f5ed7c680c1730f36a496f8613870ee890c410d35b710432dcfa0e907f1ce04,
  0xf44412b003007ac20c85be35a2f0641e359e9356020c11a000c03074ecc10038fe58bc0009c1a488ec3a1c5298c8f5ed7c680c430f44104974d6dc32049730ec3c308222b004020b621cba07cac00300,
  0xa240413fd12b0001a088ec3a1c52980b8350d3ac043af0073ada83ca8c4620c9c19083002f4c1e9d27000bd2a020c00bef009586900088ec3a1c52984974d04b23043af1a0300c5b70c869d789cd7e89,
  0xc01515503b554310c17de75761ac6c5fc025d4420d168bb4053800010834308c200311c0168016ed1e46baa8c2000831a088ec3a1c52980bb2eca8350d3ac043af0073ada83ca8f2319581d7873d7d86,
  0xc79515503b557880f4310c00939c34121716ec126f81a3ac035fc6018c61830e00031b5326c018eb000306fce704ce70031bc1f8cbd300bef11dd0305f6ed568791ad95dc4e7002fbbd307e3309c6f11,
  0x5f551550300c4e0035b7b9c421b1719717f0480201d3f38000c6f8cbd707beef4c0124545540ed55bdafabe431028095f4c26dc0e380e0002fbbd300c731bbd524c2711c1f8cbdafabe40a3817dc8720,
  0xc1f8c49300bef110257d18c611b0eb72817049313ac00c6f07c2711e317d1806c602611e4eb0031bc1ef4c71240c95655f200ff1ee2387986041b0e70031bbd6fbbd124c2711c1f8cc02f6beaf902809,
  0x24eb5fcefad15a563205c449c784210f886fb8756d520ed415341e02db33ac00c0124c6f11bef090cc0a024124f13102c173bc6b54a636f4020c66257c423bc00bef11c00124c417986831e4ef0031b,
  0x3251a400223a1ec010c5125ebc12a60680b8340d76aeb001ce83c11851a8c6920f2eca8acd70b53af8719c1d102046d4601841375468002f5e3309c471cbd307c6d24382f6beaf95f72139c330c80a,
  0x3f000ef8ef0eef10a81f0a5443d000e739a10cef0002f0c436e279c10053838eb0035c620672b0001a32a158579a1a51606c20c022202f0db2e7e488002efd37a704525ec2c40c834c2888003076a083,
  0x2f44c10500054bc503e5797c2c1909bce41000a5c15f3fcb0750300068f4888d70ace1c6701807e7c6ce6c603afd03d2f8edb0b4b6970741ef2c15bc7be11502000f43d0003d0453f0443d000bd15c,
  0x4750b9010e0031b49300bd3074a00e4a8190610e2f9ed798ee2f800c26fbca42f0b92e95c306fc3280058ce1c7cdb344b800ca42f0b838f3ac671c32ccf3480336ce12e0029740fb041792077a7f2d1a,
  0xcbf3115454ca42f0b80e064607368673858e1c0c0b6008252e0c8330fdb46fc3b0f4449c056bb80201eecae2742f8ceb58de31cdd4380c00311bef094907c0301a4cc58310d435d0e338dd8a8ce0011c,
  0xf795e5f0babfa8ec058e4ba70b4be377cb3e2c33532831d1d28c9824e318a4cc0b40090a3d900a328c00e5fa8e5419a390f785e03b8c70012431cbe00300bd31bc1d24ba12a4a0184ac04016af06b2a,
  0xea4322fadcb74dc0ac002b4b4b68be003ab40ca3002f465093000681103801fc11142e40af870c5615c544106682c3d46b95e5c0c065abbcc639b4aa0b6dc2d02d0006819860151ab2a85615edc18e0b,
  0xe5797032afef81a31c001a007408040e02b2d42d2faf870d1a0ac00bf7cc1b0be00307ac02d000680e02e01d0201045113c10b6fde3fcc198671b093bc79fbcc701b45709c2a0aca3d3414e49bc75c3d,
  0xcab5c198ef0ef74bc41f0a8d7dc4dc00300c1e8235c00273cc198c70ec453bcce002f4a84c70006801d020102e0acc7bf78ff30be19b9f24c561b60d0c8ced334de49b7ec02b0027b28cce002f870d1a,
  0xce0e700300690de000cecb8ce0035c2b0662b0001a102010070accecbb2ad73aee1c671b060370dd114443f02b003adf4c3210203e703d3740033b2ecab5cc87be373ad2d4e70781f414dc0006833b2e,
  0x8343881445bc52eead30d3414b24de00307a15300001507f244701d04bcf4b800c268d4700015ba93bbab3e10e00297707b03e000d334de49b7ec0ee0032a33856be32fc2e97cc7a8ec333cd2c4cd832,
  0xf0e70fc0ca5d1aec002e4aece9c1cf3f240780c00068f3054be30b0310ee5c586ac194c40218ef303000c030767d3100307c6e8443800c016c39c002b32a3382e15c56e1c6619cde1b0e724c6d43832,
  0xc1da7338001a40c0acbc95102c4fa1d3f92d438e70ef814c000bc310db8d0ac00408040302f0c43633b89e732a10053d70efe1c6780c0c00068408040acacca85615cce0b8de82fccbe054cbf31ccc3d,
  0xacbc9502ebe0dcbf3a1e4b5c70c67bbd7ea980733a781846c0cbb58043714c001a40c03000030bc14cacbe0dc0300049925ea0dc000682f069cbb2ad70ace1c6701807338601b0dc37444114fc2b000,
  0x4d537f250200307c02a6dad9e014ac000681a4bc14f8ecbb2abff5cbf867bf17e2b0dc0180704cdea67bb09053002fb4e0de000682f087c93a803d25ebef804802cbb2ad73ae19c611b1ca2b0001a069,
  0xe90530006801c060e044f0425000681a40c14c0101488cf75c19d7e01807eb8be1806c2b0ebf4025ce73c3bc2e409631100c002fbc256140800e279c3bc403bc0040925f3fa8f2c1a095d709400d334d,
  0x1c080e9722b000e9c0c2f2fde3cbee90701b7be837c90cbb5977a9c284306dcd004159c8880006801c061a675bf4bee92811b413f2869002f8495c617c6020c690006801fd001aa3e9eef0979e17c81,
  0x22000749c049300bd307e3309c6d2a4a0184af84d997dd9f850bb865d4012b3872b000c01d24931bc1f8cbd2fbc27115f52ad9b670bc2eba2774a019061cd1806318585badcc8301a08c170dd3449d5f,
  0x1b146007babc41514c001a3a1e9cbcbf78fe90ac1c06dea01b758ac0013ac14150701d4f8019ca97018122e8ac000680bc0c14c07f403b0b806e9eef222f8a985517f5ceb8ac6687f1846c05546bc401,
  0x2f2fde3fa4110451c0fc004887e469000320d30a220001a00701b2ecab5ceb87f200601846ce95461e4dd668f4004690006801c060302ff40530ec69e9c88bbc38112712b2f8a985517f5ceb99a1fc61,
  0xa61b6c9308e9c8914c001a0070180c14c6946b2ecab5ceb87f180611b3a5e79461e43166bd0004f414c00033c3270bcbf78fe929b1c06d0ee0d0c8882b00146800bd300554ac0006814c0603069f0c9c,
  0xbc4dde79530f0dd0006801c6901845374dd0001507dc43bc002d4d7c2fa8ec34dbe1cc3bc120edbb3f04335c00ca71f6dbaec20bee57701a469001241a76f1a400bd38cdb8690005314c0014f29a6b1f,
  0xe0dd6f47f4690411527000371220346800c6f09a20dd0006801c6914c060335ceb87f200be180611b3a51e4eb6680535cdd70fb640e973d11aea3b0131b035c00bd25546800bd31b94cf40034cbe0ef,
  0x682f4c0789f143522000bb461f12ec008a22b3311e0010f4792278d0f00124310c4001fc7f4404ac001a06018cd7cab2ebe0071a42f0b85514c060319a0170b40e97417a8ec1c60681de9fbe715bb,
  0x68dd064179bca9478b54a11d42d182ecd48f63e269040031b49300c1f09beef4bac554a00e4a819062c7e4a7e058174bd0f7b4f37ddf82f5280001903c79070d1478b42ed22b4933478007e2463cd33,
  0x25c001a1271800ca03a51e4d7cab2ebe0070190440c16439040006849cd71632acb8071a42e1502f156001800ce947c4ac798243d18e0c0f2f80183f41040bc0539b680e9ec13100fe86c70c9994a50f,
  0xe84320fec1b1c0f4ac3d9b60c31040bc1042ac01ec4859bc15070d1078d86ecdd0642872d0f25ca13b0f278a3b43028000a13c5ea7a4bf284001a1ee7e0bd284001a11d42d187aa3d7c0a12f64090897,
  0x40e97417a8ec01a07724e9ec1b1dbb16437801469b4322a4d16fec5b6a2d0e0dfb2428002fb674ec002fbc45982fc001a0d7cab2ebe0071a42f0b854154530180c18c60e959949c581e6801f200827a7,
  0x1400049307c000ebbae8598380e567410b42c0aeb50d041000c26ebb4ad5341040031b994f2002f4c6d5937c00a07ca9d413338001a0d7ca8071a4530180c15454cb82e0bef80a0bf3b05e1f0ce0170b,
  0x1f6fd1b4d7164bc14c05e3c69f0fc6ea2c47583206ef31439137c3b0f3ad411bd14000c03115a4df0006806c070a0bebcc1a1a432030bf01ba41f6fd1b4d7164bc14c05f0c4a1227237cf214104e783b,
  0x911e00307a1850000680a2fd03006e906d35c592f053014bee3c071a7c3f1ba1054504a4f2d301d411f9836c40b838ea5b80b4400ee720b4000c8346dd0400300c453d3c8001a0282f80c01cbf01ba4,
  0x6f5490f527368c52e4bdca0a53f424354e4b8828001ee7bcf13ccc07a0fd000c545d16464e37c9f5364a5900a5000fa3ecfd774bd000682f4b97d9eb3c4b900124314c500068b66da2c127003a83ca72,
  0x3bf0a9ce294001a002ad1494d41714c002ffa52f8600b4001a00c0180714c6935c28f1bc32f2fde3fcc2fba4014591b4bf1f4cee842db1fab2d450d3013051d6ef9d5ea044115043f02e095b747816,
  0x35c000a0a51745e3397e29400cab291572e0b82fb04ce000680a00ce97a60b46e17c02ad053ebf5ba6ba105f6c294b52e42b2f6c7db459294000ad046f57ce503d2f400004054f8b9000ba3c929048b5,
  0xbbec7013a1e93ca1b4a3000680a17eca42e033c36dd042fb8f2f0e43f004017a4207bef283810017811491140247af328c1420400c153a9a812006973f0001a2b4472f2204370e7a435c0439000c4574,
  0x2e8001a0a3a6b5b0a00ce97a60b46ddb06e00ab44fbaf05fa13f45417f6d2f40401519090f27442a3c800c6d4c464002f3a4010fd0000c14c2d177cc28c7a28c00e3efd2f0280317eca45bf0d047e481,
  0x2fbc31e9045f85b7e42e6dcba01005e906d83438102047f8454792e0a82636bab4c1cebcdbc048020f714466c0e84d9425e97c5ef288a20011f4824042400ca109428fa3eecc3e8004ea6a3f01f004ba,
  0x2c42a000f2177cc1e8285f85b030a3a6bc34107b7e42e2f0ba3f6fd1b60d0e0be810456dc4001404478266f1fe0f6c00a92e738fa314a245d16368e37ccd9424a200068314a3a68280305d1ecbcbf7cc,
  0x4c40c3bc2643930e546c0505009800c25af314002f05e5f8a21613128c00c1da6288001a028030a3a68f21747b2f2fdf30bef0c7a4117e16df90b9b72e8fd010051b60d0e040810454782abcca2b66db,
  0x3f404db0bd33b6d09800bed9b1f000bee7f1400009826000261787af30260002828cb92d42a0980c5f931ca459160cef0cfd4113abbdf907c81098000a07c1f4a24c46d31401098b5098001a02831402,
  0xa8001a00c296fdf30261eba50b46d008fd4f826000a52f0b90a0b52fb8fbf4260317eca459f0d04b11f9e842ea8dc70b027bc9bc0f426000680a00c0a826e97a60b46d00ab414c504f87cd6e9ae8417,
  0x31c6f1860d37a8e982607395065c71ac58d702a002fbc467d098000401000010d37a749410000280302603c10d3397c229707305014bc28fa5e985f73c5970db60a82c04000bd3009482c000320cdb0,
  0x33a7f19c61802a0b3a60b46d0093506c1a7202a000680aba70400c71bc617c60d35790a05d178504c4021b4833b0040b000e9c10031c6f1860d37a80a02a1797e4c45871eac06724e541c0a800e9c10,
  0x1ec50000680400c71ba60b46e1b4024d41b069c828800150ce20400033a6e946e0a8100b019745ce0702c0034c033a60a810ec3a8e541c0b1cf1f45970db03d0480b000c46e91f400c46870b0001a010,
  0x642600050d300c9d4107185fa8c2aec0285f931ca4590c6c7288000a0a2142fd4c45e140001a0a20a0a30400c71aa30abb0ea351d4c6e0c45000801eba8116458066c46f4321303d39c5000135142ac,
  0x68033a517c2c0a881e9810d4753d5355eb7890ef480b4021b826ec028745ce055b1048e014347288a50012428b4628800c278cd14a200309538500002a0400c71850d32751805f2885e0981ce55ce,
  0x222efb108216581d57b2c28c20b0001a00ce9810d4753e942ad482817c2c204a55fb040b0001a00ce945f0b02a207a604351d4f54d575c0b402ea028e27ad0c43b2b0c25aca50f419314a50031b988c5,
  0x9ca6cac0ec82003cc0b07a0a17ebf459043a8ec38fb1351d4c32033c30aac728c261b4823f488ed401120a505817a58260031b990a5000680a810ec3a8d440ce97a60b753d506d0082ce3fcc3f7c3,
  0xba00d065c703aee598d92bad32b4b18c8b1000ca33e272b6158761c244d90031bc2575308001a026043a8ec38ff302c1e8285fafd165d606ec4d47530c8be28c0c00801bcc820e039270a500309ad89c,
  0xca72a16455cbac70bc0c0002c0a0a30a810ec3a8d440cbf78ff30bed4c7af0d7e166c4704320d34c099d606c1a734a5223c25ac050103d209199acc20e437111bb2c4c9342232b8ad03000c0124c1eb0,
  0x1a00c0400601c690c0330d7910dc28804611539f040001a40c0cc30ce026cc72fcab5ceb86c0a000ccf35cdc260000c5f931ca72a0c033cbf38cc733cd737040000300c00028043b00a82c0305e5f931,
  0x1a29ac7c690a802d31490a80003010cbb2a0a033caf2d04000e27ad0e82800068032f8040280082a0cc2c040000c035f082c00329c7db6e57080a8000406217af8033a69a32570c330d42f1520004000,
  0xb9b70380d59af8e4c3a1679215c670c0695743a002f5490480def6bdc2f0240a0bac146ac51c81273c69002fbbd3006243a0e800c2707bd31bbef11c018a0100562c6ded1976387a4695d5a43c0e800,
  0x6ec60e39e838670e8001a02a030300cf91e24370b0102f001008be199b81a44d018e71a400beea71a4001a02a030330b002040beeb8bc007cc1985724c830106600307bd524c02fbc46f6bdc2f02809,
  0xe242f0d7a9d374c6dfb00438f0b0022fbaebf4597583a6f019bcc382f0cc3361e11c69000aa2a63211c001a34d0a80c0cc35d3030e242f6dfb00b002040beebafd167a9e4437f338f1203a11c691b5d6,
  0x2d066000680a80c0cc2c008102fbae15c8320866bf46d0c3890bc35ea74dd31b7ec38f165d62f0aa11e25324820003ad374c0a80c0d4330c3890bdbc6dc2c040bc2b4a987e1633082000680a80c0cc30,
  0xe242fe44370b0020d4102fbccbf74cd35b70e9bc066f30e0660b6a3a907a05c06bc82d000680eb4dd302a030350cc30e242f6f1b70642c008102faf30e3aee4437f32fd19c57198831b49c1a48285a17,
  0x37c4809800e87b04943a00325a6a9804324d382ace6f7d2f3ba6c2d00124d274a0a8000331fd6395d581000068030102f2fde3cbe0a8300cc350b389008010bfaeea4590b4f8eac0c000680a80c0cc30,
  0x1c400c1f8cde47100068030bf1ccec01872ea7b819bb1673081630cc34690006801bb85ac04007b539c430edfd1980003338ea43a1b8711b3a5e6072ca72a161996680170455cbb2f82731098300f2c4,
  0x6f7080731fc3071eb4700002f0b80201fc25ac300ddbb1c400030bf1ccec1a471013b2c2bb5004372b3890ec690000c1a4bf1cba9ec59cd58711e458d637be637ceb5ad0e45f6e2090f471001241c77a]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x1f06b1639882c5f20c26001ad20883002f4b94820003a706c41f0049519ab1c5f1f0005e04a1f3a58185f1f000030721cc7c1f000030680986901c025afc20f83dc2ba90e8591c076c36ec1f004953b1,
  0x8007212c0003068ede79758721cc5e06c1a807c501af0a644bce791cf04b00026098001a00c09ba2e98721cc5e801461545f00bc5e60061e79f6687f00586098001a3a90986900807f0b0a5ac3d0f870,
  0xc34021cc5e22006ee188c3001c23b127000e7f991b0880000c1a065c96ffbfafc370016047317986620061f000cbb2fcc47000333cd3361a40012c4b0004b150558004b0000c19325ea73d12c6017d82,
  0x1f0831605a1720012c0012c7c16054172001f0001a00c00826197a91f391e243728c721789c8047c001829e46028c00030680082619464ea43a7044bce0691c32a1f391e2437271829e46e12c0003068,
  0xe5e972e44b000100982f0c78909800098260000c09b251944bf0b0a27069bfefebf0dc01404605861cc260032a150701f069ce0690000c12c26193a90e883704581687c27000c02ab1f00012c4b0004b,
  0x296b90f4a5002fba94a500063270630039518279e63c51cc791fc086192d0141e2089c00309a30820000c0e882cb9b0ca811ea00fc3797a5cb9c2069c307c002f4c1d571a4000403a0bc2b6c011ea00f,
  0xea126bb7a7bf0322081ba480201c71f096b0703d31482003a8bb756d6032c230dc33b0208742d0021c549070820019c2c6ff022feee3910dcb40038c61cb1000050139f00807f01882b800ba9d419076,
  0x12c01fc56b45f00b95d5b580bc2e2949c1afb72b8331dac727000c01a32b800ea1c36b49ce5756d602f0bbb04b0ae49882e9efc1ac79e9a7960aff1905f00afeb1fc20cc9c00395d59c3d602eec12c,
  0x1d85d742c7070336dcae00356d63b2adf750c8331dba8b109c0012c01fc51d5886b45f00b95d5b580bc2e273a75e52501752add6a1ec6b2947b00300c45a0294004b007f15ad17f95d5b580beef2709c,
  0xd6359d682f0b87b60b9f17473023c517c820ca002d3b81ac37bab910f45d000855b839208004b002e57bf01f56d602f0bb08c370c6b7c51ec7517c606209c014825e4aeb040f072ed1c4321ec00d5b58,
  0xea00fea5256f0320fc15214021eeec18871174001dcae1c400e5756d6359d69ad4b02f0b8631745e18a7960871c9c02072c152476c8ac7c98304085d001821f4071c4370c96e1c40049afc6b463e5756,
  0x1f04b0e8811742205dbbad03728c7217ac318c00e5756d63590bdadd685decbbcbbc3f189701ec5d001ade545d01471a5c63ea05d001ad01404e7c7b17a79604751c400e5756d6359d69ad4b02f0b85d,
  0xd68ae2d16e20837009bb072ec1d872b1e7917cbc0006801807e64a31e4b40000c1cc749e4ae0003a20f92163a21c40095026040330c84b0eba818c839db92163a318c001a00c03fa837254098100cc32,
  0x1e4be154548243f51802214ce071bb10e6f1f03717ac71e2ef370159b9cb01a6d1d4ecbc0ab310d13620c43c1e25ca14450d8ede243097000839d8582f8001a00c18c1009832bb654d5b590cc7c12c3a,
  0x284d9360e043eddb7cb228400030df0703a310d1360e08ed13455f0380000303a461114363b7890c380000e9074310b788df002d6b5cb236400c6e8b284001a00c18c1009832bb4589503312c3ae4ba6,
  0xe99461e1bb1e4028243f215649bc3b10c9705ca1b281e374603b0d92acd8b7add2c8970006803063040260caed162540cc4b0eb92e9879154548243f51802214ce071bb10e6fb1c78bbcdc054753741e,
  0xb7add2c8970006803063040260caed37254d5b590cc7c12c3a2f897d685d05ce001cb428c7325c001a2545b8820deb46ec1c380000306818c1009832bb4be370159503312c3a15055e48ce162c7bbc1c,
  0x2f09715055e4858a5f8751a090083f215649bc3b066f1284630000c1a09718c1009832bb6540cc4b0e8bc15055e48ce162c7bbfa65181c1e079009bb8243f215649bc3b10c1b064dd284603b0d92acd8,
  0x1f04b0eb9233ac7bbfa65180f0801c1e0050105e1e4026ee97414ec827cb0dc1e181bf3752b1001905c3cafa7443e6d2eca9345227e0ed7891391e432288a00068098100cc3212c3a950dc05463bb471,
  0x1608ae9ca1004052a47000300688a90000c1a12518c26040330c84b0eb878243f25c64197332383c0f45eb02c80180740ca10000c1a3a6519c61cc02182bd3b00425c001a00c1605515063098100cc32,
  0xe8541547022b9233ac7bbc0f0801c16478014046efa651a97414371780207ac5f2cec05c606f4dd4ac3c1fef11c00015454040330c84b0eba704525b1056165c625c60106ac6fc8a0032a1c05515063,
  0x1c0290f2c80a400bee581c00003063098100cc3212c3a1c00f1c458e9fc61906570b9b0a4200053503c000304b0e80f047c6b106403c000eb92e8859707a803e972e40f0000c1a063098100cc321f04b,
  0x45c6e985f1c879824970fc110000ce9d25d441003c26d575420c650448e6205e0440003065193a74941118c26040330c84b0e801015770fc290801cb23240f01b6d0110000c19464e9c26040330e935,
  0x20c260cc321f04b0ebd0ef002c809cd94621ec1b0000c03c8318c26040330c87c12c3a0445dd941be1f2100405c8177044002bb98e645f012ef06c000300f20cae2d026d5463040330c84be9d25d4754,
  0xfeb7af40204400c6eb30440003026040330c84b0eb56d646303c83d68ae0441be639917c040700f000680309cf4002070000306803cae18f2106c0501186f007f00b9f06c001a00c0440fd5810d675a,
  0x1a00c0440fe5fa8ec43a00801ee81b9d464195c1e6c5806c000440fe579706426040330c87c12c54155ae824600fef306c000306803f97ea3b1c0426c0c100cc3212c832bb06e63991805f010a504472,
  0xe95abf2bb41cc5e00ba7058174ad1cbccceb1c3d9b52843cdf3111d460bb3523d8f89a04400033a80643ab1b57181c5080000440fe5fa8098100cc320e81b072c41585916d4606c001605c168a907000,
  0x170792941b000100cc3212c3ab1056167a21548abbc20003a8040330c83a01404e1eaf069bf0804106c000306803f97ea3b1e5419098100cc3212c3a0441b01404abc1a6fc416e4201705af387582465,
  0x3c0f000680302603f95e5fa8ec41106cae0400501186f007f00b9f03c001a01103f97ea3b1e542606c10ef768da483064330c87c12d7700801ee8a3e1fbb17b16c4823c56c535c3904000ea01b08058,
  0x501309db74101108040106ed01abf1ac7e201cb06c00c26670800003068c7cae03f4cbb0c21cb6d9e76cd6d3505c11018075e3c722040067b706c00c1d4204400030682b80501186f007f00b9f04000,
  0xd2fa2080001a3c703c14044062b8b12007f2201321f1306f4dd302b6f02308026080002b8b6bb445110792d1fbe9825d3f50098000c84813202e443d08c001a3212b80fd374cd971fc802b06c02f1c19,
  0x4083d0a400030680080fd32ec1c8121f420c9b225253505c260006801c023097a12420000680300fd301b0800201eec3154904472c8a9a04a791f727127265e81b000682b80f0abc7050110188808325,
  0xa42b03f4dd3087c4fa1d3c4b5401205dbb6f0481a482130001a0ae018b1e90602d19a12c001a38e0e0850e83212837f07b801845002fbc45600e8001a00c03f4c00807bb0729e727099509b322c98c2,
  0x3c4cbf813bf0de188000301bd5b580a42b12c5516d82e986c174000300fd374c1c879b07a317c5b00279f147a154000301bd5b580a708c370c03f6d117501335b04f6c37a79c4c79d3d9a15000d4030,
  0x8dbc0672c588700000c1a01bd5b580a72103f4cbb0729e582c9c6ce9b3d1c326c89494d765ce417c833c543c2018405e0700000fd31021c33c04f3937870003099987000394e3b9a0c837ee06300029,
  0x150001a00c040aec341bc2356c33580a454176ff19c62e538ee68630c83701870220728041b0006803010176ff06f56d6308c370c18854e502b03f4cd3504ec06301b8ee68370c867194700a4a36086c,
  0xd3504e5350c4fa1d3c4b2f4c105c620006803c0b08020002fbc012402809008074c93f02c126ec0b0002b03f4cd37a841069be054c4f4fe8ba31ac5d000680afa903f4cd37a841314ebc22009bc2143f,
  0x410aec34855930cd430817714c4f4f12c5516d82e986c080001a3a809012bc0c10185d0000c1a0100ac1bea43303f4cd37a84130de53501770cc202018b1409022049bc3043d019bea6413080000af4c,
  0x19d8662006174000bc31e2436f0dfe180614ac5d0031b52c5b0000cc7f58227560800003c2a0401bc974be8ba31ac1b0006806fa803f4c08007ad05509b2706c00030200402b06fa91044003f4cd37a8,
  0x306803f4dd330dc841b0805dc33082253ad9419c81440080730855db727db026d6c5006c0006c0fd3420c845dd9720f4fbc0bc5d0000c1a01b03f4d080aed305b00bd00bc310af89f4f880ff8717465,
  0x17400a6c300edf92b03218c001a00fd334d2072aca455bbc57e9006e8859173a31746119bb50dc5d003b0ea032b10331840003f4cd3481cab29156ef17057e8cba3f0e4174000bc31f0f30ccf3215400,
  0x354136f8406cc3cb2cda8c2e02c06c0000fd334d2072aca455cc332ccc303b9f90c86b0000ce8c05013b3ed066000680301b03f4cd3481cab29156ef15c5ce8ba31646c9a801008bf1c8731e85df4063,
  0x85ccd1c4004931bbd307bec0a024741d5946458b00c0119c5615d434e2c105c5a1cac573c4a076f01c0000306803f4cd3481cab29156c11c8330c861b1e06e8437c53af04802b16f208824019276f299,
  0x2072aca455b04721946b1b1b7ea4eeec0300b1cfe440204837bcac50184a123c16f038065be1c0711e07a8be2e2606c0000fd374c2072aca4556f0c834e252589b87c7a00230898c81e0001a0b02aad5,
  0xc26b21f400030771ec00030721c4000307619c0003f4cd3481cab291545c16ac11740003f4dd301bca72a204551745c16ac106c001741b03f4cd3481198671b05d0000c1b0641b0001a00c15c0fd334d,
  0x1d9d40646b0dc2cea4707581a00a990587273c771f448bb405bc44df04436e87f200833347826213134008ca318b89520c001a0b02008000307c01668521a244ad86c80000cf328d08422e2487f0031b,
  0x68022c0aa22e7387e1712891bb6122b4180031bbd311c1f00bed8e0bd660b98919792634300155e576ed00c3712967022ae5943800c00030680180fd334d2072aca4556dfb0bbc5d198ee0c39106ec1,
  0xbe003165906f0196396659c0801d91ab86d1cc38ed1d66eb9215c1e0c1cf4e6735795d240cf3284a342ed060473320f06000c02fb49309c4408028096dc0e6f0190615d57bb415857b045a1c9d66a62e,
  0x73c5d20c09324d389009000838bc9802400bd524c1f00c46fbc6ef4be18ebdaf70bc0a0242e6dc0e0356600c180dd5d0fb9262804647b41b403002f549307c6ef4c02fbc46f6bdc2f028090b9b70380d,
  0x33c9430ccc2461226c0a46d2392cf79164a420f5034f93ee378e0ea03400b8ae43a40d0000a036448f89f028003d8f59064a4280d002483d8f5906494280a0000c03f4d06f4c2072aca455b047675072,
  0x8480a2b4030011b48e4b298f790a454200e0000c1a04d03f4cd3481cab29156c11daef174661ac383b8300182c00bc1e444a095b7ec01b750196e803bcc450dfa91c1d61c9cf1b0092c0aa20217230d0,
  0x2fb96c0a0000c1a00fd334d2072aca455bbc5d198ee0c391b04761ac376dfb006dd40642c0087273fa91b077018707581aa644d0e025116f3f04036e84a034782c0aa20217340ca33c9430ccc2440e,
  0xa4802034000306800f2903f4cd3481ca855bbc5d198ee14830e46c11d86b0ddb7ec01b750191c9cf0482c00ba92a80d0e1be038cd85e0f8588f00c00886102340e0006802bc1010afbb611120cb8800d,
  0x2072aca455b04771c876175b7ea7b073c031e00d7580900c000300303f4cd3481cab29155b7ec2c11d87273c771e2ef174663b830e446b0dc1b750190b3a91c004bb40d1206e1e88e8bcb303400bd192,
  0xd002c0e30fd0c3e0b000c4344b843e0000cd08380000cc382c001240973f09400c1f8ccf8250006801806003293e4fb389d907800490c6060001a0aa03800b72d91e09b034001a002024000300fd334d,
  0x1234864114800b8e3f398e8485db772e42784d000682c04a000c13c4f37a1e7300470000906c0ff043cbc401bb422090dd9cc1311400030740f800bd31b6443800328063290180430485c202534b0c,
  0x148e3e8e11340a0000fd334d2072aca455b046700c330c85d836c7e8461c507b1c40d063af0241206e0b0feef1986c3742209eedbcc0a0140423838a64fa3842136dba304471284d264527d9f82e027,
  0x148000311413400030fe11c000310109c00031000900003f4cd3481cab29156c119c030cc321760db1fa1187141ec7103418ebc090481b82c3fbbc661b02704c1f3580a6e8c111c0612838a642436eed,
  0x27642944a01480030728935dc300e579e4c3c052000561346b9144d00328063a114ae11584d1ade5084db306e4129068d0210000c4406b0000c4485600328063a10902711dda084db306e4129211363a,
  0x2072aca45506eefb046619c711ec6c00c330c86182ec70ffa1c53af048090340e0601e0b0380fa0d10045028213488b250c11284d1482409c478e003000c1ca0522dcff41acd76ee48e23529cc0398a4,
  0x15c5d03f4cd348119b2aca4559a809e880a037a401bd0e8c011646311043ed4d7060610e4122e81e06000c266907800c4660060002240e038004e9440640e0000c1cc0d003a52fc6e028001740fd334d,
  0xc9420198180000306f9803f4dd32f817f890a031b05b719fb0b1c0d0000cc340a0001b03f4dd3329ca8811545d00c57e8ba3198599a8090040a1c40de900603818829fdb083c0f41d39f051840300003,
  0x106abb6bb09eea828220a02c08800030640b0000c83300cae06f990180a03c617e482c3044c2314188280003f5903d09c0000c2103f4df400ed002509000033410840003075080000ab4dd2c1807800,
  0x802f0c42b0db89004336058817bc37e42c0600003f4cbb00900cae06f9901b980834db045f0602408866013a91aaeda4414a48de1b81708eea0600003f4cd36c100c1be605fbb0092bb990183209066,
  0xc46aa09c00bd300a70230000f078181c40306f980818119f27d374c0c8612e7a3bb73d08b39cf394107265932214c22000032b81be64060280fc505404b0c30708088000600fd32ec00cae06f9901b98,
  0x807f097a3083d0080003c1e0607100c1be6020604aee674dd302208c040066af0831088000880f078181c4032b81be6406e600ad374c0adb7ea6ed0a5821b82309c37123b8bab0c06708f1c2300300,
  0x221071ec3a800cae06f9901b980280fd37c2e2791024010dd82ee06ec33a2063081abc77501906000c02ad0600000cae06f9901b98c9c0fd301e060671c42228c0909b7614061c8802c980200068,
  0x19008841c7b0ea0032b81be6406e6020b2207058375ac09004de05800008841c4032b81be6406e60200280f0f43c5afb881c090070c123089bbc7050220000306f980801e7e83c07800bd31ba781e,
  0xe6406e600a03c1937bc705f085430cc7408e28080000d0603105816003a8034032b81be679803c3007822ba8160ec08ecb8a0131d13016002f549307c02fbc46f6bdc2f59af860d84021670dc3d57408,
  0xea0032b81be64060280fd3016bb00906389e442f0dc24ee004c3308f1c11050160001603f4cbb009ec3a8034032b81be6406e60200c4300901e0100874eea0683c54087b2014057c706000ea0032b81b,
  0xbc31e24080000d00cae06f990280fd33a80582c19fc3bb009090040601e04c1af1dd3c2008c33ad0200000cae06f990180a03d5013014c33c7c201e000670b0032b81be6406e27917f43710fb806000,
  0xc803e502910564034000203200c1be632703f4c00b94105640980d008001a2b403400008032b81be640603f4dd30042e53a4fb05210b50241d0541f092c20344e00800bef0995c0d0000fd374c021b7,
  0xcae06f9901b98d232703f4c008090990214347288020000d00cae06f9901002d4408d57540cf98080240bc13a6f9b0b0017e90213c020000306f9803f4d1805fa5413064130031ba281300002ea008,
  0x831034240101305b0cc20c1047a80080005416000821a4150000d00803d400806f9803c1404bbbc4c17d3eea0fef31806ee8813000020c4032b81be6406e632703f4dd300909a6add804ea02903400,
  0x33b30680004c2df400ed00250600003f4c0580003f4d04c0000c080347c03c000b4020d40d0002d00834020000b4020b8030000fd382a00b25a6a98d2ef7c929bce73b0080000cae06f990180a02032,
  0x84ae2239f1c45e2d0603ac1804069bb442ea01f728180000f0341305012eedbbe841f0001604c040141f204ae04399040000781f0000d020030681b0b01d7e79b24c6f078000306507400033b406c00,
  0x7e9f921086161c908c0003359030000b40302016034130602b084221605c16ba272792ec0220002d008030200d1a442e383b060210198412c791f82c81c22002f4a7c21000130b4030200205806204a3,
  0xe89c9e4bb00540030411ea0110000f04c030b4060601e08810e200ed975603023f4fd0c8055ca984c8406000020582d04c030200d11b5aca88115423e4ba2160597e423000030200d05813207b02a0b9,
  0xf4c3f078aede088ddc04d4bd0c14b90c7c3c8c3a0775f6075e07c0000c0803458165f90780004c160548128c7117a8ff140108188060000b40200c080580d04c2b0544207c11c230c02881084581705a,
  0x20b41300c15060011182303356038040141a31c1b0740100008034030580f04c2df4c3f0541fe882c075f97eb9b0f0012e7880143a0641cd7c49082f2c8c6ad78a500400c45480800000c130582d,
  0xbcb2212726e68070000701c00010a52a47101c0000406018001a0070180000c020b7ade24420c7b501400004090100001801004000b40200c1500410eb78910831ed4010000f04c15004140482004001,
  0xb40d04d3eec005ca88107855e8b920100001013058054fb01c0f0601c0901400013a6518710240004c0d0080302016010060b4054fb01c0f0601c5b067a80b01d1abc5c9c5f7e846147d30f1b405c50,
  0xc300200002c20020000201006044020000203c12008000040504c02035bb00800007b0004000080d03c0500407004001a00b01c000102d0ac050000300842008000100800c6900c00010100100001016,
  0x100c02e88010000200c1e008000081604c8100c00008130040503792004000080a0080000803]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1.refute 10 10 1023 63 1106 73 0x4000002d4000000a500000c494000000a5000000294000000a5000000054000000a50000002d4000155b50000002d4000000b50000002d40000001500000029400000000000000000000031a5000000000000000b500000000000000000000077df7000000004000002d5000000b740000d6d5000031b74000002dd000000a54000003d5fffe00000000000001bf7fc0038040000000a000082000000bff000000000000f9fe48a77ffbf0f9fdae9321efbf00f7fff98457daa00000000200400332c860048040f3e00000850008202c2770e206c20002dabeed2000000fceee1d0e00000fdf65ec26420000c002642002000fceee1f0e02000742e29c2600000375ffffffffffffffffffffff000fffffffffff001ee6c007fa0031bf2800005a804205f0000204961861a00000204061800378eec4039e9861ff1b3b000000000001008000000000009fbf0000000000048e200302000088108000000000014c2bc21732800d3ffffffffffffa4ef7bc71f95ffc4df7bc78e95ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
