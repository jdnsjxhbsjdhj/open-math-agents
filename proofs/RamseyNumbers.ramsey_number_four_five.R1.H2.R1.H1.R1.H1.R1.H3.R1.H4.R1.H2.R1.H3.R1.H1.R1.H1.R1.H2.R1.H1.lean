import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1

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
  0x8a62a9ca9ea7c00a76262ae9e002289c61b9c800a6a4e86a2a002278ae290027193a278aa2700228a6a278a62700227a6a288a00089a9d89e270029a93a4e00271a6a729c40089a9d9c6710029d89a26,
  0x29a9391aa800093a80a0000a6a7f9fc00a6a7e9600089a2e95400a6a2f9480093e718a25094e5948e510024f94e5596250002718a24f94a4f002718a24f9464f0024ea6a4f9424f0024ea6a4f93c00,
  0xaa800a7c1a944260c41f08c10a82a5a9854a9c5f9ca9eaa2a900226a764ea6a7d2c27e79ea80029b856a70029a9391ba9800068260c6a2a8ea4a940089803a9000a6cdda8c000c426a86a20029b34ea1,
  0xa1a8533801370042c0e586c351785f6eeaf00226a6a75ab676ab800a7626a6a289c4ab8d0ad8d5efab400a7eaa90a43aa2ab9ca4517e444f93a18eac0029a939e7aac0093a4390c00a6a429080089a40,
  0xac80093e7193a9a8a2534ac4815c3a5f57e488a12a41255eb10024fa6a4ea72289c61b8685e94dee9445d496af0684c4917c1348a849f508ab00024ea6a26a76718a29ca6e1a0781f08d1b79d1a04022,
  0xa769b8a29a86e1a17c5e94eb203c10849cd0743b0f11b7ad7d48a7e048159f4dd6e80319d0d34dcf18c0631cdf55dfd0649b2894900c0089a9a93e9b93a3b8ea5303c10ac4491603b0e17e3ecf85f0c1,
  0xa724ea6e9a898d50951a34e7e9f6b5002268a24ea6803374108bdeb8bab35f8a92817c55c124885b13120abeb4002718a29ca6a2610c5749ce98d634acc008a2714adf30408c7b8dd0027193e4e89a9c,
  0xadc451085d889e023067819e00029b8a271a722693a9a86e1a17c5e736b67d1208bc548b8ee3b24c30a4d7a6b70024f9c62894e504965906ab60029b89a4ea68310682607e1534eb59f4549f91bad400,
  0x8a29c86e1a17a120885fad6b7adc009c628a7226a6a4e8686318a144ac01150ec5ea4ca524da5a99a5e98ae00093a9aa65e9a6400a6e4ea6a28a727186e1a17a12074220845f7350d18c628858e626b5,
  0xae042ade13492b98bc548b9f53b8c53100c352bb03000a6a4e8a2718686318a1b179857d0a4aea041babb0001806d44ae8009c628a7226a6a4e869248be2e3b24ca524da5a9978697a62b90024ea6a71,
  0xadc1f9f9449f46e7396f5e06b1b217782bd3728530e867a40c0000e319fa29cc57f5bfaf2bd002718a0150d525af0009c64e62983229e00029b93a9a89a289c69c86e1a17a12074220845f7350d189e0,
  0x93696a6697a62bd0029ca6e4f9c69a93a2886e1a17c5e849cd084220303b94c3c4ad2210c360497d5f8a12a55703000a6e289c69c89a4ea6a1b8685e8481d0882117dcd434631880c168590f5f54811b,
  0x1505d8597a1cebf0024ea69ea858c4858008a27193a9aa729b8980c15849638585fab286e1a17c5e434631889f268a15454a5f41d905bb902bc1083f13e14af401af80089a9a93a1a3a0ea1064ca517a,
  0x1804ad4fa44e161cac00029a9c69ca6e4e8a17c5fa1b8685f17abc855bb1501d0a84c5f4a9569fd29c2a0024ea6a28471e74682a2741f5602a0029a89a4ea6d7e8ee3a78a22852b52a4013217d3ecef,
  0x1082ab004cb041e07eb579d1a84e86150bea14fb37006321c4568ca0a8009c62893a9aa7226a761b8685e7d1252762f79e2e076416f640018ebb040089a9c93a9aa769b8685f1790d189728ee3a861e3,
  0x8cd7a0706f1b9dd865bc8c8058c6308b8ed3114f7e4a50a80093e718a02303e53496be00271a724ea6a26a6e9d8a00c15849638585fab286e1a17c5e4346318a3b8eabe5f284a0d141b5705c86b1b2bf,
  0x18c6286c5e08c0f086be941ee1083f106592297a4901c059e81bc6e4e03e5086b8662585cca77400a6e289c69ca764e89a9a032b286e1a17c5e4346318849158585f98e0a82303c21afa507b8420fe59,
  0x89bb0c92413441496bc0791aa1840a151c338e50a4073800c0029ca6e718a24ea680caca1b8685f1790d0a9f57752b120571097e480a32801e07eb55f11b5303d13124488120a8009c62893a9a7d61a,
  0xaa5948c03002268a27193a9aad0037b88b231575f23505a34491590304b62eaf0a4917a82a0029b89a4ea6a3b8e8593ccf1900469051a46c200a400a6e718a22693a9aa721a86c5e17c0cac82a04020,
  0x390f231c8e002718a24ea7226a68ce3745784822075277ad1b8d67e8d27d3a4b48ba2f3380093e289c69c89a537b8e9004b4378b4002718a02303d5848d24058ce0027162d8e2442a002718a003ad250,
  0x3380093e26a6a9b8a27193a9d946358d23b8e8f186a5386dee17ab05f4f200c062d6be071af1648e2380093e7193a9a89a28a6d8e62c8e5f284a0c2a8ee3a144525f4ce94c0f0412748a35048158d157,
  0x18864724dd0024f89a9aa6e2793a718a29c946358d23b8e8f186a5323a2d8b1d5180ce5f45daf925abc1a4913413462191c92380089a9b89e9aa764e8a2718b61a8b23b8e8f12c8873c97e1745caf9da,
  0x225f508a126ec324905913525abc8e0024e89a9aa6e27a748e946358d23b8e8f186a2d8b0dd174533c8de2c8de0024e61187258de0022693a9a93e718a29c94dd586860946358d2be496af069244d04d,
  0x93a9a23a1a946358d253af9253741eabe8a17a7e1128b9f612089eb2d0b4000de93a28a24de00271a68dea20de00226a76873780093e2693a9aa729b9c62886a3b8ea518d63494cf1238de86dee1785f,
  0x226a6a718a24e059e947684a0ce308422375eb4aca315d7e38c0093e9ca6e9d8a271a6a5338ce0388b1308327b94f5348a38c00a6c4614cf15f00093a9a0682e0952046c453740093e718a0de89a9c,
  0x5f85d3c97d2c8a162d8e56091080009c62893e4ea6a2694d258ee3a5f12448ce30824d7ae4c53c481111b906403a8fc004200024fa6e4ea76718a25349123059253c45d3c97d2c9ee62d8e228915614f,
  0x1846658d4f00271188635a4e30024f898dea729b8a27193a9a2d08e116518d6340a653490ddabe1aa285e17e8b849bb7b8200c8897ac2000226a6a4fa6e4ea76718a23b8ea5348d244941608049160f1,
  0x89e26a764f9c6282ae1b8ac5f94dee1fe087cc5908d252d000a769c89a9a8a271ab8ab3a62e2b22f7b88e0024f89a4ea6a28a6e718ee3a946358d2538688e2d04512829081d538d4f42d661a82000271,
  0x2d1592bc7f20a146218b0d9870029a89e26a769c93e718a29b2ae1b8ac5f1790d18e3b8e82303e537b925200592d0f1128b400227a76269c6282ae1b8ac63188842b88184d8b158482d00f0412b61c00,
  0xa729b8a271ab4ab86e2b17c5e43463189878ee3a7bc81209f9122057ccb47e4009c628a729b3c58e1685949ddd0b8d57e40093a9a0c432481dd00227a769ca6e2889a712ae1b8ac5f1790d1886361e21,
  0x6ec324ad1b03e4194e40620e82b18700226a76717e6ad61c1a2ac8120a876399112287002279c62889a9d93a9aa729bab4ab86e2b17c5e434638ee3a158b4888483c459775206ec2ea1c00a6a2789a9d,
  0x62dbb774320fdf54ad1b5e81c03e411bc6e94e404e1427b86b1fcac22a17814ea63cc50143e3bd420024ea68410f51e62c0089e9da729b8a24ea6a4f9c6262ae1b8ac5f17aad61df9a1d8b12049110dd,
  0x3c2194d257b8411fc802b18e820d02b85d3e5d0038d00022688a142bdf9000481244450942002289c5429665003c104ad4200227a729b93a9a93e2889a71a76769d4ab86e2b17c5e434631881a058dd,
  0x3848180cd00029d8a006550d732a03002279c69d93a9a89a28018052ae1b8ac5f0581947a841328380ce119caf7115a328e100227a769ba6a4f8a271a72269da752ae1b8ac5f1790d18c628ee3a7e423,
  0x50800a76289c6262ae137c8ae3e80089e9ca6e2893a9a9c626a75879da752ae1b8ac5f1790d18a3b8e9423404210ebead8108be2ead5217d1201598e210ae275ca3e805018f90e9c83b46a15223672bc,
  0x8ac5f179879da754346218cd03e8561354210653af9257b9f90781f1fc802b0434b5ad46d2c7f4040c286af0e5a14d0002279c628a769ca6e2693a9a9da752ae1b8ac5f1790d18c0f041f91092046c1e,
  0x935e961c009425695d2c0025996e5d2d00093e9a89a9d89e289c69ca6e518d63494c202ac8e86dee3422b1785f1fc89435f56306218c22205bb0c8fa7e8b40800089e9b93e289c64ea769aa72262ae1b,
  0x18156e1ad0029b8a226a690e4c64691d9c0022793a26a6a71a6e288b61a8b27c9ee5e00a349d6359d92f2d0629418749c14044d84c4081b5104400093e9c89a9d93a9a9422f8b92c95047124ec930b1,
  0x68654c56a768791e813071b92cc06541b825099254776a0790029a89a9ba72719f27b6b4369d27338d0b1846641569195ad00226a6a9b9c628a767c9ed4f42db7188635a5636706c4c84a1b43144525,
  0x19a2d8b1321867c9ee5e0d83794e749527395c7918d6a7687a04cb40581c4c41a1b47e6e4790029d2cc05019b8348771f81c419fe2c099255a81f80089e4ea72289c69da6a1a19a2d8b132185b441416,
  0x8b1d58be2e199326b67c9ec160698b588e918c48768131e87a0007a0707a002278a24ea769a868668b62c4c8164c41a184631b5b92cc061f9506e07a250991dda26a8891e80089e4ea6a4f89a718a21a,
  0x1e80089e28a6e9d89a7193a9a8b61a8b1ad9f27b184664c8797562f8b87a4bcd1054140c4d22c9512594e9364c1f841591201b847718790029c9c6283a5271247e0022689e4ea6a9c8a2711e61a1862d,
  0x6706218c6d4c9110c4320187a0598b2c253495d51646b3d5dc124790029da6a26a729b9f27b42c6d444066de5e1e8160c58b8bc158b9b81dcb03a4f63d43c2c00012049135dd5cc592c0002d0d294015,
  0x611ad9c4180093a9a93e71a6e28868b094dd51850b6dc620c9322c000a6e2889a9a93a1a05011361464c646a0e4b9228492a492c00089a2793a9aa764fa729b8a2718b61a8b27c9ee5e6b47942db7,
  0x93a9a89a718a29c440798b61a8b27c9ecb0771064c62f8b9a204d2b0d8483a4790022693a9a9c628a727c9ee5e54547488875201c4ac3a120e968800a6e718a0d12d127940145440093e289c65375531,
  0x94dd518251491341641b495060024ea6a6a798b00024f89e4ea6a26a76289c4202ae2d86a2c94dd5182511e46a5a966128624956b06aba1cc730022793a9aa729b4422d86a2c6b4791245a3d47900227,
  0xa6c42104e35a9694347c1f00093e27a76289c69ca6e4e89a9a2ae2d86a2c94dd5946358d0201ccb075e691aa687716699c62998f1418160c82e38917a0e841cc0093e2793a9a89a9d9c6282ae2d86a2c,
  0xa729b89e26a767193a9a8a0ab86e2b17a358d05f43463631922044815d19071597f4326480093e26a764ea6a279c628a729b946358d2532ae2d86a2c75460184731f125ad81b4d0621910d1cc009c69c,
  0x8a29d2ad562b8816309f55417048da364066a8002d25c969a80024fa729b89e9d89a4ea6a718a0ab86e2b17a518d63417d0d18e537b8ac2007f23820134e89024146d92225f0121f98201b1652568800,
  0x46c9f229b490589900593cdb9002289c49f22956625dd105b4002279c628a764fa724ea6a9b898ab86e2b17c5e9f27b9783794e5495cb46a2358d1aa375bb84814054444891b0f2413ce406b40089a71,
  0x1315a81ca5229a020800a6a279c69d8a226a729b6b4ab86e2b17c5e9f27b979b954c81208ad434d15446218ddd1044a815b900227a722893a9a9c626a6e1b8ac5f17a35058dd8d1556ee1277432111f5,
  0x47cd8054ad00227a6e9da727189a4ea6a286e4492ae1b8ac5f179cd16a120b8476b67c9ee5e54cb4204822b65062591434d11e8152b04a188630c4060107e3b0ee7d043930c2325213ae4d6b1f70bc6f,
  0x688fa208897d5922b40089a9d8a2712adf02088200227a769a8a27189a9c6b4ab86e2b17a7c9ee5e6e44712612094828d4168d0ad941ee6a0ac3a4820029c89a4ea6a9b8be2e3b24c9351a4768413283,
  0x63191491921644e3ce15602400b241468465f1f02e9920024f9c628946534959306c912495964800a729b0c82e6ed910024fa6a26a7627a729b8a271082518d63494cab23a1b7ba2b1785f1fc8043462,
  0x2a58f6e400a6a4f89a71a6e289f27b97a349d6359d9532d2504b22f9522e6892705011361552d9ad0029c89a4ea6847124ec2de4c7a64d6880093e9b89a4ea6a289c61b2b61a17c5e082518d63494df5,
  0x4ac245548a27ca0801481041c545380029c89a9a71e125b4018b86f1ba148bc2f4e138002718a29aa72260c5dd494498bdc78b9c60024f8a24ea6a71978360de5395014056574ad47488b407039520a1,
  0x4f4060d07a7881910459468f3906405d800a769b6dc1c0d07a4f0061a5110d000a6e26a68681b50e5da83a116d00226a729b93a718a29a86e1a17c5e4346318a7c9ee5e0c432718451184a4e0497d51b,
  0xa6e718a10d86d769f27b6d9b797834381111a0695113c0ac154943400226a6a9da72289c5569f27b978050187a05c195554427cbf1b8e05bc30125f538000a764ea6e9a89a7c9edb7978451184a5b511,
  0xd40093a71a7228a6e26a683486e1a17c5e4346318a7c9edb7559b65dabc4f06c43a462fe47518340022693a9aa729b9c62886e1a17c5e4346318a7c9edb74e1760d13d1a53c054354943400226a6a9c,
  0x1296d444050187a059552fc157b88a7d44973502174340024ea6a1a17d476e0a119d485cc191751f2fc0093a9b9c628a6a26a727c9ee1b8685f6dc31776bc7d125125472a0aa27a2f6a62e19cee6e0c9,
  0x24ea6a269c628a729ba761b8685f9f27b6ddb90d2349d6358da7654e3748e398bc14056388b9274e447124693b111014340022693a9aa76289c69ba721b8685f1790d18e7c9edb7978340c83511446,
  0xc43500271a729da6e26a6a2893a5e2d2508be2e6b67c9ecd10507e055471e8040195386e1a17c5e434637ad226d1460d556244a72fd830f84c3ac350029b1285d74e0831cbf0024ea69dd0904546c35,
  0x3b1027300701c0093a9aaf1ea47947278512848b5299827c8b0029ba7226a6a4e8a2716b61b8685f1790d18a7c9ee5e54cd12d2508bc158b83511c49734ec16a4ca524da591fa65e9a5c5d23e987d1e1,
  0x1790d18a7c9ec47125cd16ab90595501cd8a0e8447419520db30407002718a29b93a9a89a9c1261b8685f179cd168476b50d18ab90d41655612094310c93822c45175e74689a26c19936064724c1b051,
  0x27ca7519fd05d4836cc82fc0093a9a274a679dfd09ca851ce00029a9c628939207a9250449d5558027cbf002718a0451184a174595e9e24907404d7478c6722c009c69c8a22693a9aa6c356b61b8685f,
  0xa724e9c69a8a29b01c356b61b8685f1790d18c620d27c9ee156ecdd5588b2fc44aeca638120494300454836d55360c12fc00a6e9c06eba701fd1b8c6738e0002718a24ea6a9b86e1a17cbf06dc038185,
  0x4682c0b00093a9ca6e9a8a271558bf01c356b61b8685f1790d18c34af14748c1b4e58aaec8c121f35b40089a9a8a271a727c9ec9d298a86a4727cc48738c4324d94e40093a9a9c628481250512300226,
  0x1c2000271a729b93a28a69ad86e1a17c5e434630d03501cbf0b0324e1dd059eb1a84a555e52801c52007002718a29ca6e2693a9a2fc076b61b8685f1790d18c620d16d114461288b74c01af6409051b,
  0x8a29ca6e2693a9a94d241cc201052586e2b17a518d63417d0d18c62ae86e0f6506a1145e24613647abe5e45c8b0024f9c62889a534965106e0f5c40110e140b00093e289c64ea68ad082537b992225e6,
  0x2b65e2fcad0024f89a9ca6e279c62893a9a1ce1b8ac5e946358d05f43463082537b9e645c89220178251910cbf00226a6a4fa72289c4730804194d257ba518d634abc0c134896b9f5088ad0022793e71,
  0x2b8cf016856be8605d1d0b00089a9aa729b89e4f9c62894d241cc201052586e2b17a518d63417d0d18c62ae86e1bc2c22cad0b00089e4f8a27193a9a8987394dee8cc200f6506a21b8ae328c6308b86b,
  0xa7253946358d07386dee0822b1785f0b2b605991109f54ac89229550840c342120800093e9ca6e279c628a762693a9a1ce1b8ac5e946358d05f434631882094dee4903d105250601b0b07f2b1f97e843,
  0x17c5e646ae0b0201092b03c13209221cc73002279c69b93a9a8a21b8ac5f179917d4962243f1045d13d946261546c9426831091581cc00a6e4e89a9a775200682634d1b9f67e0b00093e9a89a279c628,
  0x646ae0b1f5434630822f8b87349ce90588b2b44f488130552b700572bd572808a27d981cc0093a26a68208be2e3a11b902412b400a6e4e89a9a1644e3cd1b9024122c0089e26a76718a24ea68ab86e2b,
  0x8ac5f179912fc1606aae0b1f5434631884f9f9229f413056156edc050c53094af1b5ba55dfd19ca027ca25ee061b89b2a95e7f819288009c628965272fc0089e9da724ea6a71a6e268a0ab86e2b17c5e,
  0x952572fc16288426a12b03c139792245c391cc0089e718a29d89a9ca6e4ea68732ae1b8ac5f17991ab82c0808b2891b90425901bb3cc150f1222880089e71a764f93a9aa7226a6e281cc20952572ae1b,
  0x26494aad6057e9e224845b560002716256d0029b70138002289c52649800a6a7c46800a6e9c434d5002269ecd30029b344cf0029ba70d52880089e26a764f9c62893a9a2ae1b8ac5f17aae081910b073,
  0x89a836b40089a4664800a6a3b6240089a3a58000a740401000a7ea9068260c6a5ab29eab87320a72288cf1785f0b8d32e8d5a9d1a18c3b169264e1f9581741097657c8057c009c58a5d800898af5d000,
  0x1a06d5d40a0029ba71bb2880094413ab873288cf0b82f728d74700a7880a00051160553fde20029c3fcff0029a9391c4700034d1a58189649ad6b9b8719ca0029a9391771800a6a846e000a6a476b800,
  0x79c0093e546ec00a6a765d40089a7557c00898020080089a7d4e800a7c1a098319627fa02a957c0aa8a11aba81aae8202800a7c04aaa4290c0aaa2ab9ca451785f9119128aa74eaa60bc544714014458,
  0x2d1ef802ae946aba98110b8d86b5b8820b626de75708582400a6a4e7a2080029b360d8000d346960625f757dfe5d52680000a6a357f80089a347dc004b2516ed5f5d6ae94a5561da279def002718a1ef,
  0x9540a4eaa2a9402a915fab80f04d7549a5e2d12c6edef82527114440ba0f8540919065179169c9d61b8795ac75028009c56b5ac009c628759d60029c84a150029c3ba0f002289c52749c0057d7549a5e,
  0x3482b0191d58440324f03440089e9da6e289c6262ae1b8ac5f05412701f12bc9f7e9c0002289c52b8240093a9aa729b8983d1052062c5616a47402465ac009c6287d5160000a02800a7c310981a94652,
  0x7ec8925976250c983cf013440652310029d01a300022855a230029e2049f45d6163c99640009c58f63c009c590584008a15345c00a6e9c45114002718a226a6e9d93a9a7c5172289f9f18a55a7b254d1,
  0x3d160f44194a55345ae64914640431b46388c8925976265ac1b9711ac6c85e312f4d27f000a7a728a45eab85f3546d188fa0f44164223225762658f281a57f06c0be31359900029c358d60023010623,
  0xa7a728a45eab85f354623e96b4583d10463082529540f06cd16b9924506d640437f0848c48127d1758494265a919dbf8c0043ae191342f854d1002262ba3100073a7a728a45eab85f354623e96b06c20,
  0x898ab86e2b17c7f201fa7f4aeaf1be6fc0e7f00093a9a89e26a769ca6e4f8a271340ab86e2b17c5e7345a8481d0891b9844b7d6537b9902298d97e6063400a76289c626a70ab941ee6a0ac3a59000073,
  0xa6a71340ab86e2b17c5e7345a8481d0891b12c594801f7d4214ad0dad46218d441b9ce5e18d701220e96f1b1fc7ed8a34000a76268a0ab8c9bf2b9597eca87ec00898c9039fb6f8ae8c80089e718a29d,
  0x10463212312049f6f91758574251a919dbf7ee303c117000d11ce9e9ca2917aae17cd5188fa5ad160f44118c2094a5507cd0509442244d1b9764360f5e06c7ecd00029c71d0d002278a226a769ba724e,
  0x62c9f06df57f41462800a7417048da3640601800a729d89a4ea68ec0164c36a4d05d1d584009c6287c1420029e9ca2917aae17cd5188fa1046345e237e8892657645c00a7a728a45eab85f354623e83d,
  0x8a1f12ac00a794246a5e120d320481002279c69d8a29ca6e9a898ab5588186e2b17c5e20c84698622ba1354e358d0637345a6422f6aa2e0f561a1a850198b6281806caf39881002278a27186e2b17d55,
  0x4cd1204001ce9e9ca2917aae17cd5188fa5ad160f44118c2094a55825c010cd045eba1bc6e5c481224ae5d8810029e458739ca2917aae17cd518c6208098265fa2123127cab6ac061acbd85cae00271,
  0xc0d3340cf360c106eba7e46f10e250cc00a6cdb34000a6a4e4788100073a7a728a45eab85f354623e83d18c204596b204ae2bc33700330029a939222bc0093e718a0209503a95d2b2fc1b2b80008081,
  0x6b4c1360d136d1700226a38db0029aa3cd10029a9391830400a6a4e484ab0029e9ca2917aae17cd518c624e1747e9fd2108400073a7a728a45eab85f354623e863080410f43304011050812adc62891a,
  0xa7aae9ca291785f354621ccfa0cd1849c8b4781b210152bcae3a4ad134330029c3a4e90029a9392047800a7a728a45eab85f354623e81004414a9ca2164302101345c1b498cf344db460002ac816e052,
  0x50d8a8d926b408485b837d228202f92e159285e4ad53002718a1d84ac0093a4948800a6cdf37c00a6a4848400a7e9eab8339c8731785f3e8561688446000a6e9c734840006618864354730002094a55,
  0x640000ce2a0818d518122bd4721e7201c5f0f1b9a9d460029a51d470029a519460029a939e663400a6a4162800a6a4e7ad610004d11128558008a2714a1280029f946a457e005d526978442d1ef49c11,
  0x280ca6e51ea998a09eaa2bceb3f83c6e400a6cfe3f8000cc2004414530d00b5b90029a5314c00181618946a800939866180093981604000ce2a641820ac18a9d2717d4f0f5a60024e609820029a939e9,
  0x380b3480b0029b405010029ba710040000478af2b8a00ce2a08252955b8130526b6afa9946628266e6aa85ceb8c0b3366720085e17cad355140f4621b46b5c1bf0029d2ccb30003308252954962f5aa,
  0xcc2094a5540445119a6a99820158a0e4eaaa9010029d014050003311446a998262852aa8fe69800468d32bca028c33082529551e2b9a66fe086b99240044122af8250106ea402d27348408c0f040400,
  0x134ad001272b5a6701cd00226991c00029a995a6000a028c330805d16c4f826a603c1362946406aa3f6a43cc410fd285fc2609094535010029a5354d0024e5fd7f0029b3ccf30029b3f4fd000af280a3,
  0x83d8f001e9464b301de0264c4565eb00228565590029a939ed7a4009398360c00a998aaa91e09833abc2094a554a0ad5d43d1015f821b93ad198c01735de60029a939194640008252955277f9f72b4e9,
  0x538004051e2b8a30cc2094a55a998aaa9cd63d903a9b96fd8f002269bdbf0029a9c1b9000334051eabca0518ae7991a34dbf60c99822a662aaa0982094a555d44057db93ae302ccd73658f06c17121eb,
  0x2962a0825295546250997994e21caa9c85e17cd56ac6218c6d6a4674f1451d217328bd3c219324173482c0002b060cf2f4bc35cf08c1e60001e07db96fc0028ca05394960c9e6e400a694952400a694e,
  0x51400a6a9140400a6ce439000a6e9c388e2000a00cc204051e0b01209e08a984c0b0004051e2b833082529558f131bf0b1272b5fe069287dc443a42c0017557d010b18f130a00cca36084060e08478ae,
  0x30c00a6a864040089a853dc000cc2028ca00b0af04c12056098214c6e1ad388e4a91464784a1092722c193dc1da98df405450b000074254a01d00230328f73dc000801509c18a9aa1405455180089a90,
  0x799e83b20f8546d1000b894dc0bcc30029c3b0ec0029c731e8000338a82094a55355bf185e60029c415bf0029f179325147563c009c62877145002284c9320022693a9a918c091de8300003dcc340590,
  0x9c9f161c5a0f5c6401f57ecc3002269b5fb0029a9b9f5002718a1d97c400a7d0d1848416854ae5f0002516ec374b126965ed0029f0295654ea1944143502b0547394a5549d612bc2c30cae13c4c3018f,
  0x25147654000cc4d122af7191905e1b000dea28de0029f7f25194a5554c6018dd66fe1286e1200226a321b0029aa36120029f19065179537f0008a13454c00a7e5194a55029531cd5630ded3a5f09645e,
  0x665eb37a8b6d1592659900020054af8245b7743a0ce2a94a555152b71deb00228a70781ad3471c6571c00080152be0916d1e0addd1703a0cd6194a55abea662aaa3ac058c0e77ac17820a0229956649e,
  0x3de8b37159318060029a9391d21c00080152be090e8ad0f45b4785c86e529560f0addd0cd61664177a51928ca04694e60cd321ca9019593100600020054af8243a2b43d16ddd170335862a8209f2808a,
  0x1c0781ad3418c654147000271a6a268a29c7616891c7091934730651c000a6c661c10b1c000080152be090e8ad0f45b4782b7745c0cd618aa529561b83d959613a0181e6e5e961817820877ac9f404de,
  0x5d55f0f45b4782b170335862a079b96187037a8b03096251491c0000cc20054af8245b47aaf9613a0e8ad5d55f07806351610f4c013589581dd8aa52955451c1c71d5e81c0009c64ea6a28a71dc46c4d,
  0x3dd684056ca6595a616c0024ea5d950029aa596c00226a516800002a91be47400a7e1217dfc9441094a55180636fc02a915f84ea35d44d1c0c046c00758c0178c00016c2103b30000080152be090e8ad,
  0x6f81a71c008a271491be0024f94db40029b3ecfb0022855154002289c52a664005847084e21315950012779c8f11c54240f10029b3c4900011f6404f1309023c87619ae7899223c00a6a4e47d1f0029f,
  0x29f9c85e35463af81e0413fad46784d99885c4860c50e95a7fd762308c0029f2ce7217a30015284654264431068e533cd780c2f2f49356893002285695a000a2054e53581939400a70e5394006d251,
  0x159c7160b32367224c5e1a0692f48d0029c454bd000561257224c00a7cb39c85e12458158d518c9304c15a9ca24e03b321767f48d568100b92823400a7cb39c85e354638c093af81f0408cad47451093,
  0x5d4b9099262549407d49098009397e2e40016080ab88d61880000b37dd5f2e5fe5d5e723400a7c491605623586a78fa9c8310685ea9ca2455910ec63ad5764647f2002f7f4800029b6d5150029f8c005,
  0x5689209800a7c801245815826015c794a552369e3ea720c41a17aa7455910ec5418eb53b5428c499255ac81c68068002e5aa26495252584e88d4a01aa888d002be0781f5788d000027dd5fab88d84dfe,
  0x5d5d623c00a7cc308c0a7f189582510401f94a55848dea2d1b5111da84d40556c3c6594b1bb655f01585884e21664c5109542348f23400a7c0a8485f7f25194a557c047150fb068800988d000b332a03,
  0x355f757dfe5d5de328009c62875cc30029a939d42dc001344b85487089ae05d923fd000145a37c7023400a7c0a30c1f08dfc234661887323c02a915f378e65d68b3dd6c79d012de2007c00355f757dfe,
  0x9552c6ed0d158585c8b70001605d3d45800140515c915000334268b4240008252954d346960624e62f0f1224986910900020458f105191a9d28164f10027164cf10029c424e6000d346960624c32dc5e,
  0xa70f53d400a6d0b46c008425e456511e8b494916ab9104b25549de76eda24400004014455160029b6dd150029b445110007b1d16034d8946a1d2dcc33785e729141e06b3286e42515719169452694a59,
  0x2f00008252954e60cda429d6034cbc6251a634a7000330811629d6129c0008116446300b1a529d3d69ca700099250a727cc46ada943c774f40012437238f53da2a1e45d9c96f1791d0029c3d8f60029b,
  0x25e6a12c941bb5d55f0cd618a8630d22d29ce61f03400271590e6002278b0a7000338aa720d05e2249829c340006b1e0b71d2101ed118c1107f9f746c6e474200cd168a879584639c83422498178a7,
  0x18d0208116055b3438488257906c5d47834001775e05d438008c005124475dd783985d40800a710239800a6d0e2f0002dc748425e1ed11014781acbc5d5a857e504b11b949166ec6e95434124473b034,
  0x1dd1000042128f24380016c3a1717140800081160cd610b00f8262a446302f1926b408035ae6e07346e1f18c9f50c70056076cc5c1e8002dc7b1d1118c1158425e0d19c2f229179ad0200d355b81e86e,
  0x9e1100029a9dd02000b71d0204587a46df757dfe5d5271e8000d0b71ec741e86b0800f45a090ce2a446301b863408af05538a910e4404315cf61e8000800f45a09408af0547a446305c51e0d81e72d3e,
  0x3d43b1745a3a48eaf8019562a948636f8784e0312f0008a271494780022600401001118c00500aa47dd5fab8087f97540a2a2f1101e06b43c7778893300639e5129eaaa79d8aaa0770029b449120024e,
  0xd92058d871ae594cc163d8009c46653d670d866002289c69c38dda18065414c000226a6a4f8a271a6e3b8ea53754601850b188311084138c3100228afab64d0310005a5aea72103108c5e54c23000f6,
  0x8cf6a78fa9c85e854840843b151f9398ec16e55ada5208c001ccbc3da7217a15210210ec54ae0e6ae45badcf60022689e9b93a9a9c6288b61a8b0318be2e0400f8ee3a300421990b18863765674d6b5,
  0x258340007a3320c82ccb1e80083a0d32c7a0024e5f477000a931d86438340022855c310016185cc508c00a7c741ecb70d07a444770163046c730885824c220029f2f023040220c61517822000bc1cc63,
  0x40de17c221a16ca2cd5370631b93f19c230d04c17087790170d000a7e5295418641fe7dc7306c0a7f11f048870e0517c0490d07a28c962e4340029a5287a0004906c0a7f1fe7dc9d2689c0c4341dc7a,
  0x88234fc5419ea778c1524c00821ae049922bc471509a2a400a6cf8268001ec4f1320860c170489d2347a6e4930029a52c8d0009f2687a1ec00a7d895801f7f9f71cc1b029fc0608d71e137c621665e1,
  0x1b8bc31867038c70d000a71cf31c00a71ce31800a6dba2f000a7c73884017f05a0f161825e6ace0f0b063619fa318b70029f1cdfc1845f6fd5318ca90029f7f9f71cdfc1ec932a44b84df117cd518d44,
  0x18c7354cdea2c185106e5b0841385a31abb3100e298e73801524c00559fc885fa88c4e26497810700029f07dfe7dc7306c0a7f018625600d1013dcdc004cd040938844e134a93548418c5a2dd4454c70,
  0x5106007c00a7c340295607dfe7dc7306dfc060a935463511535b06e378dc3368b1c09384d28664450d9f02dc3400226a6a718a29c939248be2e8581b4a8483b8c461604290b70029f06c0a7f1fe7dcd5,
  0x354631cd53844675106e0d0cdabea60441428830470df100573d222034c8360702ec0d0029a52070000018548415053a98c60c00e470c71003c3a0340029f0281f7f81806df71cc3400655372525b137,
  0xa7c1faae11029fe0601b7dea07f073404f7370012a4cd35463511530886e37867a2c340345511c54158fe1c0f38852866630054422748c03400a6db21c000a7c1807ea0404f706cdc005fe7dc0a2a5fc,
  0x8c12636a5e0bcb47bea604414389ad6e2082d89b79d5c214260001f06aa4a8c2ba80dc0996806800a6a9509800a7c0a7f00d946529541f1cea16c0a9050150aea6352a0154540fcfe2101a2002606800,
  0x1ccd518c1a07c20abea60513e2881306c30349407286d450260029f17c5e1585a2101f00213884be068000281f036510681309aa10502ba9aa015454470fe0be303580d0025104c0faac0257e0036575,
  0x24c0089a6223000a6a6309800029180340d0029f036aa4eaa890a5890eab91644099f757dfe0d1751c1e777e388e40d0024e8dc700029a8d8340029f029180353a962ab916aa90a43912a89c85f17804,
  0x29c93946529540d62aaa078b7759759655f1cdf10f4bb79871318b70029f410bc184c60029b430bc0000d0780a461871585a719007d5fb2ec008a12f2dc00a7c0a7f81b7ddfc1cd53180634c5bf0988c,
  0x330b13354e1bc00a6a4d33400a74b12c40089a4c33000a74b22c800a7cb71880a4622d29df124e510341e31a590f4bb63c11051c633cd136ccb0000d0780a4612646a5e34cb45458731800a7c0a4622d,
  0x9c1e02918009f757e007f9753665149a30978da2d1ef49c1105030361ad6e2082d89b79d5c214b60029f2dc62029188b4a70341e4c86324e5194a5562aaa09c7132c02a9200365128c0b21850a1bd08,
  0x460410fc424a2bd114d10000d0780a2749488c860029f94652954b61cc0d62aaa09c1e029188b486214a751df1250c6964410f52c60dbb2eccb2808a2598665d4e1004d334ea330850024e614cb0000d,
  0x32d2646a5e34d517b5f0124850029f9c85f178d518e5194a551cc0d0780a462594b1bb344cb07df04a04932c009652c945bb5d80d0780a460d432c3d225280d4cb001e032cd40029f1cc0d62aaa0780a,
  0x600d09c8425c531645d4b8970001b029fc0341e462bb812235649725c00a7e7217c8506c0a7f0b6354631ceba1b8860341e07e214a1992704912a0427000a7cb61cc0d0780a4625194a552167217886,
  0x60b61cc0d09c1e462722185f35463ae8221b89c08097398f1634965389b5301105e0946457218000811a34c4879411050db360df380e600226a48e00029aa4cdf002289c52936c00a7e7217c1b029fc,
  0x1bcb71880a4622d29c938482603427078027dd5f800d90d1758c0b21c126369478e25e0be392d215571ef1109866c6f0029f029182d8732141b7f0868b4a754c6018d316fc26230260029f2141b029fc]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x24c00a7c0d0780a4622d29cb7189321bc8534c86468b0232691bc0093a6823000a6a672180089a6621400a7c6f029188b4a724cc62dc627c43d964bb9440d09c1e33cd20ac142c94e585472586f0029f,
  0x460867961432011605c614826002718a1f321800a7c6f9c85f178de0358aaa8270780a4608534dca80086469141ccd54a18d2c08c1b41f9a4204f25219c6c95493424051b89c21400a710727000a6d13,
  0x18c622145f09e30364d20601bae822098952654e7e8aa08dfd050260029f0286318aba1b86f9c85f0881b0341e4a01f4618d09cc1178f125c895582616c3a5d8260000d0780a4a06f9c81f0802730426,
  0x9806498d233c4132c2b050952b94e640c9100f001800a7c0d0780a4a06f9c81f09cc12145f1781b0188c288d00f0170c1c62b43d01800a6db12300008014018060029f0341e029281be7207c204618d,
  0x462512d2524b2556ec35098d233e300ac141f8cb3449553990324403c0260029f1bc0a461f757c345d47079e388e4260000d078067dd5f7f975498060000d0780a4a06f9c81f08252955186342730485,
  0x6c182142b5d89526434641fa6d84708c180029f0180d07a5e6a25094a55099fe7dc634b1bb3440a4606f01c1b060629c85f1782725499539fa4e434000892215a0ac00a7c060341e978632146f09c0a,
  0x9c8687f9f70180d07a5e2145f179186a2504b2526ee553441804414458d8288346b4306e023350807c0180029b708230029f0180d07a5e6a25094a55099fe7dc634b1bb3440a4606f01c62aea7217c22,
  0xae9f70881808c203983494884954e90d83c218352a0060029a939ec0d400a7c260286318aba1b86f9c85f0881b0180d078e625c340029f018621be720291807c3711c49ae4230029f0980a18c62ae86f,
  0x9c85e17de6210027dd5f84dfe5d45979e0f2e00a0029f0280d078271be721785f21406354027dd5f365fe5d6309452636a5e2d1ef49c140c13b01800a7c6f9c85f1780d09c1e0291818863018267f81b,
  0x116093b2a604c053318a090af336aa21ceb1481b0029f0800a19073854027dd5f7f97549c10044140c0d83680806000a7c2094a550cc0a8b4a77c40d758e9699c0028000196b62c1103400a7c2094a55,
  0x1a9f6e1ad0cd610b11e082153885e055452bc751f44f14a016049408c00040320b828389c6380df07800a7c33468d30601b0c82e0a0e2855926b45e485b848a084ae4a92c1b00006082529551e12846,
  0xb02013c45138af04e09108030994606427234940a000a695009c0010a2a8fc96640535f2a75805f1998909a3e09c260024e8f4270029a8f026000338a98d1dcb900cce15c631942600c00a71c909800,
  0x28181ce0002800018200791e08c2404aa62bc4f08c0001820078335842c47a529542371a0803c9f22a0910ab32b59808c00018200791e6e1ad08c25a984f2bc13054e40a2a408c00a9a584eaa10cd61,
  0x21590bcd006c00a7c201cde61945e7f02303c754c834002715a8230029f08252954181cde6179fc7c40f034c37141b1a81b002715981b000207dd5f7f97549927040180000a0280006c230280a0029f,
  0x9c8650cc2012040198230340f1d47908c009c62876866002715a4400029f7dd5f7f97549dd60c82e1785f4ec3d0029f028330801b4684834c347dd5f7f975871277589124810044143785e17cd8a2d3b,
  0x1e41c1dc008a1351e4008a1301dc009c5631c000a7c5e19441108401bc00a7c6117d4f4c41b0343d002715881b0029f0800a06c3d1cde617823079451d4661bc0d028009c5651bc009c56719800a7c5e,
  0x6cd506c00a7c7317a721dc1b1847d2f0713291b06c00a7aaaaa18a1f400a7c0617a72a78651bc789480d1de55100471258710cec964ab2c419640770029f0185e1940d7c4401c0660784210c6a2ac77,
  0x24090029f57d75409f77f9109e6ae9e9e78b4a7189f1944634981e1980f1a8790f4000280a0029f0281b7dd5fab9fe5d651871d6948913781f9568b6883d0a96d4981e0ac0f028009c6287c83d0003d,
  0x6b5216e1228212b92e4a02400a7d5f5d5027ddfe44279aba7a79e2d29c091685614100649ae486084ad2292e4a02400a7d5f5d5027ddfe44279aba7a79e2d29e5194a550086238c700f4471244a3b60f,
  0x1dc00a7e72a79926b5216e1228212b92e4a1c40001a9f08252956721f4814ac3d3a07c0354f0f4000804e115f11c01e1ad450f400a7df757eae801fe5d502945109e67a79e2d29c0949c100441436192,
  0x2718a1db10000a7c069c87d024631882094a550f4110491e2bc5b13c403a00d0f400a7c2094a559c87d024631883d1dce83a44b111f11c01e1986a5143d0029f0187108062035f138c42479230b8e2,
  0x3cc7c0029f018621de511e016105f11dc00a7c060f6721f69e0246318a5204412036557c4e31c14f0582410843964402ad87198721a9124fc4b02c2f3c0d68c0770029f18c627c4e310ab6af8101e44b,
  0x1c912004e9161af7a4b3184008a1361f80094a553a456124587c470078661a87903d264641c1f000a7c3d02463188771f252046553a456125f11c0660586a4987903c77000069c87d94478059f14184e,
  0x61e2529547da78eb014b33a9aa11cb918400a7c060f6721f40918c621f0780c85a138f30c80001a9f0f40918c621f0781dc717c4e312866184320b8e20c800a7c064c46a186519c87da78791f81c,
  0x6384b0029f0185f17811050812883e0c0ab10000a7a2d0f400a7c0618c629ca9e0f4770c98b38c701084310078204ab1b8611304b11d875ee591b019071410c800a7c627c463078661a84b1e4c104c4b,
  0xa7c06205ae648ff330cd1e2529560f30990a780502832179e81b411854622add20bcc465a071fd5a280a5680720029f0283217c5e189b80f84c6b5141b46c31e30325d2818c41c00012d6d0ac6100271,
  0x9540d0283229c3d178628846117047124ec854cc094cda80700029f0187894a550340a0c85e024631884483d0d1c0816b81104992478473fccc308cd6411f460161c85c7e40f2080b265d0684c417000,
  0x8abc386031dc000187894a55854582ace58c0043ac7700005330f733501a818a076aa854eb160720029f0189d1e2529540d028321786217047124ec83e15330c2310cd7da130945c0029f0191e1e252,
  0x1e011479ae6481294a550340a0246318858155e210e0f330c233590461f90580f2080b265d0684c410c00a7c064787894a55034a70f45f178721dc1daae1e461f98c46710cef3b4ab8c054744bda9d9f,
  0x19c7f0029f2989d0283217c5e1887a1eca46ac7f1b4191f94928c7e0029f298910283229c3d17c5e0246280d541f89f1b5ab1fc0081e0a2987e000061e252954ef3c0c41f0000185110c8110c00a7c06,
  0x18a62751e1e2529540a0c85f178628c07e150ed8c6161e87b1b8a46ad6e2f46c1ec00a7c062ac0a0c85fa9ebc1f9181fc7e0029f0180a0c85fa9ebc8c0ab9613a2746320c7f05819204dc13174861f8,
  0x4cab0702f35a158c004124f01f142038c95b49526512225ac19c227fc220029f018780340a0c85f1780918c6247870274912985c1dc432ac7c016301ece50745c000061e2529547b3bcf03107b0029f,
  0x8099e254671740778c8210c004a14271894254990599d9444f04cc110000a7c221080a0c8a70f40918c867e499030070300001d8d01c00a7c060283229c3d17c5e02463188789480d954404785c10c0f,
  0x29b74c5c0029c6f0430029f0300a0c85e0f84003c2108215160400029f030221083f1040a0c8a70f4401165e6a25004c43264071000001d18208070029f088420fc410283229c3d18c628149d2999d,
  0x5e8321a00f02c2f79119094454700b0029f04c0f08842028631043f1897a0c86817a1502c1c89519124335842c02c00a7c0608842028631043f1897a1b8321784317c093580b010c94485c19c5d8900b,
  0x3103010c0b0029f018221080a18c410fc625e86e0c86829c3d1780b94251081a8072190163017021854431247013d033104b8149902c004b58aaa8ea3f0011c0009791917000a7c221080a18c410fc62,
  0xbd562ad7f14c300029f02c0a0c8a70f4094600c9480f954073a494558e8aac220c0220029a9b030002269ac22000206f81f03000a7c060283217c5e18c62088410fc425e8681b80c1000b64613885e4,
  0xc00b02809104780803229c3d01c4025095264471284567447002718a1ee10c009480f954e910044125cd1040046526070400029f0180b0283229c3d17c5e025914600c9480f0525501ea7288e925095,
  0x1548e855820bc251e88d280250000f084208545808400a7c0602c0a0c8a70f45e02430106510807810c1c07c4762421582155f0490a8902545d3ca306bc4b2d4530c0009398414c00898ac12c00a7c06,
  0xbc610ac910c02200271620300029f17c5e644104a02f000436f82b6442500006124e900655852521287808800a7c0602c0a0c8a70f45f178220c191084072509509420479cd04c4513cc10840014458,
  0x2c0a0c8a70f45f1780918c620941f16055238e9ae40195591852521e0431282b0a8010029f0840b0283229c3d0242094a553a457824860409901c250029f0840b0283229c3d17c5e0246307c220a825,
  0x16c4800c2c00400a7c22082529540b028093a433004210c8a70f494264252b44d0442b60431280010024e6002b0029f2640a18c2188822082529540b024e91203229c3d0bc610ac910c0250029f01821,
  0x2716302a00228554250029f01a7217c5e00433ac51e824840d8590a822002720043707c2a0840089a7302c00a6a74028000040100006a7c0a0243229c3d02c21088200ce52954e9004070411e82561,
  0x29f005b40869e0f4a70882563589580030e03b269921c5ae084000191e825610605b0b00300c000dc3682425000100441463471468d834c220029f005b49c85e17c21089910401188c252449f0a821,
  0x21015160c1625602409a3ec08020000191e060af22c150a0a20744100006a7e72a782b5151e58418224981cc8b1986a1d47468c300029f088380ec9a4016080056624737c526718160ac00648716b822,
  0x2800a7c010280b6d02125499020110502a088e23902ea90a97f0733555318c080029f0849925401021b40501129c5e17c3d646a70c5590ec9127c2a0a800a7db40943029c5e17c3d2183a104380eea7,
  0x6a00a05c210402f978080000647a09108210029f0180a17c5e6d1bb4b259034380ec0b2101605c58664ab1081700006204db1080b0029f0197557c736d1bb4b2590340a02cc07c436108160788147838,
  0x5b403e5e6ed2c2d1fe7dc730dc0a04c110591e2be211143c274912999a0b80002808005b404c0f49928304160e5c60a800020016d00f6ed2c036596a01c9785c4a03e059c602800005b46ed2c0200d,
  0xaac040029f020016d00f979bb4b0b47f9f71cc360dc0a04cf53cc230107d798319c86319c5f5cc040029c6f43100008005b403e5e6ed2c2d01c0dc3304c352bc9b2a8a10517f574950c000a7c060a808,
  0xd80404c352bc9e2a0aa0441445c451659e06800020016d01303c2a4683734c2e011b80e5ad2bcd8050040029f0182a020016d00f979bb4b0b47f9f71cc370cc0a20608118450c03c3cc04aa8dd6281a,
  0x18016d00803c130280406840498c17f83c0e5f73d5c6160114788b00400a7c0a020016d00f6ed2c978372d1fe7dc1a0f0f5110f3aa87d62a72a985f052a70680001808005b403e5e6ed2c2d01c0dc33,
  0x70f32fc6f0fd2c799bb18ebd070000180108c2aa782e002718a1f40a800a6a4e7a8230029f004066d251081fe7dc1b0c8a71785f0303d64416010080288a068008a158028008a152020008a15b01000,
  0xf5140100a1b49f282070d00004011079c64a0500c4007dd5f7f975498300000101a9f080330602316c4f1741c040110501e71aa70d03917c320800000406a7c2094a551cc3308e09586a60b18a09eaa,
  0x2681f000200c0070345a158f501c00a7c01018200c4360c25295528059267b41b0c8a71783d0a80401c4f0fc96224723a996650ed2f80700030719b814038145ad0d0360029f004061cc1b0c8a71785f,
  0x3ee300141f664040a89a450381849f0281609009240d70fcc53b4090029f00aa457c098517577c601d9c80240000406a7c07625600801f03e529567208a9e1f49a08c4c16cfd302a40880007c5a14022,
  0x1c0001801a7c2e0805d01db4945fe7dc1b0c8a71785f0303d64416010080288a01c00a7c06004076256003c200c6529542229c5e17c3da9c2a0545b13c0901c00025926b5ae6e0db024000040621058,
  0x6256007c0f02c3b0283d29c3223c0a00001018040286127c0a0001a0c4366256007c0f01c84160fb8c0f90089005c0b0d0df3800b0001aa7d895801f03c5f53c170ac0900008954080001a9480800007,
  0xe03b268160001a02c0a048073040903c8f0c8170ac0c0001aa7c0a04807305895801f03c3119065178661e47502c00068310280a0029f068366240f5801f0240a19065178661e4750280006a9f0c436,
  0x586105c5447ccd331e23b40231473354631b5701ac6c7057b8606e039c30080006a9f0580c02c0a6b9920480730409451895801f210583ee30860f91a46c009701cc170001a0281201cc1625606b992,
  0xbea72bc15010000682e0081801d60729893052804815078283881d024000682e008180cc0d13829240f3634baaaaab628040001a00408a7c0601c31029ae049923058903c095801f02d14030a70f404,
  0xb8010181504c0a01059008180cd6149e0900c2c09827064030002ea7c1a01059008181cc071bc42798e30bcaf08413028000b81a010590401e4a0090002ea7c1a008181cc07010092406f109e638c5f,
  0xa985d6281caaaa43f4070002e0084a020000082e01c0801037124ec014cc3351fa805d62aaa3ac52400877edf5014000b802114070002e008460100000cd300c000091a00c0001c02024af00c020001a,
  0x6e1ad360e4042a4096090d0510080001008014db018000041a0480500001068130100006803a7c040b801018050cc07040110514d361ad1c5b817c87a9c2d174270d4a1004000140701c00020070b8af,
  0x20041a04001000040140100cd8004000041a05401000046b404000066e004000020100882402000060085000800004020080000c1a0080804c12054db]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.refute 10 10 1023 63 891 65 0x3c0000152a0000000280000000a0000000280000000a000000000000015220000000280000000a0000054a80000000a0000054a80000000a0000000280000000a0000000280000000a0000054880000000a0000000280000000000000000053dff9250000000000000000a0000054a80000152a0000054a80000152a0000054a80000172b0000cefbff34000000000000000000000000000000a060000000000000000000000000001fa001a00100000c7a00080000000000080040000ffff0b8200801c0ff0107f0101421d0000bdf0013c48000008000010814a00000000000000000000000000000000000000000000000000000000000000000000000000447820d800000041b819ecffffffdf6401f2f5f00080784000ffcfffdae62d20ef80008000000c6dffff64af2af7000000b5bfffff000000fffffe7400000000040000000000000000000000000020000000000000000000000000000000000000000000000000000000000063e06b2739e19b70000000000000000000000000000fddfffbebf877c85cc6bcf0e95ffffffffffff0000ffffbfffff000020091203089434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
