import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3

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
  0x6ab75a2d6e8801aadd6a759a20068755bddb24d2600d56f743b5d080355bdda68401a0ddeeb449f4f80377bad06874000ddeeb41a0006a775abd50037bbbd4eab5200deeef53a9,
  0x68015a2d66c029a8004fef5a0d400b4001bad16ef7a61d2ea75c02c763f5601d66b401bb0a85320351b51f5800de27efb7a1ce5f3199c561d6fab006813fa3d26a401badde9541a5,
  0xd6a51a00527cada2d6290041d2e97b5cfdb60027cec7768b59b00ada8037a045ded001bdd100811ae5daec01a2deeef5c02c76b31fac006a927bd4f93b5a942a95a4f29389c0ec77,
  0x33995467697340a4960281b58f40b06437b4543c9bc5806cb57e741935d7a0e190013fbad56f526d4276af5a9427c9ce270680176b292bed8cf2e4b6b1e2f2542a000934feab7a4e,
  0x4b1d801badda7f544e27e12e2670dcadf6524b003769fd5064edadb8c909e76006a93fbbdd6f4321827262494d500117676006a93e93281465674006eb55bddda4da84ed5eb5284f,
  0x4fc94a09792344c803692ec009f49eab75bb319d1432b2a14b08a5b8bec36a8006f774934fea8ec5028a552d2b6819c0604af9d801ba4f994cd2b4b0013faaddeea484e27e114a76,
  0x30938a324540037baa49a7f45ba3b18b4ba9d700405acafdf53076006ef75bdd524d3e7631a84e8a82714d31255d950055f69295ed4d0d9d801bbd56f42e16b8d3530d2006ab75bd,
  0x8a8fb592390bd49a3a57c44b12f2bbfc5c205fc5400934fc24844d8ac5401bbdd27f5461524909c4fb8d7c009fdd6ed27aa30992484f54290cca50a8725cf42953401bad527d2664,
  0xd527d26d04ac909e4e02b44020a07361af153b4af56521f4b8f27e90cbc74578e4a4de7793ca0aa6f006ab7bbbdd27d26d002b44020e6b829b0959213c9ca4a69f4e55f93956507b,
  0xc76acec36c863c023b1f1489f2837a88f8d80502d9ece268ea225c949e42c195ebede4311880126f37aaacf20049ea93fbd3a491284e95a5da2013b6ac765227cb8de7a6a9bc01bd,
  0xddeab7a170b0d46d0d1c0e6b9714c43401badda4d44f2558895cbd1100377ba4fea8ca66514adf65255801269fd5138652b2913f6d2e3d1bc01aadeee93fbb499d24894274ad2ed1,
  0x1de1d6e89456b128715b5656b51148a401bb0cad91eee120960905148a401bdd56eb769f514909d2b4b949284f9c9c4dd286997813297f54ecaac38802c5605b454003b1e6162200,
  0x1149a8312795cb86f511f1b00a6b1e844180cbd55cbd6385e1a200365d89984dc468b461e8e89785864545271cd6733631002d16b79388037bbadda7f5524276290685514ad2fab,
  0x60013fbad56ee49a5506b752530a3d86200d56f53e93dd9389e94d6eada832959492ed100eb063293bed4f2d83d064152e11088009fd56eb77bdde24c9dab196b5292b4bb4403ac,
  0x959382400ddef5269fd16ab7422920c4c5a5506b4d0690c06753b429a624ede0a6b8b6017c6b0497a7b83132da02e532b961c0e6940c006ef45bdd70042a14da2f58e0c09319861d,
  0x2288e9812000e0734a040037bbad56f13e930425c0a070936cca960e93a49a5d4eb2f438cbe633387c4ad80e00deeeb549f4981d2e654b5f09dac926a74a1d006e93e93d5188cf24,
  0xaa2282400ae530901d006ab449f49eeb7bbbd2ea75c0a00eb2f402d693862150a260a662064a0b45f4e49e5c65373765a09091a9b994cae587039ae04801bb4fa4c30de4d5edfc44,
  0xbd0232f96cc6573394c3b6cca1263891f05b939b83d7cc4ad82400d5150bb2d0f0037ba2dd6ef55bc49a7f4ba9d694d404e0a049ee1ed702803acbd0c430980e8e32f98cce1d6d3b,
  0xca279b868006e927bb5119556bc78839bea60e31cbe004fa4f77ba95bd146450068527b7dc0c801bdd56e52822006ab45bcddef7749f4998b4aa0d6ea49c534c0535c310080831ac,
  0x55af02e6a0024d3fbdd56eb76a2094912865688057c0c941564e6e272583c56d5eb1e602294a49edd0483cbe1811afc14c76fa9982ac346047c4d8d9a401bbde918716fcb0f72b72,
  0x118917ebd051a001bad527f7a93dd8325012921564e6e272583c56d5a50cad100eb1e652514a49ebe3481826113506046bf052f5aca660ab0d181ad0f82600deeab75bb512509e4e,
  0x1d12f294e8ec54e229ce66b361e006047c4d8d8c001ba4fea927bbde84a484e064a0adab4a195a201d63cd45292ac9c9e13342ad78f10e0c00ca76397c14d95fab42600deeec0218,
  0x5b598ca67e2786076b6d1c9213000f89b501800379ba4feab77bd4984a484e4b148ca4fd584e1b97cc03250564a34403ac7985d56230c1564e6e0f00a52d83c0c08c44cb4532a3d,
  0x9a943c36cbe609aab0c49cdd1a8ee5b2b948a9c4539ccd66c52003b51c930a879103c00dd6f53faadda4c2524270325056d5a50cad100eb1e602511564e4f0985c40215588c3c0a,
  0x276ac19282b155284f32a892cd12900405ac7984d4aab118787c3b260a4744a8a448ba607ebf05827a4dc2909d0980379ba4feab77bd4984a484ed593c19282a959449432b440202,
  0x93bc44e3d140a4140e6c53d5a27003558ea6148037a06538a1aec7070a001aaddee93e93064a0ac4f274bb00675291256fb8a098bafd1380376180d3ec3c004feab7bbbdd24c2524,
  0x9213b56361f25026d0ca032505694eb04f9514658751b8d1cc6000dda4f5418cabd32c52c00a001bddd6ed3faa4984a484f276af58452904e5ca50f250ced1064a0acf36801a5255,
  0xd56ef74129213b56221900758452903250552784c6076972946a27b5918260049a7f55bdddc9128d0ca0886401d613c9d951ad6050371a8006a49cb4286a00dea7f5493dd9349812,
  0x511b9566aaca942e1c03104bedd5f024694b0e8013faa49ef777ba3b04a484ed58886401d603250557884c8a522b3ce53274a13da12e0319d4a1eb58a4900aaf0755a1d006f5269f,
  0x7d8a44c0a61b601278ae87001aa49eeb77bd110c804014a13c9ca2372acd4a50b8700c5f6eaf81234a5870009fd524f75bbde84c2524276ac443200eb0040c941564e94279d83a65,
  0xdeeeb76361f490443200eb1284f273425d9433e545159cb0e8851b8d1cc3a004fea927bdddee826129213b56221900758452900819282b4a4ab274a13de21d1f071a12e0319d4a1e,
  0x3652959538e5ac51b141f8f13d9c2046028006a89e4ea8b8900b270dbae20e081259230006eb549f3299a5652442411d3c9a5e66c6e2e22d253e949cc5000aed2d5827006a9269f,
  0x24d3faaddeeb7a1c0c04c2524276ac443200eb08a52064a0acf3014a4ab274a0f83a653709c12d3030a1ba28006ab75bddda4d3ea5922503a65ac90944361f0604432010049e4e,
  0xc86c624e11250abadd58ca4e015e6b1e22a5f0397aa66ab58ca07006a93fbd49eef740c9404a484e2788928552b6ae523200eb1e6130e06046283b0d4cb59209004f0a059229812,
  0x281452a744b19d4604d2a8353b4d736c0204006eb55bdd124c0e7433944a0964ab4008946d8075c0c02003749fd56ed766351c90a051783d02c0c006e927bd4feab760c9401c2416,
  0xd527f77bad16f4a0954b340c26295a8de9ae00809b619006eb7baa4fa4c0861038080324091424a13006e93faade99cc6659236d2a120068927ae190304407006f745badda4f5407,
  0x522a0a4f40d28ccc614a3400a19a693c0e020086caa58943d5fa2e16b117c0d07361aa7b0d8037baadd6ed3e930d06008a454250334d33185a04f038064ef93935c1cbd6aa983600,
  0x6bbc81c566abfd4c2b10b0d8c090c0037baadd6ed3e930d81148a8293d034a33318528d0028669a0701004ab287a8b83ef36215c1ad83d9f55ed598309321c006f755badda7d2604,
  0x2387001badd811486630872941d1a87001ba0219839801d12e341c000e32c1c000241ec10d80375bdd56ed3e9302198c2946801948a80cd349e0701004a4f40c068361c93be4e41f,
  0xbd6007a3a858ed98c8249c5d762b0ae44400046583a00deeeb77aa4fa4c9e04542912819a6998312e3081c02d0939c9ae0e6a9ea50567fe500a1e030a5f3956389254a90e5a6f56a,
  0x38044455943d4f4206abcc14576c4bcfa22006f755badda7d2604522a1281927d34301e7a19a5c6730b4328060281c0401939c9ae0e14b558ef93d0972b282b3fc421b61870ba1d,
  0x30b400a0700ca1ea7a17b557e0a120037baaddee926043329150940c93c312e33985a00602d340e0279b14ae0d97b60fa0d006f755bbdd27d26043329150940c93c312e33985a005,
  0x313e9a180f6504855038064e726b83852f9ca876f5801d0881a235f82de92e338b0381b2ec2c7c3ba5b319071b1585721c006f755badda7d260d1101148a84a0649f4d0c078cd2e,
  0xf3d0440d12154ad273935c1c296abe4f59511876f5801e8e838e77686c84438d83401bbdd6f53e933081c04a85230dfa1b2eab2541b0027f7baadd6ed2604522a1281933185a005,
  0x279116d785bdc6104d2b4243600deeab75bbde27d2604522a026940c9840e0106eb2f57c1c65f3199c3e256c18006eb55bddda7d26043081c02a8521989e940cb429a0503650312e,
  0xd9a91501900eb2f466680180a15010614608cbe6333870dd1294405bc1eab522aa466608006f13fbdd56eb76930229150134a064c207008375866680140d7a0c28c1197cc6670e15,
  0x1374630300009badda840a00dd6f53e93d56ec08613329150070084c9e9406865a0140aeb00a06ca5e810520f3ec3b950200345bdd56ef75bc4fa4c2694021840e0dd7ec363b2,
  0x13090000d02bec4600d51504400d51483a00dd85c3800dd85836000ce974fa60c80008190c80377ba50ea03200de8083000d56ec0a0d2915028157d84c0006041d01a00026e8c808,
  0x498200c9f09c5c7397cc666e6b70acec2a00de6ab7a08030113fbb02a4c1b171ce5f31992411d2f575ba1f153a27260d75e0537cd97e2d97448150bbbc2a00d50141a522a3edf2fa,
  0x2e8e89514140037baa4b8940005498342615b405401bc028352604d56f53e080304f53a503a5c2a441c65f3199b9ada7737452dd06768b5f6724d35a62316638029be15006f00a0d,
  0x83179070ec315c5000d4864401f800a801bbd503526050a95027a90c85ed63e793a4bc21bb8a401aa0427c0dbb498340a4c2684f53a59bced0615291502e1e7dc043e26793e9d05e,
  0xc85b4a29c54089c20c340d0820000340bbadda7d27aade948a813d48642efb516940e0141a2f0d614a0a401bbd50141a9f4984ee6152a6a43217b58f82da5268a17487148805574,
  0x5388401bddd6ef54060427d260d028105013b9854a9a90c85ed63e293ed441ed281d2e874408054f22f6226332ba1acaa5a2d8844f2cc55b0169d3622ace21006ec11aa4fa4c27a9,
  0x6f775bb512840401b0d89028814356420a6c55866b0748ac006c36cf45000ce09c4e00cee784e00ddea81006028353e932915027a90c85df61eb9886768914ce602267d176eb8b,
  0x283409aadeeeca4544b85427a90cc372f980bbed45a5b588734b2cdddb3e2715a53222cc908401bccbe63279abfe6d639cc60b001bb4feeb7a6368805443b590fac2b1ac0ac842b,
  0x690f8762b1d0b64c6c6ac8814446c47cd62e006a8a852283ecbafa133e4b659880b401bd008acdad80502d9c2b006f7746400b56440a223623c6b15802ff9c58d844e00dd6f01006,
  0x5a36196093683ec7436b9d5193f0480062d8359b68232006f4020a05b94620020126fe30006ef55bd0b85aecb7aade5302f006f755badda7c020209494a8522805e48a17da88c897,
  0x28285f697d1e934ad8a70d466b37944cbc36006e8c86b36d086a00d027f7baadd6eca85228285f6a24b80803a3d2696c23119539663389bc8bc34006f7746401005623ab08c464cd,
  0x532dc0e30783001bdd06ab75bb4fe8f49a506004041292950a45092285f6a2c1104604823868c8865a0d8140b6ad6cd87a93500ba737d4804caa223a83400d027f7bbaddea8a852,
  0x2a04f52190bbed44970ac374a0c16647240c006f375bbd56f7409fd1e934a0c00808252529150a01792285f6a24b9921b97cc66b3627171205e82402c860091a204fe1ab124050d5,
  0x1a003799818003799716000100d034345600de8375405dd6ec0c0410948a813d48642efb510574a074b8f07e3d240ac4e00deea9281a006a89c12000200c0dd50177493deeec4252,
  0x2f3c8674ca711076718f80801baddef75406020213e0d49814189427148a813d48642efb516940e0200a5ec5614420450d605361c66b0704252c02f07de40e006f40236006eb76a2,
  0x118d036360b8f964cebc8e96289146345000028b45000041d82e00021b02c00033582000ddef754060227c1a9302821282727084a45409ea432177d8782c15d281c04976c1acdb29,
  0x320056f6443adab241200c91a356c02816d572328d80f6b8040082403985e00028345e2d000542e281d8a0002509ea74a0c0d01c1c150e888322b160c3359bce00814100b02c241c,
  0x19b00f00010da0e000340b7601000181a0a874442509ea4322b160c3359b108704634d281c303607670040a058402cd7140b48240412005e015b0459401000100c01008037bba,
  0x6bc8220049a7c112908000086b0200042151104f52190e00404b20b91d0082060684e1d118d34a07128402c0e8c83c800b188245e8d47e0cba2408954120006cd42200020181209,
  0x150583d015c04000088f8780006044882c0049a7c118a060001a1e04801260d02dcc04000e88827a90c8704615d281c30250604834270080964090503e9c0419840225e008000a93,
  0x80037a030180026010108752190ae940e2507810201208adc2c244383c009f044e848004f818113b0b001262e088001c040980404211107752190e0242a0c082dc525e0b844761f,
  0x1285457a50780c341008e4efe3d020396c160f2280600035983c00035781c000980404210a894080e122dc2e271d9103c0400018115c138002601010584887120037792088037b91,
  0x100aa07554300400934fe181200deea930040004f53a50380c160a00808421d1106438230486c2a3612adc52171f0ed9ece5b12c75010f899d8030004c02021087445a90c8704634,
  0xd514c0c00008180200dd6ed4006000135204000074a040000c020400801269f03494080001048060000808040049a7c1006958080013d4e940e180c86c38010100c1816090110e09,
  0x20040401006ec280200004040302804000d02bd80a00010180400]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3.refute 9 9 511 63 258 61 0xf000000000000000000000000000000000000000000000000000000000000000000000000000000000195200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019134d200000000000000000000000000000659520000000000000000000014d39000000000000000000000000000000000000000005200000014800000052002000000087b00143000006087a00048040004004a0044700009400620043c00000019000007c000010181000179000000000000d7f300000100000435005012c6000000038005200008000681039f000eb5091006820000d51ba004c000010080000ce000014282a5269b00040c69008000000a01001580000005020a3f3203000a09a0204000000742a02d200200000110100061c600c0004e8e400007f60004808400003f3901a438b36a00c4ff5ac70e01fc00c533400e01fc19002439f1fa3784ed73c72e15ff2000318308957f _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3.cert (by decide +kernel) a hF hC
