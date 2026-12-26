import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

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
  0x11c01747a00005c0b4788f2001d5b8573665a3c0008dce6dcd8008dce15c28008dceadd58008de0263b8008e51d63b0008e71d1104750011c0164740011c0194730011c019c720011bc06c710011bc0600c0011bc0580b,
  0x8de398730008e04708e0008e0ed5db3b50011bc809010011bc81102000ef5e0bc3780001debbf780f09df0008e11bddebbe77a0023846f77aef400470060e340047071ae300046f716e31c58007151b9c5b8b0011b9c538a,
  0x714e51014060011c017b970011c1cbb960011bdcab9672a001ca46e72ae5400470810f0c0046f78501de10007291ba033c20011b9ca3940011bc80100000ed9c73c100040880bb52b6edc8e0e61ceb01db0008de39c73800,
  0xfec558da050b51f800470756e6c178380727663e8008dcec1d80007491b9f43e80010220385a1ca47473a9d8f80023811d23a002378e51ca0020340781016a3d800748e29ca201810002373a4748001ca3857147d603800,
  0xce1510fbb4902001d83a48dc1643c3b43d9200003b08dcec5d88000cc2163fa368fe001d238a7611b9cdb8575620c3f87c46a80cf78700a47ea3f8008e11bdc2ba4760e281700e6fe03410009038648d00040051f5b2066,
  0x8c726418008df1c1d838a728e140700d05c0bdbfb6300d1fa3fc816c807cd11a100200a41320638170359f98fc002370670a87d241000736e15d8c6f7571c1c53b000c0e01cc7d384010161a2348ec80137d3c2ece4031e,
  0x8e0e51c53a490a0117f0300647251184690c001d838a748e52429c93960f6428009080ee4283e07e88e428003b321400470756e15cd9d93840b4ec800714e163839b7286f41602d4467481fc840011c1ca38a74889112830,
  0x11bdca470760e29c2bab7371b80700d8fc694c980934600801b7f2820c419b789066f4168365f807d998660c418dae9fa3d2146438008dee16383a4760e280700d8fd20e430090386497b1a00080b01b1b239a00a3f000,
  0xe082c03008623224003d68dee51d23b0714e6dc2bab8e0de01782e01c034d299363e68deb86d0ea008019f8402f602d07946c1758e01f6240e01c9c2058f65ae852912001c2c6e7acf5800394714e911ba360da1e500c88,
  0xf28d4c68007366c188802914001ca38a7485f8c6a3746c1b43ca0131a001ca46f70ae29d200e01b21cbf4880dc20a44a02012070c9992340010011b290e0023838a7491bdcdb9401b2203720110421dbc02f05c03a44a35,
  0x8fe68c034814d00b18700463c6b83c012637204003b08dee29c2b1d40a0242e31591800237b8a01c0364500234a6900248b0011c1d239470ae2a37c871700380697e31ade24425c4b60b81786e1048050148a1bc6498f009,
  0x91a636408b801cdfc70a5c4b65fdb19422a60b641afe5ec37804c852a6001cdb8a360694d200491a00237b8a8e0ec1d246e01c035bc02e05edfdb1c8b9192042d0520b87b24080070b1be3839b748e2a4637805e0b98a809,
  0x48e010be9933a2024aaa642aa001d246e74a63400470728e91c2b8a8de2e00700d90e63640c8d2a65041883391d20ce48022ac9712d97f664378c92fe012119119530011c1ca38a2820c4199ca91c0023838a70b1be4380d,
  0x8dd1c1ca38a74867dd33785f81982a4823da019d42ff74e0f0e4a5b00063637bab760e15ca38a8e0e923700136c36c0119f74c50418b785f86f4e483674e554330543daea0aa8007291c1c2b8a8de0c4a09bd05ade0bf380,
  0x6c691c1684b2fabd97f8091be9906f8008e0e15c546f05ed8d16b802fc5000219363e024c6264318001d5c70760e28db25b05e8b4a003974ac703f07f63ee086f82a4c896c000b82fc5fc332634b2d90103a500063637bb0,
  0x342026470df05ed8dc017e008c718a85d4801c439a071be001c53858e0de17b17e05ad8c6f8008dee91d838a736e15d580e01a54c0c81b33e6886f9a1028070cb014000eadd847070ae2a379b61b6004aaa5b318de17e17e,
  0xb87fcaa8008de0380687e10892470800748ec1c546f70aeadcdc6e028068cf81d01a6885c00e91c6840499603237ca997e2fe1982a37f4b8384d800400a7c83f08449237c003b0714e158e3150b854c0046f8e0ec1c2b8a,
  0x714eadd839470a038fb85d412008db30d032d941b04d07a704c60007491bdd8470714e15d5b9b1be0500d00d344004cf81d01c555bc31c05c0bc3f05c3ee010d6c8a0325540046f8dcec1c280e2fc1982a4821c27c80332c,
  0xd6174fc23d0008f52c97d47a001ca3857361c4353253f03782ea400328f52c97d74a00237bab736038d6b32032008d825b0011bdd8470728e29d200d344004073786380b817b63700010c606d0ea21900a3e0f26300046f,
  0x1be0500d19f04a074c600d1762e12d1a274a5f80080e47a1890005d91c0652ca472fa8f40038a70ae52380b84b921ca08312ac6f5b282d91c00238385728ec1c53636fe0b41780237abf18003d90e001ca3857368f40ca40,
  0x88d84a78007491b83c0573da5040047005c0bdb18df0011bdd238a760038068b81760500d19f34407412a5a1be554c617e4b60106f23d658008a08194b291cbe814000e285c25c90e504ab30028200237ba4714ec1c2955,
  0x748e500a00e01a0640d9b600453c328530c27acf486e0c65f4fc20d4c49942e87616c9292581529e00237bb08e0e15ca38a74806c0c81401c035238630c85f53126516c92c048151bebf0a7b63066d75161410626f4e4835,
  0x74a001d246f714e15ca470002680011b23660100f9930128f4308df482dfc378310666f5ae82d5f600237b8a728e15cdc703260252037a0d27e02f15505c0bd15b5d07c8f4003a4714bfd7d83f2aa00237bb07571b9c2b9b,
  0x728036469a50091f8033340dc842320007571ba3224b0011bdd238a760039d299f16c08d328b6000e91c53b033e08c092624962d85b0008dee6dd5b8a70ae50320630020380d2fb046048cb1983260080247e00ccd037210,
  0x70b1c006a4a0020391f0610e237e43a5b5f80c4021bd4000b41b05d6cb23c0046f748e29d83ab73667cbe80129e0505b0640c6038069b64c4994010bd8c8074d6c8e1bd2380039b760e292d17c6f44fca52fc91c00237b8a,
  0x1a67e4746691e0700ec900a618633c91008e0017c8390b2380038a7ad1be373948e0e6dd5b8534a64c013d73e41b4fc3d87b2710e11c50872440046f7611c1c5385728038068df90ebf24183106c6f6480008deec1c5394,
  0x34bee4923e91a184010df6fe96e4183100813ce4aff6c21185b0008dee280d00101c0340e01f70523c021a5005241998530c32464900007212641c900011f641c8591e00125c6f748e29d84702fa004a781416c19031c65,
  0xb719246c640011bc0700d1bedfe41c8d91a0023803106613d36c8d000004014648c8001ca46e7bcf78003ab7371b8298613d296c003a4728004318b60ec1a1068b60011be38394748e28be80129e0505b0640c603806c8e,
  0x5f924c0046f8e003806830062d82470007bd1be3738a70ae523800e1be005ef9418c8f802a86c7c27c8de80405ae02320008deec1c547001c37c00c6403521d7e03106723632000728d153604c91a001c2ba4728005069f9,
  0x9260c5bfc87004068d28b60011bdc2b948e0ec1c500e1be0063248e37b24c16b800092500130034a0d80d2fc8c8001d5b857487f10b85a928001ca3a48e11bdc2bb0714034de9c90580b5c02746ba0102200944864c1b01a,
  0xc296c319ed0ecdf8fd834064169ae8b6000e1637bb08e0e51c53a401a6880d1920120386fb7f5fc0c4199c944611a4a800714e15ca013036644a78008df1b9cdb857571c1c500e00253c5b25b1bf190312113d27e802051,
  0xe6dd200400cc94d901c92e00237bb07151c0069a129e068d18047000be41c8692c001d846f8e0e29c280d3246880481a346021c002d05e0d0df495000ec237b8a7491b9cdb858e00345b192344024a79a400400e4a853,
  0x352218e80070ae5237c70714038068b664a37e4aaf637a024184965fc2d8003947151c06f82c05a729b183192a00237b85714ec1cdba48dc038068650a61852d9ea0c72564b00992e64c0d19f04a07592a3e00a1d8f6b25,
  0x620d7419498000e29c29923260124b800748e29d819603467c1281d318630004708dee91d839b70aeadc537805ee00070df01ac740499262a010c981a33ec700e85d32c065200730ea81ccb0008deec1c500d63a6844114f,
  0x5e37dc019631925c04c980020118f8860da1d4faa010f2169ae83205922c0c81545ad841d0b60011c1c539b70ade01782e91322dbd1c707122c0046f760e2a3818c6f00bdc000d92e024cb00e1be0b8d114f34922001082,
  0x1d2264549746af5dec0707b322d008008de03646196347220411a30012063f1a3000e15c546f32668c049960011be383b0714de01782e16c050070190368b58e1404c4994c518a0011bdc2b94714e923800e01a2d9bc02e,
  0x4694438008e0e51d846e8dee29c2b7805e0b80700d91021c370823ea1482e2014047c404b1101064c4380070ae51d846e7147d50105f0a4170011f134a0190100070ae51c53a47ad1be3800d9101b9009f5104de01782e,
  0x3ea001d5c6e75868c004707491bdc2bb07142d80700d6f00b81798a10e068cf9a263854c0e87e0b8024fb9a1009228c500070ae2a3780d34621cc931e348024420850068d4a08870011be3838a6f00b80700110f205bfc7e,
  0x706c98f88610b8d681602d06e758f18300748924080070b1c17cb1105aeb000470728e28170310667298f8008dd1c1d83a40a819a411ed3e4fa8020067d6804eeb113be1318f0008e0e51c53a405c0c4e4a010001f84224a,
  0x33e8add903576679993000748fa1c51a38dee6dd846e8e0eac2a06701c0340d19f344fa41281d3eac78008053426b4d800975ac7dd648100e7c1931f175e1842e3ae6b40b0169e33ea001cdbb08dce51d5c700a819dd6006,
  0x32cc9804c8f6b52041948805ec44031ea3e21842e26864c00243224910001c54705fac3817c810011c01602d61cd680046e756e6dd238a7631be383b03ea6582a06701c035d60063d47c43085c7691f9ad1ad9020b016823,
  0x60ac140030563ec140039b8dcec637c70714eadd81f532c1503386601ac9a4b804010024d11ea3e2ec83085c7691f9d9b055fa784f303a60a0023838a7360c8162fe60a9a01c3050011be3839b7611b8fa8540ce1980700d,
  0x3e40083f0706fe7be4897d83b06d32c1c8fc001d5c6e8350680038572905237c70760e29d246e736c98f6c1705c0c500c8337b0541b4165f8680011b23660200f9f22aa1c1bd155000e9237414828001c500100669193000,
  0x36994cf9a22fafa52da441c21718f231002024d080d0011c23798a16c1503300e01a7d582b269045563f006010c45d602f0680264447e000e91c53b07571ba0d46f8e06285b30501ac98334823ea150071553da5fc0a1a5,
  0xe6e3739c7380023d47e9032280038a728bea408008e00c63f0004629118f0008e00c01922648800238034462001c539433c6280039470ae28c88b6000e91c539433a050003a47d11bdd838a01a0380a0b63145fe3f019,
  0x5a89a4c80070ae6e3803038676c1603d06e8ba4e000728e15cd9fb3f01a24d800760e923739b70a7b1240760de168fdc9a000ec1d5b850a819d2db280fc172489fc932001cdbab728e92371e93e09180306f6487b835c91,
  0x750e9e4e9f20fc1c12405a3f27bc3486d3d67fc01499000ec1d220100c020ee9de3be1324e800748ec1c539c8dee51c2b9b8e01503397f01a6440499e33a04800803344090114992fb2682e49b2f8e7d2cb9d73d270e002c,
  0x24f5dd34823daea1d3a0193a7c83f0840e07be4f1a5004774ef84d0981051501f4781b4349ff4def60183d93812780002403c8fa4f00031b1bdc53a48e0e51d83ab7371b9c28540ce19806991012678ce81274d266411ed,
  0x3ce9641b39d3b6e78180008dcec0f8a1e00d284003ab7371b8f4c9b3d617834a3b940001d23b07571b9c2b9b0fc210f61ef0e07ed0985e0d28ee4f80031af5a37bab8dce29d83a48e0e51c2b9b29e15033866322024cf19d,
  0x8e0e91c53b0736e15d5bb20a819c3317f2fa965ce81f73c8f0340693dce11d43a7942ed0183b300c72dc183a06e70818000736e14be85c0601ac342133fc18418000728e15d839c8dee6e380542fede4fc0300625f1cf9c6,
  0x8dc7bc3882404491a4886f3f87b82eb26000ec1c5001344c98a79fe000635d246f728e29d846e756e1406991012678ce81274c19c2a49929f27993001006090111a593f2803097c73e0c0f7c910b87f018000762e7237c6e,
  0x33a088120010248e9bcb240de0c64e006822e060903f07896538afc2845080039b8dd042080008dce52383a49341c648a163dc1adbcb240632700434a07ee05a50008e0ea03b06f74e805aa034064d7648800760eadc2ba4,
  0x706c91ce86973ce1025037384d280018d748e2a3739c8dee51c2b9b8e0034c880933c7f8ce81264d04dcf824002e9a4d071694508349f300c69dceb9e9387001602d44c508003a470ae520846f8e0ec1c500d322024cf1fe,
  0x44cd74188576a87180038a70b1c0df1c605c0b800470714e141682f0686f99300031b1bdc2b94714e9006991012678ff19d048004be061060049d339f64c5f4a114f34ad2803008922858a1000728e7237c70736e15d59a7,
  0x4580c4378570a20edb1a71676d58ed83507ee0c031a570253c38a2e694eddd13a073ce752c8bd4a85193318b1344b095ad054c33c4d000596b316689a134001d0ba26d2e8dd10008e11bc8d8e81d2a6da50008e0c981702c,
  0xe6dca366702020d3911224a44890005ccb9d740af59600237ba470ae51c500d322674090094c898c710c817a6953314f190001dbbb87744ac003a4728e15cdb8a8e0e7237b2601a64404a4438ced4ce8220480491335d,
  0xe01d837bbc4764ac34b561905486b0bd288965c1b6800c07dc0a48080445732cd2d84440038a5ccb2d7414415ce0d48806230695668002d0444b4a90222001d839b7281c165968224101a7969520444d3a541ac609770d6,
  0x322024cf19d0027f8111422eec99221116b69142b8516760b11309a076500e8111000e9237b948e0e6dc538501a6440499e002c99221420c20c0e33802eeed4ff19d044090be0620245f44d033058d8ce19be07c10938a68,
  0x4460100e9a6062001d246e2821bd339ed0a26780046f7291c1d246e714e15d83ab01a644ce8120129111335d06250437c944e29d8f68452800ec28b836c2c000302229e80194071284001d246f728e163838a2f81841800d,
  0x70b1b8ce8223220481794237e141b08550d87c8178008dee15c53a48e0e6dd5b9464c0bcce8223220480480434c8700e8069106b0139420011bdd2470714e15cdb9401a644ce8120125081682f068c991103133cd7c281bf,
  0x6aee0db08060aa1b0f9009000e51d838a5f4bf81d804448744a783c5f80bc0046f748e163839471444431061060034c899d0240245c8ba2fa0c4190330586791da450440bd3b1405f45141da5844809c16000728e923838a,
  0x280481137e6c20101d144066109c10b904e2e9b101d4b49506f1484b84f00038a34a2e8003857287045c800756e15cd9c20660023813c062001d24708dee29c2b948dc64404b5d0666740923b488e0122a760440bc1c83a,
  0x3e47080047416c05009033084e085c99d008021ab1a707a07cc89c1000e51cd9a734e0005d14829e0f0c899d0011d1bf3610080e8a20332901082038232207d2d2591bc510003ab760c20c880070aeace29480011d0068b6,
  0x70636c1d806708d58a78da4901c4e13b52567148e11e1c83a07491d5b45e85b8b53e4584b4ae95d82a4b22c0278001732e82c858884ab93e4002378e91d2002378e81d0002378e41c80023811e23c00095bb97767140046e,
  0x37e72ca7847174d8412009000ec1c53a439672c0038a760bf0df80070ae28df9be000e15c51be288000888620c20c00680916c050094774761a1aec744891c933bbc0d2d8dc002c2f86281893c288090641c10720e9ab8b9,
  0x8ef2063f19e4e31d01ab836c2018122004462e83883c29e85d66800760df10b80070a8010000074885d06800728e91069ed0011b9d21ed278000068b68ee91018380222188308140248edaec740121a09e481288010df03c,
  0x4e31d01ab836c201812022134d29000c81748b1db8da072f01c13c578cbb97d1062123b95a0eb1ee4bd6c8f3124965678bd306950048001f83f87729c1dc001773cb792be8003c7794f21770000de4f028a0d2822d80a012,
  0x582d80a0128ee0f42584c05a6f9ab80400c269c181d08a88cec83e1f8001ca39b34c2680038a748730168008e00b416000058444be0620c20c0068b68ee6280a012700910049410de4f0f6a0d76a5dc28acd8f4f306f99e,
  0x42400088a114281a57e0007368510a000736ead08a11000e51919110000345b0140251dc30862222024163979031f87e1bf39653cd303b3980cc1f03f4466f80e80634e02400385756710e6000714c00d300072f2063f326,
  0x648cec000ba5fe53c1e1bf648001c52ff5fe002500553f684c2885d490c200039b42684c003857367ecfd800048074d389a47c8e4040550d01b0f82390011b9d59f03e00000200894084980055424001ca324600001cda12,
  0x4007fc3532d49485c110fc1909106d0db4cf1d01b34a44c8b1383b70780e49fbc0628f14773c65dcbe8831095683ac7bad95b44b067aaf1f8001d832d65a001c29ff3fe0003486b3f492028b4f000eadc2b9b3f47e800481,
  0x6c236ca583e1d0b685b8b53e4bb95d11422ebad489181900013f2ba14aae800106212bad7700072f1e93b245074089b0ad90000241800d5f82d80a0128ee8491cb3b0a637c5d14f69e154bbbb561062800bcc8f47e83197d,
  0x7787156c8c823a2e4e0042190001cdb85728700e00001f81440483001abf05b0140251dd09239676e5daec74778ed4e28531be3a47211c2562e8a7a480d4d3c2a97761062800a448f418cbeb3504e320e08da0720e9aba6e,
  0x1900001800d16d1dc048c84747ac2885e3d20240039b70ae50fc1eb000024640fc3d21a4640008dce6cf59e90011b9cdbab3d23f0000090600357e0b602804a3ba124722e8a7b083140059db97488ed4298551f8145aec74,
  0x1747f4a7871522b68003ab760ca14880070aeacfe9fd000e15ca1f93f20023f38d1f87bc3106f73e1c49e1f0002021931a74ec7c81d9f83b69100039b3b676c0047073c7e00046f738e74f90008dceadd81ef3de001ca379,
  0x28048009fe6ac76c120226941addbba2522e80a79f81747c8041a7610000048650c80c0068b68ee6280a01247432088b8d8fc911da9770ae145339eb058188be2766c67e41d8013fc76c12022694eddd13a03f07c8d3808,
  0x76c21941fd0e2d3cc202f29e0e548b8204e6940037e16c0500936234a0752d2541bc6112e184000e28d29a4626010d28000480885d29129ed3c00004010df9ab1a73580883581f522ca0003943586b00005576a2da3b98a,
  0x7005f0312da0121943218001a2da3bb1e314050bb85534a1443035d48b1ca3a0224ec7f8178397042e41383b6c46940005534a0b1cba679031f8d28000aa2da3b9a590289a3d4744ce694003800aa2d80a0128fc99d3b363,
  0x28048311a5058e5d934810031f8cf245044508df3240961400e9cb4500fccf0005b40243203001a2da3bb1e028049c01a53dee7c3886b3e07b8020080de69dae9f28e87e0e19a5000e15cd9c3386002373a43dc7b800030,
  0xe163738633c0023798d74c6340003001a2da3bb1e028024320655b46797e0fc3f4154288600b691509822008695aec728e89d93883e4e07001d8090000b1cb9be05e12c199cb07e694000090ca1901800d16d1dd8f18a,
  0x44d1f8e38416727301cb130006f8e583f6720023904238eca0000b602804a3ba5a0667016d01d8fc0ece3a700721802f05d5fe8ec1e06e610c4c003b06a0c200038538e71c00385736ce56d000736de92d0008de679c399e,
  0x18c32068478e20000534b6ea03193c70e002383a770c0005b19e8eee0189c746a0d75ad9fa6f326dbd0046f800029a5b71218cf5a000dade8001fa3fe18dbc8000a2e25ad8008e0e21a80007002da3bb1e05c01189b28,
  0xdc2504a000eadc284a09e710250006c2e0c2a8083e0df0003ab438870003ab7608690d00016d1dd8f014024635be02c72f2063f1c73981301d9bf39653dc32240480891283f4b4b680fb8761017537b881f89142bada,
  0x444c04e20008fc0e0209bf396788a783f0768917f824602001d5bb03c4788000b68ee9140a022474c780914f04e689c100466a7080e855388b64df83c0986f9aec74388001ca39b6027100038a760688d1000448d95cb84f,
  0x11c1f539c0011bdf43e97100005b4774446fd8084c008e018080016d1de409bf078130df35d8e8c040047a72e0e5ae9cc8e8888000b68ee8e9069ff0b6c780a01248a8690e0220badf02504f29e09ce21a270410802038,
  0x7387fc2d97c02413db28240440b026225778730e5b080a0fadafbb52ee4ace29211d2e746e94d2a2b9165ae52d007cc125444a001659684b0609728002d25a1749680002ec5eae55c84bd720004c898cabb9d0011c090921,
  0x5c8001c2b8a3ee7dc0038a728c6912800714de01800001b2285b4773140c004802006b68308626ae894268493c40240000d9140245b477314008018305b418830b5763c834378703888e83435460253d1137f0d25f40a388,
  0x40800d0693c0acc700022516d1dcc52e5406c2035803408c680038a748811020004061fd0693c0acc20003b0714e9101a030008945b0140251dc3806f46a0900e9a7134020fb8520b87c1720680d253d1b2e5000e29d831c,
  0x700c4e3a3506bad6c3c1fa3f61a4021f70da1a97227829e0d9b2ba30011bdeb3d773c0023845e73a00237b788bade0003a48dd171bc000060e5d12c8a16d1dcc5014634c703806f46a889ae8248e87f8e3b1a00080c35872,
  0x46e010a79de8fab91f587f0b0d5dd3000748778ef0003f41a41807e0dab913c37f3fecf0a78368fe9bda50383bee19f5bec8c0ea5dabed8c4ea9dbc636d4cf0003a43be77c00385678cf00031a060e5d12c8a16d1dd8f19e,
  0x28e75c439c6348941848a16d1dd8f01273c635d1ba674e8e51a884678149dc45f7b277ce6039678002383d87700003b85f3f4e9c003a36f0051ceb88738c681839744b2285b47763c048c685a0f07e8fd8770d28e59e1f7,
  0xd6cf00003072e8945b4773146798d33c4061ac35204006c21c03138e8d41aeb5b3f47de4d8046260018d03072e2da3bb1e3140500933c00200c1747474cd742d0783eccf0003a79401482c9f674c001c2b8a3ec7d800378,
  0x44acf01831e02804985ae429ec803486e1f87e82a8520b61696cb0b0002da3b98a0048959e03072e0500906b0d4c80f4a090aa019098010086b1c002774ec2dc183a616001d5b0b616001c5209412001c532064000101a04,
  0x7bee9c0002c72ebd9d300070ae297b2f60011bc0700e0011bc088110011bc0500d0000240480001a0505b4770246298f00906089418b13004cf1858700deb951a81d34e018fba090b61a4371f05b21540480016d1dcc5002,
  0x8f067d7201d0381a91abb9000ec1c53a433e67c0003072f1e806b1516c0380885d0d21b9722053de0a0ff0550a525db048e4ed1f4ea844772001ca3a43aa7540038a7608150280070ae298ab15000e15c519232400237bde,
  0xeada6b4d000e5108210000e29d21a03400005b0190371e0cfae42a60740e49746a82838bba000e51cda0a414000089fe0611f406b150b4de1cbc7a16c039dc8026fe7798905605317ccfb9d3bc000068b6772c800c81b,
  0x78c811ba106b000815c9d3ca1162fb5f76aedc8e0e61cea751b800756794f280070abe57c8004040090100001ac542d05b060e5c08bb980c7f9dd3203401757202817525d010064148403807c46ad340e03a8f0e0c11a02,
  0x6bebe5e23c076e470730e753a8dc0038a40e81c0000d62a1681847a16c03808c7572ed4a3e9fe3bc9b10520271abe5893c4052f011ba370001c0ef00d62a16808bba3fc0c23e85b6f11e85b00e8eae5ccfae445ee742e872,
  0x330660004707c0c6c0038a748c6d8900001ac545b00e0221691b9539180a4ff2023368dc0038533666c0000d62a1682d8308f42d8070118eae5cc923792e0100d02b33eb900e85d8f00651b0760f29d0f8207074ed42aa02,
  0x1c044c903062b1e9cb8318ea8dd01c086241742e31b0d4ee9dd8517c275a4b80503a4f23c0741020651fb12000e50eb1d6000d490380477600101b150bb0219e0308f42d807002330dfd8e0190ac8d87e068774001c2bab,
  0x760684d0800728e910620c000c7dd380e636eec298540aad82472313ac9c40204408c791dd800756790f20007c2eece5397776001c5394394728003e13d8758350050084f0f8063776002373a47607b0f60000120345b3a7,
  0xeae373ee794001d59e33c6000310631f8f240031f0120345b00e0231d589192776ed4298542ee9c50649700a0100d1ed33e6843106303a9693b03f08873d103c4780404adbb7204470730e7580f200038a39e73c0038a,
  0x714bf57e80063e024068b601c0463ab12324eede41ec7924f002a0c3c67583385c0fcfc5c683b3d6f5830bbb000c7c068b601c045bfa3305267cd081c0551e1123ca0460e9e5b833fa019eb0008e0fc1e58008def29f7bca,
  0x7b0001c546e84cf600046f20a4140031f01a2d8070118eae99cab7d342f581439692e759eb8000de168f5b98790f58000530aa145193c8000c7c5b00e8eabd97e9cd3940d9c6a2403206e3c19f038bf40038a760734e6800,
  0x780f111038d3802e41c3d800002406ba66242d807011324c7e3abbb5fa0c5ebbd8780f111038d3ac70002838172eec0000920a0345b1017b0c49ef10276d0a6150e61d439d63bd80011bc750ea0011c2143de0011bdec427,
  0x826fce582829e0a41a99392f240cd8060046800e478046e0c3386469a6800038571464cc980071a035d301129e0a51238207619831b4d7be0017b0b601c67d1781c06d1e1120197bc001dd8090227f8068b601d1e818bd8,
  0x74c2d8070117b06fc1b0413b8764010483308900cbd8000e6cee1dc0000441414f91ef60003bb012044ff00d74cc485b3d85ecf11df3c02024148128971b1f9ef02829f25d123df076680ec9a00000357b0113fce985b00e,
  0x68a000310716b0f78003b0658cb00000d5ecf11df3c020a2d8808113fce98073d892e0681599f37e0741b0418f09680c8610c4890d338d00472544a866308341a96a0b6d7dec00070ac618c000748e29ca1c939200006af6,
  0x70d1e1c381934c0098c32c0b8d350b0640b4d7d0b0007488590b0005ec7f9d30b601c64a4b80403467cdf98d03a0da3c019448699c68023921102338670ec619605c0baf791fbdf0c62053a3e0000d15ac06c7be001ca345,
  0x3c0000330620c68451200001ae985b00e022bd9ec3e042cfa1120190366da3c19f37e0080e9dc4461010b000756ec0db1b60000da429bf034fa0003d8022035f02f63fce985b00e71a724220359080681599f37e6340e836,
  0x742057b1e0708d79c302b6be180fc8557504f17b000102d784206c0f2831af00006c100ee2f60002d8072203fce980c81b36d1e0cfa2f0046340e8363b8781c304070ed8040b5e1081b03ca0c28200040941102001d21e0,
  0x3fce081499f7106363d00d74c2d8072202828bc1b2f60a84f1ce3eb3be780011410008923eb820520463d22f01a8801b2f669ad81b10610d28297b0000ec1a0f6b4d0008923eb820520463d22f01a8801b25b438d35b0002,
  0x5ec7e82e860490c9c0039b64ebd8000650c296d1f34d3ca0010b47a0227f806ba616c03a3ea247040a4cf98d282e345c9d468a1101a84670c794ec38700cd61ef86a492504003943b076000394748750ea00044885a3e811,
  0x68a75544039226a59a280071a0d42338645ce1c1b38460c0e1a2bdf0d6925a2800736c1983000102d3593b5e0ce9d01c83a45cf60f78553da7e42db5e00020438bde3840f02ac8d7b00023d35f4900e838a76384151af000,
  0x6242d80719234085a3d03128325c0201a05667c0ec78032d14310637927e92d8516fec9c011a00000363c0198f4038089e56fe009af36091cd15ec3450002e4e00387b0001c680d8f0064c6c7a01c045e23c0202415448a0,
  0x7c000237bde858f78003948dd0adef00037af61ed800728e15c51bd37a00237385804f6800470808eec0046f80ac480046f340f6cd00007151b9ed1a000002404800012034088b601c68239475012001dd8090227f806ba6,
  0x35e6bc004748e4030059b638eca00c84e0988a9f40008e802c4007c1067bddabe07d101dde1c51ca3988f29d7c0002394730dc155b03e80002003e1ef76a20e3a4728e6030058660c496cfd3636c0ef02a9c51cc4848f2a2,
  0x8e51cc0600b45efa0013ea0326b5f71c80840cce00390786f9f40001727201e1c8000010041bc7dc001d81bc378001cdbab35a6b40047435e6c0023e91727201e3ea000e14e41c80011cc27042452fa40039b3606c00039b,
  0x1001f041bf03ded241d3b58047f5be0524b637c400008e91ccfbbbc0c0715be0e51cc4794eb7c0001e83cb61804001d23b0692d24000800f8d2df8000756ec1a5b4b000bd99b0620e0811f78008e91cc19a29076fb800474,
  0x8e67a4011c765013937b7c0003f0f7872692002394730166c02b8586c06c0004728e602dda9b00aa159b01b00011d203bbc38a3947311e53a6c00000b8e51d63a473018fa00981a7d271c5c8027d46bcd80047dc0f99cbef,
  0x7afc0003e08e91c80600b7de19831a5b1bedfd239bd0040641db847de000403e00171ca3ac778e91ccd84326921edbe0720e8fa101bea0ee7012403b026d89f78008defaa183ea000e6e3742f7d4002384317d00023a472,
  0xc691c400008e91ca3980c016f25a487b6c0df9b137c09c1d4e3802172824021b4000e90da0b9000f823a4721007c9f79cc0660082103e3f02e5f840480a7a5cf8800006c029c050011ca3980c01637db0085808000169cb,
  0xc71d8884c7de000728e623ca74da0008e8f6def0803690b9e4be08f62000047085af80004748e51cc0600b76a6c2028660c418db03633f42042abbc38a3988f1215446d0003e00171ca3a80c100054090183686c202866,
  0x7f600237bfa7f6fe80038a8dcfe9fd0008e8f6c05c728eb1cdf7a2f67e72c0985d8080fa030337dc0ec0b38436600a0a0007486ccd98008e105a030008df0520ac04000e29d833f67e00239c74288f6e3900c0160f0df004,
  0x80c0cdf703b08a058d980700ce10e105d0f29e5c90008e0f71c98008e8f6dcab96730024401f927816d0805a82e02e39475624eeded38b8f66d20a3fa062e31fdb8f7fae45c9000726e41ff3917ff001c9401722002383fc,
  0x6c037c2b9440020150720e000e510720e0011d23947301203005880724ed4d84050a8d81b18810aa7e5de1c51cc47890aa2724000048808e8f6dcab960171ca3ac733404f1cc4173f216d08392726f75f7a2f39604e0203e,
  0x882cb8003ab8dd1019700079202e394758ee0319706710883dd68614b67ac3b05c3d883c0000b8e51d63b80c36e05dbfb6400e019f48b965e075d680072883d078008de68dd69a3000eacdb9b70011d23947301802e02854,
  0x8dce6cf51ea00002e394758ee030dbc4302e060d03937baf263a20f0f0830f60671092002e1eb0e6dfdb2042066cb9d69f000c6e9c1bb108aec8e58420011c1d9bb20011bdd8bb2762001d81ba3740023844275a00237b2e,
  0x41c001cdc6e8b0838003a78e91ca399a0016e4c2131b41d0142ab60084001eebe137a838001a072602e394758ef1d23980c41cf74a21bd002014db9a3032109b00614b6194f53af41e7301980707cfc0210008e0eb907800,
  0x776f6a39b8b74ee48211b075b01e0447b0b4004da1447f40c5c63fb71eff5c8b9200002e394758e91cc0631b7c26f4e039707d16cea22b00a049bf06c0d03f0f820e010cb8d73ad000e6cd71ae0011c22d32e0011bd07459,
  0x74d89b08157b8000360683de7c02e004700ecc0000b8e51d63bc7301832203c088f616c2d23b474054090520b905cf79f10ecdf8009a9828059cbbee4560f9d7000728e90d49a90011b9d81f13e20000480b8e51d63a312,
  0x6c0a6036aa03ee33867000692ce99e8397f8001c2b3d67a001c2bab674ce80039775d1ca3980c016ecdb03e90dc16dbe2032781c9f480072f1d1edbae0171ca3ac73018d803706d7b87311680203005d049ac00cfa40003b,
  0x354011503b36c01b836a0940e7083a05a4061fdbe04e07671d168070306ac670007286acd58004e69c01f37c0011d2394737f87dc3406d6c0a80003943546a8003ae8e91ca3980b7d2ff0340696c0339be07319c00239473,
  0x760f4199cb07cc4800385714ce150000724025d700b8e51d63a312776f6a39b8b018e5dfd031718fedc7bfd7223947211e19cdf8e186c0d0fa81f0fc3e0fa115c9d864048d38ce000e5e3a3db75c02e394758ef1cc060ce,
  0x3861b0343ea07c3f0f83e845601a1901234e3380000100a6a90d800724025d74748e602ded8ce288a81893381021b0343493de7c09e05c00905c2da1b3e9050670008dc7d0fa00075686d0d8008e51cdb026a0dcce000474,
  0x436f249e00b69a1e52d9f06fe0100309a350058091ac7d2001ca3a43506a00000b8e51d63bc7301814c2a3600aa15d1d3bb000e4a3947301202dd70ce0aa159b00ce000e4804bae0171ca3ac778e91cc060ce436c99bf02e,
  0xba1c537b92000681c9bdd7931d2398610ca7d1f79cb07c0cd370457240023780f01e0023a4728e6024d000c0171d63bb9219ce4dddbc97ba510dea1b27905df4b600ca7d1f7a2f39604e0203e7dd0180b1a919c0023b80c,
  0x66a1a99a8003286540b19500003e388550ae8e9fe000340e4e3a4728e6031ee944436e49f499432a059f700070ae50ca995000e6dc2b94328650003c9278681c9bdd8e86f5894728e602dc937f4ce16cfa3ef00c9e0e1339,
  0x356420b096950645c8b2ef210001732e72c8588842b921000007c71026054daa54304999310db7fc001d5bb036a6d40000f8e2fb82a00b0a60306fc738e85110d9957f91c933851474dfcd4812048088d62457de01831a78,
  0x2ae0023882204c6a41300019c03e38c748e51cc0480c016fb9da8530a85ddbf8df6c6510deb12436ff133bbc0a24ace2a3a1ca474ca8e466a0580b89a48a010be86937c12d3c3390d4968be25917a2f0abbfe70800803b2f,
  0x2d2a0dbfab90ac1a1229f0044020d42b90011d23947338e1391126a57200003007412a0c001a7358058b48000d41accac7201802c0a8123506a40b2400e455c021c240e8242b0026fe588004748e51cc0600b64c70d1583e,
  0x1e03005ab948a81597bfe0d2009033ff72e37dc00560da010f9ab90011b8f99f30011cd8926a7fe001c53b040c818000550d07bdff0008e91ca3980c01671dbf84e4441583726a3de1a19780001f1c63900c0161ac35162,
  0x3f4cbc000268e265407c748e51cd5cb2f6f6cf5ff1ef0ac14933ab90001fc2e2a067a0e59e800756dedbd8008e8f6e3900c0161a034bff72e8b41d83938ecbc3f85c67acbc002054060083bb840260552432f00009a3a3db,
  0x642000134747b71c63947301802d5c8816f81a5ffb9745a0e41d1c780080c3b85a4f299ce405600c7c55c8007b60ecca80c0d4cf541b652d2056000001031d1ed80c016dec1db2f4061ad9ebff48ee5c39b7c6f80003785a,
  0x3d07a00046f7ff1adff8007611ba353ff000e290420800101e0405a0ec8e90305c6f800007c718e91c8063db32aae603c080b61691d23b0b8148091ef3e26a0d4876010059908703841f1ffa8338e7301cab9000e51cdb21,
  0xb83586a48ca0d979e867900401c153566d4094476ee1460b00070adddbb8008e111a0a8008df00622c01000ec2374448020000621b016df03406940c7d9043ff0b800c038df36a7a02b4018daffc004708d9004003b0,
  0xb8148f79080000240600b8e71ca3a0ce8e203c842b9436c98171442ae0901122d074501ffc1680f0223d85a0b709d1d23b48c5ec0918e4983380039701203005a2d84c502138004ca98c6dc2600105a0b00082cff903416,
  0x68000608800714d01a000019c024064078111ec2d001006c98842744d8d741db8d01f1dced97b3a065d26031788be1e047c76eed47e413820002384125f000237c108229300038573665ccb80070abe0e8000714740bd800,
  0x850111bf0550d83f0f839f00c7e0e99d0000e51cd9d33a60000600b4028ae14000074114e4c120011dc079970387c80599a018e363f37e3a0d8d158550d81b81a8fc506e7ced1f83a0001cd9da3b4001c299a334001cbb26,
  0x210c580c017852668cbb170aa1b0429f04680180f1bc3a0001c2b1762e000674118ee0240600b002015029d60fef7919be00ad0b8ca1a80390a400385756c598b0008ee03e080ce01203005a74700014cd1973e4070e8412]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x10406700901802d97c29406cf06f86b0d400ce69ca0780f535c2a0010400480c01603e3b9d065e80d9e00363e8d214c956c6881189d0000158398fc852000059080fec58fd0170e68cd1a0008ee03e080ce01202e089d0,
  0xc6c98898d402e1a168007486c8d900019c0240642b44d1c4d71f23f0700e9837824e1116019858000d799735c054d700071af09e1c2b0760f59d1e806f0ac001db7089317c19434e056158003a03380480c855045aec2a,
  0x85e0600930936b0a1d8845088ec8f41e8000ead84b090006e9879ab762e55d93963c304a17800756ec0f09e1000e15d59fc3f8002151083f4742080ce01203005b7d822004019f6678154363fe751024f839f8261ae16008,
  0x1ec7c0600b92ad8d10231854000f430901802c6fc4f0a90400047089cc240046f3d1134f40007151ba261e80003380480c8207421510885acbe14a036787f11a00300e7a002b0e6b4e5d501d000033804b263ec15640398,
  0x16c7dbf9ca39a0f0e79ab00c6ac0025b013040671cd394c580600b85aec4d581876491c2a1ef7686ac0037d61e6ae17bb291c15cf7bb4356000e69e10750bc001b5374062168004b602e3bc2a0cc42119b1602ec5800477,
  0x180421c8620010e1fc2108700032605ac3dc6c3037a7241b044696d38350710fc7e87e26c0a2d38003ab69cd380038d08c7261800039c5101b30f000e29d81ce39c0001697b3a211816800714744e88004b6026080ce,
  0x69d0c59300c016e34de9c906a110e9b7b498061c1b030cf1c5b1a7435ccbcf92f83f1100fd17c826e81da9770af105dbba28620009011f236a6e208008e046c8d8008e047c8f8008e0480900000bc144f7440000e5181b03,
  0x394dfe0f03c39e01a0f8543e30842e42085b1dd1981602e6b6150008e10821000063e03005b63854130dbb6402f07c0046f83d07e0f0007611ba0f41e000024e825b8206ac008038625ece80002f6c3cbd8004b6026080ce,
  0xfc7b02d06f93710800009030c986700c60474a388197ca6bc5cbe2710071f1b9c6bf26e203e40011c1f23e30011bdf13e37c4001cdc6e7c4f8800394736748e9000728c0981000013040e80640c63380600b0020158f9cd,
  0x64c190318ce01802c2a3e445803e3b99704007119a420b81683b2779420d816be400015004c102f6e34e4beb37a0d6180640c63380581802ef91c180805a0da21477466170f62770b4f900032619c024062266be8b80d381,
  0x2d45ad423a2000b9886a8650e36573000881100004400b510000326012031c017b71a724221bd8603380580f8ee65de2020038ef9e02334824008105a508a053615c2c859834a943e635e21000013040bdb8d392110de835,
  0x6b10c0020a00ac98bda6c71b108001d02fa190318ce01203005c10854c98bdb8d8606f4e4835088f91b1b80884899aea2c8e20640c1af7067c80402d06c8b80d38188126cbe0710de7b1da9770af105dbba27407e17310a,
  0x6805ec00c440008210400088901e040764108182ea080001a034a08888000e80ce0126800600b72618c3217d74414c3097e7ba7a4410693d6174f64178845fd3281802e8f00cc4371afc0bdc0400b0185cba20006f4e4a6d,
  0x6a6000e51d672e758003a23a08200280119d045a99d66a60023f38d744741040018f61a0028ce01203005c11888d4dbea0570003e3b85c464d4c003a219d044e800901802c008058f678d888690dacf01d2830eed4da9800,
  0x7010a82a0598f71142b446000e340600b91cd810d80f88a001a98033a0e623d8648547a830c2a00086c4d1a8038e880046f497195258003a03380480c016e890400100b1ec34069678c7da986f3d2158eb38d91cd810d80f,
  0xedf8cb8680ec1ec2c8200391ed210640c27a8db8006a600d8f9d04963380480c744e55cb4468eedf4dbb5a89911633c2a39801cdb8000ae16222c450011c23344c000024063a272ae5a38b8d6a600d8f80b7588800382c,
  0x3ce79c003530067406700985b11e1540182a7c4f6077854000f342a00079a179e6000ec0f31e6000c7c07c776fcc40cb8680ec1ec038200391ed210640c27a9d100071ad4c01b1f3a03380480c0166dd9330e700c4407c77,
  0xb27d8db8000a615a3dc240006dc02b8d6a600d8f9d019c02405c1d744df61500701079dbf82e0781ce111e493708e0d4258366620e0008e10720d8008df06a0dc1a0011c2124230011be11423844001c2c6e845088003b0,
  0x6dda980319c758029ca013071c5b8c71d1ece806840d085cbb1f01802ceb9e685504a0f00f45b0800c1bc378001ca1d73ae001cbb1f01802e123638201482c9f6838001a980363e0240600b36e0159341c848d8c2a052,
  0x6a6000173db71a740001b701202cca99a8e26f0000ce012e2c059d06a600d8f9b7394759c6005838e3a3d86840ced0de007854ec5d91e13ba79c221b7000e91d81dd3ba000db1b137608a150007606ecdd800748ec0d89b1,
  0x48cea1da0177646ccc6b864027760e00019c024063f96b6149aebf800002e153b1018e363f1e7620dfdd94717eee25da1ef3d926c3b06140cfdc000530ac16203b7c474421fb8008e0fe1fb0008ded4dfbb53000e16373f6,
  0x632c64001bc004c7c03b2636e0240600b1027ecfb4450e8d8e411d0000c98db8ce01203005c2a7626f23b99e3a0d4da83f67ee89a3881a7f107198445378000fd9f60c3114001b719c0240600b102d742c885108d349e1ef,
  0x8ee65c1001c850fddbf38d7b675c1ac1c0006dc67009102fdda6b8262cd301cb407ee001d5b4c6980018f80c0161ec42b496c7091fb800378008db8ce3a0df407c7732ec5c103190f6864fd0723a0001d5bb043286400385,
  0x8ee65c0e3260130a0db9953a03380600b6fcc5dc68447b6f101abbe78040081101512a054547a45a0600c8b96623643038362e000de0ce01201c011e683c7420e42d6fb0802885a8427b0e800037800803b2636e3380480f,
  0x36e339a6b197044201ca748400000600b0f6215a4b6376aed82b3b78f90780031701f1dccb81c64c026141b732a6f06700c7b6f101abbe78040081101512a054541c00c365c01d28fa2141fbdf7be000e99d80710700000f,
  0x36e0240600b103100fb445356d8df23df000c5ce81bc64c6dc67009018205ae85910a210e134d00c4207e1ef3f2e7e09c090d70b0420003a0c98db80901603e3b99732a0818bbdf71a5ec18c7e440f11e008183d0818b800,
  0x1802dc6c7e2f6df81322c84e0edab3df6c6d74411bc000210e817f4107d8843df000741931b719c0240600b63ef7dbe80f8ee65cca820038fde1437e71a111edb4445a785a60360d2065c2344000e51a2344000c7ce8326,
  0x120306735d37889a388846fc6dded9d03930c01a8444580600cb5f6621f4442757be000de0ce0120318bb2644d1c44237e3a06de201fb3ed11437874863040f69c90d211198a2c032d100008462ed10e81bc64c6dc67009,
  0x3d2994349a303110d07b5f8fcfc0238353986f8031d00004f22006f3f27a4349bc00033804b8b018c98e8317688d75efb8c108821f205371c2100034464cc5c0480c19cd74de2268e2211bf1d0862420fb084000d1193317,
  0x8fcfc2472202fc0d532b61030c5c00009340e4dee97d0c818cdb8ce01802dbe9d062f09932b331700592c9d00006dc9e34d19c0240581802eccc031c20e07a434c434772398b80075e024d03937ba5f4320ce01802c3097e,
  0x7c80023b9b7012654673db788ef9e010020440540bdf0011c201b440006dc0480b3366600bb170006dc67009340e4c318642ff2082a17d69af74de1d001f1dccab177b6f11df3c020040880a813a0000db80932a03005b8d,
  0x53b01c293e40011dcdb80932b0b9a23da3a0e2c0600b69a4f03b9f47c91e9fd031718fedc7bfd722394730e753a1a4f4870506825d600853a0023b80f01202defb8d8fcf79f82207c00d603b610b80619f99806c0f0031d1,
  0xfef90001d036e0240580f8eea7440c4083d01d190690e67a54e8008eec5c079d001202df22048061dc3b41e53a7c43fa9d0011dc0785280e8c82b41e000019022830ec1c0f4852464fde0180080e7dc36bf70007403e069,
  0xd26f09e1f480e0182e1c20e10823c19902c0680eb826b8104263434590a1c68454dcd35a1800728e6da1b43000e15d5999332000db80932a0600ba4833806a1000070a670ce00036e024cac7162e74005a048061dcf89f4,
  0x51228e10800560a49498ab156000780ef21442d584200003947211f530f90001b701202cffb7f0ff1e9a133f06cd700038a684d08001d036e024059958e2d0c2905980e8c82b343000c5cdb80932aa74e80ce018f903e07d,
  0x58232c50ac2120000671e1108a606593026eb394e1885a2240940d32daa4d5f90d1200016029221a4a00047d07050c18bc036ef6de2bc68f40b0670091de4a07836d840f3de73cd5f441c5590d8422b1432871b22ac00297,
  0x52434c8780021a44d440d950ea28880d35204a00000902c6ddc148e7b60d99f83828612418bc078af19f202c12042885a8c14cdb49d937542240000ce3c2cfca18097c80c63d48e36ef6c423cf79cf357d1071203b09129f,
  0x1a641c8711052cbe9e6bce79e29d43a8b070a2c001e152634d49800072110eaa86000025f248e36ef6c1b33f8f40581ba830583380600b7041241c47d3c28b0558904564a087a8c1b2a1c8729252634c480003c243c88290,
  0x36ea19ed83619c78418bc078af1a3d00902c0dc0d00605843485bcf79cf357d10784234d4804662850c55b6d2764dd508ab0006dded82c19c02545a9252841c872fa514f3453bce79e29c000ce3c31e8dbbdb058024b8a93,
  0x92061160900006dded82c19c024063846840660e22c82429c000523a101c2b05991c6dded82c6781dc34bb5686a7467009018a0c3f0701c206dc22f606c0dd9fa774f20c5f23b7780f15e309050c29cb796c1568b048000,
  0x45c1bc5593f28cdfc4800036a29c0480c0170985e8bc4cc5192a25802c518001b54cc9886da66000e6da40ab0006dc67009018f6d1302c14e000291d080ecf03b8690ac1654e9b719c0240648e7b60b1ae09014e0dcec383,
  0x846011fb9460011f80480b6fe210db80c8340ee0d8ab008fdc2e3896a071c1cb3f3a20f0a30007566e455800686a74e81b719c0240600b0a4166038560d2cf03b89063c29e3f3604ce0981622c076e11a10150265001d35f,
  0xbe7b0f88062900f19cb970708b00bb820f87a541870520000db8ce0120300582c8448b21181804d01cdc8684ccd80b4bf700ca2c004708ac9980046f373154dc8007291ba2a1b90011f84200901802dbf9463980b211311,
  0x4f2cfc1d29f0007201e03937ca40000906870960e99e3a051a2bc7e71aa7545a9080ea7c34267516000db8ce01203203aa07ee6e5cb8064cc8b0b481853e0004834384b074cf1d028d15e3f38d53aa2c199b719c0240605c,
  0x686242129467b60b21142380e1a59e1e90ee1bc38413412010e91d44980d57c35f35a06048000120d0e12c1d33c740db8098ae5194583b53f08a11c073721a59e2663d2e10380155065a4a300071acf4f60770ec7c403290,
  0x52a2c0e80007be29c6700921a42d409d0000681c980c01637dee853340000dbbdb0582400480c700210020ce01651a2035d4d8f7c348df4121b4d680001802e03bf73ee1a46f86a684cfc1b146000210db8ce012030e829d,
  0x2e0698841a4f1d790bb2a82e0000d31083480480c016bc5790de29c9785d9131d6da85d8001a434d793735e6bc4a713915c44db52b11e62ec000b8176559658b8000ec1a8a8b0006dded82c7be024060ce45874149294,
  0x582851f86f2f89085c2e66d23ac7612d54c284002e66d22e05c00025c4b54e0b8000f01e2bc606c6dc420044007e4350354f3105459ff17041c508a21763cd5a2b12603d14daaf19e2840013b272a70798001d8489590bb,
  0x34d941b279861104223b745805d8a1d01a42845c0ac1528fc851101763cc969305323bc7a2c3142001b52b35684f4a7137144dc8968002d4584b5a841700000481736ef6c1b084008800fc86a06a9e620a8b0171c524813,
  0x25c0023843b25a0000600b76a14ce2b6305899dde10a0011bc54c3a152001d246e8722a4000901086dc6700901802ded82c700010d68630c85f5a69a07be728e4b5d14e0d6201bc0b11c4fca0076af20bbb630d21a924813,
  0x71a2100600b2144f22845f6f04b62892e73b0fa29c3f206184bf1e94bc1a45e1f941497dc480402c05d2d47807e678df3502060023f38d36e0240600b91cd8db019505840c7fa7a206002378ff1fe0023790320600228c52,
  0x2a40c0003f08e0cdaf83b02ae10970002062848e890012681f806336ed343238d108338060530c26f0fa1e90d27e5050d10ba01073b5d0586f81e0474f240c002a254634468800120024d00a17e02a4319b769a7a184c7e,
  0x18011c002c72ea809c87c0fa1a42ea1067e018261c7276001504407e0811a12140761c019a6907e4e4000a18fce344808436e3380480c01618c321a069afc081c8e6c6d81bf99505803d33c404741a4971be0080199a169,
  0x7aaf4dea25e0011bde89e80011bde81d00004ec818a18fce34480ce012e2c0600b0d301e2005d2ace5dfd031718d75fd80f8ef1f1a22207b4f11e03b776ae3dfeb9135a0019f83c07a744ab0002062863f0901086dc67009,
  0x48a28400090120000480a171b1f88193b35a811048770ec1c0f4a5e7e0559a106a07a0ee03c404be0b19c833120000db8ce01203005a2d6ba060134776c28801aa5f000740f40ce01203005b9706237c2b3f70b0d763bc7c,
  0x12030059ad030099104776be1802da09412001d2218412001d5b2a35a0023f08436e33804b7b3980cc0c03f4ea6f8020064225a4380754192383613b0002106703d076d2c1983f6729d40207142240c001b701203007826,
  0x1802e201081420b1c03634e80112d83b6845582e8a100024084440142fc23f38d1086dc0480c01640c9d845412011482204311dc0c2451420022047e71a3380480b4408be3b8136bee1030218000240844408fce34db8ce,
  0xe07ccee0001422408182c3f4fc0420ce80ecf1978703fa9a40203f3b27701d9d90002100480c016e01b18044b6fdc9d8003f51f9c69b7540ddd2d8623f240d339030006e63f0840121562bbe94cc40c0047e12021067009,
  0x54c258a800019e4e16836e2a05d5b615000048c912a619e4e16836e2a05d5b61d90004807229c536a684c89900013424b4b206000481b78fc2848182c2767652da093f8284000660ce150fc9dc3de1ad048002787d0f4806,
  0x327f51913c7041c5da97749240ce8b6508c0fdb0a293a66004cbb7268d2c990cc19e4e16636e1de58cbb17550ab10690ef0004c87612254c4c80029c5344c8990003f41c4fe3b73b25407a134598a7067934000541572aa,
  0x1203050bdb7be0b077c40210d74508001426dded82c392240420ce3f43be03b3c65e1c0fea690080fce90ef000240fd0a17be29e389b77b67241a82c19c7284200901802d2d8622f87f10493b700d75238041021bc0c017,
  0x32a6a0b48122c6000db809018d2617382134058a80004b70409a000142e5e3d0901086dc6700901802e201084e8e01b19a00720e8020ef4bcd247e1c20ea3bc00009018339aec7762e6dd361d80dc1b5418ef000240db8ce,
  0x6fec463b99e7ec011a83f77f02840008436e0240600b1202863d3971de7e89a4072c6cf1ed8703fa010ea3118fa0d4031d8120001ef0ef142e5e3d0902767e8421b701203005c07678f80381fd008c463e8062a01642b48e,
  0x124d1cbc7a36e0300593b210d8d2f3491f87083a93b0000249a3978f47e89d9fd0fc1c10193b0000249a3978f4240421b719c03005bdb14201c0141c8f675a090046990a5978df4064203f1fd1de001a988401203005b17,
  0x80ea80161348fcc7ce900263810d978704d24d0000ef5400b20389036e3380480c016284011ca680c39c688185203db0134000240420ce01203005c7a72e4d077bde276011c03118fa4200140761cf80a805983c3bc000ef,
  0x784ec000ef1206dc6700901802c9a1087006b50882c462060133db8fc8823b93b00e008b49cd6800641e8810bcd889a000012031c002c36ef6e3f0ce016dfce38730ea131bea693ba11daf85b418c709d8001de240671fa,
  0x1202c0636336e3398b8a18eef6cdf1cc6ba0f01d85e0e6ce53805e0004209a0840083bc481b719c0240600b0588c5ed9be8fc0f0281cd672cfc010330bac5dbf83b4d51dc40a45030d7c2d8868107c02b086000734e51cf,
  0x240db8ce0120300585e4b66ac013173f8dfe3bb9e2111f9dc3db7b20b028b5d0bc000778901083389a0042760082f1fc7ee17800134108010778ce2762400131773d1dcdb8090184204305e8fcd75dc3db0a2f642f000,
  0x93a6c9c318d1de0002f06336ed34be86462f1dc420ce012030058a17b6e363f37f39871c298612fd0681cc1d27906c2d0ab4ca010bf9be520d74283394dc3bc0019e8ee0b1a9b507ecfe0508000bc6dc3d886000d343d87b,
  0xeee7096b8682ed85f643d752741dabe47db0fcf43b77a4ea9b51630003bc9a4071086dc0480c016fdc2b0043650f1c0311610804968a92a0000163975404d00005e1086dc0480c01618c320ef3fe7e429b870da7d100004,
  0x2eacfd24b7825a1c01b01347e9a80b3e4367019cec3c87b062301d076b0fe0cc613d0eddb53d214e001d23b042a5d40015001202dbfc7e62f1dc53c718f43bd5020106a2a6024070bc1a0db80c6642acd9308030635c4406,
  0x29c4800219c01cf31b707a0d9ed8ef000218421b701203005b171de29c50bdb71b1f8e61c70760e53505d67e1314831100829c000ef62f1dc2f08436e02405c070d01a4a837f8f51f900aa014f01054c712c6010fb86a,
  0x1f24f4002ef5da5bcbf0002d85b97697d000eacdc17c0003bc53890004c7c0388636e02405b606c5092171952d2054bb8001de29c4800710c6dc0481804c5a5b10192c6000538900051ec2f06919c01cf30864d47281e950,
  0x2c68b41c83a281071ef3e02ef1c4079952d26aa16815024011b2c28352a40be0161428a8fb93f0d42212ca036b27c45e8bc31ced44b8e51c83a14c097000edcbe97e2324557836e1765bc7e93d12edac4b8006d44f5592dc,
  0x168c58fa2d03001cb48193ac210021e43cc10077a2a3aef6c1aa2b03a05cce0a13ef1ec2f0696ca2203508626c4cc9d2af178000b996e2cca205d80014e2400147b0bc1a4778ce00e7998f8861086dc0480c016541cb831,
  0x6a8b4f21d54560600b8402865a40cb654540700e9ba6fa670509f77c81a84420366e7c437bb576e2ec5e36c3103f49bace56c3d8b7ab50620005e929248a607e80055ea907a0bd00025dc68ce14e240011ca36ea180480c,
  0xc0d5f29da108001c2bb081c178000096e80c40000919c6dc420900bc29c038023cc0c4318649047d0d005327707c020090003bc53890004338039e663e2182f08436e0240600b8f61a44ba3171af6ce51d63ae0c543004,
  0x784f0dcab9672e03204b8f73302a3dc0880f1f1c839a81616c18c0c81a17a0788445e0040d086120018022103e2e003f831000664ce0171200000599833605c430008ef1e805a2072ec41bf1970ec1e5f101c1f87c2143e3,
  0x4da4202e4120ec818f8a2d0020604324a00c068480a10005782b0584d825c0038b7191ea3bc71016e35103c477cf01e083176a179dbc8e8f81541880076a159dbc7c0bc001c6c718ef1e805a20788ef9e038b718f0480900,
  0xa010433d83847dd03a830b475cf603506e1fd398ce0000c5cbc7a8ef1c405c761421b4370a733465c0101c410cf21442910811822275178001cb80110cf60012833e7070020353a829c004710171d80640880e1682da6c,
  0x6a884e0041178000eb28a3ae364778008f71c405c763ac0306f8050082400d0e119c7c0348bc000404813970631de3880b8eca25c5b8c7831e84b8bc8f61b4370ce33465d4181603875cf342806a884e004112e000eb397,
  0x11e805b7f0040306fc711de005ec3978eca241aa8a8380186c8908fa7480d03f1c2d60f80a70f84540000b32e8200b3492108cc7780012e02c060df202409cb8318ef1c63b2892bce2dc63c18f42f0cb8160390a077c2f,
  0x78040816472502a244f0970011de3c80b8f40c44b8a7780f10e02210700c4003bd77e29c00031716e31cbc7a8ef1c405c7601840880bc151225c6fb7f2bc2f0508026783bc009153aa751158380080712d0703e029c34897,
  0x204a05cab9612e0309d89e62c18c32115848185cc11900c021d609e000e51cda0b232001c6c710168801647991c2f1198760b2170f611500002c063631780023b80b8ecd023db980aa17828a3213c0023bc7e8f46f5e23be,
  0xba1053b89e000fc1c6c770168801a8860580302f39881101c2d9330ecd840c22d076d082e9f12ac0189d0006927bcee05d266000bd99a0044900038d8e202d1002c8f32385e08522a8cc841150004063bc710171d880031,
  0xa44e80039881101c2d85a6ba170f895600c278004710171dc1889e14ef01e21bd71b1f9100310000c63bc798e202e3b39520440080a8112ee35cb22013c4549200110c009f803527419430a5b0a67a43187b104e098ca6e,
  0x8ec0c5ca80c71b1f9cb1154404e9beb5a277090398087303f08cc7b0c84540047e8e2e3405a20058455cab968f31d81880c248004430027e00d49d0650c296c299e90c61ec413826329b82e8414ee4e80009e0ac16203b5d,
  0x13e001dac7a06122a3f1bd8e4404ad95a76ea048d91f24027c502bd13e0023f47a37a0b2390660c6f253a1fc0a25000013a0dc1b4e49bd06a728012833d274c3983f4d24fc0000b10c6680093d000e29ca33e2740023880b,
  0x3fc03a129f4878660cf819052068aa91b000e297f0a000122a38b1f3fc03a3d0308fc6f611201152110a01ff41accc2d4230b64b44fc253e90f0cc19f0320a40d15513e0023d0308fc6f4164720a827c53bc07891dc06b5d,
  0x6c20c02a0a00586609002300867dc00292860001a8a98e8f11df3c023edfccc19b8f405c13027061204c990103467d9602303a4818c05d47e188900003fe8342d05b25b0f0adb5f502408900000160385b11f00122a38b1f,
  0x4d924c2a80d24027c003ab65250c0048a8e2c7cff00e8f40c23f1bd8440b1008a98e47fd06b330b508c2d92d236150a1c7701ad748d8009151c58f9fe41a8045492d3fe16e3f47a37b08a1180e66646c2d0358e49b42a89f,
  0x883185dbbd287f065b50a000027c434778fc0323d1bd0591c91347133cd4005b5d700205ad8830e8cc1b29eb6f20101b1f767e1a8418008fd1e8de82c63e8063948a0611c4071fe13e2808d8660c6891e49fc28601028819,
  0x8f46f4162018e421a3ba2614050cdb22c0c61ec3e01b0889a8418360fecfc4180013e21a3bc7e0191e8de82c8e489a3880b4020d454c0403205c0c1b380c20c330850fe80d0d37825b05e0c07773b0f4e83b50a4d86301e8,
  0x63c4800031f0031e80197b4021123f1bd0591c8fe1088809d08d80063e0063d0032f6804224308e51f89d33c4108699786a4ea2800031f4031ca3f47a10600c0097b860110a013a6788210d32f0d49d44180013e03005c7e,
  0x140218ffa0d8eefd9fc85a0a4d744180013e03005c7e8f46f41620106ac7e390030030a8bdc3014046c32120334cc23b99e0261a03b2266a06bca044303415dadc32936fa1f51d20105d438b81140001ca3462800023880f,
  0x400280004728fd1e83e8698861f40031f0048063f47a37a0d6392093f44e99e0703fa9a4030433a627c0000e8e220d8f8024031fa3d1bd06b1c88405c0be1ed24a7788606c1b06970817c0047e8f46f5a982c8e427c06083,
  0xd2cf1a107706ccfc3f2833b0e0c248184581240047e8f46f41647244c03a3888363e009ae85f13e1ec3ea320be0023947e8f46f41635d44d1c5008350fa2803b8674081f40002c6bad7c0a812662e105c8360089dc3f87e,
  0x500680f23813e0003802c72e8c5931bd0961b50500437c0f0282790960001639737ac9918b1f91c9e13384b0b46f84fa054320100306383edfcc501009600237810020001d821d13e000248660a86f03e80037a0b01813a,
  0x6662800007063e12c5006d17850db180d0228ca3a95092e169a904b0000441402b4945400000e020628a18008f6465050081406809dc7437a46c5000071a6f81e1cb4f211c8d8004144640419613e67c1282403a8f850000,
  0x48050ad0001be55638c8a6fed8c01326676bf00215500037c181fe49253e4195592f1de430ba5fe00a18330434b68253a56c25540038090ae9a3b95500012c3800d0225405b4973fc03908a0a3bc1a43186d42892401029,
  0x29ef3031a488807ecf5a670021a41b1bc4de741da8413d0eddc13d27803b9e2bc65f4424832b42ee0000a0b60248e4ff23e49407ca79ac2bc008030ba2c6001d1ada2bc000aa955000554ad2490340780a23e04a55400471,
  0x249211f14f91218e490340011c01a0326ba0c80009f33e928129770000511c23a03858c0000e0208e8af0002aa0380848a028c78b18e81ee5ddaa15e0025540015501c0505b0124720418f48a4f000985afc4242e99db4f,
  0x2fc0023844a2c60023795e892578003858dd120af0004140140195740d108d01550000b1cb9bd2362800004b0e0280aa86d3d64650505a010578b1c712ee64e3b8326fc32c668d111aaac1a19f29ebed1ec890680023bc71,
  0x1802e3b8f149085c0c35d8e51d1f7a2d7b0a40788000da1c1051190107ac2d15e8e20d00600b0971dcb18326fc004658d11e4ab4bf29e2523c40123e366058788000e07ac2d29e1e3008949562744a4001a00a712cde91b,
  0x72c6d1cd3991120023b81c8f08f80c09f0001b43820a232020501eb0b4e563883401612caa8f112027cd8a172ac008658d1112e6a3b26c71ae589539955a14c94889000ec1959560001b4381eb0b40d025955414464040a0,
  0x5643cc001251e63c4000a925a0b00600b6c60d63a0706f0e744fc3c87b181ae9d076a144f423202500a2093087f185dbbd26d4344003958e20d00604b0e01b4f5919414168040a011227c1935d6fd1d202801196f6dc90d1,
  0x780400809025022240008991c0d00600b1be724dec711a20b1b1b8006b1d12481b0961c19785a3f67ac008cd0d2901b281606c6cd9fa7900418e20c300884c0f4b8276a4dddb8f154a3d07996c2dc5b54a8d1000acd5a0b1,
  0x1637c689bd71b1f88d9446fe010012fc1a20000600b1bf1d0163806c71f900a2606a03e3b9954640140185a1a23cdbf27700d0c01b1d11a2001d821f1e6001d821e1a20001a00c0162246fc8e37b1d0160d16bb1dde23be,
  0x7a698e894f00ccb44f800106c7c014403f22063880e4648063f47a37a0d4379fb0088003504b49204dc223f06c2f5458cf112a6c7604b000ab9578cf1120003804b068030448d10da7ac2d23a01f1dc4f9952aa12c0000c,
  0x26c6916a51cac49609b000dbc51ac81b2b1c4dab72d6a3d5892c136000b2166594dac4d8c7592db8518a300033065aae53648c658001e6cb4d380103e6b07980008e0d4229481e8000030041e6344000b602804a4083c,
  0x21226db43561dcdbcc58a31984945f89b00002527125000025268cc000025280a3000418849ec0a25d4688f4024d85a51d03d0f49dabb706c80c3180e1e6004f6a00196e08772b41d63dc97a9b19eabc9509b4dca649609b,
  0x26cf62030a85d45036363f2280147149253c0d0ba13e000f61d03d080c2a3b52ea038081439140505b31e0040493c09f72ef31c02711a23d1b095a044d3c5d06329e92028a676951d01b3b77a4899163c0072f15e32fa,
  0x756c30770003d880c299750166812089f63c2fd8fc95354d8ca20041402fc00002016c78bd80132a048b4806140d8e3f47244c2fc004770386504f8003d880c2a17513637d2089f00c345c002c74c6f63b81291c6287989b,
  0x54ca6c7609200033d578f21d84a445893254554ab0c1126000f63b576e0344da030a82fe3880b492904d00512ea3ad4d92919e22c492af254554790c12ac248000095a8558000095aa554000095ac4a8002995622e094800,
  0x3410c24a8023a20d82234b0c69240d0ee02eda23bc746ba14478c413a07a1e93b576ee05c1b6f27c5644913026ead1542ce22633d698c718abb5688aa12aac4490003d8ed5db80d13680c2a0bf8e202d249a00a25d449093,
  0x6d6f1c5f15615a00004adf15a00004ae313a0007808b532ac05c08b000110164742604dd540cf566ae0898d915aa515b17213aaa44a80015c2c858a921260000689b0167b1018544820485fc710582f100b802ea3447a361,
  0x78cda078892126254448ec53633c4590d2165c057a81662db8698a21a4381e3b725e6550458001d83c9e03c578d0c23a08b15a4f8ac9562aadb45f0c11805384a09c5debb1750aa21c2c16288b000274a715415aba87b106,
  0x4648041a8630c87e43484b11690435012400e0c0304b0000b23a1ec3a07a10185476a5d63b80d6ba26dc00510166805f8bc1a29064ac7191c804090024923d1b0b8303606a18044882745c08ee76ef481b017780d2de2863,
  0x21ca5c6907d000364bb28f1240023947a2d4584882820fa000030043b074cbdb3109010435b4b0900002f88363e00a2047e8f46f41647244c8041a87d70012c1820828c010258008fd1e8de82c7002063880e106c7c01440,
  0x320482434e3fb1903501749222dc11036ca746180434501f4658922d4584b5a8121a59d428d45284c89c2b55883c0240004031fa3d1bd06a74c1609251aa1c6a16751e248002018fd1e8de8353a60b18fc720fa24946a87,
  0x106c7c011af3e47e1f53e28f45ee3f1bd662180fdc417c6fa1cfba07cd0cce83b5742f9e1a1e876eda5e904b0011fa3d1bd0591c91300e8e220d8f8024020d42f8818808c825b2f3f41d0fc899278cf1da85476ee0123a41,
  0x35e12d040630c8d7dc1c4000d26d1986f484075c08711167b02f8480001218f8018f420c0117b4021123947e37a0b1162260331c4d79f23fc0601ab4e00c74dc19f809617c7e39f0960023f47a37a0b2390570b2d742f800,
  0x106c7c0147e8f46f41620106b1c824477788ef9e010212e40645302190654800012f70c022284150a081b1d100c35d81a94030591bd84800020d8f8028fd1e8de82c4020d6392268e2038240013fc5ee180444580640b818,
  0x4da17c0011537a0b23880b27412c2b0550902f1190520960008ac710171d8e513d004724de8350591e41880c27e1205e0ef002125a490846612c0047a8fd1c98f9bd0581200680c789228183be7804050b105204a2424000,
  0x81d88d874000465081f10e41c80004b0960008a9bd05812c3a0530a81205e04b00012c8ac710171d8e513d004724de8350591e418bc90be1205e2330cf1002e4436be7c5ff2490300180d1990e8000328614b67a434882,
  0xfc0501be0ba4b84180072ae59cc40709709611c2271a5123d80181016c3947182f0502d47e06202ce61c70761d0261cb67e1f42285d034d7d350180ec1e52307d000ec18687d000e34a205b0b51f80600b6bac448405c,
  0x48a24c0000c6bac981640781016c013f0124d7c0a8120302e5228040ec20c4900080f0202d8501e89a4030702322480039572ce34258318e203212b988f702203c178461682dc22288004394140fa0080309e26620c3b07d,
  0x8a011373390e8001c499e6a00180388338446dae87e1240023f04b0631c40587d36024e4737f0b21542b8920fa0004947b1240023f38d01815a1205881101c2905b6ba0b20889239871c1d84c396cfc2285d6be9a80c076,
  0x39a4ec3c40100c7b20ac2d88e1e0000022f6004f687b3f24cc2d893000f25c699e0ca1852d9eb712d40a2074002015bea0a0b4170f60740007adc499e6a0e34a241d3d51f80600b3da1ec2d09239871c3a41a09906ce58ab,
  0x320b1de1c52423995108a55816c3024354e3d8450006fa005af8f400c011082240f20003eb9572d1fa3880b792e603c0427247b43d9f90f296c2d9f06fe1c803078000e55cb3980faf263f38d0960c40587491cdfc49b7d,
  0x340611702d00014c2a0481781e0004718fc1f43c3b50a6152470bc0aa15c16079084200fcbbc38a478908e6544108000780fa15029c7e178c9a470570aa02dbfbb5062031be802002fc03da450301e4451fa3f21883c800,
  0xd21bcf482d0001b0341f00fa0002400c016054090181728b4223602f61b0340043e01e40004237a0b0240bc0ce02dbfc743940083c04b33cd41c4bc93920d41880c4da7e4f59400021bc0317b05a7b21804406c1c5c0a2d,
  0x108dec743947241a84b33cd401600c0161e1e4c5f05a1943085f3d40080193c6f4de00439d3640b40004237a0b03c4743947241a84b0631c4058486fe2f00106705a1e5afb8300c1f5b04303a20d91701a7021f8f788b,
  0x37b1d0e51c906a0b0258318e202c2437f1780099e079114d7c3b8883e09a40303f3a61e40032f0de1a4f488a0000b42113a37b1d0e51c906a0b018c7101802c2a856090dfc5e36000414a1833c3ec00424b2f3f49a438049,
  0xe2dc63970f0e382100001802c2599e0846f4e4c74058d40e502d274125f5b890f24fc368943a4c45c01b2086e2134b9c0e70a58449b0020b4003f72741b4de9c906b1d0040043a71141f8684d30a44a0000920b42113a,
  0x50e4342580058ca588688f0002345317311e234000095e823c002c65284344680011a23d67879000cbcb696c2dca542580017a124678490002254d8ec09200203b3c0861dc34b5f7080dc218003f41c0fba75008118ea043,
  0x7b0a191681902e06021b2f0de1dc34a3e7080d81ba2e8380694187e09212cea9d44560e09410f5183654390e526a5c218000030700332f50ce5e3d0466291f41c04b2604dc66b6a566618c39880f2234698ac11e5cc6caed,
  0x7a410ceb37d008014fbbd850c1f8440e145a790f088b02605c0c04606c1019786f3aa2ed2d06970801cebb371fa1249b13756c10c001742de5c54a04900002e3882d8f4d80212327c87da474076fe0306fb9706200800b3c,
  0xee160004707e812c0046f092fcc248007611b9f9049000f7a473e081101c3b10808c0001684272e0c63880c36010c2b05880ed7429043000740f402d0851c4d83b572f1e81880c01637dbf8520b301d1948e3ecd81f23b7,
  0x11e00016b978f403005bd88390481ba2d708064468000ee820348013d27703807f5067c4458000860b4213978f501c50b89210679a82087b60043c80088101c4533c0b20002182d0840c4010073cd0b5fa8490967bd019f1,
  0x6fe11847c747b6eb63d8020f21180002d8f402dbf8580861082c8316fa0306f87967823c4780005b1e805b7f0b010c21059062df4060df72f1c445b493de3f03506b73ea0c4680135c7c80b1f86c8700e983906e8b5c2019,
  0x128002389e93e6e7c040043766b80d9f27087e0251d311e0002304305a109cbc7a0631c40600b0b0165beb5d0f2cf04586d0dc3f141b9f11a004d71f23f0700e9c1206e8b5c201911a00021c2e05a10a3d3a78e2030058df,
  0x8e202c6719a104001fbc9b0082540008d05b1e805b97018c44230430851c49e99e84a23e044077121682db504da732090940011ea3886d0dc23c01bd8844d42118940100120e1bb88b04a23bfe3c50560088f000fdc30b7a,
  0x6fd1ec00c7a0171e6018900f8069c12480720611688d0001182182d084e5e3d0318e20300588d622251bec7b0e70a60e895712208cf3507b673002c1a0746ee0d9d7034020be082000250168428f6118368316fa20846843,
  0xb403018b976ba4203b47171adfa3d8010b816cf8b8908d1e80585800c234cf35053e521168330780640b83842ee080d07c66c7a43a846000209ef04385cf801684280f0202d00c062e5dae85c0b67c4030582101da38b8d,
  0x74f1c4063db380eb62dc7b81101c010010b41e5040fc48a8380cb2e35e1600004385c0b4213978f40c63880c104e35ef3e08f702203b890b4d74840766fc0042313d33cd40e61c7072118000827bc10e173e005a10a03c08,
  0x21091499c13032004d79c35f09300b8000b0f7821c2e7c00b42140781016e3d80208d1d239c710ec820008800e47700305d02e0e94827902e000234711011d016b978f403005a2d06605c1c38202e000234740860b421031,
  0x8c000d4b1404810c000892464b14c831000e5c0b80c016898640550ad0786f82d00003005c7105b1e9cb8468e71d00bb116207300283938e05c000468e91cc21c2e05a10818c71018161ef3e08f7022038020b416c0b8fc,
  0x3a07a1da8170183a07dbb77a411a3096e8c0e742c2550f26396736c1301180001701895471a544ae30c3c80030260cbe8580003ec74017018da8910f725e2614e04631c60d2a846000db167ad12cc31975ad223442448abb,
  0x721586f8176c80587d8464560907b8796d4b382c07c1c6959298c308c0012a2571861f00018630e621320790003ec741d03d0f480980c016118a61873101e6132611f432568846000530c39884c81e40001602ade029056]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x2c1184d0430003ec741d03d0f49dabb702e0310d99502a5a41300b8f4e5d168561be334230796da430ba16f2e2b24938960f8b38c3846000025ba87c0000300598f3130983c8001d0740f43d276aedc0a80b0191e9cba2d,
  0xaa7d80bc1e4360b5c6c7a6c00980133c086cbcfd0703fa9180202435010c000026781580580c1be1482a9f602f0790d82d71b1e9b002672e8b41d83a072655338690eee100981545c5a5af83c00ca0c3787e4de32c18843,
  0x6b21182c1231daabc21800532a6093058000cbc121d03d0ed40b80c1d03e87dbb77a41183cb6a59c160c7a5508c000740170183dc978980f2638c1a550f200167ad13121e40014c30e62131ad131e118000560160306f852,
  0x8f4e5c16b8d08701c290511788e82f00f8ee29de02207880b40002d71ae5e3d01701802c2a8561bed802941e3ec99d0d99504c8b41c83a07610dbe9aa36a010099f72f81f84402403c80d3c1a98508a99786f0d2e1003969,
  0x46f49cb3c00816c4182d00005c0600b2688991683b4d41a4359fa67e80c378700789a42f000714d042c00002e030058550ac121b023163c2f20f0460000b40b80c8f701c640020a4145c6a3a8891dcca84300005c0600b,
  0x81202c6fb607fc1f43406b768170030fc82610d0dc2b00479a16bb27621e400017018e5d1347a016654409696fa0540c0027088b41d84300005c0600b05a10c2a85608c120079200b086cca8260bc148288bc48ed0016069,
  0x744909a487e0001f0eb8350fc001c2b945ee1f00039705b0240b80c63c8983c86d0dca0c3e21b6fcff8344291f8df5aec130041721587900005c0639744cc7a3d00b32a5a421815030d891683b0f80000b80c72e8998f47a,
  0x2f61f00002d02e03005c7a72e1e63b89f328654d44283e40143f06d0dca0c222206fc0d4341da1f87e1cf87900005c0600b71a1103e22d06a061818440011dc0b99513e030d400572f0a23c82d01637c7780200e1f9c6884,
  0x744ff91a0800001e41681701802d8f06c0b086cca87c0da1b89fa834d45a41e81239a6a0010043e61f8000486c01f000017018c781686c7fc1f43587c436c98e730f44c9ac1e06c0000180b80c32a5a4408126806a001004,
  0x1802d1d23b210061be22d4366554fbf66a61f80002d02e030058790fd1dc4f9953500144006d27ee344117b248e8a14879000e34e72690782080007e8ee05cca89f0186a002b268501e41680b0902f07780200ed0022058,
  0x5c0600b6927bc843640d47dc0b0041342000002d02e1e63dc0880e3200105b712169c6880888654391338ee678030760fcd404187900005c6438d810031cb87e8ee27c421953500144000002e3223f407810169fc85b,
  0x860000580c1bee5c3c80f05a1f8400827fc1f43580608610c002063ec170410000f20980580c8f4e5d1683902e65416c251be03c3f226100a7e11423104008039aa3cd0b4023f50927dc258883e22000005967822dbe882,
  0x50605c062268f402cca8262d28b40a812076e10d40026fa79a16c290e7006239ec82a1dc000730b41ddfb9ea0101cc003970f203c1687e81205c0622601637c21a1b104ff83e8680d6ed02e0061f904e158023cd0b5d93b1,
  0xb701099c060d26a09700437c1dc000170184ecd50040e60003c80f05a05c0639744c1fa048430da1b9418774362000137d35479a16c290e7006239ec82a10c000593d2821aec132110ac40000086e5c3c80f05a1f83706d,
  0x860000b82d0f203c218588f7022038c80fc0082d05b0590443913332a0183b08305a00021879018480078170d81610d8260e60083b9340bc89a3f0580000b5c487901e10c3600c2401600ba1b32a679a81bd0b2cf1f8417,
  0x8e91ca3981701802ccaab97b65a40c01545a0ee003627fc1b0004748e51cc0b80c01637c2f21b3862081c3fe10a9a02e05e0011d23980b5721f1ff0680b8cf59d05e0011d23947301802c2a8564ce37c2905800003e3bc76,
  0x7fc1f44085c00c588b482d000e5c0b80c0b10220387e0b41491d058000e5c16c748e51cc0b80c0161602f06d0dca0c3621b2ae1dc1202245a0e9ffc160b00023a47338716cab8170171d9bf0120d069c7e32e41c1dc0002d,
  0x39cdf8010077eaffa1684b09216000017018c781680b08cf242c0650da7d0e10060b00000b995018c78168420161203e3e91025edbe8020b0000298550f81180001701802c16c738e810c2c1bd5405118921b572eb99c046,
  0xbc708030042d26a00905e0004f03d06a3b87bc3485e0001600b80c63c0b4210530a81e02a848058c99339bd4361cc2899504c00922864106018021690bc0542c000728c8d9a0690bc0000b80c63c0b42100b08c1610d97b,
  0x204400240bc466a1140844210598030693e61100002d08405c0631e0b01790d97b39c00803bf585a124259ef3e21902c0000b00b5e4817018c782100b0bc5eca200200f20a4a9f40ca1780001732a16016bc908403039802,
  0xbc0000b8c88fce34060530a81e11d02c0ae145338580000b42101701802c2c00f8ee27cca9a800ac983c0442f6491d13160880002c47702e6544f80c3500159302d0f0f261447908402dc6c3037a729e2035004ef9e005f,
  0x190e363f04901f1dc4f9954406a00282c2f64903c3a262c1100004402e321c682d0840302c05e4365ece700200efd6168490967bcf88640920002202d0b0f240b8c871a108061953f24f02d85a0e4178490930bc001ca322,
  0x29a1cc9793116e2747f3bc76a4ac5386c5dc4843bac05764303980014e590b2ac9578ba46a0aa4f61dc000095ba1cc000da1b6534aaa5d2f41b00004b3026093085e0000256f04b000e6dd5b040920001684202e03005844,
  0x1b45343615516ebb8398d31a49f8360000041100584305a05df73bb66a0580609a8e810a399440086f8de83c672c498321b32a04c2a3fc04c14d238640f02823910a23a3948f0580bc368720e82aa99cbd0db4c4124a29cb,
  0x5c41e4000095c01dc0014c2f2535319551bc1cc0004401610c168177dceed9a81601826a3a0428e6510021be37a0f19c9cb0a8ff2390534ceef1da92b14e86c132470c81e05010a32a3908e8e81ca4782c312004c180985e,
  0x1b02200b0860b40bbee7771d0214732880310d82666a0584d0042f86d4df0547f814d238640f02823910a37a4747291e0b012cca8e41d0558aa9811bc965328c20f2000bd1822ac1dc0004b30451c3b8791f012c00009,
  0x4ce91c4d11e1ca3a08e8e477819034804256280df0a707872d9c8494de1b0da97c026091c224300e5a43984b0ee5a03c8b70143783d0f91f01f93d91722caf80500014e41cafae90fc00004ae10f40023780a02a0493000a,
  0x7b61381cb384d61f43403c008d24e59a82782a61e12d05a0000500b090dfc1200001405c0600b01f1dc4f8863346a00281300005c0600b05a108224738e51d0219bd288fb98921b76a14c2a078776160cab357f80980b10a,
  0x63c1259302e85473a2284e44d12c1e15e08258e3c9946cc0780f000736d1c27000048159e48650da05c0621b384010221a831a1240013c3e8ea24eb860880000501701802e39c728e810dbf9cc05c1583686e436fb8e3ab9,
  0x3c0903702d02e0318f04e4d41380001301405c0604e0580d91347e0767882700037b1f81d9cc09c0000b81301886cca8240ac1f4340046926a09e18d024ea0b4b8693a124000244b61a02b3c90c21083682d01405c0600b,
  0x8419430a5b0a6c8431bee02c8f03a0183300580001302e0318f02401402c1685603c1259342a44d11e3f1e7803055ff20603c0000981e0481580501701802d0d99533c1242747a72ec44023f7712d40e61c707212400013,
  0x29e114dfa9000c6b1c18270c8914058000160300b80a026c780f0c88fc05a044070b416d1d23b0a417084018712df03b1980482ad0d99e024011a802d5201153c80a000e918382d000ead850240000780b8c80260900500b,
  0x4fc05b014024c78242670a2d744192e00c88cd382102600005055017204c50027e02d80a01263c150298462b40899da2348e018238647060300000a63c6280117b437205f80b6028048298480a91d18903e4ce69819851,
  0xa61202a8542f602c0601302c1453382c7009d80202f67656805800014c78bda1b6ba914131426766941089a02c0000500c0aa02d8f18a0045ed0d8b60280482a0530c619034813058d75c02cd0088e59d81300002a4098a,
  0x144940b8da02e00004a4f02e000054747b64747211c23c29c242672b40887419d174a401c94f4f0e082f0771b45545b8b55dc2747f0134fcae88c27b5ea52c0b00022845c062bb2ca04c003bd77eba4060000146280131e,
  0x5d04688c27f0260005395513a2d47f1685dc04d7427e23004c0000a0d22d87211c23d1d02431e4cee5dc00df3140510d8047b64740b3dc066520202780ee05ca78181740580000a29e12db28da2a40600c0000129440c000,
  0x29e101241910760e9138130305e8c11852aa330620db2a4bb9b981e14a46174013000025b801e000028a78a78e8494a914b030310b42ee5d04688c27f0300003d09d11c0600000a29e08853c740bc1dca914b026310b42ee,
  0x4c0003d09d26a0900000a29e07c1201f000029bf15a0d2009098706cd1d0e183e6ac29c5b014024370a914b0125612c0d6302090000094a40240000a146330711814c60600000a0e00501115a07029cc500216c0485d381,
  0x2601868b5534e0e8e08181b836ca914b03e644203660485e8aaadb1883407a81e2be44975aea148361772e76ec02465009000dcc0f37114a078000a7048310b42e804c580afae9048000130d54faa00570260009f13f8ae,
  0x8e899c288094ec9156c8390740883037e3fc011ed9c80768c02794f012000054740a61218f0554ceef1da9c50161506f8e916c3908e11e25629c28b977006280101402418c3206902c70dbf3564260e01f15a0443a139070,
  0x1e60d03783d0629bc0c0000141218f0554ce898c500216c050091d03d0ed5bf1fb044d29163b77a404c1db563b61a435bea69efa00343334e0580043486b0d9b4c3787004c0000a016e5c2a38016c0500931e31414c24055,
  0x4207c122282945240b82601200053bc078af197d10720cba4130000142d80a01234e610c80e34b8090003b52b6570aebb72384756001f000028a78275220780000a0a214c240554ce2d80a0120a818c320694001a84da78,
  0x7880681586377c67da281d002000298480a80263880e08cd8d18809000028298480aa1500a0b6314c7809002016e5de60df7000251335d0a299c0b21b0080613b32f3f47f41c83a0769c43106a70426d3c34f1960785d365,
  0x73869df59f23f0700e1833076010f00090000285b00d63c62801014024005e48640d27a4ee1ee82686c381c33e6930032f834e0240000a0a61502a84801203408ba623ef20c90b608d1d9be80191c858a0a867b125c02276,
  0x8120263a42244d08c059ef1f81a835c133e67b80308a856d750da090120000547416c0358f18a00405009001792190340693b87b90d88a6acd7c1b80b0000285b00d63c62801014024e20008093de3f03506b73e7ccf7006,
  0x7c7580b00001203a388010c81a03487c0c27a8f480702e0000500e8e2df8d106803696c058df004c140b00071469005800014005e481416c629c400d0040241639764c6f50dbf0278fadce009000028c500216c0061280d,
  0x1605c9e01e65e7bc1906b0ce060058007921903481803c000ee1f400e0600000a3fc014eb0170000280747134406c0580260ac946f80b000029cb80972a005cc39601d1c5e481602e96c6f87c0ce1f4030043e8748ea1fe,
  0x6c60240000100200005001730f2404c7101ce55cb00b01a64a3b017278079eb9ef2821a8021f00020000500972a005cc39601d1c4059bd3931d016035394008ff05f03c121b190841202c0000972a005cc3968e2f240b473,
  0x203c0847716c9980581671b15c2300100002a3b8b601e649d301008605dedbc477cf0082902202a240b0000140063b8b63729980799274c0402180979315c0b81e4b67bc243630d619c0c00b00002a3bba602014c2a048,
  0x444121bf80e902c79aa30129e1c10d81423e50e3a328624ef0d33656ce4ace284c14e3908e9cb4f002c0f0dd2a25343f1684f645175aea0182c40580001428c6614703c0000517a3046143bad7198230a8ad8016000051b9,
  0x63c62a4521b006d51098610180000500176a14c2a055090dfc0711f028c7809354436b683120d6ae7fc2d86f0e0c04e214f0d202db0b6209402c0000a0de8882d8486fe0380a11f02456805b5d6be88c2800b000028ad06f,
  0x886c8c6821000121bf81f0000280731f342dfc0db2560a0780000a0160045b31e33c0312d9ef4387f0353893e0d400202e0180000501431ac7a4500b792004320680d20309e044750709c30703ba77c268414de0300000a,
  0x8607ccc19a16c158370614b6065330688ae8fc0b8203360040000a0026e40580d02247ccd0b68ec07d330560da19430c577927a80b93c384f5c0414101600005001016f240647101c078ff01f0da70810865016000fa008,
  0x10e05c0000a01c004183978f4d8e388520aa7da473608e605d4322c0328d84386b034924060000140041801416c6280900d004c2d8f33c5ca1c037a3503a69c032833ee1a4370600d6b65ff00b000028dc80101603c08477,
  0x40900000a0166e5334710020c1cb80c0ac1b43731d8aea0c011fe838c81ed83a0331d11600c000028059b94cc03a38801060e5e3d36301915c0b99f342b90d10e1710008ff07f0b88019e004738751f580c0000280d81a,
  0x18001e2bc6048000050a716c3fc058010611e9da8562f0eddbf8cc1c83a4060b3168dcc060008de41006000014004dc80b8e20393300c01b1d98a8240a21662b802342758144970160000500c01a02e3880e8ec005dcb7d,
  0x46eee80580001402c0083072f1e80647101c07d888560dcc7412198334c540cbb346c0300000a74ec6c0701f0acf840083033d0944782400002805801060f323d0b66266298d0a777c3fd7d00c1f81a4f4803048730e3839,
  0x34e019c0871136d3c3200b000028dc80b01e0423b8b64cc0040b38d8ae1582a87c0020000500b8ee2d807801060e5c0638031925c0080001402e3b8b600205ca980c000028008308f402c0600d02247c5b2f978807ddf31d,
  0x3d89c403071174e04a783f93804c0000a0020505b0123f27b62005b476030000010146280101416c0486431e914741da8543d08e8288573d699c3106f8e80b0fca716c67f90d95a044d29163b77a404c1d9db7d40fdf4433,
  0x88002c0000a31400805bc90187f90d95a02602c0000101402de498a0040505b012190c7a4517b02619e4fa3b6012800306f174e04a7c9c0700fd39013000004053260166280101416c0486448a2228ea202443d619037b00,
  0x14004060b684a02c0a012190c78c548a3fc86c0195a6a80b8f3c2206c0f2119db3d67f1264130c81d97c3002ea2680407170202000001016c782a23a38c1450d9eb3fe188060000140040a0b60246280100b0ca1851d9eb,
  0x280180e090dfe388541bed8c1623164c6f43e4960ae7f80107b48a0663248744806802324010000050010282d8c501201019430a5b4767ac3185a8807b4018030000280081416c048063c90107e4f685a0b68ec04000,
  0x20288c9eb00c01cf4c400ba02c0d19f490094058000142e8c994f02a920058000020280180e8e2121bf80879202cff0023f27b42da102660600307b0ba9240d81a1740200000a00603a389a1036069829961bf21a4180b,
  0x211ddd30486c6025e48b601e648ff0055fac163e82a6c802000003006000050010071c4070080ca1852d8533d618dc480b03c7f83d821018068cf9b60460751f003000028c999e6a0f6e3f1cc38e0e54849037e53c06000,
  0x206605b01903ec9582808000004050038ee2d80480f01019430a5b3d6464030073267a40d05d33e7b00e0250ec8f803800002028018097931dc5b3a602003c243630ce020fc9ed0e44202e0060ec924c981a01000005003,
  0x3fd1e9ae83246b1d03abdb91653c0ca2f45aa400400000202801c0744a05c2e2e400e000018030000280080301e0423b80916cf240381f33019430a5b0327adc48083fc084cd87b018080faa3f2ee1740180001401c01c77,
  0x32403c000080142d807000010029d300d000020038098ec0300000823e0240000301a0200000302201c0000101400c1822572f1c40398c7000224bc770060000080a00e00c183977008964c00401c37cc640880e16a3dc71,
  0x1c27080100001203c0380801400c0080e01a030a0c9703467c0ec780320ac020486fe0090b0104d92383db5e64e18809000010024038818808c80880001e0200380a006024241fe00a6857ea248fa0a5b20100000200380a,
  0x336f5c1494133f25c1281d3ca0080000701403c0600d3fc014f18040000080100001e0040700a006040013d70227b402224004000051a132c068088000120300180a00e0200780e020121bf94100525c0201a0220482a066,
  0x46f29e58fc3de1c4f800670619da920c7ac0400000e72a0400000901001c0700302ce363f220788ef9e0101204414730ea1ceb1c05800004008000070100280180c012004070020ca1852d8530c6ebc0599834683c021ed,
  0xe00c0480e0020080581671b1f9103c477cf01dbbb5792dfe470100f67bcfc9ed0ba16c0c00e0000400780e0060280680c0020200380900405a3f37f71a881e23be780e58ff005008bf51247d074ed9b23f1052080cfc78,
  0xf6184329193d60080581671b1f9103c477cf01dbbb57920180c1930ba5400200000e03c008090060280400e4b60080581671b1f9103c477cf01dbbb583a184329193d60140220a8341720d9ec3301d80315032601000008,
  0x80503000c00002bbe00a000020020060291b80500000800c08008000038030120200600d004059c6c7e440f11df3c020a40805bb776a0392da4b75e010cc1a389883e342948d20080000900e004050080060100725b,
  0x5002021e200100001804801010be40080000800c00802014808008000040063d80100001a3d006]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.refute 11 11 2047 63 1607 77 0x7000000a5000001a94000035a5000000294000000a500000da94000000a5000000294000000a5000001e940001b5a500000029400000625000000294000000a5000000294000005a5000000294006452a500b91c894000000a5000000294000000a5000001694000005a5000000294000000a50000002940000065480000000000000000053dd3dd200000774800000295000000a5400001695000035a5400001a95000156a5400000295ffde0000000800935f7fff140000002000abded8e5addbd00febe68396ffb9003cd4f8a74ff330000040040680bff102000fbe5ff970c006a77b13ebdf6fa60f26c20003f5feef2fc2000fcee61c06000003fffeff2180000feefe7c0e80000f42ea1c2600000f7fffffffffffffffffffffff000fffffffffff0008e88125859de586ac0c0a5af9c61cf66dc3038f9ff08262e0e26d61679ff6260202d61a79ff6260602c61479ff179f000000000001d9300000000000193300000000000807a8c0efd2a8104ba0cc261e2c8087573bc830090ffffffffffffffc4ff7bc70e95ff846f7bc70eb5ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
