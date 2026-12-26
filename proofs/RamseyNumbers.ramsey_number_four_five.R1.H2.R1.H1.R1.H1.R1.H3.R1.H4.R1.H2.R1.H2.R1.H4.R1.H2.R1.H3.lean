import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3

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
  0x4e0e133b3ccc0138384cecd33001c267659c002593299d926600964cac733004ca599a384e303989ce0b333338003399bcd4ca6400cd673372c96003399ba351e8c00ce66e8d46,
  0xb65b6ca00a3d92c800999c6d36ab20028c719c522954c93536c600994b3359c394f30b8f9ee1b2135c8cd4012ccd60e7384a3802599a38e7275729ddce69749c802672c995a0e271,
  0x3a5c8019c494432f6d0051b379c3866a59488b4428742880033470966592595490027070964c9cc90395b00166b3dbad0009666f359c9f5d70f3fbb622ef14b38026b64b2d98016b,
  0x9666f359cbf636ff8ec045f02009ad92d7660053ed167b853c0168b359edf4f00673354ea7d38019ccd53a9c00994b27070894a8eb74005a2cf6cb6dc86573004ca5870b3ce1d093,
  0xc0a1ceada6cb60d95b00576bd60ac802b15bacc74007cc0c100071964ca731d821cdd80038cb265397625ce6970066e8f9c9666a2b03bd5e2f30300556af8f004b33544c0d170400,
  0x4bd663b8f0984b2191cc1d5b276bddf0019ccd66e596742def177cc65f62d7b004b264883b3402f8143e60019ccd2f97633c8803399a068241c1309042b61c5eaf97644c80025932,
  0x4e3b80167964cacb6eb5a71dc764e0029d9bce66a59500483a737c8aae6f427bcdf6f17c00673352c5ba628b44be802cf4ecd4b26550a8d481a0907596dd6fb85ac483ab162b1371,
  0xcc861150600c18014ece66acf2c99542a352a9d52ad1eccad3182d1767716b85abc4280e429d9a8d735674019ccd0b866b55c83b3a00ce6682c125cad455990047ab11e00098683b,
  0xcd1c6cb6eb5e7639065a044259941b456a2a4cbb4f0830053a5871cde6b3967b5d96dd9d75c722b142c543183219e2d72997682c180e5b8d2310640b3cf306006733567962df1d8d,
  0x5c41aa62d1803ea8d1ab0bd3838ac2e41c168d458b883001c7399a96471d60f688e17299058301cb7c76350e02032360c00964ca0f203ab44019c96668201d3e2df1b8e3e002cf9c,
  0x8e20c0071ce66a5932b5a0e0d1cbe89878b80a4224276418029d9ccde6a2b50a8d4aa62b16551a2b8ab03c2611aec763e1a0cae4551a2e17589060053b379ace456d750a8d49067c,
  0x8a0029d9ccd5401208a8d4aab57ac41c16175f41c019ccd4b273063f004fe180ab01761ac622f1707004b0040646c18019ccd66e5898a25fa8b7f8be01300038e6a58839d60e7784,
  0x371b8019ccd4b1768bc662e2c00ce66a58160d2ed178cc5b540167994b20d65b706c42810ca38e8016aa34f2cf0059ecb6eb5a059e7940803399ab3826cb6eb582d7c1b0ba059e79,
  0x772f1482f4c803399ac0af9329900673359b8c419ab5840cbc1e542b4393200a71c7399a965410609045add7394c09f1c344cbb71b078a4199ebe6aa041e108b0811c01469e5a4d3,
  0xa74b3399a99542a3523754d060904264140ba2c5288ee3ca90eaf536bdc582d182d938f6078d8d0c291880f200b3d96dd6b1f8bc6e9d779e4f200a76733550a8d4aa754ab6060c99,
  0x3026542f51f8bd3a600053b399aa802c14f1363c1ae29082fd4200160c138990053b359bce542a352a9d52ad1d1b266ba2c084657e5e300b9bc60004b26567799a0e8f4508a53200,
  0x59ecb6eb7dc2e2a652980f2600041b02790053a599ccd1e6a151a91baa6830482e8abea23b8c0a41f8bc6eb64c8417e600053b399acdcb2656777540171ba8d4aa765b75acea06,
  0xcd4b22b7abcde2e2d14e8029d9ccd542a352a98ac5954ab476ba0f0857ac00404ae2c4040059e9d9ccd4b26550b2dbadf705f8a84a295c022821ba02f6e2ee301d9ec75524280804,
  0x962211202032a80c00ce66a59325b5ed687619b5da8ef359ac0167a766a5932a8546a40d0483acb6eb7dc2d77ca98ac5804098493a251d62b1371c85ececd76a1a8d6f24e803379c,
  0x981409b2b378006e38602a80161afa94014eb3e6a5932b2dbadf70c5626e22512276a00d0483ad613091af20107710ab745a2018ec886db646e6f779ac012c991d806d9559d51000,
  0xfc56f579bc5c5061f0059e9d3296673349da8546a40d0483acb6eb7dc2d62412d8b1589b89aea78f4bc754aec0f07cdf5b3b51439440309c68be0f800e32c994d198d93a9bf30aa,
  0x505da0530051a653833998d1482f14df927348d864e21f119f03e0051b3538384b26548946230e342dbf560741a000e19b966695ec3a150c6800b3d3b379ccd4b2cb6eb7dc2a009,
  0x1f119f44d1f0028d2c991c27148a5531fe7532c49f42ba69180146991c3379ccd4b22a5b2c5225a683a19a223e29bc23e4523461c4180b9696f0dc76347c00cde7334368c3846ab7,
  0x673352c9911476b70548610762d003379c190d9be530051b379ace4e0e12c994546977bb5d691972d8f924461939920721f002652c384e253113a1180146ce66b36719c454b748,
  0x38e73352c995a6d58cc593b0c33c2ae4f56b110510ad03b088012c9947e0a72270028c70cde6b38719c4b2643e884546977bb5d4b1489694ed8432d461c44e930ada2198fc14e443,
  0x160b6da340066f399a9c1c259328a8d2ee58bb5d47c43113a1267411002c62b11344440099cb3379ccd1c4e110c20b306b8b4da8453d0c86a78c45cdac223378b30fa913c0880133,
  0x984b2191cc1d5b2763420912850c62dad8c3bc88260038e733409c832a08170eaf47c00b3db481721a003379ccd4b22b7abcde2e22211000443411002599ccd58f09839fcf8f8b8,
  0x9c2ee87424a1d5d4e9350480167cd518e138964cad61fa44b6c784c1d96dd6fb8024458ac4dc4682c1d0f8560d07048277b739d9aed4350340132b3cb33565b75bee171068241d6b,
  0x640340135b20241200b3d18e19a965aecb6eb7dc03f48b1cb7080e04e0c458ac4dc4682b160e81b0409024014638e6f359c3852194cc0bafa3012200cc8d0f2a848019ccd1c25932,
  0xa7cd6c982b1d42a352c7c0c4825b16292eecc4c123a0cb88281b5952bb884370f01910060051e9d35b3027379ace58ea00aa8d4b1f2e12096c4977646ab11d281442f5952c603c5d,
  0x45068171070ac583b521d404f5953dcf66c7b12234bc0b940c66205b1c1c00b3da2d9721b038014ea8546a40d0053b352ca7cd6c963a8018114176500497137018014ecd59a5947,
  0xa9836912d058b0571a5f87427122818cc50b9231d0217098028c70994b27135a381aa60da44b41675014a8f650319882ec7098029f463860a652c9c4d68f9b04e733406a9836912d,
  0x6ac63225687838014fa367334709c4d68f2c991c40c2c15d4c1b48968228340b88281613170c62197cb6552875013ddd2f63d9a8d27666a302a180051b379ccd1c28e719ad901206,
  0x46ba9d309059a8d220668380146c151e58700354c1b73075225a081590082133f0040496098028d2c9951ecc71c166f359c9a9c01c06a9836912d040ac307e00808e67f8932c4215,
  0x181c060059a6b47a7cb335683851aa60da44b6e62b16038458a1d626e304058481c00a36733470994b013829c1c40d5306dcc582ba44b4100e1c8e82710cbe5b2a954a014ea02,
  0x71057e1008dececd06db502e6ac8b9c1c00b453e8c709c60a5932ce66a6b489682c1422c5626e3731d0e6c62c15c432f96caa5528053a809d4e9539a9b676412a42e315f27c6a0e,
  0x2e17e02130053c139ccd01ad070964ca7022c5626e363b98b0564020afc201408decec036db512c6a3aba82400a31c29e09ce6680d2c995a2cd381162b1371b98eac62ca44b4140b,
  0xb18ae2197cb6552a94028091a13005a29e709c66e652c04e080d9ccd038458ac4dc6e63a1cd8c582b094432f96caa5528053a809d4e93504e3431549d806db4785046bd09000e24f,
  0x312b15cad2901d88861081c0146b453c139ccd01b052c3858ee62c15d225a220704818132010718bfc58402811bda2806024b038014fb451b399a384b01382a44b4240c075cc443a,
  0x749a41c4d563e8a407006733470994b28d66b44e2c748b98aee807174432f96caa50eae9163a8d2fb7e9481c00a36700d2c9ad1ce19bcd59c1363b98b17e1408046f6038d03a9050,
  0x3cd6c99bce09ddce109802d16638ce1f6f9268480070b3d1e652c071d15ab0268380071b44e1f4fd268380146ce66a5932a3cd4e0719c522c773158b2e807174432f96caa50eaea,
  0x5d0140007cd857399a9602704131509636e16e82c1847ca64f24a4010151a0500057379a964cacf350502c30c63b05c38800c0002b9bcd5a2cc0a05b182e1c670600007a75402a00,
  0x3b181081704003399a0ad3c0f35b2608132c990a44a2a5bd041140b89b85ea43a9e41ca63b0480007128a5ec0e0001c1a0d0066b392c380241c122a95ca4130c2f00ab1a162e878c,
  0xac56a3d5cae87c019ccd06832be0f002652c984d8ea12005926a07a7cb3359ccdc56f579bc5c5060e006682b4fc14b26564038266a29128a8240a05b068208a05c4dc2f521d4040e,
  0xa2a8688f5521d45c0003cd6c827770784600994b26b67b35a19c803b088001503027399a0505178bf1e084019a9653c0f35b20340d66b40a84a087703a8340b89baa82fab0483c0f,
  0x750681714c29058043a8b9eef536878019bce66a9f47c14d6c92c9959ad0070481a70050f8481eb51088846bc0d4683d1b1d17c1d41a05c530a416010ea2e7bbf8d41a0066a5932,
  0x118685019a184684bf2229d5002010029e06cd827399ac14b2641f8d0481eb51088832235e0787518321771589b8aeef6403b00e04ab3a864019aa7d1f0535b24b26566b401c1206,
  0x4e0a8f35b267334050faf016020d2d4381d5f87934991b8e17c1a0001f399a9ad925947140917c0e1bd0533404c0780182a38ac7a9a0d0000e0604e733582960143e1207ad44222,
  0x48565947c167334079ad9804050faf0161a00875361e11af850384b8040135b20fc6e454e08c00150505c38220f0002a099ad93399a058080a1f15ad4381d5fa646e385f0740015,
  0x36733582b3cb264050fad41f1a00bba30642e89d7c0b132ee8620a123940753b408480003d9a6b640089804974e0f44600cd4b29e079ad901d41a05c4dc1d004ca5937989d83400,
  0x287e340177460c85d13af8180b1308006b3519e40600b24d40e15a7e700d9a9659c13820287d6a0f0ee2b1371118044eee5f0301624c60cb16a23ca391620100002b649a81f3609,
  0x10afc069c16d5177560b56006000ad926b9b03e701206cd53f052c990143e0113469dd183206842b5079744ebe058771589b880d0f253a80c0015b24d40f9ccde6a5967048771589,
  0xd144c8e471b80c2010001c139c0366a9f82964cad0030f0044e260287d6a0f0806c1d8ac4dc50e756d360d86d7a00c0007cd8266b6406e73340600bb84e260287e34be8c1903414,
  0x994b2cd35a781ec99a018941c1da081281714f3c0ec0300027379ace00634212586806000101c034b010000207a3524040004e680f35b266f38050fc6804011309ddc03158f4423c,
  0x5f05c3822020000f9b04e700215cd4b29e02b31c70547018a44d1a10af096492602c30c9a0d02e204a6c022654018000207cd827399a0300c531a132f09818310ac58195f8440800,
  0x23359c048117e08000140c1004000099ace00c12b5028000e09cd004079bce0a84a08020158a4a6eb702658020000e0114894544b24931ca05005926a070ae733408770a8140b,
  0x1c163806000080b05803360300818139ccd4696a4c07848c41809af016000400ac9354c81c000203e6e5801a7d98e382a3827399a0ed344b8a8d624924cb8c0164540c04d7802,
  0x4b840e000366b380705aec0c00040085a0b0001c1637038001c060b0180007035600c0006818055603000040d035501a0006673359b04c6c1c0002004980900013399acd8263404,
  0xc30020000854140100008021a008000801258040008010c0040004cb3120900027358a04800199ccd81c12dd0480008012481c000701964060006673360901b70060003e73360c,
  0xc010286c02000181f0409]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3.refute 9 9 511 63 236 47 0x7000000028000000000000001880000006200000000000000062000000000000000000000000280000000a0000000280000000a0000000280000000a000000028000000620000001880000006200000018800000000000000188000000000000000000000000000000000000000000000000000659659520000000000000000000000000077df74e40000077900000000a0000000280000000a0000000280000000a0000000280000000a0c0f0c0f0000001000037000000008004000000080218018a00000000000000000ff000000000043a000006004004000000800118410a000000000000000000002000092db000047c9e0b4d8000008001408006e400ffde8b00000000a0010000058110800100000fff000000000000000020000416700067bf4e3e3f8000e7b33e3f000000000000000000000000000000000000000000000000000c0000800000007f0000000000000044dc0000000154e49a63bbdbd400b80d7ffffffe0008092fbbbffe00e04000000001c0 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3.cert (by decide +kernel) a hF hC
