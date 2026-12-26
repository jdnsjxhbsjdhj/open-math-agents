import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2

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
  0x942aa002a0a866393aa888a5194aa9002a093a4faa000a8aa3a92a5a9aa7a9000a8694a9c00a8293a980098ea0a865a96e24972a5002a096aa400237a4aa300237966a2002a1a82638de37002a198e63,
  0x23700eb1002acab6aeabeb0ac6b2aceaf002a0a8663896b3002a1a5eb2002a198ab1002a0a5ab0002a098261abc00a8260ab8008de95ab4008de5fab000aaeacaac008de4dab000aa2a9aaaab002a1,
  0x8a6bc002a198d9faec00a8687ae800a8644ae400a8286a04008dea0a863d8fa3f9027fa02829068590e869122aa1e43002a0a0281a0000a824290eb8002a090ab700237a16b600237906b500237012b4,
  0xa86a022e6568e5f98a60986be00237a965922c8f4fe650026498ea1a823799a2482e5a9660b00263a86649966400263a8664990008dea098ea197e9598261a5a62a5da3af400a866369da7002a0a8663,
  0x8de63a826097d9da96598711523c565f4270b83b5a28600263a8637a82279825faa64d6740182c0801ea5964481487068d159068522c5990a865f68709c2e8b9cfa2a88a268500070149041c00098e37,
  0x8713fa18711647612849508041c2877095b224345e14200237a8663a81a467624a96598713f1c48c1de290e8398a1545f4750b578a18008dea198ea05f5a402285a1a8716685000270b83b5a287002a1,
  0x43804676242347bafe29b003a2317cb0475709c111ac00009f2012cb0400a8663a82248a43a0e57f1d479705c211ac000263a80771e9e55f021afc008dea198ea05f5a489d9d0060b02007892a596522,
  0xd021560dc95a53b12c3002a095255b100098ea05fcf70e2c30023798ea0aa64d0983a0e4f75f433106c05a90f196c20004b11d6ab00008de63a859da9659b013fa188ba18008dea198ea0aa64da9659,
  0x60b02007892a596686b16c6b14008dc01022a59652248c8fb1800a86a08dec3454611c6a956e4d0d02143a55012c5002a18dea0558dc95a539565500263a82a18dc5d15aa99350e01016b0a29286c3,
  0xa5661a5a62a5da35080098ea18dea05097d0060b02224b144812d5b0d0435e0eda468ea414200263a86a08dea99340182e24a965943804b144c126c7b1400a86a056c3408655b1c00a823798ea16919d,
  0x82e859406117ea86924d22c98481361dc04b1c4b13047709c11d285002a098ea18dc08af6a59651501da3892a96764daf88c691421c438b1ddb0106f43a850014250800a154250800a8663a823750a5f,
  0x55a5494ebd17ea59651500d01892c714c330d006942a8935a322c842612f0080982d203dc4a1dc157053824ec9002638dea1a82a59651468e5fa569798296b2000a8263a863768ebd892a59640800515,
  0xa5c00a82a198e3737a5fa5661a5a62a5e253780098ea1a8237b2685b205b55a5494ebd17ea59651500d01892c714c330d250aa24d68c020260b480f7128761dc16705411d1c100263a86a08de85b205b,
  0x2a1a82638dd2b97e609862598acb0023798ea0a8685b205b55a5494ebd17ea59651500d01892c714c34942a89346068dc1874991da2748039b2a3d5d9758f8a18fdb2901c10001fa5eca0002f0c4de,
  0x950340cec794d0114ec9691c1b36ce89d410e420b281437cde3900905d0a874581d9730a9815f8812153470400a86a098e3742a53a3a54a4223a450a00263a848e225a1b38001f2ccb34002308eb2ecc,
  0x6764d22da4b250e1cec756c340855690c4682dc10023798ea1a81c1675a323285b22bd890020100982c465583337ddb0806c89ec9002a18de63a8285b21a3af624a96599405f1805baa11555a4d00c06,
  0x8018942e9825f4ae6f275394ac008de63a86a08f63e8fe409fe80a085289d5c27c6f6ba6f00085265399b8009b66e9b26c0026b9b66f9b400a8248926490023798ea1a82bd892a5965a3a16c8706a9,
  0x9340289e6e4ac6aa655ca602ea59e5a552b00237a8663a8053678528f63e8fe409fe80a0a2c93a4d0081f89d5e0866e4ac6a5702d0b9775e8919800098ea1a823714a278f63e8fe409fe80a0a2c93a4d,
  0x9c23d8fa3f9027fa02829a26a9b26d912b89064c92e4991c028b24e9350814d2b4240b4ac00a86a08de3d8fa3f9027fa02828b0019812b0bc313792b00263a86a08de6014a3d8fa3f9027fa02828b24e,
  0x9b800a86a08fa3f9015e5882298000a86a08de3d8fa3f9022c0781f58a2c002648dea1a82708f63e8fe409fe80a0a689aa6c9b644ae24100697581620a95c6046a1bc84218877162c00263992a1a8237,
  0x5d882221366c89fa5400a82a18de7fa02828f63e009833a48210980a54008dea0a867fa02828f63e9669296a9360e94a14008dea0a867fa02828f63e9826e0829260e93a526f002378f4029802008ce9,
  0x9b0538b24f9366fa16955816260c2a1715c5800099237a8663a812b9c23d8fa3f9027fa02829a26a9b44e1362c14d605796255c2b0d17660c8360c00a863798ea08f63e8fe409fe80a0802a54380e584,
  0x9022b922476b0020050c4285b60c00992a1a82378f63e8fe409fe80a0a689a9a99ad6000263a8637008019324b926474ad604305b4292b002648dea1a812b942708f63e8fe409fe80a0a689aa6d1384d,
  0x5884098000a86a08dd2b8f63e9fe80a0a3f9022b922470061760dac94242905001344e14dad9801f6109b93c00a86a08de7fa02828f63e00a4fa158493425108e961000a86a08dd2b8f63e9fe80a0a3f,
  0xa02828fe408ae4891dac9400116c5c85e4f90d00138536b50d26c0a9826f5795c0de4f0023790c01612979bc00a86a08dd834ae3d8fa7fa02828fe408ae4891dac006434004d138534340b374280acde,
  0xa864f60d2b8f63e9fe80a0a3f9022b922476b0020044d13853589ad579570a82b0d254572531aa169809a2589d695854cca24cc00a8263a86375f9762524e6964d2612f980008dea1a81834ae3d8fa7f,
  0x61000a82a18dd2b8f63e8fe409fe80a08018ad609224413a47ae1ad9047c239284cc00a86a08de3d8fa3f9027fa02820092b6b22b9424891d60139336b6a89352f27d834ac009bd8407d83002a08de63,
  0x935339327092e6d9b2499104d13a47ae241610538b2cc89da86c8a0221a61a85c684916b03c0f4e35f8274cc008dea1a827fa02828f63e5595b0d037615ac00237a86634ce4c92e4991c020050c4285b,
  0xf55f3b24802e47425ac00237a82a18f63e8fe409fe80a0a47a2248a262ba298400264a86a08de3d8fa3f9027fa02829a26a9b5609c160002648dea198ea04ae3d8fa3f9027fa02829a26a00801942a8,
  0x4205214dac89da86b5099c00b02a6cb295f616cb89489989299865f0280098ea1210856992a1bc9158429095856140098ea1a823758244ae2414ac01b353394a51aa24d8f63e8fe400085214e270bc3c,
  0xa3843031d53b9221b4166fcc3804bf330c56714e2f40c000c7320c3538c3002a18dea0aa64d3e9539665a4ac0099263a86a08dc0100a3d9fe3ea023fa0a409a26a4ae524ce51aa24d58244ae241b3584,
  0x7e5a57a59140fa3140099263a86a08dea99340a3e24792288a268a99a0a9d6749ca689aa6d912b8904059b11c3ec068e12b1404f189546b41d0601c2389f2555555e235a19122a911bc3e47690898eb,
  0x237a86a0a428e322326246c07d57320000c0313b56b064525a8c80026498ea1a8237aa64d028f891e48a2289a2a6682a759d2729a26a9b644ae2410166c4709022889030fb8e0170602d8c9895ec6c,
  0x237aa64d034c5002a1a82638dcfa9669296a24a4e9403400992a08de63a840caa64d028f891e48a2289a2a6682a759d2729a26a9b644ae2410166c470fb01a382248aa44904740d314c8188656900c,
  0x1aa660320b6c0570048b9953e00c8e89c39b2955320009923798ea1a82669a26a02a38aa64d3e20a01647a22753ee48a268a9d2729b66c912b89051c030c51404f189ad88c8e27c17061916256e08c0c,
  0xa8663a81c1322a9936a59650e00a0b124090119daf6244facd234894fd77950340ce535f0df7c8f74a4200581520627441c31b117158651c5bd550860b57d3e0009923798ea1a819daf624a96591206b,
  0x704c8aa64da96594380282c4902404676bd890f8022bea193f691232347bb14164b1e527d0f084207097c3dca10cda255e9130c6ca4110a3813802022f0f8000471945c3e90f0023743ea9934fa00237,
  0x9aa6b9b5a99c14e002a08de63a84f86748b6908c704c8aa64da96594380282c49026bd8928648d22b0d3300263a86373e19d22c8c704c8aa64da96594380282c49026bd022c5a19224ac0098ea1a8237,
  0xe4de3a4235ac00992a18dc0c942a89366602a096b4055808e26d2158000992a08dc0a99a0991e48018056b63806017032326485f8347f6a589142425ba4108d1c6449f58000a825a96d5f0026499a68,
  0xaa24d61412471b0218820697a56c8c175a60480098ea0470862097b7c03604ceb6c0008dc09048e979823048000b41f0bd8b628846b0008dd202091c02412b296b6118500263a81764808361000b281a,
  0x37413046cb3708509d7e5800099263a86a08de5c57e5903250aa24d99a689a80a8e017061609327092e6d9b2499105091eb8578f990585b39ac04833080397980704ceb048008dea098ea10615e05e50,
  0x6a07d2598c61400992a0a863755c390e0200326602960825ad014061f1a99104dae0fe906cd3841358000992a18de63a822322ace55c3908291a428e99a689a80a9327092e6d9b24991247ae0f974241,
  0x6b00099263a86a08de5c57e5903250aa24d99a689a80a8e120240914840501d1e9c26d91050ae2289041db29846a40099237a8263a841255e239715f9640c942a893666028200e039560695812024091,
  0x99a382307cb357a01c080642e470fe27c13658eb0f8fe0026498ea0a863788c8aa4690a3a66246286a08c1f0966957e174436ae44136b875641022cd6c000a8663a82232281a075568a05d245a65e88c,
  0x8250a9c0099b11c58000a86a057957060fe0026498ea1a823753a44ae2410304e13650aa24d9980a8e0500498588d57a45a9a42ce22a8e6b1b05ecfe6b5a69305d92d569242791dd00480099263a8237,
  0x9923798ea15380c13ace04a44ae241136669a26a02a5e9755f964fc01808826cd9c1a19b08a2451d7cc146140099263a86a08dc1253a44ae2410304e136669a26a02a2358224a50906c29314e923f006,
  0x47009428533f96006d6b0480099237a86630480a82e5e9755f9654e0304d3f00699a099c2689aa6c912b890482470094285313a383f808b2a50aa24d58184580009901202a0b99a38580170618558000,
  0x8250d9c08214e6c4311c0240e0023701c083f4fc1898500237a82a19669296a5ba4e5ca520b5800099263a863753a44ae2410304e13650aa24d99a689a80a8e01282e5e9755f964fc018088267020a6c,
  0x188f900237992a1a800a5380c138f999a380741b0681216e44ae241942a8935d1099d83c4630415e5acf900237014063f5a900264a8637029600494e0304d6145c16e44ae24199a689aa0b45cfc03814,
  0x98ea1a800e048631880a580f95380c135851705b912b89044e942a8936669a26a8e20943670208839b20c6c40921da65f91db341403d84b282d0c95e3b81c03c008dc125380c1340a614f9014063f4fc,
  0x3ea96764d23489440154893c1e0118a53f0983922dcf5f5780b40f00263a86cd2759f03c009923798ea102a6603250aa24d53a441344eae2410485c58185038626a60903d20b35b2698870380099237,
  0x934c8438020260b124f82308b690564ad330180f04414b09580d0333dc110023798ea122ea59654148c891dda2044008dea198ea0038471180a95ac494e24a96594361bb20481250c010090591717065,
  0x263a86a01e07468a2911c3a0e55e3e400a8637a9659482839fe803e000a8663a8237704480445d6905eaf624a965922e652293e05177b38340cc463dd1602412002638dea1a81c1af624a9659aa59d,
  0x942a8936a5965201245e890f901c48af4981dd3670a29058460e8393dd570cd1d002a098ea18ddc112448a1011942a89345d6905eaf624a9659048f83e61b4f84617c981dd3670da202416280934dc12,
  0x45c1200263a86a08dc340e97757558a444311a9045e8e020ed4740098ea1a8237704490445d692bd892a5964120211d4fca05f0340e9775769110e903b68e048008de63a86a004801020117045d692be,
  0x9648b26136474008dea198ea004650aa24d7045d6905e89284120490488b260f83e47770a291183a0e5a2571572502d5d412002a198ea08dc127044912011175a4af624a96594757c280a24fdc30205f,
  0x4650176a86924d04a0b0091d4ad362897c0d0215de43a44dca428e044009923798ea1a801282c0204650aa24d7045d6911da9659006bd4fa669a26a17a2423e65239af00e27134209ade54ac008dea5,
  0x38d33002a098ea18dda31259d1785d044575d6240e8345605b5da50aa24daf6a59640a0392011cf94f9bf01c08221444ac00a86a00b95c0bc570001212400124570381200263a86a08debd892a5965c1,
  0x263a86a08dc118905789da16a28c0e43c11e8b5760b09c0238d3300263a82a18dda3124118919d9405d17aa8934575d4340843a5755809e56b12534ae4a926474ccda0112b002a1a803a5744509c2e,
  0xa3a54a4223a44ff0023798ea1a81a3126bd890a22792b9948a00c06022cd4cc5d1580f88c345fc39b29554cc0098ea18dc034ac08b3406a35a3126bda96594cc5e1aea99350e025450581545d101b133,
  0x144340cc86aa6875522878e3c9342f0b01a4255d05815328cd2ecbe31a07528a553d4e2a8a36640f00237338ac2b5c8725cb28ca3002a098ea188e248d6362bd4e00208814ca32800a86a098e373fe53,
  0x8dd3368c49af624a96590280e1200f6765017aa8935203e53e708081193f280874adbd24c0f002638dea1a800e68c48a96594ce1d0240402849046bd8908f9948a70c060213e03ece688ff88dbd17878,
  0x94c1409cda390342a800a8263a863712624a96596765017aa89353600a0b480f9294008de63a86a003e4a9264768c5612411af624a9659af93f674a021e5017aa815e4d5d5e80e827574a3002a098ea1,
  0x213e2948f22acd2aaa93224d8740282cac5555d0b80f00237a8263a84020983a0e41a5e0cf3481e0b1873a078059a245c462b00098ea1a823700c08b34499405eaa057b3a279365616c39082c445d5d,
  0x8a42f284885089f70846560340cc2c8a18b64871079de1b0aa8d8af719c7290a4002372acad729cc2b8aa00263a86a0b357d0e6ca554a3002638dea1a81a312411af624a96594cc0f15a4a9264728c03,
  0x934d73603304d574406c2ac00a8263a86370e826028a122228649bd1c43f960d795c33b11d594caa00237a8263a840f691a3176a99346aa96594380415811a1d9d1262428c08af53f1ec094b08d03955,
  0x1a856aa59da1c0a03a4d43804024a30213f2347b4b0a40983a0e41a5089f708462a9a296257b12532ac3f62c1e73cd4a2033a2557a286c649101d41348c1630e022f0cb545523300f00237a86a0022a9,
  0x674aa9348c0e0390bc3c2aceb160132b06f2a80098ea08de875a17e9208591d1f1dcac00237aa64d0e02f74cab00263a840f67542230aa0005d185152900098e37a82a1046bd892a5965a31240f6905d,
  0x2a80f22d9d942a893401a96594807782e679a4984d804022bd2908401c11891768a4570484a130701391570a6b168748e60e5e42191c2c9216d2b000a8263a86370040801c0f046bd892a5965a4292a9,
  0x2648dea198ea02b011068aa03c8b67650aa24d006a5965201de242b60b99e692613601008af4a401c571805e138709adc28e474078d73603304d784e09b0100098ea00e42f5d8ad00264a86638dea0,
  0x2a8008de63a859d0100faf6a59651486c5d295a4260a500263a82a18dc0f04624a965901c080060b2a88b2119d942a8934ac0983a068043498f35247250a00ce49872239285f95847b116d94c3f7bc04,
  0x4c0aa00237a8663a80a56745b942a89340f892a59660b4804a1dda25d8750e9752b0008de63a86a067650aa24d0100f046bd892a5964a4690842611d009201dcad5d8260e98f638a00ee1c5705f17914,
  0xb0060095e82d201cc4c70da23e6291d4267cdea05887504a500263a80982657d2b0008de63a82a12959d17c60942a89340f04624a96592a8062b0028f5368f8991da3f89e400e43c2b5af3b0852840b,
  0x350a4924335524ab00bb000040486eb20af00263a84a503c8b6900417460b20ae00263a802e0bd7d2a8008de63a86a00100f046bd892a59659d942a8934a516c6017caa0b82f15cac89d572913626834,
  0x2308b044aa691552ec0c82c588f5618f80c000040484ab20bb00263a86a08dca503c8c22c112aa8da328b692bd892a5966275f4ae2bd550e9541cd0e00a0b2ecaf00237a82a10ec270e81a3480501a47,
  0x504142f8bb8a558214344a1343a8810254000c0098ea199237a800c2940f22da4af6a5964a4018612bc110f2240808c2aa8da328b99a0b6bc028f47b38e3e604272f80098ea18dea02be240e4382940f,
  0x213f044a129400a86636941100237020080023794c0f002a19580c002abad6b8ae6b400d361889f6e80400263a86a08dea596624af41103c042968d22c8c690aaa328b2bc380e40c2905c2b80301ace,
  0x9144e46302d18320008dc0100400abeabacc9a264ae0e81d110af2eea718ea6a8cf234c08009184e40b2f8008dc0200800a82a1564bb002a098d742bc00a82635d8ae002af2589a276a500e1ea8863,
  0x154c8002a098d752f800abeab16ca52b85c2f8c80e81d264802bea7a9aa334c010080a4521e3a455150ca3384e200000ec3c334ce002a0a855c334002749b6e8ca002ababcae0e81d2bea7a9aa334c01,
  0x23791d590001a538d353c000981a3494e53d4e002379e54f002a09e94e002a0a855b52800a867b50800992664cc008dc0701c00a865d4ac0098e5e47400aaeaf2b89928879acda7069e10040aa1514,
  0xae9990023701405002a1a2975002a0a2574002a09216b00237a2160002a0a855e57800abeab294ae00d1d2552b57ea245007020014e12104d33508475283d0682853cd85643f9256d56d5c002a19295b,
  0xae44dae119ad4624a52c00c902000016ca5170ae200be3215c18d4a0f41a0a13d20000abeab032c403c5c18d5e1a19969cd2390940080b4f53d001605656b5d1759255b0144f19c5e412b5adab7a062e,
  0x683a34cc8002afaec8016ebcad6b8ae4a53206257dba32aa22553e29400a865c32000aaeafad6b790eb4ac4034752b57ea2458484cde1074be244a04e8a5002af032c403c5b2007c2388c879b701c08,
  0xabc5cad6b790eb1511212813311c113285e0e84415cf247400a82a198e2832800032c403ebb171a7ad6b7ada81ae8a529400a90a53280729400aaeafaf2b5ade43ac40425544280be0e844320f232800,
  0x171a7010992112f5656b9262e56c04002a4aaeafad6b7ada81ae804256b8ae5ba1880cb100faec5c69c5baf243ad2b12951d01407451161784815d338e11e074874ad3a24404002a098d7c4ac00aaea4,
  0xaeab8ae6b44bd595ae498b95b69000abda217461445a30000f4753d5715f5f1a2002a1a457c002a0a415f002a0a866388d5c002a09513d00237a391d002a198da229400aaebbad6b7ada81aeab8ae6b4,
  0xaeebc010a568da724c946e9a56a45e6b0572f8c801000a92af4ac3a110f26b000aaea4abeb168da2ad6b7ada81aeab8ae6434445facdb7068747852115c0719d146a40026484691a5002abad6b7ada81,
  0x6c000a8663681a0002a4abc121a06e00d144549501c7251011281af002a4aac0404ab3ad6b7ada81aeab8ae6436a4ae32080068be6d5e11d5ad002a0a8663889a9002a4aaeb5adeb6a06baae2b990eb1,
  0x1a9201c1002ab119338285b6bc006940404ab5adeb6a06baae2b9acdad0ba316341a60533129b726c746e1a0195ad002af01012ac5a5acdad6bc576c011198726891169400abc94281a04e80c03ec4,
  0x4d895691a501012ad6b8ae6b790eb1032c403daf705c671d6471800abc2c0c0ed71c00aaea4abc12ad6b7ada81aeab8ae42e8c58d1706506a19604074cdc312a6d45270155c6001c29a5c30026499dc2,
  0x1d141a1c82b4fe0f02f7b804002a0a85573f800aaea4ad6b790d2101eb4600193f8173ccad2b400ad6b7ada81ae9816003660000ad6b7ada81ae956528370618172000a82a155956002aba91ad266b4,
  0x98d9e6780044512121a5002af6de1f044461504b8b90a55d8055c008de9c60000a829d55c000484a6dcad002a4abeabad6b8ae6b790eb4ac404049a56b4994d9a4255c6689111b4721680e9c26d70d21,
  0x2ab8bdb4158548c2190f85e6b4cd3f843115c63b9c8725c6002379f1c9002a09f5c8002a19f9c60015e3f8636b400aad8a8bc350b1ed62800abeab4f40f119a517da98659e0b0671c58a15d8a002a1,
  0x55400a82635ed7b002a0a8663899c6000270ece338c0098e8462800a92afaaeb1ad2b5adab7ae243a06b9ae8042589a274034f9204fd3601d331e88827cad55d8a7184668963695ac0f45f3fa1919c04,
  0x171584f40f446b10210113ece4f928215cb0017b7187c5f439555c9728001f003a96a217461171584f40f446b10210113c50b39c85008172400a86636a1c8002a098d7d5f400a82a156158002a0a8555,
  0x5ad6d5b04b76000a82a15755d0005d1845c561117311d73000a828f730008dc0601800abaac6294200ce37197b53955af05d1845c5613d0d00f446b1404503287a3e1ca72d4e00003a96a2556bc17461,
  0x6b5997a86312d5ca1d7c7195f1c51d4494e002a0a85547a8009255b0296babaaca96a2556bc7315d0edd8562c0032c403cee10cca2847a489d80024956c0a4f4360dc0f350177605b17da5760009255b,
  0x34cd40e8337a9ad18c5012c6757106a1d045f0897197d28d5f1c48c1f013475d54fd2c3643f0599230e022f0cb54552330a300237025d8002aeab003a96a253805019599255b029d80f41a34cd40e833,
  0xab0631404b3303d0f1cc8ccd9266c133000a8663698d9001d8ad2aeab0cb6b53d03d01175a77189a0eec18cccc002a0a866389ccb001605656b5d1759255b0194e762b400aaeab003a96a2555a90f41a,
  0xd17b3300053802abaac00ea5a8806565605ae495d15b5d4a3664cc321cc575510ec37b00a3002a5a8abc7315d364372689d5613f16ca16fd510000200ea5a88cc578ca0f6bc2847a488cc001d8ad2ae,
  0xab003a96a2322bc331580305c18ac47180f09c3b10cda084b83644f179042e0002bc0cb100f00c6216c5ca96a22689d1f2cdb05966e408135197783e398132a0b32e0b9530b8001fe7fdfd2a0a800037,
  0xaac96276a52becba8807005204b133afc9328cb8002aeab142a96a253802ad1d828d4f554b8094b9058a3002bcad00200ea5a8923708771e8789a53e32808141cc84e6b2e4003a8e4094275ec25002ae,
  0x6aab7082b55f6cd27d36538009926853000a823e3a8008de3d39800aaca30395b925594ceaeab2a5a8a38481230682538dc6729cb09400aadd80582509400a96a22689d4ad3e1e8a102001488b9002af,
  0x2313e6640000402398ea5454e5494e002a190152002a08fd51002ababaac00ea5a88a34cc0e56e495642500402398e33a9c61654e13c5032a6e605ca2053609400aad7b4cd4c9a80e00c54a96a29ad81,
  0x6f81a27c0002007606b707ab53610604dbe001c21d6696da6d119b71a8566fa706d800a82635f97e002aba96a23e1361e5cc002ab00c6713ea5a8933039201587c2388c665b701c603edca002a5a888e,
  0x250b9c62a82fabaac00ea5a895e3284f19d4e7289fad1d84105d1a8563e81648dc21e8751e669700a59ae6d238466d2701e4000b94e718aa0beaeab2a5a898a7307c2388c664084fca15f9ba27db6,
  0x781356560754d85ad740b0195d591094006d8561766b9b5b59c2726ce749e2769ddb50026d9ac8c664086f9b5445c003dc2b11b5002a195dc200263961c00005d15a759c2729d1be001a244501ac5b6,
  0xabc9d268964f801481332b4048e4074b0086890283c132e0930781f360ef060b909479002ab00ea5a8aaeab0250b82f2a9c61e46314071539a26d8566d40e70d201f08e2319901c08696b48e6c1408ff,
  0x4fca12200148007012c100c7913c500459e32812175c015cce3215d09d8e1e400abebf2e1c0002a098d7a2e000a92af268042589d4f8074b0084fc88006101e40c6bec46d00f159296e4931e400aaea4,
  0x2a098d7726800a92ababc042589a274034f80702001b053f480882853370c799ac4f14011678ca0485d709ac2e034085583700c03ec41e400a92ab15cce3218e5742770800abea4aac962689d4f808,
  0x2e0d321c861007d0b1984b0cd26829760455f0e557d1d27400aaeafa901d1103a354b834c060207d46ecb3c4740b09a3e400aaea4abeb304879aec5e010942809a4f40f4a53a1f408480b84f9333e49d,
  0x4100319cf9002af1784e1810372800aaebc0683d69c57579e12f9332504729577002aba92af068440e8c8354570205e1386040cf9002aba92af1e404acc12aeebc69c5e275ac4ac060201d1103a3e4f1,
  0x731de014077c9146bc6e68057244ae320be27400a92ab1a05515c0e2b94f509f2002af1f4954b1de002a4aacf90489d00d201a468044571d5a9201a073000abc9d1e404aeebc3e5771784e72a1001c7d,
  0xabeab01c05049141286d4cc0e8e11e1601a6c4ae21c2e5f9f2002afaac07015d83e6bbaf1ca171a31843d06828689b63f8d233c2c39c24578e814c1544dcc00012176bb3e400abea4aac790109d3e412,
  0x3f82c39c6d169d139c00a92af1a06e4506e002ab3e6b373007015d87285c185a07c9f30f41a0a0fe3482c39dfd002ca0682833ce7078245895e130e7000ae5f82e7cc003e6b325093045f21a5f2002a4,
  0x1d5a003065b121f03c9b4a61e1fc084fdf2002afaacf9acdd801407731fd6a42e39d7e7c9a06bc66460116c0a20553939c00a92af1baca0682833ce7031af19ac44515e03c55091d13942c39c000a2ca,
  0x295b92559398ea54552008013e459172b36d9a20f428588440fd5e3a05302d137f400a86827c8008de7f39c00aaea4abc790109d3e4e7779207cabb171a3294081d13e27400abea44cdde00c6912811,
  0x39e807c802335ff0305bb100f805ac4ac3710c4526962394931342941586050874c186002aba92af27402010a2251364a47d80400294fe250374adff002ab0295b925590083d15ccd38dfe002afaf2bb,
  0xa1621103f2f8db079ff002ab2b9f30b82f21d624c03007814381ff001fe15cae7f400abea4274011e404aeebc729fd7f9860e4403c586002ab1e6bb27401011ca7f6bc7f9a70295b92559398ea54552,
  0x1338e1b1002ab0486e008e6029395455b1680b54a49589591103f3a186002a4abc790109d004e639c0a3aa8056d517ca4954959618121546e16ab300d14454957f4586b9b116da0245ff274007fc3d,
  0x2a4aad5e1e4ae27499014067fd3d0b03403e3b3d09b059211d13b2819e171a37fc00aacfe7f45c19493865ff002a098d797f400abeaba90121b81a0f428619b11284c4615e320440e82e354d6050c8,
  0x455ff002ab0489d264791b8c82b9f315c2e0bc84290020292f56d59924c8002aba92af274847fd3303a0a478552900629000a92afaac9d210121b84a13114460557fd1e856171d05c805ff0021668a01,
  0x4b60e8e4135641e5acd88cc1981400171a368c00aaeaf1e5f3274842b8c8021ff0384c01c1226404855bc679591c09415dfd8142c81400aac9d2656b9255b0384a8c89b865bc1be05002a4abc121545a,
  0x32000a90c8020018141a81c440e8d532000814280f41a320087fc0e1304a004071e4045796d1a03f00cd81f49504d2d81c00abcc8021ff004070489d26479010ae7cc2f2120568c571a070138031f495,
  0x2549b65d4185c8782400abeab3200481e050489d264790741b528f51a41500d391f4957612d82000abea4814127fc0a0384a131dab1c1b0fcd581c00abea404808005ff0384c52ac71101d35605000c8,
  0x761382549b24d414e4001286d58a0800030078de8140032012274991e404816088240a154bb0983961986002afaaea43200481c0681412274991e5b11284c451187694ab1c55054140fd39359d811538,
  0x3a8e6618792b8c801205b28121b89d264fe7f40c6bec44500f1a5ad3b51807015051f4761382549b24d4107000abeaba91861e4ae32004816ca0486e2749982114768551a42c02ac7461fd3541505139,
  0x2b81c020017fc0e1314ab1cbb3c81e955ce06139481df1f41c002af291394e4007d5fa30139002a1a82379725b964b47da03300a4001861e4ae048041baca4e4ea3981c0b57e334a407000abeaba9139,
  0x4106700c7d8523904c1e360d7002af021a3004070b02d320571804e4116619c1e5c4d70ccc8002a4abd3d03c016c40801cc8354f60ccc8002af1101e529ce11c51444c8002afa92ab274790101232186,
  0x15cd70ac1e0c8df33ccd564429263356cc8002a4abc016c40801cd53d83a0e433578fe11cd7002a4abc016c40807079af2bb010c835e555581e11cd5b1cc8002af0201c1e6bb68c0101ebc0103d15c4e,
  0x638422bc00aac0101c4718d3300d21254d7002a4aac0807079aeda369c9d2100101ebc264c834de13503a0983963d8e1d441294cd7045e32000abc016c40807079aeda369c9d21007af099010c817848,
  0x2748400407264040e41f3c8df0ac321095a6449b48474295af35c62598ca134a08849b002a0a855a56800a92afaacc807079af01d06808aeda369c9d21007264be250a57045e35d5e0e4af3c8950aded,
  0x32000296bb729a7250beb28cd3f82d2bc00abc1c1e6bcaec043201a0749b1784e528d76890126c0026caf3201c1e6bc07408aeda33355e0b4d73f89b002a4abeab2bcc807079af01b0741a022bb68da7,
  0x11caaf0af3e47d5295e0f47d002afaac9b07079010afaeda3018f968901184a572abc27473140031f495244be322ca0a0fe0b0e8055134e1d81f400abc06558bb098338142c5ccf5160150523a4b884,
  0x90e633caf002a4abeab688044041c1e6bb135110187daf01d0e8442949b7289d0f4283f9620dd52544e6730d60511a1623a2117b254914dcc8002afaaea4558f10b03534d73028582bc0026c1c1e6bb,
  0xa92ab4bd30009d835538054c8002afaac1c1e4a568abb274990110113511018af69c84250934bd30760154e0af002af688044041c1e6bb135110187daf01d0e84426dca2bc3d0a0c85885014d525c951,
  0xaf17757839100f133c005656b9255b038472bd6d5b8402bc00a92af5664956c0a018440e9c23c8af0001c1e6bcaec9d264a51f4440e81d2bc5d69c84250933207d002a4aacc8014064e1373540b32000,
  0x7a49424cc801000abea4aac7d07079aec5c69c9d2105b26c0472abc264af4bc024793311ccf0e9c23c41d34c2c100447600cb100f2a4c0325f67dd9a29d46520a629800abea48120080ca92a400abea4,
  0x28c121a4111e8757f47d002af2288f4a53aac4790000f68ac40301c0000401000a92ababc041e49d2641caeebc26dca1f40c16c5cb11a703c842bd2f0091e4cc4733c440e81d708f134c400b0cd29829,
  0x794b808480002afaaea4012cd01c8c778089957b2e02e004d30eec12399605c1a1f6c63a41609c031f12c049ff1a6104680e04462689a05a91130c99670b12d8bd51c7d000b22e8bf52c99002ab00d33,
  0x115520080002afaaea4012cd01c8c77808996c10048e2e17b0ec2e658d3068171f555560801f400aaeaf20012032c403c5b1707c2388c1e5a76e496ae44da9403666b8a886302001ad53f614a128cca,
  0x5ac9d27400274360cd7b27400039585aac21057b27400039a2429a50189b00063171ea20000a92af1f404b3407231de0213f994032387caf1582840c18ccab102103de5374132002e0bd8b3bc3003000,
  0x1c08489a5286b405abc29614470f730c3904c338020275cbc29c00ad0563fd605656b5d1750380a1a85d68aa5a889d48dc39ae6d83dbe1d0756a4a66483127400a82635fca600025ad1d8058ff3dd59,
  0x231de0226500c7c0303a09839095adacde5268b91786713d7c69d1057c5604d1d3bc1e5a4801c49d03000aadb6096a5a886a1580a0389b275b570d2048ca727400aac0e029b668aa5a887c231992e12b,
  0xb95f474a708038368a9581745d6332c44d2c9ea10c0c000b62d59b818c72c800abd11464622c4008dea0a8691a428e7edf931ca9000086b42110cdd3bc1329c000e8260e56e27400aaeaf1f404b3407,
  0x202c67a8161c51203000abc0c4f40f012cd01c8c77808994cc00c7c048691a2b3840b15784d0bdea1a400a92af1f404b3407231de0213f994031f12cb040c049ff1a468ace10044a1275fd5f97c0ec27,
  0x2afad6b8ae6b4ac5126946a4cc691f400531ab9aa6b1a400032b5ae2b9ac4042308e1f1ff2b40e03c00abc042307cb3407021de00e651f40c4f4cc0cc0f4a469096b3794b94acf73d9a71d41e1746a,
  0x118fb20000aac0cad6b8ae6b40108e1f0561740e42046565806d16b2009d20000a869f27400a829e20000aac042307c1e40cad6b8ae6b790eb4ac48e1f4623f448119b91585d421b4565605d56b5d07d,
  0xc000a92af032b5ae2b9ade43ad2b10108c2387c69c964fca127430330252e430002a4abeab4f9a258d13759ac04c3b0643c28cd862c300c0004cc6927400aac0cad6b8ae6b790c042387c188806e45f,
  0x1a471164110384668091094a33302f27cfe19c30002ab032b5ae2b969dc6274960b8a31a4000108c1f079032b5ae2b91f4301206a4cc690c000032b5ae2b9adeb40107c200301590a565605ad748b975]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x2580c0001ca92ab032b168eb5ae2b9ad0041f03000d0e258951bdba03000abc0cad6b8ae6b40108c1f0790c00501d992589569dba188581bd0a0c000aac042307c1e40cad6b8ae6b4ac48e0c2b36dcb1,
  0x695b317c90439b812069002af0700eaf1a71e6bb03db41185f69430002af070040380a9c0879b53a70c946b01a0f5e42984403c00072afad1d84a52c2400c00004030040001c1f08c1e40f0c00c00da7,
  0x1a49720db4119a56cc5f2407c015081204b04469002afaac0e4b2b5ade2e55d6b121594207c002af07004a92ab038690c09720db41186c695c817c4b4386900069208836e869002af072a4aac0e6d046,
  0x38694f93f01c30ad129842394b04824cd9719bb17a87284b84ac210c000a92af070694f8074fc0303830284886d046695b317c7c24dc61f6872e12b6b034560300004812c111f400abc1caac0e03030,
  0x147d4290c6bc7c000301a6b5adc5f272bc69c0f2822e6b02803c00072afaac0a4a4891d0924840501cff401af1a400072af02ab1018084a4ff400896bc5f000300c0000c2b1022cb0c000a901cabc04,
  0x1accbb286902c00aac2008ce91a400af2bb6b1ca7f85f002afa92ab0113f47883af1ac0683d790a6110300000f03c00abc1ca903017c69ad00f4fd3a2407c5100703c00a92ab0380a224742492048491,
  0x298210919e3cc630b1d617c00a92ca1a43000004248742240b272bc69c9421dac0683d0a18202c00abeab07004a900f56e495653f5100c244070c0e63a95154a2a6aab7152b58405f20d3002d0219116,
  0x100f56e495640b4a6b1ad53aadc8d27243af1a7aeca5280876b11e0f53332c471781102c00abc04a92ab03c891d09202eb1022108e52c7603032c5e1ad0e1505f6b891628f802c00aac04a901c439a9,
  0x298a0285bb20000a82635e07c002a4ad6b790eb41906b5743a1101d3546b0001c10c453b86b002a40d037060d5574441900018c630001cabc5f4e8a0285bb18c00abea4250916ed3f2845f002af072ab,
  0x22cb02c00072afa92ab02c0f56e495645fb2d2901c014b09024d3f719bb2748846dc00b8a303c00aac6303d5b92559ad06b17d2b0f42f574e317c000106bad6b790c802985f17c00abc1c0113a1f064,
  0xaad2722474478023992f3a8985449d5485f0001caac0402c0fac406022394a1272247417d1e008e60c12f3a8ac61d820a830002abac489271a78509421c154c05f00085211a703c0002c0b0000b03eb1,
  0x1c83d275664956c0e6d046200000101ca92390c00b03c5f015595ae4956c0a0386383c4611c801f023640981d9bb271ef4882225cca17c00aac0a1916d0b0170d4d420000aac891d092484630001c,
  0xa905f02c0f202390801f08ce9008d32316b5651b1dc75af1a70748a2f88c002a4aae390802307ce90085f02c0f2315b925597a11b22c776ec8c0001cabc048e42307c0e6d046404488cd682605e3648c,
  0x3e3917c80230cb23892015599255b0280e6d0461806c406121209024dc66ee871dd22284a6084223c85f000044a1eb0041346e141dc9200004a92af5ad594a00146c771d6bc2983a0a02b3c88e002ab,
  0x108f3254000f4394acf1acaadac0920001cad00f1dc7669da44c48a238000705fad00b03c8c1d8754c48c002aba905fad6b790c3002c0f4788b6ec9728522230005ae498b95b1800007004a92af0c00b,
  0xa86831ac00a864517c0098e46150004cdc30c00002c0b002a407004aac0b03c3017eb4ad46bade4318159230a63288e4791f22cd92744712d1304c951b1164305402c00254400f967254002495859c33,
  0xdd873b87c07408224f04d01527c00a901f1a4690008e0dc952580001095298950001cabea432847735024042d04c5e5544024895002af070dc3682723800aac1ca911e1ec7e205224c4082254023000,
  0xad421090220dd976507e24089490084d015051072b400abc5417eb8ad48e258370d87e37c252a400aac0f27c8b2612f29c00aac040700b1505fae2b5365c62758a1ae8039d1e47c7b230961a4a609022,
  0x11cb5002ab012a4abc9d718d94780b1ed1f1505fae2b52b4921f803489230946702014728fa3dcf511c290d9e05601b2c8000101cabea4298ca07c474090104c5e5544024892002ab4780b1ec5417eb8,
  0x24821088372d4b6021247bc9027400aaea4010374780b1ec5417eb8ad5ca2d81d34d87b28b600004a92af02c5417eb8ad55855446b282e4147c3c814225342d800a9003489237886702014075ca3e958,
  0x4941f1ed8f2e400a92afaac1c0380a0842408837354f2b001d0b95828c461f9bf18c9c7bca9002a45664956c0a0187f1f92229c00aac040700f02c5417eb8ad4a7009d84791f22c7b365c6274a92c881,
  0x29d599255b0380a5ac060140f1505fae2b5365c669ca92e43710c45736c0119bf18c9c7bca9000040726b0c05417eb8ad4953292511c7b7358f0b4b90000e028a92e4a9000049ac301505fae2b5248a6,
  0x640272a4000c14c9a89d002ab02e6b0c05417eb8ad40f27405019595ae4956c0a0398a29ca922c983e1212404b32864640b90900f0001cabc04371901f03c2e4000384712dbd12c000101c02e6b0c09d,
  0x40200b1505fae2b5721ca25867418fa054960018a02e6b0c06ba00e71505fae2b52b4965755a0e8960000b9ac30084ad568ad00004abc1c1f44b6f5c8044461799e23d3a01808400b9000371149a,
  0x484052a400a900b9ac9d628301ae8039c0f2a55d7183a074967887e25800abc1caaea40100f02e6b0c05417eb8ad58a1ae8039cb956e49565324c51e7608f4e80825847570370d018574d3112ca61c96,
  0x6286ba00e74787b2588103ca93649f2d9d8021442d49027c0002e6b2758a0c06ba00e703c5417eb8ad4962a5c60dc452b49f239d82c8960015929d6b9247d8cd5b2b400aac9d628301ae8039c8a24d1e,
  0xa1c5e19000a903a07444354ad002aba900402e6b2758a0c06ba00e71505fae2b54787b27d5d0e81d110d335587022ca27c000700f0dc9f7a49a09c9f002ab012af0dc0b1505fae2b52382110e6b0c09d,
  0xaf15d220830dc431148e5602111d97654810b9c8555ca2c800565605ad7427c00abea42b6bc220834fc960001cabc0402e6b2758a0c06ba00e703c962047d27c06564649255b2b55d5604311ced72011,
  0xabc3f3d4e80a0b6000040fc4006d870fc0002c5417eb8ad415051072d40021c8869cb2002aba900402e6b2758a0c06ba00e703c5417eb8ad464258082c83a0744434de2b288361da721c64000045d49f,
  0x4fc7e20c5eaf033000044aca60f45e002a4abeab010b25d49f1900b9ac9d6280f0c0082d4b6af15d20d3e3e0892e4baaccb8268330b0e45542a17998364860cc00aac2e09ce42e800abcf53a0272e400,
  0xcc6403c0b9ac92575c6178a91fd3a248001900f02c921ec7f2f92b0b8920001cabea4010331900b9ac9d628301ae8039c0f1505fae2b54953a4fca91f8d9248920009524892002afa906403c0b2c833,
  0xd4330001cabc0402c12ac4084046e40cd932c4a1b45bb29336c9a923c0f0000b02c00abea4aac0b9ac3003c9d6286ba00e71903324806020b54787b2d95d2e92b1f88c4f9d8224f72683602c00abc1c,
  0x1c3303c0b7fc0e13012528ca128d97186809c035b47e244974e93c7cc130fd384a876209a40d400012ab03c0b7fc0e13012528ca1280a1fca1281b9365c62a88d1a06e09df300c075b43d068911f0d4,
  0x1d83f0cc006c08b19000abc04aac0f02dff0384c0494a3284a0d46e40cd915ccead0a27b83500004abc1c0cc0f02dff0384c3281201c356c0a2250846913c4050404c6200c7e25d2a0d400abc04aac1c,
  0x1b83710c0301c350ec90225b99ac7b0c1240fc00071fd7bc88271bf0ec00244977f435002af0101caac0f02dff0384c128123294a0cc35190d9718aa1a06e0ec2700d6d1f89125d3a4f0134aab44ecec,
  0x24800012af0703303c6d4e93c0fc0b7fc0a2b40e12812210986913b40503760134106256834084dd248000703710def1b400abc1c03c3f23c8b2293a0fc000100f0cc0b7fc0a2b40e1304a048d971868,
  0x2c000100e1304a0281225011720841b9bf01c632480003c3302dff028ad0384c128922543710dfd0eca10ec000109203c3302dff028ad0384c129c621ca0721bf1a09c569fd0d0950003303c6d249c6,
  0x10c37ae6b8ad6873b4dc01808085092ec150501245d101b0330000402c91250033644f03c0002c0b002ababc1c0100b0480f7fc0a0384c0ccad0fc3b248d9718681b83710c0301ced0d490485f304477,
  0x3710c45239720843f00004072afaaea402eb9ae2b5329c80dc431144e1484f6790e00c8a225d80cd5b92559238215c9d21682e69ced20c084d0150511045c6c0ec00072afa92ab02c4e1484f439d8,
  0x2c84e554950e4b2000d92a494228be2c800a8663684a9000042983b02c5114c50ae6b8ad6ca2f88a3644e268121b89a002a4aac044380231447168a6b29552543926800a82a154c950003710c455bc5a,
  0x7a11e6a583aa89a0000413c507203f000040700b0ec5014c510fc0e13047168a6268b2020320b5d50ec00012a40703b02c5114c50ae6b8ad55b925590fca626808005ff3f0472c8320b5d50fc000100b,
  0xfd5a574340e4a60ec00a92ab02c0f0edc6228930fd5a2684e1499e438027600d4844c576bb0e85e1dc0f002a4abc04aac0f02c3f0ed5a7189322ab9ae2b532dc80e45157412131154cdb20180821eca,
  0x16c3b0000b0fc4e0ecca6785e7195a22c3a0455d1243b00004a92ab02c4e03eb9ae2b50dc331f15b925592382107dd217800a92ab0100b138520fd0e0080d03c51130475703b1682d298b20ec000100b,
  0x281c60ce875280d002a4aac030ec9703c0b14c491390e0080d130472940d0000402c510ec0f364a9280474cdb212400012a4aac0f02c3f0ecd9720a914c5111d33039b256c8f21e495651e004024590e,
  0x4a929034d932ca9280a222c8449c064ed3c008136beca450ae048af03400072af00c3b1f80bae6b8ad40f4a4971380daeda722c0d000040700b1484e034030ec7e03eb9ae2b525d2a0486e020137fd3c,
  0x13cd90eca22800f2a4cb142b9ae2b5af0391003d3c4080053a2b4f222c845282baedaf2bd6d479e807c337e9f82dc33002afa92ab0340b2d0b380d493003300004072a4abc3b03c0bae6b8ad40325c7e,
  0x5c2a34853002a4788b87c41914c00abc04072a4aac3b1e8970340b13cd9288499940832eb9ae2b5b280603ca918802399313a886545528b4420e0e914400a92ab4d9200084900004072a4aaeaf0340b,
  0x2c4f364a212665020cbae6b8ad6ca018200e438574eb37c8e054270dce416c00072af012ab0cc510ec7a25c0d02c4f364a212665020cbae6b8ad6ca22c0f4a4062808c1a48614c390e15d38c8e37998,
  0x188d92108687c3300004abea4aac0d02c4f3643b288a032eb9ae2b50cc971e8499948b018084faca1445316de22e0190f5975755510c2a2e816054a82ccc43194d06400012afaac53760330ec7a25c0d,
  0xabeab0340b13ccb0f0573a5d80cc5003ca9188190491a05855038463643b28ab9ae2b549e3a1f9939948b0201514453000517743e100eb1440098ea00a4273ad7a0e45100004abc190480d02c4f03ca9,
  0xa903306412acc0d02c4f364841414a1540a03ca91883b288a032c0501959469db4ec6d5ac16109903581814c00012a4aac190480d02c4f3643b288cb0f0573a5d80cc53019591916b63833002a40101c,
  0x408b219c5024480590c024008dc0e71448430098f0420e03e8d0f47442a02400a8263a86370384685e3a43650aa24d17256b1253b348d226276a1a6862ca2888b4c409058101453a0541000004abc1c,
  0x4be1549dd81347e2c409020100023798ea103846402a5964476a10d1704d698a00246245e1c0500900237a8663a805c6980e11da8280a2942a893627b280a025207b07a0e57602400038464004d11d0d,
  0x74c151351902c000101caaeaf040190480d02c50ae6b8ad6c713c5732c3c0e4550380f2a4463643b288a0760074ecec460150cc00aac1c01019034550480b13cd90eca203ca9ae6b8ad433acc8b21053,
  0xb07c0ec0027d75566b5adab7ae281ae6ba180330000babc561605901c08464190000b158100000b1600f0000b1640d00004aaeaf02eb9ae2b503c0d13c5032ca91881904810080390e2c715c33468e1,
  0x1c4668682c002a45664956c0e0296b018ca5b44a118a525c7a4884d00004071599255b0396b0182c328a0284aa529c70496d294460b00002d599255b0389f5d56b1984c2955c2849c0b1920b00001031,
  0x9255b0380a27d755ac0668c050b0aa0bc2e32c7c0603435982135294e87f1447d1c46612c9b278165142e000a023d9e1440002eaf5664956c9f5d40668c0522c981ddbc3e4701340002c1c0ec060b04d,
  0x2a5ea195d3108380f8e98c816234f41b4530000baac2e019a36a5599255b0389f5d56b0148f1ec8d2004d0f43c555681286f8c9d30f84d0000b011599255b019a332d7d14a8713400a90040700babd59,
  0x5721aad0a1270180d2ca358ac0594315c0002c1c011599255b0289f5d56b019a36a453554ad7a87119a1a2948d285922984014c00abc0402eaba900668da95664956c0e27d755ac050486e1304a460cb,
  0xec9f5d5595acf10d02137188adabaa045b0000b012afa905714c2c019599255b028ad0ec0e68c512a8f10d15c7f4462723b15c0002c1ca92af14c2c5664956c0e0289f5d4061c4661cc4b1305a694a5,
  0x4d3a0b9a36a48b5664956c0e0296b0143d0f1553ad680484c0e0707a8d37206d0617b0d4570000b07004abd599255b0389f5d40668c0514c574e85b2a82f22c9832dbc690481c053002a4072af14c2c,
  0x917209000abeab0101c02c530cd599255b27d75019a3014806cc6541012440134f08d270f913400abc1c0100b5664956c0668c2e6a44d4e88b15d7d1b6877a8730b80002c1cabeaba9004134064f053,
  0x2a4abc335664956c0e27d75018121304a81d4ab1dbf3c8a110c22634570000b135599255b0380a019a36a43b0b0ad092bc7f44c0b4515f8240000b019a36a49f5d5595aca12719e0fd891c47307821,
  0x601f604600000b072a4abc4d0cd290b9599255b0289f5d56b019a30908b2345716ca10fc5e2b5550ed89078213c8240000b0100668c2c29955254391780002d599255b0280668ebc294ad199ea0b05b,
  0xcc2e14d599255b0380a01929134244f0134a877488970fc600484cb1cbb09000a92af0101caac0b090064f05304c334a9291dd599255b0292225c4d0fc9f5d5a3015101786f194ad1b5bd57155260ac,
  0x16d101dc6f194a76f4a91b067178ad1b5552b03b07d6c37c4213400a901c012af0193c14c134e8240cc2e5664956c0e028050484c81ec7528f22ec221a0b1264dc739c87f01829ca4134000101ca92af,
  0xb8c23055052cb009000072a402eaf134241ec7f019a367866571a90b0340cc2e3c82206071445599255b0380a7e9f52c02e0001caac0b012af090330b8535664956c0a27d755ac0668c054e93c04c4d,
  0x5664956c0e6280a27d75019a30147b1fd9e19a789de769d2729b0303e1212402c0000b072ababea45664956c0e0289f5d40668c050904d1ec7f6a59e0b0711987312c5a6955c44434060d6059372797b,
  0x9255b0286327d755ac062b4a6648400b800a90245664956c0e028060b02e00d2270c759ac3f0b000abc0b0b0245664956c0e0289f5d40668c05240914914470c769b2729d275679bc1cc2e0000baac24,
  0x1bc4d0000babea40b024015599255b028630389f5d40668c034893f70c751dc3f6d26d12a72aee749d44b002af0b024015599255b028630cc0e27d75240914b11c1dc2eaf04c129bf0b8000102401559,
  0x19a31003155453000041342e12c030b024015599255b0286327d755ae326d03f13ca132ebc1004b00004aac0b0b84b00c2c090055664956c0a18c0e27d755ac0668c4a248688c85732c310f83c74d68,
  0x101caac4b5664956c0e1182e00c240cd6b019a30145332c4f19c57404931a97da1dc774d68104530000babc335664956c0a0b0054700e70d2c1dc2418c9f5d40668db49b44a9cabb9d27515c0002c4d,
  0x5d4240164956c0a18d8912c0e1182e00c33019a332c4f15d0124c6a5f6871041e0b4ed0780002c1cabc04aaccb0b80313c57090935f44b5664956c0e118334046a19d6b019a3015d35a04110400abc0b,
  0x555c81a01e0000baac1cabc051cdea1bc2909c2a0ddd33b5d8ac469238060000b014065649f68d6b9257556c0a0382418c2c134536241e07c23555682b43d12073528050000b0101cabc535656b0b09f,
  0x2ac340840737500450150fc352847a4882c002ab012a4554230f1ea6a6b1ad0e92ac3401c6e720640d57e2847a48824002af7a9a9acc8b07821b1c38596b5ae6b808c00aaea4011ea748d35ec1d06035,
  0x513e1b8e20242265c0600237a8663a822708039038476a0464340a95ac494ea5966ca0255488834234895e4dd1e815488090000baac1c016afa91cf0186f1cc0e1200a08d4253c245544a425ea0797e,
  0x22d294e9a00447e20415194e22ac2265c22002ab02c0573c0e1984c3fd5514026254090000baac1ca92af014040394273c0a6a4481cc6f7a9090182353c3c554240b08a23c8b4a53a1f5a01f88102015,
  0x84dc0840001a8708822002a4aac0502c06421d8ad00e5080a6a54f554121304a7a909058220797e2ac3408438194e179d5c0547b18c23711bf21422002a40d47a48823002af0700b0583c762b42288f,
  0x15858155ff254080e114128c55840907809002a0a6c1e00237a680900005abeab0280e73c06422b4760097a9090881e0a42a350f6074153ac06002aba91a9084d3075550484cacc1e22c1e0001cabc34,
  0x1c1e002ab0140b03ab4ad508ae0481beb95941e0000babea40bc3107c58066ca3c6b1ad4390e2b8ae5ff59c090000601800072aba92af02c0616456025551003d0e4f174807020b10180002ea4abc06,
  0x424ca0581834423000050700e02822af02b5b04642ca513c9100c22000041e8a149422002af02eab01404020070380a8e5ce3fe6b0486a1990f0c1104201604d254985108400abc060242f07c1eb28df,
  0x4410804c220fc035c04608c244ac2e8051f8ea15228770ad7e0880002c051c40e0282c21482210a5884631ed8b0b80098ea11304767c83674503fc2c002a4010052b418af0d620c164d424002ab0140a,
  0x380a2b418358164244c142bc00d7020c971b201856ce2289062d451ec77490160001cabea4370f10282108ab32ec500fd4a0613977de21f8210001cabea402c04aac053c421370083c8070380a0486a,
  0x25c912a4a513c122ec22002aba92af0141c0100b084653fcdc3c40801c161bd080380a0fc234ac032ed701306c42ca904c90061c31dd2daee6c6f816002ab471244847b0600002ea4aac05abc6f42065,
  0x180001404aac0babea40181f0c42f0240a0381e0e0423c407020f20c816ad2b5422b8120731beb9acd4a590ad12910af0132147747c0600016058000100502c21194ff0582200d7b19c942a41600004,
  0x34c090f40e1745c0f8173ad580544c129180580002c1cabeaba900a019a3022b1b285d171d4024203c4d305c090001caaea4abc0b0185d171d4029a3022b1b28613783e05cdf34dd8b1c9b1cc0900006,
  0x2ab016a46111e07800072af0100b016a40243c0f40e0280668c08ac5ca170a917501184201a5d818c167c23b2444a0fdc8af07320d728e9340a8143d0160000ba92ababc6976020019a3022b1b280a,
  0xabc040140baac0668eb10201636c0909ce00503d039ca170a9b285d4063b12abc0800328c3f250210000402c0568c08ac5ca170a9244834d0200000402c090f40a019a3022b17285c2a6cab38740781f,
  0x8160000baaeaf019a3022b1b285d1700a038090f41607c210f822760eb3401505d581304a460090000b012afaac090f03d0380668c08ac5ca170a9b28611749b3b073055c8460942444a28c220001c,
  0x7c00abc040140baac1c68c08ac5ca170a917501185336c8a1270880fdc84a13400c731ec152412144c0205c00abc0402ea402458019a3022b17285c2a45d15403450912404a7223c4cc730e042831d9,
  0xb0185c05abc560175481f398ea544160001c0100babea402458019a3022b17285c2a45d4046307c034f8500fc77468940512307c000100ba90091600668c08ac5ca170a9240208f0140e03e0d8f4,
  0x19a3022b172aca172ce08420725cb08000072a402c0468c08ac5ca170a922ace0541444d411cc91720210000b011a3022b1728614cdb207c000100502c1c68c08ac5ca170a127088721341cc1544c17,
  0x1293300eb17285c2a490b2aaa2b81e20d837a01e0001cabc0402ea4059d8019a3022b17285c2a6ca17501af15805c1f62820084751dc3f2fab31f4340f1d905c001ac1ea00e70840002eaf016bc059d8,
  0x32c090000babea4019a3020091003d0e4f1018000100ba92af01409019a3022b17285c2a45d059d81a41715403450901281f07ace1ede64a03e20d8c02400012a402eaf016ab05c0915406175a302114,
  0x2b51529871191ea528aa00400a92ab0240e274c59cc029c50e9b45207c000240ba92af01804048681b808005a32b51529872191ea528aa0780002c09072af68c5c1744eac50105c000246e0580001804,
  0x700baac05421d8ad00a078a5228915f4a60dc5a2b41d740710a50978c1570d2d9b022002a4abc040181e00514118a508091254a60e821000060101cabca52297d2a82d75020002a4abc0602c0402001,
  0x212808c000180405c0b0744400c7b61d3370c219b1be07c0005c0320c18060000140baac0401a752081e07c211586a6f80a422b4760221946643d10054ad060a67a8751f87c0302d22d7d0600001006,
  0x4c42d2897d07c0002c1caac0505c1800c440e81d07c234cc22084901586a49d08ad01f002ab0141702c1f00d337c821a00561a9be39d08088adad1d843d2d0542200006012a4abc05609870a08d3cab1,
  0x307b61d337c9c31e077a026c1f4e76f90e2b401879d84d06c44015004000100605ea4aac1f00c972981d0e844060234cc771f40c4380c0000b05c1c014040181800c1e07ca62447e295271f066ad1ea,
  0x1006a90050700113c1e1507b9ac5f0c09dae18aad46ba00e7030a61f922020b6055021181807c0002c05abd034005606000018041101d61c0c000060100ba92af0140905eab078030601f25ca61101d,
  0x3c81b020f106c000100606828608240000401aaf016ab0857d08824842b3ad0e30880002c05aac171586a421cf7602974c24000040181cabc215f4aa0c82d1f0ed226b1022cb088000708b1e42100009,
  0x7422039cf0c82d1f0ed74089ac40811a1106800abc0b164566d94a19822000090140401aaf02c1f0044f19c221dc850901b8e98216456075b65286606c00026afa901f0044f19c2221477090260ac23,
  0x181a07c0119c1e13c1b6e8215f5822081d0942208c1d00017aaeaf07005039cf0c82d3b5d0ac4081181808c0001006a901c0157d0e8cc115e2394020740002417aac0401aaf0700507c215f40113c1a,
  0x13c1f0857d068280982b0a4f2ac4080601b038ff118010000b164565cc1b000090180baac050101cabc1b07c215f40113c1e0681d4cdf270e809b4e76f8d2080aa0c82d118233b419ac4180680002404,
  0x86425002aba9017438240000913c23002af071010880002c730800002c6607c000041a07475250a10780c5280c000042a81e000176781d000176a41a00017aec180000100400016afa90060100900467,
  0x4019058180680c0982d0a0020747a25ca21240c0001f0802268023214770902a00802002ab0151e0a800018045f428000060107c0980000410064160600f0301f0802208c03090907602503000aac17,
  0x3a94e0ac320ac000100661c2b000175542a0001006416034010600cac6b506ab707e4307422030000887a0a822000170882200263a8637a822293a4d20c7a675209725996a5b08800abc1c4441a00001,
  0x203010064160a9580b42822c8a6801a0000c0401905abc03c0d0ac060741f0802e0685a08eb10a024008937602500800abdb60b80001804298060000c0401905abc0a87a25ca108803124e608ca2,
  0xb54a06c2411429ac4250b9d82ec2b08c02002afb1c2e00005070e509400abddc090000681f0081003c0d22c8a23c21714240447e20486ac403094237602b00800abd040ac000141c4c425002af88024,
  0x28911d40303c09052bc040a103c00a9122040000246802400a912303c000080a0280000828078270380e002ab0141773c0e0000505eab4240d000020380c0000d03c10064160302a0681f0082807832,
  0x5601502c1a02c00aac174401a0000b1940b00017016ab420190000b1a8110000e0a00f528260dc0f0000203828034012240f0183710c11040190201603c0003002af158214466fc19002af070ed04000,
  0x3c100a83b044340187e00c230480b0000c008120544604800014ff054000150004800a90f40440004816040000b43703c0f000177a80f0001cabd3a038000080d004280380f048110a8190c82d76010,
  0x741808802000170142c014000040202c0b0000505eab8540b0000c0080102c1f0804c5600d0aabcad02d0542808c8a00c0e20c01000058040e000054280d000020040d02c8b2288f0842603ab102014,
  0x14000180904c06000060200101c0a01800aad38028000240701c00014100240000c0b208080000302c83018000180300c000140901800004020280b060222140625805000020300b0040aac40801410,
  0x20040503c010000109801000020a00200002014030080005c5100c00018010080300800070044f0030000100c91004000140107401000050304c]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2.refute 10 10 1023 63 1002 73 0x30000000000000006a0000000000000000a000000d88000000620000001a80000006200000018800000062000000da80000000000000000000000062000000000000000000000000000000006200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065df7de50000000000000006a000000da80000036a000000da80000036a000000da80000006a030f0000000000000000000000000000000000000000000060400000063917ff00877084bff3e0042a20ae20d719001042508ebac3f0000a753c638600000000000000000000000000000000000000000000000000000000000000000000000000042020002800000000000000003074886bff7dffff00a0000040080056216fd3776fff5c20fef8458fffc30200440eb000ffffffbffff000efb77fff6f8000efff7ffffef000000000000000001214840a3a00c10000000000000000000000000000000002306800611f50000000000000000000000000000000000000000000000000000000000000000000008008000000000000000000000000000000000000000000000006800082001812000000000000000000000000000000000082000000000fffffffffffe00ff7ffffffffe00fffffffffffe00e5c200130085ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
