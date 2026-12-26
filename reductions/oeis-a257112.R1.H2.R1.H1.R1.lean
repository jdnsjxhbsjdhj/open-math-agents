import OMAReductions.R_oeis_a257112_R1_H2_R1

-- Credit: @GTXFerrari

/-!
# Prime positions in the coprime spiral

Isolate a finite initial check and a sufficient condition on the
earlier cells around a finite set S of positions. The second condition
compares the size of S to a union of sets of possible smaller rivals.
It can be used with a single position when the union is empty.

For a fixed prime p, use positions with all earlier axial distance-two
values divisible by p and no earlier side or knight value divisible
by p. If p never appears, every such position spends a different
unused number m below p. Since m is coprime to p, it has to meet even
the cofactors after we divide each axial value by p. The rival count
ignores side and knight restrictions entirely.

No global non-stalling or injectivity assumption is needed. The local
divisibility conditions alone ensure an admissible candidate exists at
each position in S if p is missing.
-/

namespace OMA.R_oeis_a257112_R1_H2_R1_H1_R1
open OMA.S_oeis_a257112 OMA.R_oeis_a257112_R1 Finset
open scoped Classical

/-- Small primes, with an explicit index bound. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ≤ p → p ≤ 31 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 296 ∧ a n = p

/-- Find more positions than distinct available smaller rivals. Position
indices k are zero-based, so the previous value at index j is a (j+1). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → ∃ S : Finset ℕ,
    (∀ k ∈ S, 23 ≤ k ∧ ∀ j < k,
      let d := pos j - pos k
      ((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) → p ∣ a (j+1)) ∧
      (d.1.natAbs + d.2.natAbs = 1 ∨ (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨
        (d.1.natAbs = 2 ∧ d.2.natAbs = 1) → ¬p ∣ a (j+1))) ∧
    ((Ico 10 p).filter (fun m => ∃ k ∈ S, m ∉ tab k ∧ ∀ j < k,
      let d := pos j - pos k
      (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) →
        ¬m.Coprime (a (j+1) / p))).card < S.card

private theorem earlier {j k : ℕ} (h : j < k) : (tab k).getD j 0 = a (j+1) := by
  rw [tab_getD_of_le (Nat.succ_le_of_lt h) (Nat.lt_succ_self j),tab_getD_self,a_succ]

private theorem in_prefix (k m : ℕ) : m ∈ tab k ↔ ∃ j < k, a (j+1) = m := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp h
    refine ⟨j,by simpa [tab_length] using hj,?_⟩
    rw [← earlier (k := k) (by simpa [tab_length] using hj),List.getD_eq_getElem _ _ hj,e]
  · rintro ⟨j,hj,rfl⟩
    have h : j < (tab k).length := by simpa [tab_length] using hj
    exact List.mem_iff_getElem.mpr ⟨j,h,(List.getD_eq_getElem _ _ h).symm.trans (earlier hj)⟩

private theorem independent {p v : ℕ} (hp : p.Prime) (h : ¬p ∣ v) :
    ¬ StrictConn p v := by
  rintro ⟨_,hv,inc⟩
  rw [hp.primeFactors] at inc
  rcases inc with i|i
  · exact h (Nat.dvd_of_mem_primeFactors (i (mem_singleton_self p)))
  · have nz : v.primeFactors ≠ ∅ := by
      rw [Ne,Nat.primeFactors_eq_empty]
      omega
    obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr nz
    rw [← mem_singleton.mp (i hq)] at h
    exact h (Nat.dvd_of_mem_primeFactors hq)

private theorem seed (m : ℕ) : (0 < m ∧ ∀ j, initVal j ≠ m) ↔ 10 ≤ m := by
  constructor
  · rintro ⟨_,h⟩
    have f : ∀ a < 10, 0 < a → ∃ j < 23, initVal j = a := by decide
    by_contra! hm
    obtain ⟨j,_,e⟩ := f m hm (by omega)
    exact h j e
  · intro h
    refine ⟨by omega,?_⟩
    intro j
    simp only [initVal]
    split_ifs <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a257112_R1_H2_R1.H1 := by
  intro small cover p hp lo
  by_cases h : p ≤ 31
  · obtain ⟨n,hn,_,eq⟩ := small p hp lo h
    exact ⟨n,hn,eq⟩
  obtain ⟨S,good,fewer⟩ := cover p hp (by omega)
  by_contra missing
  have rival (k : ℕ) (hk : k ∈ S) :
      (10 ≤ a (k+1) ∧ a (k+1) < p) ∧ a (k+1) ∉ tab k ∧
      ∀ j < k, let d := pos j - pos k
        (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) →
          ¬(a (k+1)).Coprime (a (j+1) / p) := by
    obtain ⟨late,place⟩ := good k hk
    have noSeed : initVal k = 0 := by
      by_contra e
      exact (Nat.not_lt.mpr late) (lt_of_initVal e)
    let C := {m : ℕ | 0 < m ∧ m ∉ tab k ∧ (∀ j, initVal j ≠ m) ∧ Ok (tab k) m}
    have permit : p ∈ C := by
      refine ⟨hp.pos,?_,((seed p).mpr lo).2,?_⟩
      · intro mem
        obtain ⟨j,_,eq⟩ := (in_prefix k p).mp mem
        exact missing ⟨j+1,by omega,eq⟩
      intro j _ occ
      rw [tab_length] at occ ⊢
      have hj : j < k := occ.elim id (fun a => lt_of_lt_of_le (lt_of_initVal a) late)
      have value : val (tab k) j = a (j+1) := by
        rw [OMA.S_oeis_a257112.val,if_pos (by simpa [tab_length] using hj),earlier hj]
      rw [value]
      obtain ⟨ax,avoid⟩ := place j hj
      exact ⟨fun b => hp.coprime_iff_not_dvd.mpr (avoid (.inl b)),
        fun b c => hp.coprime_iff_not_dvd.mp c (ax b),
        fun b => independent hp (avoid (.inr b))⟩
    have chose : a (k+1) = sInf C := by
      rw [a_succ,next,tab_length,if_neg (by simp [noSeed])]
    have mem : a (k+1) ∈ C := chose.symm ▸ Nat.sInf_mem ⟨p,permit⟩
    have lower := (seed _).mp ⟨mem.1,mem.2.2.1⟩
    have strict : a (k+1) < p := lt_of_le_of_ne (chose.le.trans (Nat.sInf_le permit))
      (fun eq => missing ⟨k+1,by omega,eq⟩)
    refine ⟨⟨lower,strict⟩,mem.2.1,?_⟩
    intro j hj d ax
    have ok := mem.2.2.2 j (by rw [tab_length]; omega) (.inl (by rwa [tab_length]))
    have value : val (tab k) j = a (j+1) := by
      rw [OMA.S_oeis_a257112.val,if_pos (by simpa [tab_length] using hj),earlier hj]
    rw [tab_length,value] at ok
    have cop : (a (k+1)).Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun div => strict.not_ge (Nat.le_of_dvd mem.1 div))).symm
    intro c
    have back := cop.mul_right c
    rw [Nat.mul_div_cancel' ((place j hj).1 ax)] at back
    exact ok.2.1 ax back
  have distinct (i j) (_hi : i ∈ S) (hj : j ∈ S) (ij : i < j) : a (i+1) ≠ a (j+1) := by
    intro eq
    exact (rival j hj).2.1 ((in_prefix j _).mpr ⟨i,ij,eq⟩)
  refine fewer.not_ge (card_le_card_of_injOn (fun i => a (i+1)) ?_ ?_)
  · intro i hi
    obtain ⟨b,fresh,hits⟩ := rival i hi
    exact mem_filter.mpr ⟨mem_Ico.mpr b,i,hi,fresh,hits⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with l|r|l
    · exact (distinct i j hi hj l e).elim
    · exact r
    · exact (distinct j i hj hi l e.symm).elim

end OMA.R_oeis_a257112_R1_H2_R1_H1_R1
