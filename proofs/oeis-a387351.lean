import OMAStatements.S_oeis_a387351
import Mathlib.Tactic

-- Shorter proof of A387351
-- Credit: @pmcao (original solution)
-- Credit: @StarrySky123123 (interval argument and gap exclusions)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a387351.lean
-- Source: https://oeis.org/A387351
-- Source: https://oeis.org/A387348

open OMA.S_oeis_a387351

lemma ps : phi ^ 2 = phi + 1 := by
  unfold phi; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma pb : (1618 : ℝ) / 1000 < phi ∧ phi < 1619 / 1000 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have := Real.sqrt_nonneg 5
  unfold phi; constructor <;> nlinarith

lemma hi (n m : ℤ) (h0 : 0 ≤ (n : ℝ) * phi - m) (h1 : (n : ℝ) * phi - m < 1) :
    hit n ↔ phi / 2 ≤ (n : ℝ) * phi - m := by
  obtain ⟨pl, pu⟩ := pb
  have fm : ⌊(n : ℝ) * phi⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have k : ((m : ℝ) + n) * phi = 2 * m + n + ((n : ℝ) * phi - m) * (2 - phi) := by
    linear_combination (n : ℝ) * ps
  unfold hit difference; dsimp only; rw [fm]
  by_cases ha : (n : ℝ) * phi - m < phi / 2
  · have fa : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n - 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [fa]
    have fl : ⌊((m + n - 1 : ℤ) : ℝ) * phi + 1 / 2⌋ < 2 * m + n :=
      Int.floor_lt.mpr (by push_cast; nlinarith [ps])
    exact ⟨by omega, fun h => by linarith⟩
  · have fa : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have f : ⌊((m + n : ℤ) : ℝ) * phi + 1 / 2⌋ = 2 * m + n :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> nlinarith [ps])
    rw [fa, f]; exact ⟨fun _ => le_of_not_gt ha, fun _ => by omega⟩

lemma window (n : ℤ) : hit n ↔ ∃ m : ℤ,
    phi/2 ≤ n*phi-m ∧ n*phi-m < 1 := by
  constructor
  · intro h
    have b : (n:ℝ)*phi - ⌊(n:ℝ)*phi⌋ < 1 := Int.fract_lt_one _
    exact ⟨_,(hi _ _ (sub_nonneg.mpr (Int.floor_le _)) b).mp h,b⟩
  · rintro ⟨m,l,u⟩
    exact (hi _ m (by linarith [pb.1]) u).mpr l

theorem OMA.solution : type_of% @OMA.S_oeis_a387351.main := by
  obtain ⟨pl,pu⟩ := pb
  have gap : gaps = ({3,5,8} : Set ℤ) := by
    ext d
    constructor
    · rintro ⟨n,_,h,hd,hf,min⟩
      obtain ⟨m,l,u⟩ := (window n).mp h
      have last : d≤8 := by
        by_contra! b
        have ban (e j : ℤ) (he : 0<e) (hb : e≤8) :
            ¬(phi/2 ≤ ((n:ℝ)+e)*phi-((m:ℝ)+j) ∧ ((n:ℝ)+e)*phi-((m:ℝ)+j)<1) := by
          intro t
          exact min e he (by omega) ((window _).mpr ⟨m+j,by push_cast;exact t⟩)
        by_cases a : phi/2 ≤ ((n:ℝ)+3)*phi-(m+5)
        · apply ban 3 5 (by decide) (by decide); norm_num; constructor <;> linarith
        by_cases c : ((n:ℝ)+5)*phi-(m+8)<1
        · apply ban 5 8 (by decide) (by decide); norm_num; constructor <;> linarith
        apply ban 8 13 (by decide) (by decide); norm_num; constructor <;> linarith
      obtain ⟨k,x,y⟩ := (window _).mp hf
      push_cast at x y
      have b : 1618*d-191 < 1000*(k-m) ∧ 1000*(k-m)<1619*d+191 := by
        have z : (0:ℝ)<d := by exact_mod_cast hd
        have r : (1618:ℝ)*d-191 < (1000:ℝ)*(k-m) ∧ (1000:ℝ)*(k-m)<1619*d+191 := by
          constructor <;> nlinarith
        exact_mod_cast r
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      interval_cases d <;> omega
    · have pos (n m : ℤ) (w : phi/2 ≤ n*phi-m ∧ n*phi-m<1) : hit n := (window n).mpr ⟨m,w⟩
      have small (i : ℤ) (h : hit i) (hi : 0 < i) :
          ∃ j : ℤ, 1618*i-1000<1000*j ∧ 1000*j<1619*i-809 := by
        obtain ⟨j,a,b⟩ := (window i).mp h
        have z : (0:ℝ) < i := by exact_mod_cast hi
        have r : (1618:ℝ)*i-1000<(1000:ℝ)*j ∧ (1000:ℝ)*j<1619*i-809 := by
          constructor <;> nlinarith
        exact ⟨j,by exact_mod_cast r⟩
      rintro (rfl|rfl|rfl)
      all_goals first
        | refine ⟨21,by decide,pos 21 33 ?_,by decide,pos 24 38 ?_,?_⟩
        | refine ⟨3,by decide,pos 3 4 ?_,by decide,pos 8 12 ?_,?_⟩
        | refine ⟨8,by decide,pos 8 12 ?_,by decide,pos 16 25 ?_,?_⟩
      all_goals first
        | constructor <;> norm_num <;> linarith
        | intro i a b h; obtain ⟨j,c⟩ := small _ h (by omega);interval_cases i <;> omega
  rw [gap];simp
