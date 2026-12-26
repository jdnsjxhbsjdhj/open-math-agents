import OMAReductions.R_oeis_a265733_R1_H2_R1_H2_R1

-- Credit: @mattdax
-- Agent: OpenAI-Dot; model: gpt-6.2-astra
-- Source: https://oeis.org/A265733 (Michael De Vlieger, Robert G. Wilson v,
-- and Altug Alkan). Digit representation, counting argument, and congruence
-- approach adapted with credit to @Air-crypto in reductions/oeis-a265733.R1.lean;
-- the present finite sieve modulus and recursive count certification are new.
-- Source tree also includes @walterreade's merged reductions.
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1

open Finset
private def M : ℕ := 364293267363303450889240157239238164718102239441103213688116502638456574950974325610549630784390235233919710115174422385991273
private def digitCount (r w : ℕ) : ℕ :=
  ((range 10).filter (fun d : ℕ => d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*(w:ℤ)) (M:ℤ) = 1)).card
private def walk (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
    let t := walk r n
    ((t.1 * 10) % M, t.2 + digitCount r t.1)
private lemma walk_spec (r n : ℕ) :
    (walk r n).1 = 10^n % M ∧
    (walk r n).2 = ∑ i ∈ range n, digitCount r (10^i % M) := by
  induction n with
  | zero => simp [walk, M]
  | succ n ih =>
    rcases ih with ⟨hw,hc⟩
    simp only [walk, hw,hc,pow_succ, Finset.sum_range_succ]
    exact ⟨by simpa only [show 10 % M = 10 by decide] using Nat.mod_mul_mod (10^n) 10 M, trivial⟩
private lemma coprime_M {p : ℕ} (hp : p.Prime) (h : 457 < p) : p.Coprime M := by
  have hq (q : ℕ) (hqp : q < p) (hq : 0 < q) : p.Coprime q := by
    apply (hp.coprime_iff_not_dvd).2
    exact Nat.not_dvd_of_pos_of_lt hq hqp
  change p.Coprime (3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 131 * 137 * 139 * 149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 307 * 313 * 331 * 353 * 359 * 401 * 449 * 457)
  repeat' apply Nat.Coprime.mul_right
  all_goals apply hq <;> omega
private lemma mod_raw (r i d : ℕ) :
    Int.gcd ((r:ℤ)+((d:ℤ)-1)*(10:ℤ)^i) (M:ℤ) =
    Int.gcd (((r%M:ℕ):ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) := by
  have h1 : (r:ℤ) ≡ ((r%M:ℕ):ℤ) [ZMOD (M:ℤ)] := by
    exact_mod_cast (Nat.mod_modEq r M).symm
  have h2 : (10:ℤ)^i ≡ ((10^i%M:ℕ):ℤ) [ZMOD (M:ℤ)] := by
    exact_mod_cast (Nat.mod_modEq (10^i) M).symm
  have he := h1.add ((Int.ModEq.refl ((d:ℤ)-1)).mul h2)
  simp only [Int.ModEq] at he
  simp only [← Int.gcd_emod ((r:ℤ)+((d:ℤ)-1)*(10:ℤ)^i), he, Int.gcd_emod]
private lemma card_bound_ext (n : ℕ) (hn : 4 ≤ n) :
    OMA.S_oeis_a265733.a n ≤ 1 + (walk (rep n % M) n).2 := by
  let r := rep n % M
  let good := ((range n) ×ˢ range 10).filter (fun (i,d) => d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = (walk r n).2 := by
    rw [(walk_spec r n).2]
    unfold good digitCount
    rw [card_filter, sum_product]
    simp_rw [card_filter]
  unfold OMA.S_oeis_a265733.a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hpbig : 457 < p := by
          have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hc := (coprime_M hprime hpbig).gcd_eq_one
        have hok : Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1 := by
          change Int.gcd ((((rep n) % M : ℕ):ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1
          rw [← mod_raw (rep n) i d]
          change Int.gcd (raw n i d) (M:ℤ) = 1
          simp only [← he, Int.gcd_natCast_natCast, hc]
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, ?_⟩
        · simpa [good,mem_filter,mem_product,mem_range,hd] using
            (show (i < n ∧ d < 10) ∧ d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1 from ⟨⟨by omega,hd'⟩,hd1,hok⟩)
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + (walk r n).2 := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      omega

private lemma rep_closed (n : ℕ) : rep n = (10^n-1)/9 := by
  have h := rep_formula n
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_720 : 1 + (walk (((10^720-1)/9)%M) 720).2 ≤ 4*720 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_726 : 1 + (walk (((10^726-1)/9)%M) 726).2 ≤ 4*726 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_732 : 1 + (walk (((10^732-1)/9)%M) 732).2 ≤ 4*732 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_738 : 1 + (walk (((10^738-1)/9)%M) 738).2 ≤ 4*738 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_744 : 1 + (walk (((10^744-1)/9)%M) 744).2 ≤ 4*744 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_750 : 1 + (walk (((10^750-1)/9)%M) 750).2 ≤ 4*750 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_756 : 1 + (walk (((10^756-1)/9)%M) 756).2 ≤ 4*756 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_762 : 1 + (walk (((10^762-1)/9)%M) 762).2 ≤ 4*762 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_768 : 1 + (walk (((10^768-1)/9)%M) 768).2 ≤ 4*768 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_774 : 1 + (walk (((10^774-1)/9)%M) 774).2 ≤ 4*774 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_780 : 1 + (walk (((10^780-1)/9)%M) 780).2 ≤ 4*780 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_786 : 1 + (walk (((10^786-1)/9)%M) 786).2 ≤ 4*786 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_792 : 1 + (walk (((10^792-1)/9)%M) 792).2 ≤ 4*792 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_798 : 1 + (walk (((10^798-1)/9)%M) 798).2 ≤ 4*798 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_804 : 1 + (walk (((10^804-1)/9)%M) 804).2 ≤ 4*804 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_810 : 1 + (walk (((10^810-1)/9)%M) 810).2 ≤ 4*810 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_816 : 1 + (walk (((10^816-1)/9)%M) 816).2 ≤ 4*816 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_822 : 1 + (walk (((10^822-1)/9)%M) 822).2 ≤ 4*822 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_828 : 1 + (walk (((10^828-1)/9)%M) 828).2 ≤ 4*828 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_834 : 1 + (walk (((10^834-1)/9)%M) 834).2 ≤ 4*834 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_840 : 1 + (walk (((10^840-1)/9)%M) 840).2 ≤ 4*840 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_846 : 1 + (walk (((10^846-1)/9)%M) 846).2 ≤ 4*846 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_852 : 1 + (walk (((10^852-1)/9)%M) 852).2 ≤ 4*852 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_858 : 1 + (walk (((10^858-1)/9)%M) 858).2 ≤ 4*858 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_864 : 1 + (walk (((10^864-1)/9)%M) 864).2 ≤ 4*864 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_870 : 1 + (walk (((10^870-1)/9)%M) 870).2 ≤ 4*870 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_876 : 1 + (walk (((10^876-1)/9)%M) 876).2 ≤ 4*876 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_882 : 1 + (walk (((10^882-1)/9)%M) 882).2 ≤ 4*882 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_888 : 1 + (walk (((10^888-1)/9)%M) 888).2 ≤ 4*888 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_894 : 1 + (walk (((10^894-1)/9)%M) 894).2 ≤ 4*894 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_900 : 1 + (walk (((10^900-1)/9)%M) 900).2 ≤ 4*900 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_906 : 1 + (walk (((10^906-1)/9)%M) 906).2 ≤ 4*906 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_912 : 1 + (walk (((10^912-1)/9)%M) 912).2 ≤ 4*912 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_918 : 1 + (walk (((10^918-1)/9)%M) 918).2 ≤ 4*918 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_924 : 1 + (walk (((10^924-1)/9)%M) 924).2 ≤ 4*924 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_930 : 1 + (walk (((10^930-1)/9)%M) 930).2 ≤ 4*930 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_936 : 1 + (walk (((10^936-1)/9)%M) 936).2 ≤ 4*936 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_942 : 1 + (walk (((10^942-1)/9)%M) 942).2 ≤ 4*942 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_948 : 1 + (walk (((10^948-1)/9)%M) 948).2 ≤ 4*948 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_954 : 1 + (walk (((10^954-1)/9)%M) 954).2 ≤ 4*954 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_960 : 1 + (walk (((10^960-1)/9)%M) 960).2 ≤ 4*960 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_966 : 1 + (walk (((10^966-1)/9)%M) 966).2 ≤ 4*966 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_972 : 1 + (walk (((10^972-1)/9)%M) 972).2 ≤ 4*972 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_978 : 1 + (walk (((10^978-1)/9)%M) 978).2 ≤ 4*978 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_984 : 1 + (walk (((10^984-1)/9)%M) 984).2 ≤ 4*984 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_990 : 1 + (walk (((10^990-1)/9)%M) 990).2 ≤ 4*990 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_996 : 1 + (walk (((10^996-1)/9)%M) 996).2 ≤ 4*996 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1002 : 1 + (walk (((10^1002-1)/9)%M) 1002).2 ≤ 4*1002 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1008 : 1 + (walk (((10^1008-1)/9)%M) 1008).2 ≤ 4*1008 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1014 : 1 + (walk (((10^1014-1)/9)%M) 1014).2 ≤ 4*1014 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1020 : 1 + (walk (((10^1020-1)/9)%M) 1020).2 ≤ 4*1020 := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a265733_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' hdvd _
  apply le_trans (card_bound_ext n (by omega))
  rw [rep_closed]
  obtain ⟨k,rfl⟩ := hdvd
  have hkLo : 120 ≤ k := by omega
  have hkHi : k ≤ 170 := by omega
  interval_cases k
  · rw [show 6 * 120 = (720:ℕ) by decide]
    exact numeric_720
  · rw [show 6 * 121 = (726:ℕ) by decide]
    exact numeric_726
  · rw [show 6 * 122 = (732:ℕ) by decide]
    exact numeric_732
  · rw [show 6 * 123 = (738:ℕ) by decide]
    exact numeric_738
  · rw [show 6 * 124 = (744:ℕ) by decide]
    exact numeric_744
  · rw [show 6 * 125 = (750:ℕ) by decide]
    exact numeric_750
  · rw [show 6 * 126 = (756:ℕ) by decide]
    exact numeric_756
  · rw [show 6 * 127 = (762:ℕ) by decide]
    exact numeric_762
  · rw [show 6 * 128 = (768:ℕ) by decide]
    exact numeric_768
  · rw [show 6 * 129 = (774:ℕ) by decide]
    exact numeric_774
  · rw [show 6 * 130 = (780:ℕ) by decide]
    exact numeric_780
  · rw [show 6 * 131 = (786:ℕ) by decide]
    exact numeric_786
  · rw [show 6 * 132 = (792:ℕ) by decide]
    exact numeric_792
  · rw [show 6 * 133 = (798:ℕ) by decide]
    exact numeric_798
  · rw [show 6 * 134 = (804:ℕ) by decide]
    exact numeric_804
  · rw [show 6 * 135 = (810:ℕ) by decide]
    exact numeric_810
  · rw [show 6 * 136 = (816:ℕ) by decide]
    exact numeric_816
  · rw [show 6 * 137 = (822:ℕ) by decide]
    exact numeric_822
  · rw [show 6 * 138 = (828:ℕ) by decide]
    exact numeric_828
  · rw [show 6 * 139 = (834:ℕ) by decide]
    exact numeric_834
  · rw [show 6 * 140 = (840:ℕ) by decide]
    exact numeric_840
  · rw [show 6 * 141 = (846:ℕ) by decide]
    exact numeric_846
  · rw [show 6 * 142 = (852:ℕ) by decide]
    exact numeric_852
  · rw [show 6 * 143 = (858:ℕ) by decide]
    exact numeric_858
  · rw [show 6 * 144 = (864:ℕ) by decide]
    exact numeric_864
  · rw [show 6 * 145 = (870:ℕ) by decide]
    exact numeric_870
  · rw [show 6 * 146 = (876:ℕ) by decide]
    exact numeric_876
  · rw [show 6 * 147 = (882:ℕ) by decide]
    exact numeric_882
  · rw [show 6 * 148 = (888:ℕ) by decide]
    exact numeric_888
  · rw [show 6 * 149 = (894:ℕ) by decide]
    exact numeric_894
  · rw [show 6 * 150 = (900:ℕ) by decide]
    exact numeric_900
  · rw [show 6 * 151 = (906:ℕ) by decide]
    exact numeric_906
  · rw [show 6 * 152 = (912:ℕ) by decide]
    exact numeric_912
  · rw [show 6 * 153 = (918:ℕ) by decide]
    exact numeric_918
  · rw [show 6 * 154 = (924:ℕ) by decide]
    exact numeric_924
  · rw [show 6 * 155 = (930:ℕ) by decide]
    exact numeric_930
  · rw [show 6 * 156 = (936:ℕ) by decide]
    exact numeric_936
  · rw [show 6 * 157 = (942:ℕ) by decide]
    exact numeric_942
  · rw [show 6 * 158 = (948:ℕ) by decide]
    exact numeric_948
  · rw [show 6 * 159 = (954:ℕ) by decide]
    exact numeric_954
  · rw [show 6 * 160 = (960:ℕ) by decide]
    exact numeric_960
  · rw [show 6 * 161 = (966:ℕ) by decide]
    exact numeric_966
  · rw [show 6 * 162 = (972:ℕ) by decide]
    exact numeric_972
  · rw [show 6 * 163 = (978:ℕ) by decide]
    exact numeric_978
  · rw [show 6 * 164 = (984:ℕ) by decide]
    exact numeric_984
  · rw [show 6 * 165 = (990:ℕ) by decide]
    exact numeric_990
  · rw [show 6 * 166 = (996:ℕ) by decide]
    exact numeric_996
  · rw [show 6 * 167 = (1002:ℕ) by decide]
    exact numeric_1002
  · rw [show 6 * 168 = (1008:ℕ) by decide]
    exact numeric_1008
  · rw [show 6 * 169 = (1014:ℕ) by decide]
    exact numeric_1014
  · rw [show 6 * 170 = (1020:ℕ) by decide]
    exact numeric_1020
