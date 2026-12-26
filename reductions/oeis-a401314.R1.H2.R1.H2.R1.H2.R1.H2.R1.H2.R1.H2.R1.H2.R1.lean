import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1901 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1901) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3802 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1902 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1902) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3804 = 42) (by decide : step^[2] 42 = 2))⟩
private theorem exists_1903 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1903) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3806 = 8134) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1904 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1904) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3808 = 1017) (by decide : step^[15] 1017 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1905 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1905) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3810 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1906 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1906) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3812 = 2038) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1907 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1907) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3814 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1908 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1908) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3816 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1909 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1909) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3818 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1910 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1910) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3820 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1911 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1911) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3822 = 682) (by decide : step^[4] 682 = 2))⟩
private theorem exists_1912 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1912) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3824 = 4085) (by decide : step^[15] 4085 = 52366)) (by decide : step^[15] 52366 = 27962)) (by decide : step^[15] 27962 = 1244)) (by decide : step^[15] 1244 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1913 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1913) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3826 = 4090) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1914 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1914) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3828 = 2044) (by decide : step^[15] 2044 = 6554)) (by decide : step^[15] 6554 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1915 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1915) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3830 = 1023) (by decide : step^[15] 1023 = 104974)) (by decide : step^[15] 104974 = 224206)) (by decide : step^[15] 224206 = 239426)) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1916 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1916) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3832 = 4102) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1917 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1917) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3834 = 683) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1918 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1918) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3836 = 2050) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1919 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1919) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3838 = 16402) (by decide : step^[15] 16402 = 730)) (by decide : step^[15] 730 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1920 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1920) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3840 = 24622) (by decide : step^[15] 24622 = 2194)) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1921 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1921) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3842 = 514) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1922 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1922) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3844 = 513) (by decide : step^[15] 513 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1923 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1923) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3846 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1924 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1924) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3848 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1925 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1925) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3850 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1926 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1926) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3852 = 171) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1927 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1927) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3854 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1928 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1928) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3856 = 2060) (by decide : step^[15] 2060 = 1102)) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1929 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1929) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3858 = 2062) (by decide : step^[15] 2062 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1930 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1930) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3860 = 98962) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1931 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1931) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3862 = 4130) (by decide : step^[15] 4130 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1932 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1932) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3864 = 4130) (by decide : step^[15] 4130 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1933 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1933) = 2 :=
  ⟨14, by decide⟩
private theorem exists_1934 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1934) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3868 = 516) (by decide : step^[15] 516 = 276)) (by decide : step^[15] 276 = 3554)) (by decide : step^[15] 3554 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1935 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1935) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3870 = 4138) (by decide : step^[15] 4138 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1936 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1936) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3872 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1937 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1937) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3874 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1938 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1938) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3876 = 2070) (by decide : step^[15] 2070 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1939 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1939) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3878 = 346) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1940 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1940) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3880 = 2074) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1941 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1941) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3882 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1942 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1942) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3884 = 2075) (by decide : step^[15] 2075 = 4434)) (by decide : step^[15] 4434 = 9476)) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1943 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1943) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3886 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1944 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1944) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3888 = 2078) (by decide : step^[15] 2078 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1945 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1945) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3890 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1946 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1946) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3892 = 8315) (by decide : step^[15] 8315 = 8882)) (by decide : step^[15] 8882 = 4750)) (by decide : step^[15] 4750 = 5075)) (by decide : step^[15] 5075 = 65050)) (by decide : step^[15] 65050 = 2895)) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1947 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1947) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3894 = 4162) (by decide : step^[15] 4162 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1948 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1948) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3896 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1949 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1949) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3898 = 347) (by decide : step^[15] 347 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1950 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1950) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3900 = 4166) (by decide : step^[15] 4166 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1951 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1951) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3902 = 8338) (by decide : step^[15] 8338 = 17818)) (by decide : step^[15] 17818 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1952 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1952) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3904 = 2085) (by decide : step^[15] 2085 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1953 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1953) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3906 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1954 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1954) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3908 = 50098) (by decide : step^[15] 50098 = 1115)) (by decide : step^[15] 1115 = 2384)) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1955 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1955) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3910 = 350) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1956 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1956) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3912 = 1046) (by decide : step^[15] 1046 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1957 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1957) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3914 = 174) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1958 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1958) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3916 = 4184) (by decide : step^[15] 4184 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1959 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1959) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3918 = 2093) (by decide : step^[15] 2093 = 53674)) (by decide : step^[15] 53674 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1960 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1960) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3920 = 43) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1961 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1961) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3922 = 4191) (by decide : step^[15] 4191 = 4476)) (by decide : step^[15] 4476 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1962 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1962) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3924 = 201202) (by decide : step^[15] 201202 = 8952)) (by decide : step^[15] 8952 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1963 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1963) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3926 = 1049) (by decide : step^[15] 1049 = 93)) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1964 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1964) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3928 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1965 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1965) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3930 = 4210) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1966 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1966) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3932 = 1050) (by decide : step^[15] 1050 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1967 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1967) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3934 = 350) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1968 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1968) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3936 = 4210) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1969 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1969) = 2 :=
  ⟨13, by decide⟩
private theorem exists_1970 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1970) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3940 = 8422) (by decide : step^[15] 8422 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1971 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1971) = 2 :=
  ⟨14, by decide⟩
private theorem exists_1972 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1972) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3944 = 1054) (by decide : step^[15] 1054 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1973 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1973) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3946 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1974 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1974) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3948 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1975 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1975) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3950 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1976 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1976) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3952 = 4222) (by decide : step^[15] 4222 = 9022)) (by decide : step^[15] 9022 = 9636)) (by decide : step^[15] 9636 = 10294)) (by decide : step^[15] 10294 = 10995)) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1977 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1977) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3954 = 530) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1978 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1978) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3956 = 1056) (by decide : step^[15] 1056 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1979 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1979) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3958 = 176) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1980 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1980) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3960 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1981 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1981) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3962 = 4238) (by decide : step^[15] 4238 = 2264)) (by decide : step^[15] 2264 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1982 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1982) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3964 = 176) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1983 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1983) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3966 = 8474) (by decide : step^[15] 8474 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1984 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1984) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3968 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1985 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1985) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3970 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1986 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1986) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3972 = 2121) (by decide : step^[15] 2121 = 9070)) (by decide : step^[15] 9070 = 807)) (by decide : step^[15] 807 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1987 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1987) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3974 = 2126) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1988 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1988) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3976 = 2126) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1989 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1989) = 2 :=
  ⟨14, by decide⟩
private theorem exists_1990 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1990) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3980 = 8504) (by decide : step^[15] 8504 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1991 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1991) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3982 = 88) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1992 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1992) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3984 = 1066) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1993 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1993) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3986 = 177) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1994 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1994) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3988 = 177) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1995 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1995) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3990 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1996 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1996) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3992 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1997 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1997) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3994 = 358) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1998 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1998) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3996 = 1067) (by decide : step^[15] 1067 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_1999 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1999) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3998 = 29) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2000 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2000) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4000 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2001 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2001) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4002 = 358) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2002 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2002) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4004 = 356) (by decide : step^[14] 356 = 2))⟩
private theorem exists_2003 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2003) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4006 = 8566) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2004 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2004) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4008 = 8566) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2005 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2005) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4010 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2006 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2006) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4012 = 2146) (by decide : step^[13] 2146 = 2))⟩
private theorem exists_2007 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2007) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4014 = 357) (by decide : step^[14] 357 = 2))⟩
private theorem exists_2008 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2008) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4016 = 1072) (by decide : step^[15] 1072 = 573)) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_2009 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2009) = 2 :=
  ⟨14, by decide⟩
private theorem exists_2010 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2010) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4020 = 2147) (by decide : step^[15] 2147 = 2294)) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2011 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2011) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4022 = 2150) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_2012 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2012) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4024 = 2158) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2013 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2013) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4026 = 359) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2014 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2014) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4028 = 2151) (by decide : step^[15] 2151 = 4596)) (by decide : step^[15] 4596 = 117826)) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2015 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2015) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4030 = 717) (by decide : step^[15] 717 = 1534)) (by decide : step^[15] 1534 = 6560)) (by decide : step^[15] 6560 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_2016 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2016) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4032 = 1078) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2017 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2017) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4034 = 2156) (by decide : step^[15] 2156 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2018 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2018) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4036 = 25870) (by decide : step^[15] 25870 = 1151)) (by decide : step^[15] 1151 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2019 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2019) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4038 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2020 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2020) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4040 = 2159) (by decide : step^[15] 2159 = 4613)) (by decide : step^[15] 4613 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2021 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2021) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4042 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_2022 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2022) = 2 :=
  ⟨14, by decide⟩
private theorem exists_2023 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2023) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4046 = 2162) (by decide : step^[15] 2162 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2024 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2024) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4048 = 270) (by decide : step^[15] 270 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_2025 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2025) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4050 = 4328) (by decide : step^[15] 4328 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2026 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2026) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4052 = 103882) (by decide : step^[15] 103882 = 192)) (by decide : step^[15] 192 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2027 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2027) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4054 = 2166) (by decide : step^[15] 2166 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2028 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2028) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4056 = 45) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2029 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2029) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4058 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_2030 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2030) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4060 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2031 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2031) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4062 = 361) (by decide : step^[15] 361 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2032 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2032) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4064 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_2033 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2033) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4066 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2034 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2034) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4068 = 4346) (by decide : step^[15] 4346 = 193)) (by decide : step^[15] 193 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2035 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2035) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4070 = 4354) (by decide : step^[15] 4354 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2036 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2036) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4072 = 4354) (by decide : step^[15] 4354 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2037 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2037) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4074 = 728) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2038 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2038) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4076 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2039 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2039) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4078 = 181) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2040 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2040) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4080 = 52306) (by decide : step^[15] 52306 = 55859)) (by decide : step^[15] 55859 = 1431634)) (by decide : step^[15] 1431634 = 764402)) (by decide : step^[15] 764402 = 17006)) (by decide : step^[15] 17006 = 1513)) (by decide : step^[15] 1513 = 1617)) (by decide : step^[15] 1617 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2041 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2041) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4082 = 2182) (by decide : step^[15] 2182 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2042 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2042) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4084 = 4362) (by decide : step^[15] 4362 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2043 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2043) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4086 = 2183) (by decide : step^[15] 2183 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2044 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2044) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4088 = 8746) (by decide : step^[15] 8746 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2045 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2045) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4090 = 17494) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2046 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2046) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4092 = 26230) (by decide : step^[15] 26230 = 1167)) (by decide : step^[15] 1167 = 1247)) (by decide : step^[15] 1247 = 63970)) (by decide : step^[15] 63970 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_2047 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2047) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4094 = 17495) (by decide : step^[15] 17495 = 37367)) (by decide : step^[15] 37367 = 79808)) (by decide : step^[15] 79808 = 10653)) (by decide : step^[15] 10653 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2048 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2048) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4096 = 273) (by decide : step^[15] 273 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2049 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2049) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4098 = 548) (by decide : step^[15] 548 = 1174)) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2050 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2050) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4100 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
private theorem block_1926_1950 (n : ℕ) (hlo : 1926 ≤ n) (hhi : n ≤ 1950) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
private theorem block_1951_1975 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 1975) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1951
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
  · exact exists_1969
  · exact exists_1970
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
private theorem block_1976_2000 (n : ℕ) (hlo : 1976 ≤ n) (hhi : n ≤ 2000) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1976
  · exact exists_1977
  · exact exists_1978
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
private theorem block_2001_2025 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2025) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
private theorem block_2026_2050 (n : ℕ) (hlo : 2026 ≤ n) (hhi : n ≤ 2050) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050

private theorem of_range (n : ℕ) (hlo : 1901 ≤ n) (hN : n ≤ 2050) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1926 with h1926 | h1926
  · exact block_1901_1925 n hlo (Nat.lt_succ_iff.mp h1926)
  rcases Nat.lt_or_ge n 1951 with h1951 | h1951
  · exact block_1926_1950 n h1926 (Nat.lt_succ_iff.mp h1951)
  rcases Nat.lt_or_ge n 1976 with h1976 | h1976
  · exact block_1951_1975 n h1951 (Nat.lt_succ_iff.mp h1976)
  rcases Nat.lt_or_ge n 2001 with h2001 | h2001
  · exact block_1976_2000 n h1976 (Nat.lt_succ_iff.mp h2001)
  rcases Nat.lt_or_ge n 2026 with h2026 | h2026
  · exact block_2001_2025 n h2001 (Nat.lt_succ_iff.mp h2026)
  exact block_2026_2050 n h2026 hN

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 2050 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
