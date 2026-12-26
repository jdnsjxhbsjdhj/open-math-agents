import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5050 (cases in [4901, 5050]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4901 (h1 : 1 < 4901) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4901 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4902 (h1 : 1 < 4902) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4902 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4903 (h1 : 1 < 4903) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4903 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4904 (h1 : 1 < 4904) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4904 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4905 (h1 : 1 < 4905) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4905 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4906 (h1 : 1 < 4906) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4906 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4907 (h1 : 1 < 4907) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4907 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4908 (h1 : 1 < 4908) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4908 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4909 (h1 : 1 < 4909) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4909 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4910 (h1 : 1 < 4910) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4910 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4911 (h1 : 1 < 4911) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4911 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4912 (h1 : 1 < 4912) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4912 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4913 (h1 : 1 < 4913) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4913 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4914 (h1 : 1 < 4914) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4914 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4915 (h1 : 1 < 4915) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4915 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4916 (h1 : 1 < 4916) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4916 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨283, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4917 (h1 : 1 < 4917) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4917 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨465, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4918 (h1 : 1 < 4918) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4918 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4919 (h1 : 1 < 4919) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4919 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4920 (h1 : 1 < 4920) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4920 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4921 (h1 : 1 < 4921) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4921 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4922 (h1 : 1 < 4922) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4922 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4923 (h1 : 1 < 4923) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4923 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4924 (h1 : 1 < 4924) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4924 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4925 (h1 : 1 < 4925) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4925 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨268, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4926 (h1 : 1 < 4926) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4926 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4927 (h1 : 1 < 4927) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4927 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4928 (h1 : 1 < 4928) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4928 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4929 (h1 : 1 < 4929) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4929 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4930 (h1 : 1 < 4930) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4930 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4931 (h1 : 1 < 4931) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4931 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4932 (h1 : 1 < 4932) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4932 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4933 (h1 : 1 < 4933) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4933 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4934 (h1 : 1 < 4934) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4934 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨182, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4935 (h1 : 1 < 4935) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4935 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4936 (h1 : 1 < 4936) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4936 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4937 (h1 : 1 < 4937) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4937 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4938 (h1 : 1 < 4938) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4938 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4939 (h1 : 1 < 4939) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4939 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4940 (h1 : 1 < 4940) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4940 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4941 (h1 : 1 < 4941) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4941 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4942 (h1 : 1 < 4942) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4942 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4943 (h1 : 1 < 4943) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4943 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4944 (h1 : 1 < 4944) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4944 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4945 (h1 : 1 < 4945) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4945 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4946 (h1 : 1 < 4946) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4946 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4947 (h1 : 1 < 4947) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4947 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4948 (h1 : 1 < 4948) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4948 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4949 (h1 : 1 < 4949) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4949 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4950 (h1 : 1 < 4950) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4950 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4951 (h1 : 1 < 4951) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4951 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4952 (h1 : 1 < 4952) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4952 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4953 (h1 : 1 < 4953) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4953 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4954 (h1 : 1 < 4954) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4954 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4955 (h1 : 1 < 4955) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4955 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4956 (h1 : 1 < 4956) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4956 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4957 (h1 : 1 < 4957) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4957 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨205, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4958 (h1 : 1 < 4958) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4958 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4959 (h1 : 1 < 4959) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4959 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4960 (h1 : 1 < 4960) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4960 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4961 (h1 : 1 < 4961) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4961 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4962 (h1 : 1 < 4962) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4962 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4963 (h1 : 1 < 4963) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4963 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4964 (h1 : 1 < 4964) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4964 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨298, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4965 (h1 : 1 < 4965) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4965 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨213, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4966 (h1 : 1 < 4966) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4966 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4967 (h1 : 1 < 4967) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4967 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4968 (h1 : 1 < 4968) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4968 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4969 (h1 : 1 < 4969) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4969 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4970 (h1 : 1 < 4970) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4970 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4971 (h1 : 1 < 4971) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4971 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4972 (h1 : 1 < 4972) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4972 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4973 (h1 : 1 < 4973) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4973 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4974 (h1 : 1 < 4974) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4974 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4975 (h1 : 1 < 4975) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4975 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4976 (h1 : 1 < 4976) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4976 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4977 (h1 : 1 < 4977) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4977 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4978 (h1 : 1 < 4978) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4978 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4979 (h1 : 1 < 4979) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4979 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4980 (h1 : 1 < 4980) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4980 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4981 (h1 : 1 < 4981) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4981 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4982 (h1 : 1 < 4982) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4982 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4983 (h1 : 1 < 4983) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4983 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4984 (h1 : 1 < 4984) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4984 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4985 (h1 : 1 < 4985) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4985 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4986 (h1 : 1 < 4986) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4986 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4987 (h1 : 1 < 4987) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4987 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4988 (h1 : 1 < 4988) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4988 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4989 (h1 : 1 < 4989) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4989 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4990 (h1 : 1 < 4990) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4990 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4991 (h1 : 1 < 4991) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4991 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4992 (h1 : 1 < 4992) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4992 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4993 (h1 : 1 < 4993) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4993 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4994 (h1 : 1 < 4994) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4994 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4995 (h1 : 1 < 4995) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4995 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4996 (h1 : 1 < 4996) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4996 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4997 (h1 : 1 < 4997) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4997 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4998 (h1 : 1 < 4998) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4998 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4999 (h1 : 1 < 4999) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4999 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨247, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5000 (h1 : 1 < 5000) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5000 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5001 (h1 : 1 < 5001) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5001 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨378, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 (h1 : 1 < 5002) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5002 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 (h1 : 1 < 5003) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5003 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 (h1 : 1 < 5004) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5004 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 (h1 : 1 < 5005) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5005 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 (h1 : 1 < 5006) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5006 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 (h1 : 1 < 5007) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5007 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 (h1 : 1 < 5008) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5008 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 (h1 : 1 < 5009) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5009 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 (h1 : 1 < 5010) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5010 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 (h1 : 1 < 5011) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5011 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 (h1 : 1 < 5012) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5012 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 (h1 : 1 < 5013) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5013 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 (h1 : 1 < 5014) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5014 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨177, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 (h1 : 1 < 5015) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5015 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 (h1 : 1 < 5016) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5016 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 (h1 : 1 < 5017) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5017 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 (h1 : 1 < 5018) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5018 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 (h1 : 1 < 5019) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5019 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 (h1 : 1 < 5020) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5020 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 (h1 : 1 < 5021) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5021 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 (h1 : 1 < 5022) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5022 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 (h1 : 1 < 5023) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5023 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 (h1 : 1 < 5024) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5024 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 (h1 : 1 < 5025) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5025 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 (h1 : 1 < 5026) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5026 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 (h1 : 1 < 5027) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5027 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 (h1 : 1 < 5028) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5028 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 (h1 : 1 < 5029) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5029 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 (h1 : 1 < 5030) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5030 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 (h1 : 1 < 5031) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5031 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 (h1 : 1 < 5032) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5032 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 (h1 : 1 < 5033) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5033 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 (h1 : 1 < 5034) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5034 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 (h1 : 1 < 5035) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5035 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 (h1 : 1 < 5036) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5036 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 (h1 : 1 < 5037) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5037 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 (h1 : 1 < 5038) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5038 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 (h1 : 1 < 5039) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5039 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 (h1 : 1 < 5040) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5040 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 (h1 : 1 < 5041) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5041 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 (h1 : 1 < 5042) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5042 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 (h1 : 1 < 5043) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5043 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 (h1 : 1 < 5044) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5044 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 (h1 : 1 < 5045) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5045 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 (h1 : 1 < 5046) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5046 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨248, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 (h1 : 1 < 5047) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5047 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 (h1 : 1 < 5048) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5048 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 (h1 : 1 < 5049) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5049 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 (h1 : 1 < 5050) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5050 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4901_4925 (n : ℕ) (hlo : 4901 ≤ n) (hhi : n ≤ 4925) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4901 h0
  · exact exists_4902 h0
  · exact exists_4903 h0
  · exact exists_4904 h0
  · exact exists_4905 h0
  · exact exists_4906 h0
  · exact exists_4907 h0
  · exact exists_4908 h0
  · exact exists_4909 h0
  · exact exists_4910 h0
  · exact exists_4911 h0
  · exact exists_4912 h0
  · exact exists_4913 h0
  · exact exists_4914 h0
  · exact exists_4915 h0
  · exact exists_4916 h0
  · exact exists_4917 h0
  · exact exists_4918 h0
  · exact exists_4919 h0
  · exact exists_4920 h0
  · exact exists_4921 h0
  · exact exists_4922 h0
  · exact exists_4923 h0
  · exact exists_4924 h0
  · exact exists_4925 h0
private theorem block_4926_4950 (n : ℕ) (hlo : 4926 ≤ n) (hhi : n ≤ 4950) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4926 h0
  · exact exists_4927 h0
  · exact exists_4928 h0
  · exact exists_4929 h0
  · exact exists_4930 h0
  · exact exists_4931 h0
  · exact exists_4932 h0
  · exact exists_4933 h0
  · exact exists_4934 h0
  · exact exists_4935 h0
  · exact exists_4936 h0
  · exact exists_4937 h0
  · exact exists_4938 h0
  · exact exists_4939 h0
  · exact exists_4940 h0
  · exact exists_4941 h0
  · exact exists_4942 h0
  · exact exists_4943 h0
  · exact exists_4944 h0
  · exact exists_4945 h0
  · exact exists_4946 h0
  · exact exists_4947 h0
  · exact exists_4948 h0
  · exact exists_4949 h0
  · exact exists_4950 h0
private theorem block_4951_4975 (n : ℕ) (hlo : 4951 ≤ n) (hhi : n ≤ 4975) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4951 h0
  · exact exists_4952 h0
  · exact exists_4953 h0
  · exact exists_4954 h0
  · exact exists_4955 h0
  · exact exists_4956 h0
  · exact exists_4957 h0
  · exact exists_4958 h0
  · exact exists_4959 h0
  · exact exists_4960 h0
  · exact exists_4961 h0
  · exact exists_4962 h0
  · exact exists_4963 h0
  · exact exists_4964 h0
  · exact exists_4965 h0
  · exact exists_4966 h0
  · exact exists_4967 h0
  · exact exists_4968 h0
  · exact exists_4969 h0
  · exact exists_4970 h0
  · exact exists_4971 h0
  · exact exists_4972 h0
  · exact exists_4973 h0
  · exact exists_4974 h0
  · exact exists_4975 h0
private theorem block_4976_5000 (n : ℕ) (hlo : 4976 ≤ n) (hhi : n ≤ 5000) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4976 h0
  · exact exists_4977 h0
  · exact exists_4978 h0
  · exact exists_4979 h0
  · exact exists_4980 h0
  · exact exists_4981 h0
  · exact exists_4982 h0
  · exact exists_4983 h0
  · exact exists_4984 h0
  · exact exists_4985 h0
  · exact exists_4986 h0
  · exact exists_4987 h0
  · exact exists_4988 h0
  · exact exists_4989 h0
  · exact exists_4990 h0
  · exact exists_4991 h0
  · exact exists_4992 h0
  · exact exists_4993 h0
  · exact exists_4994 h0
  · exact exists_4995 h0
  · exact exists_4996 h0
  · exact exists_4997 h0
  · exact exists_4998 h0
  · exact exists_4999 h0
  · exact exists_5000 h0
private theorem block_5001_5025 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5025) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5001 h0
  · exact exists_5002 h0
  · exact exists_5003 h0
  · exact exists_5004 h0
  · exact exists_5005 h0
  · exact exists_5006 h0
  · exact exists_5007 h0
  · exact exists_5008 h0
  · exact exists_5009 h0
  · exact exists_5010 h0
  · exact exists_5011 h0
  · exact exists_5012 h0
  · exact exists_5013 h0
  · exact exists_5014 h0
  · exact exists_5015 h0
  · exact exists_5016 h0
  · exact exists_5017 h0
  · exact exists_5018 h0
  · exact exists_5019 h0
  · exact exists_5020 h0
  · exact exists_5021 h0
  · exact exists_5022 h0
  · exact exists_5023 h0
  · exact exists_5024 h0
  · exact exists_5025 h0
private theorem block_5026_5050 (n : ℕ) (hlo : 5026 ≤ n) (hhi : n ≤ 5050) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5026 h0
  · exact exists_5027 h0
  · exact exists_5028 h0
  · exact exists_5029 h0
  · exact exists_5030 h0
  · exact exists_5031 h0
  · exact exists_5032 h0
  · exact exists_5033 h0
  · exact exists_5034 h0
  · exact exists_5035 h0
  · exact exists_5036 h0
  · exact exists_5037 h0
  · exact exists_5038 h0
  · exact exists_5039 h0
  · exact exists_5040 h0
  · exact exists_5041 h0
  · exact exists_5042 h0
  · exact exists_5043 h0
  · exact exists_5044 h0
  · exact exists_5045 h0
  · exact exists_5046 h0
  · exact exists_5047 h0
  · exact exists_5048 h0
  · exact exists_5049 h0
  · exact exists_5050 h0

private theorem of_range (n : ℕ) (hlo : 4901 ≤ n) (hN : n ≤ 5050) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4926 with h4926 | h4926
  · exact block_4901_4925 n hlo (Nat.lt_succ_iff.mp h4926) h0
  rcases Nat.lt_or_ge n 4951 with h4951 | h4951
  · exact block_4926_4950 n h4926 (Nat.lt_succ_iff.mp h4951) h0
  rcases Nat.lt_or_ge n 4976 with h4976 | h4976
  · exact block_4951_4975 n h4951 (Nat.lt_succ_iff.mp h4976) h0
  rcases Nat.lt_or_ge n 5001 with h5001 | h5001
  · exact block_4976_5000 n h4976 (Nat.lt_succ_iff.mp h5001) h0
  rcases Nat.lt_or_ge n 5026 with h5026 | h5026
  · exact block_5001_5025 n h5001 (Nat.lt_succ_iff.mp h5026) h0
  exact block_5026_5050 n h5026 hN h0

def H1 : Prop := ∀ n : ℕ, 4900 < n → n ≤ 5050 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 5050 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 4901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
