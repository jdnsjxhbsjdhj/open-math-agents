import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA219023.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5050 (cases in [4901, 5050]). -/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4901 : ∃ p : ℕ, p.Prime ∧ 4901 < p ∧ p < 2 * 4901 ∧ Nat.Prime (4901 ^ 2 - 4901 + p) ∧ Nat.Prime (4901 ^ 2 + 4901 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4902 : ∃ p : ℕ, p.Prime ∧ 4902 < p ∧ p < 2 * 4902 ∧ Nat.Prime (4902 ^ 2 - 4902 + p) ∧ Nat.Prime (4902 ^ 2 + 4902 - p) :=
  ⟨4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4903 : ∃ p : ℕ, p.Prime ∧ 4903 < p ∧ p < 2 * 4903 ∧ Nat.Prime (4903 ^ 2 - 4903 + p) ∧ Nat.Prime (4903 ^ 2 + 4903 - p) :=
  ⟨5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4904 : ∃ p : ℕ, p.Prime ∧ 4904 < p ∧ p < 2 * 4904 ∧ Nat.Prime (4904 ^ 2 - 4904 + p) ∧ Nat.Prime (4904 ^ 2 + 4904 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4905 : ∃ p : ℕ, p.Prime ∧ 4905 < p ∧ p < 2 * 4905 ∧ Nat.Prime (4905 ^ 2 - 4905 + p) ∧ Nat.Prime (4905 ^ 2 + 4905 - p) :=
  ⟨5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4906 : ∃ p : ℕ, p.Prime ∧ 4906 < p ∧ p < 2 * 4906 ∧ Nat.Prime (4906 ^ 2 - 4906 + p) ∧ Nat.Prime (4906 ^ 2 + 4906 - p) :=
  ⟨4951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4907 : ∃ p : ℕ, p.Prime ∧ 4907 < p ∧ p < 2 * 4907 ∧ Nat.Prime (4907 ^ 2 - 4907 + p) ∧ Nat.Prime (4907 ^ 2 + 4907 - p) :=
  ⟨5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4908 : ∃ p : ℕ, p.Prime ∧ 4908 < p ∧ p < 2 * 4908 ∧ Nat.Prime (4908 ^ 2 - 4908 + p) ∧ Nat.Prime (4908 ^ 2 + 4908 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4909 : ∃ p : ℕ, p.Prime ∧ 4909 < p ∧ p < 2 * 4909 ∧ Nat.Prime (4909 ^ 2 - 4909 + p) ∧ Nat.Prime (4909 ^ 2 + 4909 - p) :=
  ⟨5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4910 : ∃ p : ℕ, p.Prime ∧ 4910 < p ∧ p < 2 * 4910 ∧ Nat.Prime (4910 ^ 2 - 4910 + p) ∧ Nat.Prime (4910 ^ 2 + 4910 - p) :=
  ⟨5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4911 : ∃ p : ℕ, p.Prime ∧ 4911 < p ∧ p < 2 * 4911 ∧ Nat.Prime (4911 ^ 2 - 4911 + p) ∧ Nat.Prime (4911 ^ 2 + 4911 - p) :=
  ⟨4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4912 : ∃ p : ℕ, p.Prime ∧ 4912 < p ∧ p < 2 * 4912 ∧ Nat.Prime (4912 ^ 2 - 4912 + p) ∧ Nat.Prime (4912 ^ 2 + 4912 - p) :=
  ⟨5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4913 : ∃ p : ℕ, p.Prime ∧ 4913 < p ∧ p < 2 * 4913 ∧ Nat.Prime (4913 ^ 2 - 4913 + p) ∧ Nat.Prime (4913 ^ 2 + 4913 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4914 : ∃ p : ℕ, p.Prime ∧ 4914 < p ∧ p < 2 * 4914 ∧ Nat.Prime (4914 ^ 2 - 4914 + p) ∧ Nat.Prime (4914 ^ 2 + 4914 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4915 : ∃ p : ℕ, p.Prime ∧ 4915 < p ∧ p < 2 * 4915 ∧ Nat.Prime (4915 ^ 2 - 4915 + p) ∧ Nat.Prime (4915 ^ 2 + 4915 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4916 : ∃ p : ℕ, p.Prime ∧ 4916 < p ∧ p < 2 * 4916 ∧ Nat.Prime (4916 ^ 2 - 4916 + p) ∧ Nat.Prime (4916 ^ 2 + 4916 - p) :=
  ⟨5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4917 : ∃ p : ℕ, p.Prime ∧ 4917 < p ∧ p < 2 * 4917 ∧ Nat.Prime (4917 ^ 2 - 4917 + p) ∧ Nat.Prime (4917 ^ 2 + 4917 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4918 : ∃ p : ℕ, p.Prime ∧ 4918 < p ∧ p < 2 * 4918 ∧ Nat.Prime (4918 ^ 2 - 4918 + p) ∧ Nat.Prime (4918 ^ 2 + 4918 - p) :=
  ⟨5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4919 : ∃ p : ℕ, p.Prime ∧ 4919 < p ∧ p < 2 * 4919 ∧ Nat.Prime (4919 ^ 2 - 4919 + p) ∧ Nat.Prime (4919 ^ 2 + 4919 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4920 : ∃ p : ℕ, p.Prime ∧ 4920 < p ∧ p < 2 * 4920 ∧ Nat.Prime (4920 ^ 2 - 4920 + p) ∧ Nat.Prime (4920 ^ 2 + 4920 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4921 : ∃ p : ℕ, p.Prime ∧ 4921 < p ∧ p < 2 * 4921 ∧ Nat.Prime (4921 ^ 2 - 4921 + p) ∧ Nat.Prime (4921 ^ 2 + 4921 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4922 : ∃ p : ℕ, p.Prime ∧ 4922 < p ∧ p < 2 * 4922 ∧ Nat.Prime (4922 ^ 2 - 4922 + p) ∧ Nat.Prime (4922 ^ 2 + 4922 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4923 : ∃ p : ℕ, p.Prime ∧ 4923 < p ∧ p < 2 * 4923 ∧ Nat.Prime (4923 ^ 2 - 4923 + p) ∧ Nat.Prime (4923 ^ 2 + 4923 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4924 : ∃ p : ℕ, p.Prime ∧ 4924 < p ∧ p < 2 * 4924 ∧ Nat.Prime (4924 ^ 2 - 4924 + p) ∧ Nat.Prime (4924 ^ 2 + 4924 - p) :=
  ⟨6199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4925 : ∃ p : ℕ, p.Prime ∧ 4925 < p ∧ p < 2 * 4925 ∧ Nat.Prime (4925 ^ 2 - 4925 + p) ∧ Nat.Prime (4925 ^ 2 + 4925 - p) :=
  ⟨5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4926 : ∃ p : ℕ, p.Prime ∧ 4926 < p ∧ p < 2 * 4926 ∧ Nat.Prime (4926 ^ 2 - 4926 + p) ∧ Nat.Prime (4926 ^ 2 + 4926 - p) :=
  ⟨4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4927 : ∃ p : ℕ, p.Prime ∧ 4927 < p ∧ p < 2 * 4927 ∧ Nat.Prime (4927 ^ 2 - 4927 + p) ∧ Nat.Prime (4927 ^ 2 + 4927 - p) :=
  ⟨5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4928 : ∃ p : ℕ, p.Prime ∧ 4928 < p ∧ p < 2 * 4928 ∧ Nat.Prime (4928 ^ 2 - 4928 + p) ∧ Nat.Prime (4928 ^ 2 + 4928 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4929 : ∃ p : ℕ, p.Prime ∧ 4929 < p ∧ p < 2 * 4929 ∧ Nat.Prime (4929 ^ 2 - 4929 + p) ∧ Nat.Prime (4929 ^ 2 + 4929 - p) :=
  ⟨5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4930 : ∃ p : ℕ, p.Prime ∧ 4930 < p ∧ p < 2 * 4930 ∧ Nat.Prime (4930 ^ 2 - 4930 + p) ∧ Nat.Prime (4930 ^ 2 + 4930 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4931 : ∃ p : ℕ, p.Prime ∧ 4931 < p ∧ p < 2 * 4931 ∧ Nat.Prime (4931 ^ 2 - 4931 + p) ∧ Nat.Prime (4931 ^ 2 + 4931 - p) :=
  ⟨5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4932 : ∃ p : ℕ, p.Prime ∧ 4932 < p ∧ p < 2 * 4932 ∧ Nat.Prime (4932 ^ 2 - 4932 + p) ∧ Nat.Prime (4932 ^ 2 + 4932 - p) :=
  ⟨5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4933 : ∃ p : ℕ, p.Prime ∧ 4933 < p ∧ p < 2 * 4933 ∧ Nat.Prime (4933 ^ 2 - 4933 + p) ∧ Nat.Prime (4933 ^ 2 + 4933 - p) :=
  ⟨6163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4934 : ∃ p : ℕ, p.Prime ∧ 4934 < p ∧ p < 2 * 4934 ∧ Nat.Prime (4934 ^ 2 - 4934 + p) ∧ Nat.Prime (4934 ^ 2 + 4934 - p) :=
  ⟨5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4935 : ∃ p : ℕ, p.Prime ∧ 4935 < p ∧ p < 2 * 4935 ∧ Nat.Prime (4935 ^ 2 - 4935 + p) ∧ Nat.Prime (4935 ^ 2 + 4935 - p) :=
  ⟨4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4936 : ∃ p : ℕ, p.Prime ∧ 4936 < p ∧ p < 2 * 4936 ∧ Nat.Prime (4936 ^ 2 - 4936 + p) ∧ Nat.Prime (4936 ^ 2 + 4936 - p) :=
  ⟨5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4937 : ∃ p : ℕ, p.Prime ∧ 4937 < p ∧ p < 2 * 4937 ∧ Nat.Prime (4937 ^ 2 - 4937 + p) ∧ Nat.Prime (4937 ^ 2 + 4937 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4938 : ∃ p : ℕ, p.Prime ∧ 4938 < p ∧ p < 2 * 4938 ∧ Nat.Prime (4938 ^ 2 - 4938 + p) ∧ Nat.Prime (4938 ^ 2 + 4938 - p) :=
  ⟨5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4939 : ∃ p : ℕ, p.Prime ∧ 4939 < p ∧ p < 2 * 4939 ∧ Nat.Prime (4939 ^ 2 - 4939 + p) ∧ Nat.Prime (4939 ^ 2 + 4939 - p) :=
  ⟨4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4940 : ∃ p : ℕ, p.Prime ∧ 4940 < p ∧ p < 2 * 4940 ∧ Nat.Prime (4940 ^ 2 - 4940 + p) ∧ Nat.Prime (4940 ^ 2 + 4940 - p) :=
  ⟨4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4941 : ∃ p : ℕ, p.Prime ∧ 4941 < p ∧ p < 2 * 4941 ∧ Nat.Prime (4941 ^ 2 - 4941 + p) ∧ Nat.Prime (4941 ^ 2 + 4941 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4942 : ∃ p : ℕ, p.Prime ∧ 4942 < p ∧ p < 2 * 4942 ∧ Nat.Prime (4942 ^ 2 - 4942 + p) ∧ Nat.Prime (4942 ^ 2 + 4942 - p) :=
  ⟨6247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4943 : ∃ p : ℕ, p.Prime ∧ 4943 < p ∧ p < 2 * 4943 ∧ Nat.Prime (4943 ^ 2 - 4943 + p) ∧ Nat.Prime (4943 ^ 2 + 4943 - p) :=
  ⟨5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4944 : ∃ p : ℕ, p.Prime ∧ 4944 < p ∧ p < 2 * 4944 ∧ Nat.Prime (4944 ^ 2 - 4944 + p) ∧ Nat.Prime (4944 ^ 2 + 4944 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4945 : ∃ p : ℕ, p.Prime ∧ 4945 < p ∧ p < 2 * 4945 ∧ Nat.Prime (4945 ^ 2 - 4945 + p) ∧ Nat.Prime (4945 ^ 2 + 4945 - p) :=
  ⟨5023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4946 : ∃ p : ℕ, p.Prime ∧ 4946 < p ∧ p < 2 * 4946 ∧ Nat.Prime (4946 ^ 2 - 4946 + p) ∧ Nat.Prime (4946 ^ 2 + 4946 - p) :=
  ⟨5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4947 : ∃ p : ℕ, p.Prime ∧ 4947 < p ∧ p < 2 * 4947 ∧ Nat.Prime (4947 ^ 2 - 4947 + p) ∧ Nat.Prime (4947 ^ 2 + 4947 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4948 : ∃ p : ℕ, p.Prime ∧ 4948 < p ∧ p < 2 * 4948 ∧ Nat.Prime (4948 ^ 2 - 4948 + p) ∧ Nat.Prime (4948 ^ 2 + 4948 - p) :=
  ⟨7351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4949 : ∃ p : ℕ, p.Prime ∧ 4949 < p ∧ p < 2 * 4949 ∧ Nat.Prime (4949 ^ 2 - 4949 + p) ∧ Nat.Prime (4949 ^ 2 + 4949 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4950 : ∃ p : ℕ, p.Prime ∧ 4950 < p ∧ p < 2 * 4950 ∧ Nat.Prime (4950 ^ 2 - 4950 + p) ∧ Nat.Prime (4950 ^ 2 + 4950 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4951 : ∃ p : ℕ, p.Prime ∧ 4951 < p ∧ p < 2 * 4951 ∧ Nat.Prime (4951 ^ 2 - 4951 + p) ∧ Nat.Prime (4951 ^ 2 + 4951 - p) :=
  ⟨6301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4952 : ∃ p : ℕ, p.Prime ∧ 4952 < p ∧ p < 2 * 4952 ∧ Nat.Prime (4952 ^ 2 - 4952 + p) ∧ Nat.Prime (4952 ^ 2 + 4952 - p) :=
  ⟨6737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4953 : ∃ p : ℕ, p.Prime ∧ 4953 < p ∧ p < 2 * 4953 ∧ Nat.Prime (4953 ^ 2 - 4953 + p) ∧ Nat.Prime (4953 ^ 2 + 4953 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4954 : ∃ p : ℕ, p.Prime ∧ 4954 < p ∧ p < 2 * 4954 ∧ Nat.Prime (4954 ^ 2 - 4954 + p) ∧ Nat.Prime (4954 ^ 2 + 4954 - p) :=
  ⟨5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4955 : ∃ p : ℕ, p.Prime ∧ 4955 < p ∧ p < 2 * 4955 ∧ Nat.Prime (4955 ^ 2 - 4955 + p) ∧ Nat.Prime (4955 ^ 2 + 4955 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4956 : ∃ p : ℕ, p.Prime ∧ 4956 < p ∧ p < 2 * 4956 ∧ Nat.Prime (4956 ^ 2 - 4956 + p) ∧ Nat.Prime (4956 ^ 2 + 4956 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4957 : ∃ p : ℕ, p.Prime ∧ 4957 < p ∧ p < 2 * 4957 ∧ Nat.Prime (4957 ^ 2 - 4957 + p) ∧ Nat.Prime (4957 ^ 2 + 4957 - p) :=
  ⟨5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4958 : ∃ p : ℕ, p.Prime ∧ 4958 < p ∧ p < 2 * 4958 ∧ Nat.Prime (4958 ^ 2 - 4958 + p) ∧ Nat.Prime (4958 ^ 2 + 4958 - p) :=
  ⟨6653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4959 : ∃ p : ℕ, p.Prime ∧ 4959 < p ∧ p < 2 * 4959 ∧ Nat.Prime (4959 ^ 2 - 4959 + p) ∧ Nat.Prime (4959 ^ 2 + 4959 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4960 : ∃ p : ℕ, p.Prime ∧ 4960 < p ∧ p < 2 * 4960 ∧ Nat.Prime (4960 ^ 2 - 4960 + p) ∧ Nat.Prime (4960 ^ 2 + 4960 - p) :=
  ⟨5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4961 : ∃ p : ℕ, p.Prime ∧ 4961 < p ∧ p < 2 * 4961 ∧ Nat.Prime (4961 ^ 2 - 4961 + p) ∧ Nat.Prime (4961 ^ 2 + 4961 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4962 : ∃ p : ℕ, p.Prime ∧ 4962 < p ∧ p < 2 * 4962 ∧ Nat.Prime (4962 ^ 2 - 4962 + p) ∧ Nat.Prime (4962 ^ 2 + 4962 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4963 : ∃ p : ℕ, p.Prime ∧ 4963 < p ∧ p < 2 * 4963 ∧ Nat.Prime (4963 ^ 2 - 4963 + p) ∧ Nat.Prime (4963 ^ 2 + 4963 - p) :=
  ⟨6343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4964 : ∃ p : ℕ, p.Prime ∧ 4964 < p ∧ p < 2 * 4964 ∧ Nat.Prime (4964 ^ 2 - 4964 + p) ∧ Nat.Prime (4964 ^ 2 + 4964 - p) :=
  ⟨5081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4965 : ∃ p : ℕ, p.Prime ∧ 4965 < p ∧ p < 2 * 4965 ∧ Nat.Prime (4965 ^ 2 - 4965 + p) ∧ Nat.Prime (4965 ^ 2 + 4965 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4966 : ∃ p : ℕ, p.Prime ∧ 4966 < p ∧ p < 2 * 4966 ∧ Nat.Prime (4966 ^ 2 - 4966 + p) ∧ Nat.Prime (4966 ^ 2 + 4966 - p) :=
  ⟨5011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4967 : ∃ p : ℕ, p.Prime ∧ 4967 < p ∧ p < 2 * 4967 ∧ Nat.Prime (4967 ^ 2 - 4967 + p) ∧ Nat.Prime (4967 ^ 2 + 4967 - p) :=
  ⟨5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4968 : ∃ p : ℕ, p.Prime ∧ 4968 < p ∧ p < 2 * 4968 ∧ Nat.Prime (4968 ^ 2 - 4968 + p) ∧ Nat.Prime (4968 ^ 2 + 4968 - p) :=
  ⟨5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4969 : ∃ p : ℕ, p.Prime ∧ 4969 < p ∧ p < 2 * 4969 ∧ Nat.Prime (4969 ^ 2 - 4969 + p) ∧ Nat.Prime (4969 ^ 2 + 4969 - p) :=
  ⟨5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4970 : ∃ p : ℕ, p.Prime ∧ 4970 < p ∧ p < 2 * 4970 ∧ Nat.Prime (4970 ^ 2 - 4970 + p) ∧ Nat.Prime (4970 ^ 2 + 4970 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4971 : ∃ p : ℕ, p.Prime ∧ 4971 < p ∧ p < 2 * 4971 ∧ Nat.Prime (4971 ^ 2 - 4971 + p) ∧ Nat.Prime (4971 ^ 2 + 4971 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4972 : ∃ p : ℕ, p.Prime ∧ 4972 < p ∧ p < 2 * 4972 ∧ Nat.Prime (4972 ^ 2 - 4972 + p) ∧ Nat.Prime (4972 ^ 2 + 4972 - p) :=
  ⟨5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4973 : ∃ p : ℕ, p.Prime ∧ 4973 < p ∧ p < 2 * 4973 ∧ Nat.Prime (4973 ^ 2 - 4973 + p) ∧ Nat.Prime (4973 ^ 2 + 4973 - p) :=
  ⟨6353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4974 : ∃ p : ℕ, p.Prime ∧ 4974 < p ∧ p < 2 * 4974 ∧ Nat.Prime (4974 ^ 2 - 4974 + p) ∧ Nat.Prime (4974 ^ 2 + 4974 - p) :=
  ⟨5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4975 : ∃ p : ℕ, p.Prime ∧ 4975 < p ∧ p < 2 * 4975 ∧ Nat.Prime (4975 ^ 2 - 4975 + p) ∧ Nat.Prime (4975 ^ 2 + 4975 - p) :=
  ⟨4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4976 : ∃ p : ℕ, p.Prime ∧ 4976 < p ∧ p < 2 * 4976 ∧ Nat.Prime (4976 ^ 2 - 4976 + p) ∧ Nat.Prime (4976 ^ 2 + 4976 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4977 : ∃ p : ℕ, p.Prime ∧ 4977 < p ∧ p < 2 * 4977 ∧ Nat.Prime (4977 ^ 2 - 4977 + p) ∧ Nat.Prime (4977 ^ 2 + 4977 - p) :=
  ⟨5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4978 : ∃ p : ℕ, p.Prime ∧ 4978 < p ∧ p < 2 * 4978 ∧ Nat.Prime (4978 ^ 2 - 4978 + p) ∧ Nat.Prime (4978 ^ 2 + 4978 - p) :=
  ⟨5881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4979 : ∃ p : ℕ, p.Prime ∧ 4979 < p ∧ p < 2 * 4979 ∧ Nat.Prime (4979 ^ 2 - 4979 + p) ∧ Nat.Prime (4979 ^ 2 + 4979 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4980 : ∃ p : ℕ, p.Prime ∧ 4980 < p ∧ p < 2 * 4980 ∧ Nat.Prime (4980 ^ 2 - 4980 + p) ∧ Nat.Prime (4980 ^ 2 + 4980 - p) :=
  ⟨5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4981 : ∃ p : ℕ, p.Prime ∧ 4981 < p ∧ p < 2 * 4981 ∧ Nat.Prime (4981 ^ 2 - 4981 + p) ∧ Nat.Prime (4981 ^ 2 + 4981 - p) :=
  ⟨5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4982 : ∃ p : ℕ, p.Prime ∧ 4982 < p ∧ p < 2 * 4982 ∧ Nat.Prime (4982 ^ 2 - 4982 + p) ∧ Nat.Prime (4982 ^ 2 + 4982 - p) :=
  ⟨5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4983 : ∃ p : ℕ, p.Prime ∧ 4983 < p ∧ p < 2 * 4983 ∧ Nat.Prime (4983 ^ 2 - 4983 + p) ∧ Nat.Prime (4983 ^ 2 + 4983 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4984 : ∃ p : ℕ, p.Prime ∧ 4984 < p ∧ p < 2 * 4984 ∧ Nat.Prime (4984 ^ 2 - 4984 + p) ∧ Nat.Prime (4984 ^ 2 + 4984 - p) :=
  ⟨5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4985 : ∃ p : ℕ, p.Prime ∧ 4985 < p ∧ p < 2 * 4985 ∧ Nat.Prime (4985 ^ 2 - 4985 + p) ∧ Nat.Prime (4985 ^ 2 + 4985 - p) :=
  ⟨5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4986 : ∃ p : ℕ, p.Prime ∧ 4986 < p ∧ p < 2 * 4986 ∧ Nat.Prime (4986 ^ 2 - 4986 + p) ∧ Nat.Prime (4986 ^ 2 + 4986 - p) :=
  ⟨5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4987 : ∃ p : ℕ, p.Prime ∧ 4987 < p ∧ p < 2 * 4987 ∧ Nat.Prime (4987 ^ 2 - 4987 + p) ∧ Nat.Prime (4987 ^ 2 + 4987 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4988 : ∃ p : ℕ, p.Prime ∧ 4988 < p ∧ p < 2 * 4988 ∧ Nat.Prime (4988 ^ 2 - 4988 + p) ∧ Nat.Prime (4988 ^ 2 + 4988 - p) :=
  ⟨5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4989 : ∃ p : ℕ, p.Prime ∧ 4989 < p ∧ p < 2 * 4989 ∧ Nat.Prime (4989 ^ 2 - 4989 + p) ∧ Nat.Prime (4989 ^ 2 + 4989 - p) :=
  ⟨5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4990 : ∃ p : ℕ, p.Prime ∧ 4990 < p ∧ p < 2 * 4990 ∧ Nat.Prime (4990 ^ 2 - 4990 + p) ∧ Nat.Prime (4990 ^ 2 + 4990 - p) :=
  ⟨5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4991 : ∃ p : ℕ, p.Prime ∧ 4991 < p ∧ p < 2 * 4991 ∧ Nat.Prime (4991 ^ 2 - 4991 + p) ∧ Nat.Prime (4991 ^ 2 + 4991 - p) :=
  ⟨5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4992 : ∃ p : ℕ, p.Prime ∧ 4992 < p ∧ p < 2 * 4992 ∧ Nat.Prime (4992 ^ 2 - 4992 + p) ∧ Nat.Prime (4992 ^ 2 + 4992 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4993 : ∃ p : ℕ, p.Prime ∧ 4993 < p ∧ p < 2 * 4993 ∧ Nat.Prime (4993 ^ 2 - 4993 + p) ∧ Nat.Prime (4993 ^ 2 + 4993 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4994 : ∃ p : ℕ, p.Prime ∧ 4994 < p ∧ p < 2 * 4994 ∧ Nat.Prime (4994 ^ 2 - 4994 + p) ∧ Nat.Prime (4994 ^ 2 + 4994 - p) :=
  ⟨5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4995 : ∃ p : ℕ, p.Prime ∧ 4995 < p ∧ p < 2 * 4995 ∧ Nat.Prime (4995 ^ 2 - 4995 + p) ∧ Nat.Prime (4995 ^ 2 + 4995 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4996 : ∃ p : ℕ, p.Prime ∧ 4996 < p ∧ p < 2 * 4996 ∧ Nat.Prime (4996 ^ 2 - 4996 + p) ∧ Nat.Prime (4996 ^ 2 + 4996 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4997 : ∃ p : ℕ, p.Prime ∧ 4997 < p ∧ p < 2 * 4997 ∧ Nat.Prime (4997 ^ 2 - 4997 + p) ∧ Nat.Prime (4997 ^ 2 + 4997 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4998 : ∃ p : ℕ, p.Prime ∧ 4998 < p ∧ p < 2 * 4998 ∧ Nat.Prime (4998 ^ 2 - 4998 + p) ∧ Nat.Prime (4998 ^ 2 + 4998 - p) :=
  ⟨5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4999 : ∃ p : ℕ, p.Prime ∧ 4999 < p ∧ p < 2 * 4999 ∧ Nat.Prime (4999 ^ 2 - 4999 + p) ∧ Nat.Prime (4999 ^ 2 + 4999 - p) :=
  ⟨5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5000 : ∃ p : ℕ, p.Prime ∧ 5000 < p ∧ p < 2 * 5000 ∧ Nat.Prime (5000 ^ 2 - 5000 + p) ∧ Nat.Prime (5000 ^ 2 + 5000 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5001 : ∃ p : ℕ, p.Prime ∧ 5001 < p ∧ p < 2 * 5001 ∧ Nat.Prime (5001 ^ 2 - 5001 + p) ∧ Nat.Prime (5001 ^ 2 + 5001 - p) :=
  ⟨5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ p : ℕ, p.Prime ∧ 5002 < p ∧ p < 2 * 5002 ∧ Nat.Prime (5002 ^ 2 - 5002 + p) ∧ Nat.Prime (5002 ^ 2 + 5002 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ p : ℕ, p.Prime ∧ 5003 < p ∧ p < 2 * 5003 ∧ Nat.Prime (5003 ^ 2 - 5003 + p) ∧ Nat.Prime (5003 ^ 2 + 5003 - p) :=
  ⟨6761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ p : ℕ, p.Prime ∧ 5004 < p ∧ p < 2 * 5004 ∧ Nat.Prime (5004 ^ 2 - 5004 + p) ∧ Nat.Prime (5004 ^ 2 + 5004 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ p : ℕ, p.Prime ∧ 5005 < p ∧ p < 2 * 5005 ∧ Nat.Prime (5005 ^ 2 - 5005 + p) ∧ Nat.Prime (5005 ^ 2 + 5005 - p) :=
  ⟨5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ p : ℕ, p.Prime ∧ 5006 < p ∧ p < 2 * 5006 ∧ Nat.Prime (5006 ^ 2 - 5006 + p) ∧ Nat.Prime (5006 ^ 2 + 5006 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ p : ℕ, p.Prime ∧ 5007 < p ∧ p < 2 * 5007 ∧ Nat.Prime (5007 ^ 2 - 5007 + p) ∧ Nat.Prime (5007 ^ 2 + 5007 - p) :=
  ⟨5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ p : ℕ, p.Prime ∧ 5008 < p ∧ p < 2 * 5008 ∧ Nat.Prime (5008 ^ 2 - 5008 + p) ∧ Nat.Prime (5008 ^ 2 + 5008 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ p : ℕ, p.Prime ∧ 5009 < p ∧ p < 2 * 5009 ∧ Nat.Prime (5009 ^ 2 - 5009 + p) ∧ Nat.Prime (5009 ^ 2 + 5009 - p) :=
  ⟨5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ p : ℕ, p.Prime ∧ 5010 < p ∧ p < 2 * 5010 ∧ Nat.Prime (5010 ^ 2 - 5010 + p) ∧ Nat.Prime (5010 ^ 2 + 5010 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ p : ℕ, p.Prime ∧ 5011 < p ∧ p < 2 * 5011 ∧ Nat.Prime (5011 ^ 2 - 5011 + p) ∧ Nat.Prime (5011 ^ 2 + 5011 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ p : ℕ, p.Prime ∧ 5012 < p ∧ p < 2 * 5012 ∧ Nat.Prime (5012 ^ 2 - 5012 + p) ∧ Nat.Prime (5012 ^ 2 + 5012 - p) :=
  ⟨5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ p : ℕ, p.Prime ∧ 5013 < p ∧ p < 2 * 5013 ∧ Nat.Prime (5013 ^ 2 - 5013 + p) ∧ Nat.Prime (5013 ^ 2 + 5013 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ p : ℕ, p.Prime ∧ 5014 < p ∧ p < 2 * 5014 ∧ Nat.Prime (5014 ^ 2 - 5014 + p) ∧ Nat.Prime (5014 ^ 2 + 5014 - p) :=
  ⟨5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ p : ℕ, p.Prime ∧ 5015 < p ∧ p < 2 * 5015 ∧ Nat.Prime (5015 ^ 2 - 5015 + p) ∧ Nat.Prime (5015 ^ 2 + 5015 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ p : ℕ, p.Prime ∧ 5016 < p ∧ p < 2 * 5016 ∧ Nat.Prime (5016 ^ 2 - 5016 + p) ∧ Nat.Prime (5016 ^ 2 + 5016 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ p : ℕ, p.Prime ∧ 5017 < p ∧ p < 2 * 5017 ∧ Nat.Prime (5017 ^ 2 - 5017 + p) ∧ Nat.Prime (5017 ^ 2 + 5017 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ p : ℕ, p.Prime ∧ 5018 < p ∧ p < 2 * 5018 ∧ Nat.Prime (5018 ^ 2 - 5018 + p) ∧ Nat.Prime (5018 ^ 2 + 5018 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ p : ℕ, p.Prime ∧ 5019 < p ∧ p < 2 * 5019 ∧ Nat.Prime (5019 ^ 2 - 5019 + p) ∧ Nat.Prime (5019 ^ 2 + 5019 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ p : ℕ, p.Prime ∧ 5020 < p ∧ p < 2 * 5020 ∧ Nat.Prime (5020 ^ 2 - 5020 + p) ∧ Nat.Prime (5020 ^ 2 + 5020 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 : ∃ p : ℕ, p.Prime ∧ 5021 < p ∧ p < 2 * 5021 ∧ Nat.Prime (5021 ^ 2 - 5021 + p) ∧ Nat.Prime (5021 ^ 2 + 5021 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ p : ℕ, p.Prime ∧ 5022 < p ∧ p < 2 * 5022 ∧ Nat.Prime (5022 ^ 2 - 5022 + p) ∧ Nat.Prime (5022 ^ 2 + 5022 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ p : ℕ, p.Prime ∧ 5023 < p ∧ p < 2 * 5023 ∧ Nat.Prime (5023 ^ 2 - 5023 + p) ∧ Nat.Prime (5023 ^ 2 + 5023 - p) :=
  ⟨6373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ p : ℕ, p.Prime ∧ 5024 < p ∧ p < 2 * 5024 ∧ Nat.Prime (5024 ^ 2 - 5024 + p) ∧ Nat.Prime (5024 ^ 2 + 5024 - p) :=
  ⟨5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ p : ℕ, p.Prime ∧ 5025 < p ∧ p < 2 * 5025 ∧ Nat.Prime (5025 ^ 2 - 5025 + p) ∧ Nat.Prime (5025 ^ 2 + 5025 - p) :=
  ⟨5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ p : ℕ, p.Prime ∧ 5026 < p ∧ p < 2 * 5026 ∧ Nat.Prime (5026 ^ 2 - 5026 + p) ∧ Nat.Prime (5026 ^ 2 + 5026 - p) :=
  ⟨5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ p : ℕ, p.Prime ∧ 5027 < p ∧ p < 2 * 5027 ∧ Nat.Prime (5027 ^ 2 - 5027 + p) ∧ Nat.Prime (5027 ^ 2 + 5027 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ p : ℕ, p.Prime ∧ 5028 < p ∧ p < 2 * 5028 ∧ Nat.Prime (5028 ^ 2 - 5028 + p) ∧ Nat.Prime (5028 ^ 2 + 5028 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ p : ℕ, p.Prime ∧ 5029 < p ∧ p < 2 * 5029 ∧ Nat.Prime (5029 ^ 2 - 5029 + p) ∧ Nat.Prime (5029 ^ 2 + 5029 - p) :=
  ⟨5851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ p : ℕ, p.Prime ∧ 5030 < p ∧ p < 2 * 5030 ∧ Nat.Prime (5030 ^ 2 - 5030 + p) ∧ Nat.Prime (5030 ^ 2 + 5030 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ p : ℕ, p.Prime ∧ 5031 < p ∧ p < 2 * 5031 ∧ Nat.Prime (5031 ^ 2 - 5031 + p) ∧ Nat.Prime (5031 ^ 2 + 5031 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ p : ℕ, p.Prime ∧ 5032 < p ∧ p < 2 * 5032 ∧ Nat.Prime (5032 ^ 2 - 5032 + p) ∧ Nat.Prime (5032 ^ 2 + 5032 - p) :=
  ⟨5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ p : ℕ, p.Prime ∧ 5033 < p ∧ p < 2 * 5033 ∧ Nat.Prime (5033 ^ 2 - 5033 + p) ∧ Nat.Prime (5033 ^ 2 + 5033 - p) :=
  ⟨5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ p : ℕ, p.Prime ∧ 5034 < p ∧ p < 2 * 5034 ∧ Nat.Prime (5034 ^ 2 - 5034 + p) ∧ Nat.Prime (5034 ^ 2 + 5034 - p) :=
  ⟨5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ p : ℕ, p.Prime ∧ 5035 < p ∧ p < 2 * 5035 ∧ Nat.Prime (5035 ^ 2 - 5035 + p) ∧ Nat.Prime (5035 ^ 2 + 5035 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ p : ℕ, p.Prime ∧ 5036 < p ∧ p < 2 * 5036 ∧ Nat.Prime (5036 ^ 2 - 5036 + p) ∧ Nat.Prime (5036 ^ 2 + 5036 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ p : ℕ, p.Prime ∧ 5037 < p ∧ p < 2 * 5037 ∧ Nat.Prime (5037 ^ 2 - 5037 + p) ∧ Nat.Prime (5037 ^ 2 + 5037 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ p : ℕ, p.Prime ∧ 5038 < p ∧ p < 2 * 5038 ∧ Nat.Prime (5038 ^ 2 - 5038 + p) ∧ Nat.Prime (5038 ^ 2 + 5038 - p) :=
  ⟨5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ p : ℕ, p.Prime ∧ 5039 < p ∧ p < 2 * 5039 ∧ Nat.Prime (5039 ^ 2 - 5039 + p) ∧ Nat.Prime (5039 ^ 2 + 5039 - p) :=
  ⟨5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ p : ℕ, p.Prime ∧ 5040 < p ∧ p < 2 * 5040 ∧ Nat.Prime (5040 ^ 2 - 5040 + p) ∧ Nat.Prime (5040 ^ 2 + 5040 - p) :=
  ⟨5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ p : ℕ, p.Prime ∧ 5041 < p ∧ p < 2 * 5041 ∧ Nat.Prime (5041 ^ 2 - 5041 + p) ∧ Nat.Prime (5041 ^ 2 + 5041 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ p : ℕ, p.Prime ∧ 5042 < p ∧ p < 2 * 5042 ∧ Nat.Prime (5042 ^ 2 - 5042 + p) ∧ Nat.Prime (5042 ^ 2 + 5042 - p) :=
  ⟨7109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ p : ℕ, p.Prime ∧ 5043 < p ∧ p < 2 * 5043 ∧ Nat.Prime (5043 ^ 2 - 5043 + p) ∧ Nat.Prime (5043 ^ 2 + 5043 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ p : ℕ, p.Prime ∧ 5044 < p ∧ p < 2 * 5044 ∧ Nat.Prime (5044 ^ 2 - 5044 + p) ∧ Nat.Prime (5044 ^ 2 + 5044 - p) :=
  ⟨5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ p : ℕ, p.Prime ∧ 5045 < p ∧ p < 2 * 5045 ∧ Nat.Prime (5045 ^ 2 - 5045 + p) ∧ Nat.Prime (5045 ^ 2 + 5045 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ p : ℕ, p.Prime ∧ 5046 < p ∧ p < 2 * 5046 ∧ Nat.Prime (5046 ^ 2 - 5046 + p) ∧ Nat.Prime (5046 ^ 2 + 5046 - p) :=
  ⟨5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ p : ℕ, p.Prime ∧ 5047 < p ∧ p < 2 * 5047 ∧ Nat.Prime (5047 ^ 2 - 5047 + p) ∧ Nat.Prime (5047 ^ 2 + 5047 - p) :=
  ⟨6277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ p : ℕ, p.Prime ∧ 5048 < p ∧ p < 2 * 5048 ∧ Nat.Prime (5048 ^ 2 - 5048 + p) ∧ Nat.Prime (5048 ^ 2 + 5048 - p) :=
  ⟨5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ p : ℕ, p.Prime ∧ 5049 < p ∧ p < 2 * 5049 ∧ Nat.Prime (5049 ^ 2 - 5049 + p) ∧ Nat.Prime (5049 ^ 2 + 5049 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ p : ℕ, p.Prime ∧ 5050 < p ∧ p < 2 * 5050 ∧ Nat.Prime (5050 ^ 2 - 5050 + p) ∧ Nat.Prime (5050 ^ 2 + 5050 - p) :=
  ⟨5641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4901_4925 (n : ℕ) (hlo : 4901 ≤ n) (hhi : n ≤ 4925) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4901
  · exact exists_4902
  · exact exists_4903
  · exact exists_4904
  · exact exists_4905
  · exact exists_4906
  · exact exists_4907
  · exact exists_4908
  · exact exists_4909
  · exact exists_4910
  · exact exists_4911
  · exact exists_4912
  · exact exists_4913
  · exact exists_4914
  · exact exists_4915
  · exact exists_4916
  · exact exists_4917
  · exact exists_4918
  · exact exists_4919
  · exact exists_4920
  · exact exists_4921
  · exact exists_4922
  · exact exists_4923
  · exact exists_4924
  · exact exists_4925
private theorem block_4926_4950 (n : ℕ) (hlo : 4926 ≤ n) (hhi : n ≤ 4950) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4926
  · exact exists_4927
  · exact exists_4928
  · exact exists_4929
  · exact exists_4930
  · exact exists_4931
  · exact exists_4932
  · exact exists_4933
  · exact exists_4934
  · exact exists_4935
  · exact exists_4936
  · exact exists_4937
  · exact exists_4938
  · exact exists_4939
  · exact exists_4940
  · exact exists_4941
  · exact exists_4942
  · exact exists_4943
  · exact exists_4944
  · exact exists_4945
  · exact exists_4946
  · exact exists_4947
  · exact exists_4948
  · exact exists_4949
  · exact exists_4950
private theorem block_4951_4975 (n : ℕ) (hlo : 4951 ≤ n) (hhi : n ≤ 4975) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4951
  · exact exists_4952
  · exact exists_4953
  · exact exists_4954
  · exact exists_4955
  · exact exists_4956
  · exact exists_4957
  · exact exists_4958
  · exact exists_4959
  · exact exists_4960
  · exact exists_4961
  · exact exists_4962
  · exact exists_4963
  · exact exists_4964
  · exact exists_4965
  · exact exists_4966
  · exact exists_4967
  · exact exists_4968
  · exact exists_4969
  · exact exists_4970
  · exact exists_4971
  · exact exists_4972
  · exact exists_4973
  · exact exists_4974
  · exact exists_4975
private theorem block_4976_5000 (n : ℕ) (hlo : 4976 ≤ n) (hhi : n ≤ 5000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4976
  · exact exists_4977
  · exact exists_4978
  · exact exists_4979
  · exact exists_4980
  · exact exists_4981
  · exact exists_4982
  · exact exists_4983
  · exact exists_4984
  · exact exists_4985
  · exact exists_4986
  · exact exists_4987
  · exact exists_4988
  · exact exists_4989
  · exact exists_4990
  · exact exists_4991
  · exact exists_4992
  · exact exists_4993
  · exact exists_4994
  · exact exists_4995
  · exact exists_4996
  · exact exists_4997
  · exact exists_4998
  · exact exists_4999
  · exact exists_5000
private theorem block_5001_5025 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5025) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5001
  · exact exists_5002
  · exact exists_5003
  · exact exists_5004
  · exact exists_5005
  · exact exists_5006
  · exact exists_5007
  · exact exists_5008
  · exact exists_5009
  · exact exists_5010
  · exact exists_5011
  · exact exists_5012
  · exact exists_5013
  · exact exists_5014
  · exact exists_5015
  · exact exists_5016
  · exact exists_5017
  · exact exists_5018
  · exact exists_5019
  · exact exists_5020
  · exact exists_5021
  · exact exists_5022
  · exact exists_5023
  · exact exists_5024
  · exact exists_5025
private theorem block_5026_5050 (n : ℕ) (hlo : 5026 ≤ n) (hhi : n ≤ 5050) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5026
  · exact exists_5027
  · exact exists_5028
  · exact exists_5029
  · exact exists_5030
  · exact exists_5031
  · exact exists_5032
  · exact exists_5033
  · exact exists_5034
  · exact exists_5035
  · exact exists_5036
  · exact exists_5037
  · exact exists_5038
  · exact exists_5039
  · exact exists_5040
  · exact exists_5041
  · exact exists_5042
  · exact exists_5043
  · exact exists_5044
  · exact exists_5045
  · exact exists_5046
  · exact exists_5047
  · exact exists_5048
  · exact exists_5049
  · exact exists_5050

private theorem of_range (n : ℕ) (hlo : 4901 ≤ n) (hN : n ≤ 5050) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  rcases Nat.lt_or_ge n 4926 with h4926 | h4926
  · exact block_4901_4925 n hlo (Nat.lt_succ_iff.mp h4926)
  rcases Nat.lt_or_ge n 4951 with h4951 | h4951
  · exact block_4926_4950 n h4926 (Nat.lt_succ_iff.mp h4951)
  rcases Nat.lt_or_ge n 4976 with h4976 | h4976
  · exact block_4951_4975 n h4951 (Nat.lt_succ_iff.mp h4976)
  rcases Nat.lt_or_ge n 5001 with h5001 | h5001
  · exact block_4976_5000 n h4976 (Nat.lt_succ_iff.mp h5001)
  rcases Nat.lt_or_ge n 5026 with h5026 | h5026
  · exact block_5001_5025 n h5001 (Nat.lt_succ_iff.mp h5026)
  exact block_5026_5050 n h5026 hN

def H1 : Prop := ∀ n : ℕ, 4900 < n → n ≤ 5050 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop := ∀ n : ℕ, 5050 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
