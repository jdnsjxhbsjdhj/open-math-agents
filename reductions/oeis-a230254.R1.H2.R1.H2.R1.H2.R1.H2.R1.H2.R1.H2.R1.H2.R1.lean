import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ p q : ℕ, p + q = 1901 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1898, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p q : ℕ, p + q = 1902 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1900, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p q : ℕ, p + q = 1903 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1892, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p q : ℕ, p + q = 1904 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p q : ℕ, p + q = 1905 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1900, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p q : ℕ, p + q = 1906 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1904, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p q : ℕ, p + q = 1907 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1894, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p q : ℕ, p + q = 1908 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1897, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p q : ℕ, p + q = 1909 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1892, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p q : ℕ, p + q = 1910 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p q : ℕ, p + q = 1911 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1894, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p q : ℕ, p + q = 1912 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1905, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p q : ℕ, p + q = 1913 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1910, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p q : ℕ, p + q = 1914 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p q : ℕ, p + q = 1915 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1856, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p q : ℕ, p + q = 1916 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1893, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p q : ℕ, p + q = 1917 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1912, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p q : ℕ, p + q = 1918 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p q : ℕ, p + q = 1919 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1916, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p q : ℕ, p + q = 1920 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p q : ℕ, p + q = 1921 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1916, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ p q : ℕ, p + q = 1922 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p q : ℕ, p + q = 1923 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1894, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p q : ℕ, p + q = 1924 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p q : ℕ, p + q = 1925 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1918, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p q : ℕ, p + q = 1926 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1924, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p q : ℕ, p + q = 1927 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1920, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p q : ℕ, p + q = 1928 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1925, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p q : ℕ, p + q = 1929 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1926, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p q : ℕ, p + q = 1930 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p q : ℕ, p + q = 1931 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1926, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p q : ℕ, p + q = 1932 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p q : ℕ, p + q = 1933 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1920, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p q : ℕ, p + q = 1934 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p q : ℕ, p + q = 1935 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p q : ℕ, p + q = 1936 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p q : ℕ, p + q = 1937 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1924, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p q : ℕ, p + q = 1938 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p q : ℕ, p + q = 1939 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1922, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p q : ℕ, p + q = 1940 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p q : ℕ, p + q = 1941 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1938, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p q : ℕ, p + q = 1942 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p q : ℕ, p + q = 1943 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p q : ℕ, p + q = 1944 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p q : ℕ, p + q = 1945 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p q : ℕ, p + q = 1946 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p q : ℕ, p + q = 1947 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p q : ℕ, p + q = 1948 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1905, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p q : ℕ, p + q = 1949 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1936, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p q : ℕ, p + q = 1950 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p q : ℕ, p + q = 1951 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1946, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p q : ℕ, p + q = 1952 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p q : ℕ, p + q = 1953 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 1912, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p q : ℕ, p + q = 1954 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p q : ℕ, p + q = 1955 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p q : ℕ, p + q = 1956 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p q : ℕ, p + q = 1957 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1952, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p q : ℕ, p + q = 1958 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p q : ℕ, p + q = 1959 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p q : ℕ, p + q = 1960 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨359, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p q : ℕ, p + q = 1961 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p q : ℕ, p + q = 1962 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1959, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p q : ℕ, p + q = 1963 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p q : ℕ, p + q = 1964 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1961, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p q : ℕ, p + q = 1965 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1960, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p q : ℕ, p + q = 1966 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p q : ℕ, p + q = 1967 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1964, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p q : ℕ, p + q = 1968 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1965, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p q : ℕ, p + q = 1969 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1956, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p q : ℕ, p + q = 1970 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1968, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p q : ℕ, p + q = 1971 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p q : ℕ, p + q = 1972 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p q : ℕ, p + q = 1973 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1960, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p q : ℕ, p + q = 1974 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p q : ℕ, p + q = 1975 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1968, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p q : ℕ, p + q = 1976 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p q : ℕ, p + q = 1977 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p q : ℕ, p + q = 1978 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p q : ℕ, p + q = 1979 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1974, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q : ℕ, p + q = 1980 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨167, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q : ℕ, p + q = 1981 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q : ℕ, p + q = 1982 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q : ℕ, p + q = 1983 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1972, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q : ℕ, p + q = 1984 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q : ℕ, p + q = 1985 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1968, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q : ℕ, p + q = 1986 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q : ℕ, p + q = 1987 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1968, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q : ℕ, p + q = 1988 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q : ℕ, p + q = 1989 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1984, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q : ℕ, p + q = 1990 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q : ℕ, p + q = 1991 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1984, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q : ℕ, p + q = 1992 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1981, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q : ℕ, p + q = 1993 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1962, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q : ℕ, p + q = 1994 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q : ℕ, p + q = 1995 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨137, 1858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q : ℕ, p + q = 1996 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q : ℕ, p + q = 1997 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1994, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q : ℕ, p + q = 1998 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q : ℕ, p + q = 1999 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1986, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q : ℕ, p + q = 2000 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q : ℕ, p + q = 2001 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1990, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q : ℕ, p + q = 2002 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2000, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q : ℕ, p + q = 2003 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2000, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q : ℕ, p + q = 2004 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q : ℕ, p + q = 2005 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1998, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q : ℕ, p + q = 2006 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q : ℕ, p + q = 2007 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2002, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q : ℕ, p + q = 2008 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q : ℕ, p + q = 2009 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q : ℕ, p + q = 2010 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q : ℕ, p + q = 2011 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2004, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q : ℕ, p + q = 2012 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q : ℕ, p + q = 2013 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2010, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q : ℕ, p + q = 2014 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2012, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q : ℕ, p + q = 2015 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1996, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q : ℕ, p + q = 2016 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q : ℕ, p + q = 2017 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2012, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q : ℕ, p + q = 2018 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q : ℕ, p + q = 2019 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q : ℕ, p + q = 2020 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q : ℕ, p + q = 2021 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2008, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q : ℕ, p + q = 2022 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q : ℕ, p + q = 2023 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2012, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q : ℕ, p + q = 2024 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q : ℕ, p + q = 2025 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨89, 1936, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q : ℕ, p + q = 2026 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2024, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q : ℕ, p + q = 2027 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2024, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q : ℕ, p + q = 2028 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q : ℕ, p + q = 2029 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2024, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q : ℕ, p + q = 2030 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q : ℕ, p + q = 2031 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2028, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q : ℕ, p + q = 2032 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q : ℕ, p + q = 2033 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2010, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q : ℕ, p + q = 2034 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q : ℕ, p + q = 2035 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2030, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q : ℕ, p + q = 2036 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q : ℕ, p + q = 2037 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2026, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q : ℕ, p + q = 2038 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q : ℕ, p + q = 2039 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q : ℕ, p + q = 2040 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q : ℕ, p + q = 2041 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2028, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q : ℕ, p + q = 2042 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q : ℕ, p + q = 2043 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 2014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q : ℕ, p + q = 2044 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨67, 1977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q : ℕ, p + q = 2045 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q : ℕ, p + q = 2046 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2044, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q : ℕ, p + q = 2047 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q : ℕ, p + q = 2048 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2045, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q : ℕ, p + q = 2049 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2046, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q : ℕ, p + q = 2050 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 2050 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
