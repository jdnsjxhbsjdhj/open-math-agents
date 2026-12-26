import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1901 + r :=
  ⟨1, 5, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1902 + r :=
  ⟨0, 5, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1903 + r :=
  ⟨1, 5, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1904 + r :=
  ⟨0, 5, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1905 + r :=
  ⟨0, 2, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1906 + r :=
  ⟨2, 11, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1907 + r :=
  ⟨1, 11, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1908 + r :=
  ⟨0, 11, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1909 + r :=
  ⟨1, 3, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1910 + r :=
  ⟨0, 3, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1911 + r :=
  ⟨0, 2, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1912 + r :=
  ⟨2, 5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1913 + r :=
  ⟨1, 5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1914 + r :=
  ⟨0, 5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1915 + r :=
  ⟨1, 3, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1916 + r :=
  ⟨0, 3, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1917 + r :=
  ⟨0, 2, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1918 + r :=
  ⟨2, 7, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1919 + r :=
  ⟨1, 7, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1920 + r :=
  ⟨0, 7, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1921 + r :=
  ⟨1, 3, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1922 + r :=
  ⟨0, 3, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1923 + r :=
  ⟨3, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1924 + r :=
  ⟨2, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1925 + r :=
  ⟨1, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1926 + r :=
  ⟨0, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1927 + r :=
  ⟨1, 7, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1928 + r :=
  ⟨0, 7, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1929 + r :=
  ⟨3, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1930 + r :=
  ⟨2, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1931 + r :=
  ⟨1, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1932 + r :=
  ⟨0, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1933 + r :=
  ⟨1, 29, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1934 + r :=
  ⟨0, 29, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1935 + r :=
  ⟨0, 2, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1936 + r :=
  ⟨1, 2, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1937 + r :=
  ⟨0, 2, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1938 + r :=
  ⟨0, 5, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1939 + r :=
  ⟨1, 3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1940 + r :=
  ⟨0, 3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1941 + r :=
  ⟨1, 3, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1942 + r :=
  ⟨0, 3, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1943 + r :=
  ⟨1, 11, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1944 + r :=
  ⟨0, 11, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1945 + r :=
  ⟨1, 13, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1946 + r :=
  ⟨0, 13, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1947 + r :=
  ⟨3, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1948 + r :=
  ⟨2, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1949 + r :=
  ⟨1, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1950 + r :=
  ⟨0, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1951 + r :=
  ⟨1, 11, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1952 + r :=
  ⟨0, 11, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1953 + r :=
  ⟨0, 2, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1954 + r :=
  ⟨1, 2, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1955 + r :=
  ⟨0, 2, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1956 + r :=
  ⟨0, 5, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1957 + r :=
  ⟨1, 3, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1958 + r :=
  ⟨0, 3, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1959 + r :=
  ⟨1, 3, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1960 + r :=
  ⟨0, 3, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1961 + r :=
  ⟨1, 7, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1962 + r :=
  ⟨0, 7, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1963 + r :=
  ⟨1, 29, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1964 + r :=
  ⟨0, 29, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1965 + r :=
  ⟨3, 11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1966 + r :=
  ⟨2, 11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1967 + r :=
  ⟨1, 11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1968 + r :=
  ⟨0, 11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1969 + r :=
  ⟨1, 13, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1970 + r :=
  ⟨0, 13, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1971 + r :=
  ⟨3, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1972 + r :=
  ⟨2, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1973 + r :=
  ⟨1, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1974 + r :=
  ⟨0, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1975 + r :=
  ⟨1, 5, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1976 + r :=
  ⟨0, 5, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1977 + r :=
  ⟨0, 2, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1978 + r :=
  ⟨2, 7, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1979 + r :=
  ⟨1, 7, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1980 + r :=
  ⟨0, 7, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1981 + r :=
  ⟨1, 3, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1982 + r :=
  ⟨0, 3, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1983 + r :=
  ⟨0, 2, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1984 + r :=
  ⟨2, 17, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1985 + r :=
  ⟨1, 17, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1986 + r :=
  ⟨0, 17, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1987 + r :=
  ⟨1, 3, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1988 + r :=
  ⟨0, 3, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1989 + r :=
  ⟨2, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1990 + r :=
  ⟨1, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1991 + r :=
  ⟨0, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1992 + r :=
  ⟨0, 11, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1993 + r :=
  ⟨1, 11, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1994 + r :=
  ⟨0, 11, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1995 + r :=
  ⟨1, 3, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1996 + r :=
  ⟨0, 3, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1997 + r :=
  ⟨0, 2, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1998 + r :=
  ⟨0, 5, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1999 + r :=
  ⟨1, 7, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2000 + r :=
  ⟨0, 7, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2001 + r :=
  ⟨0, 2, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2002 + r :=
  ⟨0, 3, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2003 + r :=
  ⟨0, 2, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2004 + r :=
  ⟨0, 5, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2005 + r :=
  ⟨1, 3, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2006 + r :=
  ⟨0, 3, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2007 + r :=
  ⟨0, 2, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2008 + r :=
  ⟨0, 3, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2009 + r :=
  ⟨1, 11, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2010 + r :=
  ⟨0, 11, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2011 + r :=
  ⟨1, 3, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2012 + r :=
  ⟨0, 3, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2013 + r :=
  ⟨2, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2014 + r :=
  ⟨1, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2015 + r :=
  ⟨0, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2016 + r :=
  ⟨0, 13, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2017 + r :=
  ⟨1, 5, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2018 + r :=
  ⟨0, 5, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2019 + r :=
  ⟨1, 3, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2020 + r :=
  ⟨0, 3, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2021 + r :=
  ⟨0, 2, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2022 + r :=
  ⟨0, 5, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2023 + r :=
  ⟨1, 5, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2024 + r :=
  ⟨0, 5, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2025 + r :=
  ⟨1, 3, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2026 + r :=
  ⟨0, 3, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2027 + r :=
  ⟨1, 5, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2028 + r :=
  ⟨0, 5, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2029 + r :=
  ⟨1, 13, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2030 + r :=
  ⟨0, 13, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2031 + r :=
  ⟨0, 2, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2032 + r :=
  ⟨1, 2, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2033 + r :=
  ⟨0, 2, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2034 + r :=
  ⟨0, 11, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2035 + r :=
  ⟨1, 3, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2036 + r :=
  ⟨0, 3, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2037 + r :=
  ⟨1, 3, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2038 + r :=
  ⟨0, 3, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2039 + r :=
  ⟨1, 13, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2040 + r :=
  ⟨0, 13, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2041 + r :=
  ⟨1, 5, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2042 + r :=
  ⟨0, 5, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2043 + r :=
  ⟨0, 2, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2044 + r :=
  ⟨2, 7, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2045 + r :=
  ⟨1, 7, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2046 + r :=
  ⟨0, 7, 1997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2047 + r :=
  ⟨1, 3, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2048 + r :=
  ⟨0, 3, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2049 + r :=
  ⟨3, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2050 + r :=
  ⟨2, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1926_1950 (n : ℕ) (hlo : 1926 ≤ n) (hhi : n ≤ 1950) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1951_1975 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 1975) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1976_2000 (n : ℕ) (hlo : 1976 ≤ n) (hhi : n ≤ 2000) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_2001_2025 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2025) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_2026_2050 (n : ℕ) (hlo : 2026 ≤ n) (hhi : n ≤ 2050) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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

private theorem of_range (n : ℕ) (hlo : 1901 ≤ n) (hN : n ≤ 2050) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1926 with h1926 | h1926
  · exact block_1901_1925 n hlo (Nat.lt_succ_iff.mp h1926) h0
  rcases Nat.lt_or_ge n 1951 with h1951 | h1951
  · exact block_1926_1950 n h1926 (Nat.lt_succ_iff.mp h1951) h0
  rcases Nat.lt_or_ge n 1976 with h1976 | h1976
  · exact block_1951_1975 n h1951 (Nat.lt_succ_iff.mp h1976) h0
  rcases Nat.lt_or_ge n 2001 with h2001 | h2001
  · exact block_1976_2000 n h1976 (Nat.lt_succ_iff.mp h2001) h0
  rcases Nat.lt_or_ge n 2026 with h2026 | h2026
  · exact block_2001_2025 n h2001 (Nat.lt_succ_iff.mp h2026) h0
  exact block_2026_2050 n h2026 hN h0

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 2050 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
