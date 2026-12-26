import OMAReductions.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256855.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ x y : ℕ, ∃ z : ℤ, (1901 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, 12, by norm_num⟩
private theorem exists_1902 : ∃ x y : ℕ, ∃ z : ℤ, (1902 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, 25, by norm_num⟩
private theorem exists_1903 : ∃ x y : ℕ, ∃ z : ℤ, (1903 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 1, 25, by norm_num⟩
private theorem exists_1904 : ∃ x y : ℕ, ∃ z : ℤ, (1904 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, -18, by norm_num⟩
private theorem exists_1905 : ∃ x y : ℕ, ∃ z : ℤ, (1905 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, 7, by norm_num⟩
private theorem exists_1906 : ∃ x y : ℕ, ∃ z : ℤ, (1906 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 34, 7, by norm_num⟩
private theorem exists_1907 : ∃ x y : ℕ, ∃ z : ℤ, (1907 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, 25, by norm_num⟩
private theorem exists_1908 : ∃ x y : ℕ, ∃ z : ℤ, (1908 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 2, 25, by norm_num⟩
private theorem exists_1909 : ∃ x y : ℕ, ∃ z : ℤ, (1909 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, -23, by norm_num⟩
private theorem exists_1910 : ∃ x y : ℕ, ∃ z : ℤ, (1910 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 15, -23, by norm_num⟩
private theorem exists_1911 : ∃ x y : ℕ, ∃ z : ℤ, (1911 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 14, 23, by norm_num⟩
private theorem exists_1912 : ∃ x y : ℕ, ∃ z : ℤ, (1912 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, -21, by norm_num⟩
private theorem exists_1913 : ∃ x y : ℕ, ∃ z : ℤ, (1913 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 20, -21, by norm_num⟩
private theorem exists_1914 : ∃ x y : ℕ, ∃ z : ℤ, (1914 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 15, -23, by norm_num⟩
private theorem exists_1915 : ∃ x y : ℕ, ∃ z : ℤ, (1915 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, 25, by norm_num⟩
private theorem exists_1916 : ∃ x y : ℕ, ∃ z : ℤ, (1916 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 17, 22, by norm_num⟩
private theorem exists_1917 : ∃ x y : ℕ, ∃ z : ℤ, (1917 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 22, -20, by norm_num⟩
private theorem exists_1918 : ∃ x y : ℕ, ∃ z : ℤ, (1918 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 22, -20, by norm_num⟩
private theorem exists_1919 : ∃ x y : ℕ, ∃ z : ℤ, (1919 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 2, 25, by norm_num⟩
private theorem exists_1920 : ∃ x y : ℕ, ∃ z : ℤ, (1920 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 3, 25, by norm_num⟩
private theorem exists_1921 : ∃ x y : ℕ, ∃ z : ℤ, (1921 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 17, 22, by norm_num⟩
private theorem exists_1922 : ∃ x y : ℕ, ∃ z : ℤ, (1922 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 22, -20, by norm_num⟩
private theorem exists_1923 : ∃ x y : ℕ, ∃ z : ℤ, (1923 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 14, 23, by norm_num⟩
private theorem exists_1924 : ∃ x y : ℕ, ∃ z : ℤ, (1924 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 20, -21, by norm_num⟩
private theorem exists_1925 : ∃ x y : ℕ, ∃ z : ℤ, (1925 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 18, -22, by norm_num⟩
private theorem exists_1926 : ∃ x y : ℕ, ∃ z : ℤ, (1926 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, 25, by norm_num⟩
private theorem exists_1927 : ∃ x y : ℕ, ∃ z : ℤ, (1927 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, -25, by norm_num⟩
private theorem exists_1928 : ∃ x y : ℕ, ∃ z : ℤ, (1928 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 7, -25, by norm_num⟩
private theorem exists_1929 : ∃ x y : ℕ, ∃ z : ℤ, (1929 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 22, -20, by norm_num⟩
private theorem exists_1930 : ∃ x y : ℕ, ∃ z : ℤ, (1930 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 18, -22, by norm_num⟩
private theorem exists_1931 : ∃ x y : ℕ, ∃ z : ℤ, (1931 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 4, 25, by norm_num⟩
private theorem exists_1932 : ∃ x y : ℕ, ∃ z : ℤ, (1932 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 7, -25, by norm_num⟩
private theorem exists_1933 : ∃ x y : ℕ, ∃ z : ℤ, (1933 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 14, 23, by norm_num⟩
private theorem exists_1934 : ∃ x y : ℕ, ∃ z : ℤ, (1934 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 20, -21, by norm_num⟩
private theorem exists_1935 : ∃ x y : ℕ, ∃ z : ℤ, (1935 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, -8, by norm_num⟩
private theorem exists_1936 : ∃ x y : ℕ, ∃ z : ℤ, (1936 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 29, -15, by norm_num⟩
private theorem exists_1937 : ∃ x y : ℕ, ∃ z : ℤ, (1937 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 29, -15, by norm_num⟩
private theorem exists_1938 : ∃ x y : ℕ, ∃ z : ℤ, (1938 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 4, 25, by norm_num⟩
private theorem exists_1939 : ∃ x y : ℕ, ∃ z : ℤ, (1939 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, 24, by norm_num⟩
private theorem exists_1940 : ∃ x y : ℕ, ∃ z : ℤ, (1940 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, 25, by norm_num⟩
private theorem exists_1941 : ∃ x y : ℕ, ∃ z : ℤ, (1941 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, 25, by norm_num⟩
private theorem exists_1942 : ∃ x y : ℕ, ∃ z : ℤ, (1942 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 28, -16, by norm_num⟩
private theorem exists_1943 : ∃ x y : ℕ, ∃ z : ℤ, (1943 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 28, -16, by norm_num⟩
private theorem exists_1944 : ∃ x y : ℕ, ∃ z : ℤ, (1944 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 11, 24, by norm_num⟩
private theorem exists_1945 : ∃ x y : ℕ, ∃ z : ℤ, (1945 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 5, 25, by norm_num⟩
private theorem exists_1946 : ∃ x y : ℕ, ∃ z : ℤ, (1946 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 14, 23, by norm_num⟩
private theorem exists_1947 : ∃ x y : ℕ, ∃ z : ℤ, (1947 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 28, -16, by norm_num⟩
private theorem exists_1948 : ∃ x y : ℕ, ∃ z : ℤ, (1948 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 29, -15, by norm_num⟩
private theorem exists_1949 : ∃ x y : ℕ, ∃ z : ℤ, (1949 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 7, -25, by norm_num⟩
private theorem exists_1950 : ∃ x y : ℕ, ∃ z : ℤ, (1950 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 8, -25, by norm_num⟩
private theorem exists_1951 : ∃ x y : ℕ, ∃ z : ℤ, (1951 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, -13, by norm_num⟩
private theorem exists_1952 : ∃ x y : ℕ, ∃ z : ℤ, (1952 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 31, -13, by norm_num⟩
private theorem exists_1953 : ∃ x y : ℕ, ∃ z : ℤ, (1953 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨6, 1, 25, by norm_num⟩
private theorem exists_1954 : ∃ x y : ℕ, ∃ z : ℤ, (1954 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, 21, by norm_num⟩
private theorem exists_1955 : ∃ x y : ℕ, ∃ z : ℤ, (1955 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, 23, by norm_num⟩
private theorem exists_1956 : ∃ x y : ℕ, ∃ z : ℤ, (1956 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 16, -23, by norm_num⟩
private theorem exists_1957 : ∃ x y : ℕ, ∃ z : ℤ, (1957 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 6, 25, by norm_num⟩
private theorem exists_1958 : ∃ x y : ℕ, ∃ z : ℤ, (1958 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 6, 25, by norm_num⟩
private theorem exists_1959 : ∃ x y : ℕ, ∃ z : ℤ, (1959 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 20, 21, by norm_num⟩
private theorem exists_1960 : ∃ x y : ℕ, ∃ z : ℤ, (1960 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 33, 10, by norm_num⟩
private theorem exists_1961 : ∃ x y : ℕ, ∃ z : ℤ, (1961 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 33, 10, by norm_num⟩
private theorem exists_1962 : ∃ x y : ℕ, ∃ z : ℤ, (1962 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 36, 0, by norm_num⟩
private theorem exists_1963 : ∃ x y : ℕ, ∃ z : ℤ, (1963 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 36, 0, by norm_num⟩
private theorem exists_1964 : ∃ x y : ℕ, ∃ z : ℤ, (1964 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 13, -24, by norm_num⟩
private theorem exists_1965 : ∃ x y : ℕ, ∃ z : ℤ, (1965 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 13, -24, by norm_num⟩
private theorem exists_1966 : ∃ x y : ℕ, ∃ z : ℤ, (1966 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 29, 15, by norm_num⟩
private theorem exists_1967 : ∃ x y : ℕ, ∃ z : ℤ, (1967 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 30, 14, by norm_num⟩
private theorem exists_1968 : ∃ x y : ℕ, ∃ z : ℤ, (1968 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 30, 14, by norm_num⟩
private theorem exists_1969 : ∃ x y : ℕ, ∃ z : ℤ, (1969 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 18, 22, by norm_num⟩
private theorem exists_1970 : ∃ x y : ℕ, ∃ z : ℤ, (1970 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 18, 22, by norm_num⟩
private theorem exists_1971 : ∃ x y : ℕ, ∃ z : ℤ, (1971 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 29, 15, by norm_num⟩
private theorem exists_1972 : ∃ x y : ℕ, ∃ z : ℤ, (1972 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, -12, by norm_num⟩
private theorem exists_1973 : ∃ x y : ℕ, ∃ z : ℤ, (1973 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, -12, by norm_num⟩
private theorem exists_1974 : ∃ x y : ℕ, ∃ z : ℤ, (1974 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 12, 24, by norm_num⟩
private theorem exists_1975 : ∃ x y : ℕ, ∃ z : ℤ, (1975 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 12, 24, by norm_num⟩
private theorem exists_1976 : ∃ x y : ℕ, ∃ z : ℤ, (1976 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, -25, by norm_num⟩
private theorem exists_1977 : ∃ x y : ℕ, ∃ z : ℤ, (1977 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, 25, by norm_num⟩
private theorem exists_1978 : ∃ x y : ℕ, ∃ z : ℤ, (1978 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 24, 19, by norm_num⟩
private theorem exists_1979 : ∃ x y : ℕ, ∃ z : ℤ, (1979 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 24, 19, by norm_num⟩
private theorem exists_1980 : ∃ x y : ℕ, ∃ z : ℤ, (1980 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨11, 8, -24, by norm_num⟩
private theorem exists_1981 : ∃ x y : ℕ, ∃ z : ℤ, (1981 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, -22, by norm_num⟩
private theorem exists_1982 : ∃ x y : ℕ, ∃ z : ℤ, (1982 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 19, -22, by norm_num⟩
private theorem exists_1983 : ∃ x y : ℕ, ∃ z : ℤ, (1983 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 24, 19, by norm_num⟩
private theorem exists_1984 : ∃ x y : ℕ, ∃ z : ℤ, (1984 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 32, -12, by norm_num⟩
private theorem exists_1985 : ∃ x y : ℕ, ∃ z : ℤ, (1985 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 23, -20, by norm_num⟩
private theorem exists_1986 : ∃ x y : ℕ, ∃ z : ℤ, (1986 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 36, -3, by norm_num⟩
private theorem exists_1987 : ∃ x y : ℕ, ∃ z : ℤ, (1987 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 36, -3, by norm_num⟩
private theorem exists_1988 : ∃ x y : ℕ, ∃ z : ℤ, (1988 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 9, -25, by norm_num⟩
private theorem exists_1989 : ∃ x y : ℕ, ∃ z : ℤ, (1989 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 7, 25, by norm_num⟩
private theorem exists_1990 : ∃ x y : ℕ, ∃ z : ℤ, (1990 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 23, -20, by norm_num⟩
private theorem exists_1991 : ∃ x y : ℕ, ∃ z : ℤ, (1991 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 27, 17, by norm_num⟩
private theorem exists_1992 : ∃ x y : ℕ, ∃ z : ℤ, (1992 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 36, 3, by norm_num⟩
private theorem exists_1993 : ∃ x y : ℕ, ∃ z : ℤ, (1993 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 36, 3, by norm_num⟩
private theorem exists_1994 : ∃ x y : ℕ, ∃ z : ℤ, (1994 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 32, -12, by norm_num⟩
private theorem exists_1995 : ∃ x y : ℕ, ∃ z : ℤ, (1995 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 35, -7, by norm_num⟩
private theorem exists_1996 : ∃ x y : ℕ, ∃ z : ℤ, (1996 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, 12, by norm_num⟩
private theorem exists_1997 : ∃ x y : ℕ, ∃ z : ℤ, (1997 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, 12, by norm_num⟩
private theorem exists_1998 : ∃ x y : ℕ, ∃ z : ℤ, (1998 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 36, -3, by norm_num⟩
private theorem exists_1999 : ∃ x y : ℕ, ∃ z : ℤ, (1999 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 7, 25, by norm_num⟩
private theorem exists_2000 : ∃ x y : ℕ, ∃ z : ℤ, (2000 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 8, 25, by norm_num⟩
private theorem exists_2001 : ∃ x y : ℕ, ∃ z : ℤ, (2001 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 8, 25, by norm_num⟩
private theorem exists_2002 : ∃ x y : ℕ, ∃ z : ℤ, (2002 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, -26, by norm_num⟩
private theorem exists_2003 : ∃ x y : ℕ, ∃ z : ℤ, (2003 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, 9, by norm_num⟩
private theorem exists_2004 : ∃ x y : ℕ, ∃ z : ℤ, (2004 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, -26, by norm_num⟩
private theorem exists_2005 : ∃ x y : ℕ, ∃ z : ℤ, (2005 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 10, -25, by norm_num⟩
private theorem exists_2006 : ∃ x y : ℕ, ∃ z : ℤ, (2006 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 17, -23, by norm_num⟩
private theorem exists_2007 : ∃ x y : ℕ, ∃ z : ℤ, (2007 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 17, -23, by norm_num⟩
private theorem exists_2008 : ∃ x y : ℕ, ∃ z : ℤ, (2008 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 34, 9, by norm_num⟩
private theorem exists_2009 : ∃ x y : ℕ, ∃ z : ℤ, (2009 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, -26, by norm_num⟩
private theorem exists_2010 : ∃ x y : ℕ, ∃ z : ℤ, (2010 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 2, -26, by norm_num⟩
private theorem exists_2011 : ∃ x y : ℕ, ∃ z : ℤ, (2011 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 17, -23, by norm_num⟩
private theorem exists_2012 : ∃ x y : ℕ, ∃ z : ℤ, (2012 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 13, 24, by norm_num⟩
private theorem exists_2013 : ∃ x y : ℕ, ∃ z : ℤ, (2013 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 13, 24, by norm_num⟩
private theorem exists_2014 : ∃ x y : ℕ, ∃ z : ℤ, (2014 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, -19, by norm_num⟩
private theorem exists_2015 : ∃ x y : ℕ, ∃ z : ℤ, (2015 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 25, -19, by norm_num⟩
private theorem exists_2016 : ∃ x y : ℕ, ∃ z : ℤ, (2016 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 21, 21, by norm_num⟩
private theorem exists_2017 : ∃ x y : ℕ, ∃ z : ℤ, (2017 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, -26, by norm_num⟩
private theorem exists_2018 : ∃ x y : ℕ, ∃ z : ℤ, (2018 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 3, -26, by norm_num⟩
private theorem exists_2019 : ∃ x y : ℕ, ∃ z : ℤ, (2019 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 25, -19, by norm_num⟩
private theorem exists_2020 : ∃ x y : ℕ, ∃ z : ℤ, (2020 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 23, -20, by norm_num⟩
private theorem exists_2021 : ∃ x y : ℕ, ∃ z : ℤ, (2021 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 21, 21, by norm_num⟩
private theorem exists_2022 : ∃ x y : ℕ, ∃ z : ℤ, (2022 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 3, -26, by norm_num⟩
private theorem exists_2023 : ∃ x y : ℕ, ∃ z : ℤ, (2023 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨6, 32, -12, by norm_num⟩
private theorem exists_2024 : ∃ x y : ℕ, ∃ z : ℤ, (2024 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 33, 11, by norm_num⟩
private theorem exists_2025 : ∃ x y : ℕ, ∃ z : ℤ, (2025 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, 22, by norm_num⟩
private theorem exists_2026 : ∃ x y : ℕ, ∃ z : ℤ, (2026 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, 25, by norm_num⟩
private theorem exists_2027 : ∃ x y : ℕ, ∃ z : ℤ, (2027 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 9, 25, by norm_num⟩
private theorem exists_2028 : ∃ x y : ℕ, ∃ z : ℤ, (2028 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, -26, by norm_num⟩
private theorem exists_2029 : ∃ x y : ℕ, ∃ z : ℤ, (2029 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 4, -26, by norm_num⟩
private theorem exists_2030 : ∃ x y : ℕ, ∃ z : ℤ, (2030 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 19, 22, by norm_num⟩
private theorem exists_2031 : ∃ x y : ℕ, ∃ z : ℤ, (2031 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, -14, by norm_num⟩
private theorem exists_2032 : ∃ x y : ℕ, ∃ z : ℤ, (2032 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 36, -5, by norm_num⟩
private theorem exists_2033 : ∃ x y : ℕ, ∃ z : ℤ, (2033 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 36, -5, by norm_num⟩
private theorem exists_2034 : ∃ x y : ℕ, ∃ z : ℤ, (2034 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 13, 24, by norm_num⟩
private theorem exists_2035 : ∃ x y : ℕ, ∃ z : ℤ, (2035 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 8, 25, by norm_num⟩
private theorem exists_2036 : ∃ x y : ℕ, ∃ z : ℤ, (2036 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 31, -14, by norm_num⟩
private theorem exists_2037 : ∃ x y : ℕ, ∃ z : ℤ, (2037 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, -25, by norm_num⟩
private theorem exists_2038 : ∃ x y : ℕ, ∃ z : ℤ, (2038 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 11, -25, by norm_num⟩
private theorem exists_2039 : ∃ x y : ℕ, ∃ z : ℤ, (2039 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 22, -21, by norm_num⟩
private theorem exists_2040 : ∃ x y : ℕ, ∃ z : ℤ, (2040 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, -22, by norm_num⟩
private theorem exists_2041 : ∃ x y : ℕ, ∃ z : ℤ, (2041 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, -10, by norm_num⟩
private theorem exists_2042 : ∃ x y : ℕ, ∃ z : ℤ, (2042 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, -26, by norm_num⟩
private theorem exists_2043 : ∃ x y : ℕ, ∃ z : ℤ, (2043 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, -26, by norm_num⟩
private theorem exists_2044 : ∃ x y : ℕ, ∃ z : ℤ, (2044 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 22, -21, by norm_num⟩
private theorem exists_2045 : ∃ x y : ℕ, ∃ z : ℤ, (2045 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 20, -22, by norm_num⟩
private theorem exists_2046 : ∃ x y : ℕ, ∃ z : ℤ, (2046 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, -13, by norm_num⟩
private theorem exists_2047 : ∃ x y : ℕ, ∃ z : ℤ, (2047 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, -13, by norm_num⟩
private theorem exists_2048 : ∃ x y : ℕ, ∃ z : ℤ, (2048 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 9, 25, by norm_num⟩
private theorem exists_2049 : ∃ x y : ℕ, ∃ z : ℤ, (2049 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, -24, by norm_num⟩
private theorem exists_2050 : ∃ x y : ℕ, ∃ z : ℤ, (2050 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 15, -24, by norm_num⟩

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

def H2 : Prop := ∀ n : ℕ, 2050 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
