import OMAReductions.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H2.R1.H2.R1.H2.R1 at n = 2032 (cases in [1883, 2032]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1883 (hr : 1883 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1883 ∧ step^[p] (step^[t] 1883) = step^[t] 1883 :=
  absurd hr (by decide)
private theorem exists_1884 (hr : 1884 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1884 ∧ step^[p] (step^[t] 1884) = step^[t] 1884 :=
  absurd hr (by decide)
private theorem exists_1885 (hr : 1885 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1885 ∧ step^[p] (step^[t] 1885) = step^[t] 1885 :=
  absurd hr (by decide)
private theorem exists_1886 (hr : 1886 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1886 ∧ step^[p] (step^[t] 1886) = step^[t] 1886 :=
  absurd hr (by decide)
private theorem exists_1887 (hr : 1887 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1887 ∧ step^[p] (step^[t] 1887) = step^[t] 1887 :=
  absurd hr (by decide)
private theorem exists_1888 (hr : 1888 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1888 ∧ step^[p] (step^[t] 1888) = step^[t] 1888 :=
  absurd hr (by decide)
private theorem exists_1889 (hr : 1889 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1889 ∧ step^[p] (step^[t] 1889) = step^[t] 1889 :=
  absurd hr (by decide)
private theorem exists_1890 (hr : 1890 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1890 ∧ step^[p] (step^[t] 1890) = step^[t] 1890 :=
  absurd hr (by decide)
private theorem exists_1891 (hr : 1891 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1891 ∧ step^[p] (step^[t] 1891) = step^[t] 1891 :=
  absurd hr (by decide)
private theorem exists_1892 (hr : 1892 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1892 ∧ step^[p] (step^[t] 1892) = step^[t] 1892 :=
  absurd hr (by decide)
private theorem exists_1893 (hr : 1893 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1893 ∧ step^[p] (step^[t] 1893) = step^[t] 1893 :=
  absurd hr (by decide)
private theorem exists_1894 (hr : 1894 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1894 ∧ step^[p] (step^[t] 1894) = step^[t] 1894 :=
  absurd hr (by decide)
private theorem exists_1895 (hr : 1895 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1895 ∧ step^[p] (step^[t] 1895) = step^[t] 1895 :=
  absurd hr (by decide)
private theorem exists_1896 (hr : 1896 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1896 ∧ step^[p] (step^[t] 1896) = step^[t] 1896 :=
  absurd hr (by decide)
private theorem exists_1897 (hr : 1897 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1897 ∧ step^[p] (step^[t] 1897) = step^[t] 1897 :=
  absurd hr (by decide)
private theorem exists_1898 (hr : 1898 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1898 ∧ step^[p] (step^[t] 1898) = step^[t] 1898 :=
  absurd hr (by decide)
private theorem exists_1899 (hr : 1899 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1899 ∧ step^[p] (step^[t] 1899) = step^[t] 1899 :=
  absurd hr (by decide)
private theorem exists_1900 (hr : 1900 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1900 ∧ step^[p] (step^[t] 1900) = step^[t] 1900 :=
  absurd hr (by decide)
private theorem exists_1901 (hr : 1901 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1901 ∧ step^[p] (step^[t] 1901) = step^[t] 1901 :=
  absurd hr (by decide)
private theorem exists_1902 (hr : 1902 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1902 ∧ step^[p] (step^[t] 1902) = step^[t] 1902 :=
  absurd hr (by decide)
private theorem exists_1903 (hr : 1903 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1903 ∧ step^[p] (step^[t] 1903) = step^[t] 1903 :=
  absurd hr (by decide)
private theorem exists_1904 (hr : 1904 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1904 ∧ step^[p] (step^[t] 1904) = step^[t] 1904 :=
  absurd hr (by decide)
private theorem exists_1905 (hr : 1905 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1905 ∧ step^[p] (step^[t] 1905) = step^[t] 1905 :=
  absurd hr (by decide)
private theorem exists_1906 (hr : 1906 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1906 ∧ step^[p] (step^[t] 1906) = step^[t] 1906 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1906 = 1310) (by decide : step^[7] 1310 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_1907 (hr : 1907 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1907 ∧ step^[p] (step^[t] 1907) = step^[t] 1907 :=
  absurd hr (by decide)
private theorem exists_1908 (hr : 1908 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1908 ∧ step^[p] (step^[t] 1908) = step^[t] 1908 :=
  absurd hr (by decide)
private theorem exists_1909 (hr : 1909 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1909 ∧ step^[p] (step^[t] 1909) = step^[t] 1909 :=
  absurd hr (by decide)
private theorem exists_1910 (hr : 1910 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1910 ∧ step^[p] (step^[t] 1910) = step^[t] 1910 :=
  absurd hr (by decide)
private theorem exists_1911 (hr : 1911 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1911 ∧ step^[p] (step^[t] 1911) = step^[t] 1911 :=
  absurd hr (by decide)
private theorem exists_1912 (hr : 1912 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1912 ∧ step^[p] (step^[t] 1912) = step^[t] 1912 :=
  absurd hr (by decide)
private theorem exists_1913 (hr : 1913 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1913 ∧ step^[p] (step^[t] 1913) = step^[t] 1913 :=
  absurd hr (by decide)
private theorem exists_1914 (hr : 1914 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1914 ∧ step^[p] (step^[t] 1914) = step^[t] 1914 :=
  absurd hr (by decide)
private theorem exists_1915 (hr : 1915 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1915 ∧ step^[p] (step^[t] 1915) = step^[t] 1915 :=
  absurd hr (by decide)
private theorem exists_1916 (hr : 1916 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1916 ∧ step^[p] (step^[t] 1916) = step^[t] 1916 :=
  absurd hr (by decide)
private theorem exists_1917 (hr : 1917 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1917 ∧ step^[p] (step^[t] 1917) = step^[t] 1917 :=
  absurd hr (by decide)
private theorem exists_1918 (hr : 1918 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1918 ∧ step^[p] (step^[t] 1918) = step^[t] 1918 :=
  absurd hr (by decide)
private theorem exists_1919 (hr : 1919 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1919 ∧ step^[p] (step^[t] 1919) = step^[t] 1919 :=
  absurd hr (by decide)
private theorem exists_1920 (hr : 1920 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1920 ∧ step^[p] (step^[t] 1920) = step^[t] 1920 :=
  absurd hr (by decide)
private theorem exists_1921 (hr : 1921 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1921 ∧ step^[p] (step^[t] 1921) = step^[t] 1921 :=
  absurd hr (by decide)
private theorem exists_1922 (hr : 1922 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1922 ∧ step^[p] (step^[t] 1922) = step^[t] 1922 :=
  absurd hr (by decide)
private theorem exists_1923 (hr : 1923 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1923 ∧ step^[p] (step^[t] 1923) = step^[t] 1923 :=
  absurd hr (by decide)
private theorem exists_1924 (hr : 1924 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1924 ∧ step^[p] (step^[t] 1924) = step^[t] 1924 :=
  absurd hr (by decide)
private theorem exists_1925 (hr : 1925 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1925 ∧ step^[p] (step^[t] 1925) = step^[t] 1925 :=
  absurd hr (by decide)
private theorem exists_1926 (hr : 1926 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1926 ∧ step^[p] (step^[t] 1926) = step^[t] 1926 :=
  absurd hr (by decide)
private theorem exists_1927 (hr : 1927 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1927 ∧ step^[p] (step^[t] 1927) = step^[t] 1927 :=
  absurd hr (by decide)
private theorem exists_1928 (hr : 1928 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1928 ∧ step^[p] (step^[t] 1928) = step^[t] 1928 :=
  absurd hr (by decide)
private theorem exists_1929 (hr : 1929 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1929 ∧ step^[p] (step^[t] 1929) = step^[t] 1929 :=
  absurd hr (by decide)
private theorem exists_1930 (hr : 1930 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1930 ∧ step^[p] (step^[t] 1930) = step^[t] 1930 :=
  absurd hr (by decide)
private theorem exists_1931 (hr : 1931 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1931 ∧ step^[p] (step^[t] 1931) = step^[t] 1931 :=
  absurd hr (by decide)
private theorem exists_1932 (hr : 1932 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1932 ∧ step^[p] (step^[t] 1932) = step^[t] 1932 :=
  absurd hr (by decide)
private theorem exists_1933 (hr : 1933 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1933 ∧ step^[p] (step^[t] 1933) = step^[t] 1933 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1933 = 59) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1934 (hr : 1934 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1934 ∧ step^[p] (step^[t] 1934) = step^[t] 1934 :=
  absurd hr (by decide)
private theorem exists_1935 (hr : 1935 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1935 ∧ step^[p] (step^[t] 1935) = step^[t] 1935 :=
  absurd hr (by decide)
private theorem exists_1936 (hr : 1936 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1936 ∧ step^[p] (step^[t] 1936) = step^[t] 1936 :=
  absurd hr (by decide)
private theorem exists_1937 (hr : 1937 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1937 ∧ step^[p] (step^[t] 1937) = step^[t] 1937 :=
  absurd hr (by decide)
private theorem exists_1938 (hr : 1938 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1938 ∧ step^[p] (step^[t] 1938) = step^[t] 1938 :=
  absurd hr (by decide)
private theorem exists_1939 (hr : 1939 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1939 ∧ step^[p] (step^[t] 1939) = step^[t] 1939 :=
  absurd hr (by decide)
private theorem exists_1940 (hr : 1940 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1940 ∧ step^[p] (step^[t] 1940) = step^[t] 1940 :=
  absurd hr (by decide)
private theorem exists_1941 (hr : 1941 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1941 ∧ step^[p] (step^[t] 1941) = step^[t] 1941 :=
  absurd hr (by decide)
private theorem exists_1942 (hr : 1942 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1942 ∧ step^[p] (step^[t] 1942) = step^[t] 1942 :=
  absurd hr (by decide)
private theorem exists_1943 (hr : 1943 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1943 ∧ step^[p] (step^[t] 1943) = step^[t] 1943 :=
  absurd hr (by decide)
private theorem exists_1944 (hr : 1944 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1944 ∧ step^[p] (step^[t] 1944) = step^[t] 1944 :=
  absurd hr (by decide)
private theorem exists_1945 (hr : 1945 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1945 ∧ step^[p] (step^[t] 1945) = step^[t] 1945 :=
  absurd hr (by decide)
private theorem exists_1946 (hr : 1946 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1946 ∧ step^[p] (step^[t] 1946) = step^[t] 1946 :=
  absurd hr (by decide)
private theorem exists_1947 (hr : 1947 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1947 ∧ step^[p] (step^[t] 1947) = step^[t] 1947 :=
  absurd hr (by decide)
private theorem exists_1948 (hr : 1948 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1948 ∧ step^[p] (step^[t] 1948) = step^[t] 1948 :=
  absurd hr (by decide)
private theorem exists_1949 (hr : 1949 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1949 ∧ step^[p] (step^[t] 1949) = step^[t] 1949 :=
  absurd hr (by decide)
private theorem exists_1950 (hr : 1950 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1950 ∧ step^[p] (step^[t] 1950) = step^[t] 1950 :=
  absurd hr (by decide)
private theorem exists_1951 (hr : 1951 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1951 ∧ step^[p] (step^[t] 1951) = step^[t] 1951 :=
  absurd hr (by decide)
private theorem exists_1952 (hr : 1952 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1952 ∧ step^[p] (step^[t] 1952) = step^[t] 1952 :=
  absurd hr (by decide)
private theorem exists_1953 (hr : 1953 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1953 ∧ step^[p] (step^[t] 1953) = step^[t] 1953 :=
  absurd hr (by decide)
private theorem exists_1954 (hr : 1954 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1954 ∧ step^[p] (step^[t] 1954) = step^[t] 1954 :=
  absurd hr (by decide)
private theorem exists_1955 (hr : 1955 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1955 ∧ step^[p] (step^[t] 1955) = step^[t] 1955 :=
  absurd hr (by decide)
private theorem exists_1956 (hr : 1956 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1956 ∧ step^[p] (step^[t] 1956) = step^[t] 1956 :=
  absurd hr (by decide)
private theorem exists_1957 (hr : 1957 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1957 ∧ step^[p] (step^[t] 1957) = step^[t] 1957 :=
  absurd hr (by decide)
private theorem exists_1958 (hr : 1958 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1958 ∧ step^[p] (step^[t] 1958) = step^[t] 1958 :=
  absurd hr (by decide)
private theorem exists_1959 (hr : 1959 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1959 ∧ step^[p] (step^[t] 1959) = step^[t] 1959 :=
  absurd hr (by decide)
private theorem exists_1960 (hr : 1960 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1960 ∧ step^[p] (step^[t] 1960) = step^[t] 1960 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1960 = 6725) (by decide : step^[15] 6725 = 4585)) (step_trans (by decide : step^[15] 4585 = 3129) (by decide : step^[8] 3129 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1961 (hr : 1961 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1961 ∧ step^[p] (step^[t] 1961) = step^[t] 1961 :=
  absurd hr (by decide)
private theorem exists_1962 (hr : 1962 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1962 ∧ step^[p] (step^[t] 1962) = step^[t] 1962 :=
  absurd hr (by decide)
private theorem exists_1963 (hr : 1963 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1963 ∧ step^[p] (step^[t] 1963) = step^[t] 1963 :=
  absurd hr (by decide)
private theorem exists_1964 (hr : 1964 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1964 ∧ step^[p] (step^[t] 1964) = step^[t] 1964 :=
  absurd hr (by decide)
private theorem exists_1965 (hr : 1965 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1965 ∧ step^[p] (step^[t] 1965) = step^[t] 1965 :=
  absurd hr (by decide)
private theorem exists_1966 (hr : 1966 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1966 ∧ step^[p] (step^[t] 1966) = step^[t] 1966 :=
  absurd hr (by decide)
private theorem exists_1967 (hr : 1967 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1967 ∧ step^[p] (step^[t] 1967) = step^[t] 1967 :=
  absurd hr (by decide)
private theorem exists_1968 (hr : 1968 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1968 ∧ step^[p] (step^[t] 1968) = step^[t] 1968 :=
  absurd hr (by decide)
private theorem exists_1969 (hr : 1969 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1969 ∧ step^[p] (step^[t] 1969) = step^[t] 1969 :=
  absurd hr (by decide)
private theorem exists_1970 (hr : 1970 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1970 ∧ step^[p] (step^[t] 1970) = step^[t] 1970 :=
  absurd hr (by decide)
private theorem exists_1971 (hr : 1971 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1971 ∧ step^[p] (step^[t] 1971) = step^[t] 1971 :=
  absurd hr (by decide)
private theorem exists_1972 (hr : 1972 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1972 ∧ step^[p] (step^[t] 1972) = step^[t] 1972 :=
  absurd hr (by decide)
private theorem exists_1973 (hr : 1973 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1973 ∧ step^[p] (step^[t] 1973) = step^[t] 1973 :=
  absurd hr (by decide)
private theorem exists_1974 (hr : 1974 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1974 ∧ step^[p] (step^[t] 1974) = step^[t] 1974 :=
  absurd hr (by decide)
private theorem exists_1975 (hr : 1975 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1975 ∧ step^[p] (step^[t] 1975) = step^[t] 1975 :=
  absurd hr (by decide)
private theorem exists_1976 (hr : 1976 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1976 ∧ step^[p] (step^[t] 1976) = step^[t] 1976 :=
  absurd hr (by decide)
private theorem exists_1977 (hr : 1977 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1977 ∧ step^[p] (step^[t] 1977) = step^[t] 1977 :=
  absurd hr (by decide)
private theorem exists_1978 (hr : 1978 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1978 ∧ step^[p] (step^[t] 1978) = step^[t] 1978 :=
  absurd hr (by decide)
private theorem exists_1979 (hr : 1979 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1979 ∧ step^[p] (step^[t] 1979) = step^[t] 1979 :=
  absurd hr (by decide)
private theorem exists_1980 (hr : 1980 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1980 ∧ step^[p] (step^[t] 1980) = step^[t] 1980 :=
  absurd hr (by decide)
private theorem exists_1981 (hr : 1981 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1981 ∧ step^[p] (step^[t] 1981) = step^[t] 1981 :=
  absurd hr (by decide)
private theorem exists_1982 (hr : 1982 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1982 ∧ step^[p] (step^[t] 1982) = step^[t] 1982 :=
  absurd hr (by decide)
private theorem exists_1983 (hr : 1983 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1983 ∧ step^[p] (step^[t] 1983) = step^[t] 1983 :=
  absurd hr (by decide)
private theorem exists_1984 (hr : 1984 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1984 ∧ step^[p] (step^[t] 1984) = step^[t] 1984 :=
  absurd hr (by decide)
private theorem exists_1985 (hr : 1985 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1985 ∧ step^[p] (step^[t] 1985) = step^[t] 1985 :=
  absurd hr (by decide)
private theorem exists_1986 (hr : 1986 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1986 ∧ step^[p] (step^[t] 1986) = step^[t] 1986 :=
  absurd hr (by decide)
private theorem exists_1987 (hr : 1987 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1987 ∧ step^[p] (step^[t] 1987) = step^[t] 1987 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1987 = 6784) (by decide : step^[15] 6784 = 23159)) (step_trans (by decide : step^[15] 23159 = 78850) (by decide : step^[15] 78850 = 268333))) (step_trans (step_trans (by decide : step^[15] 268333 = 913160) (by decide : step^[15] 913160 = 621494)) (step_trans (by decide : step^[15] 621494 = 84659) (by decide : step^[15] 84659 = 11534)))) (step_trans (step_trans (by decide : step^[15] 11534 = 196340) (by decide : step^[15] 196340 = 668159)) (step_trans (by decide : step^[15] 668159 = 3644) (by decide : step^[5] 3644 = 75)))) (by decide : step^[3] 75 = 75)
private theorem exists_1988 (hr : 1988 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1988 ∧ step^[p] (step^[t] 1988) = step^[t] 1988 :=
  absurd hr (by decide)
private theorem exists_1989 (hr : 1989 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1989 ∧ step^[p] (step^[t] 1989) = step^[t] 1989 :=
  absurd hr (by decide)
private theorem exists_1990 (hr : 1990 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1990 ∧ step^[p] (step^[t] 1990) = step^[t] 1990 :=
  absurd hr (by decide)
private theorem exists_1991 (hr : 1991 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1991 ∧ step^[p] (step^[t] 1991) = step^[t] 1991 :=
  absurd hr (by decide)
private theorem exists_1992 (hr : 1992 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1992 ∧ step^[p] (step^[t] 1992) = step^[t] 1992 :=
  absurd hr (by decide)
private theorem exists_1993 (hr : 1993 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1993 ∧ step^[p] (step^[t] 1993) = step^[t] 1993 :=
  absurd hr (by decide)
private theorem exists_1994 (hr : 1994 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1994 ∧ step^[p] (step^[t] 1994) = step^[t] 1994 :=
  absurd hr (by decide)
private theorem exists_1995 (hr : 1995 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1995 ∧ step^[p] (step^[t] 1995) = step^[t] 1995 :=
  absurd hr (by decide)
private theorem exists_1996 (hr : 1996 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1996 ∧ step^[p] (step^[t] 1996) = step^[t] 1996 :=
  absurd hr (by decide)
private theorem exists_1997 (hr : 1997 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1997 ∧ step^[p] (step^[t] 1997) = step^[t] 1997 :=
  absurd hr (by decide)
private theorem exists_1998 (hr : 1998 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1998 ∧ step^[p] (step^[t] 1998) = step^[t] 1998 :=
  absurd hr (by decide)
private theorem exists_1999 (hr : 1999 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1999 ∧ step^[p] (step^[t] 1999) = step^[t] 1999 :=
  absurd hr (by decide)
private theorem exists_2000 (hr : 2000 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2000 ∧ step^[p] (step^[t] 2000) = step^[t] 2000 :=
  absurd hr (by decide)
private theorem exists_2001 (hr : 2001 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2001 ∧ step^[p] (step^[t] 2001) = step^[t] 2001 :=
  absurd hr (by decide)
private theorem exists_2002 (hr : 2002 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2002 ∧ step^[p] (step^[t] 2002) = step^[t] 2002 :=
  absurd hr (by decide)
private theorem exists_2003 (hr : 2003 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2003 ∧ step^[p] (step^[t] 2003) = step^[t] 2003 :=
  absurd hr (by decide)
private theorem exists_2004 (hr : 2004 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2004 ∧ step^[p] (step^[t] 2004) = step^[t] 2004 :=
  absurd hr (by decide)
private theorem exists_2005 (hr : 2005 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2005 ∧ step^[p] (step^[t] 2005) = step^[t] 2005 :=
  absurd hr (by decide)
private theorem exists_2006 (hr : 2006 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2006 ∧ step^[p] (step^[t] 2006) = step^[t] 2006 :=
  absurd hr (by decide)
private theorem exists_2007 (hr : 2007 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2007 ∧ step^[p] (step^[t] 2007) = step^[t] 2007 :=
  absurd hr (by decide)
private theorem exists_2008 (hr : 2008 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2008 ∧ step^[p] (step^[t] 2008) = step^[t] 2008 :=
  absurd hr (by decide)
private theorem exists_2009 (hr : 2009 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2009 ∧ step^[p] (step^[t] 2009) = step^[t] 2009 :=
  absurd hr (by decide)
private theorem exists_2010 (hr : 2010 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2010 ∧ step^[p] (step^[t] 2010) = step^[t] 2010 :=
  absurd hr (by decide)
private theorem exists_2011 (hr : 2011 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2011 ∧ step^[p] (step^[t] 2011) = step^[t] 2011 :=
  absurd hr (by decide)
private theorem exists_2012 (hr : 2012 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2012 ∧ step^[p] (step^[t] 2012) = step^[t] 2012 :=
  absurd hr (by decide)
private theorem exists_2013 (hr : 2013 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2013 ∧ step^[p] (step^[t] 2013) = step^[t] 2013 :=
  absurd hr (by decide)
private theorem exists_2014 (hr : 2014 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2014 ∧ step^[p] (step^[t] 2014) = step^[t] 2014 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2014 = 6865) (by decide : step^[15] 6865 = 2921975)) (step_trans (by decide : step^[15] 2921975 = 79553) (by decide : step^[15] 79553 = 1353685))) (step_trans (step_trans (by decide : step^[15] 1353685 = 921305) (by decide : step^[15] 921305 = 627035)) (step_trans (by decide : step^[15] 627035 = 426769) (by decide : step^[15] 426769 = 36306848)))) (step_trans (step_trans (step_trans (by decide : step^[15] 36306848 = 77218226559) (by decide : step^[15] 77218226559 = 52553427669)) (step_trans (by decide : step^[15] 52553427669 = 1430679225) (by decide : step^[15] 1430679225 = 7789574))) (step_trans (step_trans (by decide : step^[15] 7789574 = 1060295) (by decide : step^[15] 1060295 = 18040569)) (step_trans (by decide : step^[15] 18040569 = 1534764294) (by decide : step^[15] 1534764294 = 41781400))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41781400 = 28435726) (by decide : step^[15] 28435726 = 96764475)) (step_trans (by decide : step^[15] 96764475 = 65856325) (by decide : step^[15] 65856325 = 8964154))) (step_trans (step_trans (by decide : step^[15] 8964154 = 30504309) (by decide : step^[15] 30504309 = 103803640)) (step_trans (by decide : step^[15] 103803640 = 8830877019) (by decide : step^[15] 8830877019 = 1202029310)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1202029310 = 163616191) (by decide : step^[15] 163616191 = 111354445)) (step_trans (by decide : step^[15] 111354445 = 75785973) (by decide : step^[15] 75785973 = 51578673))) (step_trans (step_trans (by decide : step^[15] 51578673 = 1404145) (by decide : step^[15] 1404145 = 119455000)) (step_trans (by decide : step^[15] 119455000 = 81299070) (by decide : step^[15] 81299070 = 55330810)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55330810 = 7531445) (by decide : step^[15] 7531445 = 25628894)) (step_trans (by decide : step^[15] 25628894 = 87213019) (by decide : step^[15] 87213019 = 296778610))) (step_trans (step_trans (by decide : step^[15] 296778610 = 201982540) (by decide : step^[15] 201982540 = 5498638)) (step_trans (by decide : step^[15] 5498638 = 467785349) (by decide : step^[15] 467785349 = 318366909)))) (step_trans (step_trans (step_trans (by decide : step^[15] 318366909 = 346685) (by decide : step^[15] 346685 = 5898759)) (step_trans (by decide : step^[15] 5898759 = 100365069) (by decide : step^[15] 100365069 = 2732275))) (step_trans (step_trans (by decide : step^[15] 2732275 = 1859545) (by decide : step^[15] 1859545 = 1265583)) (step_trans (by decide : step^[15] 1265583 = 4306810) (by decide : step^[15] 4306810 = 14655769))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14655769 = 6234045195) (by decide : step^[15] 6234045195 = 1357694)) (step_trans (by decide : step^[15] 1357694 = 7395) (by decide : step^[15] 7395 = 5075))) (step_trans (step_trans (by decide : step^[15] 5075 = 700) (by decide : step^[15] 700 = 2419)) (step_trans (by decide : step^[15] 2419 = 8250) (by decide : step^[15] 8250 = 5628)))) (by decide : step^[10] 5628 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_2015 (hr : 2015 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2015 ∧ step^[p] (step^[t] 2015) = step^[t] 2015 :=
  absurd hr (by decide)
private theorem exists_2016 (hr : 2016 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2016 ∧ step^[p] (step^[t] 2016) = step^[t] 2016 :=
  absurd hr (by decide)
private theorem exists_2017 (hr : 2017 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2017 ∧ step^[p] (step^[t] 2017) = step^[t] 2017 :=
  absurd hr (by decide)
private theorem exists_2018 (hr : 2018 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2018 ∧ step^[p] (step^[t] 2018) = step^[t] 2018 :=
  absurd hr (by decide)
private theorem exists_2019 (hr : 2019 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2019 ∧ step^[p] (step^[t] 2019) = step^[t] 2019 :=
  absurd hr (by decide)
private theorem exists_2020 (hr : 2020 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2020 ∧ step^[p] (step^[t] 2020) = step^[t] 2020 :=
  absurd hr (by decide)
private theorem exists_2021 (hr : 2021 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2021 ∧ step^[p] (step^[t] 2021) = step^[t] 2021 :=
  absurd hr (by decide)
private theorem exists_2022 (hr : 2022 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2022 ∧ step^[p] (step^[t] 2022) = step^[t] 2022 :=
  absurd hr (by decide)
private theorem exists_2023 (hr : 2023 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2023 ∧ step^[p] (step^[t] 2023) = step^[t] 2023 :=
  absurd hr (by decide)
private theorem exists_2024 (hr : 2024 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2024 ∧ step^[p] (step^[t] 2024) = step^[t] 2024 :=
  absurd hr (by decide)
private theorem exists_2025 (hr : 2025 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2025 ∧ step^[p] (step^[t] 2025) = step^[t] 2025 :=
  absurd hr (by decide)
private theorem exists_2026 (hr : 2026 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2026 ∧ step^[p] (step^[t] 2026) = step^[t] 2026 :=
  absurd hr (by decide)
private theorem exists_2027 (hr : 2027 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2027 ∧ step^[p] (step^[t] 2027) = step^[t] 2027 :=
  absurd hr (by decide)
private theorem exists_2028 (hr : 2028 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2028 ∧ step^[p] (step^[t] 2028) = step^[t] 2028 :=
  absurd hr (by decide)
private theorem exists_2029 (hr : 2029 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2029 ∧ step^[p] (step^[t] 2029) = step^[t] 2029 :=
  absurd hr (by decide)
private theorem exists_2030 (hr : 2030 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2030 ∧ step^[p] (step^[t] 2030) = step^[t] 2030 :=
  absurd hr (by decide)
private theorem exists_2031 (hr : 2031 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2031 ∧ step^[p] (step^[t] 2031) = step^[t] 2031 :=
  absurd hr (by decide)
private theorem exists_2032 (hr : 2032 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2032 ∧ step^[p] (step^[t] 2032) = step^[t] 2032 :=
  absurd hr (by decide)

private theorem block_1883_1907 (n : ℕ) (hlo : 1883 ≤ n) (hhi : n ≤ 1907) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1883 h0
  · exact exists_1884 h0
  · exact exists_1885 h0
  · exact exists_1886 h0
  · exact exists_1887 h0
  · exact exists_1888 h0
  · exact exists_1889 h0
  · exact exists_1890 h0
  · exact exists_1891 h0
  · exact exists_1892 h0
  · exact exists_1893 h0
  · exact exists_1894 h0
  · exact exists_1895 h0
  · exact exists_1896 h0
  · exact exists_1897 h0
  · exact exists_1898 h0
  · exact exists_1899 h0
  · exact exists_1900 h0
  · exact exists_1901 h0
  · exact exists_1902 h0
  · exact exists_1903 h0
  · exact exists_1904 h0
  · exact exists_1905 h0
  · exact exists_1906 h0
  · exact exists_1907 h0
private theorem block_1908_1932 (n : ℕ) (hlo : 1908 ≤ n) (hhi : n ≤ 1932) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1908 h0
  · exact exists_1909 h0
  · exact exists_1910 h0
  · exact exists_1911 h0
  · exact exists_1912 h0
  · exact exists_1913 h0
  · exact exists_1914 h0
  · exact exists_1915 h0
  · exact exists_1916 h0
  · exact exists_1917 h0
  · exact exists_1918 h0
  · exact exists_1919 h0
  · exact exists_1920 h0
  · exact exists_1921 h0
  · exact exists_1922 h0
  · exact exists_1923 h0
  · exact exists_1924 h0
  · exact exists_1925 h0
  · exact exists_1926 h0
  · exact exists_1927 h0
  · exact exists_1928 h0
  · exact exists_1929 h0
  · exact exists_1930 h0
  · exact exists_1931 h0
  · exact exists_1932 h0
private theorem block_1933_1957 (n : ℕ) (hlo : 1933 ≤ n) (hhi : n ≤ 1957) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1933 h0
  · exact exists_1934 h0
  · exact exists_1935 h0
  · exact exists_1936 h0
  · exact exists_1937 h0
  · exact exists_1938 h0
  · exact exists_1939 h0
  · exact exists_1940 h0
  · exact exists_1941 h0
  · exact exists_1942 h0
  · exact exists_1943 h0
  · exact exists_1944 h0
  · exact exists_1945 h0
  · exact exists_1946 h0
  · exact exists_1947 h0
  · exact exists_1948 h0
  · exact exists_1949 h0
  · exact exists_1950 h0
  · exact exists_1951 h0
  · exact exists_1952 h0
  · exact exists_1953 h0
  · exact exists_1954 h0
  · exact exists_1955 h0
  · exact exists_1956 h0
  · exact exists_1957 h0
private theorem block_1958_1982 (n : ℕ) (hlo : 1958 ≤ n) (hhi : n ≤ 1982) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1958 h0
  · exact exists_1959 h0
  · exact exists_1960 h0
  · exact exists_1961 h0
  · exact exists_1962 h0
  · exact exists_1963 h0
  · exact exists_1964 h0
  · exact exists_1965 h0
  · exact exists_1966 h0
  · exact exists_1967 h0
  · exact exists_1968 h0
  · exact exists_1969 h0
  · exact exists_1970 h0
  · exact exists_1971 h0
  · exact exists_1972 h0
  · exact exists_1973 h0
  · exact exists_1974 h0
  · exact exists_1975 h0
  · exact exists_1976 h0
  · exact exists_1977 h0
  · exact exists_1978 h0
  · exact exists_1979 h0
  · exact exists_1980 h0
  · exact exists_1981 h0
  · exact exists_1982 h0
private theorem block_1983_2007 (n : ℕ) (hlo : 1983 ≤ n) (hhi : n ≤ 2007) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1983 h0
  · exact exists_1984 h0
  · exact exists_1985 h0
  · exact exists_1986 h0
  · exact exists_1987 h0
  · exact exists_1988 h0
  · exact exists_1989 h0
  · exact exists_1990 h0
  · exact exists_1991 h0
  · exact exists_1992 h0
  · exact exists_1993 h0
  · exact exists_1994 h0
  · exact exists_1995 h0
  · exact exists_1996 h0
  · exact exists_1997 h0
  · exact exists_1998 h0
  · exact exists_1999 h0
  · exact exists_2000 h0
  · exact exists_2001 h0
  · exact exists_2002 h0
  · exact exists_2003 h0
  · exact exists_2004 h0
  · exact exists_2005 h0
  · exact exists_2006 h0
  · exact exists_2007 h0
private theorem block_2008_2032 (n : ℕ) (hlo : 2008 ≤ n) (hhi : n ≤ 2032) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_2008 h0
  · exact exists_2009 h0
  · exact exists_2010 h0
  · exact exists_2011 h0
  · exact exists_2012 h0
  · exact exists_2013 h0
  · exact exists_2014 h0
  · exact exists_2015 h0
  · exact exists_2016 h0
  · exact exists_2017 h0
  · exact exists_2018 h0
  · exact exists_2019 h0
  · exact exists_2020 h0
  · exact exists_2021 h0
  · exact exists_2022 h0
  · exact exists_2023 h0
  · exact exists_2024 h0
  · exact exists_2025 h0
  · exact exists_2026 h0
  · exact exists_2027 h0
  · exact exists_2028 h0
  · exact exists_2029 h0
  · exact exists_2030 h0
  · exact exists_2031 h0
  · exact exists_2032 h0

private theorem of_range (n : ℕ) (hlo : 1883 ≤ n) (hN : n ≤ 2032) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1908 with h1908 | h1908
  · exact block_1883_1907 n hlo (Nat.lt_succ_iff.mp h1908) h0
  rcases Nat.lt_or_ge n 1933 with h1933 | h1933
  · exact block_1908_1932 n h1908 (Nat.lt_succ_iff.mp h1933) h0
  rcases Nat.lt_or_ge n 1958 with h1958 | h1958
  · exact block_1933_1957 n h1933 (Nat.lt_succ_iff.mp h1958) h0
  rcases Nat.lt_or_ge n 1983 with h1983 | h1983
  · exact block_1958_1982 n h1958 (Nat.lt_succ_iff.mp h1983) h0
  rcases Nat.lt_or_ge n 2008 with h2008 | h2008
  · exact block_1983_2007 n h1983 (Nat.lt_succ_iff.mp h2008) h0
  exact block_2008_2032 n h2008 hN h0

def H1 : Prop := ∀ n : ℕ, 1882 < n → n ≤ 2032 → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 2032 < n → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1883 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2032
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
