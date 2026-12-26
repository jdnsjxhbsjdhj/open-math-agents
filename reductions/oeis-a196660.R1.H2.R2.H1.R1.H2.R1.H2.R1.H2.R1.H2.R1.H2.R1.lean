import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1921 (cases in [1772, 1921]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1772 (ho : Odd 1772) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1772) ∣ p + 1 ∧ p < 1772 * 1772 :=
  by exact absurd ho (by decide)
private theorem exists_1773 (ho : Odd 1773) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1773) ∣ p + 1 ∧ p < 1773 * 1773 :=
  ⟨17729, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1774 (ho : Odd 1774) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1774) ∣ p + 1 ∧ p < 1774 * 1774 :=
  by exact absurd ho (by decide)
private theorem exists_1775 (ho : Odd 1775) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1775) ∣ p + 1 ∧ p < 1775 * 1775 :=
  ⟨17749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1776 (ho : Odd 1776) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1776) ∣ p + 1 ∧ p < 1776 * 1776 :=
  by exact absurd ho (by decide)
private theorem exists_1777 (ho : Odd 1777) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1777) ∣ p + 1 ∧ p < 1777 * 1777 :=
  ⟨21323, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1778 (ho : Odd 1778) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1778) ∣ p + 1 ∧ p < 1778 * 1778 :=
  by exact absurd ho (by decide)
private theorem exists_1779 (ho : Odd 1779) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1779) ∣ p + 1 ∧ p < 1779 * 1779 :=
  ⟨3557, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1780 (ho : Odd 1780) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1780) ∣ p + 1 ∧ p < 1780 * 1780 :=
  by exact absurd ho (by decide)
private theorem exists_1781 (ho : Odd 1781) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1781) ∣ p + 1 ∧ p < 1781 * 1781 :=
  ⟨32057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1782 (ho : Odd 1782) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1782) ∣ p + 1 ∧ p < 1782 * 1782 :=
  by exact absurd ho (by decide)
private theorem exists_1783 (ho : Odd 1783) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1783) ∣ p + 1 ∧ p < 1783 * 1783 :=
  ⟨64187, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1784 (ho : Odd 1784) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1784) ∣ p + 1 ∧ p < 1784 * 1784 :=
  by exact absurd ho (by decide)
private theorem exists_1785 (ho : Odd 1785) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1785) ∣ p + 1 ∧ p < 1785 * 1785 :=
  ⟨10709, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1786 (ho : Odd 1786) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1786) ∣ p + 1 ∧ p < 1786 * 1786 :=
  by exact absurd ho (by decide)
private theorem exists_1787 (ho : Odd 1787) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1787) ∣ p + 1 ∧ p < 1787 * 1787 :=
  ⟨28591, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1788 (ho : Odd 1788) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1788) ∣ p + 1 ∧ p < 1788 * 1788 :=
  by exact absurd ho (by decide)
private theorem exists_1789 (ho : Odd 1789) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1789) ∣ p + 1 ∧ p < 1789 * 1789 :=
  ⟨10733, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1790 (ho : Odd 1790) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1790) ∣ p + 1 ∧ p < 1790 * 1790 :=
  by exact absurd ho (by decide)
private theorem exists_1791 (ho : Odd 1791) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1791) ∣ p + 1 ∧ p < 1791 * 1791 :=
  ⟨3581, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1792 (ho : Odd 1792) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1792) ∣ p + 1 ∧ p < 1792 * 1792 :=
  by exact absurd ho (by decide)
private theorem exists_1793 (ho : Odd 1793) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1793) ∣ p + 1 ∧ p < 1793 * 1793 :=
  ⟨17929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1794 (ho : Odd 1794) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1794) ∣ p + 1 ∧ p < 1794 * 1794 :=
  by exact absurd ho (by decide)
private theorem exists_1795 (ho : Odd 1795) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1795) ∣ p + 1 ∧ p < 1795 * 1795 :=
  ⟨32309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1796 (ho : Odd 1796) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1796) ∣ p + 1 ∧ p < 1796 * 1796 :=
  by exact absurd ho (by decide)
private theorem exists_1797 (ho : Odd 1797) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1797) ∣ p + 1 ∧ p < 1797 * 1797 :=
  ⟨3593, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1798 (ho : Odd 1798) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1798) ∣ p + 1 ∧ p < 1798 * 1798 :=
  by exact absurd ho (by decide)
private theorem exists_1799 (ho : Odd 1799) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1799) ∣ p + 1 ∧ p < 1799 * 1799 :=
  ⟨17989, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1800 (ho : Odd 1800) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1800) ∣ p + 1 ∧ p < 1800 * 1800 :=
  by exact absurd ho (by decide)
private theorem exists_1801 (ho : Odd 1801) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1801) ∣ p + 1 ∧ p < 1801 * 1801 :=
  ⟨14407, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1802 (ho : Odd 1802) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1802) ∣ p + 1 ∧ p < 1802 * 1802 :=
  by exact absurd ho (by decide)
private theorem exists_1803 (ho : Odd 1803) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1803) ∣ p + 1 ∧ p < 1803 * 1803 :=
  ⟨7211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1804 (ho : Odd 1804) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1804) ∣ p + 1 ∧ p < 1804 * 1804 :=
  by exact absurd ho (by decide)
private theorem exists_1805 (ho : Odd 1805) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1805) ∣ p + 1 ∧ p < 1805 * 1805 :=
  ⟨7219, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1806 (ho : Odd 1806) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1806) ∣ p + 1 ∧ p < 1806 * 1806 :=
  by exact absurd ho (by decide)
private theorem exists_1807 (ho : Odd 1807) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1807) ∣ p + 1 ∧ p < 1807 * 1807 :=
  ⟨3613, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1808 (ho : Odd 1808) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1808) ∣ p + 1 ∧ p < 1808 * 1808 :=
  by exact absurd ho (by decide)
private theorem exists_1809 (ho : Odd 1809) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1809) ∣ p + 1 ∧ p < 1809 * 1809 :=
  ⟨3617, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1810 (ho : Odd 1810) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1810) ∣ p + 1 ∧ p < 1810 * 1810 :=
  by exact absurd ho (by decide)
private theorem exists_1811 (ho : Odd 1811) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1811) ∣ p + 1 ∧ p < 1811 * 1811 :=
  ⟨7243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1812 (ho : Odd 1812) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1812) ∣ p + 1 ∧ p < 1812 * 1812 :=
  by exact absurd ho (by decide)
private theorem exists_1813 (ho : Odd 1813) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1813) ∣ p + 1 ∧ p < 1813 * 1813 :=
  ⟨14503, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1814 (ho : Odd 1814) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1814) ∣ p + 1 ∧ p < 1814 * 1814 :=
  by exact absurd ho (by decide)
private theorem exists_1815 (ho : Odd 1815) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1815) ∣ p + 1 ∧ p < 1815 * 1815 :=
  ⟨10889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1816 (ho : Odd 1816) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1816) ∣ p + 1 ∧ p < 1816 * 1816 :=
  by exact absurd ho (by decide)
private theorem exists_1817 (ho : Odd 1817) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1817) ∣ p + 1 ∧ p < 1817 * 1817 :=
  ⟨18169, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1818 (ho : Odd 1818) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1818) ∣ p + 1 ∧ p < 1818 * 1818 :=
  by exact absurd ho (by decide)
private theorem exists_1819 (ho : Odd 1819) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1819) ∣ p + 1 ∧ p < 1819 * 1819 :=
  ⟨3637, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1820 (ho : Odd 1820) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1820) ∣ p + 1 ∧ p < 1820 * 1820 :=
  by exact absurd ho (by decide)
private theorem exists_1821 (ho : Odd 1821) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1821) ∣ p + 1 ∧ p < 1821 * 1821 :=
  ⟨7283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1822 (ho : Odd 1822) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1822) ∣ p + 1 ∧ p < 1822 * 1822 :=
  by exact absurd ho (by decide)
private theorem exists_1823 (ho : Odd 1823) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1823) ∣ p + 1 ∧ p < 1823 * 1823 :=
  ⟨10937, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1824 (ho : Odd 1824) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1824) ∣ p + 1 ∧ p < 1824 * 1824 :=
  by exact absurd ho (by decide)
private theorem exists_1825 (ho : Odd 1825) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1825) ∣ p + 1 ∧ p < 1825 * 1825 :=
  ⟨10949, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1826 (ho : Odd 1826) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1826) ∣ p + 1 ∧ p < 1826 * 1826 :=
  by exact absurd ho (by decide)
private theorem exists_1827 (ho : Odd 1827) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1827) ∣ p + 1 ∧ p < 1827 * 1827 :=
  ⟨7307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1828 (ho : Odd 1828) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1828) ∣ p + 1 ∧ p < 1828 * 1828 :=
  by exact absurd ho (by decide)
private theorem exists_1829 (ho : Odd 1829) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1829) ∣ p + 1 ∧ p < 1829 * 1829 :=
  ⟨10973, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1830 (ho : Odd 1830) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1830) ∣ p + 1 ∧ p < 1830 * 1830 :=
  by exact absurd ho (by decide)
private theorem exists_1831 (ho : Odd 1831) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1831) ∣ p + 1 ∧ p < 1831 * 1831 :=
  ⟨25633, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1832 (ho : Odd 1832) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1832) ∣ p + 1 ∧ p < 1832 * 1832 :=
  by exact absurd ho (by decide)
private theorem exists_1833 (ho : Odd 1833) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1833) ∣ p + 1 ∧ p < 1833 * 1833 :=
  ⟨7331, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1834 (ho : Odd 1834) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1834) ∣ p + 1 ∧ p < 1834 * 1834 :=
  by exact absurd ho (by decide)
private theorem exists_1835 (ho : Odd 1835) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1835) ∣ p + 1 ∧ p < 1835 * 1835 :=
  ⟨33029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1836 (ho : Odd 1836) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1836) ∣ p + 1 ∧ p < 1836 * 1836 :=
  by exact absurd ho (by decide)
private theorem exists_1837 (ho : Odd 1837) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1837) ∣ p + 1 ∧ p < 1837 * 1837 :=
  ⟨3673, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1838 (ho : Odd 1838) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1838) ∣ p + 1 ∧ p < 1838 * 1838 :=
  by exact absurd ho (by decide)
private theorem exists_1839 (ho : Odd 1839) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1839) ∣ p + 1 ∧ p < 1839 * 1839 :=
  ⟨3677, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1840 (ho : Odd 1840) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1840) ∣ p + 1 ∧ p < 1840 * 1840 :=
  by exact absurd ho (by decide)
private theorem exists_1841 (ho : Odd 1841) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1841) ∣ p + 1 ∧ p < 1841 * 1841 :=
  ⟨22091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1842 (ho : Odd 1842) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1842) ∣ p + 1 ∧ p < 1842 * 1842 :=
  by exact absurd ho (by decide)
private theorem exists_1843 (ho : Odd 1843) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1843) ∣ p + 1 ∧ p < 1843 * 1843 :=
  ⟨11057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1844 (ho : Odd 1844) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1844) ∣ p + 1 ∧ p < 1844 * 1844 :=
  by exact absurd ho (by decide)
private theorem exists_1845 (ho : Odd 1845) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1845) ∣ p + 1 ∧ p < 1845 * 1845 :=
  ⟨11069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1846 (ho : Odd 1846) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1846) ∣ p + 1 ∧ p < 1846 * 1846 :=
  by exact absurd ho (by decide)
private theorem exists_1847 (ho : Odd 1847) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1847) ∣ p + 1 ∧ p < 1847 * 1847 :=
  ⟨66491, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1848 (ho : Odd 1848) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1848) ∣ p + 1 ∧ p < 1848 * 1848 :=
  by exact absurd ho (by decide)
private theorem exists_1849 (ho : Odd 1849) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1849) ∣ p + 1 ∧ p < 1849 * 1849 :=
  ⟨3697, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1850 (ho : Odd 1850) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1850) ∣ p + 1 ∧ p < 1850 * 1850 :=
  by exact absurd ho (by decide)
private theorem exists_1851 (ho : Odd 1851) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1851) ∣ p + 1 ∧ p < 1851 * 1851 :=
  ⟨3701, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1852 (ho : Odd 1852) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1852) ∣ p + 1 ∧ p < 1852 * 1852 :=
  by exact absurd ho (by decide)
private theorem exists_1853 (ho : Odd 1853) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1853) ∣ p + 1 ∧ p < 1853 * 1853 :=
  ⟨7411, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1854 (ho : Odd 1854) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1854) ∣ p + 1 ∧ p < 1854 * 1854 :=
  by exact absurd ho (by decide)
private theorem exists_1855 (ho : Odd 1855) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1855) ∣ p + 1 ∧ p < 1855 * 1855 :=
  ⟨3709, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1856 (ho : Odd 1856) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1856) ∣ p + 1 ∧ p < 1856 * 1856 :=
  by exact absurd ho (by decide)
private theorem exists_1857 (ho : Odd 1857) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1857) ∣ p + 1 ∧ p < 1857 * 1857 :=
  ⟨22283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1858 (ho : Odd 1858) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1858) ∣ p + 1 ∧ p < 1858 * 1858 :=
  by exact absurd ho (by decide)
private theorem exists_1859 (ho : Odd 1859) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1859) ∣ p + 1 ∧ p < 1859 * 1859 :=
  ⟨22307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1860 (ho : Odd 1860) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1860) ∣ p + 1 ∧ p < 1860 * 1860 :=
  by exact absurd ho (by decide)
private theorem exists_1861 (ho : Odd 1861) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1861) ∣ p + 1 ∧ p < 1861 * 1861 :=
  ⟨14887, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1862 (ho : Odd 1862) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1862) ∣ p + 1 ∧ p < 1862 * 1862 :=
  by exact absurd ho (by decide)
private theorem exists_1863 (ho : Odd 1863) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1863) ∣ p + 1 ∧ p < 1863 * 1863 :=
  ⟨7451, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1864 (ho : Odd 1864) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1864) ∣ p + 1 ∧ p < 1864 * 1864 :=
  by exact absurd ho (by decide)
private theorem exists_1865 (ho : Odd 1865) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1865) ∣ p + 1 ∧ p < 1865 * 1865 :=
  ⟨7459, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1866 (ho : Odd 1866) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1866) ∣ p + 1 ∧ p < 1866 * 1866 :=
  by exact absurd ho (by decide)
private theorem exists_1867 (ho : Odd 1867) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1867) ∣ p + 1 ∧ p < 1867 * 1867 :=
  ⟨3733, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1868 (ho : Odd 1868) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1868) ∣ p + 1 ∧ p < 1868 * 1868 :=
  by exact absurd ho (by decide)
private theorem exists_1869 (ho : Odd 1869) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1869) ∣ p + 1 ∧ p < 1869 * 1869 :=
  ⟨11213, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1870 (ho : Odd 1870) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1870) ∣ p + 1 ∧ p < 1870 * 1870 :=
  by exact absurd ho (by decide)
private theorem exists_1871 (ho : Odd 1871) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1871) ∣ p + 1 ∧ p < 1871 * 1871 :=
  ⟨41161, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1872 (ho : Odd 1872) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1872) ∣ p + 1 ∧ p < 1872 * 1872 :=
  by exact absurd ho (by decide)
private theorem exists_1873 (ho : Odd 1873) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1873) ∣ p + 1 ∧ p < 1873 * 1873 :=
  ⟨14983, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1874 (ho : Odd 1874) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1874) ∣ p + 1 ∧ p < 1874 * 1874 :=
  by exact absurd ho (by decide)
private theorem exists_1875 (ho : Odd 1875) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1875) ∣ p + 1 ∧ p < 1875 * 1875 :=
  ⟨7499, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1876 (ho : Odd 1876) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1876) ∣ p + 1 ∧ p < 1876 * 1876 :=
  by exact absurd ho (by decide)
private theorem exists_1877 (ho : Odd 1877) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1877) ∣ p + 1 ∧ p < 1877 * 1877 :=
  ⟨7507, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1878 (ho : Odd 1878) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1878) ∣ p + 1 ∧ p < 1878 * 1878 :=
  by exact absurd ho (by decide)
private theorem exists_1879 (ho : Odd 1879) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1879) ∣ p + 1 ∧ p < 1879 * 1879 :=
  ⟨11273, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1880 (ho : Odd 1880) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1880) ∣ p + 1 ∧ p < 1880 * 1880 :=
  by exact absurd ho (by decide)
private theorem exists_1881 (ho : Odd 1881) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1881) ∣ p + 1 ∧ p < 1881 * 1881 :=
  ⟨3761, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1882 (ho : Odd 1882) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1882) ∣ p + 1 ∧ p < 1882 * 1882 :=
  by exact absurd ho (by decide)
private theorem exists_1883 (ho : Odd 1883) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1883) ∣ p + 1 ∧ p < 1883 * 1883 :=
  ⟨33893, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1884 (ho : Odd 1884) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1884) ∣ p + 1 ∧ p < 1884 * 1884 :=
  by exact absurd ho (by decide)
private theorem exists_1885 (ho : Odd 1885) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1885) ∣ p + 1 ∧ p < 1885 * 1885 :=
  ⟨3769, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1886 (ho : Odd 1886) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1886) ∣ p + 1 ∧ p < 1886 * 1886 :=
  by exact absurd ho (by decide)
private theorem exists_1887 (ho : Odd 1887) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1887) ∣ p + 1 ∧ p < 1887 * 1887 :=
  ⟨7547, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1888 (ho : Odd 1888) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1888) ∣ p + 1 ∧ p < 1888 * 1888 :=
  by exact absurd ho (by decide)
private theorem exists_1889 (ho : Odd 1889) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1889) ∣ p + 1 ∧ p < 1889 * 1889 :=
  ⟨30223, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1890 (ho : Odd 1890) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1890) ∣ p + 1 ∧ p < 1890 * 1890 :=
  by exact absurd ho (by decide)
private theorem exists_1891 (ho : Odd 1891) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1891) ∣ p + 1 ∧ p < 1891 * 1891 :=
  ⟨22691, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1892 (ho : Odd 1892) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1892) ∣ p + 1 ∧ p < 1892 * 1892 :=
  by exact absurd ho (by decide)
private theorem exists_1893 (ho : Odd 1893) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1893) ∣ p + 1 ∧ p < 1893 * 1893 :=
  ⟨26501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1894 (ho : Odd 1894) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1894) ∣ p + 1 ∧ p < 1894 * 1894 :=
  by exact absurd ho (by decide)
private theorem exists_1895 (ho : Odd 1895) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1895) ∣ p + 1 ∧ p < 1895 * 1895 :=
  ⟨11369, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1896 (ho : Odd 1896) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1896) ∣ p + 1 ∧ p < 1896 * 1896 :=
  by exact absurd ho (by decide)
private theorem exists_1897 (ho : Odd 1897) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1897) ∣ p + 1 ∧ p < 1897 * 1897 :=
  ⟨3793, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1898 (ho : Odd 1898) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1898) ∣ p + 1 ∧ p < 1898 * 1898 :=
  by exact absurd ho (by decide)
private theorem exists_1899 (ho : Odd 1899) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1899) ∣ p + 1 ∧ p < 1899 * 1899 :=
  ⟨3797, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1900 (ho : Odd 1900) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1900) ∣ p + 1 ∧ p < 1900 * 1900 :=
  by exact absurd ho (by decide)
private theorem exists_1901 (ho : Odd 1901) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1901) ∣ p + 1 ∧ p < 1901 * 1901 :=
  ⟨7603, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1902 (ho : Odd 1902) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1902) ∣ p + 1 ∧ p < 1902 * 1902 :=
  by exact absurd ho (by decide)
private theorem exists_1903 (ho : Odd 1903) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1903) ∣ p + 1 ∧ p < 1903 * 1903 :=
  ⟨26641, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1904 (ho : Odd 1904) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1904) ∣ p + 1 ∧ p < 1904 * 1904 :=
  by exact absurd ho (by decide)
private theorem exists_1905 (ho : Odd 1905) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1905) ∣ p + 1 ∧ p < 1905 * 1905 :=
  ⟨22859, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1906 (ho : Odd 1906) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1906) ∣ p + 1 ∧ p < 1906 * 1906 :=
  by exact absurd ho (by decide)
private theorem exists_1907 (ho : Odd 1907) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1907) ∣ p + 1 ∧ p < 1907 * 1907 :=
  ⟨19069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1908 (ho : Odd 1908) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1908) ∣ p + 1 ∧ p < 1908 * 1908 :=
  by exact absurd ho (by decide)
private theorem exists_1909 (ho : Odd 1909) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1909) ∣ p + 1 ∧ p < 1909 * 1909 :=
  ⟨15271, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1910 (ho : Odd 1910) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1910) ∣ p + 1 ∧ p < 1910 * 1910 :=
  by exact absurd ho (by decide)
private theorem exists_1911 (ho : Odd 1911) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1911) ∣ p + 1 ∧ p < 1911 * 1911 :=
  ⟨3821, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1912 (ho : Odd 1912) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1912) ∣ p + 1 ∧ p < 1912 * 1912 :=
  by exact absurd ho (by decide)
private theorem exists_1913 (ho : Odd 1913) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1913) ∣ p + 1 ∧ p < 1913 * 1913 :=
  ⟨57389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1914 (ho : Odd 1914) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1914) ∣ p + 1 ∧ p < 1914 * 1914 :=
  by exact absurd ho (by decide)
private theorem exists_1915 (ho : Odd 1915) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1915) ∣ p + 1 ∧ p < 1915 * 1915 :=
  ⟨11489, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1916 (ho : Odd 1916) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1916) ∣ p + 1 ∧ p < 1916 * 1916 :=
  by exact absurd ho (by decide)
private theorem exists_1917 (ho : Odd 1917) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1917) ∣ p + 1 ∧ p < 1917 * 1917 :=
  ⟨3833, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1918 (ho : Odd 1918) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1918) ∣ p + 1 ∧ p < 1918 * 1918 :=
  by exact absurd ho (by decide)
private theorem exists_1919 (ho : Odd 1919) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1919) ∣ p + 1 ∧ p < 1919 * 1919 :=
  ⟨23027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1920 (ho : Odd 1920) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1920) ∣ p + 1 ∧ p < 1920 * 1920 :=
  by exact absurd ho (by decide)
private theorem exists_1921 (ho : Odd 1921) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1921) ∣ p + 1 ∧ p < 1921 * 1921 :=
  ⟨26893, (by norm_num), by norm_num, by norm_num⟩

private theorem block_1772_1796 (n : ℕ) (hlo : 1772 ≤ n) (hhi : n ≤ 1796) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1772 h0
  · exact exists_1773 h0
  · exact exists_1774 h0
  · exact exists_1775 h0
  · exact exists_1776 h0
  · exact exists_1777 h0
  · exact exists_1778 h0
  · exact exists_1779 h0
  · exact exists_1780 h0
  · exact exists_1781 h0
  · exact exists_1782 h0
  · exact exists_1783 h0
  · exact exists_1784 h0
  · exact exists_1785 h0
  · exact exists_1786 h0
  · exact exists_1787 h0
  · exact exists_1788 h0
  · exact exists_1789 h0
  · exact exists_1790 h0
  · exact exists_1791 h0
  · exact exists_1792 h0
  · exact exists_1793 h0
  · exact exists_1794 h0
  · exact exists_1795 h0
  · exact exists_1796 h0
private theorem block_1797_1821 (n : ℕ) (hlo : 1797 ≤ n) (hhi : n ≤ 1821) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1797 h0
  · exact exists_1798 h0
  · exact exists_1799 h0
  · exact exists_1800 h0
  · exact exists_1801 h0
  · exact exists_1802 h0
  · exact exists_1803 h0
  · exact exists_1804 h0
  · exact exists_1805 h0
  · exact exists_1806 h0
  · exact exists_1807 h0
  · exact exists_1808 h0
  · exact exists_1809 h0
  · exact exists_1810 h0
  · exact exists_1811 h0
  · exact exists_1812 h0
  · exact exists_1813 h0
  · exact exists_1814 h0
  · exact exists_1815 h0
  · exact exists_1816 h0
  · exact exists_1817 h0
  · exact exists_1818 h0
  · exact exists_1819 h0
  · exact exists_1820 h0
  · exact exists_1821 h0
private theorem block_1822_1846 (n : ℕ) (hlo : 1822 ≤ n) (hhi : n ≤ 1846) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1822 h0
  · exact exists_1823 h0
  · exact exists_1824 h0
  · exact exists_1825 h0
  · exact exists_1826 h0
  · exact exists_1827 h0
  · exact exists_1828 h0
  · exact exists_1829 h0
  · exact exists_1830 h0
  · exact exists_1831 h0
  · exact exists_1832 h0
  · exact exists_1833 h0
  · exact exists_1834 h0
  · exact exists_1835 h0
  · exact exists_1836 h0
  · exact exists_1837 h0
  · exact exists_1838 h0
  · exact exists_1839 h0
  · exact exists_1840 h0
  · exact exists_1841 h0
  · exact exists_1842 h0
  · exact exists_1843 h0
  · exact exists_1844 h0
  · exact exists_1845 h0
  · exact exists_1846 h0
private theorem block_1847_1871 (n : ℕ) (hlo : 1847 ≤ n) (hhi : n ≤ 1871) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1847 h0
  · exact exists_1848 h0
  · exact exists_1849 h0
  · exact exists_1850 h0
  · exact exists_1851 h0
  · exact exists_1852 h0
  · exact exists_1853 h0
  · exact exists_1854 h0
  · exact exists_1855 h0
  · exact exists_1856 h0
  · exact exists_1857 h0
  · exact exists_1858 h0
  · exact exists_1859 h0
  · exact exists_1860 h0
  · exact exists_1861 h0
  · exact exists_1862 h0
  · exact exists_1863 h0
  · exact exists_1864 h0
  · exact exists_1865 h0
  · exact exists_1866 h0
  · exact exists_1867 h0
  · exact exists_1868 h0
  · exact exists_1869 h0
  · exact exists_1870 h0
  · exact exists_1871 h0
private theorem block_1872_1896 (n : ℕ) (hlo : 1872 ≤ n) (hhi : n ≤ 1896) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1872 h0
  · exact exists_1873 h0
  · exact exists_1874 h0
  · exact exists_1875 h0
  · exact exists_1876 h0
  · exact exists_1877 h0
  · exact exists_1878 h0
  · exact exists_1879 h0
  · exact exists_1880 h0
  · exact exists_1881 h0
  · exact exists_1882 h0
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
private theorem block_1897_1921 (n : ℕ) (hlo : 1897 ≤ n) (hhi : n ≤ 1921) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1772 ≤ n) (hN : n ≤ 1921) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1797 with h1797 | h1797
  · exact block_1772_1796 n hlo (Nat.lt_succ_iff.mp h1797) h0
  rcases Nat.lt_or_ge n 1822 with h1822 | h1822
  · exact block_1797_1821 n h1797 (Nat.lt_succ_iff.mp h1822) h0
  rcases Nat.lt_or_ge n 1847 with h1847 | h1847
  · exact block_1822_1846 n h1822 (Nat.lt_succ_iff.mp h1847) h0
  rcases Nat.lt_or_ge n 1872 with h1872 | h1872
  · exact block_1847_1871 n h1847 (Nat.lt_succ_iff.mp h1872) h0
  rcases Nat.lt_or_ge n 1897 with h1897 | h1897
  · exact block_1872_1896 n h1872 (Nat.lt_succ_iff.mp h1897) h0
  exact block_1897_1921 n h1897 hN h0

def H1 : Prop := ∀ n : ℕ, 1771 < n → n ≤ 1921 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 1921 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1772 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1921
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
