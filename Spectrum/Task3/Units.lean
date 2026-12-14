module

public import Spectrum.Task3.Endpoint

@[expose] public section

namespace Spectrum.Work3
open Reduction Finset

variable {M a e k l F p q r κ : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem reduced_dvd (hf : 0 < F) (d : F ∣ κ*a) : F / F.gcd a ∣ κ := by
  have hg := Nat.gcd_dvd_right F a
  have cp := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a hf)
  apply cp.dvd_of_dvd_mul_right
  rw [← Nat.mul_div_assoc _ hg, Nat.dvd_div_iff_mul_dvd (hg.mul_left _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact d

theorem Rows.prime_dvd (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (u : TestUnit M a (K a) p) (s : Safe M a p K) : p ∣ K 0 :=
  (hp.dvd_mul.mp (rows.endpoint_dvd ha ham hk u s)).resolve_right
    (Nat.not_dvd_of_pos_of_lt ha u.1)

theorem Rows.two_units (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (up : TestUnit M a (K a) p) (uf : TestUnit M a (K a) F)
    (lt : p < F / F.gcd a) (cp : p.Coprime F)
    (sp : Safe M a p K) (sf : Safe M a F K) : False := by
  have dp := rows.prime_dvd ha ham hk hp up sp
  have df := reduced_dvd (ha.trans uf.1) (rows.endpoint_dvd ha ham hk uf sf)
  have d := (cp.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left F a))).mul_dvd_of_dvd_of_dvd dp df
  have pos := rows.pos 0 (by omega)
  have change := hp.two_le.trans (Nat.le_of_dvd pos dp)
  exact (rows.shift_limit ha ham hk up sp hp change).not_ge
    ((Nat.mul_le_mul_left p lt).trans (Nat.le_of_dvd pos d))

theorem Rows.two_primes (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (up : TestUnit M a (K a) p) (uq : TestUnit M a (K a) q)
    (sp : Safe M a p K) (sq : Safe M a q K) : False := by
  have cp := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha uq.1)
  exact rows.two_units ha ham hk hp up uq (by rw [cp.gcd_eq_one,Nat.div_one]; exact lt)
    ((Nat.coprime_primes hp hq).mpr lt.ne) sp sq

/-- No two primes in the interval can divide the missing speed. -/
theorem Rows.three_primes (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p < q) (qr : q < r)
    (sq : M < p*p)
    (ok : ∀ F : ℕ, F.Prime → p ≤ F → F ≤ r → F.Coprime (M-a) →
      TestUnit M a (K a) F ∧ Safe M a F K) : False := by
  have other {x z : ℕ} (hx : x.Prime) (hz : z.Prime) (px : p ≤ x) (pz : p ≤ z)
      (xz : x ≠ z) (bad : ¬ x.Coprime (M-a)) : z.Coprime (M-a) := by
    apply hz.coprime_iff_not_dvd.mpr
    intro dz
    have dx := not_not.mp (mt hx.coprime_iff_not_dvd.mpr bad)
    have d := ((Nat.coprime_primes hx hz).mpr xz).mul_dvd_of_dvd_of_dvd dx dz
    have := (Nat.mul_le_mul px pz).trans (Nat.le_of_dvd (by omega : 0 < M-a) d)
    omega
  have pair {x z : ℕ} (hx : x.Prime) (hz : z.Prime) (px : p ≤ x) (zr : z ≤ r)
      (xz : x < z) (cx : x.Coprime (M-a)) (cz : z.Coprime (M-a)) : False := by
    obtain ⟨ux,sx⟩ := ok x hx px (xz.le.trans zr) cx
    obtain ⟨uz,sz⟩ := ok z hz (px.trans xz.le) zr cz
    exact rows.two_primes ha ham hk hx hz xz ux uz sx sz
  by_cases cp : p.Coprime (M-a)
  · by_cases cq : q.Coprime (M-a)
    · exact pair hp hq le_rfl qr.le pq cp cq
    exact pair hp hr le_rfl le_rfl (pq.trans qr) cp (other hq hr pq.le (by omega) qr.ne cq)
  exact pair hq hr pq.le le_rfl qr (other hp hq le_rfl pq.le pq.ne cp)
    (other hp hr le_rfl (by omega) (by omega) cp)

theorem safe_target (u : TestUnit M a k F) : SafeRow M a F a k := by
  refine ⟨fun _ => u.2.2.1.le,fun eq => ?_⟩
  have d : F ∣ M-a := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (k*a)) (by simpa using eq :
      M-a+k*a ≡ 0+k*a [MOD F]))
  have := u.2.2.2.gcd_eq_one
  rw [Nat.gcd_eq_left d] at this
  have := u.1
  have := u.2.2.1
  by_cases az : a = 0
  · subst a; simp_all
  omega

theorem safe_prime_integral (hp : p.Prime) (ha : 0 < a) (ap : a < p)
    (he : 0 < e) (hl : 0 < l) (ne : e ≠ a) (eq : l*a ≡ l*e [MOD p]) :
    p ≤ l*e := by
  rcases LowSpectrum.prime_equality hp ha ap he hl (fun h => (ne h.symm).elim) eq with h | ⟨rfl,rfl⟩
  · exact h.le
  · simp

end Spectrum.Work3
