module

public import Spectrum.Task29.Restore.Endpoint
public import Spectrum.Task29.Certificates
public import Spectrum.Task3.Restore

@[expose] public section

namespace Spectrum.Work29.Restore
open Reduction Finset

variable {M a e k l F p q r : ℕ} {V : Speeds} {K : ℕ → ℕ}
open Work3 (Safe Earlier)

theorem Rows.prime_dvd (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (u : TestUnit M a (K a) p) (s : Safe M a p K) : p ∣ K 0 :=
  (hp.dvd_mul.mp (rows.endpoint_dvd ha ham hk u s)).resolve_right
    (Nat.not_dvd_of_pos_of_lt ha u.1)

theorem Rows.two_units (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (hp : p.Prime) (up : TestUnit M a (K a) p) (uf : TestUnit M a (K a) F)
    (lt : p < F / F.gcd a) (cp : p.Coprime F)
    (sp : Safe M a p K) (sf : Safe M a F K) : False := by
  have dp := rows.prime_dvd ha ham hk hp up sp
  have df := Work3.reduced_dvd (ha.trans uf.1) (rows.endpoint_dvd ha ham hk uf sf)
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
theorem Rows.edit_count (rows : Rows M V K) (S : Finset ℕ)
    (edits : ∀ e ∈ S, e < M ∧ 2 ≤ K e) : 29*S.card ≤ M+1 := by
  apply le_trans _ rows.input.valid.2.2
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun e => K e * (M-e))
  · intro e he
    obtain ⟨hem,hk⟩ := edits _ he
    refine mem_filter.mpr ⟨rows.mem _ hem, ?_⟩
    have hh := rows.short hem
    dsimp only
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_right M hk
    omega
  · intro a ha e he eq
    exact rows.distinct (edits _ ha).1 (edits _ he).1 eq
theorem Rows.safe_small (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (earlier : Earlier M a K) (u : TestUnit M a (K a) F)
    (s : (57 ≤ M → Unblocked M a F 1) ∨ (2 ≤ K 0 ∧ (86 ≤ M → Unblocked M a F 2))) :
    Safe M a F K := by
  intro e he hem hl
  by_cases same : e = a
  · subst e; exact Work3.safe_target u
  have b := rows.bound _ he hem hl
  have old := fun lt => earlier e he lt hl
  rcases s with s | ⟨top,s⟩
  · have count := rows.edit_count {e,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_pair same] at count
    exact s (by omega) e _ he hem same b old
  · have count := rows.edit_count {0,e,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_insert_of_notMem (by simp [he.ne,ha.ne]),card_pair same] at count
    exact s (by omega) e _ (rows.no_adjacent top he hem hl) hem same b old
private theorem small_offender (supply : SmallPrimeGoal29) (rows : Rows M V K)
    (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a) (bad : M < 2*K a*(a+1))
    (earlier : Earlier M a K) (small : M < 500) : False := by
  let j := max 2 (M / (2*(a+1)) + 1)
  have hj : 2 ≤ j := le_max_left _ _
  have jk : j ≤ K a := by
    apply max_le hk
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(a+1))).mpr
    nlinarith only [bad]
  have b := rows.bound a ha ham hk
  have bj : PreliminaryBound M a j := by
    by_cases two : j = 2
    · exact Or.inl ⟨two,(Work3.preliminary_bounds b).2.1⟩
    right
    rcases b with ⟨eq,_⟩ | ⟨_,lt⟩
    · omega
    exact ⟨by omega,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jk)) lt⟩
  have lift {F : ℕ} (u : TestUnit M a j F) : TestUnit M a (K a) F :=
    ⟨u.1,u.2.1,u.2.2.1.trans_le (Nat.mul_le_mul_right _ jk),u.2.2.2⟩
  obtain ⟨⟨p,hp,up,sp⟩,pair⟩ := supply M a rows.size small ha ham bj
  have pos := rows.pos 0 (by omega)
  by_cases top : 2 ≤ K 0
  · have count := rows.edit_count {0,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_pair ha.ne] at count
    obtain ⟨q,F,hq,uq,uf,lt,cp,s⟩ := pair (by omega)
    exact rows.two_units ha ham hk hq (lift uq) (lift uf) lt cp
      (rows.safe_small ha ham hk earlier (lift uq) (.inr ⟨top,fun h => (s h).1⟩))
      (rows.safe_small ha ham hk earlier (lift uf) (.inr ⟨top,fun h => (s h).2⟩))
  have d := rows.prime_dvd ha ham hk hp (lift up)
    (rows.safe_small ha ham hk earlier (lift up) (.inl sp))
  exact top (hp.two_le.trans (Nat.le_of_dvd pos d))

/-- Earlier rows have already been restored. A later double would force
the wrap quotient to equal one, which puts F beyond the trial interval. -/
theorem safe_interval (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (earlier : Earlier M a K) (hp : F.Prime) (u : TestUnit M a (K a) F)
    (cap : 100*F ≤ max (100*a) (6*M) + 6*M) : Safe M a F K := by
  have bound := (Work3.preliminary_bounds (rows.bound _ ha ham hk)).2.1
  intro e he hem hl
  by_cases eq : e = a
  · subst e; exact Work3.safe_target u
  refine ⟨Work3.safe_prime_integral hp ha u.1 he (by omega) eq,fun cong => ?_⟩
  by_cases old : e < a
  · have := earlier e he old hl
    rw [mul_add,mul_one,mul_assoc] at this
    omega
  rcases rows.bound _ he hem hl with ⟨two,small⟩ | ⟨large,small⟩
  · rw [two] at cong ⊢
    by_contra! hit
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*e ≤ M-a+2*a)).mp cong.symm
    rw [mul_comm F] at hj
    have := (LowSpectrum.double_quotient (M := M) (j := j) u.1.le (.inl hit)
      (by omega) (by omega)).2
    omega
  rw [mul_assoc] at small
  have := Nat.mul_le_mul_right e large
  omega
private theorem interval_offender (rows : Rows M V K) (ha : 0 < a) (ham : a < M)
    (hk : 2 ≤ K a) (bad : M < 2*K a*(a+1)) (earlier : Earlier M a K)
    (hm : 500 ≤ M) (supply : ThreePrimes M a) : False := by
  obtain ⟨p,q,r,hp,hq,hr,lo,pq,qr,hi⟩ := supply
  apply rows.three_primes ha ham hk hp hq hr pq qr (Work3.interval_square hm (by omega))
  intro F hf fp fr cp
  have ab := (Work3.preliminary_bounds (rows.bound _ ha ham hk)).2.1
  obtain ⟨b1,b2⟩ := Work3.offender_bounds ha hk bad
  have u : TestUnit M a (K a) F := ⟨by omega,by omega,by omega,cp⟩
  exact ⟨u,safe_interval rows ha ham hk earlier hf u (by omega)⟩

theorem result : SmallPrimeGoal29 → RestoreGoal29 := by
  intro supply M V h size sm partners
  obtain ⟨K,rows,_⟩ := choose_rows h size (fun _ _ => True) (by
    intro a ha
    obtain ⟨k,hk,_,mem,b,_⟩ := partners a ha
    exact ⟨k,hk,mem,b,trivial⟩)
  apply rows.paired
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha ham hk
    by_contra! bad
    have earlier : Earlier M a K := fun e he ea hl => ih e ea he (ea.trans ham) hl
    rcases lt_or_ge M 500 with small | large
    · exact small_offender supply rows ha ham hk bad earlier small
    exact interval_offender rows ha ham hk bad earlier large
      (threePrimes29 M a large sm (Work3.preliminary_bounds (rows.bound _ ha ham hk)).2.1)

end Spectrum.Work29.Restore
