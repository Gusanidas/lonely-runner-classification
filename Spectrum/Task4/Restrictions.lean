module

public import Spectrum.Task4.Threshold
public import Spectrum.Task4.Products

@[expose] public section

/-! Endpoint obstructions, prime coverage and prime-power restrictions. -/

namespace Spectrum.Work4
open Reduction

variable {M a F : ℕ} {K : ℕ → ℕ} {V : Speeds}

/-- A trial at (B - (1+w)/M)/F. For any speed that fails there,
its correction is either too large for the lattice spacing or its
first term is integral. The latter forces a divisor of the deficit
difference, even for the unbounded top multiplier. -/
theorem endpoint_failure (pair : Paired M V K) (low : Low M V)
    (row : Row M K a) (lo : a ≤ F) (cap : F ≤ K (a+1)*a)
    (cop : F.Coprime (M-a)) (w : ℝ) (wp : 0 ≤ w) (wa : (M : ℝ)*w ≤ a)
    (room : ∀ e, e = 0 ∨ Row M K e →
      (K (e+1)*(M-e) : ℕ) * w + F ≤ (M : ℝ) + (K (e+1) : ℝ)*e ∨
      (e = 0 ∧ F ∣ K 1*a ∧ (K 1 : ℝ)*M*w + F ≤ (F : ℝ)*M)) :
    ∃ e, (e = 0 ∨ Row M K e) ∧ e ≤ a ∧ F ∣ K (e+1)*(a-e) ∧
      |(K (e+1) : ℝ)*e - ↑(K (e+1)*(M-e) : ℕ)*w| < F := by
  obtain ⟨ha,am,hk⟩ := row
  have mp : 0 < M := by omega
  have fp : 0 < F := by omega
  obtain ⟨u,z,hu⟩ := Nat.isCoprime_iff_coprime.mpr cop
  let p := -u
  have inv : (F : ℤ)*p+1 = z*(M-a : ℤ) := by
    rw [Nat.cast_sub am.le] at hu
    unfold p
    linarith
  let t := ((z : ℝ) - (1+w)/M)/F
  have fail : ¬∀ v ∈ V, 1/(M : ℝ) ≤ distance v t := fun h => low ⟨t,h⟩
  push Not at fail
  obtain ⟨v,hv,bad⟩ := fail
  rw [pair.image] at hv
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨dl,dh⟩ := Finset.mem_Ico.mp hd
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have em : e < M := by omega
  have pos := pair.positive (e+1) (by omega) (by omega)
  rw [show M+1-(e+1) = M-e by omega] at bad
  let l := K (e+1)
  let v := l*(M-e)
  have vr : (v : ℝ) = (l : ℝ)*(M-e : ℝ) := by
    unfold v; rw [Nat.cast_mul, Nat.cast_sub em.le]
  let b := round ((v : ℝ)*t)
  let j : ℤ := v*z-b*F-l
  let C := (l : ℝ)*e - v*w
  have scale : ((v : ℝ)*t - b)*M*F = (j : ℝ)*M + C := by
    have tt : t*(F : ℝ)*M = (z : ℝ)*M - (1+w) := by unfold t; field_simp
    unfold C j
    push_cast
    linear_combination (v : ℝ)*tt - vr
  have near : |(j : ℝ)*M+C| < F := by
    change |(v : ℝ)*t - b| < 1/(M : ℝ) at bad
    rw [← scale, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < F),
      abs_of_pos (by positivity : (0 : ℝ) < M)]
    simpa using mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp bad)
      (show (0 : ℝ) < F by positivity)
  have div : (F : ℤ) ∣ (v : ℤ) - (j+l)*(M-a : ℤ) := by
    refine ⟨b*(M-a : ℤ) - v*p, ?_⟩
    unfold j
    linear_combination (v : ℤ)*inv
  have cn : C ≤ (l : ℝ)*e := sub_le_self _ (by positivity)
  have cl : (l : ℝ)*(e-a : ℝ) ≤ C := by
    unfold C
    rw [vr]
    nlinarith only [mul_le_mul_of_nonneg_left wa (Nat.cast_nonneg (α := ℝ) l),
      show 0 ≤ (l : ℝ)*e*w by positivity]
  obtain ⟨bound,small⟩ := row_bound pair (a := a) ⟨ha,am,hk⟩
  have fsmall : 2*(F : ℝ) < M := by exact_mod_cast (show 2*F < M by nlinarith)
  have lowC : (F : ℝ)-M ≤ C ∨ (e = 0 ∧ F ∣ K 1*a ∧ (K 1 : ℝ)*M*w + F ≤ (F : ℝ)*M) := by
    by_cases h : e = 0 ∨ Row M K e
    · rcases room e h with h | h
      · left; unfold C v l; linarith
      · exact Or.inr h
    · left
      have one : l = 1 := by
        by_contra ne
        exact h (Or.inr ⟨by have := not_or.mp h; omega,em,by unfold l at ne; omega⟩)
      rw [one,Nat.cast_one,one_mul] at cl
      linarith [show (a : ℝ) ≤ F by exact_mod_cast lo, Nat.cast_nonneg (α := ℝ) e]
  have je : j = 0 := by
    obtain ⟨lower,upper⟩ := abs_lt.mp near
    by_contra ne
    have neg : j ≤ -1 := by
      by_contra! n
      have h : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      rcases lowC with hC | ⟨zero,dvd,room0⟩
      · nlinarith
      subst e
      obtain ⟨c,hc⟩ := dvd
      have jdvd : (F : ℤ) ∣ j := by
        refine ⟨(K 1 : ℤ)*p - b + c*z, ?_⟩
        have ci : (K 1 : ℤ)*a = F*c := by exact_mod_cast hc
        unfold j v l
        rw [Nat.sub_zero,Nat.cast_mul]
        linear_combination -(K 1 : ℤ)*inv + z*ci
      have le : (F : ℝ) ≤ j := by
        exact_mod_cast Int.le_of_dvd (by omega : 0 < j) jdvd
      simp only [C,v,l,Nat.sub_zero,zero_add,Nat.cast_zero,mul_zero,zero_sub,Nat.cast_mul] at upper
      nlinarith only [upper,room0,mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) M)]
    have jn : (j : ℝ) ≤ -1 := by exact_mod_cast neg
    have big : (M : ℝ) < (l : ℝ)*e + F := by nlinarith
    have one : l = 1 := by
      by_contra n
      have ep : 0 < e := by
        by_contra! h
        rw [show e = 0 by omega,Nat.cast_zero,mul_zero] at big
        linarith
      have r : Row M K e := ⟨ep,em,by unfold l at n; omega⟩
      have le : 2*(l : ℝ)*(e+1) ≤ M := by exact_mod_cast (row_bound pair r).1
      nlinarith
    rw [one,Nat.cast_one,one_mul] at big cn
    have er : (e : ℝ) < M := by exact_mod_cast em
    have je : j = -1 := by
      by_contra n
      have h : (j : ℝ) ≤ -2 := by exact_mod_cast (show j ≤ -2 by omega)
      nlinarith
    rw [je,one] at div
    have vd : F ∣ v := by simpa [Int.ofNat_dvd] using div
    unfold v at vd
    rw [one,one_mul] at vd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt em) vd
    have : M < e+F := by exact_mod_cast big
    omega
  rw [je,Int.cast_zero,zero_mul,zero_add] at near
  rw [je,zero_add,show (v : ℤ) = (l : ℤ)*(M-e : ℤ) by
    unfold v; rw [Nat.cast_mul,Nat.cast_sub em.le],
    show (l : ℤ)*(M-e : ℤ)-l*(M-a : ℤ) = l*(a-e : ℤ) by ring] at div
  have le : e ≤ a := by
    by_contra! gt
    have dvd : F ∣ l*(e-a) := by
      apply Int.ofNat_dvd.mp
      rw [Nat.cast_mul,Nat.cast_sub gt.le,← neg_sub,mul_neg]
      exact dvd_neg.mpr div
    have h := Nat.le_of_dvd (Nat.mul_pos pos (Nat.sub_pos_of_lt gt)) dvd
    have h' : (F : ℝ) ≤ l*(e-a : ℝ) := by
      rw [← Nat.cast_sub gt.le]; exact_mod_cast h
    exact (abs_lt.mp near).2.not_ge (h'.trans cl)
  have dvd : F ∣ l*(a-e) := by
    apply Int.ofNat_dvd.mp
    rwa [Nat.cast_mul,Nat.cast_sub le]
  refine ⟨e,?_,le,dvd,near⟩
  by_cases zero : e = 0
  · exact Or.inl zero
  right
  refine ⟨by omega,em,?_⟩
  by_contra! h
  rw [show l = 1 by unfold l; omega, one_mul] at dvd
  have := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
  have : e = a := by omega
  subst e
  omega

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction Finset

variable {M a F : ℕ} {K : ℕ → ℕ} {V : Speeds}

/-- Integral obstructions at zero displacement, including the top. -/
theorem blocked (pair : Paired M V K) (low : Low M V) (r : Row M K a)
    (lo : a ≤ F) (hi : F ≤ K (a+1)*a) (cop : F.Coprime (M-a)) :
    F ∣ K 1*a ∨ ∃ e, Row M K e ∧ e < a ∧ F ∣ K (e+1)*(a-e) ∧ K (e+1)*e < F := by
  have bound := (row_bound pair r).1
  have fm : (F : ℝ) ≤ M := by exact_mod_cast (show F ≤ M by nlinarith)
  obtain ⟨e,re,le,dvd,lt⟩ := endpoint_failure pair low r lo hi cop 0 le_rfl
    (by simp) (by intro e he; left; simp; exact fm.trans (le_add_of_nonneg_right (by positivity)))
  rcases re with rfl | re
  · exact Or.inl (by simpa using dvd)
  have h : K (e+1)*e < F := by
    rw [mul_zero,sub_zero,abs_of_nonneg (by positivity)] at lt
    exact_mod_cast lt
  exact Or.inr ⟨e,re,le.lt_of_ne (by rintro rfl; omega),dvd,h⟩

theorem prime_top (pair : Paired M V K) (low : Low M V) (r : Row M K a)
    (lo : a < F) (hi : F ≤ K (a+1)*a) (prime : F.Prime) (miss : ¬F ∣ M-a) :
    F ∣ K 1 := by
  have ha := r.1
  rcases blocked pair low r lo.le hi (prime.coprime_iff_not_dvd.mpr miss) with dvd |
    ⟨e,re,ea,dvd,lt⟩
  · exact (prime.dvd_mul.mp dvd).resolve_right (fun h => lo.not_ge (Nat.le_of_dvd ha h))
  rcases prime.dvd_mul.mp dvd with h | h
  · have := Nat.le_of_dvd (show 0 < K (e+1) by have := re.2.2; omega) h
    exact (lt.not_ge (this.trans (Nat.le_mul_of_pos_right _ re.1))).elim
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) h
    omega

/-- For a prime power an earlier obstruction is impossible as soon
as smaller deficits satisfy the prime test. -/
theorem power_top {p i : ℕ} (pair : Paired M V K) (low : Low M V) (r : Row M K a)
    (lo : a ≤ p^i) (hi : p^i ≤ K (a+1)*a) (prime : p.Prime) (miss : ¬p ∣ M-a)
    (prior : ∀ e, Row M K e → e < a → p ≤ K (e+1) → p ∣ M-e) :
    p^i ∣ K 1*a := by
  rcases blocked pair low r lo hi ((prime.coprime_iff_not_dvd.mpr miss).pow_left i) with dvd |
    ⟨e,re,ea,dvd,lt⟩
  · exact dvd
  have kp := re.2.2
  have ep := re.1
  have pk : p ∣ K (e+1) := by
    by_contra nd
    have h := ((prime.coprime_iff_not_dvd.mpr nd).pow_left i).dvd_of_dvd_mul_left dvd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) h
    omega
  have pd : ¬p ∣ a-e := by
    intro h
    apply miss
    rw [show M-a = (M-e)-(a-e) by omega]
    exact Nat.dvd_sub (prior e re ea (Nat.le_of_dvd (by omega) pk)) h
  have h := ((prime.coprime_iff_not_dvd.mpr pd).pow_left i).dvd_of_dvd_mul_right dvd
  exact (lt.not_ge ((Nat.le_of_dvd (by omega) h).trans (Nat.le_mul_of_pos_right _ ep))).elim

theorem retained_prime {p : ℕ} (pair : Paired M V K) (low : Low M V)
    (top : K 1 = 1) (r : Row M K a) (prime : p.Prime) (le : p ≤ K (a+1)) :
    p ∣ M-a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_contra miss
    obtain ⟨i,lo,hi⟩ := LonelyRunner.power_in_window (show 0 < a+1 by omega) prime.one_lt
    have cap : p^i ≤ K (a+1)*a := by
      cases i with
      | zero => rw [pow_zero] at lo; have := r.1; omega
      | succ i =>
        rw [pow_succ'] at hi ⊢
        exact Nat.mul_le_mul le (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hi))
    have dvd := power_top pair low r (by omega : a ≤ p^i) cap prime miss
      (fun e re ea ple => ih e ea re ple)
    rw [top,one_mul] at dvd
    have := Nat.le_of_dvd r.1 dvd
    omega

theorem retained_even (pair : Paired M V K) (low : Low M V)
    (top : K 1 = 1) (r : Row M K a) : Even (M-a) :=
  even_iff_two_dvd.mpr (retained_prime pair low top r Nat.prime_two r.2.2)

/-- Size test, conditional only on at most one missing prime in the
open interval for this particular row. -/
theorem size_of_prime_cover (hm : 31 ≤ M) (r : Row M K a) (b : ℕ)
    (cover : ∀ p : ℕ, p.Prime → a < p → p < K (a+1)*a → p ≠ b → p ∣ M-a) :
    K (a+1)*a < 6*M.size := by
  have bits : 4 < M.size := Nat.lt_size.mpr (by omega)
  let m := K (a+1)*a/2
  by_cases small : m < 9
  · omega
  have lo : a ≤ m := by
    have := Nat.mul_le_mul_right a r.2.2
    omega
  have dvd : (∏ p ∈ (band m).erase b, p) ∣ M-a := by
    apply prod_primes_dvd
    · intro p hp
      exact (mem_band.mp (mem_erase.mp hp).2).2.2.prime
    · intro p hp
      obtain ⟨ne,hp⟩ := mem_erase.mp hp
      obtain ⟨l,h,pp⟩ := mem_band.mp hp
      exact cover p pp (by omega) (by omega) ne
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt r.2.1) dvd
  have bd := product_erase (show 9 ≤ m by omega) b
  have lt := bd.trans (Nat.pow_lt_pow_left
    (le.trans_lt ((Nat.sub_le M a).trans_lt (Nat.lt_size_self M))) (by decide))
  rw [← pow_mul] at lt
  have : m < M.size*3 := by
    by_contra! ge
    exact lt.not_ge (Nat.pow_le_pow_right (by decide) ge)
  omega

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction

variable {M a F : ℕ} {K : ℕ → ℕ} {V : Speeds}

/-- Clear the top by exactly one threshold. For a prime strictly inside
the interval, the shift fits every partner margin when κ ≥ F(F+1). -/
theorem prime_cap (hm : 31 ≤ M) (pair : Paired M V K) (low : Low M V)
    (r : Row M K a) (lo : a < F) (hi : F < K (a+1)*a)
    (prime : F.Prime) (miss : ¬F ∣ M-a) : K 1 < F*(F+1) := by
  by_contra! big
  have fp := prime.pos
  have kp := pair.positive 1 (by omega) (by omega)
  have ch : 2 ≤ K 1 := by nlinarith [prime.two_le]
  have ha := r.1
  have bound := (row_bound pair r).1
  have fsmall : 2*F < M := by nlinarith
  let w := (F : ℝ)/((K 1 : ℝ)*M)
  have wp : 0 ≤ w := by unfold w; positivity
  have eq : (K 1 : ℝ)*M*w = F := by unfold w; field_simp
  have mw : (M : ℝ)*w ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (K 1 : ℝ))
    rw [← mul_assoc,eq,mul_one]
    exact_mod_cast (show F ≤ K 1 by nlinarith)
  have room (e : ℕ) (he : e = 0 ∨ Row M K e) :
      (K (e+1)*(M-e) : ℕ) * w + F ≤ (M : ℝ) + (K (e+1) : ℝ)*e := by
    rcases he with rfl | he
    · simp only [zero_add,Nat.sub_zero,Nat.cast_mul,eq,Nat.cast_zero,mul_zero,add_zero]
      exact_mod_cast (show F+F ≤ M by omega)
    have er : (1 : ℝ) ≤ e := by exact_mod_cast he.1
    have fm : (F : ℝ) ≤ M := by exact_mod_cast (show F ≤ M by omega)
    rw [Nat.cast_mul,Nat.cast_sub he.2.1.le]
    nlinarith only [fm,mul_le_mul_of_nonneg_left mw (Nat.cast_nonneg (α := ℝ) (K (e+1))),
      mul_le_mul_of_nonneg_left er (Nat.cast_nonneg (α := ℝ) (K (e+1))),
      show 0 ≤ (K (e+1) : ℝ)*e*w by positivity]
  obtain ⟨e,re,ea,dvd,lt⟩ := endpoint_failure pair low r lo.le hi.le
    (prime.coprime_iff_not_dvd.mpr miss) w wp
    (mw.trans (by exact_mod_cast ha)) (fun e h => Or.inl (room e h))
  rcases re with rfl | re
  · simp [eq] at lt
  have ep := adjacent_excluded hm pair low ch re
  have ek := re.2.2
  have strict : F < K (e+1)*e := by
    rcases ea.eq_or_lt with rfl | ea
    · exact hi
    rcases prime.dvd_mul.mp dvd with h | h
    · have := Nat.le_of_dvd (by omega : 0 < K (e+1)) h
      nlinarith
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) h
      omega
  have margin := (LowSpectrum.prime_shift_margin fp re.1 (by omega : 0 < K (e+1))
    (row_bound pair re).1 fsmall big).2 strict
  have mr : (K (e+1) : ℝ)*F ≤ ((K (e+1) : ℝ)*e-F)*K 1 := by
    rw [← Nat.cast_mul (K (e+1)) e,← Nat.cast_sub strict.le]
    exact_mod_cast margin
  apply (abs_lt.mp lt).2.not_ge
  rw [Nat.cast_mul,Nat.cast_sub re.2.1.le]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (K 1 : ℝ))
  nlinarith only [mr,congrArg (fun x : ℝ => (K (e+1) : ℝ)*x) eq,
    show 0 ≤ (K (e+1) : ℝ)*e*w*K 1 by positivity]

/-- In the union of all open intervals at most one prime can fail
to divide the corresponding hole. -/
theorem prime_cover (hm : 31 ≤ M) (pair : Paired M V K) (low : Low M V) :
    ∃ b : ℕ, ∀ a, Row M K a → ∀ p : ℕ, p.Prime → a < p → p < K (a+1)*a →
      p ≠ b → p ∣ M-a := by
  let misses (p : ℕ) := p.Prime ∧ ∃ a, Row M K a ∧ a < p ∧ p < K (a+1)*a ∧ ¬p ∣ M-a
  have ordered (p q : ℕ) (h : misses p) (g : misses q) : ¬p < q := by
    intro lt
    obtain ⟨pp,a,r,lo,hi,miss⟩ := h
    obtain ⟨pq,e,s,low',high',miss'⟩ := g
    have dp := prime_top pair low r lo hi.le pp miss
    have dq := prime_top pair low s low' high'.le pq miss'
    have dvd := (Nat.coprime_primes pp pq).mpr lt.ne |>.mul_dvd_of_dvd_of_dvd dp dq
    have le := Nat.le_of_dvd (pair.positive 1 (by omega) (by omega)) dvd
    exact (prime_cap hm pair low r lo hi pp miss).not_ge
      ((Nat.mul_le_mul_left p lt).trans le)
  by_cases ex : ∃ b, misses b
  · obtain ⟨b,hb⟩ := ex
    refine ⟨b,?_⟩
    intro a r p pp lo hi ne
    by_contra miss
    have hp : misses p := ⟨pp,a,r,lo,hi,miss⟩
    exact ne (le_antisymm (not_lt.mp (ordered b p hb hp)) (not_lt.mp (ordered p b hp hb)))
  · refine ⟨0,?_⟩
    intro a r p pp lo hi _
    by_contra miss
    exact ex ⟨p,pp,a,r,lo,hi,miss⟩

theorem row_size (hm : 31 ≤ M) (pair : Paired M V K) (low : Low M V)
    (r : Row M K a) : K (a+1)*a < 6*M.size := by
  obtain ⟨b,cover⟩ := prime_cover hm pair low
  exact size_of_prime_cover hm r b (cover a r)

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction Finset

variable {M a e : ℕ} {K : ℕ → ℕ} {V : Speeds}

theorem two_row_size (valid : Valid M V) (pair : Paired M V K) (ch : 2 ≤ K 1)
    (r : Row M K a) (s : Row M K e) (ne : a ≠ e) : 95 ≤ M := by
  have mem (i : ℕ) (im : i < M) (ki : 2 ≤ K (i+1)) : M-i ∈ holes (M+1) V := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have ret := pair.retained (i+1) (by omega) (by omega)
    rw [show M+1-(i+1) = M-i by omega] at ret
    exact mt ret.mp (by omega)
  obtain ⟨ha,am,hk⟩ := r
  obtain ⟨he,em,hl⟩ := s
  have count : 2 < (holes (M+1) V).card := two_lt_card.mpr
    ⟨_,mem 0 (by omega) ch,_,mem a am hk,_,mem e em hl,by omega,by omega,by omega⟩
  rw [card_holes V valid.1 (by simpa using valid.2.1)] at count
  have := valid.2.2
  omega

/-- The two surviving primes are distinct, giving both linear factors
needed to absorb the rounding in the square estimate. -/
theorem square_bound (hm : 95 ≤ M) (pair : Paired M V K) (low : Low M V)
    (r : Row M K a) : (K (a+1)*a)^2 + 4*(K (a+1)*a) < 4*M := by
  let u := K (a+1)*a
  let m := u/2
  change u^2 + 4*u < 4*M
  by_cases h : u ≤ 17
  · nlinarith
  obtain ⟨b,cover⟩ := prime_cover (by omega : 31 ≤ M) pair low
  have card := (abundant (by omega : 9 ≤ m)).1
  have cnt : 1 < ((band m).erase b).card := by
    by_cases hb : b ∈ band m
    · rw [card_erase_of_mem hb]; omega
    · rw [erase_eq_of_notMem hb]; omega
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp cnt
  have properties (x : ℕ) (hx : x ∈ (band m).erase b) :
      m < x ∧ x.Prime ∧ x ∣ M-a := by
    obtain ⟨nb,hx⟩ := mem_erase.mp hx
    obtain ⟨lo,hi,pp⟩ := mem_band.mp hx
    have := Nat.mul_le_mul_right a r.2.2
    exact ⟨lo,pp,cover a r x pp (by omega) (by omega) nb⟩
  obtain ⟨lp,pp,dp⟩ := properties _ hp
  obtain ⟨lq,pq,dq⟩ := properties _ hq
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt r.2.1)
    (((Nat.coprime_primes pp pq).mpr ne).mul_dvd_of_dvd_of_dvd dp dq)
  have cap : (m+1)*(m+2) ≤ M := by
    refine le_trans ?_ (le.trans (Nat.sub_le _ _))
    rcases lt_or_gt_of_ne ne with h | h
    · exact Nat.mul_le_mul lp (by omega)
    · rw [mul_comm p q]
      exact Nat.mul_le_mul lq (by omega)
  have : u ≤ 2*m+1 := by omega
  nlinarith

theorem cross_bound (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (s : Row M K e) :
    K (e+1)*a + K (a+1)*a ≤ M := by
  by_cases ne : a = e
  · subst e
    nlinarith [(row_bound pair r).1]
  have big := two_row_size valid pair ch r s ne
  have ep := adjacent_excluded hm pair low ch s
  let u := max (K (a+1)*a) (K (e+1)*e)
  have h : u^2+4*u < 4*M := by
    unfold u
    rcases max_choice (K (a+1)*a) (K (e+1)*e) with eq | eq <;> rw [eq]
    · exact square_bound big pair low r
    · exact square_bound big pair low s
  have ka : K (a+1)*a ≤ u := le_max_left _ _
  have ha := (Nat.mul_le_mul_right a r.2.2).trans ka
  have hl : K (e+1)*2 ≤ u := (Nat.mul_le_mul_left (K (e+1)) ep).trans (le_max_right (K (a+1)*a) _)
  nlinarith only [h,ka,Nat.mul_le_mul hl ha]

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction

variable {M a e F p i : ℕ} {K : ℕ → ℕ} {V : Speeds}

/-- A row earlier than the target with multiplier at least F rules
out κ < F. A Bertrand prime would have to divide κ, but removing it
would still leave F dividing the product with a. -/
theorem early_cap (pair : Paired M V K) (low : Low M V)
    (r : Row M K a) (s : Row M K e) (ea : e < a) (ep : 2 ≤ e)
    (lo : a ≤ p^i) (large : p^i ≤ K (e+1)) (prime : p.Prime)
    (dvd : p^i ∣ K 1*a) : p^i ≤ K 1 := by
  have ha := r.1
  have kp := pair.positive 1 (by omega) (by have := r.2.1; omega)
  by_contra! small
  have pd : p ∣ a := by
    by_contra nd
    have h := ((prime.coprime_iff_not_dvd.mpr nd).pow_left i).dvd_of_dvd_mul_right dvd
    exact small.not_ge (Nat.le_of_dvd kp h)
  obtain ⟨P,pp,ap,pa⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have lt : P < 2*a := pa.lt_of_ne (by
    rintro rfl; exact Nat.not_prime_mul (by decide) (by omega) pp)
  have div : P ∣ K 1 := by
    by_cases nd : P ∣ M-a
    · have ne : ¬P ∣ M-e := by
        intro h
        have d := Nat.dvd_sub h nd
        rw [show M-e-(M-a) = a-e by have := r.2.1; omega] at d
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) d
        omega
      exact prime_top pair low s (by omega) (by nlinarith) pp ne
    · exact prime_top pair low r ap (lt.le.trans (Nat.mul_le_mul_right a r.2.2)) pp nd
  have pc := (Nat.coprime_primes prime pp).mpr (show p ≠ P by
    have := Nat.le_of_dvd ha pd; omega)
  obtain ⟨d,hd⟩ := div
  rw [hd,mul_assoc] at dvd
  have pd' := (pc.pow_left i).dvd_of_dvd_mul_left dvd
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hd; omega)
  have le := Nat.le_of_dvd (Nat.mul_pos dp ha) pd'
  nlinarith

/-- The target has enough margin to clear the top at the first power
at least a. When the power exceeds a, p divides κ and hence F divides
κ times the difference from the preceding power. -/
theorem target_margin {k κ : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) (hc : 2 ≤ κ)
    (prime : p.Prime) (pk : p ≤ k) (lo : a ≤ p^i) (hi : p^i < p*a)
    (dvd : p^i ∣ κ*a) : p^i*κ + k*p^i ≤ k*a*κ := by
  rcases lo.eq_or_lt with eq | lt
  · rw [← eq]
    nlinarith only [Nat.mul_le_mul_right a
      (show κ+k ≤ k*κ by nlinarith)]
  cases i with
  | zero => simp at lt; omega
  | succ i =>
    have pkp : p ∣ κ := by
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < a)
        (((prime.coprime_iff_not_dvd.mpr h).pow_left (i+1)).dvd_of_dvd_mul_left dvd)
      omega
    have prev : p^i < a := by rw [pow_succ'] at hi; exact Nat.lt_of_mul_lt_mul_left hi
    have dp : p^(i+1) ∣ κ*p^i := by rw [pow_succ']; exact mul_dvd_mul pkp dvd_rfl
    have sub := Nat.dvd_sub dvd dp
    rw [← Nat.mul_sub] at sub
    have le := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt prev)) sub
    rw [Nat.mul_sub] at le
    have le' : p^(i+1)+κ*p^i ≤ κ*a := by
      have := Nat.mul_le_mul_left κ prev.le
      omega
    have aux : p^(i+1) ≤ k*p^i := by rw [pow_succ']; exact Nat.mul_le_mul_right _ pk
    nlinarith only [Nat.mul_le_mul_left k le',Nat.mul_le_mul_right κ aux]

theorem changed_prime (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (prime : p.Prime)
    (pk : p ≤ K (a+1)) : p ∣ M-a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_contra miss
    have ha := adjacent_excluded hm pair low ch r
    obtain ⟨i,lo,hi⟩ := LonelyRunner.power_in_window r.1 prime.one_lt
    have cap := hi.le.trans (Nat.mul_le_mul_right a pk)
    have prior (e : ℕ) (s : Row M K e) (ea : e < a) (le : p ≤ K (e+1)) :=
      ih e ea s le
    have dvd := power_top pair low r lo cap prime miss prior
    let F := p^i
    have fp : 0 < F := by omega
    let w := (F : ℝ)/((K 1 : ℝ)*M)
    have wp : 0 ≤ w := by unfold w; positivity
    have eq : (K 1 : ℝ)*M*w = F := by unfold w; field_simp
    have wa : (M : ℝ)*w ≤ a := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (K 1 : ℝ))
      rw [← mul_assoc,eq]
      exact_mod_cast Nat.le_of_dvd (by positivity : 0 < K 1*a) dvd
    have room (e : ℕ) (s : e = 0 ∨ Row M K e) :
        (K (e+1)*(M-e) : ℕ) * w + F ≤ (M : ℝ) + (K (e+1) : ℝ)*e := by
      rcases s with rfl | s
      · simp only [zero_add,Nat.sub_zero,Nat.cast_mul,eq,Nat.cast_zero,mul_zero,add_zero]
        have b := (row_bound pair r).1
        exact_mod_cast (show F+F ≤ M by unfold F; nlinarith)
      have b : (K (e+1) : ℝ)*a + F ≤ M := by
        exact_mod_cast (show K (e+1)*a + F ≤ M by
          have := cross_bound hm valid pair low ch r s; omega)
      rw [Nat.cast_mul,Nat.cast_sub s.2.1.le]
      nlinarith only [b,mul_le_mul_of_nonneg_left wa (Nat.cast_nonneg (α := ℝ) (K (e+1))),
        show 0 ≤ (K (e+1) : ℝ)*e*w by positivity,show 0 ≤ (K (e+1) : ℝ)*e by positivity]
    obtain ⟨e,re,ea,ed,lt⟩ := endpoint_failure pair low r lo cap
      ((prime.coprime_iff_not_dvd.mpr miss).pow_left i) w wp wa (fun e h => Or.inl (room e h))
    rcases re with rfl | re
    · change |(K 1 : ℝ)*(0 : ℕ) - ↑(K 1*(M-0) : ℕ)*w| < F at lt
      simp [eq] at lt
    have ep := adjacent_excluded hm pair low ch re
    have ek := re.2.2
    have cost : F*K 1 + K (e+1)*F ≤ K (e+1)*e*K 1 := by
      rcases ea.eq_or_lt with rfl | ea
      · exact target_margin ha r.2.2 ch prime pk lo hi dvd
      have pe : p ∣ K (e+1) := by
        by_contra h
        have d := ((prime.coprime_iff_not_dvd.mpr h).pow_left i).dvd_of_dvd_mul_left ed
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) d
        omega
      have nd : ¬ p ∣ a-e := by
        intro d
        apply miss
        rw [show M-a = (M-e)-(a-e) by omega]
        exact Nat.dvd_sub (prior e re ea (Nat.le_of_dvd (by omega) pe)) d
      have fl := Nat.le_of_dvd (show 0 < K (e+1) by omega)
        (((prime.coprime_iff_not_dvd.mpr nd).pow_left i).dvd_of_dvd_mul_right ed)
      have fc := early_cap pair low r re ea ep lo fl prime dvd
      have aux := Nat.mul_le_mul_right (K 1) (Nat.mul_le_mul_left (K (e+1)) ep)
      unfold F
      nlinarith only [aux,Nat.mul_le_mul_right (K 1) fl,Nat.mul_le_mul_left (K (e+1)) fc]
    have cr : (F : ℝ)*K 1 + (K (e+1) : ℝ)*F ≤ (K (e+1) : ℝ)*e*K 1 := by exact_mod_cast cost
    apply (abs_lt.mp lt).2.not_ge
    rw [Nat.cast_mul,Nat.cast_sub re.2.1.le]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K 1 : ℝ))
    change (F : ℝ)*K 1 ≤ _
    nlinarith only [cr,congrArg (fun x : ℝ => (K (e+1) : ℝ)*x) eq,
      show 0 ≤ (K (e+1) : ℝ)*e*w*K 1 by positivity]

end Spectrum.Work4
