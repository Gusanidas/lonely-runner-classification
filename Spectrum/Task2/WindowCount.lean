module

public import Spectrum.Certificate
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Spectrum.Work2.Window
open Finset

/-- The proposed count of units in one period and the two sides of the
prefix discrepancy, scaled by q. -/
structure Bounds where
  q : ℕ
  tot : ℕ
  neg : ℕ
  pos : ℕ

def step (q x c : ℕ) := cond (Nat.beq (Nat.gcd x q) 1) (c+1) c

def count (q n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i c => step q i c) n

theorem count_succ (q n : ℕ) :
    count q (n+1) = count q n + if n.Coprime q then 1 else 0 := by
  change step q n (count q n) = _
  unfold step
  cases h : Nat.beq (Nat.gcd n q) 1
  · have hn : ¬n.Coprime q := Nat.ne_of_beq_eq_false h
    simp [hn]
  · have hn : n.Coprime q := Nat.eq_of_beq_eq_true h
    simp [hn]

theorem period (q n : ℕ) : count q (n+q) = count q n + count q q := by
  induction n with
  | zero => simp [show count q 0 = 0 from rfl]
  | succ n ih =>
    rw [show n+1+q = n+q+1 by omega, count_succ, count_succ q n, ih]
    simp only [Nat.coprime_add_self_left]
    omega

def scan (b : Bounds) (n : ℕ) : ℕ × Bool :=
  Nat.rec (motive := fun _ => ℕ × Bool) (0,true)
    (fun i v => match v with
    | (c,ok) => (step b.q i c, ok && Nat.ble (i*b.tot) (b.q*c+b.neg) &&
        Nat.ble (b.q*c) (i*b.tot+b.pos))) n

def valid (b : Bounds) : Bool :=
  match scan b b.q with
  | (c,ok) => ok && Nat.beq c b.tot

def Good (b : Bounds) (i : ℕ) : Prop :=
  i*b.tot ≤ b.q * count b.q i + b.neg ∧ b.q * count b.q i ≤ i*b.tot + b.pos

theorem scan_spec (b : Bounds) (n : ℕ) :
    (scan b n).1 = count b.q n ∧ ((scan b n).2 = true → ∀ i < n, Good b i) := by
  induction n with
  | zero => exact ⟨rfl, by omega⟩
  | succ n ih =>
    have eq : scan b (n+1) = (step b.q n (scan b n).1, (scan b n).2 &&
        Nat.ble (n*b.tot) (b.q*(scan b n).1+b.neg) &&
        Nat.ble (b.q*(scan b n).1) (n*b.tot+b.pos)) := by
      change (match scan b n with
        | (c,ok) => (step b.q n c, ok && Nat.ble (n*b.tot) (b.q*c+b.neg) &&
          Nat.ble (b.q*c) (n*b.tot+b.pos))) = _
      cases scan b n
      rfl
    rw [eq, ih.1]
    refine ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]
    rintro ⟨⟨ok,low⟩,high⟩ i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact ⟨low, high⟩
    exact ih.2 ok i h

theorem good {b : Bounds} (h : valid b = true) (hq : 0 < b.q) (i : ℕ) : Good b i := by
  have s := scan_spec b b.q
  unfold valid at h
  cases e : scan b b.q with
  | mk c ok =>
    rw [e] at s h
    simp only [Bool.and_eq_true] at h
    have tot : count b.q b.q = b.tot := s.1.symm.trans (Nat.eq_of_beq_eq_true h.2)
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < b.q
      · exact s.2 h.1 i hi
      have prev := ih (i-b.q) (by omega)
      unfold Good at prev ⊢
      have aux := period b.q (i-b.q)
      rw [Nat.sub_add_cancel (by omega),tot] at aux
      rw [aux, Nat.mul_add]
      have eq : i*b.tot = (i-b.q)*b.tot+b.q*b.tot := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega

def last (b : Box) (q : ℕ) := (q*b.c-1)/b.d

theorem window_eq (b : Box) {a q : ℕ} (hq : 0 < q) (pos : 0 < b.c) (le : b.c ≤ b.d) :
    b.units a q + count q (a+1) = count q (a+1+last b q) := by
  have hd : 0 < b.d := by omega
  have hp := Nat.mul_pos hq pos
  have hu : last b q < q := (Nat.div_lt_iff_lt_mul hd).mpr
    (by have := Nat.mul_le_mul_left q le; omega)
  have sets : ((Ioo a (a+q)).filter fun f => f.Coprime q ∧ (f-a)*b.d < q*b.c) =
      ((Ico (a+1) (a+1+last b q)).filter fun f => f.Coprime q) := by
    ext f
    have he : (f-a)*b.d < q*b.c ↔ f-a ≤ last b q := by
      rw [last,Nat.le_div_iff_mul_le hd]
      omega
    simp only [mem_filter, mem_Ioo, mem_Ico, he]
    omega
  have sum (n : ℕ) : count q n = ∑ i ∈ range n, if i.Coprime q then 1 else 0 := by
    induction n with
    | zero => exact (sum_range_zero _).symm
    | succ i ih => rw [count_succ, ih, sum_range_succ]
  rw [Box.units, sets, card_filter, sum, sum,
    ← sum_range_add_sum_Ico _ (Nat.le_add_right (a+1) (last b q)), Nat.add_comm]

def lower (b : Bounds) (x : Box) :=
  (last x b.q * b.tot + (b.q-1) - (b.neg+b.pos)) / b.q

theorem lower_le {b : Bounds} (h : valid b = true) (hq : 0 < b.q)
    (x : Box) (a : ℕ) (pos : 0 < x.c) (le : x.c ≤ x.d) :
    lower b x ≤ x.units a b.q := by
  have h₁ := (good h hq (a+1)).2
  have h₂ := (good h hq (a+1+last x b.q)).1
  rw [← window_eq x hq pos le, Nat.add_mul, Nat.mul_add] at h₂
  apply Nat.le_of_lt_succ
  rw [lower,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,Nat.mul_comm (x.units a b.q)]
  omega

end Spectrum.Work2.Window
