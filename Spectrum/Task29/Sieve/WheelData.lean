module

public import Spectrum.Task2.WindowCount

/-! The wheel scan is split into short kernel checks. Each endpoint is proved
from the preceding endpoint and the check on that block. -/
namespace Spectrum.Work29.Sieve
open Work2.Window

private def bounds : Bounds := ⟨30030, 5760, 106530, 100770⟩

private def advance (b : Bounds) (i : ℕ) : ℕ × Bool → ℕ × Bool
  | (c, ok) => (step b.q i c, ok && Nat.ble (i*b.tot) (b.q*c+b.neg) &&
      Nat.ble (b.q*c) (i*b.tot+b.pos))

private def scanBlock (b : Bounds) (start : ℕ) (seed : ℕ × Bool) (length : ℕ) : ℕ × Bool :=
  Nat.rec seed (fun i result => advance b (start+i) result) length

private theorem scanBlock_eq (b : Bounds) (start n : ℕ) :
    scan b (start+n) = scanBlock b start (scan b start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance b (start+n) (scan b (start+n)) =
      advance b (start+n) (scanBlock b start (scan b start) n)
    rw [ih]

private theorem link {b : Bounds} {start length stop before after : ℕ}
    (prior : scan b start = (before, true)) (end_eq : start+length = stop)
    (block : scanBlock b start (before, true) length = (after, true)) :
    scan b stop = (after, true) := by
  rw [← end_eq, scanBlock_eq, prior, block]

private theorem valid_of_scan {b : Bounds}
    (h : scan b b.q = (b.tot, true)) : valid b = true := by
  unfold valid
  rw [h]
  simp

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem scan0 : scan bounds 0 = (0, true) := rfl

private theorem scan250 : scan bounds 250 = (48, true) :=
  link (length := 250) scan0 (by decide) (by decide +kernel)

private theorem scan500 : scan bounds 500 = (96, true) :=
  link (length := 250) scan250 (by decide) (by decide +kernel)

private theorem scan750 : scan bounds 750 = (143, true) :=
  link (length := 250) scan500 (by decide) (by decide +kernel)

private theorem scan1000 : scan bounds 1000 = (190, true) :=
  link (length := 250) scan750 (by decide) (by decide +kernel)

private theorem scan1250 : scan bounds 1250 = (240, true) :=
  link (length := 250) scan1000 (by decide) (by decide +kernel)

private theorem scan1500 : scan bounds 1500 = (287, true) :=
  link (length := 250) scan1250 (by decide) (by decide +kernel)

private theorem scan1750 : scan bounds 1750 = (336, true) :=
  link (length := 250) scan1500 (by decide) (by decide +kernel)

private theorem scan2000 : scan bounds 2000 = (384, true) :=
  link (length := 250) scan1750 (by decide) (by decide +kernel)

private theorem scan2250 : scan bounds 2250 = (430, true) :=
  link (length := 250) scan2000 (by decide) (by decide +kernel)

private theorem scan2500 : scan bounds 2500 = (479, true) :=
  link (length := 250) scan2250 (by decide) (by decide +kernel)

private theorem scan2750 : scan bounds 2750 = (528, true) :=
  link (length := 250) scan2500 (by decide) (by decide +kernel)

private theorem scan3000 : scan bounds 3000 = (575, true) :=
  link (length := 250) scan2750 (by decide) (by decide +kernel)

private theorem scan3250 : scan bounds 3250 = (622, true) :=
  link (length := 250) scan3000 (by decide) (by decide +kernel)

private theorem scan3500 : scan bounds 3500 = (671, true) :=
  link (length := 250) scan3250 (by decide) (by decide +kernel)

private theorem scan3750 : scan bounds 3750 = (720, true) :=
  link (length := 250) scan3500 (by decide) (by decide +kernel)

private theorem scan4000 : scan bounds 4000 = (766, true) :=
  link (length := 250) scan3750 (by decide) (by decide +kernel)

private theorem scan4250 : scan bounds 4250 = (816, true) :=
  link (length := 250) scan4000 (by decide) (by decide +kernel)

private theorem scan4500 : scan bounds 4500 = (864, true) :=
  link (length := 250) scan4250 (by decide) (by decide +kernel)

private theorem scan4750 : scan bounds 4750 = (912, true) :=
  link (length := 250) scan4500 (by decide) (by decide +kernel)

private theorem scan5000 : scan bounds 5000 = (959, true) :=
  link (length := 250) scan4750 (by decide) (by decide +kernel)

private theorem scan5250 : scan bounds 5250 = (1006, true) :=
  link (length := 250) scan5000 (by decide) (by decide +kernel)

private theorem scan5500 : scan bounds 5500 = (1054, true) :=
  link (length := 250) scan5250 (by decide) (by decide +kernel)

private theorem scan5750 : scan bounds 5750 = (1104, true) :=
  link (length := 250) scan5500 (by decide) (by decide +kernel)

private theorem scan6000 : scan bounds 6000 = (1151, true) :=
  link (length := 250) scan5750 (by decide) (by decide +kernel)

private theorem scan6250 : scan bounds 6250 = (1200, true) :=
  link (length := 250) scan6000 (by decide) (by decide +kernel)

private theorem scan6500 : scan bounds 6500 = (1248, true) :=
  link (length := 250) scan6250 (by decide) (by decide +kernel)

private theorem scan6750 : scan bounds 6750 = (1296, true) :=
  link (length := 250) scan6500 (by decide) (by decide +kernel)

private theorem scan7000 : scan bounds 7000 = (1344, true) :=
  link (length := 250) scan6750 (by decide) (by decide +kernel)

private theorem scan7250 : scan bounds 7250 = (1392, true) :=
  link (length := 250) scan7000 (by decide) (by decide +kernel)

private theorem scan7500 : scan bounds 7500 = (1439, true) :=
  link (length := 250) scan7250 (by decide) (by decide +kernel)

private theorem scan7750 : scan bounds 7750 = (1486, true) :=
  link (length := 250) scan7500 (by decide) (by decide +kernel)

private theorem scan8000 : scan bounds 8000 = (1535, true) :=
  link (length := 250) scan7750 (by decide) (by decide +kernel)

private theorem scan8250 : scan bounds 8250 = (1583, true) :=
  link (length := 250) scan8000 (by decide) (by decide +kernel)

private theorem scan8500 : scan bounds 8500 = (1630, true) :=
  link (length := 250) scan8250 (by decide) (by decide +kernel)

private theorem scan8750 : scan bounds 8750 = (1679, true) :=
  link (length := 250) scan8500 (by decide) (by decide +kernel)

private theorem scan9000 : scan bounds 9000 = (1726, true) :=
  link (length := 250) scan8750 (by decide) (by decide +kernel)

private theorem scan9250 : scan bounds 9250 = (1773, true) :=
  link (length := 250) scan9000 (by decide) (by decide +kernel)

private theorem scan9500 : scan bounds 9500 = (1823, true) :=
  link (length := 250) scan9250 (by decide) (by decide +kernel)

private theorem scan9750 : scan bounds 9750 = (1871, true) :=
  link (length := 250) scan9500 (by decide) (by decide +kernel)

private theorem scan10000 : scan bounds 10000 = (1917, true) :=
  link (length := 250) scan9750 (by decide) (by decide +kernel)

private theorem scan10250 : scan bounds 10250 = (1967, true) :=
  link (length := 250) scan10000 (by decide) (by decide +kernel)

private theorem scan10500 : scan bounds 10500 = (2015, true) :=
  link (length := 250) scan10250 (by decide) (by decide +kernel)

private theorem scan10750 : scan bounds 10750 = (2063, true) :=
  link (length := 250) scan10500 (by decide) (by decide +kernel)

private theorem scan11000 : scan bounds 11000 = (2112, true) :=
  link (length := 250) scan10750 (by decide) (by decide +kernel)

private theorem scan11250 : scan bounds 11250 = (2157, true) :=
  link (length := 250) scan11000 (by decide) (by decide +kernel)

private theorem scan11500 : scan bounds 11500 = (2205, true) :=
  link (length := 250) scan11250 (by decide) (by decide +kernel)

private theorem scan11750 : scan bounds 11750 = (2255, true) :=
  link (length := 250) scan11500 (by decide) (by decide +kernel)

private theorem scan12000 : scan bounds 12000 = (2302, true) :=
  link (length := 250) scan11750 (by decide) (by decide +kernel)

private theorem scan12250 : scan bounds 12250 = (2350, true) :=
  link (length := 250) scan12000 (by decide) (by decide +kernel)

private theorem scan12500 : scan bounds 12500 = (2398, true) :=
  link (length := 250) scan12250 (by decide) (by decide +kernel)

private theorem scan12750 : scan bounds 12750 = (2445, true) :=
  link (length := 250) scan12500 (by decide) (by decide +kernel)

private theorem scan13000 : scan bounds 13000 = (2494, true) :=
  link (length := 250) scan12750 (by decide) (by decide +kernel)

private theorem scan13250 : scan bounds 13250 = (2542, true) :=
  link (length := 250) scan13000 (by decide) (by decide +kernel)

private theorem scan13500 : scan bounds 13500 = (2589, true) :=
  link (length := 250) scan13250 (by decide) (by decide +kernel)

private theorem scan13750 : scan bounds 13750 = (2635, true) :=
  link (length := 250) scan13500 (by decide) (by decide +kernel)

private theorem scan14000 : scan bounds 14000 = (2686, true) :=
  link (length := 250) scan13750 (by decide) (by decide +kernel)

private theorem scan14250 : scan bounds 14250 = (2732, true) :=
  link (length := 250) scan14000 (by decide) (by decide +kernel)

private theorem scan14500 : scan bounds 14500 = (2780, true) :=
  link (length := 250) scan14250 (by decide) (by decide +kernel)

private theorem scan14750 : scan bounds 14750 = (2829, true) :=
  link (length := 250) scan14500 (by decide) (by decide +kernel)

private theorem scan15000 : scan bounds 15000 = (2877, true) :=
  link (length := 250) scan14750 (by decide) (by decide +kernel)

private theorem scan15250 : scan bounds 15250 = (2925, true) :=
  link (length := 250) scan15000 (by decide) (by decide +kernel)

private theorem scan15500 : scan bounds 15500 = (2974, true) :=
  link (length := 250) scan15250 (by decide) (by decide +kernel)

private theorem scan15750 : scan bounds 15750 = (3023, true) :=
  link (length := 250) scan15500 (by decide) (by decide +kernel)

private theorem scan16000 : scan bounds 16000 = (3069, true) :=
  link (length := 250) scan15750 (by decide) (by decide +kernel)

private theorem scan16250 : scan bounds 16250 = (3118, true) :=
  link (length := 250) scan16000 (by decide) (by decide +kernel)

private theorem scan16500 : scan bounds 16500 = (3166, true) :=
  link (length := 250) scan16250 (by decide) (by decide +kernel)

private theorem scan16750 : scan bounds 16750 = (3213, true) :=
  link (length := 250) scan16500 (by decide) (by decide +kernel)

private theorem scan17000 : scan bounds 17000 = (3260, true) :=
  link (length := 250) scan16750 (by decide) (by decide +kernel)

private theorem scan17250 : scan bounds 17250 = (3309, true) :=
  link (length := 250) scan17000 (by decide) (by decide +kernel)

private theorem scan17500 : scan bounds 17500 = (3357, true) :=
  link (length := 250) scan17250 (by decide) (by decide +kernel)

private theorem scan17750 : scan bounds 17750 = (3405, true) :=
  link (length := 250) scan17500 (by decide) (by decide +kernel)

private theorem scan18000 : scan bounds 18000 = (3453, true) :=
  link (length := 250) scan17750 (by decide) (by decide +kernel)

private theorem scan18250 : scan bounds 18250 = (3500, true) :=
  link (length := 250) scan18000 (by decide) (by decide +kernel)

private theorem scan18500 : scan bounds 18500 = (3548, true) :=
  link (length := 250) scan18250 (by decide) (by decide +kernel)

private theorem scan18750 : scan bounds 18750 = (3596, true) :=
  link (length := 250) scan18500 (by decide) (by decide +kernel)

private theorem scan19000 : scan bounds 19000 = (3641, true) :=
  link (length := 250) scan18750 (by decide) (by decide +kernel)

private theorem scan19250 : scan bounds 19250 = (3693, true) :=
  link (length := 250) scan19000 (by decide) (by decide +kernel)

private theorem scan19500 : scan bounds 19500 = (3739, true) :=
  link (length := 250) scan19250 (by decide) (by decide +kernel)

private theorem scan19750 : scan bounds 19750 = (3785, true) :=
  link (length := 250) scan19500 (by decide) (by decide +kernel)

private theorem scan20000 : scan bounds 20000 = (3837, true) :=
  link (length := 250) scan19750 (by decide) (by decide +kernel)

private theorem scan20250 : scan bounds 20250 = (3885, true) :=
  link (length := 250) scan20000 (by decide) (by decide +kernel)

private theorem scan20500 : scan bounds 20500 = (3932, true) :=
  link (length := 250) scan20250 (by decide) (by decide +kernel)

private theorem scan20750 : scan bounds 20750 = (3981, true) :=
  link (length := 250) scan20500 (by decide) (by decide +kernel)

private theorem scan21000 : scan bounds 21000 = (4027, true) :=
  link (length := 250) scan20750 (by decide) (by decide +kernel)

private theorem scan21250 : scan bounds 21250 = (4075, true) :=
  link (length := 250) scan21000 (by decide) (by decide +kernel)

private theorem scan21500 : scan bounds 21500 = (4124, true) :=
  link (length := 250) scan21250 (by decide) (by decide +kernel)

private theorem scan21750 : scan bounds 21750 = (4171, true) :=
  link (length := 250) scan21500 (by decide) (by decide +kernel)

private theorem scan22000 : scan bounds 22000 = (4219, true) :=
  link (length := 250) scan21750 (by decide) (by decide +kernel)

private theorem scan22250 : scan bounds 22250 = (4268, true) :=
  link (length := 250) scan22000 (by decide) (by decide +kernel)

private theorem scan22500 : scan bounds 22500 = (4316, true) :=
  link (length := 250) scan22250 (by decide) (by decide +kernel)

private theorem scan22750 : scan bounds 22750 = (4364, true) :=
  link (length := 250) scan22500 (by decide) (by decide +kernel)

private theorem scan23000 : scan bounds 23000 = (4410, true) :=
  link (length := 250) scan22750 (by decide) (by decide +kernel)

private theorem scan23250 : scan bounds 23250 = (4458, true) :=
  link (length := 250) scan23000 (by decide) (by decide +kernel)

private theorem scan23500 : scan bounds 23500 = (4507, true) :=
  link (length := 250) scan23250 (by decide) (by decide +kernel)

private theorem scan23750 : scan bounds 23750 = (4555, true) :=
  link (length := 250) scan23500 (by decide) (by decide +kernel)

private theorem scan24000 : scan bounds 24000 = (4604, true) :=
  link (length := 250) scan23750 (by decide) (by decide +kernel)

private theorem scan24250 : scan bounds 24250 = (4651, true) :=
  link (length := 250) scan24000 (by decide) (by decide +kernel)

private theorem scan24500 : scan bounds 24500 = (4699, true) :=
  link (length := 250) scan24250 (by decide) (by decide +kernel)

private theorem scan24750 : scan bounds 24750 = (4748, true) :=
  link (length := 250) scan24500 (by decide) (by decide +kernel)

private theorem scan25000 : scan bounds 25000 = (4794, true) :=
  link (length := 250) scan24750 (by decide) (by decide +kernel)

private theorem scan25250 : scan bounds 25250 = (4843, true) :=
  link (length := 250) scan25000 (by decide) (by decide +kernel)

private theorem scan25500 : scan bounds 25500 = (4891, true) :=
  link (length := 250) scan25250 (by decide) (by decide +kernel)

private theorem scan25750 : scan bounds 25750 = (4938, true) :=
  link (length := 250) scan25500 (by decide) (by decide +kernel)

private theorem scan26000 : scan bounds 26000 = (4986, true) :=
  link (length := 250) scan25750 (by decide) (by decide +kernel)

private theorem scan26250 : scan bounds 26250 = (5035, true) :=
  link (length := 250) scan26000 (by decide) (by decide +kernel)

private theorem scan26500 : scan bounds 26500 = (5084, true) :=
  link (length := 250) scan26250 (by decide) (by decide +kernel)

private theorem scan26750 : scan bounds 26750 = (5132, true) :=
  link (length := 250) scan26500 (by decide) (by decide +kernel)

private theorem scan27000 : scan bounds 27000 = (5179, true) :=
  link (length := 250) scan26750 (by decide) (by decide +kernel)

private theorem scan27250 : scan bounds 27250 = (5226, true) :=
  link (length := 250) scan27000 (by decide) (by decide +kernel)

private theorem scan27500 : scan bounds 27500 = (5277, true) :=
  link (length := 250) scan27250 (by decide) (by decide +kernel)

private theorem scan27750 : scan bounds 27750 = (5323, true) :=
  link (length := 250) scan27500 (by decide) (by decide +kernel)

private theorem scan28000 : scan bounds 28000 = (5370, true) :=
  link (length := 250) scan27750 (by decide) (by decide +kernel)

private theorem scan28250 : scan bounds 28250 = (5418, true) :=
  link (length := 250) scan28000 (by decide) (by decide +kernel)

private theorem scan28500 : scan bounds 28500 = (5468, true) :=
  link (length := 250) scan28250 (by decide) (by decide +kernel)

private theorem scan28750 : scan bounds 28750 = (5515, true) :=
  link (length := 250) scan28500 (by decide) (by decide +kernel)

private theorem scan29000 : scan bounds 29000 = (5564, true) :=
  link (length := 250) scan28750 (by decide) (by decide +kernel)

private theorem scan29250 : scan bounds 29250 = (5611, true) :=
  link (length := 250) scan29000 (by decide) (by decide +kernel)

private theorem scan29500 : scan bounds 29500 = (5658, true) :=
  link (length := 250) scan29250 (by decide) (by decide +kernel)

private theorem scan29750 : scan bounds 29750 = (5706, true) :=
  link (length := 250) scan29500 (by decide) (by decide +kernel)

private theorem scan30000 : scan bounds 30000 = (5755, true) :=
  link (length := 250) scan29750 (by decide) (by decide +kernel)

private theorem scan30030 : scan bounds 30030 = (5760, true) :=
  link (length := 30) scan30000 (by decide) (by decide +kernel)

/-- The modulus-30030 wheel has the stated totient and prefix bounds. -/
public theorem wheelChecked : valid ⟨30030, 5760, 106530, 100770⟩ = true :=
  valid_of_scan (b := ⟨30030, 5760, 106530, 100770⟩) scan30030

end Spectrum.Work29.Sieve
