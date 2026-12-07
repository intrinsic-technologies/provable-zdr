import ProvableZdr.Llama2c.Compute.Forward.Rope.Exponents

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Table
open X86Proofs
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

/-- Candidate binary32 words, checked against the exact polynomial execution in Values. -/
private def powers : Array (BitVec 32) :=
  #[0x3f800000, 0x3f93cfe5, 0x3faab0d5, 0x3fc51c50, 0x3fe39ea9, 0x40036cf4, 0x4017c496, 0x402f4244,
   0x404a62c2, 0x4069b621, 0x4086f161, 0x409bd461, 0x40b3f300, 0x40cfcd58, 0x40eff755, 0x410a8de6,
   0x41200000, 0x4138c3df, 0x41555d0a, 0x41766364, 0x418e432a, 0x41a44831, 0x41bdb5bc, 0x41db12d6,
   0x41fcfb72, 0x421211d5, 0x4228adb9, 0x4242c979, 0x4260efc0, 0x4281e057, 0x4295fa95, 0x42ad3160,
   0x42c80000, 0x42e6f4d6, 0x43055a26, 0x4319fe1e, 0x4331d3f4, 0x434d5a3e, 0x436d232b, 0x4388ebc5,
   0x439e1d27, 0x43b6964a, 0x43d2d927, 0x43f37bd8, 0x440c95d8, 0x4422586d, 0x443b793b, 0x44587db7,
   0x447a0000, 0x44905906, 0x44a6b0b0, 0x44c07da6, 0x44de48f1, 0x45005867, 0x451435fb, 0x452b26b7,
   0x4545a471, 0x45643bdc, 0x4583c7b8, 0x45982d67, 0x45afbb4e, 0x45caee88, 0x45ea5789, 0x46074e93]

/-- Candidate reciprocals of the powers, checked below against DIVSS. -/
private def reciprocals : Array (BitVec 32) :=
  #[0x3f800000, 0x3f5dafd7, 0x3f3ff911, 0x3f263de0, 0x3f0ff59a, 0x3ef953cf, 0x3ed7e89b, 0x3ebaf81b,
   0x3ea1e89b, 0x3e8c3504, 0x3e72d423, 0x3e5247ed, 0x3e361887, 0x3e1db040, 0x3e088d77, 0x3dec7fd6,
   0x3dcccccd, 0x3db15978, 0x3d99940d, 0x3d84fe4d, 0x3d6655c2, 0x3d47763f, 0x3d2cba15, 0x3d159348,
   0x3d0186e3, 0x3ce054d2, 0x3cc2434f, 0x3ca8398b, 0x3c91ad39, 0x3c7c4d33, 0x3c5a7bf2, 0x3c3d3311,
   0x3c23d70a, 0x3c0de12d, 0x3bf5b9b0, 0x3bd4ca15, 0x3bb8449c, 0x3b9f91cc, 0x3b8a2e77, 0x3b6f520e,
   0x3b4f3e38, 0x3b33770f, 0x3b1b690d, 0x3b06946f, 0x3ae91528, 0x3ac9d75c, 0x3aaec98e, 0x3a975c0e,
   0x3a83126f, 0x3a6301e2, 0x3a44948c, 0x3a2a3b44, 0x3a136a16, 0x39ff4fac, 0x39dd1725, 0x39bf74d7,
   0x39a5cb60, 0x398f9272, 0x3978a815, 0x395753e4, 0x393a7753, 0x39217916, 0x390bd472, 0x38f22ce2]

def power (j : Nat) : BitVec 32 := powers[j]?.getD 0
def reciprocal (j : Nat) : BitVec 32 := reciprocals[j]?.getD 0
def divide (p : BitVec 32) := divsSpec 32 0x1f80 (movsLoadSpec 32 (0x3f800000 : BitVec 32)) p

private theorem divides : (List.range 64).all (fun j => divide (power j) == movsLoadSpec 32 (reciprocal j)) = true := by
  decide +kernel
private theorem range : (List.range 64).all (fun j => 0x3f800000 ≤ (power j).toNat && (power j).toNat ≤ 0x461c4000) = true := by
  decide +kernel

theorem divideAt {j : Nat} (h : j < 64) : divide (power j) = movsLoadSpec 32 (reciprocal j) :=
  beq_iff_eq.mp (List.all_eq_true.mp divides j (List.mem_range.mpr h))

theorem rangeAt {j : Nat} (h : j < 64) : 0x3f800000 ≤ (power j).toNat ∧ (power j).toNat ≤ 0x461c4000 := by
  simpa using List.all_eq_true.mp range j (List.mem_range.mpr h)

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Table
