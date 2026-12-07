import P256.Proofs.Sec1Serialize.Tail.Initialize.Zero.Second.Store
import P256.Proofs.Sec1Serialize.Tail.Initialize.Zero.Second.Index

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace P256.Proofs.Sec1Serialize

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

variable [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {bytes : ByteArray} {infinity : Bool}

private theorem run_second_zero8 (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (pc offset : Nat) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (ho : offset ≤ 312) (hl : 193 ≤ offset)
    (ha : ∀ v : RamState, storeAddrAt (Extracted.textAddress + BitVec.ofNat 64 pc) am
      (3 + am.tail.length) v = v.regValue .rsp + (312 - BitVec.ofNat 64 offset))
    (hn : pc + (3 + am.tail.length) < 118431)
    (hcode : Extracted.textBytes.toListFrom pc (3 + am.tail.length) =
      0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 0))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 pc) :
    ∃ u, Advances boundary 1 t u ∧ Preparing s u boundary bytes infinity ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 (pc + (3 + am.tail.length)) ∧
      u.regValue .rax = t.regValue .rax := by
  exact Preparing.second_zero8_exact pre h pc offset am hv hx hb ho hl ha hn hcode rip

private theorem run_second_zero64 (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (pc offset : Nat) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (ho : offset ≤ 312) (hl : 200 ≤ offset) (halign : offset % 8 = 0)
    (ha : ∀ v : RamState, storeAddrAt (Extracted.textAddress + BitVec.ofNat 64 pc) am
      (7 + am.tail.length) v = v.regValue .rsp + (312 - BitVec.ofNat 64 offset))
    (hn : pc + (7 + am.tail.length) < 118431)
    (hcode : Extracted.textBytes.toListFrom pc (7 + am.tail.length) =
      0x48 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 pc) :
    ∃ u, Advances boundary 1 t u ∧ Preparing s u boundary bytes infinity ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 (pc + (7 + am.tail.length)) ∧
      u.regValue .rax = t.regValue .rax := by
  exact Preparing.second_zero64_exact pre h pc offset am hv hx hb ho hl halign ha hn hcode rip

private theorem prepare_zero_second_prefix_exact (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (rip : t.RIP = 0x111141) :
    ∃ u, Advances boundary 5 t u ∧ Preparing s u boundary bytes infinity ∧
      u.RIP = 0x11116a ∧ u.regValue .rax = t.regValue .rax := by
  obtain ⟨t0, step0, h0, r0, a0⟩ := run_second_zero8 pre h 0x11141 232 (.sib 4 none 0 (.d8 80))
    (by decide) rfl rfl (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) rip
  obtain ⟨t1, step1, h1, r1, a1⟩ := run_second_zero64 pre h0 0x11146 240 (.sib 4 none 0 (.d8 72))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r0
  obtain ⟨t2, step2, h2, r2, a2⟩ := run_second_zero64 pre h1 0x1114f 248 (.sib 4 none 0 (.d8 64))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r1
  obtain ⟨t3, step3, h3, r3, a3⟩ := run_second_zero64 pre h2 0x11158 256 (.sib 4 none 0 (.d8 56))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r2
  obtain ⟨t4, step4, h4, r4, a4⟩ := run_second_zero64 pre h3 0x11161 264 (.sib 4 none 0 (.d8 48))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r3
  have htail4 : (AddrMode.sib 4 none 0 (.d8 48)).tail.length = 2 := by decide
  have r4' : t4.RIP = 0x11116a := by
    calc
      t4.RIP = Extracted.textAddress + BitVec.ofNat 64
          (0x11161 + (7 + (AddrMode.sib 4 none 0 (.d8 48)).tail.length)) := r4
      _ = 0x11116a := by rw [htail4]; decide
  exact ⟨t4, (((step0.trans step1).trans step2).trans step3).trans step4, h4, r4',
    a4.trans (a3.trans (a2.trans (a1.trans a0)))⟩

private theorem prepare_zero_second_suffix_exact (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (rip : t.RIP = 0x11116a) :
    ∃ u, Advances boundary 4 t u ∧ Preparing s u boundary bytes infinity ∧ u.RIP = 0x11118e ∧
      u.regValue .rax = t.regValue .rax := by
  obtain ⟨t5, step5, h5, r5, a5⟩ := run_second_zero64 pre h 0x1116a 272 (.sib 4 none 0 (.d8 40))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) (by
      have htail5 : (AddrMode.sib 4 none 0 (.d8 40)).tail.length = 2 := by decide
      simpa [htail5, BitVec.ofNat_add, ← BitVec.add_assoc, Extracted.textAddress,
        BitVec.reduceAdd] using rip)
  obtain ⟨t6, step6, h6, r6, a6⟩ := run_second_zero64 pre h5 0x11173 280 (.sib 4 none 0 (.d8 32))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r5
  obtain ⟨t7, step7, h7, r7, a7⟩ := run_second_zero64 pre h6 0x1117c 288 (.sib 4 none 0 (.d8 24))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r6
  obtain ⟨t8, step8, h8, r8, a8⟩ := run_second_zero64 pre h7 0x11185 296 (.sib 4 none 0 (.d8 16))
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro; rfl) (by decide) (by decide +kernel) r7
  have htail8 : (AddrMode.sib 4 none 0 (.d8 16)).tail.length = 2 := by decide
  have r8' : t8.RIP = 0x11118e := by
    calc
      t8.RIP = Extracted.textAddress + BitVec.ofNat 64
          (0x11185 + (7 + (AddrMode.sib 4 none 0 (.d8 16)).tail.length)) := r8
      _ = 0x11118e := by rw [htail8]; decide
  exact ⟨t8, (((step5.trans step6).trans step7).trans step8), h8, r8',
    a8.trans (a7.trans (a6.trans a5))⟩

theorem prepare_zero_second_exact (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (rip : t.RIP = 0x111141) :
    ∃ u, Advances boundary 9 t u ∧ Preparing s u boundary bytes infinity ∧ u.RIP = 0x11118e ∧
      u.regValue .rax = t.regValue .rax := by
  obtain ⟨mid,preSteps,hm,rm,am⟩ := prepare_zero_second_prefix_exact pre h rip
  obtain ⟨u,suffixSteps,hu,ru,au⟩ := prepare_zero_second_suffix_exact pre hm rm
  exact ⟨u, preSteps.trans suffixSteps, hu, ru, au.trans am⟩

theorem prepare_zero_second_index_exact (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (rip : t.RIP = 0x111141)
    (rax : t.regValue .rax = if infinity then 1 else 0) :
    ∃ u, Advances boundary 12 t u ∧ SelectionEntry s u boundary bytes infinity := by
  obtain ⟨u,nine,hu,ip,a⟩ := prepare_zero_second_exact pre h rip
  obtain ⟨v,three,post⟩ := prepare_index_exact pre hu ip (a.trans rax)
  exact ⟨v,nine.trans three,post⟩

theorem prepare_zero_second_index (pre : CalleePre s boundary 0x110d70 72 65 328)
    (h : Preparing s t boundary bytes infinity) (rip : t.RIP = 0x111141)
    (rax : t.regValue .rax = if infinity then 1 else 0) :
    ∃ u, SelectionEntry s u boundary bytes infinity := by
  obtain ⟨u,_,post⟩ := prepare_zero_second_index_exact pre h rip rax
  exact ⟨u,post⟩

end P256.Proofs.Sec1Serialize
