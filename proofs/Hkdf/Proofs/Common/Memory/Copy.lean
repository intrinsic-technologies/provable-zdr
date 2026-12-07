import Hkdf.Proofs.Common.Memory.Copy.Prologue
import Hkdf.Proofs.Common.Memory.Copy.Body
import Hkdf.Proofs.Common.Memory.Copy.Loops
import Hkdf.Proofs.Common.Memory.Copy.Return

set_option autoImplicit false

open Hkdf.Proofs.Program

open Hkdf.Proofs.Common.Machine (CalleePre CalleeResult boundary_ne_program inProgram_of_textOffset programLoaded_codeIn programText_slice supportedMachine_readyToStep)
open Hkdf.Proofs.Common.Memory.Copy (CopyState copyComponents destinationLow finish middle registerComponents tailCount)

namespace Hkdf.Proofs.Common.Memory

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem memcpy_inProgram (offset : Nat) (h : offset < 47) :
    InProgram ((0x2000dd60 : BitVec 64) + BitVec.ofNat 64 offset) := by
  have hi := inProgram_of_textOffset (0xdd60+offset) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hi
  exact hi

/-- Leading bytes copied before the aligned word loop. -/
def memcpyHead (s : RamState) (n : Nat) : Nat :=
  min n ((8 - (s.regValue .rdi).toNat % 8) % 8)

/-- The entry to a measured REP in memcpy's head, bulk, or tail. Its register
pointers already include the bytes consumed by earlier phases. -/
def CopyPhaseAt [Bindings] (s : RamState) (boundary : ReturnBoundary) (n width : Nat) (pc : BitVec 64)
    (count iterations before : Nat) : Prop :=
  ∃ t, Advances boundary before s t ∧ CopyState s t count ∧
    t.RIP = pc ∧ rcx.read t = BitVec.ofNat 64 iterations ∧ count + width*iterations ≤ n

def CopyPhase [Bindings] (s : RamState) (boundary : ReturnBoundary) (n width : Nat) (pc : BitVec 64)
    (count iterations : Nat) : Prop :=
  ∃ before, CopyPhaseAt s boundary n width pc count iterations before

/-- The zero counter at any of the three REP sites still consumes one raw step. -/
def memcpySteps (s : RamState) (n : Nat) : Nat :=
  let head := memcpyHead s n
  (7 + max head 1 + 3 + max ((n-head)/8) 1 + 2 + max ((n-head)%8) 1) + 1

theorem memcpy_with_ticks [bindings : Bindings] {s : RamState} {boundary : ReturnBoundary}
    {n stackReserve : Nat} (hp : CalleePre s boundary 0x2000dd60 n n stackReserve)
    (hrdx : s.regValue .rdx = BitVec.ofNat 64 n) (hn : n < 2^32) :
    (∃ final, Advances boundary (memcpySteps s n) s final ∧ CalleeResult s final boundary n stackReserve ∧
      (∀ i < n, final.external[s.regValue .rdi + BitVec.ofNat 64 i]? =
        s.external[s.regValue .rsi + BitVec.ofNat 64 i]?) ∧
      AgreesExcept (copyComponents s n ++ [.reg 4, .rip]) s final) ∧
      (let head := memcpyHead s n
       CopyPhaseAt s boundary n 1 0x2000dd77 0 head 7 ∧
       CopyPhaseAt s boundary n 8 0x2000dd83 head ((n-head)/8) (7+max head 1+3) ∧
       CopyPhaseAt s boundary n 1 0x2000dd8c (head + 8*((n-head)/8)) ((n-head)%8) (7+max head 1+3+max ((n-head)/8) 1+2) ∧
       ∃ last, Advances boundary (memcpySteps s n - 1) s last ∧ last.RIP = 0x2000dd8e ∧ CopyState s last n) := by
  let head := min n ((8 - (s.regValue .rdi).toNat % 8) % 8)
  have hhead : head ≤ n := Nat.min_le_left _ _
  have hhead8 : head < 8 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.mod_lt _ (by decide))
  obtain ⟨s1, a1, hr1, hc1, hi1, h81, hx1, he1⟩ := memcpy_prologue
    (supportedMachine_readyToStep hp.machine) (programLoaded_codeIn hp.loaded)
    hp.outerBoundary hp.rip hrdx (by omega)
  have h1 : CopyState s s1 0 := (CopyState.start (supportedMachine_readyToStep hp.machine)).registers
    hr1 (he1.mono (by simp [registerComponents]))
  have code1 := programText_slice hc1 0xdd77 [0xf3,0xa4] (by decide) (by decide +kernel)
  obtain ⟨s2, a2, h2, hi2, _, he2⟩ := h1.repMovsb hp (more := head) (by omega) hi1 hx1 code1
    (by intro i hi; have ht := memcpy_inProgram (23+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd79 (by decide)))
  have h2' : CopyState s s2 head := by simpa only [Nat.zero_add] using h2
  have dx2 : s2.regValue .rdx = BitVec.ofNat 64 n :=
    (he2.read (n := 64) (r := 2) (by simp)).trans
      ((he1.read (n := 64) (r := 2) (by decide)).trans hrdx)
  have r82 : s2.regValue .r8 = BitVec.ofNat 64 head :=
    (he2.read (n := 64) (r := 8) (by simp)).trans h81
  obtain ⟨s3, a3, h3, hi3, dx3, cx3⟩ := middle hp h2' hhead (by omega) hi2 dx2 r82
  have hbulk : head + 8*((n-head)/8) ≤ n := by omega
  have code3 := programText_slice (programLoaded_codeIn (h3.loaded hp hhead))
    0xdd83 [0xf3,0x48,0xa5] (by decide) (by decide +kernel)
  obtain ⟨s4, a4, h4, hi4, _, he4⟩ := h3.repMovsq hp hbulk hi3 cx3 code3
    (by intro i hi; have ht := memcpy_inProgram (35+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd86 (by decide)))
  have dx4 : s4.regValue .rdx = BitVec.ofNat 64 (n-head) :=
    (he4.read (n := 64) (r := 2) (by simp)).trans dx3
  obtain ⟨s5, a5, h5, hi5, cx5⟩ := tailCount hp h4 hbulk (by omega) hi4 dx4
  have htotal : head + 8*((n-head)/8) + (n-head)%8 = n := by omega
  have code5 := programText_slice (programLoaded_codeIn (h5.loaded hp hbulk))
    0xdd8c [0xf3,0xa4] (by decide) (by decide +kernel)
  obtain ⟨s6, a6, h6, hi6, _, _⟩ := h5.repMovsb hp (by omega) hi5 cx5 code5
    (by intro i hi; have ht := memcpy_inProgram (44+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd8e (by decide)))
  rw [htotal] at h6
  refine ⟨Copy.finish_exact hp h6 hi6 (((((a1.trans a2).trans a3).trans a4).trans a5).trans a6), ?_, ?_, ?_, ?_⟩
  · exact ⟨s1, a1, h1, hi1, hx1, (show 0 + 1*head ≤ n by omega)⟩
  · exact ⟨s3, (a1.trans a2).trans a3, h3, hi3, cx3, hbulk⟩
  · exact ⟨s5, (((a1.trans a2).trans a3).trans a4).trans a5,
      h5, hi5, cx5, (show head + 8*((n-head)/8) + 1*((n-head)%8) ≤ n by omega)⟩
  · refine ⟨s6,?_,hi6,h6⟩
    simpa only [memcpySteps,memcpyHead,head,Nat.add_sub_cancel] using (((((a1.trans a2).trans a3).trans a4).trans a5).trans a6)

theorem memcpy_with_phases_exact [bindings : Bindings] {s : RamState} {boundary : ReturnBoundary}
    {n stackReserve : Nat} (hp : CalleePre s boundary 0x2000dd60 n n stackReserve)
    (hrdx : s.regValue .rdx = BitVec.ofNat 64 n) (hn : n < 2^32) :
    (∃ final, Advances boundary (memcpySteps s n) s final ∧ CalleeResult s final boundary n stackReserve ∧
      (∀ i < n, final.external[s.regValue .rdi + BitVec.ofNat 64 i]? =
        s.external[s.regValue .rsi + BitVec.ofNat 64 i]?) ∧
      AgreesExcept (copyComponents s n ++ [.reg 4, .rip]) s final) ∧
      (let head := memcpyHead s n
       CopyPhase s boundary n 1 0x2000dd77 0 head ∧
       CopyPhase s boundary n 8 0x2000dd83 head ((n-head)/8) ∧
       CopyPhase s boundary n 1 0x2000dd8c (head + 8*((n-head)/8)) ((n-head)%8)) := by
  obtain ⟨result,first,bulk,tail,_⟩ := memcpy_with_ticks hp hrdx hn
  exact ⟨result,⟨_,first⟩,⟨_,bulk⟩,⟨_,tail⟩⟩

theorem memcpy_with_phases [bindings : Bindings] {s : RamState} {boundary : ReturnBoundary}
    {n stackReserve : Nat} (hp : CalleePre s boundary 0x2000dd60 n n stackReserve)
    (hrdx : s.regValue .rdx = BitVec.ofNat 64 n) (hn : n < 2^32) :
    (∃ final, CalleeResult s final boundary n stackReserve ∧
      (∀ i < n, final.external[s.regValue .rdi + BitVec.ofNat 64 i]? =
        s.external[s.regValue .rsi + BitVec.ofNat 64 i]?) ∧
      AgreesExcept (copyComponents s n ++ [.reg 4, .rip]) s final) ∧
      (let head := memcpyHead s n
       CopyPhase s boundary n 1 0x2000dd77 0 head ∧
       CopyPhase s boundary n 8 0x2000dd83 head ((n-head)/8) ∧
       CopyPhase s boundary n 1 0x2000dd8c (head + 8*((n-head)/8)) ((n-head)%8)) := by
  obtain ⟨⟨final,_,post⟩,phases⟩ := memcpy_with_phases_exact hp hrdx hn
  exact ⟨⟨final,post⟩,phases⟩

theorem memcpy_correct [bindings : Bindings] {s : RamState} {boundary : ReturnBoundary}
    {n stackReserve : Nat} (hp : CalleePre s boundary 0x2000dd60 n n stackReserve)
    (hrdx : s.regValue .rdx = BitVec.ofNat 64 n) (hn : n < 2^32) :
    ∃ final, CalleeResult s final boundary n stackReserve ∧
      (∀ i < n, final.external[s.regValue .rdi + BitVec.ofNat 64 i]? =
        s.external[s.regValue .rsi + BitVec.ofNat 64 i]?) ∧
      AgreesExcept (copyComponents s n ++ [.reg 4, .rip]) s final :=
  (memcpy_with_phases hp hrdx hn).1

end Hkdf.Proofs.Common.Memory
