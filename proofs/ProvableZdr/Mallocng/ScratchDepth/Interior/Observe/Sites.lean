import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts
import ProvableZdr.Llama2c.CallLegs.Turn
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Img

inductive Requirement where
  | ordinary
  | halt
  | locked (base offset : Nat)
  deriving DecidableEq

/-- The exceptional linked instructions in the allocator call graph. The linked decode
    table checks every ordinary entry; actual execution discharges the lock operands. -/
def requirement (pc : BitVec 64) : Requirement :=
  match pc.toNat with
  | 0x406542 | 0x406916 => .locked 3 28
  | 0x40c5a2 | 0x40c5ca | 0x40c5ef | 0x40c610 | 0x40c64f => .locked 7 0
  | 0x406797 | 0x406dc7 => .locked 9 0
  | 0x4063a8 | 0x4063c5 | 0x4063d1 | 0x4063ea | 0x4063f6 | 0x406400 => .halt
  | 0x40640a | 0x406421 | 0x40644e | 0x406473 | 0x406499 | 0x4064fb => .halt
  | 0x406514 | 0x40651b | 0x406655 | 0x406774 | 0x4068bb | 0x4068c7 => .halt
  | 0x4068cd | 0x4068fb | 0x40692e | 0x406938 | 0x406943 | 0x406da0 => .halt
  | 0x406dde | 0x4071fa | 0x407202 | 0x4074c0 | 0x4074fd | 0x4079f3 => .halt
  | 0x407a2e | 0x407aba | 0x407ad7 | 0x407ae4 | 0x407afd | 0x407b09 => .halt
  | 0x407b13 | 0x407b1d | 0x407b34 | 0x407b61 | 0x407b86 | 0x407ba9 => .halt
  | _ => .ordinary

def Requirement.holds (s : KernelState) : Requirement → Prop
  | .ordinary => True
  | .halt => False
  | .locked n off => InLine (gprOf s n + BitVec.ofNat 64 off) 4

noncomputable def window (pc : BitVec 64) : ByteArray :=
  ⟨((List.range 15).map (fun i => load1Section.bytes.getD (pc.toNat-0x401000+i))).toArray⟩

def clean : Except String X86.Syntax.Form → Bool
  | .ok f => !Forbidden f
  | .error _ => false

noncomputable def checkedPC (pc : BitVec 64) : Bool :=
  decide (0x401000 ≤ pc.toNat ∧ pc.toNat + 15 ≤ 0x401000 + 69718) &&
    (requirement pc != .ordinary || clean (X86.Decode.selectForm features64 (window pc)))

noncomputable def table (e : Entry KernelData) :=
  (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all fun off => checkedPC (e.place.base + BitVec.ofNat 64 off)

macro "check_decodes" : tactic => `(tactic|
  (delta table checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [←Array.findSome?_toList]
   decide +kernel))

/-- The actual window at the cursor is read through the running task's selected page table. -/
theorem fetch {x : State image} {tid t} (agree : Agrees instrs.lifting x) (run : Running x tid t)
    (lo : 0x401000 ≤ x.machine.RIP.toNat) (hi : x.machine.RIP.toNat + 15 ≤ 0x401000 + 69718) :
    fetchBytes x.machine = window x.machine.RIP := by
  obtain ⟨_,task,user⟩ := run.user
  obtain ⟨⟨sid,code,spaces⟩,_,_⟩ := agree.machine ⟨tid,_,run.position⟩
  obtain ⟨_,ft,same⟩ := spaces tid _ run.position
  rw [task] at ft; cases ft
  obtain ⟨sp,mapped,_⟩ := id code
  have cur : x.machine.external.currentSpace? = some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,run.current,Option.bind_some,task,same,mapped]
  have linked : ∀ b ∈ load1Section.toCodeMap, b ∈ image.code :=
    fun _ hb => Prelude.ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  have read := ProvableZdr.Linux.Decode.readPrefix_section code mapped linked (by decide +kernel) lo hi
  unfold fetchBytes window
  simp only [cur,show (Machine.ThreadContext.capture x.machine).RIP = x.machine.RIP from rfl]
  rw [read]; rfl

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
