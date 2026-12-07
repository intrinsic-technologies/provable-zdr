import ProvableZdr.Llama2c.Main.Exit.LockObserved

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs

/-- Each instruction in _fini occupies one byte at the end of the executable segment. -/
def shutdownWidth (p : BitVec 64) : Nat := if 0x412053 ≤ p.toNat ∧ p.toNat < 0x412056 then 1 else 15

private theorem firstByte {x : State image} {tid t} (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (lo : 0x401000 ≤ x.machine.RIP.toNat) (hi : x.machine.RIP.toNat < 0x412056) :
    ∃ rest : List UInt8, fetchBytes x.machine =
      ⟨(load1Section.bytes.getD (x.machine.RIP.toNat-0x401000) :: rest).toArray⟩ := by
  obtain ⟨task,found,_⟩ := run.user
  obtain ⟨⟨sid,codeIn,spaces⟩,_,_⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨_,ft,same⟩ := spaces tid _ run.position
  rw [found] at ft; cases ft
  obtain ⟨sp,hsp,_⟩ := id codeIn
  have cur : x.machine.external.currentSpace?=some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,run.current,Option.bind_some,found,same,hsp]
  have bytes : ∀ b∈load1Section.toCodeMap, b∈image.code :=
    fun _ hb => Prelude.ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  have bound : x.machine.RIP.toNat-0x401000 < load1Section.bytes.size := by
    change x.machine.RIP.toNat-0x401000 < 69718; omega
  obtain ⟨_,_,_,read⟩ := Linux.Decode.section_byte codeIn hsp bytes (by decide +kernel) bound
  change sp.readByte? _ .execute (0x401000 + (x.machine.RIP.toNat-0x401000)) = _ at read
  rw [Nat.add_sub_cancel' lo] at read
  have user := Linux.Decode.isUser_of_lt (x:=x.machine.RIP.toNat) (by omega)
  refine ⟨(sp.readPrefix x.machine.external.backing .execute (x.machine.RIP.toNat+1) 14).bytes,?_⟩
  unfold fetchBytes
  rw [cur]
  change ByteArray.mk (sp.readPrefix _ .execute x.machine.RIP.toNat (14+1)).bytes.toArray = _
  rw [AddressSpace.readPrefix]
  simp only [user,Bool.not_true,Bool.false_eq_true,ite_false,read]

private def shortClean (b : UInt8) := Startup.Instruction.cleanForm (Decode.selectForm features64 ⟨#[b]⟩)

set_option maxRecDepth 20000 in
private theorem lastThree : ∀ i : Fin 3, shortClean (load1Section.bytes.getD (0x412053-0x401000+i.val)) = true := by
  delta shortClean Decode.selectForm Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private theorem selectedClean {d} (h : Startup.Instruction.cleanForm d = true) :
    ∃ form, d = .ok form ∧ (!Forbidden form) = true := by
  cases d with
  | error => cases h
  | ok f => exact ⟨f,rfl,h⟩

/-- Observe using just the linked opcode at the final three PCs. The actual
    fetch can contain arbitrary bytes from past the end of the linked text. -/
theorem shutdownObservedAt {l : Launch} {x : State image} {u pc} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid u) (at_ : Thread.pc image u = some pc) (lo : 0x401000 ≤ pc.toNat)
    (hi : pc.toNat+shutdownWidth pc ≤ 0x401000+69718) (clean : shutdownDecode pc = true)
    (inputs : StepInputs) : Observed l x.machine (.run inputs) := by
  by_cases end_ : 0x412053 ≤ pc.toNat ∧ pc.toNat < 0x412056
  · have rip : x.machine.RIP = pc := Option.some.inj ((Startup.Instruction.fetch ag run).1.symm.trans at_)
    obtain ⟨rest,fetch⟩ := firstByte ag run (rip ▸ lo) (rip ▸ end_.2)
    rw [rip] at fetch
    let byte := load1Section.bytes.getD (pc.toNat-0x401000)
    have ok := lastThree ⟨pc.toNat-0x412053,by omega⟩
    change shortClean (load1Section.bytes.getD (0x412053 - 0x401000 + (pc.toNat-0x412053))) = true at ok
    rw [show 0x412053-0x401000 + (pc.toNat-0x412053) = pc.toNat-0x401000 by omega] at ok
    change Startup.Instruction.cleanForm (Decode.selectForm features64 ⟨#[byte]⟩) = true at ok
    obtain ⟨form,selected,allowed⟩ := selectedClean ok
    have dec := Linux.Decode.selectForm_ext (Linux.Decode.byteAt_append (l:=[byte]) (t:=rest)) selected
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨form,fetch ▸ dec,by simp only [AllowedIn,allowedAt,allowed,Bool.true_or]⟩
  · exact shutdownObserved ag run at_ lo (by simpa only [shutdownWidth,ite_eq_right end_] using hi) clean inputs

end ProvableZdr.Llama2c.Main.Exit
