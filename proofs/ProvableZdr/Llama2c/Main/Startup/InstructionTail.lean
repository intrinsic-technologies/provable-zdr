import ProvableZdr.Llama2c.Main.Startup.InstructionSites
import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec (features64 fetchBytes Forbidden)
open ProvableZdr.Spec.Llama2c (AllowedIn allowedAt)
set_option maxRecDepth 16000

/-- The part of a fifteen-byte fetch which lies in the executable section. -/
noncomputable def textPrefix (pc : BitVec 64) : List UInt8 :=
  (List.range (min 15 (0x412056-pc.toNat))).map fun i =>
    Img.load1Section.bytes.getD (pc.toNat-0x401000+i)

/-- Bytes beyond the executable section may depend on the address space.
    The actual fetch still extends every instruction prefix inside the section. -/
theorem fetchExtends {x : State Img.image} {tid t pc} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid t) (atPC : Thread.pc Img.image t=some pc)
    (low : 0x401000≤pc.toNat) (high : pc.toNat≤0x412056) :
    Linux.Decode.Extends ⟨(textPrefix pc).toArray⟩ (fetchBytes x.machine) := by
  have rip := Option.some.inj ((fetch ag run).1.symm.trans atPC)
  obtain ⟨⟨sid,code,spaces⟩,_,_⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨task,ft,selected⟩ := spaces tid _ run.position
  obtain ⟨sp,hsp,_⟩ := id code
  have cur : x.machine.external.currentSpace?=some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,run.current,Option.bind_some,ft,selected,hsp]
  have bytes : ∀ b∈Img.load1Section.toCodeMap, b∈Img.image.code :=
    fun _ hb => Prelude.ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  let n := min 15 (0x412056-pc.toNat)
  have bound : pc.toNat+n≤0x401000+69718 := by dsimp [n]; omega
  have read := Linux.Decode.readPrefix_section code hsp bytes (by decide +kernel) low bound
  let all := (sp.readPrefix x.machine.external.backing .execute pc.toNat 15).bytes
  have cut : textPrefix pc=all.take n := by
    have trim := readPrefix_take sp x.machine.external.backing .execute n 15 pc.toNat (Nat.min_le_left ..)
    rw [read] at trim
    exact trim
  have full : textPrefix pc++all.drop n=all := cut ▸ List.take_append_drop ..
  unfold fetchBytes
  rw [cur,rip]
  change Linux.Decode.Extends _ ⟨all.toArray⟩
  rw [←full]
  exact Linux.Decode.byteAt_append

/-- At the end of text, the static selector's successful result is independent
    of padding and of a later fault during the physical fifteen-byte fetch. -/
theorem allowedPrefix {x : State Img.image} {tid t pc} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid t) (atPC : Thread.pc Img.image t=some pc) (low : 0x401000≤pc.toNat)
    (high : pc.toNat≤0x412056)
    (cert : cleanForm (Decode.selectForm features64 ⟨(textPrefix pc).toArray⟩)=true) :
    ∃ f, Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  cases dec : Decode.selectForm features64 ⟨(textPrefix pc).toArray⟩ with
  | error e => rw [dec] at cert; contradiction
  | ok f =>
    rw [dec] at cert
    have clean : (!Forbidden f)=true := cert
    exact ⟨f,Linux.Decode.selectForm_ext (fetchExtends ag run atPC low high) dec,
      by simp only [AllowedIn,allowedAt,clean,Bool.true_or]⟩

/-- All three instructions of the linked _fini run at the end of .text. -/
theorem finiAllowed {x : State Img.image} {tid t} (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (fn : t.fn="_fini") : ∃ f, Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  let e : Entry KernelData := ⟨Img.Fn._fini.fn,Img.place__fini⟩
  have lookup : Img.image.entry t.fn=some e := by rw [fn]; rfl
  let j := e.fn.code.firsts.get t.label+t.index
  have pc : Thread.pc Img.image t=some (e.place.pc e.fn.code j) := by
    simp only [Thread.pc,Thread.nextAddr,lookup,Option.map_some]; rfl
  have off : e.fn.code.offsets.get j∈0::Linux.Decode.tableVals e.fn.code.offsets :=
    List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _)
  have sites : (0::Linux.Decode.tableVals e.fn.code.offsets).all (fun i =>
      let a := e.place.base+BitVec.ofNat 64 i
      decide (0x401000≤a.toNat ∧ a.toNat≤0x412056) && cleanForm (Decode.selectForm features64 ⟨(textPrefix a).toArray⟩))=true := by
    delta Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel
  obtain ⟨size,cert⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sites _ off)
  obtain ⟨lo,hi⟩ := of_decide_eq_true size
  exact allowedPrefix ag run pc lo hi cert

end ProvableZdr.Llama2c.Main.Startup.Instruction
