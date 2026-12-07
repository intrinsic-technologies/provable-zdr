import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations.Packet
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

namespace ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure (fileClosureNames fileDepth fileMaxDepth fileMaxDepth_image)
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Certificates.FileReader.Restrict
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.ReadCheckpoint

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open Basic Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Direct-call closure of the open wrapper, including its errno path. -/
private def names : List Sym := ["__errno_location", "__syscall_cp", "__syscall_cp_c", "__syscall_ret", "open"]
private def member (f : Sym) : Prop := f ∈ names
private def isMember (f : Sym) : Bool := names.contains f
private theorem isMember_sound (f : Sym) (h : isMember f = true) : member f := by
  simpa [isMember, member] using h

local macro "restrict_open_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       isMember_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) isMember $nb = true))
     (fileRegistered_all $sym (by decide +kernel))))

private theorem registered : ∀ f, member f → RegisteredFor fileDepth fileMaxDepth member f := by
  intro f hf
  simp only [member, names, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · restrict_open_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_open_sym "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.blocks_past 1
  · restrict_open_sym "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c Fn.__syscall_cp_c.blocks_past 3
  · restrict_open_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_open_sym "open" Fn.open_.fn place_open_ Fn.open_.blocks_past 10

private noncomputable def closure : Closure where
  names := ⟨names, member, fun _ => Iff.rfl, fileDepth, fileMaxDepth, fileMaxDepth_image,
    fun _ _ => True, fun _ _ => False, fun _ _ _ _ => False, registered⟩
  certificate := checkpointNoHeapCertificate
  certificateMember f hf := by
    simp only [member, names, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


theorem walks {l : Launch} {ds0 H0 ds c v} {x : State image} {t outer}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (pre : openSpec.pre c v x.machine.external)
    (env : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem) (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1 Musl.openDepth)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "open" v ds x t outer) :
    Walked checkpointNoHeapClosure l ds x outer ∧
      ∀ {p y u}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Running y l.tid u →
        u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile" := by
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    have funcOpen : image.func "open" = some (Fn.open_.ir place_open_) :=
      Image.func_of_entry (Image.ofList_entry (code := code) namesNodup
        (e := ⟨Fn.open_.fn, place_open_⟩)
        (i := entries.findIdx (fun e => e.fn.name == "open")) rfl)
    rw [Thread.enterFn_of_func funcOpen] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.open_.live 0); decide +kernel)).2
  have floor : 0x401000 + fileMaxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack, regs.rsp]
    have low := frame.statics.floor
    have enough : (96 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 96 ≤ _; omega)
    rw [BitVec.toNat_sub_of_le enough]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged

  have small : Walked closure l ds x outer := by
    apply stdio_admitted_walk_mayFault closure (by decide +kernel : "open" ∈ names)
      openSpec_satisfies pre entry.kernel.quiet.current entry.kernel.noKvm (fun _ _ h => h.elim)
      (fun h => by cases h) (fun _ _ _ _ => EpilogueFpAt.vacuous (fun _ _ _ _ h => h)) _ entry.enter
      entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies
    refine replyOk_of_trace (S := openSpec) (R := Packet l c)
      (fun _ _ post _ hr => classify pre post.choose_spec.1 env fs flags apart hr)
      (fun _ _ h => h.elim) (fun h => by cases h) (fun _ pend facts go _ hr => by
        obtain ⟨value, dst, ⟨args, rfl, made, answers, eqn, ran⟩, effect, _⟩ := hr
        cases eqn
        apply reply_rsp_and_facts_of_keptTasks pend facts go
        intro task e found phase
        obtain ⟨nr, argsEq⟩ := CheckpointSeekReply.madeCallAtPending pend found phase made
        rw [nr, argsEq]
        rcases effect with ⟨_, _, rfl⟩ | ⟨_, _, _, t', _, rfl⟩
        · exact ⟨_, _, ran, rfl, rfl, rfl, facts.kvm, facts.socketAbsent⟩
        · exact ⟨_, _, ran, rfl, rfl, rfl, installNoKvm facts.kvm, facts.socketAbsent⟩)
  refine ⟨reopenWalked pre env fs flags apart entry.kernel.quiet.current entry.kernel.noKvm entry.enter
    entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies, ?_⟩
  intro p y u inside run
  have m := small.toGeneric.runningMember inside run
  change u.fn ∈ ["__errno_location", "__syscall_cp", "__syscall_cp_c", "__syscall_ret", "open"] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with h | h | h | h | h <;> rw [h] <;> decide

end ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
