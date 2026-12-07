import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap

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

/-- Direct-call closure of the mmap wrapper, including its errno path. -/
private def names : List Sym := ["__errno_location", "__mmap", "__syscall_ret", "__vm_wait"]
private def member (f : Sym) : Prop := f ∈ names
private def isMember (f : Sym) : Bool := names.contains f
private theorem isMember_sound (f : Sym) (h : isMember f = true) : member f := by
  simpa [isMember, member] using h

local macro "restrict_mmap_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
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
  rcases hf with rfl | rfl | rfl | rfl
  · restrict_mmap_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_mmap_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past 16
  · restrict_mmap_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_mmap_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1

private noncomputable def closure : Closure where
  names := ⟨names, member, fun _ => Iff.rfl, fileDepth, fileMaxDepth, fileMaxDepth_image,
    fun _ _ => True, fun _ _ => False, fun _ _ _ _ => False, registered⟩
  certificate := checkpointNoHeapCertificate
  certificateMember f hf := by
    simp only [member, names, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem mmap_preserves {a : Mmap.MmapFile.Activation} {tid f site cont stack regs answers}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ value k',
      Musl.CallReplied x.machine (.reply answers) Mmap.number (MmapRaw a.caller.args) value k' ∧
      Mmap.MmapFile.FileOutcome x.machine.external a.src.file.file value k') :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨value, k', ⟨rawArgs, _, hmade, ans', heqAns, hexec⟩, hout⟩ := hrep
  cases heqAns
  obtain ⟨task0, sp0, ht0, hs0, d, choice, _, rfl, rfl⟩ := hout
  have hkeep := ReadCheckpoint.Mmap.chosen_keep d task0.space choice
  have hfields := ReadCheckpoint.Mmap.chosen_fields d task0.space choice
  have hsocks : (ReadCheckpoint.Mmap.chosenEffect x.machine.external task0.space d.file.file choice).kernel.sockets =
      x.machine.external.sockets := by
    simpa only [] using congrArg KernelData.sockets hkeep
  have hkvm := ReadCheckpoint.Mmap.chosen_noKvm d task0.space choice facts.kvm
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnr, hargEq⟩ := CheckpointSeekReply.madeCallAtPending pend found phase hmade
  rw [hnr, hargEq]
  exact ⟨_, _, hexec, hfields.2.2.2.1, hfields.2.2.1, hfields.2.2.2.2.1, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

private theorem narrowWalk
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Mmap.MmapFile.Activation} {args : Regs} {t : Thread KernelData}
    (pre : CheckpointClosure.mmapSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "__mmap" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + closure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked closure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ value k',
      Musl.CallReplied r.1 r.2 Mmap.number (MmapRaw a.caller.args) value k' ∧
      Mmap.MmapFile.FileOutcome r.1.external a.src.file.file value k'
  refine stdio_admitted_walk_mayFault closure (by decide +kernel)
    Mmap.MmapFile.mmapFileTimer_satisfies pre quiet kvm
    (fun _ _ h => h.elim) (fun h => by cases h)
    (fun _ _ _ _ => EpilogueFpAt.vacuous (fun _ _ _ _ h => h))
    (replyOk_of_trace (S := Mmap.MmapFile.timerFileSpec) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨_, s, d, value, k', _, hrs, _, hrep, hout, _⟩ := hpost
        rw [hrs] at hr
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨value, k', hrep, hout⟩)
      (fun _ _ h => h.elim) (fun h => by cases h)
      (fun _ pend factsX go _ hr => mmap_preserves (a := a) pend factsX go hr))
    enter ag run only floor sockets zombies

/-- The common reader walk supplies the Musl.Mman.site facts. The narrower walk excludes FILE locks. -/
theorem walks {l : Launch} {ds0 H0 ds a v} {x : State image} {t outer}
    (frame : ReaderFrame l ds0 H0 .reopened ds x.machine)
    (pre : CheckpointClosure.mmapSpec.pre a v x.machine.external)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "__mmap" v ds x t outer) :
    Walked checkpointNoHeapClosure l ds x outer ∧
      ∀ {p y u}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Running y l.tid u →
        u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile" := by
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    rw [Thread.enterFn_of_func func___mmap] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.__mmap.live 0); decide +kernel)).2
  have floor : 0x401000 + fileMaxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack, regs.rsp]
    have low := frame.statics.floor
    have enough : (96 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 96 ≤ _; omega)
    rw [BitVec.toNat_sub_of_le enough]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged
  have small := narrowWalk (entry := ds) pre entry.kernel.quiet.current entry.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies
  refine ⟨mmapWalked pre entry.kernel.quiet.current entry.kernel.noKvm entry.enter
    entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies, ?_⟩
  intro p y u inside run
  have m := small.toGeneric.runningMember inside run
  change u.fn ∈ ["__errno_location", "__mmap", "__syscall_ret", "__vm_wait"] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with h | h | h | h <;> rw [h] <;> decide

end ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap
