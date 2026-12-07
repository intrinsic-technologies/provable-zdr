import ProvableZdr.Llama2c.Musl.Stdio.StdoutChild
import ProvableZdr.Llama2c.Musl.Stdio.KernelCopyFrame
import ProvableZdr.Llama2c.Musl.Stdio.WriteBoundary

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

structure Window (c : Call) (sp : AddressSpace) : Prop where
  selected : c.mem.currentSpace?=some sp
  low : (c.rsp-16).toNat+8≤AddressSpace.userAddressLimit
  writable : Writable code c.mem (c.rsp-16) 8
  allocated : ∀ a page off, Memory.location (Memory.space c.mem) a=some (page,off) → page<c.mem.backing.nextPage
  anonymous : NoFilePages sp (c.rsp-16).toNat 8
  codeApart : CodeApart c.mem code sp (c.rsp-16).toNat 8

theorem installedFrame (c : Call) : KeptBytes c.mem (installed c) [(word c.args 7+72,8)] :=
  KeptBytes.store c.mem _ (0x40efff : Ptr)

theorem Window.pending {c sp tid k} (h : Window c sp) (ph : PhaseChanged (installed c) k tid) (cur : k.current=some tid) :
    Winsize.Buffer k sp (c.rsp-16) := by
  obtain ⟨sel,backing⟩ := ph.memory (ph.current.symm.trans cur)
  obtain ⟨b,eq⟩ := (installedFrame c).eq
  have selected : k.currentSpace?=some sp := sel.trans (by rw [eq]; exact h.selected)
  have view : Memory.space k=Memory.space c.mem := (congrArg (·.getD {}) sel).trans (installedFrame c).space
  have allocated (a page off : Nat) (loc : Memory.location (Memory.space k) a=some (page,off)) : page<k.backing.nextPage := by
    have owned := h.allocated a page off (view ▸ loc)
    rwa [backing,(installedFrame c).nextPage]
  have full := accessiblePrefix_of_accessible k (c.rsp-16) 8 .Memory_Write (.inr rfl)
    (Accessible.of_space' view h.writable.2.1) h.writable.1 allocated
  change (Memory.space k).accessiblePrefix k.backing .write (c.rsp-16).toNat 8=8 at full
  rw [show Memory.space k=sp from congrArg (·.getD {}) selected] at full
  refine ⟨selected,h.low,AccessOk.of_full selected full,h.anonymous,?_⟩
  intro sid space found
  apply h.codeApart sid space
  change k.spaces.get? sid=some space at found
  have same := congrArg KernelData.spaces ph.eq_tasks
  change k.spaces=(installed c).spaces at same
  rw [same,eq] at found
  exact found

structure Environment (c : Call) (id : TtyId) : Prop where
  target : WriteRequest.WritableTty c.mem 1 id
  quiet : CurrentQuiet c.mem
  handler : ∀ tid, c.mem.current=some tid → ¬HandlerAt c.mem tid 0x40f13c
  kvm : NoKvm c.mem
  unarmed : NoArmedTimer c.mem

theorem Environment.unarmedInstalled {c id} (h : Environment c id) : NoArmedTimer (installed c) := by
  obtain ⟨b,eq⟩ := (installedFrame c).eq; rw [eq]; exact h.unarmed

theorem Environment.pending {c id tid k} (h : Environment c id)
    (ph : PhaseChanged (installed c) k tid) (cur : k.current=some tid) :
    (∃ d : WriteRequest.TtyFd k 1 id, d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false) ∧
      CurrentQuiet k ∧ (¬HandlerAt k tid 0x40f13c) ∧ k.allKvmReferenced=true := by
  have start := ph.current.symm.trans cur
  obtain ⟨b,eq⟩ := (installedFrame c).eq
  have prior : WriteRequest.WritableTty (installed c) 1 id := by rw [eq]; exact h.target.transport rfl rfl rfl
  obtain ⟨d,ok⟩ := prior.phase ph start
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨⟨d,w.down.1⟩,ph.currentQuiet (by rw [eq]; exact h.quiet),?_,(ph.noKvm ?_).allKvmReferenced⟩
  · intro found
    have before := ph.handlerAt.mp found
    rw [eq] at before start
    exact h.handler _ start before
  · rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩

/-- The actual installed callback, thread phase changes and one bounded copy
describe every state from which the wrapper can invoke its ordinary writer. -/
structure AfterIoctl (c : Call) (sp : AddressSpace) (tid : Tid) (before : KernelState) (raw : Ptr)
    (k m : KernelData) : Prop where
  current : before.external.current=some tid
  pending : PhaseChanged (installed c) before.external tid
  effect : Winsize.Effect before.external sp (c.rsp-16) raw k
  resumed : PhaseChanged k m tid

theorem AfterIoctl.memory {c sp tid before raw k m} (h : AfterIoctl c sp tid before raw k m) (window : Window c sp) :
    Memory.space m=Memory.space c.mem ∧ ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      Apart c.mem p (n/8) (word c.args 7+72) 8 → Apart c.mem p (n/8) (c.rsp-16) 8 →
      memLoad m p n=memLoad c.mem p n := by
  have buffer := window.pending h.pending h.current
  have copy := h.effect.frame buffer
  have first := h.pending.memory (h.pending.current.symm.trans h.current)
  have last := h.resumed.memory ((h.effect.memory buffer).1.trans h.current)
  have entry := installedFrame c
  have view : Memory.space before.external=Memory.space c.mem := (congrArg (·.getD {}) first.1).trans entry.space
  refine ⟨(congrArg (·.getD {}) last.1).trans (copy.space.trans view),?_⟩
  intro p n low awayFlag awayBuf
  rw [Musl.memLoad_of_memory last.1 last.2,copy.load low (by simpa using Apart.of_space' view awayBuf),
    Musl.memLoad_of_memory first.1 first.2,entry.load low (by simpa using awayFlag)]

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite

