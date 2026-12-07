import ProvableZdr.Llama2c.Musl.Stdio.MarkerCall
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The seven entry spills, the normalizer's return slot, and the EOF flag. -/
def writes (a : Activation) : List Range :=
  StackWords.ranges a.caller (ReadRequest.spills a.caller buffer) ++ [(a.caller.rsp-64,8),(stdin,4)]

structure Frame (a : Activation) (m : KernelData) : Prop where
  space : Memory.space m = Memory.space a.caller.mem
  table : m.currentFileTable? = a.caller.mem.currentFileTable?
  opened : m.openFiles = a.caller.mem.openFiles
  load : ∀ p bits, p.toNat + bits/8 ≤ Memory.userLimit →
    (∀ r ∈ writes a, Apart a.caller.mem p (bits/8) r.1 r.2) → memLoad m p bits = memLoad a.caller.mem p bits

/-- The two changes of task phase and the tty cursor update leave all memory
outside the actual stores intact, including through aliases in the caller. -/
theorem Post.frame {a o rs} (h : Post a o rs) : Frame a o.store := by
  obtain ⟨_,_,_,_,_,_,before,tid,m,v,_,current,sp,enter,_,leave,store⟩ := h
  let c := a.caller
  let out := before.external.modifyTty a.id (fun _ => advance a.tty)
  have first := enter.current.symm.trans current
  have incoming := enter.memory first
  have outgoing := leave.memory (show out.current = some tid from current)
  have scratch := ReadRequest.frame c buffer
  obtain ⟨b,e⟩ := scratch.eq
  have wordsp : word v 4-8 = c.rsp-64 := by rw [sp]; dsimp only [c]; bv_omega
  have spill := KeptBytes.store m (word v 4-8) (ReadReply.link true)
  have flag := KeptBytes.store (ReadReply.spilled true v m) stdin (memLoad a.caller.mem stdin 32 ||| 16)
  have during : m.currentSpace? = (prepared a).currentSpace? := outgoing.1.trans incoming.1
  have bytes : m.backing = (prepared a).backing := outgoing.2.trans incoming.2
  have selected : Memory.space m = Memory.space a.caller.mem := (congrArg (·.getD {}) during).trans scratch.space
  have stackView : Memory.space (ReadReply.spilled true v m) = Memory.space a.caller.mem := spill.space.trans selected
  rw [store]
  refine ⟨flag.space.trans stackView,?_,?_,?_⟩
  · obtain ⟨_,linkEq⟩ := spill.eq
    obtain ⟨_,flagEq⟩ := flag.eq
    have inner : (ReadReply.spilled true v m).currentFileTable? = m.currentFileTable? := by
      unfold ReadReply.spilled; rw [linkEq]; rfl
    rw [flagEq]; change (ReadReply.spilled true v m).currentFileTable? = _
    rw [inner]
    have middle : out.currentFileTable? = before.external.currentFileTable? := rfl
    have table := (Close.phase_table leave (show out.current = some tid from current)).trans (middle.trans (Close.phase_table enter first))
    exact table.trans (by change (ReadRequest.prepared c buffer).currentFileTable? = _; rw [e] <;> rfl)
  · obtain ⟨_,linkEq⟩ := spill.eq
    obtain ⟨_,flagEq⟩ := flag.eq
    rw [flagEq]
    have entered := congrArg KernelData.openFiles enter.eq_tasks
    have left := congrArg KernelData.openFiles leave.eq_tasks
    change (ReadReply.spilled true v m).openFiles = _
    unfold ReadReply.spilled; rw [linkEq]; change m.openFiles = _
    exact left.trans (entered.trans (by change (ReadRequest.prepared c buffer).openFiles = _; rw [e] <;> rfl))
  · intro p bits low away
    have separate : Apart a.caller.mem p (bits/8) stdin 4 := away (stdin,4) (by simp [writes])
    have toLink : Apart a.caller.mem p (bits/8) (c.rsp-64) 8 := away (c.rsp-64,8) (by simp [writes,c])
    have mark := flag.load low (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' stackView separate)
    have link := spill.load low (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [wordsp]; exact Apart.of_space' selected toLink)
    have read := Musl.memLoad_of_memory during bytes p bits
    exact mark.trans (link.trans (read.trans (scratch.load low (fun r hr => away r (List.mem_append_left _ hr)))))

end ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
