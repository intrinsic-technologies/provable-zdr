import ProvableZdr.Llama2c.Musl.Stdio.ReadFileRoute
import ProvableZdr.Llama2c.Musl.Stdio.ReadPositive
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest StackWords

/-- Memory observable on both sides of the pending and resumed task phases.
The descriptor offset may change during the enclosed copy. -/
structure Across (c : Call) (buf : Ptr) (m : KernelData) : Prop where
  space : Memory.space m = Memory.space c.mem
  load : ∀ p n, p.toNat+n/8 ≤ Memory.userLimit →
    (∀ r ∈ kernelWrites c buf, Apart c.mem p (n/8) r.1 r.2) →
    memLoad m p n = memLoad (prepared c buf) p n

theorem Across.of_dataAfter {c buf k k₀ tid raw out m size pages} {f : ReadFileVector.File c k}
    (expired : TimersExpired (prepared c buf) k₀) (phase : PhaseChanged k₀ k tid) (cur : k.current=some tid)
    (data : Data f buf size pages raw out) (returned : PhaseChanged out m tid) : Across c buf m := by
  have mem := phase.memory (phase.current.symm.trans cur)
  have inc := And.intro (mem.1.trans expired.memory.1) (mem.2.trans expired.memory.2.1)
  have ret := returned.memory (data.current.trans cur)
  obtain ⟨mid,fr,sel,bytes⟩ := data.frame
  have before : Memory.space k = Memory.space c.mem := (congrArg (·.getD {}) inc.1).trans (frame c buf).space
  refine ⟨(congrArg (·.getD {}) (ret.1.trans sel)).trans (fr.space.trans before),?_⟩
  intro p n low away
  exact (Musl.memLoad_of_memory (ret.1.trans sel) (ret.2.trans bytes) p n).trans
    ((fr.load low (fun r hr => Apart.of_space' before (away r hr))).trans (Musl.memLoad_of_memory inc.1 inc.2 p n))

abbrev EpilogueSlot := Fin 9
theorem Across.of_data {c buf k tid raw out m size pages} {f : ReadFileVector.File c k}
    (phase : PhaseChanged (prepared c buf) k tid) (cur : k.current=some tid)
    (data : Data f buf size pages raw out) (returned : PhaseChanged out m tid) : Across c buf m :=
  Across.of_dataAfter (.refl _) phase cur data returned

structure Layout (c : Call) (buf : Ptr) : Prop where
  room : Room 8 c
  slots : ∀ i : EpilogueSlot, ∀ r ∈ kernelWrites c buf, Apart c.mem (slot c i) 8 r.1 r.2
  file : ∀ r ∈ kernelWrites c buf, Apart c.mem r.1 r.2 (word c.args 7) 232
  stackFile : ∀ i : EpilogueSlot, Apart c.mem (slot c i) 8 (word c.args 7) 232
  stackLast : ∀ i : EpilogueSlot, Apart c.mem (slot c i) 8 (ReadReply.lastByte c) 1
  lastFile : Apart c.mem (ReadReply.lastByte c) 1 (word c.args 7) 232
  source : Readable c.mem buf 1
  destination : Writable code c.mem (ReadReply.lastByte c) 1

theorem returnSlotIndex {c : Call} {i : Nat} (hi : i ∈ [0,8,16,24]) :
    ∃ j : EpilogueSlot, c.rsp-BitVec.ofNat 64 i = slot c j ∧ j.val ≤ 3 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl,by decide⟩
  · exact ⟨1,rfl,by decide⟩
  · exact ⟨2,rfl,by decide⟩
  · exact ⟨3,rfl,by decide⟩

theorem Across.read {c buf m p n} (a : Across c buf m) (h : Readable c.mem p n) : Readable m p n :=
  ⟨h.1,Accessible.of_space' a.space h.2⟩

theorem Across.write {c buf m p n} (a : Across c buf m) (h : Writable code c.mem p n) : Writable code m p n :=
  ⟨h.1,Accessible.of_space' a.space h.2.1,fun x hx => Apart.of_space' a.space (h.2.2 x hx)⟩

theorem Across.room {c buf m fd} (a : Across c buf m) (l : Layout c buf) (pre : Input c buf fd)
    (ret : c.Returnable) : ReadReply.FrameReady c m := by
  have old := preparedFrame pre ret.2
  have view := a.space.trans (frame c buf).space.symm
  have keep (i : EpilogueSlot) := a.load _ 64 (l.room.read i).1 (l.slots i)
  refine ⟨fun i hi => ⟨(old.read i hi).1,Accessible.of_space' view (old.read i hi).2⟩,
    fun i hi => Apart.of_space' view (old.apart i hi),(keep 3).trans old.rbx,(keep 2).trans old.rbp,(keep 1).trans old.r12,?_,old.low⟩
  exact (by simpa [slot] using keep 0 : memLoad m c.rsp 64 = memLoad (prepared c buf) c.rsp 64).trans old.target

theorem Across.field {c buf m fd} (a : Across c buf m) (l : Layout c buf) (pre : Input c buf fd)
    (off n : Nat) (bound : off+n/8 ≤ 232) (pos : 0 < n/8) :
    memLoad m (word c.args 7+BitVec.ofNat 64 off) n = Stdio.field c.mem (word c.args 7) off n := by
  have low := (pre.file.readAt off (n/8) bound pos).1
  refine (a.load _ _ low (fun r hr => (pre.file.apartFrame (l.file r hr) off _ bound pos).symm)).trans
    ((frame c buf).load low ?_)
  intro r hr
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hr
  exact (pre.file.apartFrame (pre.separate pair.1) off _ bound pos).symm

theorem spillSlot {c : Call} {v : Regs} (sp : word v 4 = c.rsp-56) :
    word v 4-8 = slot c (8 : EpilogueSlot) := by rw [sp]; unfold slot; dsimp; bv_omega

theorem lengthSlot {c : Call} {v : Regs} (sp : word v 4 = c.rsp-56) :
    word v 4+8 = slot c (6 : EpilogueSlot) := by rw [sp]; unfold slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
