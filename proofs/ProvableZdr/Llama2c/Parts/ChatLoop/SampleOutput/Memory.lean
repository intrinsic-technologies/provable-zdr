import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Handoff

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
open Musl.Stdio Llama2c.Calls Llama2c.ChatLoop.Output

set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

private theorem memLoad_from_above_ps {m m' : KernelData} {lo : Nat}
    (hAbove : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    {a : Ptr} {bits : Nat} (hFit : a.toNat + bits / 8 ≤ Memory.userLimit) (hLo : lo ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hFit hi
  exact hAbove _ (by rw [addr]; omega) (by rw [addr]; omega)

theorem spentHigh {l m k W}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hLoad {p : Ptr} {off : Nat} (hp : p.toNat + off + 8 ≤ 0x419000) (hA : (p + BitVec.ofNat 64 off).toNat = p.toNat + off) :
      field k p off 64 = field m p off 64 := by
    have hULim : 0x419000 ≤ Memory.userLimit := by decide
    apply fr.load (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega)
    intro w hw
    have hHw := hHigh w hw
    exact inj.apart (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega) hHw.2
      (.inl (by dsimp only; omega))
  have o40 : field k stdout 40 64 = field m stdout 40 64 := hLoad (by decide) (by decide)
  have o56 : field k stdout 56 64 = field m stdout 56 64 := hLoad (by decide) (by decide)
  have e40 : field k stderr 40 64 = field m stderr 40 64 := hLoad (by decide) (by decide)
  have e56 : field k stderr 56 64 = field m stderr 56 64 := hLoad (by decide) (by decide)
  change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
    Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  have hPipes : k.pipes = m.pipes := by rw [eq]
  simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, Musl.Stdio.pending, o40, o56, e40, e56]

theorem afterOutput {l ds H tokens m k J phase epoch user pos}
    (p : ChatPersistent l (atPrefix l ds) m) (alive : ChatPersistent l (atPrefix l ds) k)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) m J phase epoch user pos)
    (stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := k})
    (input : ChatInputAt l {l.initial with external := k} phase)
    (task : CallsTaskEntry k l.tid)
    (space : k.currentSpace? = m.currentSpace?) (fs : k.fileSystem = m.fileSystem)
    (frame : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m k) :
    (∃ ep, Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) k J phase ep user pos) ∧
    memLoad k (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 =
      memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 ∧
    memLoad k (mainBase (atPrefix l ds) + 384) 64 = memLoad m (mainBase (atPrefix l ds) + 384) 64 ∧
    memLoad k (Alloc.sp (chatCaller (atPrefix l ds)) + 64) 32 =
      memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 64) 32 := by
  obtain ⟨ep,timers⟩ := alive.timers
  have moved := pipeMemory_afterStdout (lc := (chatActivationAt l ds H).loop tokens) rfl rfl rfl rfl p alive mem.toPipeMemoryAt stdio input timers task space fs frame
  have visit : ChatVisitHeap l (atPrefix l ds) m J := mem.facts
  obtain ⟨visit',sorted⟩ := visit.afterStdout p space fs frame
  have slot : ((chatActivationAt l ds H).loop tokens).sortedSlot = mainBase (atPrefix l ds) + 384 :=
    chatHeapActivation_loop_sortedSlot ..
  have reserve := mem.reserve.transport (p.sameProcess alive) (slot ▸ sorted)
  obtain ⟨main,sp,low,base,fit⟩ := p.frameNat
  have above := frame.above p (by omega)
  have load (off : Nat) (h : off ≤ 92) :
      memLoad k (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) 32 =
      memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) 32 := by
    have add := toNat_add_ofNat (a := Alloc.sp (chatCaller (atPrefix l ds))) (n := 96)
      (by omega) (by omega : off < 96)
    apply memLoad_from_above_ps above <;> rw [add] <;> omega
  exact ⟨⟨ep,moved,visit',reserve⟩,load 92 (by decide),sorted,load 64 (by decide)⟩

theorem widenFrame {l entry m k} (p : ChatPersistent l entry m)
    (frame : StdoutBytesKept entry (Alloc.sp (chatCaller entry)-8) m k) :
    StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m k := by
  obtain ⟨_,sp,low,_,_⟩ := p.frameNat
  have eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - 3360 := by
    rw [chatCaller_sp_eq]; bv_omega
  have sub := p.window.at_ (k := 3360) (by decide)
  apply frame.mono
  rw [eq]
  change ((mainBase entry + 968) - BitVec.ofNat 64 3360).toNat ≤ _
  rw [sub,sp]
  omega

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
