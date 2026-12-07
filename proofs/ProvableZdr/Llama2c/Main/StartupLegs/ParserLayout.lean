import ProvableZdr.Llama2c.Main.StartupLegs.Banks
import ProvableZdr.Llama2c.Main.StartupLegs.Transport
import ProvableZdr.Llama2c.Main.Argv.Transformer
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Concrete
set_option maxRecDepth 16000

/-- Physical values at the parser's final block, read from its actual
    thread after any number of timer expiries. -/
structure ParsedRegisters (l : Launch) (s : KernelState) (d : Call) : Prop where
  stack : reg s .rsp = Argv.sp d
  steps : reg s .r12 = 512
  fs : word (argsOf (Machine.ThreadContext.capture s)) 53 = 0x418078
  df : (argsOf (Machine.ThreadContext.capture s))[22].get 1 = 0
  mx : Musl.Fmt.MxDefault ((argsOf (Machine.ThreadContext.capture s))[39].get 32)
  rip : (Machine.ThreadContext.capture s).RIP = Cut.parsed.pc
  layout : Cut.parsed.layout l s

theorem parsedLayout {l d raw ptr w m k x stack} (g : Argv.Geometry d raw ptr)
    (ready : Argv.Ready d) (parsed : Argv.At d 5 w m) (times : TimersExpired m k)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid ((Argv.head 5 w k).withStack stack))
    (fs : word d.args 53 = 0x418078) (df : d.args[22].get 1 = 0) :
    ParsedRegisters l x.machine d := by
  obtain ⟨rip,known⟩ := parsedRegisters ag run
  have bank (i : Fin Reg.count) (mem : i.val ∈ ([4,12,13,22,39,53] : List Nat)) :=
    congrArg (Value.get 64) (known i mem)
  have rsp : reg x.machine .rsp = Argv.sp d := by
    apply Eq.trans _ parsed.cursor.stack
    exact ((bank ⟨4,by decide⟩ (by decide)).trans (by simp only [argsOf_get]; rfl)).symm
  have steps : reg x.machine .r12 = 512 := by
    apply Eq.trans _ (show word w 12 = 512 from parsed.cursor.steps)
    exact ((bank ⟨12,by decide⟩ (by decide)).trans (by simp only [argsOf_get]; rfl)).symm
  have seed : reg x.machine .r13 = 1 := by
    apply Eq.trans _ (show word w 13 = 1 from parsed.cursor.seed)
    exact ((bank ⟨13,by decide⟩ (by decide)).trans (by simp only [argsOf_get]; rfl)).symm
  have fl : w[22] = d.args[22] :=
    Basic.Direction.steps Basic.Direction.frozen (b:=0) ProvableZdr.Llama2c.Main.lookup rfl parsed.path
  refine ⟨rsp,steps,(bank ⟨53,by decide⟩ (by decide)).symm.trans (parsed.fs.trans fs),?_,?_,rip,?_⟩
  · exact (congrArg (Value.get 1) (known ⟨22,by decide⟩ (by decide))).symm.trans ((congrArg (Value.get 1) fl).trans df)
  · rw [←known ⟨39,by decide⟩ (by decide),parsed.mx]
    exact ready.controls.mx
  · have store : k = x.machine.external := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).store
    rw [store] at times
    have limit := argvLimit g
    have eq := TimersExpired.memory times
    have space : Memory.space x.machine.external = Memory.space m := by unfold Memory.space; rw [eq.1]
    have lo := g.lower
    have upper := g.upper
    have bound := g.args.range
    have deep : Apart d.mem (Argv.sp d) 4 (Argv.sp d-8672) 8664 := by
      apply g.injective.apart
      · unfold Argv.sp; bv_omega
      · unfold Argv.sp; bv_omega
      · right; change (d.rsp-968-8672).toNat+8664 ≤ (d.rsp-968).toNat; bv_omega
    have fr := g.frame.ofSpace parsed.writes.frame.space
    have wordAt {p : BitVec 64} {v : BitVec 32} (read : Readable m p 4) (small : p.toNat+4 ≤ AddressSpace.userAddressLimit) (val : memLoad m p 32 = v) :
        Word x.machine p 4 v.toNat :=
      BuildTokenizerSampler.wordOfLoad ⟨read.1,Accessible.of_space space read.2⟩ (by decide) small
        ((memLoad_of_mem eq.1 eq.2.1 p 32).trans val)
    change reg x.machine .r13 = 1 ∧ (reg x.machine .r12).setWidth 32 = 512 ∧ _
    rw [rsp]
    exact ⟨seed,steps ▸ rfl,
      wordAt (by simpa only [show Argv.sp d-8+BitVec.ofNat 64 8 = Argv.sp d by bv_omega] using fr.readAt 8 4 (by decide) (by decide))
        (by unfold Argv.sp; bv_omega) (parsed.writes.top ready.entry deep),
      wordAt (by simpa only [show Argv.sp d-8+BitVec.ofNat 64 12 = Argv.sp d+4 by bv_omega] using fr.readAt 12 4 (by decide) (by decide))
        (by unfold Argv.sp; bv_omega) (parsed.writes.temperature ready.entry (by decide))⟩

end ProvableZdr.Llama2c.Composition.Startup
