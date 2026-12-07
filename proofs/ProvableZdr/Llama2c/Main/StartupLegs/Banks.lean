import ProvableZdr.Llama2c.Main.Argv.Geometry
import ProvableZdr.Llama2c.Main.StartupLegs.ParserPath
import ProvableZdr.Llama2c.Main.Startup.StatusKernel
import ProvableZdr.Llama2c.Game.Cuts

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main

theorem argvLimit {d raw ptr} (g : Argv.Geometry d raw ptr) :
    raw.toNat+8 ≤ AddressSpace.userAddressLimit :=
  Nat.le_trans (Nat.add_le_add_right (g.args.strings 1).1 8) (g.args.pathLimit 1)

/-- Read the main prologue's source registers on the thread that libc entered. -/
theorem mainRegisters {x : State Img.image} {tid t} {d : Call}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (entry : Thread.enterFn Img.image "main" d.args d.mem t.stack = some t) :
    ∀ (i : Fin Reg.count), i.val ∈ ([3,4,5,7,12,13,14,15] : List Nat) →
      d.args[i.val] = (argsOf (Machine.ThreadContext.capture x.machine))[i.val] := by
  have rel := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).boundary
  generalize stackEq : t.stack = stack at entry
  rw [Thread.enterFn_of_func ProvableZdr.Llama2c.Main.lookup] at entry
  cases entry
  intro i member
  have live : ∀ j ∈ ([3,4,5,7,12,13,14,15] : List Nat), (j,j) ∈ entryMap (Img.Fn.main.live 0) := by
    decide +kernel
  have known := rel.at_knows i i (live _ member)
  have eq := known.2
  change d.args[i.val] = _ at eq
  simpa only [argsOf_get,Reg.ofContext_capture] using eq

/-- The parser's final block exposes the physical RIP, preserved control
    words and both integer options at its actual stack depth. -/
theorem parsedRegisters {x : State Img.image} {tid w m stack}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid ((Argv.head 5 w m).withStack stack)) :
    (Machine.ThreadContext.capture x.machine).RIP = Cut.parsed.pc ∧
    ∀ (i : Fin Reg.count), i.val ∈ ([4,12,13,22,39,53] : List Nat) →
      w[i.val] = (argsOf (Machine.ThreadContext.capture x.machine))[i.val] := by
  have rel := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).boundary
  obtain ⟨e,found,rip⟩ := rel.rip
  have main : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  change Img.image.entry "main" = some e at found
  cases Option.some.inj (found.symm.trans main)
  refine ⟨rip,?_⟩
  intro i member
  have live : ∀ j ∈ ([4,12,13,22,39,53] : List Nat), (j,j) ∈ entryMap (Img.Fn.main.live 12) := by
    decide +kernel
  have known := rel.at_knows i i (live _ member)
  have eq := known.2
  change w[i.val] = _ at eq
  simpa only [argsOf_get,Reg.ofContext_capture] using eq

end ProvableZdr.Llama2c.Composition.Startup
