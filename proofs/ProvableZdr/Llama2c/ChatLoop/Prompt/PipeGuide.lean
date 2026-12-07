import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideRead
import ProvableZdr.Llama2c.ChatLoop.Prompt.StackWindow
import ProvableZdr.Llama2c.Musl.Stdio.FgetsPipeEntry

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Composition

/-- Native handoff from a guide to the fgets read loop. The same call
    supplies the frame layout for refill returns and the unread pipe suffix. -/
structure PipeGateway (l : Launch) (owns : KernelData → Ptr → Nat → Prop) (remaining : List UInt8)
    (site : Site) (s : KernelState) (v : Regs) (st : List (Frame KernelData)) (c : Call) (u : Regs) : Prop where
  args : ReadArgs site v s.external c
  stdio : PipeStdioInv l owns [] {s with external := c.mem}
  layout : Fgets.EntryLayout c
  entryWindow : PipeInputWindow l {s with external := c.mem} remaining
  path : StepsLe Img.image 25 (after site v s.external st)
    (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (readFrames site st))
  regs : Fgets.Registers c u
  dest : word u 12 = Fgets.dest c
  capacity : word u 15 = 511
  window : PipeInputWindow l {s with external := Fgets.pushed c} remaining

/-- Follow the guide's call and the six fgets pushes into the native read loop
    at all three chat sites, carrying the pipe-backed FILE through the call. -/
theorem enterReadLoop {l owns remaining} (site : Site) (s : KernelState) (v : Regs) (st : List (Frame KernelData))
    (stdio : PipeStdioInv l owns [] s) (input : PipeInputWindow l s remaining)
    (slot : Musl.Fmt.Region s.external (word v 4-8) 8) (userSlot : Musl.Fmt.Region s.external (word v 4+16) 8)
    (separate : StackApart s.external [] (readWrites site v))
    (buffer : ∀ i, (field s.external stdin 8 64).toNat+i < (field s.external stdin 16 64).toNat →
      ∀ w ∈ readWrites site v, Apart s.external (field s.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (physical : ∀ c, ReadArgs site v s.external c →
      AllInjective c.mem ∧ StackWords.Room 10 c ∧
      (∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin fileBytes) ∧
      (∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
        ∀ w ∈ StackWords.ranges c (Fgets.spills c),
          Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)) :
    ∃ c u, PipeGateway l owns remaining site s v st c u := by
  obtain ⟨c,call,args⟩ := toRead site v s st stdio slot userSlot
  have atCall : PipeStdioInv l owns [] {s with external := c.mem} :=
    args.mem ▸ Prompt.stackWindow stdio (readFrame site v s.external) separate buffer
  obtain ⟨inj,room,apart,spills⟩ := physical c args
  have file := atCall.staticIn
  have layout : Fgets.EntryLayout c :=
    ⟨args.stream,⟨file.readable,file.writable,fun x y _ _ => inj x y trivial trivial⟩,
      file,room,apart,by rw [args.size]; decide⟩
  have atRead : PipeInputWindow l {s with external := c.mem} remaining :=
    args.mem ▸ Prompt.inputAfterStack input stdio.staticIn (readFrame site v s.external) separate buffer
  obtain ⟨t,u,entered,path,regs,dst,capacity,atLoop⟩ :=
    Fgets.enterPipeWindow atRead (c := c) rfl layout (readFrames site st) spills
  cases Option.some.inj (entered.symm.trans (readEntry site c st))
  exact ⟨c,u,args,atCall,layout,atRead,call.trans path,regs,dst,capacity,atLoop⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
