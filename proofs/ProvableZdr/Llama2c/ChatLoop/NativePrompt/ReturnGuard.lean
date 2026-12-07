import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Sites

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Musl.Stdio

/-- Looking up the saved continuation finds a body in the linked caller. -/
def CallerBlock (fn : Sym) (label : Nat) : Prop :=
  ((Img.image.func fn).bind (fun f => f.blocks label)).isSome = true

/-- The native CALL pushed the return word of a resumable lifted caller frame. -/
def ReturnGuard (c : Call) : Public.Frames → Prop
  | .call fn label guard :: _ => guard = some ⟨64, c.ret⟩ ∧ CallerBlock fn label
  | _ => False

namespace ReturnGuard

theorem call {c : Call} {pc : Ptr} {fn label st} (ret : c.ret = pc)
    (body : CallerBlock fn label) : ReturnGuard c (.call fn label (some ⟨64, pc⟩) :: st) :=
  ⟨by rw [ret], body⟩

theorem accepts {c fn label guard st} {o : Public.Out}
    (tie : ReturnGuard c (.call fn label guard :: st)) (abi : c.Returns o) :
    Frame.accepts guard o.tag = true := by
  rw [abi.1]
  exact Frame.accepts_self _ _ tie.1

theorem next {c st} {o : Public.Out} (tie : ReturnGuard c st) (abi : c.Returns o) :
    ∃ u, Thread.ret Img.image st o = .next u := by
  cases st with
  | nil => contradiction
  | cons head rest =>
    cases head with
    | restorer | signal => contradiction
    | call fn label guard =>
      have body := tie.2
      rw [Thread.ret_call_of_accepts (accepts tie abi)]
      unfold CallerBlock at body
      cases found : Img.image.func fn with
      | none => simp [found] at body
      | some f =>
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by simpa only [found, Option.bind_some] using body)
        exact ⟨_, by rw [Thread.enter_of_func found, hb]; rfl⟩

theorem pushed {c : Call} {m slot pc fn label st} (sp : c.rsp = slot)
    (mem : c.mem = memStore m slot (pc : Ptr)) (wr : Writable Img.code m slot 8) (body : CallerBlock fn label) :
    ReturnGuard c (.call fn label (some ⟨64, pc⟩) :: st) := by
  apply call (body := body)
  unfold Call.ret
  rw [sp, mem]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr

theorem guide {s v m c} (args : Guide.PrintArgs s v m c) (st : Public.Frames) :
    ReturnGuard c (Guide.frames s st) := call args.ret (by cases s <;> rfl)

theorem assistant {again v m c} (args : Assistant.Passed again v m c) (st : Public.Frames) :
    ReturnGuard c (Assistant.frames again st) := call args.ret (by cases again <;> rfl)

theorem output {s op v m c} (args : Llama2c.ChatLoop.Output.CallArgs s op v m c) (st : Public.Frames) :
    ReturnGuard c (Llama2c.ChatLoop.Output.frames s op st) := call args.ret (by cases s <;> cases op <;> rfl)

theorem newline {r v m c} (args : Llama2c.ChatLoop.Output.Newline.Args r v m c) (st : Public.Frames) :
    ReturnGuard c (Llama2c.ChatLoop.Output.Newline.frames r st) := call args.ret (by
      cases r with | eos s => cases s <;> rfl | trailing => rfl)

theorem literalWriter {v m B p f n l d} (child : Musl.Fmt.Print.LiteralChild v m B p f n l d)
    (wr : Writable Img.code m (B - 8) 8) (st : Public.Frames) :
    ReturnGuard d (Musl.Fmt.Print.literalFrame :: st) := call (child.returnPC wr) rfl

theorem payloadWriter {d : Call} {site : Musl.Fmt.Print.OutputSite} (ret : d.ret = site.pc) (st : Public.Frames) :
    ReturnGuard d (site.frame :: st) := call ret (by cases site <;> rfl)

theorem padWriter {c B d} (child : Musl.Fmt.Print.PadWriterChild c B d) (st : Public.Frames) :
    ReturnGuard d (Musl.Fmt.Print.padWriterFrame :: st) := call child.ret rfl

theorem flushWriter {c v m inner} (child : Fflush.WriterChild c v m inner)
    (wr : Writable Img.code m (Fflush.childSlot c) 8) (st : Public.Frames) :
    ReturnGuard inner (Fflush.writeFrames st) := call (child.guard wr) rfl

theorem overflowWriter {c v m inner} (child : Overflow.WriterChild c v m inner)
    (wr : Writable Img.code m (Overflow.childSlot c) 8) (st : Public.Frames) :
    ReturnGuard inner (Overflow.writeFrames st) := call (child.guard wr) rfl

theorem lineWriter {c n v m inner} (child : Fwritex.LineChild c n v m inner)
    (wr : Writable Img.code m (Fwritex.childSlot c) 8) (st : Public.Frames) :
    ReturnGuard inner (Fwritex.lineFrames st) := call (child.guard wr) rfl

theorem vfprintfWriter {c mid inner} (child : Vfprintf.FlushAt c mid inner)
    (wr : Writable Img.code mid.store (Vfprintf.coreSlot c) 8) (st : Public.Frames) :
    ReturnGuard inner (Vfprintf.writeFrames st) := pushed child.sp child.memory wr rfl

theorem probeWriter {c raw m inner} (child : StdoutWrite.Child c raw m inner)
    (wr : Writable Img.code m (c.rsp - 32) 8) (st : Public.Frames) :
    ReturnGuard inner (StdoutWrite.frames st) := by
  apply pushed (fn := "__stdout_write") (label := 6) (body := rfl) child.stack child.memory
  unfold StdoutWrite.lineMode
  split
  · exact wr
  · exact (KeptBytes.store ..).writable wr

/-- The direct fwritex writer is a tail jump and inherits the original return word. -/
theorem tailWriter {c inner m st} (child : Fwritex.TailChild c inner m)
    (frame : Fwritex.ExitFrame c m) (tie : ReturnGuard c st) : ReturnGuard inner st := by
  have ret : inner.ret = c.ret := by
    unfold Call.ret
    rw [child.memory, child.stack]
    simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using frame.saved 0 (by decide)
  cases st with
  | nil => exact tie
  | cons head rest => cases head <;> simp only [ReturnGuard, ret] at tie ⊢ <;> exact tie

end ReturnGuard
end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
