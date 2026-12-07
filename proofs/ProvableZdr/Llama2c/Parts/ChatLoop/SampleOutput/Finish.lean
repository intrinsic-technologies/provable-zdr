import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.FileReturn
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Skip

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Musl.Stdio
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem flushFinish {l ds H t out p x} (f : CounterFacts l ds H t out)
    (transport : PureTransport l ds) (back : FileBack l ds H t out .flush p x) :
    Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x := by
  obtain ⟨o,w,ph,ep,user,held,count,spent,bank,path,run,mark⟩ := back
  have same : o.store = x.machine.external := (running_relation mark.agrees run).store
  have pers := same ▸ mark.persistent
  have apart : Basic.Space.FilesApart o.store := same ▸ mark.phys.kernel.filesApart
  obtain ⟨n,_,walk⟩ := path apart
  cases n with
  | zero =>
    have label {a b} (h : Walk 0 a b) : a.label = b.label := by cases h; rfl
    have neq : Output.returnLabel t.site .flush ≠ Output.nextLabel t.site := by cases t.site <;> decide
    exact (neq (label walk)).elim
  | succ n =>
    apply Chunk.ofPure
    apply mapChunk (transport mark.cursor run walk.steps (walk.purePath apart))
    rintro q y ⟨cur,active,time⟩
    have mem := heldTimes pers held time
    apply f.limit (Loop.afterFlush bank f.sampled.token) mem ((loadTimes time _ _).trans count)
    · exact (spentTimes time l) ▸ spent
    · exact active
    · apply cur.mark (pers.afterTimers time) mem.heap
      rw [loadTimes time,same]
      exact mark.sorted

private theorem flushAfterPrint {l ds H t out p x} (cut : CutState l .chat ds H)
    (f : CounterFacts l ds H t out) (transport : PureTransport l ds)
    (printf : Printf l ds) (flush : FileCall .flush l ds)
    (back : FileBack l ds H t out .print p x) :
    Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x := by
  obtain ⟨o,w,ph,ep,user,held,count,spent,bank,path,run,mark⟩ := back
  let lc := (chatActivationAt l ds H).loop t.tokens
  let entry := atPrefix l ds
  have same : o.store = x.machine.external := (running_relation mark.agrees run).store
  have pers : ChatPersistent l entry o.store := same ▸ mark.persistent
  have apart : Basic.Space.FilesApart o.store := same ▸ mark.phys.kernel.filesApart
  have before : Output.BeforeFlush t.site out w := bank
  have sp : word w 4 = Alloc.sp (chatCaller entry) := before.stack.trans (f.sampled.stack.trans f.selected.stack)
  have room : Decode.Scan.Room w o.store := by
    have bot : Decode.Scan.bottom w = (mainBase entry + 968) - 4472 := by
      unfold Decode.Scan.bottom; rw [sp,chatCaller_sp_eq]; bv_omega
    unfold Decode.Scan.Room
    rw [bot]
    exact ⟨pers.window.readAt (k := 4472) (n := 1224) (by decide) (by decide),
      pers.window.writeAt (k := 4472) (n := 1224) (by decide) (by decide),fun a b _ _ => pers.window.injective a b trivial trivial⟩
  obtain ⟨c,next,args⟩ := enterPieceCall t.site .flush room (held.stdio.references (0x416fd0,Musl.Stdio.stdout) (by decide))
  obtain ⟨n,_,walk⟩ := path.trans next apart
  have slot : lc.sortedSlot = mainBase entry + 384 := chatHeapActivation_loop_sortedSlot ..
  obtain ⟨held',alive,cost,cnt,sorted⟩ := afterStack (lc := lc) rfl rfl rfl rfl slot pers held args.frame (callBounds t.site pers sp)
  have fs := (fsKept before.bank.2.2.2.2.2.2).trans ((fsKept f.sampled.controls).trans
    ((fsKept f.selected.controls).trans (chatFsBase_of_cut cut)))
  have cap := Llama2c.ChatLoop.total (Nat.succ_le_of_lt f.short) spent (Nat.zero_le 1)
  have file : FileEntry .flush l entry t.J c ph :=
    ⟨args.stdout rfl,args.canReturn,by rw [args.rsp,sp,chatCaller_sp_eq]; bv_omega,
      (fsKept args.saved.2.2.2.2.2.2).trans fs,args.df ▸ before.df ▸ f.sampled.df ▸ f.selected.df,
      alive,held'.stdio,held'.input,held'.task,by rw [cost]; exact cap⟩
  have atFile : AtFile l ds H t out .flush w o.store c [] o.store :=
    ⟨args,before,alive,⟨ph,ep,user,held',⟨(fun h => nomatch h),fun _ => file⟩⟩,cnt.trans count,
      sorted,by simpa [cost] using spent⟩
  cases n with
  | zero =>
    have fn {a b} (h : Walk 0 a b) : a.fn = b.fn := by cases h; rfl
    exact (by decide : "chat" ≠ "fflush") (fn walk) |>.elim
  | succ n =>
    apply bind (Chunk.ofPure (k := .output) (transport mark.cursor run walk.steps (walk.purePath apart)))
    rintro q y ⟨cur,active,time⟩
    apply bind (atFile.run f printf flush cur time active (same ▸ mark.sorted))
    exact fun h => flushFinish f transport h

/-- Every decoded FILE entry with a certified prefix reaches the limit test.
    The print branch executes the subsequent mandatory fflush before handoff. -/
theorem decodedFinish {l ds H t out p x op v m c bs initial}
    (cut : CutState l .chat ds H) (f : CounterFacts l ds H t out)
    (transport : PureTransport l ds) (printf : Printf l ds) (flush : FileCall .flush l ds)
    (a : AtFile l ds H t out op v m c bs initial) (cur : Cursor l ds t.J t.visits p x)
    (elapsed : TimersExpired c.mem x.machine.external)
    (run : Running x l.tid (Output.called t.site op ⟨c.args,x.machine.external⟩ mainCaller))
    (sorted : t.visits = 0 ↔ memLoad initial (mainBase (atPrefix l ds) + 384) 64 = 0) :
    Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x := by
  apply bind (a.run f printf flush cur elapsed run sorted)
  intro q y back
  cases op with
  | print => exact flushAfterPrint cut f transport printf flush back
  | flush => exact flushFinish f transport back

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
