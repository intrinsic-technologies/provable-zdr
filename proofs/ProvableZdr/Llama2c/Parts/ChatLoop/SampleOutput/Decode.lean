import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.PieceEntry
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.PieceWalk
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Eos
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.ScannerWalk
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.ScannerReplay

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Musl.Stdio
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Facts at the physical printf or fflush entry, including the token spilled
    at the subsequent site and the actual text chosen by the scanner. -/
structure AtFile (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection)
    (out : Regs) (op : Output.Operation) (v : Regs) (before : KernelData) (c : Call) (bs : List UInt8)
    (initial : KernelData) : Prop where
  args : Output.CallArgs t.site op v before c
  bank : Output.BeforeFlush t.site out v
  persistent : ChatPersistent l (atPrefix l ds) c.mem
  memory : ∃ ph ep user, Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
    c.mem t.J ph ep user (t.pos+1) ∧
    (op = .print → PrintEntry l (atPrefix l ds) t.J c (.piece (Decode.Filter.pointer t.site v) bs) ph) ∧
    (op = .flush → FileEntry .flush l (atPrefix l ds) t.J c ph)
  count : memLoad c.mem (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 = Assistant.length t.v
  sorted : memLoad c.mem (mainBase (atPrefix l ds) + 384) 64 = memLoad initial (mainBase (atPrefix l ds) + 384) 64
  budget : Loop.pipeSpent l c.mem + (if op = .print then bs.length else 0) ≤ prefixLimit (t.pos+1)

theorem decodeToFile {l ds H t out store phase epoch user}
    (cut : CutState l .chat ds H) (f : CounterFacts l ds H t out)
    (alive : ChatPersistent l (atPrefix l ds) store) (apart : Basic.Space.FilesApart store)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
      store t.J phase epoch user (t.pos+1))
    (count : memLoad store (Alloc.sp (chatActivationAt l ds H).caller + 92) 32 = Assistant.length t.v)
    (pieces : BytePiecesOk store (word (chatActivationAt l ds H).caller.args 6))
    (spent : Loop.pipeSpent l store ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh)
    (noPrompt : Output.pending out = false) (noEos : Output.eos t.site out = false) :
    ∃ op v before c bs n, n ≤ 14256 ∧ Walk n
      ((t.site.atPhase .finish Img.place_chat out store).withStack mainCaller)
      (Output.called t.site op c mainCaller) ∧ AtFile l ds H t out op v before c bs store := by
  let lc := (chatActivationAt l ds H).loop t.tokens
  let entry := atPrefix l ds
  have stack : word out 4 = Alloc.sp (chatCaller entry) := f.sampled.stack.trans f.selected.stack
  have direction : out[22].get 1 = 0 := f.sampled.df ▸ f.selected.df
  have input := scannerInputPipe (lc := lc) rfl alive mem.toPipeMemoryAt (chatTokObj_of_cut cut)
    stack direction f.sampled.token pieces
  have fit := mem.capacity
  rw [show memLoad store (Alloc.sp lc.caller + 92) 32 = Assistant.length t.v from count] at fit
  have i := f.selected.indexBound
  obtain ⟨sc,v,k,_,_,scan,piece,address,text,charge,sp,bank,df,choice,writes⟩ :=
    decodedInside input f.sampled.token (by rw [f.index]; omega) (by rw [f.length]; omega)
      noPrompt noEos [] (B := fun _ => 14200) (fun _ h => runsInside h scannerWithin)
  let bs := Decode.Scan.outputBytes sc.piece
  let op : Output.Operation := if Decode.Filter.emits bs then .print else .flush
  have hold : Output.BeforeFlush t.site out v := ⟨sp,bank,df,choice⟩
  have slot : lc.sortedSlot = mainBase entry + 384 := chatHeapActivation_loop_sortedSlot ..
  have move {m n W} (per : ChatPersistent l entry m)
      (held : Loop.ReservedPipeMemoryAt l lc m t.J phase epoch user (t.pos+1))
      (fr : KeptBytes m n W) (bounds : StackWrites entry W) :=
    afterStack (lc := lc) rfl rfl rfl rfl slot per held fr bounds
  obtain ⟨held,per,cost,cnt,sort⟩ := move alive mem writes (scanWrites alive stack)
  have sp' := sp.trans stack
  have room : Decode.Scan.Room v k := by
    have bot : Decode.Scan.bottom v = (mainBase entry + 968) - 4472 := by
      unfold Decode.Scan.bottom; rw [sp',chatCaller_sp_eq]; bv_omega
    unfold Decode.Scan.Room
    rw [bot]
    exact ⟨per.window.readAt (k := 4472) (n := 1224) (by decide) (by decide),
      per.window.writeAt (k := 4472) (n := 1224) (by decide) (by decide),fun x y _ _ => per.window.injective x y trivial trivial⟩
  obtain ⟨c,call,args⟩ := enterPieceCall t.site op room (held.stdio.references (0x416fd0,Musl.Stdio.stdout) (by decide))
  obtain ⟨pushed,pC,costC,cntC,sortC⟩ := move per held args.frame (callBounds t.site per sp')
  have act : Output.action (Output.pending out) (Output.eos t.site out) = .piece := by simp [Output.action,noPrompt,noEos]
  have budget := f.cost charge
  rw [act] at budget
  change prefixLimit t.pos + Output.guideBytes t.pos t.fresh + Decode.Scan.charge sc.piece ≤ _ at budget
  have bill : Loop.pipeSpent l c.mem + (if op = .print then bs.length else 0) ≤ prefixLimit (t.pos+1) := by
    rw [costC,cost]
    apply Nat.le_trans _ budget
    cases em : Decode.Filter.emits bs <;> simp [Decode.Scan.charge,op,bs] at em ⊢ <;> simp_all
  have cap := Llama2c.ChatLoop.total (Nat.succ_le_of_lt f.short) bill (Nat.zero_le 1)
  have fs := (fsKept hold.bank.2.2.2.2.2.2).trans ((fsKept f.sampled.controls).trans
    ((fsKept f.selected.controls).trans (chatFsBase_of_cut cut)))
  have df' := df.trans f.sampled.df
  have df0 : v[22].get 1 = 0 := df' ▸ f.selected.df
  have entryOps : (op = .print → PrintEntry l entry t.J c (.piece (Decode.Filter.pointer t.site v) bs) phase) ∧
      (op = .flush → FileEntry .flush l entry t.J c phase) := by
    constructor
    · intro eq
      exact pieceEntry (chatTokObj_of_cut cut) f.sampled.token alive per pC pushed.stdio pushed.input pushed.task
        sp' fs df0 piece address text (eq ▸ args) (by simpa [eq] using cap)
    · intro eq
      refine ⟨args.stdout eq,args.canReturn,?_,(fsKept args.saved.2.2.2.2.2.2).trans fs,args.df ▸ df0,
        pC,pushed.stdio,pushed.input,pushed.task,?_⟩
      · rw [args.rsp,sp',chatCaller_sp_eq]; bv_omega
      · simpa [eq,FileOp.fresh] using cap
  have roomAt : Basic.Space.FilesApart k := by
    obtain ⟨b,eq⟩ := writes.eq
    -- A stack write preserves the address-space/file table separation.
    rw [eq]
    exact apart
  obtain ⟨j,le,walk⟩ := call roomAt
  have label : op.phase = (if Decode.Filter.emits bs then Decode.Filter.Phase.print else .flush) := by
    unfold op; split <;> rfl
  have go : Walk j ((Decode.Filter.block t.site op.phase v k).withStack mainCaller)
      (Output.called t.site op c mainCaller) := walk
  rw [label] at go
  obtain ⟨i, bound, prefixSteps⟩ := scan
  have prefixWalk := walkFromFinish prefixSteps apart
  exact ⟨op,v,k,c,bs,i+j,by omega,prefixWalk.trans go,⟨args,hold,pC,⟨phase,epoch,user,pushed,entryOps⟩,
    cntC.trans (cnt.trans count),sortC.trans sort,bill⟩⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
