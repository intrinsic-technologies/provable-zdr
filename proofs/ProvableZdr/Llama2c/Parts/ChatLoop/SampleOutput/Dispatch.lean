import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Finish

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

/-- Prefix annotation for the decode and sscanf path up to the first FILE
    call. The endpoint and its printed bytes have already been computed
    by decodeToFile. Only the instruction-source annotations are required. -/
def ScannerPath (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t out m p x phase epoch user}, CounterFacts l ds H t out →
    Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens) m t.J phase epoch user (t.pos+1) →
    memLoad m (Alloc.sp (chatActivationAt l ds H).caller + 92) 32 = Assistant.length t.v →
    BytePiecesOk m (word (chatActivationAt l ds H).caller.args 6) →
    Loop.pipeSpent l m ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh →
    Mark l ds t.J t.visits p x →
    Running x l.tid ((t.site.atPhase .finish Img.place_chat out m).withStack mainCaller) →
    Output.pending out = false → Output.eos t.site out = false →
    ∃ op w k c bs n, AtFile l ds H t out op w k c bs m ∧
    StepsN Img.image n ((t.site.atPhase .finish Img.place_chat out m).withStack mainCaller)
      (Output.called t.site op c mainCaller) ∧
    PurePath l ((t.site.atPhase .finish Img.place_chat out m).withStack mainCaller) n

theorem sampleOutputOfScannerPath {l ds H} (cut : CutState l .chat ds H)
    (transport : PureTransport l ds) (printf : Printf l ds) (newline : FileCall .newline l ds)
    (flush : FileCall .flush l ds) (scanner : ScannerPath l ds H) : PositionOutput l ds H := by
  intro t p x sample
  obtain ⟨out,m,phase,epoch,user,short,visits,selected,regs,held,count,pieces,spent,run,mark⟩ := sample
  have f : CounterFacts l ds H t out := ⟨short,visits,selected,regs⟩
  cases eos : Output.eos t.site out with
  | true => exact eosOutput cut transport newline f held count spent run mark eos
  | false =>
    cases pending : Output.pending out with
    | true => exact skipOutput transport f held count spent run mark pending eos
    | false =>
      have same : m = x.machine.external := (running_relation mark.agrees run).store
      obtain ⟨op,w,k,c,bs,n,file,steps,ann⟩ := scanner f held count pieces spent mark run pending eos
      cases n with
      | zero =>
        have fn {a b} (s : StepsN Img.image 0 a b) : a.fn = b.fn := by cases s; rfl
        have neq : "chat" ≠ op.fn := by cases op <;> decide
        exact (neq (fn steps)).elim
      | succ n =>
        apply bind (Chunk.ofPure (k := .output) (transport mark.cursor run steps ann))
        rintro q y ⟨cur,active,expired⟩
        exact decodedFinish cut f transport printf flush file cur expired active (same ▸ mark.sorted)

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
