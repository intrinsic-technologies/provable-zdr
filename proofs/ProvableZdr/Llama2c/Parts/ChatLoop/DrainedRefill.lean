import ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill.Timers
import ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill.Walk
import ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill.Handoff

namespace ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Musl.Stdio Mallocng ScratchDepth.Interior
open Parts.Chat Parts.Chat.NativePrompt
set_option maxRecDepth 12000

private theorem mapEnd {l ds point mid dest p x} (seg : ChatSlice l ds point mid p x)
    (f : ∀ {q y}, mid q y → dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live,start,go⟩ := seg
  exact ⟨live,start,fun h => ⟨(go h).1,fun stop step eff => ((go h).2 stop step eff).imp_right f⟩⟩

private theorem nonzeroPath {a b n} (path : StepsN Img.image n a b) (h : a.label ≠ b.label) :
    ∃ j, n = j+1 := by
  cases path with
  | zero => exact (h rfl).elim
  | succ => exact ⟨_,rfl⟩

private abbrev outer (t : Turn) := Guide.readFrames t.site mainCaller
private abbrev readStack (t : Turn) := Uflow.frames (Musl.Stdio.Fgets.frames (outer t))

private theorem completePath {l ds t g m v rem a p x} {Q : ChatPred}
    (pure : PureTransport l ds) (facts : GatewayFacts l (atPrefix l ds) t g)
    (inside : ClosureCertificate.InFunction cert (outer t) (under a (outer t))) (different : a.label ≠ 29)
    (cur : Cursor l ds t.J t.visits p x) (run : Running x l.tid (under a (outer t)))
    (finish : Finish (Null l (atPrefix l ds) t.J g.c m v t.phase) (Byte l (atPrefix l ds) t.J g.c m v rem) a)
    (null : ∀ {q y o}, Null l (atPrefix l ds) t.J g.c m v t.phase o → o.store = y.machine.external →
      Cursor l ds t.J t.visits q y → Running y l.tid (Guide.LineCall.result t.site o.values o.store mainCaller) → Q q y)
    (byte : ∀ {q y o}, Byte l (atPrefix l ds) t.J g.c m v rem o → o.store = y.machine.external →
      Cursor l ds t.J t.visits q y → Running y l.tid (Musl.Stdio.Fgets.block 29 Img.Fn.fgets.b29 o.values o.store (outer t)) → Q q y) :
    Chunk .input l ds t.J t.visits Q p x := by
  have apart : Basic.Space.FilesApart a.cursor.store := (running_relation cur.agrees run).store ▸ cur.phys.kernel.filesApart
  cases finish with
  | failed path last got =>
    obtain ⟨steps,safe⟩ := returnCert path (guideStack t.site) inside cur.agrees run apart last
      (Guide.LineCall.resume facts.gateway.args got.abi mainCaller)
    apply mapEnd (Chunk.ofPure (pure cur run steps safe))
    rintro q y ⟨cursor,back,time⟩
    exact null (got.timed time) rfl cursor back
  | got path got =>
    obtain ⟨_,rfl⟩ := nonzeroPath path different
    have safe : PurePath l (under a (outer t)) _ := pathCert path (guideStack t.site) inside cur.agrees run apart
    apply mapEnd (Chunk.ofPure (pure cur run (path.append (outer t)) safe))
    rintro q y ⟨cursor,back,time⟩
    exact byte (got.timed time) rfl cursor back

private theorem siteUnder {m k w regs} {a b : Public.Frames}
    (h : (ReadRequest.atSite true w m a).blockStep Img.image =
      .kernel regs m (.block "__stdio_read" 9 10 a)) :
    (ReadRequest.atSite true w k b).blockStep Img.image =
      .kernel regs k (.block "__stdio_read" 9 10 b) := by
  simp only [ReadRequest.atSite,↓reduceIte] at h ⊢
  rw [Thread.blockStep_enter (ReadRequest.syscallSite true).func, Img.Fn.__stdio_read.b9_eval,
    Thread.transfer_call_sys] at h ⊢
  cases h; rfl

end ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete Llama2c.ChatLoop Mallocng Musl.Stdio ScratchDepth.Interior
open Parts.Chat Parts.Chat.NativePrompt DrainedRefill

set_option maxRecDepth 14000 in
/-- Follow one drained fgets block 28 visit to its byte or failed-read continuation. -/
theorem drainedRefill {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (scalar : Scalar l ds) :
    Refill l ds := by
  clear advance
  intro t g p x v m filled lost rem
  dsimp only
  intro gate mark run fit split empty stdio task frame regs flag pos left drained window sent kept space fs spent
  have mem : m = x.machine.external := (running_relation mark.agrees run).store
  subst m
  have paths := route gate.geom gate.gateway fit split empty mark.persistent stdio task frame regs pos left drained window sent
  let a := Musl.Stdio.Fgets.block 28 Img.Fn.fgets.b28 v x.machine.external []
  have inside : ClosureCertificate.InFunction cert (outer t) (DrainedRefill.under a (outer t)) := ⟨by change cert.Member "fgets"; decide,.root⟩
  let Q : ChatPred := fun q y => ReadBackOf l ds t g q y ∨
      ∃ (o : Uflow.Out) (byte : UInt8), rem[0]? = some byte ∧ word o.values 0 = byte.toBitVec.setWidth 64 ∧
        o.values[22] = v[22] ∧ Musl.Stdio.Fgets.ExitFrame g.c o.store ∧ Musl.Stdio.Fgets.Registers g.c o.values ∧
        word o.values 12 = word v 12 ∧ word o.values 15 = word v 15 ∧
        PipeInputWindow l {l.initial with external := o.store} (rem.drop 1) ∧
        PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := o.store} ∧ CallsTaskEntry o.store l.tid ∧
        Prompt.Sentinel o.store (Musl.Stdio.Fgets.dest g.c) ∧ FgetsBytesKept (atPrefix l ds) (g.c.rsp - 48) (Musl.Stdio.Fgets.dest g.c) x.machine.external o.store ∧
        (∀ i < filled, memLoad o.store (Musl.Stdio.Fgets.dest g.c + BitVec.ofNat 64 i) 8 =
          memLoad x.machine.external (Musl.Stdio.Fgets.dest g.c + BitVec.ofNat 64 i) 8) ∧
        o.store.currentSpace? = x.machine.external.currentSpace? ∧ o.store.fileSystem = x.machine.external.fileSystem ∧
        Loop.pipeSpent l o.store = Loop.pipeSpent l x.machine.external ∧ Mark l ds t.J t.visits q y ∧
        Running y l.tid (Musl.Stdio.Fgets.block 29 Img.Fn.fgets.b29 o.values o.store (outer t))
  change Chunk .input l ds t.J t.visits Q p x
  have finish {b q y} (ctx : ClosureCertificate.InFunction cert (outer t) (DrainedRefill.under b (outer t))) (diff : b.label ≠ 29)
      (cur : Cursor l ds t.J t.visits q y) (r : Running y l.tid (DrainedRefill.under b (outer t)))
      (fin : Finish (Null l (atPrefix l ds) t.J g.c x.machine.external v t.phase)
        (Byte l (atPrefix l ds) t.J g.c x.machine.external v rem) b) : Chunk .input l ds t.J t.visits Q q y := by
    apply completePath pure gate ctx diff cur r fin
    · intro q y o h eq cursor back
      obtain ⟨n,res⟩ := h.result
      exact Or.inl ⟨o,.readFailed n,gate,h.abi,h.flag.trans flag,res,h.mem.sentinel,kept.trans h.mem.kept,
        h.mem.space.trans space,h.mem.fs.trans fs,h.mem.stdio,h.mem.task,h.mem.spent.trans spent,
        (eq ▸ h.mem).mark mark cursor gate.geom,back⟩
    · intro q y o h eq cursor back
      obtain ⟨bv,head,value⟩ := h.value
      exact Or.inr ⟨o,bv,head,value,h.flag,h.frame,h.regs,h.pos,h.left,h.window,h.mem.stdio,h.mem.task,
        h.mem.sentinel,h.mem.kept,fun i hi => h.bytes.load8 (by omega),h.mem.space,h.mem.fs,h.mem.spent,
        (eq ▸ h.mem).mark mark cursor gate.geom,back⟩
  cases paths with
  | pure fin => exact finish inside (by decide : 28 ≠ 29) mark.cursor run fin
  | @read reader w raw n env pre path step req tail =>
    obtain ⟨j,rfl⟩ := nonzeroPath path (by decide : 28 ≠ 9)
    have safe : PurePath l (DrainedRefill.under a (outer t)) (j+1) := pathCert path (guideStack t.site) inside mark.agrees run mark.phys.kernel.filesApart
    apply bind (Chunk.ofPure (pure mark.cursor run (path.append (outer t)) safe))
    rintro q y ⟨cursor,arrived,time⟩
    have callers : Callers cert.Member (outer t) (readStack t) := .call (by decide) (.call (by decide) .root)
    have chat := callersChat (guideStack t.site) callers
    obtain ⟨rebased,h⟩ := ScalarRefill.rebase env pre time
    have arrived' : Running y l.tid (ReadRequest.atSite true w (ReadRequest.prepared rebased 0x4177e8) (readStack t)) := by
      rw [h.prepared]; exact arrived
    apply bind (scalar cursor chat h.env h.input arrived' (siteUnder step) (h.request req)).chunk
    rintro q z ⟨_,_,u,_,_,_,_,_,_,out,returning,cur⟩
    exact finish (b := (ReadReply.fromKernel true u z.machine.external).withStack (Uflow.frames (Musl.Stdio.Fgets.frames [])))
      ⟨(by decide : cert.Member "__stdio_read"),callers⟩ (by decide : 10 ≠ 29) cur returning (tail (h.post out))

end ProvableZdr.Llama2c.Parts.ChatLoop
