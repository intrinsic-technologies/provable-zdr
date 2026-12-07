import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFopenReturn
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReaderReturn
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMagicEntry
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointThroughTell

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng ScratchDepth Img.Fn.read_checkpoint

structure OpenResult (tid : Tid) (a : Fopen.Context) (inner : Call) (mid : Fdopen.Out) (J : HeapState)
    (e : Fopen.Event) (allocLog : List Fopen.Event) (nominal o : Fdopen.Out) (replies : List Fopen.Event) : Prop where
  log : FileReturnLog tid a.token e allocLog o replies
  initialized : Fdopen.InitializedAt (a.wrap inner) mid nominal J
  same : word o.values 0 = word nominal.values 0
  times : word o.values 0 ≠ 0 → TimersExpired nominal.store o.store
  post : (Fopen.timerSpec tid).post a o replies

/-- The magic fread's actual register shuffle and stack store. -/
def First (o : Fdopen.Out) (c : Call) : Prop :=
  ∃ w, RegistersKeptBut [19] o.values w ∧ Fread1Args w c.args ∧ c.mem = memStore o.store (slot w) (0x401faf : Ptr)

/-- Resources before the push. The actual magic item and its FILE ownership
    come from these resources and the FILE allocation's native post. -/
structure OpenFrame (E : HeapEnv) (o : Fdopen.Out) (above : Nat) (initial : KernelState)
    (id : FileId) (pages : ReadFileVector.Pages) (body : List UInt8) : Prop
    extends MagicFrame E o above initial id pages body where
  configLow : (slot o.values).toNat + 8 ≤ (word o.values 12).toNat
  configHigh : (word o.values 12).toNat + 28 ≤ (slot o.values).toNat + above
  configWrite : Writable code o.store (word o.values 12) 28
  gs : Writable code o.store 0x417324 4

theorem OpenFrame.config {E o above initial id pages body c} (frame : OpenFrame E o above initial id pages body)
    (first : First o c) : ConfigRoom c (word c.args 12) above ∧ Writable code c.mem 0x417324 4 := by
  obtain ⟨w,test,move,mem⟩ := first
  have sp : c.rsp = slot o.values := move.2.2.2.2.2.1.trans (congrArg (fun r => r-8) (congrArg (Value.get 64) (test.get 4 (by decide) (by decide))))
  have rx : word c.args 12 = word o.values 12 := congrArg (Value.get 64)
    ((move.2.2.2.2.2.2.get 12 (by decide) (by decide)).trans (test.get 12 (by decide) (by decide)))
  have fr : KeptBytes o.store c.mem [(slot w,8)] := mem ▸ KeptBytes.store ..
  exact ⟨⟨sp ▸ rx ▸ frame.configLow,sp ▸ rx ▸ frame.configHigh,rx ▸ fr.writable frame.configWrite⟩,fr.writable frame.gs⟩

section
variable {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
variable (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData))
variable {a : Fopen.Context} {regs m e inner v mid J rs} {initial : KernelState} {id tok : FileId} {pages : ReadFileVector.Pages} {body : List UInt8} {above : Nat}
variable (files : Spec.Llama2c.Files initial tid body id tok) (bodyLength : body.length = Spec.Llama2c.bodyLen)
variable (header : a.token = false) (callerPC : a.caller.ret = 0x401f8c)
variable (h : Fopen.TimerReady a) (saved : Fopen.Saved a.caller regs)
  (mem : Fopen.ReplyMemory a.caller m) (opened : Fopen.TimerReply a tid e (Fopen.fd a.token) m)
  (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
  (ready : Fdopen.TimerReady (a.wrap inner)) (outer : Fopen.OuterWords a.caller (a.wrap inner))
  (live : OpenEntry.Live inner true v) (df : v[22] = inner.args[22])
  (hp : HeapPost ((a.wrap inner).heap v) mid J 720)
  (trace : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule tid) rs)
  (bytes : BytesKept (OpenEntry.callMem inner true) mid.store (a.wrap inner).H.allocs)
  (ans : (word mid.values 0 = 0 ∧ J.allocs = (a.wrap inner).H.allocs) ∨
      NewAlloc (a.wrap inner).E mid.store (a.wrap inner).H J (word mid.values 0) 1264)
variable {Q : List α → Thread KernelData → Prop} {b : Nat}

abbrev toTellCost (b : Nat) := 263+16+((64+64+(144*4+100)+(headerThroughTellCost b+1))+1)

include files bodyLength header callerPC h saved mem opened child ready outer live df hp trace bytes ans in
set_option maxRecDepth 8192 in
/-- From the FILE malloc's physical pop, finish fopen, read all five header
    items, seek and tell. Every continuation receives its own native log. -/
theorem throughTellNonzero
    (task : CallsTaskEntry mid.store tid)
    (resources : ∀ n o r, OpenResult tid a inner mid J e rs n o r → word o.values 0 ≠ 0 →
      OpenFrame a.E o above initial id pages body)
    (nullCase : ∀ n o r w, OpenResult tid a inner mid J e rs n o r → word o.values 0 = 0 →
      RegistersKeptBut [19] o.values w → CallsSegment L tid obs Q b (base ++ callsObserved obs r)
        (block 25 (b25 place_read_checkpoint) w o.store stack))
    (short : ∀ n o r c prior d pos out log w, OpenResult tid a inner mid J e rs n o r → word o.values 0 ≠ 0 → First o c →
      HeaderReads obs c (base ++ callsObserved obs r) above initial id pages body pos d prior →
      TimerItem d above initial id pages body pos → Fread.Timer.regularSpec.post d out log → CallsTaskEntry out.store tid →
      RegistersKeptBut [19] out.values w → word out.values 0 ≠ 1 →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 24 (b24 place_read_checkpoint) w out.store stack))
    (next : ∀ n o r c (a' : Ftell.Activation) out log prior, OpenResult tid a inner mid J e rs n o r → word o.values 0 ≠ 0 → First o c →
      AfterHeaderTell obs c (base ++ callsObserved obs r) above initial id pages body a' prior →
      Ftell.Public.Timer.Ready a' → a'.desc.file.file = id → a'.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes body).length →
      a'.desc.size = (Spec.Llama2c.ckptBytes body).length → field a'.caller.mem (Ftell.fp a'.caller) 16 64 = 0 →
      Ftell.Public.Timer.spec.post a' out log → CallsTaskEntry out.store tid →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 16 (b16 place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L tid obs Q (toTellCost b) ((base ++ obs e.1 e.2) ++ callsObserved obs rs)
      (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store (Fopen.childFrame :: frames 1 0x401f8c stack)) := by
  have finish := checkpointFopenReturnExact (L:=L) obs base (frames 1 0x401f8c stack) h saved mem opened child ready outer live df hp trace bytes ans
  apply (Calls.taskAtEnd finish task).thenNext
  rintro _ u ⟨⟨n,o,r,init,same,times,returned,post,log,rfl⟩,atReturn⟩
  have popped := returned
  obtain ⟨_,_,_,_,evaluated⟩ := popped
  have store := body_eval_store image.code u.cursor.body u.cursor.scope u.cursor.store o.store
    (congrArg transferStore evaluated)
  have task' : CallsTaskEntry o.store tid := by rw [store]; exact atReturn.of_tasks rfl rfl
  have result : OpenResult tid a inner mid J e rs n o r := ⟨log,init,same,times,post⟩
  have firstItem {w args} (nz : word o.values 0 ≠ 0) (test : RegistersKeptBut [19] o.values w) (move : Fread1Args w args) :
      let c := firstCall w args o.store
      LocalWord 20 c ∧ TimerItem c above initial id pages body 0 := by
    obtain ⟨stream,_,alloc⟩ := checkpointOpenedAllocation hp init same nz (times nz)
    have kind : (a.wrap inner).kind = .checkpoint := by simp [Fopen.Context.kind,header]
    rw [kind] at stream
    exact (resources n o r result nz).toMagicFrame.firstItem files bodyLength stream alloc post.2.1 test move
  apply checkpointReaderAfterFopen obs _ stack returned post callerPC task'
  · intro z w k
    exact (nullCase n o r w result z k).mono (by unfold headerThroughTellCost headerItemCost seekTellCost; omega)
  · intro nz; change Writable code o.store (slot o.values) 8
    exact (resources n o r result nz).locals.sub (b:=slot o.values) (Nat.le_refl _) (by omega)
  · intro nz w args test move; exact (firstItem nz test move).2.ready
  intro nz w args out log test move read current
  let c := firstCall w args o.store
  have atFirst : First o c := ⟨w,test,move,rfl⟩
  obtain ⟨loc,it⟩ := firstItem nz test move
  obtain ⟨cfg,gs⟩ := (resources n o r result nz).config atFirst
  apply it.headerThroughTell obs _ stack files loc cfg gs read current
  · intro prior d pos out' log' w'; exact short n o r c prior d pos out' log' w' result nz atFirst
  · intro a' out' log' prior; exact next n o r c a' out' log' prior result nz atFirst


include files bodyLength header callerPC h saved mem opened child ready outer live df hp trace bytes ans in
set_option maxRecDepth 8192 in
theorem throughTell
    (task : CallsTaskEntry mid.store tid)
    (resources : ∀ n o r, OpenResult tid a inner mid J e rs n o r → word o.values 0 ≠ 0 →
      OpenFrame a.E o above initial id pages body)
    (nullCase : ∀ n o r w, OpenResult tid a inner mid J e rs n o r → word o.values 0 = 0 →
      RegistersKeptBut [19] o.values w → CallsSegment L tid obs Q b (base ++ callsObserved obs r)
        (block 25 (b25 place_read_checkpoint) w o.store stack))
    (short : ∀ n o r c prior d pos out log w, OpenResult tid a inner mid J e rs n o r → First o c →
      HeaderReads obs c (base ++ callsObserved obs r) above initial id pages body pos d prior →
      TimerItem d above initial id pages body pos → Fread.Timer.regularSpec.post d out log → CallsTaskEntry out.store tid →
      RegistersKeptBut [19] out.values w → word out.values 0 ≠ 1 →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 24 (b24 place_read_checkpoint) w out.store stack))
    (next : ∀ n o r c (a' : Ftell.Activation) out log prior, OpenResult tid a inner mid J e rs n o r → First o c →
      AfterHeaderTell obs c (base ++ callsObserved obs r) above initial id pages body a' prior →
      Ftell.Public.Timer.Ready a' → a'.desc.file.file = id → a'.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes body).length →
      a'.desc.size = (Spec.Llama2c.ckptBytes body).length → field a'.caller.mem (Ftell.fp a'.caller) 16 64 = 0 →
      Ftell.Public.Timer.spec.post a' out log → CallsTaskEntry out.store tid →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 16 (b16 place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L tid obs Q (toTellCost b) ((base ++ obs e.1 e.2) ++ callsObserved obs rs)
      (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store (Fopen.childFrame :: frames 1 0x401f8c stack)) :=
  throughTellNonzero obs base stack files bodyLength header callerPC h saved mem opened child ready outer live df hp trace bytes ans
    task resources nullCase (fun n o r c p d pos out log w result _ => short n o r c p d pos out log w result)
    (fun n o r c a out log prior result _ => next n o r c a out log prior result)

end
end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
