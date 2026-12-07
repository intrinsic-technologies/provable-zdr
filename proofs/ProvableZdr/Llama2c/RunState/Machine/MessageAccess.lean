import ProvableZdr.Llama2c.RunState.Machine.ReturnWindow
import ProvableZdr.Llama2c.RunState.Machine.Globals

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Constructor

set_option maxHeartbeats 1200000

/-- The call to fwrite can read stderr's pointer and push its own return
    address on every failed field check. The pointer still denotes stderr. -/
theorem messageAccess {l ds H session v m J g w} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (at_ : Constructor.At (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (sp : word w 4=word v 4) :
    let last := Guard.finalStore v m
    Readable last 0x416fc0 8 ∧ memLoad last 0x416fc0 64=stderr ∧
    Writable Img.code last (word w 4-8) 8 := by
  let s := atPrefix l ds
  let p := callerAt l s H session
  let m' := Guard.finalStore v m
  have last : MemoryAt p J m' := at_.finalMemory entry
  have reference := cut.files.references (0x416fc0,stderr) (by decide)
  have header : ((0x416fc0 : BitVec 64),24) ∈ retained s (reg s .rsp+8) :=
    List.mem_append_right _ (List.mem_append_left _ (by decide : ((0x416fc0 : BitVec 64),24)∈FileHeap.staticRanges))
  have rd : Readable m' 0x416fc0 24 := (keptRangeAtField last header).read
  have bytes : BytesKept s.external m' (retained s (reg s .rsp+8)) := fieldBytes entry last
  have same := FileHeap.fieldKept (p:=0x416fc0) (n:=24) bytes header (off:=0) (bits:=64) (by decide)
  have eqn : memLoad m' 0x416fc0 64 = memLoad s.external 0x416fc0 64 := by
    simpa only [field,BitVec.add_zero] using same
  have stack : word w 4-8=p.call.rsp-128 := by
    rw [sp,at_.sp]
    change p.call.rsp-120-8=p.call.rsp-128
    rw [BitVec.sub_sub]
    rfl
  change Readable m' 0x416fc0 8 ∧ memLoad m' 0x416fc0 64=stderr ∧ Writable Img.code m' (word w 4-8) 8
  refine ⟨rd.sub (Nat.le_refl _) (by decide),eqn.trans reference.2,?_⟩
  rw [stack]
  exact last.here.window.writeAt (k:=128) (n:=8) (by decide : 128 ≤ 1184) (by decide)

/-- Only the pipe writer and its exit continuation remain for the message path.
    The field guard and its actual stderr load are supplied by this caller. -/
def MessageWriter (p : Constructor.Caller) (cost : Nat) : Prop :=
  ∀ v m J g, Constructor.At p 17 v m J g → Reached p 17 v m J g →
    ∀ w, word w 4 = word v 4 → w[22] = v[22] → savedControls w = savedControls v →
    ¬ Checked (pointers g) →
    CallsTaskEntry (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af) p.tid →
    ∀ x, Diagnostic.Message w (Guard.finalStore v m) x → word x 1=stderr → ∀ stack,
      ∃ t, Thread.enterFn Img.image "fwrite" x (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af)
        (Diagnostic.frames 23 0x4017af stack) = some t ∧
        ∀ K (L : Lifting Img.image K) (α : Type) (obs : KernelState → Decision → List α) acc,
          CallsSegment L p.tid obs (fun a u => ExitThread Img.image p.tid (fun _ status => status=1) u ∧
            ∃ rs, a = acc ++ callsObserved obs rs) cost acc t

theorem messageAtCut {l ds H session cost} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (writer : MessageWriter (callerAt l (atPrefix l ds) H session) cost) :
    MessagePath (callerAt l (atPrefix l ds) H session) cost := by
  intro v m J g site reached w sp df controls bad
  obtain ⟨rd,err,push⟩ := messageAccess cut entry site sp
  exact ⟨rd,push,fun task x args => writer _ _ _ _ site reached _ sp df controls bad task x args (args.stream.trans err)⟩

end ProvableZdr.Llama2c.RunState.Machine
