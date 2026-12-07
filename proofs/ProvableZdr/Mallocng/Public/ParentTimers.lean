import ProvableZdr.Mallocng.Public.ParentResume

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word ExecWithin)
open AllocSlot hiding blk

/-- The upper activation, its pending slot and its saved words survive timer expiries. -/
theorem parent_return_timers {c d w H P m z z' sc a} (timers : TimersExpired z z')
    (mem : MemoryState c z P) (caller : SlotCaller c z P sc) (live : ParentSpillsLive d m z w H a) :
    MemoryState c z' P ∧ SlotCaller c z' P sc ∧ ParentSpillsLive d m z' w H a := by
  induction timers with
  | refl => exact ⟨mem,caller,live⟩
  | expire time file target armed _ ih =>
    have save {k : KernelData} {e : Call} (s : SavedWords e k) {file state deadline} :
        SavedWords e (expiredKernel k file state deadline time) :=
      ⟨fun i => readable_expired (s.rd i),s.val⟩
    apply ih
    · exact ⟨mem.inv.expired,AllInjective.expired mem.inj,mem.errno.expired,mem.sys.expiredKernel time file target armed,
        mem.frame.expiredKernel time file target armed,mem.keep,mem.users,mem.allocs,mem.base,
        fun k hk => ⟨(mem.anchors k hk).1,readable_expired (mem.anchors k hk).2⟩,save mem.saves⟩
    · exact ⟨caller.savedClass,readable_expired caller.read,writable_expired caller.write,
        caller.stackRegions,caller.tlsRegions,caller.errnoRegions⟩
    · exact ⟨AllInjective.expired live.inj,save live.saved,live.bytes,readable_expired live.pairR,live.pair,
        readable_expired live.clsR,writable_expired live.clsW,live.cls,readable_expired live.cntR,live.cnt,live.zero⟩

/-- A concrete return that supports the full timer history gives the original call-game endpoint. -/
theorem parent_tail_returned {x : ParentContext} {B rs t o} {K : Knows} {L : Lifting image K} {tid : Tid}
    {s : Frames} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    (h : ExecWithin image B t o) (ht : t.stack=[])
    (loc : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body)
    (post : ∀ z, TimersExpired o.store z → parentSpec.post x {o with store:=z} rs) :
    CallsSegment L tid obs (CallsEnd (K:=K) image parentSpec x s tid obs acc) B (acc++callsObserved obs rs) (t.withStack s) := by
  let strong : CallsSpec :=
    {parentSpec with post := fun x out rs => ∀ z, TimersExpired out.store z → parentSpec.post x {out with store:=z} rs}
  have kept (out : Output) : ExpiryKeeps (fun k => strong.post x {out with store:=k} rs) := by
    intro k file opened state deadline time found target armed hp z rest
    exact hp z (.expire time found target armed rest)
  apply ProvableZdr.Llama2c.Calls.mapEnd (ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=strong) (c:=x) (L:=L) h ht loc post kept)
  intro observed u last
  rcases last.returnOrStop with ⟨out,zs,ret,after,log⟩ | stop
  · exact CallsEnd.of_returnThread ret (after out.store (.refl _)) log
  · exact .inr stop

end ProvableZdr.Mallocng.Malloc.Public
