import ProvableZdr.Llama2c.RunState.Machine.GuardInputs
import ProvableZdr.Llama2c.RunState.Machine.KernelCarry
import ProvableZdr.Llama2c.RunState.Machine.FieldPoint
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Constructor Llama2c.Main

/-- Recover the FILE, stack, TLS and exit resources at the store where the
    scheduler actually admits fwrite, including expiries during the guard. -/
theorem MessageInput.afterTimers {l s J args a b} (times : TimersExpired a b)
    (input : MessageInput l s J ⟨args,a⟩) : MessageInput l s J ⟨args,b⟩ := by
  induction times with
  | refl => exact input
  | expire tm found target armed _ ih =>
    apply ih
    refine ⟨input.stack.of_space rfl,input.floor,input.top,
      stdioAfterExpiry _ tm input.files found target,
      ⟨input.pristine.source,input.pristine.empty,input.pristine.output⟩,
      input.heap.expiredKernel tm found target armed,input.tls,
      ⟨input.errno.1,input.errno.2.1,input.errno.2.2.1,input.errno.2.2.2⟩,
      ⟨input.reads.fini,input.reads.weak,input.reads.lock,input.reads.tid,input.reads.flag⟩,
      input.tid,input.ret,input.direction,input.literal,?_,input.current⟩
    exact fun y later => input.timers y (.expire tm found target armed later)

/-- The kernel component of the exit travel frame follows the sixteen grant
    returns, the guard store and the call push to the physical writer entry. -/
theorem messageKernel {l row H session v m J g w args} {z : KernelState}
    (cut : CutState l .state row H) (entry : Entry (callerAt l (atPrefix l row) H session))
    (site : Constructor.At (callerAt l (atPrefix l row) H session) 17 v m J g)
    (seen : Reached (callerAt l (atPrefix l row) H session) 17 v m J g)
    (stack : word w 4=word v 4) (df : w[22]=v[22]) (controls : savedControls w=savedControls v)
    (msg : Diagnostic.Message w (Guard.finalStore v m) args)
    (history : TimersExpired (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af) z.external) :
    KernelFacts l z := by
  let s := atPrefix l row
  let p := callerAt l s H session
  let last := Guard.finalStore v m
  let c : Call := ⟨args,Diagnostic.pushed w last 0x4017af⟩
  have source : KernelFacts l {z with external:=p.call.mem} := cut.kernel.of_store rfl
  have before : KernelFacts l {z with external:=last} :=
    kernelAfterGuard source rfl entry.task seen (site.finalMemory entry) (.refl last)
  have push := KeptBytes.store last (word w 4-8) (0x4017af : BitVec 64)
  have afterPush : KernelFacts l {z with external:=c.mem} := by
    apply BuildTokenizerSampler.kernelOnMain before _ push.nextPage
    obtain ⟨_,eqn⟩ := push.eq
    change memStore last (word w 4-8) (0x4017af : BitVec 64)=
      {last with backing:=(memStore last (word w 4-8) (0x4017af : BitVec 64)).backing}
    rw [eqn]
  have input := messageInput cut entry site seen stack df controls msg
  have actual := input.afterTimers history
  obtain ⟨space,found,_⟩ := input.heap.space
  have kept : KernelKept c.mem z.external :=
    (KernelKept.refl_of_space ⟨space,found⟩).timers history
  have spaceEq {a b : KernelData} (times : TimersExpired a b) :
      Memory.space b=Memory.space a := by
    induction times with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  exact Cleanup.kernelAfterKept afterPush input.current kept actual.heap
    (spaceEq history ▸ afterPush.low)

end ProvableZdr.Llama2c.RunState.Machine
