import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- Re-anchor the native call in the store of the physical wrapper entry.
    The stack pointer, request and retained ranges of the call stay fixed. -/
def tableCallAt (c : HeapCall) (m : KernelData) : HeapCall :=
  {c with call := {c.call with mem := m}}

theorem tablePreAfterTimers {c : HeapCall} {v m m'}
    (ready : (mallocSpec replyRule).pre c v m) (times : TimersExpired m m') :
    (mallocSpec replyRule).pre (tableCallAt c m') v m' := by
  have go {a b : KernelData} (history : TimersExpired a b)
      (start : (mallocSpec replyRule).pre (tableCallAt c a) v a) :
      (mallocSpec replyRule).pre (tableCallAt c b) v b := by
    induction history with
    | refl => exact start
    | @expire k k' file opened state dl tm found target armed tail ih =>
      apply ih
      have pre := start.1
      refine ⟨⟨⟨pre.holds.1,rfl⟩,pre.ret,pre.inj,pre.inv.expired,pre.errno,pre.fs,pre.df,
        pre.stack,pre.keepApartAtLeastOne,pre.keepMappedAtLeastOne,pre.scratchApart,
        pre.sys.expiredKernel tm found target armed,pre.auxv,pre.rspAlign,pre.tlsApart,pre.code,pre.room⟩,
        start.2⟩
  apply go times
  rw [ready.1.holds.2]
  simpa only [tableCallAt,ready.1.holds.2] using ready

end ProvableZdr.Llama2c.BuildTokenizer.Machine
