import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import LinuxUserProofs.Process.PipeVectorTransfer

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem bindOk {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl

/-- Reading the one prepared write buffer gathers precisely the bytes of its address space. -/
private theorem gatherInput {ctx : Context} {space : AddressSpace} {n : Nat} {bytes : List UInt8}
    (size : 1 ≤ n ∧ n ≤ 0x3fe)
    (access : (checkUserAccess .read 0x447bb0 n).run ctx = .ok ((),ctx))
    (vm : ctx.kernel.currentSpace? = some space)
    (read : space.readBytes ctx.kernel.backing 0x447bb0 n = some bytes) :
    (readBuffers [⟨0x447bb0,n⟩] n none).run ctx = .ok (some bytes,ctx) := by
  have positive : (n == 0) = false := by simp; omega
  have user : AddressSpace.isUserRange 0x447bb0 n = true := by
    unfold AddressSpace.isUserRange AddressSpace.userAddressLimit BackingStore.pageSize
    apply decide_eq_true; omega
  simp only [readBuffers,List.forIn_cons,List.forIn_nil,positive,Bool.false_eq_true,Nat.min_self,
    StateT.run_bind,access,bindOk,show ((none : Option Nat) == some 0) = false from rfl,
    Option.isSome_none,StateT.run_get,getAddressSpace,vm,user,read,↓reduceIte,pure_bind,StateT.run_pure]
  simp
  rfl

end ProvableZdr.Gate.Proof.Pid1Prov
