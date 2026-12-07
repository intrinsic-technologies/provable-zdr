import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive

private theorem ok_bind {α β : Type} {a : α} {f : α → Except Stop β} :
    ((Except.ok a : Except Stop α) >>= f) = f a := rfl

private theorem err_bind {α β : Type} {e : Stop} {f : α → Except Stop β} :
    ((Except.error e : Except Stop α) >>= f) = .error e := rfl

private theorem status_span {addr : BitVec 64} (bss : StatusInBss addr) : ∀ i < 4, Pid1BssAddress (addr.toNat+i) := by
  obtain ⟨lo,hi⟩ := bss
  intro i limit
  constructor <;> omega

/-- A failed status store examines the first page for copy-on-write. The first page of
the four-byte status local already has anonymous backing, so no leading page is copied. -/
private theorem failed_bss {k : KernelData} (ready : BssSpaceReady k) {addr}
    (first : Pid1BssAddress addr) (n : Nat) : k.failedStore addr n = k := by
  obtain ⟨t,found,home⟩ := ready.task
  obtain ⟨sp,vm,pages,_⟩ := ready.space
  obtain ⟨m,p,mp,back,anon,_,_⟩ := pages addr first
  have cur : k.currentTask? = some t := by simp [KernelData.currentTask?,ready.cur,found]
  have clear : m.showsFile = false := by simp [AddressSpace.Mapping.showsFile,anon]
  change sp.mapping? (addr/KernelData.pageSize) = some m at mp
  unfold KernelData.failedStore
  simp only [cur,home,vm,Option.bind_some]
  split
  · rfl
  · cases count : BackingStore.pagesSpanned addr n with
    | zero => rfl
    | succ count =>
      simp [List.range_succ_eq_map,mp,clear]

/-- On a genuine status word, `writeUser32` either faults without an edit or writes the
four-byte value into PID 1's BSS. The input-copy check cannot request stack growth. -/
theorem wait_status_store {c : Context} {addr : BitVec 64} (value : BitVec 32)
    (ready : BssSpaceReady c.kernel) (span : StatusInBss addr) :
    (∀ id st n left, (writeUser32 addr value).run c ≠ .error (.input (.grewStack id st n left))) ∧
    ∀ b last, (writeUser32 addr value).run c = .ok (b,last) → CopyMemory c.kernel last.kernel := by
  have inside := status_span span
  have check : (checkUserAccess .write addr.toNat 4).run c = .ok ((),c) :=
    VM.checkUserAccess_run_of_ok _ _ _ _ _ (bss_access ready inside) _
  have fail := failed_bss ready (by simpa using inside 0 (by decide)) 4
  have range : AddressSpace.isUserRange addr.toNat 4 = true := by
    obtain ⟨lo,hi⟩ := span
    change (decide (addr.toNat ≤ 140737488351232) && decide (4 ≤ 140737488351232 - addr.toNat)) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
  have copy (k : KernelData) (actual : c.kernel.copyToUser addr.toNat (littleEndianBytes value.toNat 4) = some k) :
      CopyMemory c.kernel k := CopyMemory.copy ready (by simpa [littleEndianBytes] using inside) actual
  unfold writeUser32; unfold_writeUserScalar
  simp only [StateT.run_bind,check,StateT.run_get,ok_bind,pure_bind,range,ite_true]
  cases put : c.kernel.copyToUser addr.toNat (littleEndianBytes value.toNat 4) with
  | none =>
    simp [failStore,modifyKernel,setKernel,bind,StateT.bind,Except.bind,StateT.run,get,getThe,MonadStateOf.get,
      StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure,fail]
    exact CopyMemory.same rfl rfl rfl
  | some k =>
    have outcome := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket
      ProvableZdr.Gate.Proof.Extra.KernelStop.packet_succeeds) Errno.EFAULT c
    cases ans : (readSucceedsOr Errno.EFAULT).run c with
    | error err =>
      rw [ans] at outcome
      rcases outcome with rfl | rfl <;> simp [StateT.run_bind,ans,err_bind]
    | ok pair =>
      obtain ⟨b,last⟩ := pair
      rw [ans] at outcome
      change last = {c with answers := last.answers} at outcome
      have kept := congrArg Context.kernel outcome
      change last.kernel = c.kernel at kept
      cases b <;>
        simp only [StateT.run_bind,ans,ok_bind] <;>
        simp [failStore,modifyKernel,setKernel,bind,StateT.bind,Except.bind,StateT.run,get,getThe,
          MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,
          Except.pure,kept,fail]
      · exact CopyMemory.same rfl rfl rfl
      · exact copy k put

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
