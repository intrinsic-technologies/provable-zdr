import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIORegular
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.PrefixTransfers

/-!
Adapted from `Sub/KfFields/FileIODispatch.lean` and proved here (no sorry; not a restatement),
over the narrowed `ExactWalk.BodyCore`. Renamed as in `ExactIORegular.lean`. Proofs verbatim;
`dispatch` takes the growth hook from `ExactWalk.BodyProperty`. `dispatch_with` (new, not in the
source) is `dispatch` for a property whose growth hook needs the boundary's certified target: it
carries the prefix data and the selection through the retries and takes `ValidGrowthTarget` from
the transfer bodies' `AtStart.grew` (`Machine/PrefixTransfers.lean`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk
variable {F : KernelData → Prop} [rules : ExactWalk.BodyCore F] [edits : RegularEdits F]
variable {k : KernelData} {table : FileTable}

omit edits in
theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    ExactWalk.Keeps F (Transfer.receive it addressed) := by
  intro ctx last out h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show ExactWalk.Keeps F _ from ?_) h tail
  repeat' first | with_reducible apply ExactWalk.receive | with_reducible apply ExactWalk.read (Reads.errors _) | exact_io_step

omit edits in
theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    ExactWalk.Keeps F (Transfer.send it addressed) := by
  intro ctx last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show ExactWalk.Keeps F _ from ?_) h tail
  repeat' first | with_reducible apply ExactWalk.send | with_reducible apply ExactWalk.read (Reads.errors _) | exact_io_step

omit edits in
theorem socketVector (fd : OpenFileId) (flags : BitVec 32) (address : BitVec 64)
    (count : BitVec 32) (write : Bool) : ExactWalk.Keeps F (Transfer.vector fd flags address count write) := by
  unfold Transfer.vector
  repeat' first
    | with_reducible apply ExactWalk.read (Reads.importIovecs ..)
    | with_reducible apply socketSend
    | with_reducible apply socketReceive
    | exact_io_step

omit edits in
private theorem pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (write : Bool) : ExactWalk.Keeps F (Pipe.vector file opened id addr count write) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨r,mid,checked,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ checked
  have hh : ExactWalk.State F mid.kernel := same ▸ h
  cases r with
  | failed err => cases tail; exact hh
  | empty => cases tail; exact hh
  | imported iter =>
    cases write
    · exact ExactWalk.readIterator _ _ _ _ _ hh tail
    · exact ExactWalk.writePass _ _ _ _ _ _ _ hh tail

omit edits in
private theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    ExactWalk.Keeps F (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Files.WriteActions.KernelKeeps.ret _
  · exact ExactWalk.writePass _ _ _ _ _ _ _

omit rules edits in
private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : ExactWalk.Keeps F (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem readTarget (h : ExactWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) :
    ExactWalk.Keeps F (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact readFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | (unfold Pipe.read; exact ExactWalk.readIterator _ _ _ _ _)
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverRead (by assumption) | exact_io_step
  · split <;> first | exact Files.WriteActions.KernelKeeps.ret _ | apply socketReceive

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : ExactWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : ExactWalk.State F last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : ExactWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : ExactWalk.State F c.kernel := (Transfers.checkedRead _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readTarget h d plain space _ _ _ after ran

private theorem readvTarget (h : ExactWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    ExactWalk.Keeps F (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv
  split <;> first
    | exact map _ (readvFile h d space vector count)
    | exact pipeVector _ _ _ _ _ false
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverRead (by assumption)
    | with_reducible apply ExactWalk.read (Reads.importIovecs ..)
    | exact_io_step

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : ExactWalk.State F ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : ExactWalk.State F last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, _, same, ran⟩ := Transfers.front ran
  have prior : ExactWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : ExactWalk.State F c.kernel := (Transfers.checkedReadVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readvTarget h d space _ _ after ran

omit rules edits in
private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : ExactWalk.Keeps F (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem writeTarget (h : ExactWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) :
    ExactWalk.Keeps F (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first
    | exact writeFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite _ _ _ _ _
    | apply socketSend
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverWrite (by assumption) | exact_io_step

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out}
    (h : ExactWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : ExactWalk.State F last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : ExactWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : ExactWalk.State F c.kernel := (Transfers.checkedWrite _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writeTarget h d plain space _ _ _ after ran

private theorem writevTarget (h : ExactWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (addr : BitVec 64)
    (count : BitVec 32) (access : WriteAccess d) :
    ExactWalk.Keeps F (FileOperations.writev d space addr count access) := by
  unfold FileOperations.writev
  split <;> first
    | exact map _ (writevFile h d space addr count)
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector _ _ _ _ _ true
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverWrite (by assumption)
    | with_reducible apply ExactWalk.read (Reads.importIovecs ..)
    | exact_io_step

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out}
    (h : ExactWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : ExactWalk.State F last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : ExactWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : ExactWalk.State F c.kernel := (Transfers.checkedWriteVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writevTarget h d plain space _ _ _ after ran


/-- Read, write, readv and writev can grow the stack, update a file mapping's backing,
copy to a user buffer, block on a socket or pipe, or deliver a signal. -/
theorem dispatch [grows : ExactWalk.BodyProperty F] {s : KernelState} {tid answers r} (mi : MachineInv s) (old : F s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have h : ExactWalk.State F s.external :=
    ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have targets := callerTargets mi call
  have done_ {nr : BitVec 64} {f : RawArguments → SysM Outcome}
      (which : catalog.lookup nr = some (fun a => growingStacks (f a)))
      (keep : ∀ {c last out}, ExactWalk.State F c.kernel → Transfers.CallerTargets c.kernel →
        (f raw).run c = .ok (out,last) → ExactWalk.State F last.kernel)
      (run : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
    suffices held : ExactWalk.State F r.kernel from held.1
    apply Walk.dispatch_noKvm (fun h : ExactWalk.State F _ => h.2.2.1) which _ run
    intro last out grow
    apply stack_retries (Q := fun _ k => ExactWalk.State F k) _ grow
    intro c next v g body
    have raised : ExactWalk.State F c.kernel := g.induct_state h fun _ id a n m upper prev => by
      have lifted := grows.grow upper prev.1
      unfold StackGrowth.grow at lifted ⊢
      split at lifted <;> rename_i eq <;> simp only [eq,ite_true] <;>
        exact ⟨lifted,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
    exact keep raised (g.induct_state targets (fun _ id a n m _ hh => hh.grow id a n m.permissions m.kind)) body
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Read.execute (.decode a)) rfl
      (fun h plain b => readBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Write.execute (.decode a)) rfl
      (fun h plain b => writeBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Readv.execute (.decode a)) rfl
      (fun h plain b => readvBody _ h b) ran
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Writev.execute (.decode a)) rfl
      (fun h plain b => writevBody _ h plain b) ran

local macro "readStart" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.readBody_start)
local macro "writeStart" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.writeBody_start)
local macro "readvStart" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.readvBody_peer)
local macro "writevStart" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.writevBody_start)

/-- A checked growth step also covers the parent's scalar read when its saved
buffer and effective count fit in the address space. -/
theorem dispatch_with_bounds {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (old : F s.external) (call : KernelData.PendingSyscall s.external tid)
    (readBound : (Engine.syscallNumber call.entry.context).toNat = 0 → tid = pid1 →
      let raw := Engine.syscallArguments call.entry.context
      raw.arg2.toNat + min raw.arg3.toNat LinuxUser.Syscalls.Files.maxRwCount ≤ 2^64)
    (readvPeer : (Engine.syscallNumber call.entry.context).toNat = 19 → tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (grow : ∀ {k : KernelData} {id start count : Nat} {stack : AddressSpace.Mapping}, PrefixData k →
      ValidGrowthTarget k id start count →
      k.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack → F k →
      F (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have cur : s.external.current = some tid := (pendingSyscall_lookup call).1
  have h : ExactWalk.State F s.external :=
    ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have targets := callerTargets mi call
  have done_ {nr : BitVec 64} {f : RawArguments → SysM Outcome}
      (which : catalog.lookup nr = some (fun a => growingStacks (f a)))
      (grew : ∀ {c : Context} {sp start count rem}, PrefixData c.kernel → c.kernel.current = some tid →
        Files.DeliveryReady c.kernel → Transfers.CallerTargets c.kernel →
        (f raw).run c = .error (.input (.grewStack sp start count rem)) → ValidGrowthTarget c.kernel sp start count)
      (keep : ∀ {c last out}, ExactWalk.State F c.kernel → Transfers.CallerTargets c.kernel →
        (f raw).run c = .ok (out,last) → ExactWalk.State F last.kernel)
      (run : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
    suffices held : ExactWalk.State F r.kernel from held.1
    apply Walk.dispatch_noKvm (fun h : ExactWalk.State F _ => h.2.2.1) which _ run
    intro last out body
    apply stack_retries_with
      (S := fun k => ExactWalk.State F k ∧ PrefixData k ∧ k.current = some tid ∧ Transfers.CallerTargets k)
      (Q := fun _ k => ExactWalk.State F k) ⟨h, pk, cur, targets⟩ _ _ body
    · rintro c id start count rem stack ⟨prev, pre, now, tg⟩ failed upper
      have valid := grew pre now prev.2.1 tg failed
      have lifted := grow pre valid upper prev.1
      refine ⟨?_, prefix_at_growth pre valid upper, ?_, tg.grow _ _ _ _ _⟩
      · unfold StackGrowth.grow at lifted ⊢
        split at lifted <;> rename_i eq <;> simp only [eq,ite_true] <;>
          exact ⟨lifted,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
      · unfold StackGrowth.grow
        split <;> exact now
    · rintro c next v ⟨prev, _, _, tg⟩ finished
      exact keep prev tg finished
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    have safe : some tid ≠ some pid1 ∨ (raw.arg2.toNat + min raw.arg3.toNat LinuxUser.Syscalls.Files.maxRwCount ≤ 2^64 ∧
        ∀ i < raw.arg3.toNat, ¬(fun _ : Nat => False) (raw.arg2.toNat+i)) := by
      by_cases same : tid = pid1
      · exact .inr ⟨readBound n same,fun _ _ => id⟩
      · exact .inl fun eq => same (Option.some.inj eq)
    exact done_ (f := fun a => Read.execute (.decode a)) rfl
      (fun pre now ready tg failed => (readStart (fun _ => False) (some tid) _ safe).grew pre now
        (And.intro ready tg) failed)
      (fun h plain b => readBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Write.execute (.decode a)) rfl
      (fun pre now ready tg failed => (writeStart (fun _ => True) (some tid) _).grew pre now
        (And.intro ready tg) failed)
      (fun h plain b => writeBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Readv.execute (.decode a)) rfl
      (fun pre now ready tg failed => (readvStart (fun _ => True) (some tid) (fun eq => readvPeer n (Option.some.inj eq)) _).grew pre now
        (And.intro ready tg) failed)
      (fun h plain b => readvBody _ h b) ran
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Writev.execute (.decode a)) rfl
      (fun pre now ready tg failed => (writevStart (fun _ => True) (some tid) _).grew pre now
        (And.intro ready tg) failed)
      (fun h plain b => writevBody _ h plain b) ran

/-- `dispatch` for a child caller, with a growth hook that sees the prefix data and the
certified target of the actual boundary. -/
theorem dispatch_with {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (old : F s.external) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (grow : ∀ {k : KernelData} {id start count : Nat} {stack : AddressSpace.Mapping}, PrefixData k →
      ValidGrowthTarget k id start count →
      k.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack → F k →
      F (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : F r.kernel :=
  dispatch_with_bounds mi pk old call (fun _ eq => (child eq).elim) (fun _ => child) member grow ran

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO
