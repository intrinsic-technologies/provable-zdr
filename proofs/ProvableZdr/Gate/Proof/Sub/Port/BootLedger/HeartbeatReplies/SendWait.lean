import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.ChildReadHandler
import ProvableZdr.Gate.Proof.AttemptDrain

/-! The scalar VSOCK send loop can park only with bytes remaining. For a one-byte
transfer this identifies the original iterator at issue and at every subsequent retry. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d.SendWait
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Extra.KernelStop Contracts.Wire Walk Transfers

/-- Each emitted packet consumes at most the remaining bytes. -/
inductive Advanced (initial : SocketTransfer) : SocketTransfer → Prop where
  | start : Advanced initial initial
  | step {it n} : Advanced initial it → n ≤ it.remaining → Advanced initial (Contracts.Wire.advance it n)

private def SendPark (initial : SocketTransfer) (w : Wait) : Prop :=
  ∃ it, w = .socket (.vsock (.send it)) ∧ Advanced initial it ∧
    0 < it.remaining ∧ it.flags &&& Message.MSG_DONTWAIT = 0

private abbrev Acc := Option Outcome × SocketTransfer × Nat
private def Gives {α : Type} (P : α → Prop) (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {x}, op.run ctx = .ok (x,last) → P x

private theorem Gives.ret {α : Type} {P : α → Prop} (x : α) (h : P x) : Gives P (pure x) := by
  rintro _ _ _ ⟨⟩; exact h

private theorem Gives.bind {α β : Type} {P : β → Prop} {a : SysM α} {f : α → SysM β}
    (each : ∀ x, Gives P (f x)) : Gives P (a >>= f) := by
  intro c last v ran
  obtain ⟨x,_,_,tail⟩ := run_bind_ok ran
  exact each x tail

private def Finished {β : Type} (P : β → Prop) : ForInStep β → Prop
  | .done x | .yield x => P x

private theorem Gives.loop {α β : Type} {P : β → Prop} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (start : P z)
    (each : ∀ x a, P a → Gives (Finished P) (f x a)) : Gives P (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Gives.ret _ start
  | cons x xs ih =>
    intro c last v ran
    rw [List.forIn_cons] at ran
    obtain ⟨result,mid,body,tail⟩ := run_bind_ok ran
    have valid := each x z start body
    cases result with
    | done v => cases tail; exact valid
    | yield v => exact ih v valid tail


private theorem stopped_ne (completed : Nat) (er : Errno) : Stream.stopped completed er ≠ .blocked := by
  unfold Stream.stopped
  intro h; cases h

private def Progress (it : SocketTransfer) (a : Acc) := Advanced it a.2.1 ∧ a.1 ≠ some .blocked

private theorem afterRange {it shape} (r : Std.Legacy.Range) (z : Acc) (f : Nat → Acc → SysM (ForInStep Acc))
    (cont : Acc → SysM Outcome) (start : Progress it z)
    (each : ∀ i a, Progress it a → Gives (Finished (Progress it)) (f i a))
    (next : ∀ a, Progress it a → WaitInstalled shape (cont a)) : WaitInstalled shape (forIn r z f >>= cont) := by
  intro c last run
  obtain ⟨out,mid,first,tail⟩ := run_bind_ok run
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at first
  exact next out (Gives.loop _ _ _ start each first) tail

private theorem waiting {initial it} (moved : Advanced initial it) (positive : 0 < it.remaining) :
    WaitInstalled (SendPark initial) ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.send it)) := by
  intro a b run
  change ((if it.flags &&& Message.MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run a = _ at run
  split at run <;> try (cases run; done)
  rename_i noFlag
  obtain ⟨task,mid,_,tail⟩ := run_bind_ok run
  change ((if task.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at tail
  split at tail <;> try (cases tail; done)
  apply WaitInstalled.block (shape := SendPark initial) _ _ tail
  exact ⟨it,rfl,moved,positive,by simpa only [bne_iff_ne,Decidable.not_not] using noFlag⟩

private theorem sendProgress (it : SocketTransfer) : WaitInstalled (SendPark it) (Vsock.send it) := by
  have broken (n flags) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) :=
    (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags
  have nonblock {out : Outcome} (ok : out ≠ .blocked) : WaitInstalled (SendPark it) (pure out) := by
    intro c last ran; cases ran; exact (ok rfl).elim
  have brokenTail (n flags) : WaitInstalled (SendPark it) (Stream.brokenPipe n flags >>= fun o => pure o) := by
    intro c last ran
    obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
    cases tail; exact (broken n flags first).elim
  have start (space : Nat) : Progress it (none,it,space) := ⟨.start,by intro eq; cases eq⟩
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (broken ..)
    | with_reducible apply brokenTail
    | with_reducible refine afterRange _ _ _ _ (start _) (fun i a valid => ?_) (fun a valid => ?_)
    | (apply Gives.ret; exact ⟨Advanced.step valid.1 (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)),by intro eq; cases eq⟩)
    | (apply Gives.ret; exact ⟨valid.1,by intro bad; contradiction⟩)
    | with_reducible refine Gives.bind (fun _ => ?_)
    | (apply waiting valid.1; apply Nat.pos_of_ne_zero; simpa only [beq_iff_eq] using (show ¬ (a.2.1.remaining == 0) = true by assumption))
    | (apply nonblock; intro eq; subst_vars; exact valid.2 (by simp_all))
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split
  all_goals first
    | exact nonblock (stopped_ne _ _)
    | (apply Gives.ret; constructor
       · exact valid.1
       · intro eq
         first | cases eq | exact (stopped_ne _ _ (Option.some.inj eq)).elim)

theorem single_byte_unadvanced {initial next : SocketTransfer} {addr : Nat}
    (buf : initial.buffers = [⟨addr,1⟩]) (len : initial.remaining = 1)
    (steps : Advanced initial next) (positive : 0 < next.remaining) : next = initial := by
  induction steps with
  | start => rfl
  | @step before n prior small ih =>
    change 0 < before.remaining - n at positive
    obtain rfl := ih (by omega)
    have zero : n = 0 := by omega
    subst n
    simp [Contracts.Wire.advance,buf,advanceBuffers]
    rw [← buf]

private theorem transferSendPark {a b : Context} {it : SocketTransfer} (only : OnlyVsockSockets a.kernel)
    (run : (Transfer.send it).run a = .ok (.blocked,b)) :
    ∃ tid t e w, b.kernel.current = some tid ∧ b.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧ SendPark it w := by
  unfold Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,rest⟩ := run_bind_ok run
  obtain ⟨rfl,st,_⟩ := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
    ProvableZdr.Gate.Proof.BlockEntry.held_kind) _ only held
  dsimp only at rest
  split at rest
  · cases rest
  · exact sendProgress it rest

theorem resume_single {it : SocketTransfer} {addr : Nat} (buf : it.buffers = [⟨addr,1⟩])
    (len : it.remaining = 1) (intr : Bool) :
    WaitInstalled (fun w => w = .socket (.vsock (.send it))) (Vsock.resumeTransfer it true intr) := by
  have send : WaitInstalled (fun w => w = .socket (.vsock (.send it))) (Vsock.send it) := by
    intro c last run
    obtain ⟨id,t,e,w,selected,row,phase,next,eq,steps,pos,_⟩ := sendProgress it run
    exact ⟨id,t,e,w,selected,row,phase,by rwa [single_byte_unadvanced buf len steps pos] at eq⟩
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' (try dsimp only) <;> first
    | with_reducible exact send
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | (intro c last ran; exact (stopped_ne _ _ (Prod.mk.inj (Except.ok.inj ran)).1).elim)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

abbrev scalar (raw : RawArguments) (file : OpenFileId) (opened : OpenFile) : SocketTransfer :=
  Stream.scalar file (Message.effectiveFlags opened 0) raw.arg2 (min raw.arg3.toNat maxRwCount)

/-- In a blocked one-byte write the descriptor checked by the syscall is the
open file in the saved iterator, including after stack growth. -/
theorem first_write_wait {s : KernelState} {pid} (c : KernelData.PendingSyscall s.external pid)
    {a b : Context} {ofd f id} (growth : KernelFrame.Grows s.external a.kernel)
    (sockets : OnlyVsockSockets s.external)
    (slot : descriptorId s pid ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some ofd)
    (opened : s.external.openFiles.openFiles.get? ofd = some f) (sock : f.target = .socket id)
    (one : (Engine.syscallArguments c.entry.context).arg3.toNat = 1)
    (body : (Write.execute (.decode (Engine.syscallArguments c.entry.context))).run a = .ok (.blocked,b)) :
    ∃ tid task entry, b.kernel.current = some tid ∧ b.kernel.task? tid = some task ∧
      task.phase = .blocked entry (.socket (.vsock (.send (scalar (Engine.syscallArguments c.entry.context) ofd f)))) := by
  unfold Write.execute at body
  have tail := Transfers.run_get_bind body
  dsimp only at tail
  obtain ⟨table,sp,d,mid,tab,fd,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  have grown := CopyGrowth.kernel_after_growth growth
  have eqTab : a.kernel.currentFileTable? = s.external.currentFileTable? := by
    exact (congrArg KernelData.currentFileTable? grown : _)
  rw [eqTab] at tab
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup c
  have tableEq : s.external.fileTable? c.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,found,Option.bind_some] using tab
  change d.descriptor = ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat at fd
  have bound : d.entry.openFileId = ofd := by
    rw [← fd] at slot
    simpa only [descriptorId,found,tableEq,d.descriptorPresent,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq] using slot
  have file : d.openFile = f := by
    apply Option.some.inj
    exact (show s.external.openFiles.openFiles.get? d.entry.openFileId = some d.openFile from
      (congrArg KernelData.openFiles grown) ▸ d.openFilePresent).symm.trans (bound ▸ opened)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (checkedWrite _ _ _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.write d sp _ _ access).run start = .ok (.blocked,b) at method
    have target : d.openFile.target = .socket id := file ▸ sock
    have sent : (Transfer.send (scalar (Engine.syscallArguments c.entry.context) d.entry.openFileId d.openFile)).run start =
        .ok (.blocked,b) := by
      unfold FileOperations.write at method
      split at method <;> first | exact method | (rename_i wrong; rw [target] at wrong; contradiction)
    have vs : OnlyVsockSockets start.kernel := by
      rw [kernel]
      simpa only [OnlyVsockSockets,KernelData.socket?,congrArg KernelData.sockets grown] using sockets
    obtain ⟨tid,task,entry,wait,selected,row,phase,it,eq,adv,pos,_⟩ :=
      transferSendPark vs sent
    have len : min (Engine.syscallArguments c.entry.context).arg3.toNat maxRwCount = 1 := by rw [one]; decide
    have unchanged := single_byte_unadvanced (addr := (Engine.syscallArguments c.entry.context).arg2.toNat)
      (by simp [scalar,Stream.scalar,len]) (by simp [scalar,Stream.scalar,len]) adv pos
    exact ⟨tid,task,entry,selected,row,by simpa only [eq,unchanged,bound,file] using phase⟩

end ProvableZdr.Gate.Proof.Boot.K2d.SendWait
