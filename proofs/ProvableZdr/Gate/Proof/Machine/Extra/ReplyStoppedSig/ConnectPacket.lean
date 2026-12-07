import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectVsock
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ParentRead
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectReply

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Socket Boot Boot.K2c

private theorem okBind {α β : Type} (a : α) (f : α → Except Stop β) : (Except.ok a >>= f) = f a := rfl

private theorem openTotal {c : Context} {tab : FileTable}
    (hit : c.kernel.currentFileTable? = some tab) (fd : BitVec 32) :
    ∃ x, (Syscalls.Files.openDescription? fd).run c = .ok (x,c) := by
  have gt : getFileTable.run c = .ok (tab,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,hit]; rfl
  unfold Syscalls.Files.openDescription?
  simp only [StateT.run_bind,StateT.run_get,pure_bind,gt]
  change ∃ x, ((Syscalls.Files.descriptorContext? c.kernel tab fd.toNat).run c >>= _) = .ok (x,c)
  unfold Syscalls.Files.descriptorContext?
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_,rfl⟩
    · rename_i opened _
      cases flag : opened.hasFlag Syscalls.Files.OpenFlags.O_PATH <;>
        simpa [pure,StateT.pure,bind,Except.bind,Except.pure,flag,StateT.run] using
          (show ∃ x : Option (OpenFileId × OpenFile), Except.ok (ε := Stop) (x,c) = .ok (x,c) from ⟨none,rfl⟩)

set_option maxHeartbeats 1000000 in
theorem connectPacketQuiet {c : Context} {args : Connect.Arguments} {task entry sp why}
    (cur : c.kernel.current = some pid1) (row : c.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (tab : ∃ t, c.kernel.currentFileTable? = some t)
    (free : ∀ file, (c.kernel.tasks.toList.any fun t =>
      t.2.heldWait == some (.socket (.vsock (.connect file)))) = false)
    (len : args.length = 16) (space : c.kernel.space? task.space = some sp)
    (mapped : ∀ j < 16, sp.mappings.contains ((args.address.toNat + j) / BackingStore.pageSize) = true)
    (readQuiet : ∀ e, (readUserBytes args.address 16).run c = .error e → Boot.QuietStop e)
    (descriptor : ∀ table d opened, c.kernel.currentFileTable? = some table →
      table.descriptors.get? args.fd.toNat = some d →
      c.kernel.openFiles.openFiles.get? d.openFileId = some opened →
      ∃ id sock, opened.target = .socket id ∧ c.kernel.socket? id = some sock ∧
        sock.protocolState = .vsock .unconnected)
    (bad : (Connect.execute args).run c = .error why) : Boot.QuietStop why := by
  have caller : c.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
  obtain ⟨table,hit⟩ := tab
  obtain ⟨x, fetch⟩ := openTotal hit args.fd
  unfold Connect.execute at bad
  rw [StateT.run_bind,fetch] at bad
  cases x with
  | none => cases bad
  | some pair =>
    obtain ⟨file,opened⟩ := pair
    simp only [okBind] at bad
    try dsimp only at bad
    split at bad
    · rename_i big
      exact absurd big (by first | (rw [len]; decide) | (simp only [len]; decide) | simp [len])
    rw [show args.length.toNat = 16 by rw [len]; rfl] at bad
    rcases bind_cases bad with ⟨e, fail, eq⟩ | ⟨b, mid, got, bad⟩
    · cases eq; exact readQuiet _ fail
    obtain ⟨same,_⟩ := read_user caller space mapped got
    rw [same] at bad
    cases b with
    | none => cases bad
    | some bytes =>
      obtain ⟨tab,d,ht,hd,ef,ho⟩ := (open_desc fetch).2 _ _ rfl
      obtain ⟨id,sock,target,lookup,proto⟩ := descriptor tab d opened ht hd (ef ▸ ho)
      dsimp only at bad
      split at bad
      all_goals try (apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectVsock
          ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.answerQuiet) bad <;> intro a rest bad <;> cases a <;> try contradiction)
      all_goals
        have sockRun (xs : List Answer) :
            (socketFromFile opened).run {c with answers := xs} = .ok (.ok (id,sock),{c with answers := xs}) := by
          simp only [socketFromFile,target,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,pure_bind,
            lookup]; rfl
        try dsimp only at bad
        rw [StateT.run_bind, sockRun] at bad
        simp only [okBind] at bad
        try dsimp only at bad
        simp only [proto, bind_pure_comp, id_map'] at bad
        exact freshVsockConnectQuiet (by exact cur) (by exact row) ph quiet (by exact free _) bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
