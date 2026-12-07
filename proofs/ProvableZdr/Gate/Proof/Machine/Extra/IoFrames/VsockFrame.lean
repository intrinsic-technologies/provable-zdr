import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A VSOCK transfer can update its selected endpoint. Every previously valid
VSOCK wait remains valid, including waits on a different description for that endpoint. -/
structure VsockFrame (id : SocketId) (k u : KernelData) : Prop where
  rows : IoRows k u
  next : u.sockets.nextSocket = k.sockets.nextSocket
  others : ∀ j, j ≠ id → u.socket? j = k.socket? j
  present : ∀ j, (u.socket? j).isSome = (k.socket? j).isSome
  errors : ∀ sid sock', u.socket? sid = some sock' → ∃ sock, k.socket? sid = some sock ∧
    (∀ p e, sock'.vsockState? = some (.failed p e) → sock.vsockState? = some (.failed p e))
  waits : ∀ v, k.sockets.socketWaitValid k.openFiles k.nextPidIdentity (.vsock v) = true →
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity (.vsock v) = true
  kept : ∀ j f, k.openFiles.openFiles.get? j = some f → ∃ f', u.openFiles.openFiles.get? j = some f' ∧
    f'.status = f.status ∧ TargetKept f.target f'.target
  absent : ∀ j, k.openFiles.openFiles.get? j = none → u.openFiles.openFiles.get? j = none
  pipes : ∀ p, (k.pipe? p).isSome = true → (u.pipe? p).isSome = true

namespace VsockFrame

theorem neutral {id k u} (f : TransferFrame k u) : VsockFrame id k u := by
  have same (j) : u.socket? j = k.socket? j := by simp only [KernelData.socket?,f.objects.sockets]
  refine ⟨f.rows,congrArg SocketTable.nextSocket f.objects.sockets,fun j _ => same j,
    fun j => congrArg Option.isSome (same j),?_,?_,f.objects.kept,f.objects.absent,f.objects.pipes⟩
  · exact fun j t hit => ⟨t,(same j) ▸ hit,fun _ _ h => h⟩
  · exact fun v => vsock_valid_of_endpoints v (fun fd _ => f.objects.endpoints fd)

theorem trans {id k m u} (a : VsockFrame id k m) (b : VsockFrame id m u) : VsockFrame id k u := by
  refine ⟨a.rows.trans b.rows,b.next.trans a.next,fun j ne => (b.others j ne).trans (a.others j ne),
    fun j => (b.present j).trans (a.present j),?_,fun v init => b.waits v (a.waits v init),?_,
    fun j h => b.absent j (a.absent j h),fun p h => b.pipes p (a.pipes p h)⟩
  · intro j t hit
    obtain ⟨s,mid,fails⟩ := b.errors _ _ hit
    obtain ⟨old,first,fails0⟩ := a.errors _ _ mid
    exact ⟨old,first,fun p e h => fails0 p e (fails p e h)⟩
  · intro j f hit
    obtain ⟨g,mid,st,tg⟩ := a.kept j f hit
    obtain ⟨r,last,st',tg'⟩ := b.kept j g mid
    exact ⟨r,last,st'.trans st,tg.trans tg'⟩

instance (id) : Quiet.Handlers.Pre (VsockFrame id) := ⟨fun _ => neutral (.refl _), trans⟩

private theorem lookup_modify (k : KernelData) (id j : SocketId) (edit : LinuxUser.Socket → LinuxUser.Socket) :
    (k.modifySocket id edit).socket? j = if id = j then (k.socket? j).map edit else k.socket? j := by
  by_cases same : id = j
  · subst j
    simp [KernelData.modifySocket,KernelData.socket?,SocketTable.modify,SocketTable.socket?]
  · have other : compare id j ≠ .eq := by simpa using same
    simp [KernelData.modifySocket,KernelData.socket?,SocketTable.modify,SocketTable.socket?,
      Std.TreeMap.getElem?_modify,same,other]

private theorem waitTest {k : KernelData} {sid : SocketId} {edit : LinuxUser.Socket → LinuxUser.Socket}
    (preserves : ∀ (sock : LinuxUser.Socket) (test : LinuxUser.Socket.VsockState → Bool),
      (∀ p q, test (.connected p q) = true) → sock.vsockState?.any test = true → (edit sock).vsockState?.any test = true)
    (fd : OpenFileId) (test : LinuxUser.Socket.VsockState → Bool) (connected : ∀ p q, test (.connected p q) = true)
    (old : (k.sockets.waitSocket? k.openFiles fd).any (fun sock => sock.vsockState?.any test) = true) :
    ((k.modifySocket sid edit).sockets.waitSocket? k.openFiles fd).any (fun sock => sock.vsockState?.any test) = true := by
  obtain ⟨sock,lookup,prior⟩ := (Option.any_eq_true _ _).mp old
  obtain ⟨file,id,opened,allowed,kind,row⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Network
    ProvableZdr.Gate.Proof.Extra.KernelStop.lookup_wait) lookup
  have submit {t : LinuxUser.Socket} (now : (k.modifySocket sid edit).socket? id = some t) (good : t.vsockState?.any test = true) :
      ((k.modifySocket sid edit).sockets.waitSocket? k.openFiles fd).any (fun sock => sock.vsockState?.any test) = true := by
    apply (Option.any_eq_true _ _).mpr
    refine ⟨t,?_,good⟩
    change (k.modifySocket sid edit).sockets.socket? id = some t at now
    simp only [SocketTable.waitSocket?,opened,Option.bind_eq_bind,Option.bind_some,allowed,kind]
    simp [guard,now]
  by_cases same : sid = id
  · exact submit (by simp only [lookup_modify,same,ite_true,row,Option.map_some]) (preserves sock test connected prior)
  · exact submit (by simpa only [lookup_modify,same,ite_false] using row) prior

private theorem modify {k : KernelData} (id : SocketId) (edit : LinuxUser.Socket → LinuxUser.Socket)
    (failed : ∀ sock p e, (edit sock).vsockState? = some (.failed p e) → sock.vsockState? = some (.failed p e))
    (test : ∀ (sock : LinuxUser.Socket) (p : LinuxUser.Socket.VsockState → Bool),
      (∀ a q, p (.connected a q) = true) → sock.vsockState?.any p = true → (edit sock).vsockState?.any p = true) :
    VsockFrame id k (k.modifySocket id edit) := by
  refine ⟨IoRows.same,rfl,fun j ne => ?_,fun j => ?_,?_,?_,fun j f h => ⟨f,h,rfl,.inl rfl⟩,fun _ h => h,fun _ h => h⟩
  · simp only [lookup_modify,Ne.symm ne,ite_false]
  · rw [lookup_modify]; split <;> simp
  · intro j t row
    rw [lookup_modify] at row
    split at row
    · obtain ⟨old,seen,rfl⟩ := Option.map_eq_some_iff.mp row
      exact ⟨old,seen,failed old⟩
    · exact ⟨t,row,fun _ _ h => h⟩
  · intro v valid
    cases v with
    | connect fd => exact waitTest test fd _ (fun _ _ => rfl) valid
    | send it | receive it =>
      simp only [SocketTable.socketWaitValid,Bool.and_eq_true] at valid ⊢
      exact ⟨valid.1,waitTest test it.file _ (fun _ _ => rfl) valid.2⟩

theorem connected {k : KernelData} (id : SocketId) (peer q) :
    VsockFrame id k (k.modifySocket id ({· with protocolState := .vsock (.connected peer q)})) :=
  modify id _ (fun _ _ _ => nofun) (fun _ _ accepts _ => accepts _ _)

theorem reply {k u id raw} (frame : VsockFrame id k u) (only : OnlyVsockSockets k)
    (opened : ∃ f, Quiet.rawFile? k raw = some f ∧ f.target = .socket id) :
    IoRows k u ∧ IoSockets raw k u ∧ IoDescriptions k u := by
  obtain ⟨f,found,kind⟩ := opened
  refine ⟨frame.rows,⟨frame.next,fun j other => frame.others j (fun eq => other f found (eq ▸ kind)),
    frame.present,frame.errors,?_⟩,⟨frame.kept,?_,frame.pipes⟩⟩
  · intro w valid
    obtain ⟨v,rfl⟩ := wait_vsock only valid
    exact frame.waits _ valid
  · intro j g hit none0
    rw [frame.absent j none0] at hit
    contradiction

end VsockFrame
end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
