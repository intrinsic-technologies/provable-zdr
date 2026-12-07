import ProvableZdr.Gate.Proof.Machine.Extra.TransferReturn
import ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
import ProvableZdr.Gate.Contracts.Wire.ReceiveResult

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Wire

/-- Copying received bytes and consuming queue chunks can change backing and
socket state. The selected endpoint remains a live AF_VSOCK description. -/
structure ReceiveRows (k u : KernelData) (id : SocketId) : Prop where
  core : u = {k with backing := u.backing,sockets := u.sockets}
  endpoint : ∃ sock peer q, u.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q)

private theorem run_bind_error {α β : Type} {a : SysM α} {f : α → SysM β} {ctx : Context} {why : Stop}
    (h : (a >>= f).run ctx = .error why) :
    a.run ctx = .error why ∨ ∃ x mid, a.run ctx = .ok (x,mid) ∧ (f x).run mid = .error why := by
  rw [StateT.run_bind] at h
  cases e : a.run ctx with
  | error w => rw [e] at h; cases h; exact .inl rfl
  | ok p => obtain ⟨x,mid⟩ := p; rw [e] at h; exact .inr ⟨x,mid,rfl,h⟩

private theorem count_noGrow : FullCopy.NoGrow readCount := by
  unfold readCount
  repeat' first
    | with_reducible apply FullCopy.NoGrow.answer
    | with_reducible refine FullCopy.NoGrow.bind ?_ (fun _ => ?_)
    | (intro _ _ err; cases err <;> (intro _ _ _ _ h; cases h); done)
    | split

private theorem plain_stop {k : KernelData} {c : Context} {why : Stop} (quiet : Boot.QuietStop why)
    (noGrowth : ∀ sid start count left, why ≠ .input (.grewStack sid start count left)) : ReadStop k c why :=
  ⟨⟨quiet,fun _ _ _ _ eq => (noGrowth _ _ _ _ eq).elim⟩,fun _ _ _ _ eq => (noGrowth _ _ _ _ eq).elim⟩

private theorem rows_of_frame {k u : KernelData} {id sock peer q} (tables : sameExceptBacking k u)
    (hit : k.socket? id = some sock) (proto : sock.protocolState = .vsock (.connected peer q)) :
    ReceiveRows k u id :=
  ⟨by rw [tables],⟨sock,peer,q,by rw [tables]; exact hit,proto⟩⟩

/-- Writable BSS bytes of PID 1 have full `accessiblePrefix` in any kernel that selects PID 1's
space over the same backing. A copy of `ForkHistoryFdsPid1.accessiblePrefix_of_bss` (private there),
for a kernel whose current task is PID 1 but need not be `s.external`. -/
theorem bss_full {h s w} (inv : Invariant installed h s w) {k : KernelData} {sp : AddressSpace}
    (hsp : s.external.space? ⟨0⟩ = some sp) (selected : k.currentSpace? = some sp)
    (back : k.backing = s.external.backing) (addr len : Nat)
    (inBss : ∀ j < len, Pid1BssAddress (addr + j)) :
    sp.accessiblePrefix k.backing .write addr len = len := by
  by_cases empty : len = 0
  · subst len
    simp [AddressSpace.accessiblePrefix]
  have top : addr + len ≤ 0x554728 := by
    have last := inBss (len - 1) (by omega)
    unfold Pid1BssAddress at last
    omega
  have small : (BitVec.ofNat 64 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  let seg : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have layout := inv.endpoint.refined.machine.images
  have current : LinuxUserProofs.Memory.space k = sp := by
    simp [LinuxUserProofs.Memory.space, selected]
  rw [← current, ← small]
  apply VM.accessiblePrefix_of_accessible k (BitVec.ofNat 64 addr) len .Memory_Write (.inr rfl)
  · intro i before
    have ha := inBss i before
    let off := addr + i - 0x408000
    have inside : off < seg.memsz := by
      unfold Pid1BssAddress at ha; change addr + i - 0x408000 < 0x14c728; omega
    obtain ⟨here, m, p, atSpace, atByte, back', perms, _, _⟩ := layout.segment member inside
    cases Option.some.inj (hsp.symm.trans atSpace)
    have absolute : seg.vaddr + off = (BitVec.ofNat 64 addr).toNat + i := by
      rw [small]
      unfold Pid1BssAddress at ha; change 0x408000 + (addr + i - 0x408000) = _; omega
    rw [absolute] at atByte
    refine ⟨m, current ▸ atByte, ?_⟩
    have writable : m.permissions.write = true := by rw [perms]; dsimp [seg]; decide
    have anon := inv.endpoint.refined.machine.privateWrites.anonymous _ atSpace _ m atByte writable
    simp [AddressSpace.Mapping.pagePermissions, back', anon, perms, seg, AddressSpace.Permissions.allows,
      Machine.Platform.access, Loader.LoadSegment.permissions] <;> decide
  · change (BitVec.ofNat 64 addr).toNat + len ≤ 2 ^ 47
    omega
  · intro a p offset located
    rw [current] at located
    rw [back]
    exact (inv.endpoint.refined.machine.backingPages _ hsp).allocated _ _ (VM.location_backing_page located)

/-- A nonempty queue that returns copies into PID 1's buffers and keeps the live socket. -/
theorem receive_queue_rows {k : KernelData} {it id sock peer q t sp out last} (c : Context) (source : c.kernel = k)
    (connected : Connected c it id sock peer q) (resuming : Bool) (opened : (!resuming && q.closing) = false)
    (canRead : (!resuming && sock.shutdown.read) = false) (remaining : it.remaining ≠ 0)
    (data : q.received.isEmpty = false) (pages : WriterPages k) (row : k.currentTask? = some t)
    (pidSpace : t.space = ⟨0⟩) (space : k.currentSpace? = some sp) (growth : c.failedGrowths ≠ none)
    (ran : (Socket.Vsock.receive it resuming).run c = .ok (out,last)) :
    ReceiveRows k last.kernel id ∧ last.failedGrowths ≠ none ∧ last.answers.length ≤ c.answers.length := by
  subst source
  rcases receive_queue_cases connected resuming opened canRead remaining data ran with
    ⟨w,rest,copied,_⟩ | ⟨cp,w,rest,fault,_⟩
  · cases copied with
    | @copy _ _ _ later _ _ short answers copy =>
      have frame := WriteStep.scatter pages row pidSpace space it.buffers
        (q.received.take (min it.remaining q.received.length)) (min it.remaining q.received.length)
        {c with answers := later} rfl growth
      rw [copy] at frame
      try dsimp only at frame
      refine ⟨⟨?_,?_⟩,frame.growth,?_⟩
      · change queuedState _ id peer q _ = _
        unfold queuedState KernelData.modifySocket
        rw [frame.tables]
      · obtain ⟨sock',_,_,hit,_⟩ := (rows_of_frame frame.tables connected.socket connected.connection).endpoint
        refine ⟨{sock' with protocolState := .vsock (.connected peer {q with received := q.received.drop (min it.remaining q.received.length)})},peer,_,?_,rfl⟩
        change ((_ : KernelData).sockets.modify id _).socket? id = _
        exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ConnectRetry
          ProvableZdr.Gate.Proof.Extra.KernelStop.at_modified) _ hit _
      · -- `frame.length` is already against `{c with answers := later}`.
        have := frame.length
        dsimp only at this ⊢
        rw [answers]
        simp only [List.length_cons]
        omega
  · cases fault with
    | @fault _ _ _ later _ _ short zero failed =>
      have frame := WriteStep.scatter pages row pidSpace space it.buffers
        (q.received.take (min it.remaining q.received.length)) 0 {c with answers := later} rfl growth
      rw [failed] at frame
      try dsimp only at frame
      refine ⟨rows_of_frame frame.tables connected.socket connected.connection,frame.growth,?_⟩
      have := frame.length
      dsimp only at this ⊢
      rw [zero]
      simp only [List.length_cons]
      omega

/-- A nonempty queue copies into one writable buffer of PID 1. The copy keeps the live socket. A
failure is a copy stop that never asks for stack growth: the buffer is writable throughout, so a
copy stopped after its first byte and short of its end is the environment's fault, never a gap. -/
theorem receive_queue_walk {k : KernelData} {it id sock peer q t sp a} (c : Context) (source : c.kernel = k)
    (connected : Connected c it id sock peer q) (resuming : Bool) (opened : (!resuming && q.closing) = false)
    (canRead : (!resuming && sock.shutdown.read) = false) (remaining : it.remaining ≠ 0)
    (data : q.received.isEmpty = false) (pages : WriterPages k) (row : k.currentTask? = some t)
    (pidSpace : t.space = ⟨0⟩) (space : k.currentSpace? = some sp) (growth : c.failedGrowths ≠ none)
    (single : it.buffers = [⟨a,it.remaining⟩]) (fits : a + it.remaining ≤ Memory.Range.taskSize)
    (access : ∀ n ≤ it.remaining, sp.accessiblePrefix k.backing .write a n = n) :
    match (Socket.Vsock.receive it resuming).run c with
    | .error why => ReadStop k c why ∧ ∀ sid start count left, why ≠ .input (.grewStack sid start count left)
    | .ok (_,last) => ReceiveRows k last.kernel id ∧ last.failedGrowths ≠ none ∧
        last.answers.length ≤ c.answers.length := by
  subst source
  have area : c.kernel.space? t.space = some sp := by
    simpa only [KernelData.currentSpace?,row,Option.bind_some] using space
  have past := write_no_past_end pages.anonymous
  have nonempty : q.received ≠ [] := List.isEmpty_eq_false_iff.mp data
  have queued : 0 < q.received.length := List.length_pos_iff.mpr nonempty
  have small : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    change a + it.remaining ≤ 2 ^ 47 - 4096 at fits
    omega
  cases ran : (Socket.Vsock.receive it resuming).run c with
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    exact receive_queue_rows c rfl connected resuming opened canRead remaining data pages row pidSpace space growth ran
  | error why =>
    show ReadStop c.kernel c why ∧ _
    have body := ran
    unfold Socket.Vsock.receive at body
    change (vsockHeld it.file >>= _).run c = _ at body
    rw [StateT.run_bind,connected.held,ok_bind] at body
    simp only [opened,canRead,Bool.false_or,beq_eq_false_iff_ne.mpr remaining,data,Bool.false_eq_true,
      ↓reduceIte] at body
    rcases run_bind_error body with counted | ⟨copied,m1,counted,body⟩
    · have h := WriteStep.countStep c.kernel c rfl growth
      rw [counted] at h
      exact ⟨h,count_noGrow c why counted⟩
    obtain ⟨later,answers,rfl⟩ := readCount_run counted
    have packet : c.answers ≠ [] := by rw [answers]; exact List.cons_ne_nil _ _
    have lift {why'} (stop : ReadStop c.kernel {c with answers := later} why') : ReadStop c.kernel c why' :=
      ⟨stop.toCopyStop,fun _ _ _ _ _ => packet⟩
    have bytesLen : (q.received.take (min it.remaining q.received.length)).length = (min it.remaining q.received.length) := by
      simp only [List.length_take]; omega
    have bytesNe : q.received.take (min it.remaining q.received.length) ≠ [] := by
      intro e; rw [e] at bytesLen; simp only [List.length_nil] at bytesLen; omega
    -- lean-x86: `if copied > count then throw …` inlines the rest of the body in both arms.
    split at body
    · rcases run_bind_error body with over | ⟨_,_,thrown,_⟩
      · cases over
        exact ⟨plain_stop (.input _) (fun _ _ _ _ eq => by cases eq),fun _ _ _ _ eq => by cases eq⟩
      · cases thrown
    rename_i notOver
    have within : copied ≤ (min it.remaining q.received.length) := by omega
    rw [single] at body
    rcases run_bind_error body with scattered | ⟨ended,m3,scattered,body⟩
    · have h := WriteStep.scatter pages row pidSpace space [⟨a,it.remaining⟩] (q.received.take (min it.remaining q.received.length)) copied
        {c with answers := later} rfl growth
      rw [scattered] at h
      refine ⟨lift h,?_⟩
      rw [FullCopy.scatter_single bytesNe (by rw [bytesLen]; exact Nat.min_le_left ..)] at scattered
      have full := FullCopy.ended_full (c := {c with answers := later}) (addr := BitVec.ofNat 64 a)
        (bytes := q.received.take (min it.remaining q.received.length)) (n := min copied (q.received.take (min it.remaining q.received.length)).length) row area space
        (by rw [small,bytesLen]; have := Nat.min_le_left it.remaining q.received.length; omega)
        (by first | exact past _ _ | (rw [pidSpace]; exact past _ _) | (rw [← pidSpace]; exact past _ _))
        (by rw [small,bytesLen]; exact access _ (Nat.min_le_left ..)) growth
      rw [scattered] at full
      exact full
    have ending : copied ≠ 0 → copied < (min it.remaining q.received.length) → ended = .environmentFault := by
      intro nz lt
      rw [FullCopy.scatter_single bytesNe (by rw [bytesLen]; exact Nat.min_le_left ..)] at scattered
      have full := FullCopy.ended_full (c := {c with answers := later}) (addr := BitVec.ofNat 64 a)
        (bytes := q.received.take (min it.remaining q.received.length)) (n := min copied (q.received.take (min it.remaining q.received.length)).length) row area space
        (by rw [small,bytesLen]; have := Nat.min_le_left it.remaining q.received.length; omega)
        (by first | exact past _ _ | (rw [pidSpace]; exact past _ _) | (rw [← pidSpace]; exact past _ _))
        (by rw [small,bytesLen]; exact access _ (Nat.min_le_left ..)) growth
      rw [scattered] at full
      rw [bytesLen,Nat.min_eq_left within] at full
      exact full nz lt
    split at body
    · rcases run_bind_error body with stored | ⟨_,_,_,body⟩
      · cases stored
      · cases body
    · rename_i notAll
      have lt : copied < (min it.remaining q.received.length) := by
        have : copied ≠ (min it.remaining q.received.length) := by simpa using notAll
        omega
      -- The fault tail is a nested `if`: an environment fault, else a gap, else the zero-byte return.
      split at body
      · rename_i nz
        have nz : copied ≠ 0 := by simpa using nz
        rw [ending nz lt] at body
        split at body
        · rcases run_bind_error body with env | ⟨_,_,okEnv,_⟩
          · cases env
            exact ⟨plain_stop (.environment _) (fun _ _ _ _ eq => by cases eq),fun _ _ _ _ eq => by cases eq⟩
          · first | cases okEnv | simp at okEnv
        · rename_i notEnv
          exact absurd (by decide) notEnv
      · split at body <;> cases body

/-- Queued data returns an ordinary count or a modeled error at byte zero. -/
theorem receive_queue_ordinary {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (remaining : it.remaining ≠ 0) (nonempty : q.received.isEmpty = false)
    (bound : it.completed + it.remaining ≤ Files.maxRwCount)
    (ran : (Socket.Vsock.receive it true).run ctx = .ok (out,after)) :
    ∃ value, out = .returns value ∧ Errno.restartCode? value = none := by
  have ordinary (n : Nat) (small : n ≤ it.completed + it.remaining) : Errno.restartCode? (BitVec.ofNat 64 n) = none := by
    apply VM.restartCode?_eq_none_of_lt
    change it.completed + it.remaining ≤ 0x7ffff000 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases receive_queue_cases connected true rfl rfl remaining nonempty ran with
    ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact ⟨_,rfl,ordinary _ (by have := Nat.min_le_left it.remaining q.received.length; omega)⟩
  · exact ⟨_,rfl,by split <;> first | rfl | decide⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
