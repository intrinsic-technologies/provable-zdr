import ProvableZdr.Gate.Contracts.Wire.WriteCreditPacket
import ProvableZdr.Gate.Contracts.Wire.PublicWriteFailure

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message

/-- A single virtio packet propagates input refusals at either answer check. -/
theorem send_packet_input_stop_on_stream {ctx iter id sock peer q err} (conn : Connected ctx iter id sock peer q)
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32) (room : iter.remaining ≤ vsockMaxPacket)
    (positive : 0 < min iter.remaining q.sendSpace)
    (stopped : (readErrorAnswer? [.ENOMEM]).run ctx = .error (.input err) ∨
      ∃ allocated, (readErrorAnswer? [.ENOMEM]).run ctx = .ok (none,allocated) ∧
        (gather iter.buffers (min iter.remaining q.sendSpace)).run allocated = .error (.input err)) :
    (Vsock.send iter).run ctx = .error (.input err) := by
  have count : (min iter.remaining q.sendSpace + vsockMaxPacket - 1) / vsockMaxPacket = 1 := by
    unfold vsockMaxPacket at *; omega
  have small : min vsockMaxPacket (min iter.remaining q.sendSpace) = min iter.remaining q.sendSpace :=
    Nat.min_eq_right (Nat.le_trans (Nat.min_le_left ..) room)
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind,conn.held,ok_bind]
  rcases stopped with failed | ⟨allocated,alloc,failed⟩ <;>
    simp_all [anyPort_def,List.forIn_cons,Std.Legacy.Range.forIn_eq_forIn_range',StateT.run_bind,ok_bind] <;> rfl

/-- On the mapped first-write buffer the VSOCK gather accepts exactly an
explicit success or EFAULT (optionally naming segment 0), and preserves the kernel. -/
theorem mapped_gather_cases {k : KernelData} {sp addr n length} (answers : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length) (range : AddressSpace.isUserRange addr n = true)
    (full : sp.accessiblePrefix k.backing .read addr n = n) :
    let ctx : Context := ⟨k,answers,[],some [],cpu⟩
    let result := (gather [⟨addr,length⟩] n).run ctx
    (∃ bytes rest, answers = .ok :: rest ∧ result = .ok (some bytes,{ctx with answers := rest})) ∨
    (∃ rest, (answers = .error .EFAULT :: rest ∨ answers = .error .EFAULT :: .value 0 :: rest) ∧
      result = .ok (none,{ctx with answers := rest})) ∨
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧ result = .error (.input err)) := by
  dsimp only
  have other (xs : List Answer) := mapped_gather_other (k := k) (addr := addr) (length := length) (n := n) xs cpu selected positive room range full
  rcases answers with _ | ⟨a,rest⟩
  · exact .inr (.inr (other [] (fun _ => nofun) (fun _ => nofun)))
  · cases a with
    | ok => exact .inl ⟨_,rest,rfl,mapped_gather_success rest cpu selected positive room range full⟩
    | error e =>
      by_cases fault : e = Errno.EFAULT
      · subst fault
        have r := mapped_gather_fault (k := k) (addr := addr) (length := length) (n := n) rest cpu selected positive room range full
        rcases rest with _ | ⟨b,tail⟩
        · exact .inr (.inl ⟨[],.inl rfl,r⟩)
        · cases b with
          | value v =>
            rcases v with _ | v
            · exact .inr (.inl ⟨tail,.inr rfl,r⟩)
            · exact .inr (.inr ⟨.invalid,.inr rfl,r⟩)
          | _ => exact .inr (.inl ⟨_,.inl rfl,r⟩)
      · exact .inr (.inr (other _ (fun _ => nofun) (fun _ eq => fault (by cases eq; rfl))))
    | _ => exact .inr (.inr (other _ (fun _ => nofun) (fun _ => nofun)))

theorem frame_gather_cases {k : KernelData} {sp n length} (answers : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length) (small : length ≤ 13889)
    (full : sp.accessiblePrefix k.backing .read 0x5510e1 n = n) :
    let ctx : Context := ⟨k,answers,[],some [],cpu⟩
    let result := (gather [⟨0x5510e1,length⟩] n).run ctx
    (∃ bytes rest, answers = .ok :: rest ∧ result = .ok (some bytes,{ctx with answers := rest})) ∨
    (∃ rest, (answers = .error .EFAULT :: rest ∨ answers = .error .EFAULT :: .value 0 :: rest) ∧
      result = .ok (none,{ctx with answers := rest})) ∨
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧ result = .error (.input err)) :=
  mapped_gather_cases answers cpu selected positive room (frame_range (by omega)) full

end ProvableZdr.Gate.Contracts.Wire
