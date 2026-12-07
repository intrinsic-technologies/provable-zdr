import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.ConnA
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CarriedStorage

/-! # `boot::connect` result, epilogue and return (0x400547..0x40055b) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

theorem conn_547 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400547)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400547
  have mv := R.moved selU
  have holds := (F400510.row400547.step R.m R.active ip R.step).1
  have wa : u.regValue .rax = s.regValue .rax >>> 63 := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400547 R.inv R.active atPC R.step r hr
  have lsb : (s.regValue .rax >>> 63).getLsbD 0 = (s.regValue .rax).msb := by
    simp [BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip, wa,
    keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨id, fd, res⟩ := row
  have code : ∀ x : BitVec 64, ConnectCode (x >>> 63) := by
    intro x
    have bound : x.toNat < 2^64 := x.isLt
    have bit : (x >>> 63).toNat = 0 ∨ (x >>> 63).toNat = 1 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    exact bit.elim (fun zero => Or.inl (BitVec.eq_of_toNat_eq zero))
      (fun one => Or.inr (BitVec.eq_of_toNat_eq one))
  refine ⟨id, mv.sockFd fd, fun z => ?_, code _⟩
  have z' : (s.regValue .rax).msb = false := by rw [← lsb]; simpa using z
  obtain ⟨st, peer⟩ := res z'
  exact ⟨mv.stage _ st, mv.connectPeer peer⟩

theorem conn_54b (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40054b)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨rr, ⟨_, k⟩, ⟨_, _, _, _, dest⟩⟩ := F400510.step40054b R.inv R.active ip R.step
  have rip : u.RIP = 0x400552 := by
    rcases dest with d | ⟨f, e, _⟩
    · exact d
    · cases e
  have selU := selected_of_runRow R.active rr
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40054b R.inv R.active atPC R.step r hr
  refine bootRow_connect ((callers_keep k).trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip,
    keep .rbx (by decide), keep .rax (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨id, fd, res, code⟩ := row
  refine ⟨?_, code⟩
  intro z
  obtain ⟨st, peer⟩ := res z
  exact ⟨id, mv.stage _ st, mv.sockFd fd, mv.connectPeer peer⟩

theorem conn_54d (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40054d) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨_, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step40054d
  have holds := (F400510.row40054d.step R.m R.active ip R.step).1
  have wa : u.regValue .rax = ((0x1 : BitVec 32)).setWidth 64 := holds.writes
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow
  simp only [capture_rip, capture_get, rip, wa]
  simp [ConnectCode]

theorem conn_552 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400552)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400552
  have mv := R.moved selU
  have holds := (F400510.row400552.step R.m R.active ip R.step).1
  have wd : u.regValue .rdx = s.regValue .rbx := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400552 R.inv R.active atPC R.step r hr
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip, wd,
    keep .rax (by decide)] at row ⊢
  simp at row ⊢
  refine ⟨?_, row.2⟩
  intro z
  obtain ⟨id, st, fd, peer⟩ := row.1 z
  exact ⟨id, mv.stage _ st, mv.sockFd fd, mv.connectPeer peer⟩

/-- The epilogue keeps `rax` and `rdx`. -/
theorem conn_epi (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a])
    (atPC : s.RIP.toNat = 0x400555 ∨ s.RIP.toNat = 0x400559 ∨ s.RIP.toNat = 0x40055a)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have step := fun (pc nx d : BitVec 64) (ip : s.RIP = pc)
      (spec : StepSpec pc (.ord (.add d) (.fall nx))) => fall_add R.inv R.active ip R.step spec
  obtain ⟨⟨selU, rip, cs'⟩, rax, rdx⟩ : (Control.selected u ∧ (u.RIP.toNat = 0x400559 ∨
      u.RIP.toNat = 0x40055a ∨ u.RIP.toNat = 0x40055b) ∧ callers (h ++ [edge s i u es]) = callers h) ∧
      u.regValue .rax = s.regValue .rax ∧ u.regValue .rdx = s.regValue .rdx := by
    rcases atPC with pc | pc | pc
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step400555
      have k := Sub.Kept.RegRows.R400510.reg400555 R.inv R.active pc R.step
      exact ⟨⟨a, .inl (by rw [b]; rfl), c⟩, k _ (by decide), k _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step400559
      have k := Sub.Kept.RegRows.R400510.reg400559 R.inv R.active pc R.step
      exact ⟨⟨a, .inr (.inl (by rw [b]; rfl)), c⟩, k _ (by decide), k _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step40055a
      have k := Sub.Kept.RegRows.R400510.reg40055a R.inv R.active pc R.step
      exact ⟨⟨a, .inr (.inr (by rw [b]; rfl)), c⟩, k _ (by decide), k _ (by decide)⟩
  have mv := R.moved selU
  have srow : ((s.regValue .rax).getLsbD 0 = false → ∃ id,
      ((if second then Stage.sessionConnected else Stage.connected) id).Holds h ∧
      SockFd s (s.regValue .rdx).toNat id ∧ ConnectPeer second s (s.regValue .rdx).toNat) ∧ ConnectCode (s.regValue .rax) := by
    unfold connectRow at row
    simp only [capture_rip, capture_get, reg_capture] at row
    rcases atPC with pc | pc | pc <;> (simp only [pc] at row; simpa using row)
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow
  simp only [capture_rip, capture_get, reg_capture, rax, rdx]
  have goal : ((s.regValue .rax).getLsbD 0 = false → ∃ id,
      ((if second then Stage.sessionConnected else Stage.connected) id).Holds (h ++ [edge s i u es]) ∧
      SockFd u (s.regValue .rdx).toNat id ∧ ConnectPeer second u (s.regValue .rdx).toNat) ∧ ConnectCode (s.regValue .rax) := by
    refine ⟨?_, srow.2⟩
    intro z
    obtain ⟨id, st, fd, peer⟩ := srow.1 z
    exact ⟨id, mv.stage _ st, mv.sockFd fd, mv.connectPeer peer⟩
  rcases rip with pc | pc | pc <;> (simp only [pc]; simpa using goal)

/-- The return to `gate_main` after the CALL at 0x400aa7 or 0x400ac9. -/
theorem conn_55b (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40055b)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := ret_to R.inv R.parts R.active ip F400510.step40055b R.step cs
    (by cases second <;> decide +kernel) (by cases second <;> decide)
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40055b R.inv R.active atPC R.step r hr
  refine bootRow_main cs' ?_
  unfold connectRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  unfold mainRow
  simp only [capture_rip, capture_get, reg_capture, rip, keep .rax (by decide), keep .rdx (by decide)]
  cases second
  · simp [connCaller]
    intro z
    obtain ⟨id, st, fd, peer⟩ := row.1 z
    exact ⟨id, mv.stage _ st, mv.sockFd fd, mv.peerFd (peer.1 rfl).1,
      LivePeerFd.transport (mv.fd _) mv.socks (peer.1 rfl).2⟩
  · simp [connCaller, reg32, capture_get, keep .rdx (by decide)]
    intro ok
    have zero : s.regValue .rax = 0 := row.2.resolve_right ok
    obtain ⟨id, st, fd, peer⟩ := row.1 (by rw [zero]; decide)
    obtain ⟨f, hit, eq⟩ := Option.bind_eq_some_iff.mp fd
    have target : f.target = .socket id := by
      change (match f.target with | .socket i => some i | _ => none) = some id at eq
      split at eq <;> simp_all
    have one := socketSlotOne R.parts.machine.fds.1 hit target
    have small : (s.regValue .rdx).toNat % 2^32 = (s.regValue .rdx).toNat := by rw [one]
    rw [small]
    exact ⟨id, mv.stage _ st, mv.sockFd fd,
      LivePeerFd.transport (mv.fd _) mv.socks (peer.2 rfl)⟩

end ProvableZdr.Gate.Proof.Boot.W2
