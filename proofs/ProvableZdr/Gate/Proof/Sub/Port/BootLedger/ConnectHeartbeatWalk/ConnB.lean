import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.ConnA

/-! # `boot::connect` builds the `sockaddr_vm` and calls `connect` (0x400525..0x400542) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}


theorem sockaddr_step {s u : KernelState} {A port k k' : Nat} (old : SockaddrPart s A port k)
    (keepOld : ∀ j < k, Control.gateByte u (A + j) = Control.gateByte s (A + j))
    (new : ∀ j, k ≤ j → j < k' → Control.gateByte u (A + j) = (sockaddrBytes port)[j]?) :
    SockaddrPart u A port k' := by
  intro j hj
  by_cases lt : j < k
  · rw [keepOld j lt]; exact old j lt
  · exact new j (by omega) hj

theorem conn_525 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400525)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400525
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf70 := rsp_at R.parts R.active atPC (by decide)
  obtain ⟨load, ext, keepB⟩ := store_facts F400510.row400525 R.m R.active ip R.step
    (A := s.regValue .rsp + 8) (v := (0x28 : BitVec 32)) rfl
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400525 R.inv R.active atPC R.step r hr
  have addr : (s.regValue .rsp + 8).toNat = 0x44bf70 + 8 := by rw [BitVec.toNat_add, rsp]; rfl
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsp (by decide), rsp] at row ⊢
  simp at row ⊢
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, _⟩ := row
  refine ⟨hb, ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩, ?_⟩
  intro j hj
  have byte := gateByte_load R.m R.active selU keepB load j (by omega) (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr] at byte
  rw [byte]
  have all : ∀ port, ∀ j < 4, some (storedByte (0x28 : BitVec 32) j) = (sockaddrBytes port)[j]? := by
    intro port j hj
    simp only [sockaddrBytes, List.getElem?_append]
    have : j < 4 := hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  exact all _ j hj

theorem conn_52d (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40052d)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step40052d
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf70 := rsp_at R.parts R.active atPC (by decide)
  obtain ⟨load, ext, keepB⟩ := store_facts F400510.row40052d R.m R.active ip R.step
    (A := s.regValue .rsp + 0xc) (v := (s.regValue .rbp).setWidth 32) rfl
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40052d R.inv R.active atPC R.step r hr
  have addr : (s.regValue .rsp + 0xc).toNat = 0x44bf70 + 12 := by rw [BitVec.toNat_add, rsp]; rfl
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsp (by decide), rsp] at row ⊢
  simp at row ⊢
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, part⟩ := row
  refine ⟨hb, ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩, ?_⟩
  apply sockaddr_step part
  · intro j hj
    exact gateByte_outside_single_mem R.m R.active ext (by omega) (by omega)
  · intro j lo hj
    have byte := gateByte_load R.m R.active selU keepB load (j - 4) (by omega) (by rw [addr]; omega) (by rw [addr]; omega)
    rw [addr, show 0x44bf70 + 12 + (j - 4) = 0x44bf70 + 8 + j by omega] at byte
    rw [byte]
    have v : ((s.regValue .rbp).setWidth 32).toNat = if second then 5000 else 9000 := by
      rw [BitVec.toNat_setWidth]; exact hb
    unfold storedByte
    rw [v]
    rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;>
      cases second <;> rfl

theorem conn_531 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400531)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400531
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf70 := rsp_at R.parts R.active atPC (by decide)
  obtain ⟨load, ext, keepB⟩ := store_facts F400510.row400531 R.m R.active ip R.step
    (A := s.regValue .rsp + 0x10) (v := (3 : BitVec 64)) rfl
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400531 R.inv R.active atPC R.step r hr
  have addr : (s.regValue .rsp + 0x10).toNat = 0x44bf70 + 16 := by rw [BitVec.toNat_add, rsp]; rfl
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsp (by decide), rsp] at row ⊢
  simp at row ⊢
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, part⟩ := row
  refine ⟨hb, ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩, ?_⟩
  apply sockaddr_step part
  · intro j hj
    exact gateByte_outside_single_mem R.m R.active ext (by omega) (by omega)
  · intro j lo hj
    have byte := gateByte_load R.m R.active selU keepB load (j - 8) (by omega) (by rw [addr]; omega) (by rw [addr]; omega)
    rw [addr, show 0x44bf70 + 16 + (j - 8) = 0x44bf70 + 8 + j by omega] at byte
    rw [byte]
    rcases (by omega : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem conn_53a (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40053a)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step40053a
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf70 := rsp_at R.parts R.active atPC (by decide)
  have ext := effect_same F400510.row40053a R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400510.row40053a.step R.m R.active ip R.step).1
  have wsi : u.regValue .rsi = s.regValue .rsp + 8 := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40053a R.inv R.active atPC R.step r hr
  have addr : (s.regValue .rsp + 8).toNat = 0x44bf70 + 8 := by rw [BitVec.toNat_add, rsp]; rfl
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip, wsi, addr,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsp (by decide), rsp] at row ⊢
  simp at row ⊢
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, part⟩ := row
  refine ⟨hb, ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩, fun j hj => ?_⟩
  rw [gateByte_of_ext ext]; exact part j hj

theorem conn_53f (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40053f)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step40053f
  have mv := R.moved selU
  have ext := effect_same F400510.row40053f R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400510.row40053f.step R.m R.active ip R.step).1
  have wdi : u.regValue .rdi = s.regValue .rbx := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40053f R.inv R.active atPC R.step r hr
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip, wdi,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsp (by decide),
    keep .rsi (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, part, rsi⟩ := row
  refine ⟨hb, ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩, fun j hj => ?_, rsi⟩
  rw [gateByte_of_ext ext]; exact part j hj

theorem conn_542 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400542)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, _, cs'⟩ := call_to R.inv R.active ip F400510.step400542 R.step
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf70 := rsp_at R.parts R.active atPC (by decide)
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400542 R.inv R.active atPC R.step r hr
  have mem := call_keeps R.m R.active (by rw [atPC]; decide +kernel) R.step rsp (by decide)
  rw [cs] at cs'
  refine bootRow_wrapper cs' ?_
  unfold connectRow at row
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rsp] at row
  simp at row
  obtain ⟨hb, ⟨id, st, fd, fresh⟩, part, rsi, rdi⟩ := row
  unfold wrapperRow
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, rip,
    keep .rbp (by decide), keep .rbx (by decide), keep .rsi (by decide), keep .rdi (by decide)]
  have part' : SockaddrPart u (s.regValue .rsi).toNat (if second then 5000 else 9000) 16 := by
    intro j hj
    rw [rsi, mem _ (by omega)]
    exact part j hj
  cases second <;> simp at hb part' st fd ⊢ <;>
    exact ⟨hb, id, mv.sockFd fd, rdi, fun _ => part', .inl ⟨mv.stage _ st, rfl, fresh.transport mv.socks⟩⟩

end ProvableZdr.Gate.Proof.Boot.W2
