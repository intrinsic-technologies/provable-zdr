import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.CertifiedRun
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Proof.Crypto.LateCallOfInv

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate Prelude LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess
open CallSetup Census

private theorem cryptoCallRows : ∀ row ∈ ReleasePC.cryptoCalls,
    gateCallLength row.1 = some 5 ∧ relativeBranchAt row.1 = some (BitVec.ofNat 64 row.2.1) ∧
    row.1 + 5 < 2 ^ 64 ∧
    ((0x4011b1 ≤ row.1 ∧ row.1 ≤ 0x4057e4) ∨ row.1 = 0x40659f) := by
  decide +kernel

/-- Copy of `Sub.Pid1OpenSites.Launch.Start.counter_encoding` (itself a copy of the private
`Sub.SealSite.counter_encoding`): `StartBase` reaches `HistoryInduction`. -/
private theorem counter_encoding (w : BitVec 64) :
    littleBytes 8 w.toNat = octets ((List.range 8).map (storedByte w)) := by
  let bytes := (List.range 8).map (storedByte w)
  have len : bytes.length = 8 := by simp [bytes]
  have decoded : bytes.foldr (fun b acc => acc*256+b.toNat) 0 = w.toNat := by
    let b := storedByte w
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = w.toNat
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    have cap := w.isLt
    omega
  simpa only [decoded] using Crypto.littleBytes_of_fold bytes len

/-- The direct call writes eight concrete bytes at one of the two known dispatcher stack depths. -/
private theorem crypto_push {h s w i u es} (inv : Invariant installed h s w)
    (user : gateUser s) (step : Engine.step P s (.run i) = .next u es)
    (site : ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat) :
    memory u pid1 (u.regValue .rsp).toNat 8 =
      some (octets (Hpke.be 8 (s.RIP.toNat + 5)).toList.reverse) ∧
    (u.regValue .rsp).toNat + 8 = (s.regValue .rsp).toNat := by
  obtain ⟨row, member, pc⟩ := site
  obtain ⟨direct, target, small, band⟩ := cryptoCallRows row member
  rw [pc] at direct target small band
  let m := inv.endpoint.refined.machine
  have ctx := Control.activeContext user.1 user.2
  have rsp : s.regValue .rsp = 0x4479d0 ∨ s.regValue .rsp = 0x4479b0 := by
    rcases band with main | nested
    · exact .inl (BitVec.eq_of_toNat_eq (m.dispatcher.stack _ ctx (.inl main)))
    · have ip : s.RIP = 0x40659f := BitVec.eq_of_toNat_eq nested
      exact .inr (BitVec.eq_of_toNat_eq (m.dispatcher.replySeal _ ctx ip).1)
  obtain ⟨_, _, _, sp, slot, _, ext, _⟩ := Receive.direct_call_with_slot m user direct target step
  have addr : u.regValue .rsp = pushAddr s := sp
  have lo : 0x408000 ≤ (pushAddr s).toNat := by
    rcases rsp with r | r <;> change 0x408000 ≤ (s.regValue .rsp - 8).toNat <;> rw [r] <;> decide
  have hi : (pushAddr s).toNat + 8 ≤ 0x554728 := by
    rcases rsp with r | r <;> change (s.regValue .rsp - 8).toNat + 8 ≤ 0x554728 <;> rw [r] <;> decide
  have noWrap : (pushAddr s).toNat + 8 = (s.regValue .rsp).toNat := by
    rcases rsp with r | r <;> change (s.regValue .rsp - 8).toNat + 8 = _ <;> rw [r] <;> decide
  have keep : u.external = {s.external with backing := u.external.backing} := by
    rw [show u.external.backing = _ from congrArg KernelData.backing ext]
    exact ext
  let f : CallFrame := ⟨⟨s, .run i, u, []⟩, 5⟩
  have saved : SlotSaved u f := pushed_slot_saved m user keep slot lo hi
  obtain ⟨ref, _, _⟩ := m.user user
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have htU : u.external.task? pid1 = some ref.task := by rw [keep]; exact ht
  have vmU : u.external.space? ref.task.space = some ref.space := by
    rw [keep]
    exact Option.get_mem ref.spacePresent
  have bytes : bytesAt u f.slot.toNat (littleBytes 8 f.continuation.toNat) := by
    rw [counter_encoding]
    apply Receive.bytesAt_of_observed_bytes htU vmU
    intro j
    have hj : j.val < 8 := by simpa [octets] using j.isLt
    have sum : (f.slot + BitVec.ofNat 64 j.val).toNat = f.slot.toNat + j.val := by
      change (pushAddr s + BitVec.ofNat 64 j.val).toNat = (pushAddr s).toNat + j.val
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    change Control.gateByte u (f.slot.toNat + j.val) =
      some (((List.range 8).map (storedByte f.continuation))[j.val]'(by simpa using hj))
    rw [List.getElem_map, List.getElem_range, ← sum]
    exact saved j.val hj
  have cont : f.continuation.toNat = s.RIP.toNat + 5 := by
    change (s.RIP + 5).toNat = _
    rw [BitVec.toNat_add, show (5 : BitVec 64).toNat = 5 from rfl]
    exact Nat.mod_eq_of_lt small
  have fslot : f.slot = pushAddr s := rfl
  refine ⟨?_, by rw [addr]; exact noWrap⟩
  change memory u pid1 (u.regValue .rsp).toNat 8 = some (littleBytes 8 (s.RIP.toNat + 5))
  simpa only [bytesAt, Crypto.littleBytes_size, fslot, ← addr, cont] using bytes


/-- The wrapper entered at a crypto entry PC. -/
private def wrapperOf (entry : Nat) : CryptoBridge.Wrapper :=
  if entry = 0x1019f0 then .secretKey
  else if entry = 0x101d10 then .publicKey
  else if entry = 0x1017d0 then .sec1
  else if entry = 0x1067c0 then .ecdh
  else if entry = 0x20001420 then .extract
  else if entry = 0x20001220 then .expand
  else if entry = 0x30001240 then .openGcm
  else .sealGcm

/-- Every crypto CALL row is a site of the wrapper at its target, and the target is that wrapper's entry. -/
private theorem callRows_wrapper : ∀ row ∈ ReleasePC.cryptoCalls,
    row.1 ∈ (Crypto.operation (wrapperOf row.2.1)).2.sites ∧
      row.2.1 = (Crypto.operation (wrapperOf row.2.1)).2.entry := by
  decide +kernel

/-- The image of the wrapper at a wrapper's entry PC is that wrapper's image. -/
private theorem wrapper_image (w' : CryptoBridge.Wrapper) (im : CryptoImage) (text : w'.text = im.text) :
    (Crypto.operation (wrapperOf (w'.text.base + w'.offset))).2.image = im := by
  have hb := congrArg (·.base) text
  cases w' <;> cases im <;> first | decide +kernel | (exfalso; revert hb; decide +kernel)


private theorem image_all : ∀ im, ImageCertificate im
  | .aesGcm => Crypto.aesGcmCertificate
  | .p256 => Crypto.p256Certificate
  | .hkdf => Crypto.hkdfCertificate

/-! ## A crypto CALL starts a live call -/

/-- **A crypto CALL edge `s → u` has `LiveCrypto (h ++ [e]) u`.** The certificate comes from
`Crypto.invocationFrom` with the wrapper's setup at the source `s` only (`Crypto.SetupFrom`). -/
private theorem liveCrypto_of_call (images : ∀ im, ImageCertificate im)
    {h s w i u es im ret} (inv : Invariant installed h s w)
    (setups : ∀ wr, Crypto.SetupFrom (Crypto.operation wr).2 h s)
    (call : CryptoCall im ⟨s, .run i, u, es⟩ ret) :
    Control.LiveCrypto (h ++ [⟨s, .run i, u, es⟩]) u := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  have row := callRows_wrapper _ call.call
  dsimp only at row
  obtain ⟨source, entry⟩ := row
  obtain ⟨w', wText, wEntry⟩ := call.image
  dsimp only at wEntry
  have himg := wrapper_image w' im wText
  rw [← wEntry] at himg
  subst himg
  obtain ⟨c⟩ := Crypto.invocationFrom (wrapperOf u.RIP.toNat) (setups _) (Crypto.contractOf _)
    inv.reached inv source call entry (images _)
  exact Control.LiveCrypto.start call c

private theorem callRows_direct : ∀ row ∈ ReleasePC.cryptoCalls,
    CallSetup.gateCallLength row.1 = some 5 ∧
      CallSetup.relativeBranchAt row.1 = some (BitVec.ofNat 64 row.2.1) ∧
      row.2.1 < 2 ^ 64 ∧ row.2.2 = row.1 + 5 ∧
      row.2.1 = (wrapperOf row.2.1).text.base + (wrapperOf row.2.1).offset := by
  decide +kernel

private theorem wrapper_text (w : CryptoBridge.Wrapper) : w.text = (Crypto.operation w).2.image.text := by
  cases w <;> rfl

/-- The measured instruction issues its direct call with the return word at the new stack pointer. -/
theorem cryptoCall_of_site {h s w i u es} (inv : Invariant installed h s w)
    (user : gateUser s) (step : Engine.step P s (.run i) = .next u es)
    (site : ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat) :
    ∃ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret := by
  obtain ⟨saved, stack⟩ := crypto_push inv user step site
  obtain ⟨⟨a, b, c⟩, mem, atRow⟩ := site
  have facts := callRows_direct _ mem
  dsimp only at facts atRow
  obtain ⟨direct, target, small, retEq, wEntry⟩ := facts
  rw [atRow] at direct target
  obtain ⟨ord, empty, _, dest, _⟩ :=
    Receive.direct_call_exec inv.endpoint.refined.machine user direct target step
  subst empty
  have uNat : u.RIP.toNat = b := by
    rw [dest]
    simp [Nat.mod_eq_of_lt small]
  refine ⟨(Crypto.operation (wrapperOf b)).2.image, c,
    { run := ⟨i, rfl, ord⟩, events := rfl, call := ?_, image := ?_, saved := ?_, stack := stack }⟩
  · show (s.RIP.toNat, u.RIP.toNat, c) ∈ ReleasePC.cryptoCalls
    rw [← atRow, uNat]
    exact mem
  · exact ⟨wrapperOf b, wrapper_text _, by show u.RIP.toNat = _; rw [uNat]; exact wEntry⟩
  · show memory u pid1 (u.regValue .rsp).toNat 8 = some (octets (Hpke.be 8 c).toList.reverse)
    rw [retEq, atRow]
    exact saved

/-- The wrapper setup at the source, execution contract and image certificate construct the
invocation before the successor is added to the archive. The setup uses the source's carried
facts (`SourceFacts`), not the history induction's projections. -/
theorem fresh_call_live {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (site : ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat) :
    Control.LiveCrypto (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨im,ret,call⟩ := cryptoCall_of_site inv on step site
  exact liveCrypto_of_call image_all inv (Crypto.LateCalls.setupFrom inv src) call

private theorem call_destinations : ∀ row ∈ ReleasePC.cryptoCalls,
    row.2.1 < 0x400000 ∨ 0x407000 ≤ row.2.1 := by decide +kernel

/-- A measured wrapper entry preserves the full parent machine control. -/
theorem fresh_call_machine {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (cut : CutArrival h s (.run i) u es w)
    (site : ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat) :
    Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨row,member,pc⟩ := site
  obtain ⟨direct,branch,small,_,_⟩ := callRows_direct row member
  rw [pc] at direct branch
  obtain ⟨_,rfl,after,ip,_⟩ := Receive.direct_call_exec inv.endpoint.refined.machine on direct branch step
  apply outside_run_machine inv src target on after step cut
  · have dest : u.RIP.toNat = row.2.1 := by rw [ip]; simp [Nat.mod_eq_of_lt small]
    exact dest ▸ call_destinations row member
  · exact fresh_call_live inv src on step ⟨row,member,pc⟩

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
