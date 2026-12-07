import ProvableZdr.Gate.Contracts.CallSetup.CryptoReturnHistory
import ProvableZdr.Gate.Contracts.CallSetup.ForwardSites
import ProvableZdr.Gate.Contracts.CallSetup.Scalar
import ProvableZdr.Gate.Contracts.CallSetup.ValidatorCopy

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 CryptoBridge

/-- Both P-256 validators return a length and payload at the same dispatcher stack
slot. Identify the measured source CALL and its first matching hardware return. -/
theorem validatorFirstReturn (k : ValidatorSite) (cover : GateTransferCoverage) {h s i u es w}
    (live : Control.LiveCrypto h s) (sel : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (inv : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (pc : u.RIP.toNat = k.continuation) :
    ∃ pre call body, h ++ [⟨s,.run i,u,es⟩] = pre ++ call :: body ∧
      call.before.RIP = k.caller ∧ CryptoCall .p256 call k.continuation ∧
      call.after.RIP.toNat = k.entry ∧ reg call.after .rcx = 0x447bb0 ∧
      (∀ e ∈ body, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = k.continuation ∧
        reg e.before .rsp = reg call.before .rsp)) ∧
      (ParentUser u ∧ u.RIP.toNat = k.continuation ∧ reg u .rsp = reg call.before .rsp) := by
  obtain ⟨pre,call,tail,im,ret,v,split,old,issued,address,_,_,inside,done⟩ :=
    cryptoFirstReturnHistory live sel step inv (by rw [pc]; cases k <;> decide) (by rw [pc]; cases k <;> decide)
  have cont : ret = k.continuation := address.symm.trans pc
  cases cont
  have table : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = k.continuation →
      row.1 = k.caller.toNat ∧ row.2.1 = k.entry := by cases k <;> decide +kernel
  obtain ⟨src,entry⟩ := table _ issued.call rfl
  change call.after.RIP.toNat = k.entry at entry
  have site : call.before.RIP = k.caller := BitVec.toNat_inj.mp src
  have image : im = .p256 := by
    have low : k.entry < 0x20000000 := by cases k <;> decide
    obtain ⟨wrapper,text,atPC⟩ := issued.image
    rw [entry,text] at atPC
    cases im with
    | p256 => rfl
    | aesGcm => change k.entry = 0x30000000 + wrapper.offset at atPC; omega
    | hkdf => change k.entry = 0x20000000 + wrapper.offset at atPC; omega
  subst im
  refine ⟨pre,call,tail ++ [⟨s,.run i,u,es⟩],by simp [split],site,issued,entry,?_,inside,done⟩
  cases k with
  | scalar => exact (scalar_frame old.endpoint.refined.machine issued site).output
  | peer =>
    have selected := CallSetup.active issued
    exact ((point_prefix_at_call .decode cover old selected src).registers old issued).output


theorem validatorFirstReturn_on (k : ValidatorSite) {h s i u es w} (transfers : PriorTransfers h)
    (live : Control.LiveCrypto h s) (sel : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (inv : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (pc : u.RIP.toNat = k.continuation) :
    ∃ pre call body, h ++ [⟨s,.run i,u,es⟩] = pre ++ call :: body ∧
      call.before.RIP = k.caller ∧ CryptoCall .p256 call k.continuation ∧
      call.after.RIP.toNat = k.entry ∧ reg call.after .rcx = 0x447bb0 ∧
      (∀ e ∈ body, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = k.continuation ∧
        reg e.before .rsp = reg call.before .rsp)) ∧
      (ParentUser u ∧ u.RIP.toNat = k.continuation ∧ reg u .rsp = reg call.before .rsp) := by
  obtain ⟨pre,call,tail,im,ret,v,split,old,issued,address,_,_,inside,done⟩ :=
    cryptoFirstReturnHistory live sel step inv (by rw [pc]; cases k <;> decide) (by rw [pc]; cases k <;> decide)
  have cont : ret = k.continuation := address.symm.trans pc
  cases cont
  have table : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = k.continuation →
      row.1 = k.caller.toNat ∧ row.2.1 = k.entry := by cases k <;> decide +kernel
  obtain ⟨src,entry⟩ := table _ issued.call rfl
  change call.after.RIP.toNat = k.entry at entry
  have site : call.before.RIP = k.caller := BitVec.toNat_inj.mp src
  have image : im = .p256 := by
    have low : k.entry < 0x20000000 := by cases k <;> decide
    obtain ⟨wrapper,text,atPC⟩ := issued.image
    rw [entry,text] at atPC
    cases im with
    | p256 => rfl
    | aesGcm => change k.entry = 0x30000000 + wrapper.offset at atPC; omega
    | hkdf => change k.entry = 0x20000000 + wrapper.offset at atPC; omega
  subst im
  refine ⟨pre,call,tail ++ [⟨s,.run i,u,es⟩],by simp [split],site,issued,entry,?_,inside,done⟩
  cases k with
  | scalar => exact (scalar_frame old.endpoint.refined.machine issued site).output
  | peer =>
    have selected := CallSetup.active issued
    have all : PriorTransfers (pre ++ call :: tail) := by
      rw [show pre ++ call :: tail = h by simp [split]]
      exact transfers
    exact ((point_prefix_at_call_on .decode (PriorTransfers.prefix all) old selected src).registers old issued).output

end ProvableZdr.Gate.Proof.CallSetup
