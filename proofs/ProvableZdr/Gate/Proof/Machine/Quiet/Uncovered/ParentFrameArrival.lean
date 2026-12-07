import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameKinds
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameRegs

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries

/-- Assemble the wire cut at the five frame CALLs. The send cut supplies the
frame and byte count. The compiled path fixes the buffer address and frame kind. -/
theorem frame_of_evidence {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (channel : ∃ ch : SessionFd, (u.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧ ch.live installed u ∧
      (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000)
    (fresh : w.tail = none ∧ (monAt installed h).sentBytes = 0)
    (authorized : ∀ f next, (monAt installed h).session.phase = .sending f next →
      ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  let e := Edge.mk s (.run i) u es
  obtain ⟨f,next,phase,bytes,count⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f next := by simpa only [quiet.2.2.2.2] using phase
  have ⟨owner,kind⟩ := frame_kinds inv src sel run on target prior bytes count
  have ⟨ext,buffer,_⟩ := frame_registers inv src sel run on target
  have ⟨b,j,reserve,record⟩ := authorized f next prior
  obtain ⟨ch,fd,live,active⟩ := channel
  have outs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    unfold vsockOut history
    rw [List.flatMap_append]
    simp [e,quiet.1]
  have ⟨mark,offRead,offWrite,offReturned,offSent,noScrub⟩ :=
    (show ∀ n ∈ ReleasePC.frameWrites, quietPC n = true ∧ n ∉ ReleasePC.readWrapper ∧
      n ∉ ReleasePC.writeWrapper ∧ n ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
      n ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ ¬ (ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack)
      by decide) _ target
  have site := siteAt_snoc_none (h := h) (e := e) (enterSite_none_of_quiet mark)
  constructor
  · intro header _ hit
    exact (show ∀ n ∈ ReleasePC.frameWrites, ∀ hd : Bool, n ∉ (if hd then
      [ReleasePC.headerLoop,ReleasePC.headerRead] else [ReleasePC.bodyLoop,ReleasePC.bodyRead]) by decide) _ target header hit |>.elim
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ _
    refine ⟨ch,f,next,b,j,phase,site ▸ owner,fun _ => kind,?_,?_,bytes,⟨fd,buffer,count⟩,live,?_,?_,?_⟩
    · simpa only [quiet.2.2.2.2] using fresh
    · have bound := Contracts.Wire.public_frame_bound reserve.public
      omega
    · change (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup ch.socket = _
      rw [outs]; exact active
    · simpa only [quiet.2.2.1] using reserve
    · simpa only [quiet.2.2.1] using record
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · exact fun _ _ hit => (offRead hit).elim
  · exact fun _ _ hit => (offWrite hit).elim
  · exact fun _ _ hit => (offReturned hit).elim
  · exact fun _ _ hit => (offSent hit).elim
  · exact fun _ lo hi => (noScrub ⟨lo,hi⟩).elim
  · exact fun _ => attested_of_run inv hist quiet (site ▸ id) (by simp only [memory,ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
