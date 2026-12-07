import ProvableZdr.Gate.Contracts.CallSetup.AtCryptoContinuation
import ProvableZdr.Gate.Contracts.CallSetup.CryptoReturnHistory
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.Receive.LoadPeer
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Contracts.CallSetup.LateFacts

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P03

private noncomputable def decodeRows : List FastEffectSite := [
  row401dd2,row401dd9,row401de1,row401ded,row401df9,row401e05,row401e11,
  row401e1d,row401e29,row401e35,row401e41,row401e49,row401e55,row401e5d,
  row401e69,row401e75,row401e81,row401e8d,row401e99,row401ea5,row401eb1,
  row401ebd,row401ec9,row401ed1,row401ed9,row401ee1,row401ee9,row401eee,
  row401ef4]

private theorem decodeListed : ∀ j : Fin Receive.loadPeerPath.steps,
    Receive.loadPeerPath.pc j.val ∈ decodeRows.map FastEffectSite.pc := by decide +kernel

private theorem preservesBase (row : FastEffectSite) (mem : row ∈ decodeRows) (t : KernelState) :
    Component.reg 3 ∉ (row.effect t).components := by
  simp only [decodeRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (change Component.reg 3 ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg 3 ∉ [Component.reg _,.rip]; decide)

/-- The LOAD argument stores and moves leave the session base in RBX at the SEC1 CALL. -/
theorem sec1CallerSession (cover : GateTransferCoverage) (base : Receive.LoadSession) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401efb) :
    s.regValue .rbx = 0x44e040 := by
  refine (field_of_path_steps (Receive.load_peer_incoming cover) 0 (fun _ t => t.regValue .rbx = 0x44e040)
    (by decide +kernel) (fun view old => (Receive.register_view view _).trans old) ?_
    inv (k := 29) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩).2
  intro j _ h t w i u es prior sel ip prev run
  obtain ⟨row,listed,loc⟩ := List.mem_map.mp (decodeListed j)
  obtain ⟨hold,_,ext⟩ := row.step prior.endpoint.refined.machine sel (ip.trans loc.symm) run
  have same : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (preservesBase row listed _) rfl
  refine ⟨by unfold KernelTables; rw [ext],same.trans ?_⟩
  by_cases first : j.val = 0
  · exact base prior sel (ip.trans (first ▸ (show Receive.loadPeerPath.pc 0 = 0x401dd2 by decide)))
  · exact prev (by omega)

/-- Returning from the SEC1 decoder restores the archived caller's RBX. The
machine control invariant supplies the certificate for this particular CALL. -/
theorem sec1ReturnSession (cover : GateTransferCoverage) (base : Receive.LoadSession)
    {h s i u es w} (live : Control.LiveCrypto h s) (sel : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (pc : u.RIP = 0x401f00) :
    u.regValue .rbx = 0x44e040 := by
  obtain ⟨_,e,_,_,ret,_,_,prior,call,atRet,_,saved⟩ :=
    cryptoReturnHistory live sel step after (by rw [pc]; decide) (by rw [pc]; decide)
  have retPC : ret = 0x401f00 := atRet.symm.trans (congrArg BitVec.toNat pc)
  have measured : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x401f00 → row.1 = 0x401efb := by decide +kernel
  have source := measured _ call.call retPC
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have user : Control.selected e.before := ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
  exact (saved .rbx (by decide)).trans (sec1CallerSession cover base prior user (BitVec.toNat_inj.mp source))

set_option maxRecDepth 32768 in
private theorem noDecodeReturnRow :
    All.allEntries.all (fun row => !(rowTargets row.1 row.2).contains 0x401f00) = true := by decide +kernel

/-- Any visible context at the SEC1 continuation has the session base, including
contexts parked or resumed between the hardware return and the next gate instruction. -/
theorem sec1ContinuationSession (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w} (frames : FramesAt h) (inv : Invariant installed h s w)
    (ctx : Machine.ThreadContext) (found : Control.scrubContext s = some ctx) (pc : ctx.RIP = 0x401f00) :
    ctx.get .rbx = 0x44e040 := by
  refine atCryptoContinuation (pc := 0x401efb) (dst := 0x1017d0) (fun c => c.get .rbx = 0x44e040)
    rmi sb handlers ?_ (by decide) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (fun live sel step after pos => sec1ReturnSession cover base live sel.1 step after pos)
    frames inv ctx found pc
  · intro row mem
    simpa using List.all_eq_true.mp noDecodeReturnRow row mem
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f00) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem


/-- The LOAD session base at the SEC1 argument walk's entry, at an earlier state with `Q`. -/
abbrev SessionWhen (Q : List Edge → Prop) : Prop :=
  ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401dd2 →
    s.regValue .rbx = 0x44e040

theorem sec1CallerSession_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q) {h s w}
    (q : Q h) (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401efb) :
    s.regValue .rbx = 0x44e040 := by
  refine (field_of_path_steps_when Q (fun q => L.trunc q)
    (fun q prior => Receive.load_peer_incoming_on (L.past q).transfers prior) 0
    (fun _ t => t.regValue .rbx = 0x44e040)
    (by decide +kernel) (fun view old => (Receive.register_view view _).trans old) ?_
    q inv (k := 29) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩).2
  intro j _ h t w i u es qt prior sel ip prev run
  obtain ⟨row,listed,loc⟩ := List.mem_map.mp (decodeListed j)
  obtain ⟨hold,_,ext⟩ := row.step prior.endpoint.refined.machine sel (ip.trans loc.symm) run
  have same : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (preservesBase row listed _) rfl
  refine ⟨by unfold KernelTables; rw [ext],same.trans ?_⟩
  by_cases first : j.val = 0
  · exact base qt prior sel (ip.trans (first ▸ (show Receive.loadPeerPath.pc 0 = 0x401dd2 by decide)))
  · exact prev (by omega)

theorem sec1ReturnSession_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    {h s i u es w} (q : Q (h ++ [⟨s,.run i,u,es⟩])) (live : Control.LiveCrypto h s)
    (sel : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (pc : u.RIP = 0x401f00) :
    u.regValue .rbx = 0x44e040 := by
  obtain ⟨_,e,_,_,ret,_,split,prior,call,atRet,_,saved⟩ :=
    cryptoReturnHistory live sel step after (by rw [pc]; decide) (by rw [pc]; decide)
  have retPC : ret = 0x401f00 := atRet.symm.trans (congrArg BitVec.toNat pc)
  have measured : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x401f00 → row.1 = 0x401efb := by decide +kernel
  have source := measured _ call.call retPC
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have user : Control.selected e.before := ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
  exact (saved .rbx (by decide)).trans
    (sec1CallerSession_when L base (L.cut (L.trunc q) split) prior user (BitVec.toNat_inj.mp source))

theorem sec1ContinuationSession_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w)
    (ctx : Machine.ThreadContext) (found : Control.scrubContext s = some ctx) (pc : ctx.RIP = 0x401f00) :
    ctx.get .rbx = 0x44e040 := by
  refine atCryptoContinuation_when (pc := 0x401efb) (dst := 0x1017d0) (fun c => c.get .rbx = 0x44e040)
    L handlers ?_ (by decide) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (fun q live sel step after pos => sec1ReturnSession_when L base q live sel.1 step after pos)
    q frames inv ctx found pc
  · intro row mem
    simpa using List.all_eq_true.mp noDecodeReturnRow row mem
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f00) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem

end ProvableZdr.Gate.Proof.CallSetup
