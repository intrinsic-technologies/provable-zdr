import ProvableZdr.Gate.Contracts.CallSetup.Sec1TagGuard
import ProvableZdr.Gate.Contracts.CallSetup.PointWordCallers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The tested encoding byte is outside every stack store between the conditional
branch and the SEC1 CALL. The six final register moves leave memory intact. -/
theorem sec1_tag_at_call_on {h s w} (transfers : PriorTransfers h) (session : Receive.LoadSessionIn h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401efb) :
    Control.gateByte s 0x4510c0 = some 4 := by
  let p := Receive.loadPeerPath
  let F (_ : Nat) (t : KernelState) := Control.gateByte t 0x4510c0 = some 4
  have rows : ∀ j : Fin p.steps, 0 < j.val → (p.pc j.val).toNat ∈
      abiRegisterMoves.map RegisterMove.pc ++ localStores04.map DispatcherStore.pc := by decide +kernel
  refine (field_of_path_steps_when (fun g => PriorTransfers g ∧ Receive.LoadSessionIn g)
    (fun {g e} (q : PriorTransfers (g ++ [e]) ∧ Receive.LoadSessionIn (g ++ [e])) =>
      (⟨PriorTransfers.prefix q.1,Receive.LoadSessionIn.prefix q.2⟩ : PriorTransfers g ∧ Receive.LoadSessionIn g)) (fun q prior => Receive.load_peer_incoming_on q.1 prior) 0 F (by decide +kernel)
    (fun view old => (Receive.byte_view view _).trans old) ?_ ⟨transfers,session⟩ inv (k := p.steps) (by decide +kernel)
    (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc.trans (by decide +kernel)⟩).2
  intro j _ h t w i u es q prior active atRow prev step
  have facts : PriorTransfers h ∧ Receive.LoadSessionIn h := q
  have m := prior.endpoint.refined.machine
  by_cases zero : j.val = 0
  · have first : t.RIP = 0x401dd2 := atRow.trans (zero ▸ (by decide +kernel : p.pc 0 = 0x401dd2))
    have seen := sec1_tag_at_load_on facts.1 prior active first (Receive.LoadSessionIn.here facts.2 prior active first)
    have ext : u.external = t.external := by
      apply Receive.register_step_frame m active first step [0x4c,0x8d,0xb3,0x80,0x30,0,0]
        (StepEffectAt.of_model (lea_r64_effect_step _ 0x4c (by decide) 6 (.base 3 (.d32 0x3080))
          (by decide) (by decide) (by decide)) _ _)
        (StepExactAt.of_model (lea_r64_effect_exact _ 0x4c (by decide) 6 (.base 3 (.d32 0x3080))
          (by decide) (by decide) (by decide)) _ _)
      · exact first
      · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x1dd2 7 <;> decide +kernel
      all_goals first | rfl | decide +kernel
    exact ⟨by unfold KernelTables; rw [ext],by simpa only [F,Control.gateByte,ext] using seen⟩
  · have pos : 0 < j.val := by omega
    have seen := prev pos
    rcases List.mem_append.mp (rows j pos) with mov | store
    · obtain ⟨row,mem,eq⟩ := List.mem_map.mp mov
      obtain ⟨tabs,ext,_,_⟩ := Receive.move_keeps m active row mem ((congrArg BitVec.toNat atRow).trans eq.symm) step
      exact ⟨tabs,by simpa only [F,Control.gateByte,ext] using seen⟩
    · obtain ⟨row,mem,eq⟩ := List.mem_map.mp store
      have listed : row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := List.mem_map_of_mem
        (by simp [dispatcherLocalStores,mem])
      obtain ⟨tabs,keep⟩ := Receive.store_keeps_window m active row ((congrArg BitVec.toNat atRow).trans eq.symm)
        listed (lo := 0x4510c0-0x4479d0) (len := 1) (.inl (Nat.le_trans row.locals (by decide))) step
      exact ⟨tabs,(keep 0 (by decide)).trans seen⟩

theorem sec1_tag_at_call (coverage : GateTransferCoverage) (session : Receive.LoadSession) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401efb) :
    Control.gateByte s 0x4510c0 = some 4 :=
  sec1_tag_at_call_on (coverage.prior inv) (session.into h) inv sel pc

/-- `sec1_callers_of_session` at one history, from its transfers and its LOAD session. -/
theorem sec1_callers_at_on {h} (transfers : PriorTransfers h) (session : Receive.LoadSessionIn h)
    (direction : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401efb → s.RFLAGS.DF = 0) :
    Sec1CallersAt h :=
  sec1_callers_at_of_tag_on transfers session (fun inv sel pc =>
    ⟨direction inv sel pc,sec1_tag_at_call_on transfers session inv sel pc⟩)

theorem sec1_callers_of_session (coverage : GateTransferCoverage) (session : Receive.LoadSession)
    (direction : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401efb → s.RFLAGS.DF = 0) :
    Sec1Callers :=
  sec1_callers_of_tag coverage session (fun inv sel pc =>
    ⟨direction inv sel pc,sec1_tag_at_call coverage session inv sel pc⟩)

end ProvableZdr.Gate.Proof.CallSetup
