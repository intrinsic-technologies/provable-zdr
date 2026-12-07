import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostPath
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Compose

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs

theorem live_before (a : KernelState) : CallLive1 (First a) PanicDead InnerCall := by
  intro h w g w' e prior post old step
  obtain ⟨x,d,y,es⟩ := e
  obtain ⟨sel,p,pc,carries⟩ := old
  simp only at prior post sel pc carries step ⊢
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    cases p
    case p310 =>
      obtain ⟨row,stack,next⟩ := F406310.step406310 prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p312,next.1,
        fun E arg => (s310 arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p312 =>
      obtain ⟨row,stack,next⟩ := F406310.step406312 prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p313,next.1,
        fun E arg => (s312 arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p313 =>
      obtain ⟨row,stack,next⟩ := F406310.step406313 prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p317,next.1,
        fun E arg => (s313 arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p317 =>
      obtain ⟨row,stack,next⟩ := F406310.step406317 prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p31a,next.1,
        fun E arg => (s317 arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p31a =>
      obtain ⟨row,stack,next⟩ := F406310.step40631a prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p31d,next.1,
        fun E arg => (s31a arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p31d =>
      obtain ⟨row,stack,next⟩ := F406310.step40631d prior sel pc step
      exact .inl ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,.p320,next.1,
        fun E arg => (s31d arg.2.1 prior.endpoint.refined.machine sel post.endpoint.refined.machine
          step (carries E arg)).2⟩
    case p320 =>
      have push := (F406310.step406320 prior sel pc step).2.1.2
      exact .inr (.inl ⟨push,push,by rw [pc]; rfl⟩)
  · have solo := dec_solo prior sel (by rw [pc]; cases p <;> decide +kernel)
    obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have rip : y.RIP = x.RIP := (congrArg (fun z : KernelState => z.RIP) view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),
        Receive.selected_of_solo (view.solo solo),p,rip.trans pc,fun E arg =>
          B1.holds_congr rip (fun r => (congrArg (fun z : KernelState => z.regValue r) view.cpu).trans rfl)
            (AttestEnc.gateByte_of_view view) (carries E arg)⟩
    · exact no.elim

/-- Compose the outer call, the nested head decode, the post-head path, and the outer return. -/
theorem leg_of_cases (rows : PostCases) (head : MapMaxDraft.HeadLegP) : BstrMaxLegP := by
  intro h e w i site inv sel ret _ step member chain
  have idSite : site = 0x40304d := by simpa using member
  subst site
  have retPC : e.before.RIP.toNat = 0x40635f ∨ e.before.RIP.toNat = 0x40639b := by simpa using ret
  have gate : GateRet e.before.RIP.toNat := by
    rcases retPC with ip | ip <;> rw [ip] <;> exact ⟨by decide,by decide,by decide +kernel⟩
  obtain ⟨pre,f,body,c,j,split,stack,sites,prior,selC,pcC,_,length,run,interval,path,ext,_,spRet⟩ :=
    ret_split ZdrInstance.pid1RetAlignedOwn ZdrInstance.pid1LiveFramesOwn inv sel gate step chain
  have five : f.length = 5 := by
    have checked : gateCallLength 0x40304d = some 5 := by decide +kernel
    exact Option.some.inj (length.symm.trans checked)
  have frame : f = ⟨f.edge,5⟩ := by cases f; simp only at five; rw [five]
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext selC.1 selC.2)
    left
    change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4
    rw [pcC]; decide
  have base : Invariant installed ((pre ++ [f.edge]) ++ body) e.before w := by simpa [split] using inv
  have dead : CallDead PanicDead := by
    intro h' w' v prior dead step
    exact panicDead_step prior dead step
  obtain ⟨old,selected⟩ := field_with_call
    (fun _ (v : First f.edge.before _) => v.1) (fun _ (v : Second f.edge.before _) => v.1)
    (fun _ (v : PanicDead _) => Receive.selected_of_solo v.1)
    (live_before f.edge.before) (cross head f.edge.before) (live_after rows f.edge.before) dead
    (at_outer_call prior selC pcC sp run) interval path base
  refine ⟨pre,f.edge,body,c,split,frame ▸ stack,sites,prior,selC,pcC,?_,?_⟩
  · intro o d b raw pos args
    let E : Env := ⟨f.edge.before,o,d,b,raw,pos⟩
    have input : Inputs f.edge.before E := inputs_at_call sp args
    rcases old with ⟨_,p,pc,_⟩ | ⟨_,stage⟩ | panic
    · exfalso
      rw [pc] at retPC
      cases p <;> exact absurd retPC (by decide)
    · rcases stage with ⟨p,pc,has⟩ | impossible
      · rcases retPC with err | ok
        · have eq : p = .p35f := B2.pc_inj (pc.symm.trans (BitVec.eq_of_toNat_eq err))
          subst p
          exact rows.s35f input.2.1 inv sel (has E input) step ext spRet
        · have eq : p = .p39b := B2.pc_inj (pc.symm.trans (BitVec.eq_of_toNat_eq ok))
          subst p
          exact rows.s39b input.2.1 inv sel (has E input) step ext spRet
      · rw [impossible] at retPC
        exact absurd retPC (by decide)
    · exact (panicDead_ret (rets := [0x40635f,0x40639b]) (by decide) panic ret).elim
  · intro edge mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact selC
    · exact selected edge later

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
