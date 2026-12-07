import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputOwn
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputCarried
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainMarkerExit

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1OpenSites.Launch

/-- Every context carried on PathB issued the read wrapper's scalar syscall. -/
private theorem outputEntry {h s w task en} (source : ReachedSource) (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase en)
    (stay : ∀ v, Here s v → ReleasePC.reached v.RIP.toNat = true → ∃ p ∈ PathB.live ++ PathB.anchors, onSpan h v p) :
    (Pid1Prov.savedIssueContext en).RIP = 0x4000ce ∧ en.returnPoint.rip = 0x4000d0 ∧ (Engine.syscallNumber en.context).toNat = 0 := by
  obtain ⟨pc,ret,regs,_⟩ := Sub.Pid1Stack.measured_of_carries (source inv).machine found carries
  have ip : (Pid1Prov.savedIssueContext en).RIP = pc := by
    change en.returnPoint.rip - 2 = pc; rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨p,mem,lo,hi,_⟩ := stay _ (.inr ⟨_,_,found,carries,rfl⟩) (by rw [ip]; exact row_reached regs.row)
  rw [ip] at lo hi
  have table : ∀ p ∈ PathB.live ++ PathB.anchors, ∀ pair ∈ Coverage.syscallRows, p.has pair.1 = true →
    pair = (0x4000ce,0) := by decide +kernel
  obtain ⟨a,b⟩ := Prod.mk.inj (table p mem _ regs.row (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩))
  have pc' := ip_of a
  exact ⟨ip.trans pc',by rw [ret,pc']; decide,b⟩

/-- At the output exit the monitor's exact sealed bytes, the saved status, the restored count,
and the overflow flag all belong to the same observed output. -/
theorem outputExit_of_readPipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true)
    (zero : Zeroed) (prep : RowHolds Prep) : OutputExitBytes := by
  intro h s w inv sel ip
  have on : ∃ p ∈ PathB.live, onSpan h (ThreadContext.capture s) p := ⟨Span.at 0x405cee,by simp [PathB],
    Nat.le_of_eq (congrArg BitVec.toNat ip).symm,Nat.le_of_eq (congrArg BitVec.toNat ip),List.nil_prefix⟩
  have row := Row.holds_regs_src PathB PathB_closed (by simp [PathB]) rfl (by simp [PathB]) inv (source inv)
  have forkOn : RowHolds ForkOn := fun i => Row.holds_regs_src ForkOn ForkOn_closed (by simp [ForkOn]) rfl
    (by simp [ForkOn]) i (source i)
  let J (pre : List Edge) (s : KernelState) (v : ThreadContext) :=
    (∃ p ∈ PathB.live ++ PathB.anchors, onSpan pre v p) → ReleasePC.reached v.RIP.toNat = true → DrainState pre s v
  have walk : ∀ v, Here s v → J h s v := by
    refine since_hist (r := PathB) rfl (J := fun pre s => ∀ v, Here s v → J pre s v) inv (row _ (here_capture sel) on) ?_ ?_
    · rintro h0 s0 u0 i es w0 w1 ia active ⟨p,mem,lo,hi,_⟩ run ib v here _ _
      cases (List.mem_singleton.mp mem : p = Span.at 0x405734)
      exact drainState_start_of_readPipe source returns phase post waitSite markerPipe zero prep ia active
        (BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)) run v here
    · rintro pre ⟨t,d,u,es⟩ wa wb ia ib stay prev
      have step := reached_edge ib.reached (⟨t,d,u,es⟩ : Edge) (by simp)
      apply walk_edge (Φ := J) source ia ib _ _ _ prev
      · rintro i rfl selected old v hv onU _
        have reach := own_gate_before (by decide +kernel) ia selected step hv onU
        have onS := stay _ (here_capture selected) reach
        exact drainState_own source ia selected step ib onS (old onS reach) v hv onU
      · intro v shown _ bytes quiet old _ reach
        exact (old (stay _ (.inl shown) reach) reach).peer (fun i => (source i).machine) ia step quiet
          (fun a lo hi => bytes a (by omega) (by omega))
      · intro task en found held old v hv _ _
        obtain ⟨iss,ret,num⟩ := outputEntry source ia found held stay
        have reach : ReleasePC.reached (Pid1Prov.savedIssueContext en).RIP.toNat = true := by rw [iss]; decide +kernel
        have site := site_carried forkOn (by decide +kernel) ia stay found held reach
        exact drainState_carried_of_readPipe source returns post outputPipe ia ib step found held site iss ret num
          (old (stay _ (.inr ⟨_,_,found,held,rfl⟩) reach) reach) v hv
  obtain ⟨p,hp,pos⟩ := on
  have state := walk _ (here_capture sel) ⟨p,List.mem_append_left _ hp,pos⟩ (by change ReleasePC.reached s.RIP.toNat = true; rw [ip]; decide +kernel)
  obtain ⟨size,si,⟨keys,j,r,f,st,out,wm,sealed,sz,status,payload⟩,ov,overflow,flag⟩ := state.at_eof ip
  obtain ⟨_,words,base⟩ := outputDrainWords_of_readPipe source returns phase post waitSite markerPipe inv (here_capture sel) ⟨p,hp,pos⟩
  refine ⟨keys,j,r,f,st,out,ov,wm,sealed,words.count,status,base,overflow,sz ▸ flag,?_,payload⟩
  change s.regValue .rsi = _ at si
  rw [si,recordUsed,sz]; simp

/-- Both machine drain arms establish the unmodified ChildJoin, using the per-edge silence law. -/
theorem childJoin_of_readPipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true)
    (zero : Zeroed) (prep : RowHolds Prep) : ChildJoin :=
  childJoin_of_exits source zero prep (markerExit_of_readPipes source returns phase post waitSite markerPipe outputPipe)
    (outputExit_of_readPipes source returns phase post waitSite markerPipe outputPipe zero prep)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
