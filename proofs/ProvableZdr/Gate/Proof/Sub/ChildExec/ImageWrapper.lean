import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageCalls

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

private theorem wrapper_table {addr line} (found : wrapperLine? addr = some line) (post : line.svc.region = .post) :
    place addr = .wrapper line.svc ∧ place line.next.toNat = .wrapper line.svc ∧
      addr ≠ line.svc.wrapper.sys + 2 ∧ line.next.toNat ≠ line.svc.wrapper.sys + 2 := by
  unfold wrapperLine? at found
  split at found <;> cases found <;> first | exact ⟨rfl,rfl,by decide,by decide⟩ | cases post

theorem wrapper_position {s u tid i es addr line xs} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid xs)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line) (post : line.svc.region = .post)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  obtain ⟨source,dest,notRet,notNext⟩ := wrapper_table found post
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [pc,source] at seen
  obtain ⟨k,svc,word,good⟩ := seen
  rw [ite_eq_right (fun h => notRet (pc.symm.trans h.1))] at good
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  have ip := congrArg BitVec.toNat next
  rw [ip,dest]
  refine ⟨k,svc,LimitWords.bytes_transfer (fun a => by simp only [taskByte,same]) word,?_⟩
  rw [ite_eq_right (fun h => notNext (ip.symm.trans h.1))]
  exact good

theorem issue_position {s u tid p i es xs} (svc : ChildService) (post : svc.region = .post)
    (held : Holds rules tid p (.setup 3) s) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨ran,_,_,_,_,_,_⟩ := service_issue (j := 3) svc (by rw [post]; exact held) facts.serviceNumbers
    facts.reporterFd facts.reporterReturn ref (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i
    (path.cpu.ready ref i) (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2 pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s tid ref.task i.bits
  have found : u.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [u,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have view : taskResume? u tid = some (entryView en) := by simp [taskResume?,found,entryView]
  have ip : (entryView en).pc = svc.wrapper.sys + 2 := by
    unfold entryView en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    rw [show s.RIP = BitVec.ofNat 64 svc.wrapper.sys from BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))]
    cases svc <;> rfl
  have src : place svc.wrapper.sys = .wrapper svc := by cases svc <;> first | rfl | cases post
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [pc,src] at before
  obtain ⟨k,which,word,good⟩ := before
  rw [ite_eq_right (fun h => (by omega : svc.wrapper.sys ≠ svc.wrapper.sys + 2) (pc.symm.trans h.1))] at good
  have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,found,TaskAt.lookup ref.toTaskAt,Option.bind_eq_bind,Option.bind_some]
    rfl
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rw [ip,wrapper_ret_place _ post]
  exact ⟨k,which,LimitWords.bytes_transfer reads word,by rw [ite_eq_right (by rintro ⟨_,h⟩; cases h)]; exact good⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
