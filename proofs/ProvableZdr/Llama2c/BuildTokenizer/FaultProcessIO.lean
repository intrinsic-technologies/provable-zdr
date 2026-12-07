import ProvableZdr.Llama2c.BuildTokenizer.FaultProcess
import ProvableZdr.Llama2c.ReadCheckpoint.FreadTask
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile

namespace ProvableZdr.Llama2c.BuildTokenizer.FaultProcess
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng

theorem ofTables {m n tid} (h : FaultProcess m tid) (tasks : n.tasks=m.tasks)
    (groups : n.processes=m.processes) (notice : n.notifyingChild=m.notifyingChild)
    (socks : n.sockets=m.sockets) : FaultProcess n tid := by
  obtain ⟨t,p,h,exit,fatal⟩ := h
  refine ⟨t,p,⟨?_,?_,tasks ▸ h.alone,h.robust,h.outsideInit,?_,h.modeled,h.external,
    notice.trans h.notifying,h.zombies.of_processes groups⟩,exit,fatal⟩
  · change n.tasks.get? tid=_; rw [tasks]; exact h.found
  · change n.processes.get? t.process=_; rw [groups]; exact h.group
  · unfold KernelData.childrenOf; rw [groups]; exact h.children

theorem phase {m n t tid} (h : FaultProcess m tid) (ph : PhaseChanged m n t) : FaultProcess n tid := by
  obtain ⟨task,proc,h,group,fatal⟩ := h
  obtain ⟨old,state,found,_,_,rfl⟩ := ph
  have member : (t,old)∈m.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  rw [h.alone,List.mem_singleton] at member
  cases member
  exact ⟨{task with phase:=state},proc,⟨(task?_setTask ..).trans (ite_eq_left rfl),h.group,
    toList_setTask_alone h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,
    h.notifying,h.zombies⟩,group,fatal⟩

theorem openReply {a callTid e raw m tid} (h : FaultProcess (Fopen.input a.caller) tid)
    (reply : Fopen.Reply a callTid e raw m) : FaultProcess m tid := by
  obtain ⟨k,ret,back⟩ := reply.result
  apply phase (m:=k) _ back
  have entered := h.phase reply.before
  rcases ret with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact entered.ofTables rfl rfl rfl rfl

theorem fopen {a callTid o rs H tid} (h : FaultProcess a.caller.mem tid) (cur : a.caller.mem.current=some tid)
    (post : Fopen.HeapAt a callTid o rs H) (nz : word o.values 0≠0) : FaultProcess o.store tid := by
  cases post with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ ended nonzero _ store =>
    have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have input := (((h.kept spills).openReply r).kept child.frame).kept (Fdopen.prefixFrame inner)
    obtain ⟨_,_,A,_,fail|done_⟩ := ended
    · exact (nonzero fail.1).elim
    obtain ⟨_,fr,_⟩ := done_.frame
    have currentOf {m k W} (f : KeptBytes m k W) : k.current=m.current := by obtain ⟨_,rfl⟩ := f.eq; rfl
    obtain ⟨k,ret,back⟩ := r.result
    have select := back.current.trans ((Fopen.memory ret).1.trans r.before.current)
    have start : (OpenEntry.callMem inner true).current=some tid := (currentOf (Fdopen.prefixFrame inner)).trans
      ((currentOf child.frame).trans (select.trans ((currentOf spills).trans cur)))
    exact store ▸ (input.afterHeap start A.heap.frame.kernel).kept fr

theorem callback {a o rs tid} (h : FaultProcess a.caller.mem tid)
    (p : ReadFile.Post a o rs) (ready : ReadFile.Ready a) : FaultProcess o.store tid := by
  obtain ⟨_,_,before,_,callTid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have input := h.kept (ReadRequest.frame a.caller a.buf)
  have entered := input.phase inc
  have returned : FaultProcess out tid := by
    cases data with
    | error _ => exact entered
    | copied count mid _ _ _ fr _ _ => exact (entered.kept fr).ofTables rfl rfl rfl rfl
  obtain ⟨_,stores,_⟩ := actual.writes ready.scratch (ReadFile.Across.of_data inc cur data back)
  exact (returned.phase back).kept stores

theorem refill {c n m a o log tid} (h : FaultProcess m tid) (step : Fread.RefillStep c n m a o log) :
    FaultProcess o.store tid := by
  obtain ⟨u,mode,v,loop,child⟩ := step.oriented
  have link : KeptBytes u.store a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  exact ((h.kept mode.frame).kept link).callback step.result step.ready

theorem history {c n m log tid} (h : FaultProcess c.mem tid) (past : Fread.History c n m log) :
    FaultProcess m tid := by
  induction past with
  | start copy => exact h.kept copy.frame
  | next _ step _ ih => exact ih.refill step

theorem fread {c o log tid} (h : FaultProcess c.mem tid) (out : Fread.Result c o log) :
    FaultProcess o.store tid := by
  cases out with
  | full past _ => exact h.history past
  | sticky past _ stop _ =>
    obtain ⟨u,mode,_,store⟩ := stop
    exact store ▸ (h.history past).kept mode.frame
  | stopped past _ step _ store _ => exact store ▸ (h.history past).refill step

end ProvableZdr.Llama2c.BuildTokenizer.FaultProcess
