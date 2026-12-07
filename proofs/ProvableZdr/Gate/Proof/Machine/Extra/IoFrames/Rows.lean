import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (current : u.current = k.current := by rfl) (procs : u.processes = k.processes := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (ident : u.nextPidIdentity = k.nextPidIdentity := by rfl)
    (host : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by rfl) : IoRows k u := by
  have eq (id : Tid) : u.task? id = k.task? id := by simp only [KernelData.task?,tasks]
  refine ⟨current,fun _ => by simp only [KernelData.process?,procs],
    fun _ => by simp only [KernelData.space?,spaces],?_,ident,host⟩
  intro tid t _ row
  exact ⟨fun id _ => eq id,fun _ _ => by simp only [KernelData.space?,spaces],
    _,(eq _).trans row,rfl,rfl,rfl,rfl,fun _ mem => .inl mem,.inl rfl⟩

theorem trans {k m u : KernelData} (one : IoRows k m) (two : IoRows m u) : IoRows k u := by
  refine ⟨two.current.trans one.current,fun id => (two.groups id).trans (one.groups id),
    fun sid => (two.exe sid).trans (one.exe sid),?_,two.ident.trans one.ident,two.host.trans one.host⟩
  intro tid t on row
  obtain ⟨others1,peers1,mid,atMid,p1,s1,r1,robust1,sig1,phase1⟩ := one.caller tid t on row
  obtain ⟨others2,peers2,last,atLast,p2,s2,r2,robust2,sig2,phase2⟩ :=
    two.caller tid mid (one.current.trans on) atMid
  refine ⟨fun id ne => (others2 id ne).trans (others1 id ne),
    fun sid ne => (peers2 sid (s1 ▸ ne)).trans (peers1 sid ne),
    last,atLast,p2.trans p1,s2.trans s1,r2.trans r1,robust2.trans robust1,?_,?_⟩
  · intro i mem
    exact (sig2 i mem).elim (sig1 i) Or.inr
  · rcases phase2 with keep | ⟨e,w,was,now⟩
    · rw [keep]; exact phase1
    · rcases phase1 with keep | ⟨old,wait,_,blocked⟩
      · exact .inr ⟨e,w,keep.symm.trans was,now⟩
      · cases blocked.symm.trans was

/-- A selected-task edit whose only changes are represented by the reply frame. -/
theorem selected {k : KernelData} {id : Tid} {t n : Task} (on : k.current = some id)
    (row : k.task? id = some t) (process : n.process = t.process) (space : n.space = t.space)
    (rseq : n.rseq = t.rseq) (robust : n.robustHead = t.robustHead)
    (signals : ∀ i ∈ n.pendingSignals, i ∈ t.pendingSignals ∨ i.number = Signal.SIGPIPE)
    (phase : n.phase = t.phase ∨ ∃ e w, t.phase = .syscall e ∧ n.phase = .blocked e w) :
    IoRows k (k.setTask id n) := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_,rfl,rfl⟩
  intro caller old atCaller source
  obtain rfl := Option.some.inj (on.symm.trans atCaller)
  obtain rfl := Option.some.inj (row.symm.trans source)
  exact ⟨fun i ne => by simp [task?_setTask,Ne.symm ne],fun _ _ => rfl,
    n,by simp [task?_setTask],process,space,rseq,robust,signals,phase⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoRows
