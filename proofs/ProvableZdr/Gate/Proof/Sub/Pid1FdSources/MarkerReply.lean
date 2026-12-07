import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerFiles
import ProvableZdr.Gate.Proof.Machine.Pid1Install

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open KernelFrame

private theorem socket {k raw a cpu r} (old : ReadOnly k) (ran : Syscalls.execute k 41 raw a cpu = .ok r) :
    ReadOnly r.kernel := by
  refine (Walk.dispatch_keeps (Φ := ReadOnly) (post := fun _ => True)
    (handler := Handler.returning fun raw => Socket.Create.execute (.decode raw))
    rfl (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  refine ⟨?_, trivial⟩
  rcases Installs.socket_run_at _ inner with steady | ⟨mid,t,tab,limit,fd,id,st,socks,steady,_,_,_,placed⟩
  · exact old.of_kept steady.handled.replied.files
  · rw [placed]
    have prev : ReadOnly {mid with sockets := socks} := old.of_kept steady.handled.replied.files
    exact prev.install _ _ _ _ (fun eq => nomatch eq)

private theorem pipe {k raw a cpu r} (old : ReadOnly k) (ran : Syscalls.execute k 293 raw a cpu = .ok r) :
    ReadOnly r.kernel := by
  refine (Walk.dispatch_keeps (Φ := ReadOnly) (post := fun _ => True)
    (handler := Handler.returning fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32)))
    rfl (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  apply Installs.retry_fields (P := ReadOnly) (Q := ReadOnly)
    (fun k sp a n p kind prev => prev.of_kept (Quiet.grow k sp a n p kind).files) _ old inner
  intro c l v prev inner
  rcases Installs.pipe_run_at _ _ (.refl _) inner with q |
    ⟨m,t,tab,limit,d,rd,wr,f,g,id,pipes,q,_,_,_,_,read,write,placed⟩
  · exact prev.of_kept q.files
  · rw [placed]
    have first (flag : Bool) : ReadOnly (m.installOpenFile t.fileTable rd f flag) :=
      (prev.of_kept q.files).install _ _ _ _ (by rw [read]; nofun)
    exact (first _).install _ wr g _ (by rw [write]; nofun)
private theorem dup {s : KernelState} {raw a cpu r} (mi : MachineInv s) (old : ReadOnly s.external)
    (ran : Syscalls.execute s.external 33 raw a cpu = .ok r) : ReadOnly r.kernel := by
  refine (Walk.dispatch_keeps (Φ := ReadOnly) (post := fun _ => True)
    (handler := Handler.returning fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl
    (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  rcases Installs.dup2_run _ inner with same | ⟨table,t,d,_,_,_, action⟩
  · exact same ▸ old
  rcases action with same | ⟨id,es,released⟩
  · rw [same]; exact old
  · exact old.of_kept (Quiet.releaseChecked (k := s.external.modifyFileTable _ _) mi.sockets released).files

private theorem fork_keeps {k u : KernelData} (old : ReadOnly k) (frame : ForkRows.Frame k u) : ReadOnly u := by
  cases frame with
  | unchanged => exact old
  | allocated _ _ _ resources _ => exact old.of_files resources.2.1

/-- The only syscall that can introduce a regular-file description is open. -/
theorem readOnly_reply_of_open {s answers u es} (mi : MachineInv s)
    (old : ReadOnly s.external)
    (opened : ∀ {tid} (c : KernelData.PendingSyscall s.external tid) {r},
      Engine.syscallNumber c.entry.context = 2 →
      Syscalls.execute s.external 2 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r →
      ReadOnly r.kernel)
    (step : Engine.step P s (.reply answers) = .next u es) : ReadOnly u.external := by
  cases KernelFrame.reply mi step with
  | syscall c r pending ran done_ allowed kept ready noRestore init common fork _ _ _ _ _ _ _ exec group after_ =>
    apply ReadOnly.of_kept _ after_.child.files
    have casesN := child_reply_census_split _ allowed
    rcases casesN with usual | field | special
    · exact old.of_kept (common usual).replied.files
    · simp only [fieldReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at field
      rcases field with d | sk | ar | pp
      · exact dup mi old ((show Engine.syscallNumber c.entry.context = 33 from BitVec.eq_of_toNat_eq d) ▸ ran)
      · exact socket old ((show Engine.syscallNumber c.entry.context = 41 from BitVec.eq_of_toNat_eq sk) ▸ ran)
      · obtain ⟨_, h | h⟩ := Procs.arch_result mi c (BitVec.eq_of_toNat_eq ar) ran
        all_goals rw [h]; exact old
      · exact pipe old ((show Engine.syscallNumber c.entry.context = 293 from BitVec.eq_of_toNat_eq pp) ▸ ran)
    · simp only [openReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with op | fk | ex | gr
      · have nr : Engine.syscallNumber c.entry.context = 2 := BitVec.eq_of_toNat_eq op
        exact opened c nr (nr ▸ ran)
      · exact fork_keeps old (fork (BitVec.eq_of_toNat_eq fk))
      · exact old.of_kept (exec (BitVec.eq_of_toNat_eq ex))
      · exact old.of_kept (group (BitVec.eq_of_toNat_eq gr)).files
  | exit _ _ _ _ _ _ stage _ _ _ _ _ after_ => exact (old.of_kept stage.files).of_kept after_.child.files
  | start _ _ _ _ _ _ _ _ _ _ _ _ rows => exact old.of_files rows.opened

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
