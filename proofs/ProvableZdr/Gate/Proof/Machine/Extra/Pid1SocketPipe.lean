import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketInstall
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.ProcessInstall

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame

private theorem pair {k u flag} (prior : Holds k) (made : Installs.PipedAt k u flag) : Holds u := by
  rcases made with kept | ⟨m,t,tab,limit,d,rd,wr,f,g,id,pipes,q,cur,src,first,second,read,write,rfl⟩
  · exact quiet prior kept
  · have tabAt : m.fileTable? t.fileTable = some tab := by
      have same : m.currentFileTable? = k.currentFileTable? := by
        have tasks : m.task? = k.task? := funext fun i => by simp only [KernelData.task?,q.tasks]
        simp only [KernelData.currentFileTable?,KernelData.currentTask?,tasks,q.current,KernelData.fileTable?,q.tables]
      simpa only [KernelData.currentFileTable?,cur,Option.bind_some] using same.trans src
    have p := install f flag (quiet prior q) tabAt (lowestFree_spec first).1 (by intro _ h; rw [read] at h; cases h)
    have tab' := fileTable?_installed m tabAt rd f flag
    have vacant : (tab.insert rd ⟨m.freshOpenFile,flag⟩).occupied wr = false := by
      have h := (lowestFree_spec second).1
      simpa [FileTable.occupied,FileTable.insert,Std.TreeMap.contains_insert] using h
    exact install g flag p tab' vacant (by intro _ h; rw [write] at h; cases h)

theorem pipe {k : KernelData} {a raw r cpu} (prior : Holds k) (free : VM.NoKvm k)
    (ran : Syscalls.execute k 293 raw a cpu = .ok r) : Holds r.kernel := by
  let R := fun k => Holds k ∧ VM.NoKvm k
  suffices result : R r.kernel from result.1
  apply Walk.returning_noKvm (R := R) (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32)))
    ⟨prior,free⟩ (fun h => h.2) rfl _ ran
  intro c l v old body
  apply Installs.retry_fields (P := R) (Q := R) _ _ old body
  · intro k sp start n perm kind h
    unfold StackGrowth.grow
    split <;> exact ⟨h.1,h.2.files,h.2.vms⟩
  · intro c l v h body
    refine ⟨pair h.1 (Installs.pipe_run_at _ _ (.refl _) body),?_⟩
    apply Procs.pipe_body_preserves (S := VM.NoKvm) (owns := fun _ => True) _ _
      (fun _ _ => trivial) _ _ _ h.2 body
    · intro addr bytes full c l v clean w
      exact ((DescriptorOps.refl clean).memory (Procs.MemoryFrame.write w)).free
    · rintro table _ fd id status flag _ _ _ clean ⟨⟩
      refine ⟨?_,clean.vms⟩
      intro i f atFile driver
      rw [openFiles_installOpenFile] at atFile
      split at atFile
      · cases atFile; intro bad; cases bad
      · exact clean.files _ _ atFile driver
    · rintro id _ _ _ clean ⟨⟩
      exact ⟨clean.files,clean.vms⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
