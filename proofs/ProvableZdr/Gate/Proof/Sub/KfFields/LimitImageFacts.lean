import ProvableZdr.Gate.Proof.Sub.KfFields.LimitBirth
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitWalkStep

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.ChildTrack

/-- The child process at the exec read has the deployment limits, and its committed credentials
determine the secure-exec flag. The archived edges run from the attempt's fork through the source
of its first committed exec. -/
theorem image_facts {h s w tid channels pre f xs b} {v : ExecIsolation.ExecRead} {raw ip sp u l}
    {root sys user nrOpen} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : ∀ e ∈ h, MachineInv e.before)
    (origin : Extra.EngineReplay.Origin h s b) (cut : h = pre ++ f :: xs)
    (birth : Birth pre f tid channels) (walk : Walk rules tid channels f.after xs (.setup 3) s)
    (noFork : ∀ e ∈ xs, ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (noExec : ∀ e ∈ xs, executed e tid = false)
    (measured : SiteRows tid (xs.filter (isSetter tid)) siteValues)
    (growth : Grows s.external v.kernel) (holds : v.Holds raw tid ip sp u)
    (deployment : l = Llama2c.deployment b.limits root sys user nrOpen)
    (credentials : v.fresh.credentials = l.credentials) :
    v.process.limits = l.inherited.limits ∧ v.launch.secure = l.secure := by
  have atF : h[pre.length]? = some f := by simp [cut]
  obtain ⟨_,prior⟩ := inv.prefix _ f atF
  have taken : h.take pre.length = pre := by simp [cut]
  rw [taken] at prior
  have prefixOrigin : Extra.EngineReplay.Origin pre f.before b := by
    refine ⟨origin.1,?_⟩
    rw [cut] at origin
    cases pre <;> exact origin.2
  have inPre : ∀ e ∈ pre, e ∈ h := fun e mem => cut ▸ List.mem_append_left _ mem
  have inTail : ∀ e ∈ xs, e ∈ h := fun e mem => cut ▸ List.mem_append_right pre (List.mem_cons_of_mem _ mem)
  have memF : f ∈ h := List.mem_of_getElem? atF
  have born := at_birth birth prior (archive f memF) prefixOrigin
    (fun e mem => archive e (inPre e mem)) (reached_edge_step inv.reached memF)
  have supported (e : Edge) (mem : e ∈ xs) := inTail e mem
  have steps := walk_effects measured (fun e mem => by
    have inside := supported e mem
    obtain ⟨i,entry⟩ := List.getElem?_of_mem inside
    obtain ⟨w,old⟩ := inv.prefix i e entry
    exact ⟨_,w,old,archive e inside,reached_edge_step inv.reached inside⟩) noFork noExec
  have row := holds.found
  change v.kernel.task? tid = some v.task at row
  have source : s.external.task? tid = some v.task := by simpa only [KernelData.task?,growth.quiet.tasks] using row
  exact at_read walk born steps measured growth holds (mi.procs.choose_spec.leaders tid v.task source) deployment credentials

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
