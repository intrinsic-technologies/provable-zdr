import ProvableZdr.Gate.Proof.Machine.Extra.GroupExitStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private abbrev Carries (k : KernelData) (tid : Tid) (e : SyscallEntry) :=
  ∃ t, k.task? tid = some t ∧ entryOf t.phase = some e

/-- A reply cannot be the run that issued a saved syscall entry. Both endpoints
of the reply must therefore lie in the entry's original carrying interval. -/
private theorem prior {h s u a es tid e} (old : issued (h ++ [⟨s,.reply a,u,es⟩]) tid e) :
    issued h tid e ∧ Carries s.external tid e ∧ Carries u.external tid e := by
  obtain ⟨pre,x,tail,i,owner,mid,cut,run,syscall,ctx,kept⟩ := old
  rcases List.eq_nil_or_concat tail with rfl | ⟨p,z,rfl⟩
  · have same := List.append_inj_right' cut rfl
    cases List.singleton_inj.mp same
    cases run
  · have eq : h ++ [⟨s,.reply a,u,es⟩] = (pre ++ x :: p) ++ [z] := by simpa using cut
    obtain ⟨hist,last⟩ := List.append_inj' eq rfl
    obtain rfl := List.singleton_inj.mp last
    refine ⟨⟨pre,x,p,i,owner,mid,hist,run,syscall,ctx,?_⟩,?_,?_⟩
    · intro y hy k hk
      exact kept y (by simp [hy]) k hk
    · exact kept ⟨s,.reply a,u,es⟩ (by simp) _ (by simp)
    · exact kept ⟨s,.reply a,u,es⟩ (by simp) _ (by simp)

/-- Internal exit stages have no intervening user instruction. Contracting two
reply records retains the same issuing run and both real endpoint task rows. -/
theorem collapse {h s m u a b final es fs events}
    (old : KernelStop ((h ++ [⟨s,.reply a,m,es⟩]) ++ [⟨m,.reply b,u,fs⟩]) u) :
    KernelStop (h ++ [⟨s,.reply final,u,events⟩]) u := by
  refine {old with issue := ?_}
  intro tid t e row entry
  obtain ⟨earlier,_,after⟩ := prior (old.issue _ _ _ row entry)
  obtain ⟨origin,before,_⟩ := prior earlier
  exact issued_next origin _ before after

/-- The transition into a paused kernel preserves every field determined by
its kernel data, including saved debug state, independently of the host CPU record. -/
theorem change_idle {h s u v a es b fs} (old : KernelStop (h ++ [⟨s,.reply a,u,es⟩]) u)
    (same : v.external = u.external) (idle : v.external.current = none) :
    KernelStop (h ++ [⟨s,.reply b,v,fs⟩]) v := by
  have saved : SavedDebug.saved v.external := same ▸ saved_of_stop old
  have debug := debug_of_saved (s := v) saved (fun _ _ _ _ on => by rw [idle] at on; cases on)
  cases u
  cases v
  cases same
  refine {old with debug := ?_, issue := ?_}
  · exact debug
  · intro id t e row saved
    obtain ⟨origin,before,after⟩ := prior (old.issue _ _ _ row saved)
    exact issued_next origin _ before after

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
