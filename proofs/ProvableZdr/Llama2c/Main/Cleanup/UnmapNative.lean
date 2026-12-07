import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Unmap
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Musl.Mman.Unmap

/-- The physical walk records replies to the current task separately from
    the musl return witness. Both refer to this invocation's actual heap frame. -/
def wrapperSpec : CallsSpec false :=
  { munmapDFSpec with
    post := fun c o seen =>
      HeapTrace c.mem.current (fun _ => True) seen ∧ ∃ rs, munmapDFSpec.post c o rs }

private theorem currentOfTimers {m z} (h : TimersExpired m z) : z.current=m.current := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem trace {c o rs} (post : munmapDFSpec.post c o rs) :
    HeapTrace c.mem.current (fun _ => True) rs := by
  obtain ⟨⟨t,s,d,value,dst,cur,rfl,_,⟨m,k,stored,timers,phase⟩,⟨raw,_,made,returned⟩,_⟩,_⟩ := post
  refine ⟨?_,fun _ _ => trivial⟩
  rintro pair member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨_,same⟩ := stored.eq
  refine ⟨?_,value,dst,.inr (.inr (.inr ⟨raw,trivial,made,returned⟩))⟩
  obtain ⟨task,ph,_,_,_,changed⟩ := phase
  change s.external.current=c.mem.current
  rw [changed]
  exact (currentOfTimers timers).trans (by rw [same])

theorem contract : SatisfiesCalls Img.image "__munmap" wrapperSpec := by
  intro limit
  obtain ⟨n,budget⟩ := munmap_df_satisfies limit
  refine ⟨n,fun c v m small pre stack => ?_⟩
  obtain ⟨t,ent,body⟩ := budget c v m small pre stack
  refine ⟨t,ent,fun K L tid cur alone α obs acc => ?_⟩
  apply Calls.mapEnd (body K L tid cur alone α obs acc)
  intro history u terminal
  rcases terminal with ⟨F,o,rs,found,last,frames,pop,post,log⟩ | stop
  · exact CallsEnd.of_returnThread ⟨F,found,last,frames,pop⟩ ⟨trace post,rs,post⟩ log
  · exact .inr stop

private theorem stable (c : Call) (o : Output Value KernelData Reg.count) rs :
    ExpiryKeeps (fun k => wrapperSpec.post c {o with store:=k} rs) := by
  rintro k f opened st dl tm found kind armed ⟨covered,seen,old,df⟩
  exact ⟨covered,seen,upost_kept (rs:=seen) o k f opened st dl tm found kind armed old,df⟩

theorem ranked : AdmittedReturn "__munmap" wrapperSpec (fun l e s stack => RankedReturn l e s stack wrapperSpec) :=
  rankedReturn_of_contract contract (by decide) (fun _ _ _ h => ⟨h.entry.ready.quiet,h.entry.ready.kvm⟩)
    (fun c => ⟨c.mem.current,fun _ => True,fun _ _ p => p.1,fun _ _ covered p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) stable

theorem walked : AdmittedProperty "__munmap" wrapperSpec Walked :=
  admitted_walk contract (by decide) (fun _ _ _ h => ⟨h.entry.ready.quiet,h.entry.ready.kvm⟩)
    (fun c => ⟨c.mem.current,fun _ => True,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Unmap
