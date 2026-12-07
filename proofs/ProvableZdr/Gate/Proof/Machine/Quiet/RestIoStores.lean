import ProvableZdr.Gate.Proof.Machine.Quiet.RestCopyLayout
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationPlain

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame
open Sub.ExecIsolation.IsolationProof Sub.PhaseWindows.ChildReadsIO

/-- Physical facts needed by read and write while they change file or task
tables, copy user memory, or synchronize the regular-file page cache. -/
structure IoStorage (base k : KernelData) : Prop where
  image : ImageStorage base k
  valid : ParentBssValid k
  isolated : IsoKeep k

namespace IoStorage

theorem start {k : KernelData} (pk : PrefixData k) (safe : ParentIsolation k) : IoStorage k k :=
  ⟨.same rfl rfl,pk.bssValid,⟨safe,pk.peerPages.2⟩,.of_prefix pk⟩

theorem advance {base k u} (old : IoStorage base k) (pages : PageStep k u)
    (space : u.space? ⟨0⟩ = k.space? ⟨0⟩) (edit : ImageStorage k u) : IoStorage base u := by
  have frame := pages old.isolated.1.2
  refine ⟨old.image.trans edit,⟨?_,?_,(old.isolated.1.2.step frame).parent,?_,?_,?_⟩,
    old.isolated.step pages space⟩
  · intro t hit
    obtain ⟨before,was,eq⟩ := frame.tasks _ _ hit
    exact eq ▸ old.valid.pid1Space before was
  · intro a inside
    obtain ⟨sp,pm,pb,vm,hit,back,anon,writable,low,unique⟩ := old.valid.bssMapping a inside
    exact ⟨sp,pm,pb,space.trans vm,hit,back,anon,writable,Nat.lt_of_lt_of_le low frame.cursor,unique⟩
  · intro sp row
    exact old.valid.unique sp (space.symm.trans row)
  · intro sp row
    exact old.valid.forkRegions sp (space.symm.trans row)
  · intro sp row
    exact old.valid.stackUnique sp (space.symm.trans row)

theorem reads {base k u} (old : IoStorage base k) (pages : PageStep k u)
    (space : u.space? ⟨0⟩ = k.space? ⟨0⟩) (frame : ParentReads k u) : IoStorage base u := by
  apply old.advance pages space
  refine ⟨(pages old.isolated.1.2).cursor,?_,?_,fun prior sp row => prior sp (space.symm.trans row)⟩
  · intro a m hit
    simpa only [KernelData.mappingAt?,space] using hit
  · intro a m pb hit _ back _ off bound
    obtain ⟨sp,vm,plain⟩ := old.isolated.2
    have atSpace : sp.mappingAt? a = some m := by simpa only [KernelData.mappingAt?,vm,Option.bind_some] using hit
    have safe := old.isolated.1.1 _ vm a m pb atSpace back
    exact (frame.page old.isolated.1.2 _ _ _ hit (ParentBssValid.mapping_noFile plain atSpace) back safe).2.2 _ bound

theorem stores {base k u} (old : IoStorage base k) (edits : StoreEdits k u) : IoStorage base u := by
  induction edits with
  | refl => exact old
  | trans _ _ first last => exact last (first old)
  | page copy =>
    exact old.reads (PageStep.copyFilePage copy) (copyFilePage_space0 old.isolated.2 copy)
      ((privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerStore
        ProvableZdr.Gate.Proof.KernelFrame.ParentReads.copyFilePage) copy)
  | @backing k b sp addr bytes chosen written =>
    have pages : PageStep k {k with backing := b} := .of_frame (.of_tables rfl rfl
      (fun _ t hit => ⟨t,hit,rfl⟩) (Nat.le_of_eq (VM.writeBytes_nextPage written).symm))
    obtain ⟨t,found,vm⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨actor,selected,row⟩ := Option.bind_eq_some_iff.mp found
    by_cases parent : actor = pid1
    · subst actor
      have home := old.valid.pid1Space t row
      have copy : k.copyToUser addr bytes = some {k with backing := b} := by
        simp only [KernelData.copyToUser,found,Option.bind_eq_bind,Option.bind_some,home]
        rw [(privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestCopyLayout ProvableZdr.Gate.Proof.QuietRest.private_pages)
          old.valid (home ▸ vm)]
        simp only [chosen,Option.bind_some,written,Option.pure_def]
      exact old.advance pages rfl (.copy old.valid selected copy)
    · exact old.reads pages rfl (ParentReads.of_stores (.backing chosen written) parent
        (fun _ seen => Option.some.inj (seen.symm.trans selected)))

end IoStorage
end ProvableZdr.Gate.Proof.QuietRest
