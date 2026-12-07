import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFileHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteDomain
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteLoop
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteSmall

/-! A PID 1 model write has a bounded scalar request and no other owner of a
file mapping. Its page charge fits in the space left after the boot files and
checkpoint, including at a short or misaligned transfer. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Files

namespace ModelFile
private theorem writer_frame {h s w d u es c} {k : KernelData}
    (inv : Invariant installed h s w) (observed : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (writer : ModelWriter ⟨s,d,u,es⟩) (frame : WeightsFileFrame 222 s.external k)
    (count : Short.PageCount k.fileSystem) (returned : Files.PageFrame BootPage k u.external) : OnlyModelFile ⟨s,d,u,es⟩ := by
  have shape := shape_before_pid1_call inv observed pid
  have fixed := boot_file_contents_of_history inv.reached (fun edge inHist => (inv.edges edge inHist).files)
  have cap := Short.root_capacity (fun id ne => (frame.others id ne).trans (fixed id ne)) count
  have root : k.fileSystem.root? = s.external.fileSystem.root? := by
    unfold FileSystem.root?; rw [frame.dirs]
  unfold OnlyModelFile
  dsimp only
  rw [returned.tree]
  refine ⟨.inr writer,⟨shape.root,root.trans shape.root,?_⟩,.inl frame.next,?_,cap,
    fun i _ => (frame.metadata i).symm,fun i ne => (frame.others i ne).symm,fun id _ => ?_,?_,?_⟩
  · simpa only [frame.dirs] using shape.directory
  · intro md got
    obtain ⟨kind,mode,owner,group,dir,old,entry⟩ := shape.model md ((frame.metadata 7).symm.trans got)
    exact ⟨kind,mode,owner,group,dir,by rw [frame.dirs]; exact old,entry⟩
  · exact congrArg (fun dirs => Std.TreeMap.get? dirs id) frame.dirs.symm
  · intro dir found
    have prior : s.external.fileSystem.directories.get? 0 = some dir := frame.dirs ▸ found
    exact ⟨dir,prior,rfl,rfl,fun _ _ => rfl,shape.name dir prior⟩
  · intro id content ne found p mem off bound
    have atBoot := (fixed id ne).symm.trans found
    have page : p ∈ (bootRoot gateElf 0).tree.pages := List.mem_flatMap.mpr
      ⟨(id,content),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atBoot,mem⟩
    exact (frame.bytes p (boot_page_lt page) off bound).symm.trans (returned.bytes p page off bound).symm


/-- Every initial write reply on inode 7 satisfies the complete filesystem edge contract. -/
theorem writeReply_holds {h s w u es answers c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 1) (desc : Receive.WeightsFileDescriptor ⟨s,.reply answers,u,es⟩ c) :
    OnlyModelFile ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨f,file,target,fd⟩ := weights_reply_description call desc
  obtain ⟨caller,_,number,args⟩ := Contracts.Wire.initial_write_call call pid nr
  have opened : descriptorFile? s pid1 ((Engine.syscallArguments caller.entry.context).arg1.setWidth 32).toNat = some f := by
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f at file
    simpa only [pid,← args] using file
  have small := Length.pending_request inv src caller number opened target
  have solo := pending_no_child inv src caller number opened target
  have domain := inv.endpoint.refined.lifetime.domain
  rw [solo] at domain
  have current := (actor_of_call call).trans (congrArg some pid)
  obtain ⟨r,ran,finish⟩ := pid1_dispatch inv.endpoint.pid1Process step call pid
  rw [nr] at ran
  have ro := reached_model_read_only inv.reached (fun e mem => (inv.edges e mem).files)
  obtain ⟨v,out,count,frame⟩ := Short.dispatch (weights_storage inv src) ro
    (fun size pages found => (src.machine.file7.vm size pages found).noMappings domain) fd target
    (by simpa only [args] using small) ran
  have tasks := write_tables_of_defaults inv.endpoint.pid1Process inv.endpoint.pid1Quiet current
    src.machine.defaultActions target fd ran
  have quiet (t : Task) (found : r.kernel.task? pid1 = some t) :
      t.signalPending = false ∧ t.rseq = none := by
    have before : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
    exact ⟨inv.endpoint.pid1Quiet.not_pending before,src.machine.childCalls.rseq pid1 t before⟩
  exact writer_frame inv call pid (Receive.weights_write_policy call pid nr desc).1 frame count
    (quiet_return_unregistered out quiet finish)
end ModelFile

/-- The only external dependency is PID 1's mask at creation. -/
theorem modelWriterReplies_of_umask (umask : Pid1Umask) : ModelWriterReplies := by
  intro h s w u es answers tid caller inv src _ _ _ _ step _ _ writer
  obtain ⟨c,call,pid,which⟩ := writer
  rcases which with ⟨nr,flags,path⟩ | ⟨nr,desc⟩
  · rcases List.mem_cons.mp flags with create | trunc
    · exact ModelFile.createReply umask inv src step call pid nr (BitVec.eq_of_toNat_eq create)
    · exact ModelFile.truncateReply inv src step call pid nr
        (BitVec.eq_of_toNat_eq (List.mem_singleton.mp trunc)) ⟨c,call,pid,.inl ⟨nr,flags,path⟩⟩
  · exact ModelFile.writeReply_holds inv src step call pid nr desc

end ProvableZdr.Gate.Proof.Pid1Entries
