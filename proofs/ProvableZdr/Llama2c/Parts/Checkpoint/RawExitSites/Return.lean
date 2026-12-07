import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointShortExit
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Admission
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Landing
import ProvableZdr.Llama2c.RunState.Machine.WriterGlobals

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
open Basic Llama2c.ReadCheckpoint ProvableZdr.Llama2c.RunState.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Spec Composition Composition.CallLegs Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open ProvableZdr.Llama2c.RunState.Machine WriteRequest

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem literalErrnoApart {l c core writer} (ad : LiteralAdmission l c core writer)
    {a : Ptr} {n : Nat} (small : a.toNat+n≤0x419000) (off : NumDisjoint (a,n) (0x4180ac,4)) :
    ∀ r ∈ errnoRanges writer, Apart writer.mem a n r.1 r.2 := by
  intro r hr
  rcases StateConstructor.errnoRange hr with ⟨k,member,rfl⟩|rfl
  · have hk : k≤144 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
    exact ad.window.outApart ⟨Nat.le_trans small (by decide),.inl (Nat.le_trans small ad.floor)⟩
      ⟨k,by omega,by change 8≤k+8;omega,rfl⟩
  · change Apart _ a n (Musl.errnoSlot (prepared writer) (word writer.args 53)) 4
    rw [ad.errno]; exact ad.window.injective.apart (Nat.le_trans small (by decide)) (by decide) off

/-- Both successful and failed kernel replies preserve the static words
    outside stderr and errno, and return a drained stderr FILE. -/
theorem checkpointLiteralReturnStore {l c core writer p before raw kernel resumed regs o above}
    (site : LiteralWriterAt p 13 c core writer) (ad : LiteralAdmission l c core writer)
    (window : Window c.mem c.rsp 2208 above) (top : 8 ≤ above) (floor : 0x419000 ≤ c.rsp.toNat-2208)
    (fileAt : Fwrite.fp c = stderr)
    (post : PipeWrite.Post writer 2 l.ports.sink l.tid before raw kernel resumed regs o) :
    MessageStore c o.store := by
  have kept := post.keeps ad.scratch
  have stream := post.stream site.input ad.scratch site.file (.inr rfl) (by
    rw [ad.file]; exact literalErrnoApart ad (by decide) (.inl (by decide)))
  rw [ad.file] at stream
  refine ⟨kept.1.trans site.kept.space, ?_, stream.1, stream.2⟩
  intro a bits small f e
  have bound := Nat.le_trans small (by decide : 0x419000 ≤ Memory.userLimit)
  apply Eq.trans _ (site.loadOffFile window top fileAt f (Nat.le_trans small floor))
  apply kept.2 _ _ bound
  intro r member
  rcases List.mem_append.mp member with saved|file
  · rcases List.mem_append.mp saved with spills|errno
    · exact ad.window.outApart ⟨bound,.inl (Nat.le_trans small ad.floor)⟩
        (slotsIn writer rfl (by decide) (by decide) _ r spills)
    · exact literalErrnoApart ad small e r errno
  · obtain rfl := List.mem_singleton.mp file
    change Apart _ a (bits/8) (WriteRequest.file writer) 232
    rw [ad.file]; exact ad.window.injective.apart bound (by decide) f

/-- The two fixed diagnostics have already closed the checkpoint FILE.
    Restore all three static streams and the head of the empty list. -/
theorem checkpointReturnedTable {c m} (fr : MessageStore c m) (tab : ExitFileTable [] c.mem) :
    ExitFileTable [] m := by
  have read {a n} (old : Readable c.mem a n) : Readable m a n := Musl.Stdio.Exit.readableOfSpace fr.space old
  have head : memLoad m ListAdd.head 64 = memLoad c.mem ListAdd.head 64 :=
    fr.load _ _ (by decide) (.inr (by decide)) (.inl (by decide))
  refine ⟨.inl rfl,read tab.head,Musl.Stdio.Exit.writableOfSpace fr.space tab.headWritable,head.trans tab.links,
    ?_,⟨read tab.flag.1,(fr.load _ _ (by decide) (.inr (by decide)) (.inl (by decide))).trans tab.flag.2⟩,
    fr.file,?_,?_⟩
  · intro r hr
    refine ⟨read (tab.refs r hr).1,Eq.trans ?_ (tab.refs r hr).2⟩
    simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> exact fr.load _ _ (by decide)
      (by first | exact .inl (by decide) | exact .inr (by decide)) (.inl (by decide))
  · intro p hp
    obtain ⟨kind,rep⟩ := tab.objects p hp
    rcases hp with which|which|rfl|⟨f,h,_⟩
    · exact ⟨_,rep.ofFields fr.space (fr.otherField (.inl which))⟩
    · exact ⟨_,rep.ofFields fr.space (fr.otherField (.inr which))⟩
    · exact ⟨_,fr.file⟩
    · cases h
  · intro p hp
    obtain ⟨access,drained,consumed⟩ := tab.windows p hp
    refine ⟨WriteRequest.fileAccessOfSpace access fr.space,?_⟩
    rcases hp with which|which|rfl|⟨f,h,_⟩
    · exact ⟨(fr.otherField (.inl which) 40 64 (by decide)).trans (drained.trans (fr.otherField (.inl which) 56 64 (by decide)).symm),
        (fr.otherField (.inl which) 8 64 (by decide)).trans (consumed.trans (fr.otherField (.inl which) 16 64 (by decide)).symm)⟩
    · exact ⟨(fr.otherField (.inr which) 40 64 (by decide)).trans (drained.trans (fr.otherField (.inr which) 56 64 (by decide)).symm),
        (fr.otherField (.inr which) 8 64 (by decide)).trans (consumed.trans (fr.otherField (.inr which) 16 64 (by decide)).symm)⟩
    · exact ⟨(stderrBounds fr.file).1,fr.file.noPendingRead (.inr rfl)⟩
    · cases h

/-- The actual callback and public fwrite returns restore the reader at the
    ReadCheckpoint.block immediately after the diagnostic call. -/
theorem CheckpointLiteral.returnSpan {b body msg pc} (site : CheckpointLiteral b body msg pc)
    {c core writer fd id tid before raw kernel resumed v o}
    (frame : PipeWrite.FwriteFrame c core writer) (scratch : Scratch writer)
    (post : PipeWrite.Post writer fd id tid before raw kernel resumed v o)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v resumed []) o)
    (ret : c.ret = pc) :
    ∃ result body' exitPC, c.Returns result ∧ result.store = o.store ∧ ReaderExitCall (b+1) body' exitPC ∧
      Span 57 (WriteRequest.block 12 Fn.__stdio_write.b12 v resumed (Fwrite.frames (frames (b+1) pc [])))
        (ReadCheckpoint.block (b+1) body' result.values result.store []) := by
  obtain ⟨result, abi, mem, _, steps⟩ := PipeWrite.fwriteReturn frame scratch post path
  have tag := abi.1.trans (congrArg (fun pc : Ptr => some (⟨64,pc⟩ : Value)) ret)
  have enter := Thread.enter_of_blocks WriteRequest.lookup (b:=12) (body:=Fn.__stdio_write.b12 place___stdio_write)
    rfl v resumed (Fwrite.frames (frames (b+1) pc []))
  cases site
  · refine ⟨result,_,_,abi,mem,.failedMmap,?_⟩
    have pop := retTo (body:=Fn.read_checkpoint.b28 place_read_checkpoint) (i:=28) (s:=[]) (by rfl) tag
    exact spanOfChecked (certifiedSites MessageCorridors.returnSites) (steps _ _ pop) (originOfEnter enter).1
      (by exact (by decide +kernel : unchecked (accepts MessageCorridors.returnSites)
        (.atBlock "read_checkpoint" 28 []) 57 false (.atBlock "__stdio_write" 12 [some ("fwrite",3),some ("read_checkpoint",28)]) = false))
  · refine ⟨result,_,_,abi,mem,.failedReopen,?_⟩
    have pop := retTo (body:=Fn.read_checkpoint.b30 place_read_checkpoint) (i:=30) (s:=[]) (by rfl) tag
    exact spanOfChecked (certifiedSites MessageCorridors.returnSites) (steps _ _ pop) (originOfEnter enter).1
      (by exact (by decide +kernel : unchecked (accepts MessageCorridors.returnSites)
        (.atBlock "read_checkpoint" 30 []) 57 false (.atBlock "__stdio_write" 12 [some ("fwrite",3),some ("read_checkpoint",30)]) = false))

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
