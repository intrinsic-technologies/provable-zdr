import ProvableZdr.Llama2c.ReadCheckpoint.HeaderLive
import ProvableZdr.Llama2c.ReadCheckpoint.OffsetLive
import ProvableZdr.Llama2c.ReadCheckpoint.TellSite

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem SoughtStream.live {s q v m rs} (out : SoughtStream s v m rs)
    (initial : ∀ u k prior, s.groupSize u k prior → word u 0=1 → LiveBoundary q (word u 3) u k) :
    LiveBoundary q (word v 3) v m := by
  obtain ⟨prev,store,prior,w,args,_,desc,group,ok,test,move,ready,_,_,_,post⟩ := out
  obtain ⟨H,h⟩ := initial _ _ _ group ok
  let d := seekCall w args store
  have file : Fseek.fp d=word prev 3 := move.1.trans (congrArg (X86Proofs.Lift.Value.get 64) (test.get 3 (by decide) (by decide)))
  have slotEq : slot w=slot prev := congrArg (fun a : X86Proofs.Lift.Value => a.get 64-8) (test.get 4 (by decide) (by decide))
  have sp : d.rsp=slot prev := move.2.2.2.1.trans slotEq
  have frame : FileLive q H (Fseek.fp d) d.rsp (word prev 53) (word prev 13) d.mem := by
    change FileLive _ _ _ _ _ _ (memStore (groupWord w store) (slot w) (0x40206f : Ptr))
    rw [file,sp,slotEq]
    exact (h.groupStore _).push _
  have rbx : word v 3=Fseek.fp d := post.1.1.2.2.1.trans
    ((congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm)
  have rsp : slot v=d.rsp := by
    have r : word v 4=d.rsp+8 := post.1.1.2.1
    unfold slot; rw [r]; bv_omega
  have fs : word v 53=word prev 53 := (congrArg Prod.fst post.1.1.2.2.2.2.2.2.2.2).trans
    (congrArg (X86Proofs.Lift.Value.get 64) ((move.2.2.2.2.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide))))
  have size : word v 13=word prev 13 := post.1.1.2.2.2.2.2.1.trans
    (congrArg (X86Proofs.Lift.Value.get 64) ((move.2.2.2.2.get 13 (by decide) (by decide)).trans (test.get 13 (by decide) (by decide))))
  refine ⟨H,?_⟩
  rw [rbx,rsp,fs,size]
  exact frame.afterSeek ready post.1

theorem SoughtStream.consumed {s v m rs} (out : SoughtStream s v m rs) : Fflush.consumed m (word v 3) := by
  obtain ⟨prev,store,prior,w,args,_,desc,group,ok,test,move,ready,_,_,_,post⟩ := out
  let d := seekCall w args store
  have rbx : word v 3=Fseek.fp d := post.1.1.2.2.1.trans
    ((congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm)
  obtain ⟨_,first,last,_,_⟩ := seekEndFile post.1 ready
  rw [rbx]; exact first.trans last.symm

private theorem FileLive.consumedAfter {q H p rsp fs size m k ws} (h : FileLive q H p rsp fs size m)
    (closed : Fflush.consumed m p) (frame : Basic.Frame.Survives m k ws)
    (pieces : ∀ x∈ws, Within x (windowRange rsp 2208 q.above)) : Fflush.consumed k p := by
  have apart := h.stackApart pieces
  have file : FileRep m p .checkpoint := (h.stdio.heapFiles ⟨p,.checkpoint⟩ (List.mem_singleton_self _)).2.2.1
  have at_ (off : Nat) (end_ : off+8≤Musl.Stdio.fileBytes) : field k p off 64=field m p off 64 := by
    have addr := toNat_add_ofNat file.readable.1 (i:=off) (by omega)
    have sub : Within (p+BitVec.ofNat 64 off,8) (p,Musl.Stdio.fileBytes) := by
      change p.toNat≤(p+BitVec.ofNat 64 off).toNat ∧ (p+BitVec.ofNat 64 off).toNat+8≤p.toNat+Musl.Stdio.fileBytes
      rw [addr]; omega
    apply frame.load (Basic.Frame.Mapped.of_readable (file.readable.sub sub.1 sub.2))
    intro x hx
    exact ((apart.streams p (.inr (.inr (.inr ⟨⟨p,.checkpoint⟩,List.mem_singleton_self _,rfl⟩))) x hx).symm.sub file.readable.1 sub.1 sub.2).symm
  exact (at_ 8 (by decide)).trans (closed.trans (at_ 16 (by decide)).symm)

theorem ToldStream.charged {s q v m rs} (out : ToldStream s v m rs)
    (live : ∀ u k prior, SoughtStream s u k prior → LiveBoundary q (word u 3) u k) :
    ∃ H, FileCharge q.initial H ∧ Told q.session q.E H q.tp q.above q.phase q.tid v m := by
  obtain ⟨prev,store,prior,args,suffix,desc,before,move,ready,_,_,post,_,df⟩ := out
  obtain ⟨H,h⟩ := live _ _ _ before
  let d := tellCall prev args store
  have file : Ftell.fp d=word prev 3 := move.1
  have sp : d.rsp=slot prev := move.2.1
  have frame : FileLive q H (Ftell.fp d) d.rsp (word prev 53) (word prev 13) d.mem := by
    rw [file,sp]; exact h.push _
  have drained : Fflush.consumed d.mem (Ftell.fp d) := by
    rw [file]; apply h.consumedAfter before.consumed (Basic.Frame.Survives.ofKeptBytes (KeptBytes.store store (slot prev) (0x402077 : Ptr)))
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact HeapHere.within h.heap.window ⟨0,by decide,by simpa using h.top,by simp⟩
  have drained' := frame.consumedAfter drained (Basic.Frame.ftell_survives ready post.1) (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact HeapHere.within frame.heap.window ⟨24,by decide,by dsimp; omega,rfl⟩)
  have rbx : word v 3=Ftell.fp d := post.1.1.2.2.1.trans
    ((congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.get 3 (by decide) (by decide))).trans file.symm)
  have rsp : slot v=d.rsp := by
    have r : word v 4=d.rsp+8 := post.1.1.2.1
    unfold slot; rw [r]; bv_omega
  have fs : word v 53=word prev 53 := (congrArg Prod.fst post.1.1.2.2.2.2.2.2.2.2).trans
    (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.get 53 (by decide) (by decide)))
  have size : word v 13=word prev 13 := post.1.1.2.2.2.2.2.1.trans
    (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.get 13 (by decide) (by decide)))
  have held := frame.afterTell ready post.1
  obtain ⟨_,_,_,_,core⟩ := post.1
  exact ⟨H,held.charge,rsp ▸ held.layout,rsp ▸ held.heap,rbx ▸ held.stdio,held.top,by rw [size,rsp]; exact held.sizeIn,
    size ▸ held.sizeWrite,rsp ▸ held.returnWrite,rbx ▸ drained',rsp ▸ held.align,fs.trans held.fsEq,df,held.current,core.2.2.1⟩

/-- Concrete reader history at its five fread sites and both seeks. -/
abbrev checkpointHeader (c : Call) (initial : KernelState) (entryTid : Tid) (body : List UInt8)
    (s : Session) (E : HeapEnv) (H : HeapState) (tp : Ptr) (above : Nat) (phase : InputPhase) (tid : Tid)
    (pages : ReadFileVector.Pages) : HeaderSequence :=
  ⟨OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid,above+96,initial,s.ckpt,pages,body⟩

/-- At block 16 the size store and fclose precondition follow from the
original reader placement and the actual header, seek and tell reply histories. -/
theorem AtEntry.chargedTold {c initial entryTid body s E H tp above phase tid pages}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (sizeIn : Within (word c.args 9,8) (windowRange (atFopen c).rsp 2208 (above+96)))
    (sizeWrite : Writable code c.mem (word c.args 9) 8) :
    let before := ToldStream (checkpointHeader c initial entryTid body s E H tp above phase tid pages)
    ∀ v m rs, before v m rs → ∃ J, FileCharge H J ∧ Told s E J tp (above+96) phase tid v m := by
  intro before v m rs told
  let q : ReaderFile := ⟨s,E,tp,above+96,phase,tid,H⟩
  apply ToldStream.charged (q:=q) told
  intro u k log sought
  apply SoughtStream.live sought
  intro regs mem prior group ok
  apply HeaderSequence.groupLive (q:=q) rfl _ group ok
  intro v m rs opened nz
  exact entry.openedLive full foreign below sizeIn sizeWrite opened nz

/-- At block 16 the size store and fclose precondition follow from the
original reader placement and the actual header, seek and tell reply histories. -/
theorem AtEntry.closeAfterTell {S : Callees} (plan : Plan S) {c initial entryTid body s E H tp above phase tid pages}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (sizeIn : Within (word c.args 9,8) (windowRange (atFopen c).rsp 2208 (above+96)))
    (sizeWrite : Writable code c.mem (word c.args 9) 8) :
    let before := ToldStream (checkpointHeader c initial entryTid body s E H tp above phase tid pages)
    ∀ v m rs, before v m rs → Writable code m (word v 13) 8 ∧ Writable code m (slot v) 8 ∧
      ∀ args, FileArgs v args → Calls plan (relax (Fclose.invariantSpec tid)) args (closeStore v m)
        0x402083 (ClosedStream before s E tp (above+96) phase tid) rs := by
  apply checkpointClose plan
  intro v m rs told
  obtain ⟨J,_,atTell⟩ := entry.chargedTold full foreign below sizeIn sizeWrite v m rs told
  exact ⟨J,atTell⟩

end ProvableZdr.Llama2c.ReadCheckpoint
