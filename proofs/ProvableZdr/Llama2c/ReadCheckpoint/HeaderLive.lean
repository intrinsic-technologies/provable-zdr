import ProvableZdr.Llama2c.ReadCheckpoint.LiveFile
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSequence

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

private theorem pushAt {q fp fx v w args m pc} (live : LiveBoundary q fp v m)
    (file : fx=fp) (rsp : word args 4=slot w) (slotEq : slot w=slot v)
    (fs : word args 53=word v 53) (size : word args 13=word v 13) :
    AtFileCall q (laterCall pc w args m) fx := by
  obtain ⟨H,h⟩ := live
  refine ⟨H,?_⟩
  change FileLive q H fx (word args 4) (word args 53) (word args 13) (memStore m (slot w) pc)
  rw [file,rsp,slotEq,fs,size]
  exact h.push pc

private theorem firstPush {q v m w args} (live : LiveBoundary q (word v 0) v m)
    (test : RegistersKeptBut [19] v w) (move : Fread1Args w args) :
    AtFileCall q (firstCall w args m) (Fread.fp (firstCall w args m)) := by
  have kept := move.2.2.2.2.2.2
  apply pushAt live (pc:=0x401faf) (rsp:=move.2.2.2.2.2.1)
  · exact move.2.2.2.1.trans (congrArg (X86Proofs.Lift.Value.get 64) (test.get 0 (by decide) (by decide)))
  · exact congrArg (fun a : X86Proofs.Lift.Value => a.get 64-8) (test.get 4 (by decide) (by decide))
  · exact congrArg (X86Proofs.Lift.Value.get 64) ((kept.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide)))
  · exact congrArg (X86Proofs.Lift.Value.get 64) ((kept.get 13 (by decide) (by decide)).trans (test.get 13 (by decide) (by decide)))

private theorem laterPush {q v m w x args dst sz pc changed} (live : LiveBoundary q (word v 3) v m)
    (test : RegistersKeptBut [19] v w) (again_ : RegistersKeptBut changed w x)
    (stable : ∀ i∈[3,4,13,53], i∉changed)
    (move : FreadArgs dst sz x args) :
    AtFileCall q (laterCall pc x args m) (Fread.fp (laterCall pc x args m)) := by
  have reg (i : Fin X86Proofs.Lift.Reg.count) (ok : i.val∈[3,4,13,53]) : word x i.val i.isLt=word v i.val i.isLt := by
    have testKeeps : ∀ j∈[3,4,13,53], j∉([19] : List Nat) := by decide
    exact congrArg (X86Proofs.Lift.Value.get 64) ((again_.get i.val i.isLt (stable _ ok)).trans
      (test.get i.val i.isLt (testKeeps _ ok)))
  have kept := move.2.2.2.2.2
  apply pushAt live (rsp:=move.2.2.2.2.1)
  · exact move.2.2.2.1.trans (reg 3 (by decide))
  · exact congrArg (fun a : Ptr => a-8) (reg 4 (by decide))
  · exact (congrArg (X86Proofs.Lift.Value.get 64) (kept.get 53 (by decide) (by decide))).trans (reg 53 (by decide))
  · exact (congrArg (X86Proofs.Lift.Value.get 64) (kept.get 13 (by decide) (by decide))).trans (reg 13 (by decide))

/-- The file and call returned by fread, together with its reply suffix
    and the split of the reader history at that call. -/
def HeaderOutcome (s : HeaderSequence) (q : ReaderFile) (v : Regs) (m : KernelData) (rs : Replies) : Prop :=
  ∃ c pc pos prior suffix, AtFileCall q c (Fread.fp c) ∧
    CheckpointItem c q.above s.initial s.inode s.pages s.body pos ∧ rs=prior++suffix ∧
    Fread.regularSpec.post c ⟨v,some ⟨64,pc⟩,m⟩ suffix

/-- Propagate a caller invariant across the actual pushes and fread returns,
    including the last call when its item count is zero. -/
theorem HeaderSequence.itemOutcomeWith {s : HeaderSequence} {q : ReaderFile} (depth : s.above=q.above)
    {J : KernelData → Prop}
    (opened : ∀ v m log, s.opened v m log → word v 0≠0 → LiveBoundary q (word v 0) v m ∧ J m)
    (push : ∀ {v m fp}, LiveBoundary q fp v m → ∀ pc : Ptr, J m → J (memStore m (slot v) pc))
    (read : ∀ {c pos o rs}, AtFileCall q c (Fread.fp c) → CheckpointItem c q.above s.initial s.inode s.pages s.body pos →
      Fread.regularSpec.post c o rs → J c.mem → J o.store)
    {P v m log} (member : P∈[s.magic,s.version,s.config,s.classifier,s.groupSize]) (seen : P v m log) :
    HeaderOutcome s q v m log ∧ J m := by
  have first {c rs} (located : FirstSite s.opened c rs) : AtFileCall q c (Fread.fp c) ∧ J c.mem := by
    obtain ⟨v,m,w,args,op,nz,test,move,rfl⟩ := located
    have live := opened v m rs op nz
    refine ⟨firstPush live.1 test move,?_⟩
    have sp : slot w=slot v := congrArg (fun z : X86Proofs.Lift.Value => z.get 64-8) (test.get 4 (by decide) (by decide))
    change J (memStore m (slot w) (0x401faf : Ptr)); rw [sp]; exact push live.1 _ live.2
  have step {pos pc site v m log} (out : ItemResult s.above s.initial s.inode s.pages s.body pos pc site v m log)
      (ok : word v 0=1) (enter : ∀ c prior, site c prior → AtFileCall q c (Fread.fp c) ∧ J c.mem) :
      LiveBoundary q (word v 3) v m ∧ J m := by
    obtain ⟨c,prior,suffix,loc,it,_,post⟩ := out
    have h := enter c prior loc
    exact ⟨(depth ▸ it).liveAfter h.1 post ok,read h.1 (depth ▸ it) post h.2⟩
  have next {v m w x args dst sz pc changed} (live : LiveBoundary q (word v 3) v m ∧ J m)
      (test : RegistersKeptBut [19] v w) (again_ : RegistersKeptBut changed w x)
      (stable : ∀ i∈[3,4,13,53], i∉changed) (move : FreadArgs dst sz x args) :
      AtFileCall q (laterCall pc x args m) (Fread.fp (laterCall pc x args m)) ∧ J (laterCall pc x args m).mem := by
    have sp : slot x=slot v := congrArg (fun z : X86Proofs.Lift.Value => z.get 64-8)
      ((again_.get 4 (by decide) (stable 4 (by decide))).trans (test.get 4 (by decide) (by decide)))
    refine ⟨laterPush live.1 test again_ stable move,?_⟩
    change J (memStore m (slot x) pc); rw [sp]; exact push live.1 _ live.2
  have second {c rs} (located : VersionSite s.magic c rs) : AtFileCall q c (Fread.fp c) ∧ J c.mem := by
    obtain ⟨v,m,w,x,args,prev,ok,t,t',mv,rfl⟩ := located
    exact next (step prev ok (fun _ _ l => first l.2)) t t' (by decide) mv
  have config {c rs} (located : ConfigSite s.version c rs) : AtFileCall q c (Fread.fp c) ∧ J c.mem := by
    obtain ⟨v,m,w,x,args,prev,ok,t,t',mv,rfl⟩ := located
    exact next (step prev ok (fun _ _ l => second l.2)) t t' (by decide) mv
  have one {c rs} (located : LocalSite s.config 19 1 0x40202b c rs) : AtFileCall q c (Fread.fp c) ∧ J c.mem := by
    obtain ⟨v,m,w,args,prev,ok,t,mv,rfl⟩ := located
    exact next (step (show s.config _ _ _ from prev) ok (fun _ _ l => config l.2)) t (changed:=[]) (fun _ _ => rfl) (by decide) mv
  have group {c rs} (located : LocalSite s.classifier 28 4 0x40204c c rs) : AtFileCall q c (Fread.fp c) ∧ J c.mem := by
    obtain ⟨v,m,w,args,prev,ok,t,mv,rfl⟩ := located
    exact next (step (show s.classifier _ _ _ from prev) ok (fun _ _ l => one l.2)) t (changed:=[]) (fun _ _ => rfl) (by decide) mv
  have capture {pos pc site} (out : ItemResult s.above s.initial s.inode s.pages s.body pos pc site v m log)
      (atCall : ∀ c prior, site c prior → AtFileCall q c (Fread.fp c) ∧ J c.mem) : HeaderOutcome s q v m log ∧ J m := by
    obtain ⟨c,prior,last,loc,item,hist,post⟩ := out
    have call := atCall c prior loc
    exact ⟨⟨c,pc,pos,prior,last,call.1,depth ▸ item,hist,post⟩,read call.1 (depth ▸ item) post call.2⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact capture seen (fun _ _ loc => first loc.2)
  · exact capture seen (fun _ _ loc => second loc.2)
  · exact capture seen (fun _ _ loc => config loc.2)
  · exact capture seen (fun _ _ loc => one loc.2)
  · exact capture seen (fun _ _ loc => group loc.2)

theorem HeaderSequence.itemOutcome {s : HeaderSequence} {q : ReaderFile} (depth : s.above=q.above)
    (opened : ∀ v m log, s.opened v m log → word v 0≠0 → LiveBoundary q (word v 0) v m)
    {P v m log} (member : P∈[s.magic,s.version,s.config,s.classifier,s.groupSize]) (seen : P v m log) :
    HeaderOutcome s q v m log :=
  (s.itemOutcomeWith depth (J:=fun _ => True) (fun v m log op ok => ⟨opened v m log op ok,trivial⟩)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) member seen).1

/-- Each checked call reuses the same reader stack slot. The singleton FILE,
allocator and size destination survive all five successful item reads. -/
theorem HeaderSequence.groupLive {s : HeaderSequence} {q : ReaderFile} (depth : s.above=q.above)
    (opened : ∀ v m log, s.opened v m log → word v 0≠0 → LiveBoundary q (word v 0) v m)
    {v m log} (group : s.groupSize v m log) (ok : word v 0=1) : LiveBoundary q (word v 3) v m := by
  obtain ⟨_,_,_,_,_,entry,item,_,post⟩ := s.itemOutcome depth opened (P:=s.groupSize) (by simp) group
  exact item.liveAfter entry post ok

end ProvableZdr.Llama2c.ReadCheckpoint
