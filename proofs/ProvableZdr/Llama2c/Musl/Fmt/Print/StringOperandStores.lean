import ProvableZdr.Llama2c.Musl.Fmt.Print.StringOperandState

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore
set_option maxRecDepth 4096

private abbrev dispStores (B : BitVec 64) : List Range :=
  [(B+176#64,4),(B+160#64,4),(B+200#64,4),(B+176#64,8),(B+56#64,8),(B+440#64,4),(B+256#64,8),(B+176#64,4)]

private theorem dispFoot (m : KernelData) (B : BitVec 64) (j : Fin 6) :
    KeptBytes m (dispatched m (B+64#64) (B+440#64) .pointer j (B+1136#64)) (dispStores B) := by
  unfold dispatched letterStore fetched poppedMem popLink directiveMem
  simp only [Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
  exact (((((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
    (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

private abbrev prefixStores (B : BitVec 64) : List Range :=
  [(B+120#64,4),(B+160#64,4),(B+192#64,8),(B+56#64,8)]

private theorem prefixFoot (m : KernelData) (B : BitVec 64) (n l : Nat) :
    KeptBytes m (prefixLink m (B+64#64) n l) (prefixStores B) := by
  unfold prefixLink
  simp only [Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
  exact (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

/-- The parser and scan consume exactly one register argument. The last
prefix stores supply all four reloads in the writer's continuation. -/
theorem prefixState {B D L core n i m mid fmt ptr bs v d} (h : SnLive B D L core n i m)
    (j : Fin 6) (idx : j.val=i)
    (changed : KeptBytes (dispatched m (B+64#64) (B+440#64) .pointer j (B+1136#64)) mid (stringChanges (B+64#64)))
    (prec : memLoad mid (B+64#64+136#64) 32=u32 bs.length)
    (site : PrefixSite v mid (B+64#64) fmt (stringFile B) ptr n (stringOutput bs) d) :
    SnLive B D L core n (i+1) d.mem ∧ snBytes D (stringFile B) d.mem=snBytes D (stringFile B) m ∧
    memLoad d.mem (stringFile B) 32=memLoad m (stringFile B) 32 ∧ PrefixFooter d.mem (B+64#64) n (stringOutput bs) := by
  have file := h.file.choose_spec.choose_spec.2
  have fr := file.frame
  have low := fr.low
  let dm := dispatched m (B+64#64) (B+440#64) .pointer j (B+1136#64)
  have disp := dispFoot m B j
  have prefix_ : KeptBytes mid d.mem (prefixStores B) := by rw [site.memory]; exact prefixFoot ..
  have step := (disp.trans changed).trans prefix_
  have inside : ∀ w∈(dispStores B ++ stringChanges (B+64#64)) ++ prefixStores B, SnLocal B w := by
    intro w hw
    simp only [dispStores,prefixStores,stringChanges,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold SnLocal <;> sn_arith low
  have gpD : memLoad dm (B+440#64) 32=u32 (8*(i+1)) := by
    unfold dm dispatched letterStore fetched poppedMem
    scan_simp [fr.hitL,fr.skipL,popLink,directiveMem,idx]
  have gp : memLoad d.mem (B+440#64) 32=u32 (8*(i+1)) := by
    refine Eq.trans ?_ gpD
    apply frameLoad (fr.ofSpace disp.space) (Apart.of_space' disp.space file.apart) file.out.low (changed.trans prefix_)
      (by sn_arith low) (by sn_arith low)
    intro w hw
    simp only [stringChanges,prefixStores,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inl ⟨by sn_arith low,by sn_arith low,by sn_arith low⟩
  obtain ⟨live,bytes,flags⟩ := h.locals step inside gp
  have midFr := fr.ofSpace (disp.trans changed).space
  have bound := file.bound
  have fit := file.fit
  have sum := h.file.choose_spec.choose_spec.1
  refine ⟨live,bytes,flags,⟨live.saved.region,?_,?_,?_,?_,fun bad => by contradiction,by unfold intMax; omega⟩⟩
  all_goals simp only [Scan.add_add_lit,BitVec.reduceAdd] at prec
  all_goals rw [site.memory]; unfold prefixLink
  all_goals scan_simp [midFr.hitL,midFr.skipL,prec,stringOutput]

theorem payloadState {B D L core sent i m fmt ptr n bs v d} (h : SnLive B D L core sent i m)
    (site : PayloadSite v m (B+64#64) fmt (stringFile B) ptr n (stringOutput bs) d) :
    SnLive B D L core sent i d.mem ∧ snBytes D (stringFile B) d.mem=snBytes D (stringFile B) m ∧
    memLoad d.mem (stringFile B) 32=memLoad m (stringFile B) 32 ∧
    memLoad d.mem (B+64#64+136#64) 32=u32 n := by
  have fr := h.saved.region
  have frame := h.file.choose_spec.choose_spec.2.frame
  have low := frame.low
  have step : KeptBytes m d.mem [(B+64#64+136#64,4),(B+64#64-8#64,8)] := by
    rw [site.memory]; exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  have gp : memLoad d.mem (B+440#64) 32=u32 (8*i) := by
    rw [site.memory]; unfold payloadLink; scan_simp [frame.skipL,h.gp]
  obtain ⟨live,bytes,flags⟩ := h.locals step (by
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> unfold SnLocal <;> sn_arith low) gp
  refine ⟨live,bytes,flags,?_⟩
  rw [site.memory]; unfold payloadLink; scan_simp [frame.skipL,frame.hitL]

end ProvableZdr.Llama2c.Musl.Fmt.Print
