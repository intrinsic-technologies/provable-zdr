import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Musl.Stdio.HeapDistinct

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

private theorem mallocLinks {m k fs h prev} (old : Linked m prev h fs)
    (same : ∀ f∈fs, ∀ off∈[104,112], field k f.ptr off 64=field m f.ptr off 64) : Linked k prev h fs := by
  induction fs generalizing h prev with
  | nil => exact old
  | cons f rest ih =>
    obtain ⟨head,back,next⟩ := old
    exact ⟨head,(same f List.mem_cons_self 104 (by decide)).trans back,by
      rw [same f List.mem_cons_self 112 (by decide)]
      exact ih next (fun x hx => same x (List.mem_cons_of_mem _ hx))⟩

/-- The same FILE list survives a builder malloc, including the tokenizer
    stream during piece allocation. Static fields are retained in the caller's
    keep list, and the FILE allocation and its buffer survive as live bytes. -/
theorem mainStreamsAfterMalloc {hc : HeapCall} {o H' R below above session phase fs}
    (layout : Llama2c.ReadCheckpoint.StdioLayout hc.E hc.tp R below above)
    (old : HeapInv hc.E hc.call.mem hc.H) (post : HeapPost hc o H')
    (payload : BytesKept hc.call.mem o.store hc.H.allocs) (live : ∀ x∈hc.H.allocs, x∈H'.allocs)
    (statics : ∀ x∈FileHeap.staticRanges, x∈hc.keep)
    (streams : StdioInv session (FileHeap.owns hc.H) fs phase hc.call.mem) :
    StdioInv session (FileHeap.owns H') fs phase o.store := by
  have write {p n} (f : FileHeap.Foreign hc.E p n) (wr : Writable Img.code hc.call.mem p n) :
      Writable Img.code o.store p n := layout.codeEq ▸
    FileHeap.foreignWritable old post f (layout.codeEq ▸ wr) layout.instructions
  have head {p k} (member : (p,k)∈Fclose.statics) : (p,Musl.Stdio.fileBytes)∈hc.keep := by
    apply statics
    simp only [Fclose.statics,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have staticFile {p k} (h : (p,k)∈Fclose.statics) (rep : FileRep hc.call.mem p k) : FileRep o.store p k := by
    obtain ⟨lo,hi,blo,bhi⟩ := statics_in _ h
    have f := dataForeign layout.data lo (Nat.le_trans hi (by decide))
    have b := dataForeign layout.data blo bhi
    exact rep.words (FileHeap.foreignReadable old post f rep.readable) (write f rep.writable)
      (FileHeap.foreignReadable old post b rep.bufRead) (write b rep.bufWrite)
      (fun off bits member => FileHeap.fieldKept post.keep (head h) (repWordsFit _ member).2)
  have global {p bits} (member : (p,bits)∈Refill.globalWords) :
      FileHeap.Foreign hc.E p (bits/8) ∧ memLoad o.store p bits=memLoad hc.call.mem p bits := by
    obtain ⟨lo,hi⟩ := globalWords_in (p,bits) member
    obtain ⟨base,len,off,hb,eq,fit⟩ := FileHeap.staticWordsCovered member
    exact ⟨dataForeign layout.data lo hi,coveredLoad post ⟨base,len,off,statics _ hb,eq,fit⟩ (Nat.le_refl _)⟩
  have cell {p bits} (member : (p,bits)∈Refill.globalWords) (rd : Readable hc.call.mem p (bits/8)) :
      Readable o.store p (bits/8) ∧ memLoad o.store p bits=memLoad hc.call.mem p bits :=
    ⟨FileHeap.foreignReadable old post (global member).1 rd,(global member).2⟩
  have files (f : OpenFileSlot) (hf : f∈fs) : Fdopen.Represented session o.store H' f := by
    obtain ⟨kind,own,rep,fd⟩ := streams.heapFiles f hf
    have still := live _ own
    obtain ⟨rd,wr⟩ := FileHeap.allocationAccess post.inv still
    rw [layout.codeEq] at wr
    have pos : (f.ptr+240).toNat=f.ptr.toNat+240 := toNat_add_ofNat rd.1 (i:=240) (show 240<allocationBytes by decide)
    have sz : f.ptr.toNat+Musl.Stdio.fileBytes≤f.ptr.toNat+allocationBytes := Nat.add_le_add_left (by decide) _
    have last : (f.ptr+240).toNat+1024≤f.ptr.toNat+allocationBytes := by rw [pos]; change _≤_+1264; omega
    have br := rd.sub (show f.ptr.toNat≤(f.ptr+240).toNat by omega) last
    have bw := wr.sub (show f.ptr.toNat≤(f.ptr+240).toNat by omega) last
    refine ⟨kind,still,rep.words (rd.sub (Nat.le_refl _) sz) (wr.sub (Nat.le_refl _) sz)
      (by rcases kind with eq|eq <;> rw [eq] <;> exact br)
      (by rcases kind with eq|eq <;> rw [eq] <;> exact bw) ?_,
      FileHeap.descriptors post.frame _ (FileHeap.kindStatic _ _ _ _) fd⟩
    intro off bits member
    exact FileHeap.fieldKept payload own (Nat.le_trans (repWordsFit _ member).2 (by decide))
  obtain ⟨fds,_,queue,budget⟩ := FileHeap.afterHeap streams post (head (by decide : (stdout,FileKind.stdout)∈Fclose.statics)) (head (by decide : (stderr,FileKind.stderr)∈Fclose.statics))
  have lock := cell (by decide : (0x4177b8,32)∈Refill.globalWords) streams.listLock.1
  have nt := cell (by decide : (0x417361,8)∈Refill.globalWords) streams.noThreads.1
  have nl := cell (by decide : (0x417363,8)∈Refill.globalWords) streams.needLocks.1
  have hd := global (by decide : (0x4177c0,64)∈Refill.globalWords)
  have stdinKept {off bits} (fit : off+bits/8≤Musl.Stdio.fileBytes) :=
    FileHeap.fieldKept (p:=stdin) (off:=off) (bits:=bits) post.keep (head (by decide : (stdin,FileKind.stdin)∈Fclose.statics)) fit
  refine ⟨staticFile (by decide) streams.staticIn,staticFile (by decide) streams.staticOut,staticFile (by decide) streams.staticErr,
    ?_,fds,⟨nt.1,nt.2.trans streams.noThreads.2⟩,⟨nl.1,nl.2.trans streams.needLocks.2⟩,
    ⟨lock.1,lock.2.trans streams.listLock.2⟩,⟨FileHeap.foreignReadable old post hd.1 streams.listHead.1,write hd.1 streams.listHead.2⟩,?_,
    streams.distinct,streams.kinds,streams.two,files,?_,?_,streams.phaseValid,queue,?_,?_,budget⟩
  · intro p hp
    have at_ : (p.1,64)∈Refill.globalWords := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨rd,eq⟩ := streams.references p hp
    exact ⟨(cell at_ rd).1,(global at_).2.trans eq⟩
  · rw [hd.2]; apply mallocLinks streams.links
    intro f hf off member
    have own := (streams.heapFiles f hf).2.1
    rcases List.mem_cons.mp member with rfl | rem
    · exact FileHeap.fieldKept payload own (by decide)
    · obtain rfl := List.mem_singleton.mp rem; exact FileHeap.fieldKept payload own (by decide)
  · intro f hf g hg ne
    have a := (files f hf).2.1
    have b := (files g hg).2.1
    exact post.inj.apart (FileHeap.allocationAccess post.inv a).1.1 (FileHeap.allocationAccess post.inv b).1.1
      (FileHeap.allocationApart post.inv a b ne)
  · intro f hf r hr
    obtain ⟨lo,hi⟩ := staticObjects_in r hr
    exact allocApartAfter post (files f hf).2.1 (Nat.le_refl _) (Nat.le_trans hi (by decide)) (dataForeign layout.data lo hi)
  · rw [stdinKept (off:=0) (bits:=32) (by decide)]; exact streams.eofFlag
  · rw [stdinKept (off:=8) (bits:=64) (by decide),stdinKept (off:=16) (bits:=64) (by decide)]; exact streams.eofDrained

end ProvableZdr.Llama2c.BuildTokenizer.Build
