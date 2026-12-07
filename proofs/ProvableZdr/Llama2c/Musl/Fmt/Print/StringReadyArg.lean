import ProvableZdr.Llama2c.Musl.Fmt.Print.StringOperandStores
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringReadyLiteral

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

set_option maxRecDepth 4096

set_option maxHeartbeats 800000 in
private theorem SnLive.source {B D L core sent i m ptr bs} (h : SnLive B D L core sent i m)
    (str : ProvableZdr.Llama2c.CString core.mem ptr bs) (away : Away core.mem ptr (bs.length+1) [(B,1320),(D,L+1)]) :
    ProvableZdr.Llama2c.CString m ptr bs ∧ Away m ptr bs.length (snWriterWrites B D L) := by
  have file := h.file.choose_spec.choose_spec.2
  have low := file.frame.low
  have small : B.toNat+1320≤Memory.userLimit := by omega
  have ab : Apart core.mem ptr (bs.length+1) B 1320 := away (B,1320) (by simp)
  have ad : Apart core.mem ptr (bs.length+1) D (L+1) := away (D,L+1) (by simp)
  constructor
  · apply stringAfterWrites str h.kept
    intro w hw
    simp only [snWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    case inr.inr.inr.inr => exact ad
    all_goals exact ab.sub small (by sn_arith low) (by sn_arith low)
  · apply awaySnWriter (B:=B) (D:=D) (L:=L) low
    · exact Apart.of_space' h.kept.space (ab.symm.sub str.2.1.1 (Nat.le_refl _) (by omega)).symm
    · exact Apart.of_space' h.kept.space (ad.symm.sub str.2.1.1 (Nat.le_refl _) (by omega)).symm

private theorem SnHead.afterString {B D L core fmt n i m ptr bs rest m'}
    (h : SnHead B D L core (.arg (.str ptr bs)::rest) fmt n i m)
    (live : SnLive B D L core (n+bs.length) (i+1) m') :
    SnHead B D L core rest (fmt+1#64+1#64) (n+bs.length) (i+1) m' := by
  have text : ProvableZdr.Llama2c.CString core.mem fmt (37::115::rest.flatMap Item.bytes) := h.fmt
  have rem := h.remain
  rw [itemsOutput_arg] at rem
  change n+(bs.length+itemsOutput rest)=L at rem
  refine ⟨live.kept,live.file,live.flags,live.flagsByte,live.slotFile,live.slotVa,live.saved,live.gp,
    by omega,text.tail.tail,?_,h.ops.2.2.2.2.2,h.base,h.readable⟩
  intro w hw
  have ab : Apart core.mem fmt ((37::115::rest.flatMap Item.bytes).length+1) w.1 w.2 := h.fmtAway w hw
  have addr : (fmt+1#64+1#64).toNat=fmt.toNat+2 := by
    rw [BitVec.add_assoc]; exact toNat_add_ofNat text.2.1.1 (show 2<(37::115::rest.flatMap Item.bytes).length+1 by simp)
  exact (ab.symm.sub text.2.1.1 (by omega) (by simp only [List.length_cons]; omega)).symm

private theorem SnHead.dataReady {B D L core fmt n i m ptr bs rest m' v}
    (h : SnHead B D L core (.arg (.str ptr bs)::rest) fmt n i m)
    (live : SnLive B D L core n (i+1) m') (df : v[22].get 1=0)
    {P : KernelData → Prop}
    (cont : ∀ k, SnHead B D L core rest (fmt+1#64+1#64) (n+bs.length) (i+1) k → P k) :
    DataReady (snChoice B D L) m' v (B+64#64) (fmt+1#64+1#64) (stringFile B) ptr n (stringOutput bs) P := by
  obtain ⟨_,_,_,str,apart,_⟩ := h.ops
  obtain ⟨text,_⟩ := live.source str apart
  have file := live.file.choose_spec.choose_spec.2
  have low := file.frame.low
  have rem := h.remain; rw [itemsOutput_arg] at rem
  change n+(bs.length+itemsOutput rest)=L at rem
  have fits : n≤intMax := by have := file.bound; unfold intMax; omega
  have ab := Apart.of_space' live.kept.space (apart (B,1320) (by simp))
  have short : Apart m' ptr bs.length B 1320 := (ab.symm.sub text.2.1.1 (Nat.le_refl _) (by omega)).symm
  have small : B.toNat+1320≤Memory.userLimit := by omega
  constructor
  · refine ⟨live.saved.region,?_,live.slotFile,file.frame.readAt 848 1 (by decide) (by decide),
      by rw [live.flagsByte]; rfl,?_,by have := text.2.1.1; change ptr.toNat+bs.length≤_; omega,?_⟩
    · apply file.frame.write.sub <;> sn_arith low
    · change chunk m' ptr bs.length=bs
      apply chunk_eq
      intro j hj
      change j<bs.length at hj
      have val := text.2.2 j (by simp; omega)
      simpa only [List.getElem_append_left hj] using val
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> exact short.sub small (by sn_arith low) (by sn_arith low)
  · intro d site
    obtain ⟨pre,quiet,flags,count⟩ := payloadState live site
    obtain ⟨s,away⟩ := pre.source str apart
    apply pre.writer quiet flags site.file site.sp (by rw [site.ret]; decide) (by rw [site.df]; exact df)
      site.length (site.source ▸ site.bytes) (by change n+bs.length≤L; omega)
    · unfold Fwritex.src; rw [site.source]; exact s.2.1.sub (Nat.le_refl _) (by change _+bs.length≤_+ (bs.length+1); omega)
    · unfold Fwritex.src; rw [site.source]; exact away
    · intro o post kept
      have fileD := pre.file.choose_spec.choose_spec.2
      refine ⟨⟨post.saved.region,?_,fits⟩,cont _ (h.afterString post)⟩
      exact (snWriterFrameLoad fileD.frame fileD.apart fileD.out.low kept (by sn_arith low) (by sn_arith low)).trans count

/-- Run the release %s with the zero-byte literal, zero-byte prefix and
the full payload writer. The next item sees the following va_list slot. -/
theorem readyString {B D L core total R fmt n prev i m ptr bs rest}
    (h : SnHead B D L core (.arg (.str ptr bs)::rest) fmt (n+prev) i m)
    (tables : SnTables B D L core.mem) (df : core.args[22].get 1=0)
    (cont : ∀ m', SnHead B D L core rest (fmt+1#64+1#64) (n+prev+bs.length) (i+1) m' →
      EmitReady (snChoice B D L) core (B+64#64) (stringFile B) total R rest (fmt+1#64+1#64) (n+prev) bs.length m') :
    EmitReady (snChoice B D L) core (B+64#64) (stringFile B) total R (.arg (.str ptr bs)::rest) fmt n prev m := by
  obtain ⟨k,q,sum,file⟩ := h.file
  have bound := file.bound; have fit := file.fit
  refine ⟨h.percentInput,by unfold intMax; omega,?_⟩
  intro v orig _ d site
  apply literalWriter (rest:=.arg (.str ptr bs)::rest) h rfl rfl (by simp) orig df site
  intro m' head limit w origin _
  simp only [List.length_nil, Nat.add_zero, show u64 0=0#64 from rfl,BitVec.add_zero] at head
  obtain ⟨j,idx,src⟩ := head.argInput tables limit
  refine ⟨_,_,j,src,?_⟩
  intro mid d changed _ prec site
  obtain ⟨live,quiet,flags,footer⟩ := prefixState head.live j idx changed prec site
  have f := live.file.choose_spec.choose_spec.2
  have low := f.frame.low
  apply live.writer quiet flags site.file site.sp (by rw [site.ret]; decide) (by rw [site.df,origin.df]; exact df)
    site.length (site.source ▸ site.bytes) (by change n+prev+0≤L; omega)
  · unfold Fwritex.src; rw [site.source]; exact ⟨by change signPtr.toNat+0≤Memory.userLimit; decide,fun j hj => by contradiction⟩
  · unfold Fwritex.src; rw [site.source]; intro _ _ j hj; contradiction
  · intro o post kept
    have load_ := @snWriterFrameLoad B D L d.mem o.store f.frame f.apart f.out.low kept
    refine ⟨⟨post.saved.region,?_,?_,?_,?_,footer.zero,footer.fit⟩,fun _ => ?_,fun bad => by contradiction⟩
    · exact (load_ (by sn_arith low) (by sn_arith low)).trans footer.count
    · exact (load_ (by sn_arith low) (by sn_arith low)).trans footer.width
    · exact (load_ (by sn_arith low) (by sn_arith low)).trans footer.length
    · exact (load_ (by sn_arith low) (by sn_arith low)).trans footer.precision
    · exact head.dataReady post (by rw [origin.df]; exact df) cont

end ProvableZdr.Llama2c.Musl.Fmt.Print
