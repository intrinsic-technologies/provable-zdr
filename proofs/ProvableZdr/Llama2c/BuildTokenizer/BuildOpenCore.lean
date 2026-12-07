import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenReadonly
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFormat
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDry

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Mallocng Llama2c.Calls
set_option maxRecDepth 6000

private theorem printWrites (p : Call) {w} (mem : w∈Print.writes p true) : InWindow p.rsp 224 8 w := by
  rcases List.mem_append.mp mem with save|header
  · exact slotsIn p rfl (by decide) (by decide) _ _ save
  simp only [Print.headerWrites,List.mem_cons,List.not_mem_nil,or_false] at header
  rcases header with rfl|rfl|rfl|rfl|rfl
  · exact ⟨208,by decide,by dsimp only; decide,rfl⟩
  · exact ⟨200,by decide,by dsimp only; decide,rfl⟩
  · refine ⟨204,by decide,by dsimp only; decide,?_⟩
    change p.rsp-208#64+4=p.rsp-204#64; bv_omega
  · exact ⟨192,by decide,by dsimp only; decide,rfl⟩
  · exact ⟨224,by decide,by dsimp only; decide,rfl⟩

/-- fprintf writes only in the stack reserved beneath its own return slot. -/
theorem openWrapperAgree {p vf} (past : Musl.Stdio.Print.Arrived p true vf) (win : Window p.mem p.rsp 224 8) :
    Agree p.mem vf.mem p.rsp 224 8 := by
  have stores := Musl.Stdio.Print.frame p true
  rw [←past.child.memory] at stores
  exact Agree.of_kept win stores (fun _ hw => printWrites _ hw)

/-- The format and its parser table survive both wrappers. The dry call's
    whole 336-byte region is inside the stack recovered after fopen. -/
theorem openInspectFacts {p vf : Call} {rsp : Ptr} (past : Print.Arrived p true vf)
    (fmt : word vf.args 6=0x413058) (sp : p.rsp=rsp-1056)
    (win : Window p.mem rsp 32712 56) (align : rsp.toNat%16=8)
    (high : 0x419000≤rsp.toNat-32712) (ro : RodataAtLaunch p.mem) :
    Vfprintf.DryFacts (drySpec .tokenizer) id vf := by
  have w₀ : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have low := win.low
  have top : p.rsp.toNat=rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have written := Print.frame p true
  rw [←past.child.memory] at written
  have before := rodataAfterStack ro (openWrapperAgree past w₀) (by omega)
  have w := win.of_space written.space
  let B := rsp-2088#64
  have r : Region vf.mem B 1328 := ⟨w.readAt (k:=2088) (by decide) (by decide),
    w.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => w.injective l t trivial trivial⟩
  have vsp : vf.rsp=B+808#64 := by
    rw [past.child.stack]; change p.rsp-224#64=B+808#64; rw [sp]; unfold B; bv_omega
  have loc : B.toNat=rsp.toNat-2088 := win.at_ (k:=2088) (by decide)
  apply inspectFacts .tokenizer (openDryRoom past sp win align)
  intro core child mem _
  have body := vfDryLower vsp r
  rw [←mem] at body
  have after_ := rodataAfterWrites before body (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    change 0x415de8≤B.toNat ∧ B.toNat+808≤Memory.userLimit
    have := r.low; omega)
  have csp : coreBase core=B+64#64 := by
    unfold coreBase; rw [child.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vsp]; bv_omega
  have geo : Region core.mem (coreBase core) 336 := csp ▸ (r.ofSpace body.space).sub 64 336 (by decide) (by decide)
  apply openDryMemory after_ (child.format.trans fmt) geo
  rw [csp,show (B+64#64).toNat=B.toNat+64 from toNat_add_ofNat r.low (show 64<1328 by decide)]; omega


/-- Actual checked dry pass from the failed-open branch. The saved format,
    argument pointer and caller stack identify the temporary-buffer continuation. -/
theorem BeforeMainOpen.failedInspected {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames) :
    ∃ p vf core checked z, p.mem=pushed x o.store 0x404525 ∧ p.rsp=caller.rsp-1056 ∧
      Window p.mem caller.rsp 32712 56 ∧ word p.args 2=word c.args 6 ∧
      Musl.Stdio.Print.Arrived p true vf ∧ word vf.args 7=stderr ∧ word vf.args 6=0x413058 ∧
      Vfprintf.CoreChild vf core 0 ∧ core.mem=Vfprintf.dryMem vf ∧
      Vfprintf.Arrived vf core 2 Vfprintf.dryPC ∧ DryResult core (coreBase core) checked ∧
      Vfprintf.Live vf z ∧ StepsLe Img.image 1295 (block 24 Img.Fn.build_tokenizer.b24 x o.store s)
        (Vfprintf.block 3 Img.Fn.vfprintf.b3 z checked.store (Musl.Stdio.Print.frames true (frames 25 0x404525 s))) := by
  obtain ⟨p,vf,t,_,arr,pm,sp,win,_,_,path,file,fmt,_,start,route⟩ := h.failedPrint arg reply null test s
  let d := openCtx v w m
  have l := h.layoutAt arg
  have access := Agree.of_kept h.heap.window (BytePieces.openFrame v m)
    (fun _ hw => mainOpenWrites h.regs (by decide) hw)
  have floor := h.layout.stackBase
  have old := rodataAfterStack h.ro access (by omega)
  have stay := failedOpenRodata (a:=(e.context d).toContext) reply.1.2 null l.geometry l.heap l.top l.fs old
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; bv_omega
  have fr : KeptBytes o.store p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have image := rodataAfterWrites stay fr (by
    intro a ha; obtain rfl := List.mem_singleton.mp ha
    have at_ : (slot x).toNat=caller.rsp.toNat-1056 := guard ▸ win.at_ (k:=1056) (by decide)
    dsimp only; rw [at_]; have := win.low; have := win.high; omega)
  have facts := openInspectFacts arr fmt sp win h.align floor image
  obtain ⟨t',checked,core,z,enter,child,mem,at_,out,live,run⟩ :=
    inspected .tokenizer facts (Musl.Stdio.Print.frames true (frames 25 0x404525 s))
  exact ⟨p,vf,core,checked,z,pm,sp,win,path,arr,file,fmt,child,mem,at_,out,live,
    route.trans (Option.some.inj (enter.symm.trans start) ▸ run)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
