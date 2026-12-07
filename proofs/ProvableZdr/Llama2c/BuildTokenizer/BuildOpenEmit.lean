import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFresh

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
set_option maxRecDepth 7000

theorem stderrAfterStack {k m rsp below above} (rep : FileRep k stderr .stderr)
    (same : Agree k m rsp below above) (gap : stderr.toNat+Musl.Stdio.fileBytes≤rsp.toNat-below) : FileRep m stderr .stderr := by
  have writable {p : Ptr} {n : Nat} (w : Writable Img.code k p n) : Writable Img.code m p n :=
    ⟨w.1,Accessible.of_space' same.space w.2.1,fun x hx => Apart.of_space' same.space (w.2.2 _ hx)⟩
  apply rep.words (same.readable rep.readable) (writable rep.writable) (same.readable rep.bufRead) (writable rep.bufWrite)
  intro off bits hw
  obtain ⟨pos,fit⟩ := repWordsFit _ hw
  change 0<bits/8 at pos; change off+bits/8≤Musl.Stdio.fileBytes at fit
  have at_ := toNat_add_ofNat rep.readable.1 (show off<Musl.Stdio.fileBytes by omega)
  apply same.load
  exact ⟨by rw [at_]; have := rep.readable.1; omega,.inl (by rw [at_]; omega)⟩

/-- At the dry return the actual FILE, its saved format and the wrapper
    stack admit the temporary stderr buffer and __towrite. -/
theorem openAfterInspection {p vf core : Call} {x m checked rsp}
    (past : Musl.Stdio.Print.Arrived p true vf) (pm : p.mem=pushed x m 0x404525)
    (sp : p.rsp=rsp-1056) (guard : slot x=rsp-1056) (win : Window p.mem rsp 32712 56)
    (floor : 0x419000≤rsp.toNat-32712) (file : Vfprintf.stream vf=stderr) (before : FileRep m stderr .stderr)
    (child : Vfprintf.CoreChild vf core 0) (mem : core.mem=Vfprintf.dryMem vf) (end_ : DryResult core (coreBase core) checked) :
    Vfprintf.FreshRoom .temporary vf checked.store := by
  have low := win.low
  have lim : stderr.toNat+Musl.Stdio.fileBytes≤0x419000 := by decide
  have start : KeptBytes m p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have w₀ := win.of_space start.space.symm
  have first := Agree.of_kept w₀ start (by intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by dsimp only; decide,guard⟩)
  have pfile := stderrAfterStack before first (by omega)
  have w₁ : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have move := openWrapperAgree past w₁
  have paddr : p.rsp.toNat=rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have vfile := stderrAfterStack pfile move (by omega)
  have w := win.of_space move.space
  let B := rsp-2088#64
  have r : Region vf.mem B 1328 := ⟨w.readAt (k:=2088) (by decide) (by decide),
    w.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => w.injective l t trivial trivial⟩
  have vsp : vf.rsp=B+808#64 := by
    rw [past.child.stack]; change p.rsp-224#64=B+808#64; rw [sp]; unfold B; bv_omega
  obtain ⟨kept,fmt⟩ := vfDryCompleted r vsp child mem end_
  have dry := Agree.of_kept w kept (by intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨2088,by decide,by dsimp only; decide,rfl⟩)
  have out := stderrAfterStack vfile dry (by omega)
  have mapped := r.ofSpace kept.space
  have loc : B.toNat=rsp.toNat-2088 := w.at_ (k:=2088) (by decide)
  have inj := (dry.window w).injective
  have static : Region checked.store stderr 232 := ⟨out.readable,out.writable,fun l t _ _ => inj l t trivial trivial⟩
  have sep : Sep checked.store B 1328 (Vfprintf.stream vf) 232 :=
    ⟨mapped,file ▸ static,file ▸ inj.apart mapped.low static.low (.inr (by change stderr.toNat+232≤B.toNat; omega))⟩
  exact openFreshRoom sep vsp (file ▸ out) fmt

/-- Both null fopen outcomes reach the emitting printf_core with the
    temporary FILE already enabled and the copied tokenizer arguments. -/
theorem BeforeMainOpen.failedEmitEntry {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames) :
    ∃ p vf d checked z core t, Musl.Stdio.Print.Arrived p true vf ∧ p.mem=pushed x o.store 0x404525 ∧
      p.rsp=caller.rsp-1056 ∧ Window p.mem caller.rsp 32712 56 ∧ word p.args 2=word c.args 6 ∧
      Vfprintf.stream vf=stderr ∧ word vf.args 6=0x413058 ∧ Vfprintf.CoreChild vf d 0 ∧
      d.mem=Vfprintf.dryMem vf ∧ DryResult d (coreBase d) checked ∧ Vfprintf.Live vf z ∧
      Vfprintf.FreshRoom .temporary vf checked.store ∧ Vfprintf.CoreChild vf core (Vfprintf.stream vf) ∧
      word core.args 5=0 ∧ core.mem=Vfprintf.freshMem .temporary vf checked.store ∧
      Thread.enterFn Img.image "printf_core" core.args core.mem
        (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::Musl.Stdio.Print.frames true (frames 25 0x404525 s))=some t ∧
      StepsLe Img.image 1353 (block 24 Img.Fn.build_tokenizer.b24 x o.store s) t := by
  obtain ⟨p,vf,d,checked,z,pm,sp,win,path,past,file,fmt,child,mem,_,end_,live,run⟩ := h.failedInspected arg reply null test s
  obtain ⟨H,_,inv⟩ := reply.2
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; bv_omega
  have room := openAfterInspection past pm sp guard win h.layout.stackBase file inv.staticErr child mem end_
  obtain ⟨core,t,out,bp,store,hit,reach⟩ := Vfprintf.freshRoute .temporary live room (Musl.Stdio.Print.frames true (frames 25 0x404525 s))
  exact ⟨p,vf,d,checked,z,core,t,past,pm,sp,win,path,file,fmt,child,mem,end_,live,room,out,bp,store,hit,run.trans reach⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
