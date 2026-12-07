import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenWritev
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrefix
import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempFile

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
set_option maxRecDepth 6000

/-- The pending temporary-buffer bytes, as in the generic stderr pass. -/
abbrev openBufferSink : FileSink := tempSink

abbrev openWriters : WriterChoice openBufferSink fittingWriterSpec := tempChoice 17

def openRenderFor (requireQuiet : Bool) (vf core : Call) (path : Ptr) : EmitContext openBufferSink (fittingWriter requireQuiet) :=
  let op := Operand.str path (ascii "/t")
  ⟨core,[op],[.literal (ascii "couldn't load "),.arg op,.literal (ascii "\n")],
    fun k => OpenFlush vf k ∧ clearFile (Vfprintf.stream vf) k,tempChoiceFor requireQuiet 17⟩

abbrev openRender := openRenderFor true

theorem renderCostFor {requireQuiet : Bool} (vf core : Call) (path : Ptr) : openEmitCostFor (openRenderFor requireQuiet vf core path)=14957 := by
  let items : List Item := [.literal (ascii "couldn't load "),.arg (.str 0 (ascii "/t")),.literal (ascii "\n")]
  change replayCost (24+itemCost items) (57+(10*17+73)) (items.flatMap Item.chunks).length=14957
  decide +kernel

theorem renderCost (vf core : Call) (path : Ptr) : openEmitCost (openRender vf core path)=14957 :=
  renderCostFor vf core path

/-- At the saved frame, the fixed emitter needs its literal and %s source facts,
    five fitting writes of lengths 14, 0, 0, 2 and 1, and the final clear FILE
    and physical flush frame. EmitReady threads these facts across writer returns. -/
def OpenOutputBodyWith (requireQuiet : Bool) (vf core : Call) (path : Ptr) (result : KernelData → Prop) : Prop :=
  let a := openRenderFor requireQuiet vf core path
  ∀ k, SavedFrame core (coreBase core) k → KeptBytes core.mem k [(coreBase core,328)] →
    memLoad k (coreBase core+144#64) 64=a.file → memLoad k (coreBase core+120#64) 64=word core.args 2 →
    EmitReady a.writes core (coreBase core) a.file (a.bytes .tokenizer).length result a.items (word core.args 6) 0 0 k

abbrev OpenOutputBodyFor (requireQuiet : Bool) (vf core : Call) (path : Ptr) : Prop :=
  OpenOutputBodyWith requireQuiet vf core path (openRenderFor requireQuiet vf core path).result

abbrev OpenOutputBody := OpenOutputBodyFor true

/-- Saving the emitting core's frame leaves both empty cursors and the
    error flag of the temporary stderr stream intact. -/
theorem openSaveQuiet {core : Call} {rsp k}
    (w : Window core.mem rsp 32712 56) (floor : 0x419000≤rsp.toNat-32712)
    (local_ : coreBase core=rsp-2024) (drained : pending core.mem stderr=0)
    (kept : KeptBytes core.mem k [(coreBase core,328)]) : SuccessfulBytes openBufferSink stderr [] core.mem k := by
  have inside : ∀ r∈[(coreBase core,328)], InWindow rsp 32712 56 r := by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨2024,by decide,by change 328≤2024+56; decide,local_⟩
  have outside (b : Ptr) (n : Nat) (low : b.toNat+n≤0x419000) : Outside rsp 32712 56 b n :=
    ⟨Nat.le_trans low (by decide),.inl (Nat.le_trans low floor)⟩
  have pos : field k stderr 40 64=field core.mem stderr 40 64 := w.loadOut kept inside (outside _ _ (by decide))
  have base : field k stderr 56 64=field core.mem stderr 56 64 := w.loadOut kept inside (outside _ _ (by decide))
  have clear : memLoad k stderr 32=memLoad core.mem stderr 32 := w.loadOut kept inside (outside _ _ (by decide))
  have zero : pending k stderr=0 := by unfold pending; rw [pos,base]; exact drained
  intro flags
  refine ⟨by unfold clearFile at *; rwa [←clear],?_⟩
  change openPending stderr k=openPending stderr core.mem++[]
  unfold openPending; rw [drained,zero]; rfl

/-- The eight-byte return slot and whole 336-byte frame of the emitting
    core lie inside the physical stack supplied by the failed fopen. -/
theorem openRenderEntry {requireQuiet : Bool} {p vf d core : Call} {rsp checked path}
    (past : Musl.Stdio.Print.Arrived p true vf) (sp : p.rsp=rsp-1056) (win : Window p.mem rsp 32712 56)
    (floor : 0x419000≤rsp.toNat-32712) (file : Vfprintf.stream vf=stderr)
    (dmem : d.mem=Vfprintf.dryMem vf) (done_ : DryResult d (coreBase d) checked)
    (child : Vfprintf.CoreChild vf core (Vfprintf.stream vf)) (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store)
    (room : Vfprintf.FreshRoom .temporary vf checked.store) (body : OpenOutputBodyFor requireQuiet vf core path) :
    EmitEntry .tokenizer (openRenderFor requireQuiet vf core path) := by
  obtain ⟨_,fresh⟩ := Vfprintf.freshFrame .temporary vf checked.store
  have before := (Musl.Stdio.Print.frame p true).space
  rw [←past.child.memory] at before
  have dry := (Vfprintf.dryFrame vf).space; rw [←dmem] at dry
  have end_ := fresh.space.trans (done_.2.2.2.space.trans (dry.trans before))
  have w := win.of_space (m':=core.mem) (mem ▸ end_)
  have cs : core.rsp=rsp-1696 := by
    rw [child.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [past.child.stack]
    change p.rsp-224#64-408-8=_; rw [sp]; bv_omega
  have local_ : coreBase core=rsp-2024 := by unfold coreBase; rw [cs]; bv_omega
  refine ⟨rfl,.literal _ (.arg (.str path (ascii "/t")) (.literal _ .nil)),?_,?_,?_⟩
  · exact ⟨cs ▸ w.readAt (k:=1696) (by decide) (by decide),
      (Vfprintf.outputGuard .temporary child mem room.link) ▸ (by decide)⟩
  · rw [show coreBase (openRenderFor requireQuiet vf core path).caller=rsp-BitVec.ofNat 64 2024 from local_]
    exact ⟨w.readAt (k:=2024) (by decide) (by decide),w.writeAt (k:=2024) (by decide) (by decide),
      fun l r _ _ => w.injective l r trivial trivial⟩
  · intro k saved kept fp va
    refine ⟨?_,body k saved kept fp va⟩
    change SuccessfulBytes openBufferSink (word core.args 7) [] core.mem k
    rw [child.file,file]
    apply openSaveQuiet w floor local_ _ kept
    rw [mem,←file]; exact Vfprintf.freshDrained room

/-- From the builder's failed-open branch to its first writev, given the
    saved-frame admission for the %s operand, its five fitting writes and
    the final clear FILE and flush frame. -/
theorem BeforeMainOpen.failedWritev {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames)
    (body : ∀ p vf d checked core t, Musl.Stdio.Print.Arrived p true vf → p.mem=pushed x o.store 0x404525 →
      p.rsp=caller.rsp-1056 → Window p.mem caller.rsp 32712 56 → word p.args 2=word c.args 6 →
      Vfprintf.stream vf=stderr → word vf.args 6=0x413058 → Vfprintf.CoreChild vf d 0 →
      d.mem=Vfprintf.dryMem vf → DryResult d (coreBase d) checked → Vfprintf.FreshRoom .temporary vf checked.store →
      core.mem=Vfprintf.freshMem .temporary vf checked.store → Vfprintf.CoreChild vf core (Vfprintf.stream vf) →
      Thread.enterFn Img.image "printf_core" core.args core.mem
        (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::Musl.Stdio.Print.frames true (frames 25 0x404525 s))=some t →
      StepsLe Img.image 1353 (block 24 Img.Fn.build_tokenizer.b24 x o.store s) t → OpenOutputBody vf core (word c.args 6)) :
    ∃ mid : Out, ∃ u, word mid.values 0=17 ∧ openPending stderr mid.store=ascii "couldn't load /t\n" ∧
      OpenWritevAt u (Musl.Stdio.Print.frames true (frames 25 0x404525 s)) (ascii "couldn't load /t\n") ∧
      StepsLe Img.image 16348 (block 24 Img.Fn.build_tokenizer.b24 x o.store s) u := by
  obtain ⟨p,vf,d,checked,z,core,t,past,pm,sp,win,path,file,fmt,dry,dmem,done_,_,room,child,bp,mem,hit,run⟩ :=
    h.failedEmitEntry arg reply null test s
  let a := openRender vf core (word c.args 6)
  have work := body p vf d checked core t past pm sp win path file fmt dry dmem done_ room mem child hit run
  have entry := openRenderEntry past sp win h.layout.stackBase file dmem done_ child mem room work
  have cs : Vfprintf.coreSlot vf=caller.rsp-BitVec.ofNat 64 1696 := by
    unfold Vfprintf.coreSlot Vfprintf.base; rw [past.child.stack]
    change p.rsp-224#64-408-8=_; rw [sp]; bv_omega
  have upper : (Vfprintf.coreSlot vf).toNat+200≤Memory.userLimit := by
    rw [cs,win.at_ (k:=1696) (by decide)]; have := win.low; have := win.high; omega
  obtain ⟨mid,u,abi,num,result,emitted,at_,out⟩ :=
    openEmitWritev (a:=a) upper entry rfl child bp mem room (fun k hk => hk.1) _ hit
  have zero := Vfprintf.freshDrained room
  have clear : clearFile a.file mid.store := by
    change clearFile (word core.args 7) mid.store
    rw [child.file]
    exact result.2
  have bytes := emitted clear
  change openPending (word core.args 7) mid.store=openPending (word core.args 7) core.mem++_ at bytes
  have empty : openPending (Vfprintf.stream vf) core.mem=[] := by
    unfold openPending; rw [mem,zero]; rfl
  rw [child.file,empty,file,List.nil_append] at bytes
  have cost : openEmitCost a=14957 := renderCost ..
  change StepsLe Img.image (openEmitCost a + 38) t u at out
  rw [cost] at out
  have amount : pending mid.store (Vfprintf.stream vf)=17 := by
    rw [file]
    have size : (openPending stderr mid.store).length=pending mid.store stderr := List.length_ofFn
    exact size.symm.trans ((congrArg List.length bytes).trans (by decide +kernel))
  have request := at_ (by omega)
  rw [file,bytes] at request
  exact ⟨mid,u,num,bytes,request,run.trans out⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
