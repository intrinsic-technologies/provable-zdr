import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpenHeap
import ProvableZdr.Llama2c.ReadCheckpoint.OpenAtBlock

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout openStaticKeep OpenLiterals)
open BytePieces
set_option maxRecDepth 5000

/-- Physical facts before the 32 vector copies. The pathname and its open
    resources refer to the score malloc return, before any fopen spills. -/
structure BeforeMainOpen (e : OpenEnv) (caller outer : Call) (keep : List Range) (v : Regs) (m : KernelData) : Prop where
  regs : AtScores caller outer v e.tp
  align : caller.rsp.toNat%16=8
  above : e.above=1112
  layout : StdioLayout e.env e.tp caller.rsp 32712 56
  heap : HeapHere e.env e.heap e.tp keep m caller.rsp 32712 56
  /-- R35 room/auxv at tokenizer fopen after the score allocation. -/
  fileRoom : DataRoom m e.heap (Budget.need allocationBytes)
  transformer : ∃ x, x∈e.heap.allocs
  static : ∀ x∈openStaticKeep, x∈keep
  ro : RodataAtLaunch m
  literals : OpenLiterals m
  streams : StdioInv e.streams (FileHeap.owns e.heap) [] e.phase m
  files : Spec.Llama2c.FilesAre e.initial e.tid e.input e.streams.ckpt e.streams.tok
  fs : m.fileSystem=e.initial.external.fileSystem
  resource : Nonempty (OpenEntry.KernelRoom m (word v 3) true)
  path : caller.rsp.toNat+56≤(word v 3).toNat
  current : m.current=some e.tid
  timer : NoArmedTimer m

namespace BeforeMainOpen
variable {e caller outer keep v m} (h : BeforeMainOpen e caller outer keep v m)
include h

private theorem pathAt {w : Regs} (arg : OpenArgs v w) :
    Nonempty (OpenEntry.KernelRoom (Fopen.input (openCtx v w m)) (word w 7) true) := by
  let d := openCtx v w m
  obtain ⟨r⟩ := h.resource
  rw [arg.path]
  have f := (openFrame v m).trans (StackWords.save_kept d (OpenEntry.requestSpills d) d.mem)
  apply Llama2c.ReadCheckpoint.kernelRoomKept r f
  intro x hx
  have win := h.heap.window
  have low := win.low
  have high := win.high
  have part : InWindow caller.rsp 32712 56 x := by
    rcases List.mem_append.mp hx with start | saves
    · exact mainOpenWrites h.regs (by decide) start
    obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp saves
    refine ⟨1056+8*i.val,by have := i.isLt; omega,by dsimp only; omega,?_⟩
    have sp : d.rsp=caller.rsp-1056 := by change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; bv_omega
    change d.rsp-BitVec.ofNat 64 (8*i.val)=_
    rw [sp,BitVec.ofNat_add]; bv_omega
  obtain ⟨j,hj,hn,a⟩ := part
  have bound : x.1.toNat+x.2≤caller.rsp.toNat+56 := by rw [a,win.at_ hj]; omega
  exact win.injective.apart (Nat.le_trans r.path.low (by decide)) (Nat.le_trans bound high) (.inr (Nat.le_trans bound h.path))

/-- All B fopen premises at its real activation, including the path access
    after __fdopen's caller saves and the complete argument and return frame. -/
theorem layoutAt {w : Regs} (arg : OpenArgs v w) : OpenLayout e (openCtx v w m) := by
  let d := openCtx v w m
  have w0 := h.heap.window
  obtain ⟨here,streams,_⟩ := mainOpenBytes h.layout h.heap h.regs (by decide) h.ro h.streams
  obtain ⟨live,owned⟩ := h.transformer
  obtain ⟨geo,heap⟩ := mainOpenHeap h.regs.stack arg h.layout here h.static owned
  have sp : d.rsp=caller.rsp-1056 := by change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; bv_omega
  have addr : d.rsp.toNat=caller.rsp.toNat-1056 := by rw [sp]; exact w0.at_ (by decide : 1056≤32712)
  have aligned : d.rsp.toNat%16=8 := by rw [addr]; have := h.align; have := w0.low; omega
  have fr := openFrame v m
  have load (p : Ptr) (bits : Nat) (hi : p.toNat+bits/8≤dataBase+dataLen) :
      memLoad d.mem p bits=memLoad m p bits := by
    have out := h.layout.dataOut hi
    exact fr.load out.1 (fun _ hx => w0.outApart out (mainOpenWrites h.regs (by decide) hx))
  have literals : OpenLiterals d.mem :=
    ⟨⟨fr.readable h.literals.mode.tableRead,(load _ _ (by decide)).trans h.literals.mode.tableHead,
      fr.readable h.literals.mode.modeRead,(load _ _ (by decide)).trans h.literals.mode.readMode,
      (load _ _ (by decide)).trans h.literals.mode.binary,(load _ _ (by decide)).trans h.literals.mode.nul⟩,
      (load _ _ (by decide)).trans h.literals.reader⟩
  obtain ⟨_,mem⟩ := fr.eq
  refine ⟨h.above ▸ geo,h.above ▸ heap,?_,literals,streams,by rw [h.above]; decide,aligned,
    (congrArg (Value.get 64) (arg.saved.get 53 (by decide) (by decide))).trans h.regs.fs,
    (congrArg (Value.get 1) (arg.saved.get 22 (by decide) (by decide))).trans h.regs.df,h.files,
    ?_,h.pathAt arg,?_,?_⟩
  · change DataRoom (openedMem v m) _ _; rw [mem]; exact h.fileRoom
  · change (openedMem v m).fileSystem=_; rw [mem]; exact h.fs
  · change (openedMem v m).current=_; rw [mem]; exact h.current
  · change NoArmedTimer (openedMem v m); rw [mem]; exact h.timer

theorem fopen {w : Regs} (arg : OpenArgs v w) :
    let d := openCtx v w m
    (Fopen.invariantSpec e.tid).pre (e.context d) w d.mem ∧ d.ret=0x404402 := by
  have r := h.layoutAt arg
  have wr := (mainScoresRoom h.heap h.regs (by decide)).2
  have pc := openGuard arg wr
  have readable := r.heap.window.readAt (k:=0) (n:=8) (by decide) (by have := r.top; omega)
  exact ⟨openSite r arg.mode ⟨by simpa using readable,pc ▸ (by decide)⟩,pc⟩

end BeforeMainOpen
end ProvableZdr.Llama2c.BuildTokenizer.Build
