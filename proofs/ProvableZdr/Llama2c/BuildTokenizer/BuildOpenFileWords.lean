import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenLine
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenReadonly

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Mallocng Llama2c.Calls

/-- Both forms of failed fopen retain the raw words of stderr, including
    FILE.lbf. The allocator protects its whole static FILE range. -/
theorem failedOpenStderr {a : Fopen.Context} {tid o rs above}
    (res : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (kept : (stderr,Musl.Stdio.fileBytes)∈a.keep) (top : 8≤above) (tls : word a.caller.args 53=a.tp)
    (off bits : Nat) (fits : off+bits/8≤Musl.Stdio.fileBytes) :
    field o.store stderr off bits=field a.caller.mem stderr off bits := by
  let p := stderr+BitVec.ofNat 64 off
  have file : stderr.toNat+233≤Memory.userLimit := by decide
  have addr : p.toNat=stderr.toNat+off := toNat_add_ofNat file (by change off+bits/8≤232 at fits; omega)
  have hi : p.toNat+bits/8≤0x417108 := by
    rw [addr]; change off+bits/8≤232 at fits; have : stderr.toNat=0x417020 := rfl; omega
  have out : Outside a.caller.rsp 1120 above p (bits/8) := layout.dataOut (Nat.le_trans hi (by decide))
  have win := here.window
  cases res with
  | @denied e v m value r err raw saved zero fr errno df =>
    obtain ⟨gm,gs⟩ := spilledAgree win (by decide) top (replyCurrent r) r saved
    have fs : word _ 53=a.tp := (congrArg Prod.fst saved.ctrl).trans tls
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53)=errnoAddr a.tp := by
      rw [fs]; unfold Musl.errnoSlot errnoAddr; rw [gs.load _ _ here.tpOut,here.errno.2.1]
    apply Eq.trans _ (gm.load p bits out)
    apply fr.load out.1
    intro x hx
    have win' := gm.window win
    have sp : word v 4=a.caller.rsp-BitVec.ofNat 64 40 := saved.sp
    simp only [Fopen.normRanges,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact win'.outApart out ⟨48,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · exact win'.outApart out ⟨64,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · exact win'.outApart out ⟨80,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · dsimp only; rw [en,layout.tpEq]
      exact win'.injective.apart out.1 (by decide) (.inl (Nat.le_trans hi (by decide)))
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have g := fdopenAgree win (by decide) top (replyCurrent r) r saved child
    have start := g.load p bits out
    have w := (g.window win).lower (d:=48) (by decide)
    have sp : inner.rsp=a.caller.rsp-48 := child.sp
    have next := Agree.of_kept w (Fdopen.prefixFrame inner) (slotsIn inner sp (by decide) (by omega) _)
    have outside : Outside (a.caller.rsp-48#64) (1120-48) (above+48) p (bits/8) := by
      refine ⟨out.1,.inl ?_⟩; rw [win.at_ (k:=48) (by decide)]; have := layout.stackBase; omega
    have prefix_ := next.load p bits outside
    obtain ⟨_,_,_,A,_,fail|done_⟩ := returned.allocation
    · have held := FileHeap.fieldKept A.heap.keep kept fits
      obtain ⟨_,_,store⟩ := fail
      have final_ := failedCloseMemory closed (store ▸ A.heap.sys.ready.kvm)
      apply (Musl.memLoad_of_memory final_.1 final_.2 p bits).trans
      rw [store]; exact held.trans (prefix_.trans start)
    · exact (done_.file.rep.nonnull zero).elim

/-- The frozen tokenizer context supplies the protected FILE range itself. -/
theorem BeforeMainOpen.failedLbf {e caller c keep v m w o rs}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0) :
    field o.store stderr 144 32=field m stderr 144 32 := by
  let d := openCtx v w m
  have data := h.layoutAt arg
  have keep : (stderr,Musl.Stdio.fileBytes)∈(e.context d).keep := by
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left; decide
  have eq := failedOpenStderr (a:=(e.context d).toContext) reply.1.2 null data.geometry data.heap keep data.top data.fs 144 32 (by decide)
  have frame := Agree.of_kept h.heap.window (BytePieces.openFrame v m) (fun _ hw => mainOpenWrites h.regs (by decide) hw)
  exact eq.trans (frame.load _ 32 (h.layout.dataOut (by decide)))

end ProvableZdr.Llama2c.BuildTokenizer.Build
