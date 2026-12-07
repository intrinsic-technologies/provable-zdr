import ProvableZdr.Llama2c.Musl.Stdio.FgetsDrain
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem headPtr (c : Call) : headDst.ptr c = dest c := by change dest c+0=_; bv_omega

private theorem tailPtr (c : Call) (i : Nat) : (dstByte (i+1)).ptr c = dest c+1+BitVec.ofNat 64 i := by
  change dest c+BitVec.ofNat 64 (i+1)=_; rw [BitVec.ofNat_add]; bv_omega

private theorem loadByte (k : KernelData) (p : Ptr) : memLoad k p 8 = (memByte k p).toBitVec := by simp [memLoad]

structure LineResult (c : Call) (head : UInt8) (tail : List UInt8) (m : KernelData) (o : Uflow.Out) : Prop where
  abi : c.Returns o
  value : word o.values 0 = dest c
  byte : memLoad o.store (dest c) 8 = head.toBitVec
  body : ∀ i (hi : i < (tail++[10]).length), memLoad o.store (dest c+1+BitVec.ofNat 64 i) 8 = (tail++[10])[i].toBitVec
  term : memLoad o.store ((nul tail.length).ptr c) 8 = 0
  pos : field o.store stdin 8 64 = first+BitVec.ofNat 64 (tail.length+1)
  last : field o.store stdin 16 64 = first+BitVec.ofNat 64 (tail.length+1)
  frame : KeptBytes m o.store (lineWrites c tail.length)

theorem lineReturn {c v m} (g : LineRoom c m) (f : ExitFrame c m) (r : Registers c v)
    {h : UInt8} {tail : List UInt8} (win : Window m tail) (fits : tail.length ≤ 509)
    (prompt : Spec.Llama2c.PromptOk (h::tail)) (pos : word v 12 = dest c) (len : word v 15 = 511)
    (val : word v 0 = h.toBitVec.setWidth 64) (df : v[22].get 1 = 0) :
    ∃ o, ExecWithin image (13*tail.length+118) (block 29 Fn.fgets.b29 v m) o ∧ LineResult c h tail m o := by
  let d := tail.length
  have enough : d ≤ 509 := fits
  have valid := preValid fits
  have wr : Writable code m (dest c) 1 := headPtr c ▸ g.wr (a:=headDst) (by decide)
  let k1 := memStore m (dest c) h.toBitVec
  have khead := KeptBytes.store m (dest c) h.toBitVec
  have headWrites : sliceRanges c [headDst] = [(dest c,1)] := by
    change [(headDst.ptr c,1)]=_; rw [headPtr]
  have hframe : KeptBytes m k1 (sliceRanges c [headDst]) := headWrites ▸ khead
  obtain ⟨u,move,uf,up,ul⟩ := head r pos len h val wr
  have special := prompt_lf prompt
  rw [ite_eq_right special.1] at move
  have g1 := g.ofSpace hframe.space
  have w1 := win.keep g hframe fits (fun b hb => by obtain rfl := List.mem_singleton.mp hb; exact valid _ (.head _))
  obtain ⟨w,k2,search,wf,wp,wl,hit,scanFrame⟩ := scan (g1.scanRoom fits) w1 special.2 fits uf up ul
  have scanWritesEq : scanWrites c = sliceRanges c [stack10,stack11] := by
    change _ = [(stack10.ptr c,8),(stack11.ptr c,8)]; rw [ptr10,ptr11]; rfl
  have sf := scanWritesEq ▸ scanFrame
  have g2 := g1.ofSpace sf.space
  have w2 := w1.keep g1 sf fits (fun b hb => by
    rcases List.mem_cons.mp hb with rfl|hb
    · exact valid _ (.tail _ (.head _))
    · obtain rfl := List.mem_singleton.mp hb; exact valid _ (.tail _ (.tail _ (.head _))))
  have start : Thread.enter image "fgets" 29 v m [] = some (block 29 Fn.fgets.b29 v m) := by
    rw [Thread.enter_of_func lookup]; rfl
  have dir : w[22] = v[22] := (Direction.steps (move.trans search)
    (Direction.Start.running ⟨"fgets",29,v,m,[],by decide,trivial,rfl,start⟩)).2.2.choose_spec.1
  obtain ⟨z,k3,copied,zf,zp,zn,copyFrame,bytes⟩ := copy (g2.copyRoom fits) fits wf wp wl hit w2.pos (dir ▸ df)
  have copyWrites : [(scratch c,8),(dest c+1,d+1)] = sliceRanges c [stack10,dstRest d] := by
    change _ = [(stack10.ptr c,8),(dest c+1,d+1)]; rw [ptr10]
  have cf := copyWrites ▸ copyFrame
  have preFrame : KeptBytes m k3 (sliceRanges c (preWrites d)) := (hframe.trans sf).trans cf
  have g3 := g.ofSpace preFrame.space
  have w3 := win.keep g preFrame fits valid
  obtain ⟨o,finish,abi,rc,nulByte,rpos,rend,endFrame⟩ := drain g3 (preStage f g fits preFrame) zf w3.pos w3.last
    ((nulPtr c d).symm ▸ zp) zn fits
  refine ⟨o,(((move.trans search).trans copied).exec finish).mono (by omega),abi,rc,?_,?_,nulByte,rpos,rend,
    preFrame.trans endFrame⟩
  · have afterHead := (sf.trans cf).trans endFrame
    have saved := g1.load (W:=[stack10,stack11,stack10,dstRest d,cursorPos,nul d]) afterHead
      (a:=headDst) (bits:=8) (by decide) rfl (fun b hb => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [Slice.valid,Slice.separate,Area.size,fileBytes] <;> omega)
    rw [headPtr] at saved
    exact saved.trans (memLoad_memStore_kernel code m _ (by decide) (by decide) _ wr)
  · intro i hi
    have bound : i < d+1 := by simpa [d] using hi
    have hv : (dstByte (i+1)).valid := ⟨by change 0<1; decide,by change i+1+1 ≤ 512; omega⟩
    have save := g3.load endFrame hv (bits:=8) rfl (fun b hb => by
      refine ⟨postValid fits _ hb,?_⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact .inl (by intro eq; cases eq)
      · obtain rfl := List.mem_singleton.mp hb; exact .inr (.inl (by change i+1+1 ≤ d+2; omega)))
    rw [tailPtr] at save
    exact save.trans ((loadByte ..).trans ((congrArg UInt8.toBitVec (bytes i bound)).trans
      ((loadByte ..).symm.trans (w2.bytes i hi))))

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
