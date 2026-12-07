import ProvableZdr.Llama2c.Compute.Forward.Projection.Invoke
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve
import ProvableZdr.Llama2c.Img.Evals55

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

inductive Site | query | key | value deriving DecidableEq
def Site.label : Site → Nat | .query => 28 | .key => 29 | .value => 30
noncomputable def Site.body : Site → Body KernelData | .query => b28 π | .key => b29 π | .value => b30 π
noncomputable def Site.target : Site → Body KernelData | .query => b29 π | .key => b30 π | .value => b31 π
noncomputable def Site.pc (s : Site) := π.pc code (match s with | .query => 239 | .key => 247 | .value => 254)
def Site.kind : Site → Weight | .query => .query | .key => .key | .value => .value
def Site.weight : Site → BitVec 64 | .query => 64 | .key => 72 | .value => 80
def Site.out : Site → BitVec 64 | .query => 208 | .key => 216 | .value => 224
def Site.model (s : Site) (v : Regs) (m : KernelData) := match s with | .query => memLoad m (word v 4+56) 64 | _ => word v 13
def Site.input (s : Site) (v : Regs) (m : KernelData) := match s with | .query => word v 5 | _ => memLoad m (word v 4+112) 64
def Site.offset (s : Site) (v : Regs) (m : KernelData) := match s with
  | .query => memLoad m (word v 4+176) 64 <<< 4 | _ => word v 15
def Site.fields (s : Site) (v : Regs) (m : KernelData) := match s with
  | .query => memStore m (word v 4+112) (word v 5) | _ => m
def Site.caller (s : Site) (v : Regs) (m : KernelData) := match s with
  | .query => memStore (Site.query.fields v m) (word v 4+208) (s.offset v m) | _ => m
def Site.saves (s : Site) (sp : BitVec 64) : List Range := match s with | .query => [(sp+112,8),(sp+208,8)] | _ => []
def Site.matrix (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨s.kind,layer,file,q,scale,s.input v m,memLoad (s.fields v m) (s.model v m+s.weight) 64+s.offset v m,
    memLoad (s.fields v m) (s.model v m+s.out) 64,word v 4⟩

structure Setup (s : Site) (v : Regs) (m : KernelData) : Prop where
  stack : Readable m (word v 4) 216
  write : s=.query → Writable img.code m (word v 4+112) 8 ∧ Writable img.code m (word v 4+208) 8
  model : Readable m (s.model v m) 232
  width : (word v 12).setWidth 32=4096
  kv : s≠.query → memLoad m (word v 4+136) 32=4096

def Site.bx (s : Site) (v : Regs) (l : Matrix) := match s with | .query => l.out | _ => word v 3
def Site.bp (s : Site) (v : Regs) (l : Matrix) := match s with | .key => l.out | _ => word v 5
def Site.r15 (s : Site) (v : Regs) (m : KernelData) (l : Matrix) := match s with | .value => l.weightDesc | _ => s.offset v m

structure Live (s : Site) (v w : Regs) (m : KernelData) (l : Matrix) : Prop where
  bx : word w 3=s.bx v l
  bp : word w 5=s.bp v l
  dim : word w 12=word v 12
  model : word w 13=s.model v m
  residual : word w 14=word v 14
  offset : word w 15=s.r15 v m l
  controls : savedControls w=savedControls v

theorem lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
  (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

theorem Site.spill (s : Site) (v : Regs) (m : KernelData) : KeptBytes m (s.caller v m) (s.saves (word v 4)) := by
  cases s
  · exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  all_goals exact KeptBytes.refl ..

private theorem enter (s : Site) {v m layer file q scale} (p : Setup s v m)
    (ret : Writable img.code m (word v 4-8) 8) :
    ∃ a, (atBlock s.label s.body v m).blockStep img=.ofOption (Thread.enterFn img "matmul" a
      (memStore (s.caller v m) (word v 4-8) s.pc) [.call "forward" (s.label+1) (some ⟨64,s.pc⟩)]) ∧
      Arguments (s.matrix v m layer file q scale) a ∧ Live s v a m (s.matrix v m layer file q scale) := by
  have read (i len : Nat) (fit : Fits i len 216) := fit.read p.stack
  have model (i : Nat) (fit : Fits i 8 232) := fit.read p.model
  have width : (((word v 12).setWidth 32).setWidth 64).setWidth 32=4096 := by rw [p.width]; rfl
  have push := (s.spill v m).writable ret
  cases s with
  | query =>
    obtain ⟨w112,w208⟩ := p.write rfl
    have spill := KeptBytes.store m (word v 4+112) (word v 5)
    have rd56 : Readable m (word v 4+56) 8 := read 56 8 ⟨by decide,by decide⟩
    have rd176 : Readable m (word v 4+176) 8 := read 176 8 ⟨by decide,by decide⟩
    have rd208 : Readable (Site.query.fields v m) (Site.query.model v m+208) 8 := spill.readable (model 208 ⟨by decide,by decide⟩)
    have rd64 : Readable (Site.query.fields v m) (Site.query.model v m+64) 8 := spill.readable (model 64 ⟨by decide,by decide⟩)
    have wr := spill.writable w208
    simp only [Site.fields,Site.caller,Site.offset,Site.model,word] at rd56 rd176 rd208 rd64 w112 wr push
    unfold Site.label Site.body Site.pc atBlock; rw [Thread.blockStep_enter lookup,b28_eval]
    simp only [rd56,rd176,w112,rd208,rd64,wr,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,rfl,rfl,rfl,width,width⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | key | value =>
    have kv := p.kv (by decide)
    have len : Readable m (word v 4+136) 4 := read 136 4 ⟨by decide,by decide⟩
    have ptr : Readable m (word v 4+112) 8 := read 112 8 ⟨by decide,by decide⟩
    have out : Readable m (word v 13+216) 8 := model 216 ⟨by decide,by decide⟩
    have wt : Readable m (word v 13+72) 8 := model 72 ⟨by decide,by decide⟩
    have out' : Readable m (word v 13+224) 8 := model 224 ⟨by decide,by decide⟩
    have wt' : Readable m (word v 13+80) 8 := model 80 ⟨by decide,by decide⟩
    simp only [Site.caller,word] at push len ptr kv out wt out' wt'
    unfold Site.label Site.body Site.pc atBlock; rw [Thread.blockStep_enter lookup]
    first | rw [b29_eval] | rw [b30_eval]
    simp only [out,wt,out',wt',len,ptr,push,kv,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,rfl,rfl,by first | rfl | exact BitVec.add_comm ..,width,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,by first | rfl | exact BitVec.add_comm ..,rfl⟩

/-- Run a complete query, key or value matmul and check its machine return.
    The query stores the shared descriptor and layer offset in the caller frame. -/
theorem run (s : Site) {v m layer file q scale} (p : Setup s v m)
    (space : MemoryPre img.code Img.place_matmul m (s.matrix v m layer file q scale))
    (input : Outside ((s.matrix v m layer file q scale).inputDesc,16) (s.saves (word v 4)))
    (weights : Outside ((s.matrix v m layer file q scale).weightDesc,16) (s.saves (word v 4)))
    (group : Outside (Matmul.groupSize Img.place_matmul,4) (s.saves (word v 4))) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 33615932 (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w n) ∧
      word w 4=word v 4 ∧ Live s v w m (s.matrix v m layer file q scale) ∧
      KeptBytes m n (s.saves (word v 4) ++ (s.matrix v m layer file q scale).writes) ∧
      KeptBytes (s.caller v m) n (s.matrix v m layer file q scale).writes := by
  have eq : (ir π).blocks (s.label+1)=some s.target := by cases s <;> rfl
  obtain ⟨a,step,args,regs⟩ := enter s p space.push
  have spill := s.spill v m
  obtain ⟨w,n,call,sp,abi,frame⟩ := invoke (l:=s.matrix v m layer file q scale) (pc:=s.pc)
    (m:=s.caller v m) (dispatch:=m) (v:=v) (a:=a) (b:=s.label) (body:=s.body) lookup eq step
    (by cases s <;> decide +kernel) args (space.after spill input weights group) (MxcsrMasked.of_saved regs.controls mx)
  refine ⟨w,n,call.mono ?_,sp,⟨abi.1.trans regs.bx,abi.2.1.trans regs.bp,abi.2.2.1.trans regs.dim,
    abi.2.2.2.1.trans regs.model,abi.2.2.2.2.1.trans regs.residual,abi.2.2.2.2.2.1.trans regs.offset,
    abi.2.2.2.2.2.2.trans regs.controls⟩,spill.trans frame,frame⟩
  cases s <;> simp only [Site.label,Site.matrix,Site.kind,Matrix.cost,Weight.rows,Weight.cols,Spec.Llama2c.releaseConfig] <;> decide

end ProvableZdr.Llama2c.Compute.Forward.QKV
