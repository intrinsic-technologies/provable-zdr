import ProvableZdr.Llama2c.Compute.Forward.Scores.Slots
import ProvableZdr.Llama2c.Img.Evals60

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 22000

def model (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64
def table (v : Regs) (m : KernelData) := memLoad m (model v m+232) 64
def headIndex (i : Nat) := BitVec.ofNat 64 (4096*i)
def headRow (v : Regs) (m : KernelData) (i : Nat) := table v m+(headIndex i <<< 2)

structure AddressInput (cm : CodeMap) (v : Regs) (m : KernelData) (head pos : Nat) : Prop where
  stack : Slots.Stack cm m (word v 4)
  descriptor : Readable m (model v m) 240
  position : memLoad m (word v 4+76) 32=BitVec.ofNat 32 pos
  posLt : pos<512
  number : memLoad m (word v 4+72) 32=BitVec.ofNat 32 head
  headLt : head<32
  seqLen : memLoad m (model v m+24) 32=4096

structure Addressed (v w : Regs) (m : KernelData) (head : Nat) : Prop where
  pointer : word w 1=headRow v m head
  number : word w 2=BitVec.ofNat 64 head
  bx : w[3]=v[3]
  sp : w[4]=v[4]
  model : word w 7=Scores.model v m
  r8 : w[8]=v[8]
  r9 : w[9]=v[9]
  cursor : w[14]=v[14]
  query : word w 15=memLoad m (Scores.model v m+208) 64
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

private theorem idx (i : Fin 32) :
    cbwSpec 64 (4096*BitVec.ofNat 32 i.val)=headIndex i.val ∧ (BitVec.ofNat 32 i.val).setWidth 64=BitVec.ofNat 64 i.val := by
  have all : ∀ j : Fin 32, cbwSpec 64 (4096*BitVec.ofNat 32 j.val)=headIndex j.val ∧
      (BitVec.ofNat 32 j.val).setWidth 64=BitVec.ofNat 64 j.val := by decide +kernel
  exact all i

private theorem sign (i : Fin 512) :
    ((testFlags (BitVec.ofNat 32 i.val &&& BitVec.ofNat 32 i.val)).SF.getD false)=false := by
  have all : ∀ j : Fin 512, ((testFlags (BitVec.ofNat 32 j.val &&& BitVec.ofNat 32 j.val)).SF.getD false)=false := by decide +kernel
  exact all i

/-- Load the score and query tables and install the four per-head stack fields.
    Score rows are 4,096 floats apart, even with only 512 executable positions. -/
theorem addresses {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
    {v m head pos} (p : AddressInput img.code v m head pos) :
    ∃ w n, StepsLe img 24 (atBlock 46 (b46 π) v m) (atBlock 47 (b47 π) w n) ∧ Addressed v w m head ∧
      Slots.Values n (word v 4) (table v m) (headIndex head) (word v 14 <<< 2) (headRow v m head) ∧
      KeptBytes m n (Slots.writes (word v 4)) := by
  let sp := word v 4
  let base := table v m
  let ix := headIndex head
  let q := word v 14 <<< 2
  let row := headRow v m head
  let n := Slots.saved m sp base ix q row
  let m1 := memStore m (sp+96) base
  let m2 := memStore m1 (sp+104) ix
  let m3 := memStore m2 (sp+32) q
  have f1 : KeptBytes m m1 [(sp+96,8)] := KeptBytes.store ..
  have f2 := f1.trans (KeptBytes.store m1 (sp+104) ix)
  have f3 := f2.trans (KeptBytes.store m2 (sp+32) q)
  have field (k : KernelData) (hs : Memory.space k=Memory.space m) (off : Nat) (fit : Fits off 8 168)
      (x : BitVec 64) (d : 76+4≤off ∨ off+8≤76) := Slots.other p.stack hs 76 off 32 ⟨by decide,by decide⟩ fit x d
  have pos' : memLoad m3 (sp+76) 32=BitVec.ofNat 32 pos :=
    (field m2 f2.space 32 ⟨by decide,by decide⟩ q (by decide)).trans
      ((field m1 f1.space 104 ⟨by decide,by decide⟩ ix (by decide)).trans
        ((field m rfl 96 ⟨by decide,by decide⟩ base (by decide)).trans p.position))
  have modelR : Readable m (sp+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 168).read p.stack.read
  have headR : Readable m (sp+72) 4 := (⟨by decide,by decide⟩ : Fits 72 4 168).read p.stack.read
  have seqR : Readable m (model v m+24) 4 := (⟨by decide,by decide⟩ : Fits 24 4 240).read p.descriptor
  have attR : Readable m (model v m+232) 8 := (⟨by decide,by decide⟩ : Fits 232 8 240).read p.descriptor
  have queryR : Readable m (model v m+208) 8 := (⟨by decide,by decide⟩ : Fits 208 8 240).read p.descriptor
  have w96 : Writable img.code m (sp+96) 8 := (⟨by decide,by decide⟩ : Fits 96 8 168).write p.stack.write
  have w104 : Writable img.code m1 (sp+104) 8 := f1.writable ((⟨by decide,by decide⟩ : Fits 104 8 168).write p.stack.write)
  have w32 : Writable img.code m2 (sp+32) 8 := f2.writable ((⟨by decide,by decide⟩ : Fits 32 8 168).write p.stack.write)
  have p76 : Readable m3 (sp+76) 4 := f3.readable ((⟨by decide,by decide⟩ : Fits 76 4 168).read p.stack.read)
  have w64 : Writable img.code m3 (sp+64) 8 := f3.writable ((⟨by decide,by decide⟩ : Fits 64 8 168).write p.stack.write)
  obtain ⟨mul,extend⟩ := idx ⟨head,p.headLt⟩
  have flag := sign ⟨pos,p.posLt⟩
  have heads := p.number
  have seq := p.seqLen
  have go : ∃ w, (atBlock 46 (b46 π) v m).blockStep img=.next (atBlock 47 (b47 π) w n) ∧ Addressed v w m head := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b46_eval]
    dsimp only [m3,m2,m1,base,table,model,ix,q,sp,word] at modelR headR seqR attR queryR w96 w104 w32 p76 w64 heads seq pos'
    simp only [modelR,headR,seqR,attR,queryR,seq,heads,mul,extend,w96,w104,w32,p76,w64,pos',flag,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,post⟩ := go
  exact ⟨w,n,StepsLe.blockAt lookup step (by decide : max 1 (counts 46).length≤24),post,Slots.values p.stack ..,Slots.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Scores
