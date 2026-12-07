import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Frame

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

structure Registers (b : Buffers) (i : Nat) (v : Regs) : Prop where
  sp : word v 4 = b.sp
  head : word v 3 = 128
  key : word v 5 = b.k
  dim : word v 12 = 4096
  index : word v 13 = BitVec.ofNat 64 (2*i)
  query : word v 14 = b.q
  cos : word v 15 = b.sp+296
  ctrl : Powf.DefaultControl v

theorem Registers.afterCall {b i v w} (r : Registers b i v) (sp : word w 4 = word v 4)
    (s : CalleeSavedKept v w) : Registers b i w := by
  obtain ⟨bx,bp,r12,r13,r14,r15,c⟩ := s
  exact ⟨sp.trans r.sp,bx.trans r.head,bp.trans r.key,r12.trans r.dim,r13.trans r.index,r14.trans r.query,
    r15.trans r.cos,(congrArg Prod.snd c).trans r.ctrl⟩

private theorem keepWord {v w : Regs} {i : Nat} {hi : i < Reg.count} (eq : w[i] = v[i]) :
    word w i hi = word v i hi := congrArg (Value.get 64) eq

theorem Registers.afterBlock {b i v w} (r : Registers b i v) (kept : Keep v w) : Registers b i w := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,c⟩ := kept
  exact r.afterCall (keepWord sp) ⟨keepWord bx,keepWord bp,keepWord r12,keepWord r13,keepWord r14,keepWord r15,c⟩

theorem Registers.advanced {b i v w} (r : Registers b i v) (a : Advance v w) : Registers b (i+1) w := by
  refine ⟨(keepWord a.sp).trans r.sp,(keepWord a.bx).trans r.head,(keepWord a.bp).trans r.key,
    (keepWord a.dim).trans r.dim,?_,(keepWord a.query).trans r.query,(keepWord a.cos).trans r.cos,
    (congrArg Prod.snd a.control).trans r.ctrl⟩
  rw [a.pair,r.index,show 2*(i+1) = 2*i+2 by omega,BitVec.ofNat_add]
  rfl

private theorem scaled (i : Nat) : BitVec.ofNat 64 (2*i) <<< 2 = BitVec.ofNat 64 (8*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl,←BitVec.ofNat_mul,
    show 2*i*4 = 8*i by omega]

noncomputable def start (i : Nat) (v : Regs) (m : KernelData) :=
  if i < 2048 then block 33 (b33 Img.place_forward) v m else block 40 (b40 Img.place_forward) v m

noncomputable def cost : Nat := 263+4+((counts 37).length+(counts 38).length)+3

/-- Both trigonometric calls, both paired vector stores, and the increment and signed backedge. -/
theorem iterationKept {m n b p i v} (h : Pre m b p) (hp : p < 512) (hi : i < 2048)
    (r : Registers b i v) (fr : KeptBytes m n (footprint b)) :
    ∃ w o, StepsLe Img.image cost (start i v n) (start (i+1) w o) ∧ Registers b (i+1) w ∧ savedControls w=savedControls v ∧ KeptBytes m o (footprint b) := by
  have idx : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i) := by rw [r.index]; simp
  have hd : (word v 3).setWidth 32 = 128 := by rw [r.head]; decide
  obtain ⟨s,n1,sc,sp,saved,cf⟩ := runKept n v hi hp idx hd r.ctrl (r.sp ▸ h.pairAt fr)
    (r.sp ▸ h.stackAt fr) (by rw [r.sp,r.cos])
  have rs := r.afterCall sp saved
  rw [r.sp] at cf
  have fr1 := h.fromCalls fr cf
  have stack (d : Nat) (hd : d+4 ≤ 304) : Readable n1 (Value.get 64 s[4]+BitVec.ofNat 64 d) 4 := by
    change Readable n1 (word s 4+_) 4
    rw [rs.sp]
    exact fr1.readable ((show Fits d 4 304 from ⟨by decide,hd⟩).read h.stack.body)
  have kv : memLoad n1 (Value.get 64 s[4]+136) 32 = 4096 := by
    change memLoad n1 (word s 4+136) 32 = 4096
    rw [rs.sp]; exact (h.stackLoad fr1 136 (by decide)).trans h.kv
  obtain ⟨t,next,k1⟩ := both s n1 hi (by change (word s 13).setWidth 32 = _; rw [rs.index]; simp)
    (stack 296 (by decide)) (stack 300 (by decide)) (stack 136 (by decide)) kv
  have rt := rs.afterBlock k1
  have qa : query t = b.q+BitVec.ofNat 64 (8*i) := by unfold query; rw [rt.query,rt.index,scaled]
  have ka : key t = b.k+BitVec.ofNat 64 (8*i) := by unfold key; rw [rt.key,rt.index,scaled]
  have cell : Fits (8*i) 8 16384 := ⟨by decide,by omega⟩
  obtain ⟨u,n2,stores,k2,cells⟩ := storePair t n1 (maskedControl rt.ctrl)
    (qa ▸ fr1.readable (cell.read h.qRead)) (qa ▸ fr1.writable (cell.write h.qWrite))
    (ka ▸ fr1.readable (cell.read h.kRead)) (ka ▸ fr1.writable (cell.write h.kWrite))
  have ru := rt.afterBlock k2
  obtain ⟨w,edge,advance⟩ := nextPair u n2 hi ru.index (by change (word u 12).setWidth 32 = _; rw [ru.dim]; decide)
  rw [qa,ka] at cells
  refine ⟨w,n2,?_,ru.advanced advance,advance.control.trans (k2.2.2.2.2.2.2.2.trans (k1.2.2.2.2.2.2.2.trans saved.2.2.2.2.2.2)),h.fromCells fr1 hi cells⟩
  unfold start
  rw [ite_eq_left hi]
  exact ((sc.trans next).trans stores).trans edge

theorem iteration {m n b p i v} (h : Pre m b p) (hp : p < 512) (hi : i < 2048)
    (r : Registers b i v) (fr : KeptBytes m n (footprint b)) :
    ∃ w o, StepsLe Img.image cost (start i v n) (start (i+1) w o) ∧ Registers b (i+1) w ∧ KeptBytes m o (footprint b) := by
  obtain ⟨w,o,go,regs,_,frame⟩ := iterationKept h hp hi r fr
  exact ⟨w,o,go,regs,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
