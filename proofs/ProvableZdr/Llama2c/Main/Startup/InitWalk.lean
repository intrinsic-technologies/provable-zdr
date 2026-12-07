import ProvableZdr.Llama2c.Main.Startup.ConstructorCallback
import ProvableZdr.Llama2c.Main.Startup.StackLog
import ProvableZdr.Llama2c.Musl.Fn.Clones
import ProvableZdr.Llama2c.Registry.Callbacks

namespace ProvableZdr.Llama2c.Main.Startup.Constructor
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Fn.__libc_start_init

set_option maxHeartbeats 1200000

def saves (v : Regs) (xs : Log) : Log := (10,initPC)::(8,word v 3)::(7,word v 5)::xs
def stubLog (v : Regs) (xs : Log) : Log := (11,word v 0)::saves v xs
def resultLog (v : Regs) (xs : Log) : Log := (10,dummyPC)::stubLog v xs

/-- The first four instructions push the constructor frame and call the
    three-instruction ELF stub. Its scratch push survives its return. -/
theorem stub {raw m} (h : Window raw m) (xs : Log) (v : Regs) (sp : word v 4=raw-56) :
    ∃ w, ScopedLe image names 7 (block 0 b0 v (written raw m xs))
      (block 1 b1 w (written raw m (stubLog v xs))) ∧ word w 4=raw-80 ∧ Kept v w := by
  have a8 : word v 4-8=addr raw 7 := by rw [sp]; change raw-56-8=raw-64; bv_omega
  have a16 : word v 4-16=addr raw 8 := by rw [sp]; change raw-56-16=raw-72; bv_omega
  have a32 : word v 4-32=addr raw 10 := by rw [sp]; change raw-56-32=raw-88; bv_omega
  have win := h.atWrites xs
  obtain ⟨a,enter,asp,rax,kept⟩ := enterInit v (written raw m xs) (a8 ▸ (win.access 7).2) (a16 ▸ (win.access 8).2)
    (a32 ▸ (win.access 10).2)
  have stores : prologue v (written raw m xs)=written raw m (saves v xs) := by
    unfold prologue; rw [a8,a16,a32]; rfl
  rw [stores] at enter
  have ap := asp.trans a32
  have scratch : word a 4-8=addr raw 11 := by rw [ap]; change raw-88-8=raw-96; bv_omega
  have mem : memStore (written raw m (saves v xs)) (word a 4-8) (word a 0)=written raw m (stubLog v xs) := by
    rw [scratch,rax]; rfl
  have ret := h.load (stubLog v xs) 10
  have back : memLoad (written raw m (stubLog v xs)) (addr raw 10) 64=initPC := ret
  obtain ⟨z,leave,zsp,k⟩ := leaveInit a (written raw m (saves v xs))
    (by rw [scratch]; exact ((h.atWrites (saves v xs)).access 11).2)
    (by rw [mem,scratch]; exact ((h.atWrites (stubLog v xs)).access 11).1)
    (by rw [mem,ap]; exact ((h.atWrites (stubLog v xs)).access 10).1) (by rw [mem,ap]; exact back)
  rw [mem] at leave
  exact ⟨z,(ScopedLe.block (names:=names) lookup enter (by decide : max 1 (counts 0).length≤4) (by change "__libc_start_init"∈names; decide)).trans
    (ScopedLe.block func_init leave (by decide : max 1 (Fn._init.counts 0).length≤3) (by change "_init"∈names; decide)),
    by rw [zsp,ap]; change raw-88+8=raw-80; bv_omega,kept.trans k⟩

/-- The actual indirect CALL and the hardware return of the empty clone
    registration routine. The return PC occupies the stub's former slot. -/
theorem dummy {raw m} (h : Window raw m) (xs : Log) (v : Regs)
    (sp : word v 4=raw-80) (bx : word v 3=0x416fa0)
    (rd : Readable m 0x416fa0 8) (ptr : memLoad m 0x416fa0 64=link "frame_dummy") :
    ∃ w, ScopedLe image names 14 (block 2 b2 v (written raw m xs))
      (block 3 b3 w (written raw m ((10,dummyPC)::xs))) ∧
      word w 3=word v 3 ∧ word w 5=word v 5 ∧ word w 4=raw-80 ∧ Kept v w := by
  have next : word v 4-8=addr raw 10 := by rw [sp]; change raw-80-8=raw-88; bv_omega
  unfold word at bx next
  obtain ⟨a,step,asp,kept⟩ := Registry.initCallback_registers v (written raw m xs) frames
    (next ▸ ((h.atWrites xs).access 10).2) (bx ▸ (Window.writes xs).readable rd)
    (bx ▸ (h.callback xs).trans ptr)
  let c : Call := ⟨a,written raw m ((10,dummyPC)::xs)⟩
  have pc : place___libc_start_init.pc code 8=dummyPC := by decide +kernel
  have go : (block 2 b2 v (written raw m xs)).blockStep image=.ofOption
      (Thread.enterFn image "frame_dummy" a c.mem (.call "__libc_start_init" 3 (some ⟨64,dummyPC⟩)::frames)) := by
    rw [next,pc] at step; exact step
  have ap : c.rsp=addr raw 10 := (congrArg (Value.get 64) asp).trans next
  have ra : c.ret=dummyPC := by unfold Call.ret; rw [ap]; exact h.load ((10,dummyPC)::xs) 10
  have ready : c.Returnable := ⟨ap ▸ ((h.atWrites ((10,dummyPC)::xs)).access 10).1,ra ▸ (by decide : dummyPC.toNat<Memory.userLimit)⟩
  obtain ⟨t,u,o,entry,path,source,back,abi,mem,_,saved⟩ := clonePath c ready
    (.call "__libc_start_init" 3 (some ⟨64,dummyPC⟩)::frames)
  rw [entry] at go
  have tag : Frame.accepts (some ⟨64,dummyPC⟩) o.tag=true := by rw [abi.1,ra]; rfl
  rw [Thread.ret_call_of_accepts tag,Thread.enter_of_blocks lookup (b:=3) (body:=b3 place___libc_start_init) rfl] at back
  have prefix_ := ScopedLe.block (names:=names) lookup go (by decide : max 1 (counts 2).length≤1)
    (by change "__libc_start_init"∈names; decide)
  have suffix_ : ScopedLe image names 13 t (block 3 b3 o.values o.store) :=
    ⟨12,by decide,path.trans (.next source back (.zero _))⟩
  rw [mem] at suffix_
  refine ⟨_,prefix_.trans suffix_,?_,?_,?_,kept.mono (by decide +revert) |>.trans (saved.mono (by decide +revert))⟩
  · exact congrArg (Value.get 64) ((saved 3 (by decide)).trans (kept 3 (by decide)))
  · exact congrArg (Value.get 64) ((saved 5 (by decide)).trans (kept 5 (by decide)))
  · rw [abi.2.1,ap]; change raw-88+8=raw-80; bv_omega

/-- The one-element constructor array. Both tests execute, the return uses
    the saved stage-two PC, and the two pops recover argc and argv. -/
theorem walk {raw m} (h : Window raw m) (xs : Log) (v : Regs) (sp : word v 4=raw-56)
    (ret : memLoad (written raw m xs) (addr raw 6) 64=0x405ee8)
    (rd : Readable m 0x416fa0 8) (ptr : memLoad m 0x416fa0 64=link "frame_dummy") :
    ∃ w, ScopedLe image names 33 (block 0 b0 v (written raw m xs)) (returned w (written raw m (resultLog v xs))) ∧
      word w 3=word v 3 ∧ word w 5=word v 5 ∧ word w 4=raw-48 ∧ Kept v w := by
  obtain ⟨a,path,asp,ka⟩ := stub h xs v sp
  let mid := written raw m (stubLog v xs)
  let last := written raw m (resultLog v xs)
  obtain ⟨b,s1,bx,bp,bsp,kb⟩ := boundsStep a mid
  obtain ⟨d,s2,dx,dp,dsp,kd⟩ := testStep b mid true bx bp
  obtain ⟨e,call,ex,ep,esp,ke⟩ := dummy h (stubLog v xs) d ((dsp.trans bsp).trans asp) (dx.trans bx) rd ptr
  obtain ⟨f,s3,fx,fp,fsp,kf⟩ := increment e last
  have next : word f 3=0x416fa8 := by rw [fx,ex,dx,bx]; rfl
  obtain ⟨g,s4,_,_,gsp,kg⟩ := testStep f last false next (((fp.trans ep).trans dp).trans bp)
  have gp := (gsp.trans fsp).trans esp
  have p8 : word g 4+8=addr raw 8 := by rw [gp]; change raw-80+8=raw-72; bv_omega
  have p16 : word g 4+16=addr raw 7 := by rw [gp]; change raw-80+16=raw-64; bv_omega
  have p24 : word g 4+24=addr raw 6 := by rw [gp]; change raw-80+24=raw-56; bv_omega
  let ys := resultLog v xs
  have win := h.atWrites ys
  have ra : memLoad (written raw m ys) (addr raw 6) 64=0x405ee8 :=
    (h.load ys 6).trans ((h.load xs 6).symm.trans ret)
  obtain ⟨z,s5,zx,zp,zsp,kz⟩ := finish g (written raw m ys) (p8 ▸ (win.access 8).1)
    (p16 ▸ (win.access 7).1) (p24 ▸ (win.access 6).1) (p24 ▸ ra)
  have path1 := ScopedLe.block (names:=names) lookup s1 (by decide : max 1 (counts 1).length≤3) (by change "__libc_start_init"∈names; decide)
  have path2 := ScopedLe.block (names:=names) lookup s2 (by decide : max 1 (counts 4).length≤2) (by change "__libc_start_init"∈names; decide)
  have path3 := ScopedLe.block (names:=names) lookup s3 (by decide : max 1 (counts 3).length≤1) (by change "__libc_start_init"∈names; decide)
  have path4 := ScopedLe.block (names:=names) lookup s4 (by decide : max 1 (counts 4).length≤2) (by change "__libc_start_init"∈names; decide)
  have path5 := ScopedLe.block (names:=names) lookup s5 (by decide : max 1 (counts 5).length≤4) (by change "__libc_start_init"∈names; decide)
  refine ⟨z,(((((path.trans path1).trans path2).trans call).trans path3).trans path4).trans path5,
    ?_,?_,?_,(((((ka.trans kb).trans kd).trans ke).trans kf).trans kg).trans kz⟩
  · rw [zx,p8]; exact h.load ys 8
  · rw [zp,p16]; exact h.load ys 7
  · rw [zsp,gp]; bv_omega

end ProvableZdr.Llama2c.Main.Startup.Constructor
