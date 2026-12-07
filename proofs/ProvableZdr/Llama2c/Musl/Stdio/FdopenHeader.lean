import ProvableZdr.Llama2c.Musl.Stdio.FdopenMode

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev fd (c : Call) := (word c.args 7).setWidth 32

def buffered (c : Call) (m : KernelData) (p : Ptr) :=
  let k := memStore m (p+120) (fd c)
  let k := memStore k (p+88) (p+240)
  let k := memStore k (p+96) (1024 : Ptr)
  memStore k (p+144) (-1 : BitVec 32)

def callbacks (m : KernelData) (p : Ptr) :=
  let k := memStore m (p+80) (0x40eff7 : Ptr)
  let k := memStore k (p+24) (0x40ef09 : Ptr)
  memStore k (p+64) ((0x40efff : Ptr) ++ (0x40ef2c : Ptr))

def locked (m : KernelData) (p : Ptr) := memStore (callbacks m p) (p+140) (-1 : BitVec 32)

/-- The no-write flag skips the terminal ioctl. The four actual stores install
the descriptor, the buffer after UNGET, its full capacity and a negative lbf. -/
theorem setBuffer {c m p v} (r : Live c p v) (ax : word v 0=8) (f : FileAccess m p) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 8 (block 13 Fn.__fdopen.b13 v m s) (block 18 Fn.__fdopen.b18 w (buffered c m p) s) ∧ Live c p w := by
  have bx : Value.get 64 v[3]=p := r.bx
  have savedFd : Value.get 64 v[12]=fdWord c := r.fd
  have wr120 := f.writeAt 120 4 (by decide) (by decide)
  have wr88 := f.writeAt 88 8 (by decide) (by decide)
  have wr96 := f.writeAt 96 8 (by decide) (by decide)
  have wr144 := f.writeAt 144 4 (by decide) (by decide)
  have go : ∃ w, (block 13 Fn.__fdopen.b13 v m s).blockStep image=.next (block 18 Fn.__fdopen.b18 w (buffered c m p) s) ∧ Live c p w := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b13_eval]; dsimp only
    unfold word at ax; rw [bx,ax,savedFd]; simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left wr120,ite_eq_left wr88,ite_eq_left wr96,ite_eq_left wr144]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq,Refine.testFlags_ZF,
      show (((8 : Ptr).setWidth 8 &&& 8)==0)=false from by decide,Bool.not_false,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,r.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨w,next,live⟩ := go
  exact ⟨_,StepsLe.blockAt lookup next (by decide),live⟩

abbrev readPtr : Ptr := 0x416fd8
abbrev threaded : Ptr := 0x417361

/-- The read callback is loaded from the linked constant at 0x416fd8. The
paired SSE store installs the read and write callbacks in adjacent fields. -/
theorem setCallbacks {c m p v} (r : Live c p v) (f : FileAccess m p)
    (threadRead : Readable m threaded 1) (single : memLoad m threaded 8=0)
    (ptrRead : Readable m readPtr 8) (readValue : memLoad m readPtr 64=0x40ef2c) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 12 (block 18 Fn.__fdopen.b18 v m s) (block 20 Fn.__fdopen.b20 w (locked m p) s) ∧ Live c p w := by
  have bx : Value.get 64 v[3]=p := r.bx
  have wr80 := f.writeAt 80 8 (by decide) (by decide)
  have wr24 := f.writeAt 24 8 (by decide) (by decide)
  have wr64 := f.writeAt 64 16 (by decide) (by decide)
  have store : ∃ w, (block 18 Fn.__fdopen.b18 v m s).blockStep image=.next (block 19 Fn.__fdopen.b19 w (callbacks m p) s) ∧ Live c p w := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b18_eval]; dsimp only
    rw [bx]; simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left threadRead,ite_eq_left ptrRead,ite_eq_left wr80,ite_eq_left wr24,ite_eq_left wr64,single,readValue]
    exact ⟨_,rfl,r.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨w,go,live⟩ := store
  have wr140 := f.writeAt 140 4 (by decide) (by decide)
  have bx' : Value.get 64 w[3]=p := live.bx
  have lock : ∃ u, (block 19 Fn.__fdopen.b19 w (callbacks m p) s).blockStep image=.next (block 20 Fn.__fdopen.b20 u (locked m p) s) ∧ Live c p u := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b19_eval,bx']; simp only [image_code,callbacks,writable_memStore_iff]
    erw [ite_eq_left wr140]
    exact ⟨_,rfl,live.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨u,go',live'⟩ := lock
  exact ⟨_,(StepsLe.blockAt lookup go (n:=11) (by decide)).trans (StepsLe.blockAt lookup go' (n:=1) (by decide)),live'⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
