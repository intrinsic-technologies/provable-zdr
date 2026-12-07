import ProvableZdr.Llama2c.Musl.Stdio.FileStores
import ProvableZdr.Llama2c.Musl.Stdio.FdopenHeader
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img FileStores

theorem launchReadPtr {m} (data : LaunchImage.DataAtLaunch m) : memLoad m readPtr 64=0x40ef2c := by
  rw [data.load _ _ (by decide) (by decide)]
  decide +kernel

/-- Decode any whole field in the 232 header bytes cleared by memset. -/
theorem zeroField {m p} (zero : ∀ i<232, memLoad m (p+BitVec.ofNat 64 i) 8=0)
    (off len : Nat) (bound : off+len≤232) : field m p off (8*len)=0 := by
  apply memLoad_eq_of_memByte (by simp)
  intro i hi
  have h := storedByte_memLoad m (p+BitVec.ofNat 64 (off+i)) (n:=8) 0 (by decide)
  rw [zero _ (by omega)] at h
  rw [show p+BitVec.ofNat 64 (off+i)+BitVec.ofNat 64 0=p+BitVec.ofNat 64 (off+i) from by bv_omega] at h
  rw [BitVec.add_assoc,←BitVec.ofNat_add,←h]
  simp [storedByte]

def headerStores (c : Call) (p : Ptr) : List Store :=
  [⟨140,4,-1⟩,⟨64,16,(0x40efff : Ptr) ++ (0x40ef2c : Ptr)⟩,⟨24,8,0x40ef09⟩,⟨80,8,0x40eff7⟩,
   ⟨144,4,-1⟩,⟨96,8,1024⟩,⟨88,8,p+240⟩,⟨120,4,fd c⟩]

theorem storesFit (c : Call) (p : Ptr) : Fits (headerStores c p) := by
  intro x h
  simp only [headerStores,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [Store.Fits] <;> decide

theorem headerStore (c : Call) (m : KernelData) (p : Ptr) :
    locked (buffered c m p) p=applyStores m p (headerStores c p) := rfl

structure Initial (m : KernelData) (p : Ptr) : Prop where
  flags : field m p 0 32=8
  zero : ∀ off len, 0<len → 4≤off → off+len≤232 → field m p off (8*len)=0

/-- The newly initialized read-only FILE has clear status bits, no orientation
and empty read and write windows before insertion in the open-file list. -/
structure Fresh (m : KernelData) (p : Ptr) (kind : FileKind) : Prop where
  rep : FileRep m p kind
  flags : field m p 0 32=8
  mode : field m p 136 32=0
  rpos : field m p 8 64=0
  rend : field m p 16 64=0
  wbase : field m p 56 64=0
  wpos : field m p 40 64=0
  wend : field m p 32 64=0
  prev : field m p 104 64=0
  next : field m p 112 64=0
  lbf : field m p 144 32= -1

/-- All FILE fields required at an open call boundary, including both halves
of the callback pair, follow from the linked stores and the zeroed header. -/
theorem represented {c m p kind} (st : FileHeap.Storage m p) (pre : Initial m p)
    (file : kind=FileKind.checkpoint ∨ kind=.tokenizer) (descriptor : fd c=BitVec.ofNat 32 kind.fd) :
    let k := locked (buffered c m p) p
    Fresh k p kind := by
  rw [headerStore]
  let k := applyStores m p (headerStores c p)
  have kept := FileStores.frame st.header (headerStores c p) (storesFit c p)
  have read (off len : Nat) (want : BitVec (8*len)) (pos : 0<len) (fit : off+len≤232)
      (hit : FileStores.lookup off len (field m p off (8*len)) (headerStores c p)=some want) :
      field k p off (8*len)=want := FileStores.read st.header pos fit _ (storesFit c p) hit
  have same (off len : Nat) (pos : 0<len) (lo : 4≤off) (fit : off+len≤232)
      (skip : FileStores.lookup off len (0 : BitVec (8*len)) (headerStores c p)=some 0) :
      field k p off (8*len)=0 := read off len 0 pos fit (by rw [pre.zero off len pos lo fit]; exact skip)
  have flags : field k p 0 32=8 := read 0 4 8 (by decide) (by decide) (by change some (field m p 0 32)=some 8; rw [pre.flags])
  have desc : field k p 120 32=fd c := read 120 4 _ (by decide) (by decide) (congrArg some (extractLsb'_zero_self (fd c)))
  have buf : field k p 88 64=p+240 := read 88 8 _ (by decide) (by decide) (congrArg some (extractLsb'_zero_self (p+240)))
  have read_ : field k p 64 64=0x40ef2c := read 64 8 _ (by decide) (by decide) rfl
  have write_ : field k p 72 64=0x40efff := read 72 8 _ (by decide) (by decide) rfl
  have clos : field k p 24 64=0x40ef09 := read 24 8 _ (by decide) (by decide) rfl
  have seek : field k p 80 64=0x40eff7 := read 80 8 _ (by decide) (by decide) rfl
  have cap : field k p 96 64=1024 := read 96 8 _ (by decide) (by decide) rfl
  have lock : field k p 140 32= -1 := read 140 4 _ (by decide) (by decide) rfl
  have unused := same 168 8 (by decide) (by decide) (by decide) rfl
  have pos := same 8 8 (by decide) (by decide) (by decide) rfl
  have last := same 16 8 (by decide) (by decide) (by decide) rfl
  have base := same 56 8 (by decide) (by decide) (by decide) rfl
  have wpos := same 40 8 (by decide) (by decide) (by decide) rfl
  have wend := same 32 8 (by decide) (by decide) (by decide) rfl
  refine ⟨?_,flags,same 136 4 (by decide) (by decide) (by decide) rfl,pos,last,base,wpos,wend,
    same 104 8 (by decide) (by decide) (by decide) rfl,same 112 8 (by decide) (by decide) (by decide) rfl,
    read 144 4 _ (by decide) (by decide) rfl⟩
  rcases file with rfl|rfl
  all_goals exact ⟨st.nonnull,kept.readable st.header.read,kept.writable st.header.write,desc.trans descriptor,unused,lock,(fun err => nomatch err),
    by rw [flags]; decide,⟨clos,seek,read_,write_⟩,buf,cap,st.bufferRead.1,kept.readable st.bufferRead,
    kept.writable st.bufferWrite,.inl ⟨pos,last⟩,.inl ⟨base,wpos,wend⟩,fun _ _ => wpos.trans base.symm,fun _ => pos.trans last.symm⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
