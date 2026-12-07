import ProvableZdr.Llama2c.Musl.Stdio.FdopenRoom

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem flagFrame {m p} (f : FileAccess m p) : KeptBytes m (memStore m p (8 : BitVec 32)) [(p,232)] := by
  simpa using f.storeField (KeptBytes.refl _ _) 0 32 (8 : BitVec 32) (by decide) (by decide)

theorem afterFlags {m p} (f : FileAccess m p)
    (zero : ∀ off len, 0<len → off+len≤232 → field m p off (8*len)=0) : Initial (memStore m p (8 : BitVec 32)) p := by
  have wr : Writable code m p 4 := f.write.sub (Nat.le_refl _) (by omega)
  refine ⟨by simpa [field] using memLoad_memStore_kernel code m p (by decide) (by decide) (8 : BitVec 32) wr,?_⟩
  intro off len pos lo hi
  have apart := f.apartAt off len 0 4 hi (by decide) pos (by decide) (Or.inr (by omega))
  have eq := memLoad_memStore_apart_kernel m (a:=p+BitVec.ofNat 64 off) (b:=p) (n:=8*len) (8 : BitVec 32)
    (by simpa using (f.readAt off len hi pos).1) (by simpa using apart)
  exact eq.trans (zero off len pos hi)

theorem bufferFrame (c : Call) {m p} (f : FileAccess m p) : KeptBytes m (buffered c m p) [(p,232)] := by
  let xs := (headerStores c p).drop 4
  have fit : FileStores.Fits xs := fun x hx => storesFit c p x (List.mem_of_mem_drop hx)
  exact FileStores.frame f xs fit

/-- From the cleared FILE to the list insertion call site. Both strchr results,
all flag branches and the stores are discharged from the initial live resources. -/
theorem initializeFile {c m p v kind} (g : HeaderRoom c p ⟨v,m⟩) (r : Live c p v)
    (zero : ∀ i<232, memLoad m (p+BitVec.ofNat 64 i) 8=0)
    (isFile : kind=FileKind.checkpoint ∨ kind=.tokenizer) (desc : fd c=BitVec.ofNat 32 kind.fd) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image 173 (block 5 Fn.__fdopen.b5 v m s) (block 20 Fn.__fdopen.b20 w k s) ∧
      Live c p w ∧ HeaderRoom c p ⟨w,k⟩ ∧ Fresh k p kind ∧ ∃ xs, KeptBytes m k xs ∧ ∀ x∈xs, Allowed ⟨v,m⟩ p x := by
  let b : Call := ⟨v,m⟩
  let a := Search.plus.spills p
  let m1 := save b a m
  obtain ⟨u,plus,ax,reg,bx⟩ := findFlag g.layout r.toRegisters r.bx .plus s
  have same1 : word u 4=b.rsp := reg.sp.trans r.sp.symm
  have g1 := g.saved a u same1
  let m2 := memStore m1 p (8 : BitVec 32)
  have write : Writable code m1 p 4 := g1.file.header.write.sub (Nat.le_refl _) (by omega)
  obtain ⟨t,flags,r2⟩ := setFlags ⟨reg,bx⟩ ax g1.layout.literals write s
  have f2 := flagFrame g1.file.header
  have sp2 : word t 4=word u 4 := r2.sp.trans reg.sp.symm
  have g2 : HeaderRoom c p ⟨t,m2⟩ := g1.stored f2 sp2
  have i2 : Initial m2 p := afterFlags g1.file.header (fun off len pos hi =>
    (g.savedField a off len pos hi).trans (zeroField zero off len hi))
  let b2 : Call := ⟨t,m2⟩
  let e := Search.cloexec.spills p
  let m3 := save b2 e m2
  obtain ⟨q,clo,ax3,r3,bx3⟩ := findFlag g2.layout r2.toRegisters r2.bx .cloexec s
  have same3 : word q 4=b2.rsp := r3.sp.trans r2.sp.symm
  have g3 := g2.saved e q same3
  have i3 : Initial m3 p := ⟨(g2.savedField e 0 4 (by decide) (by decide)).trans i2.flags,
    fun off len pos lo hi => (g2.savedField e off len pos hi).trans (i2.zero off len pos lo hi)⟩
  have rd : Readable m3 p 4 := g3.file.header.read.sub (Nat.le_refl _) (by omega)
  obtain ⟨j,read,r4,x4⟩ := readFlags ⟨r3,bx3⟩ ax3 g3.layout.literals rd (by simpa [field] using i3.flags) s
  obtain ⟨z,buf,r5⟩ := setBuffer r4 x4 g3.file.header s
  have kbuf := bufferFrame c g3.file.header
  have g5 : HeaderRoom c p ⟨z,buffered c m3 p⟩ := g3.stored kbuf (r5.sp.trans r3.sp.symm)
  obtain ⟨w,set,r6⟩ := setCallbacks r5 g5.file.header g5.threadRead g5.single g5.reader g5.value s
  have endMem := FileStores.frame g3.file.header (headerStores c p) (storesFit c p)
  rw [←headerStore] at endMem
  have endRoom := g3.stored (d:=⟨w,_⟩) endMem (r6.sp.trans r3.sp.symm)
  have fresh := represented g3.file i3 isFile desc
  refine ⟨w,_,plus.trans (flags.trans (clo.trans (read.trans (buf.trans set)))),r6,endRoom,fresh,
    _,(save_kept b a m).trans (f2.trans ((save_kept b2 e m2).trans endMem)),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with one|later
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp one; exact .inr ⟨y.1,rfl⟩
  rcases List.mem_append.mp later with file|later
  · exact .inl (List.mem_singleton.mp file)
  rcases List.mem_append.mp later with two|file
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp two
    exact .inr ⟨y.1,by change (slot b2 y.1,8)=(slot b y.1,8); unfold slot; rw [show b2.rsp=b.rsp from sp2.trans same1]⟩
  · exact .inl (List.mem_singleton.mp file)

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
