import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM StackWords

/-- The original bytes in a caller or FILE vector, before the callback saves its frame. -/
def chunk (m : KernelData) (v : Iovec) : List UInt8 :=
  List.ofFn fun i : Fin v.length => (⟨memLoad m (BitVec.ofNat 64 v.address+BitVec.ofNat 64 i.val) 8⟩ : UInt8)

def outputBytes (c : Call) := (entries c).flatMap (chunk c.mem)

structure Source (c : Call) (sp : AddressSpace) : Prop where
  selected : c.mem.currentSpace?=some sp
  allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space c.mem) address=some (bp,offset) → bp<c.mem.backing.nextPage
  low : (iovAddr c).toNat+16*(entries c).length≤AddressSpace.userAddressLimit
  user : ∀ v∈entries c, v.address+v.length≤AddressSpace.userAddressLimit
  read : ∀ v∈entries c, Readable c.mem (BitVec.ofNat 64 v.address) v.length
  separate : ∀ v∈entries c, ∀ r∈ranges c (spills c), Apart c.mem (BitVec.ofNat 64 v.address) v.length r.1 r.2
  small : byteCount c≤maxRwCount

private theorem readChunk {c sp} {k : KernelData} (h : Source c sp) (v : Iovec) (hv : v∈entries c)
    (hs : k.currentSpace?=(prepared c).currentSpace?) (hb : k.backing=(prepared c).backing) :
    (sp.readPrefix k.backing .read v.address v.length).bytes=chunk c.mem v := by
  have f := frame c
  have start : (prepared c).currentSpace?=c.mem.currentSpace? := by obtain ⟨b,eq⟩ := f.eq; rw [eq]; rfl
  have selected := hs.trans (start.trans h.selected)
  have view : LinuxUserProofs.Memory.space c.mem=sp := congrArg (·.getD {}) h.selected
  have size : (chunk c.mem v).length=v.length := List.length_ofFn
  have range := h.user v hv
  have lim : AddressSpace.userAddressLimit<2^64 := by decide
  let a := BitVec.ofNat 64 v.address
  have addr : a.toNat=v.address := Nat.mod_eq_of_lt (by omega)
  have rd : Readable c.mem a v.length := h.read v hv
  have copied := bufferBytes (k:=k) (a:=a) (bs:=chunk c.mem v) selected (by rw [addr,size]; exact range) (by
    intro i hi
    rw [size] at hi
    obtain ⟨m,found,perm⟩ := rd.2 i hi
    obtain ⟨bp,backed⟩ := LinuxUserProofs.Memory.backed_of_page_permissions perm
    have loc : LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space c.mem) (a.toNat+i)=some (bp,(a.toNat+i)%BackingStore.pageSize) := by
      simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,found,backed]
    have owned := h.allocated _ bp _ loc
    rw [view] at found
    exact ⟨m,found,perm,by simp [backed,BackingStore.allocated,hb,f.nextPage,owned]⟩) (by
    intro i hi
    have lt : i<v.length := size ▸ hi
    have low := rd.1
    have off := toNat_add_ofNat low lt
    have keep := f.load (n:=8) (a:=a+BitVec.ofNat 64 i) (by change _+1≤_; omega) (by
      intro r mem
      apply Apart.symm
      apply (h.separate v hv r mem).symm.sub low
      · change a.toNat ≤ (a+BitVec.ofNat 64 i).toNat
        rw [off]; omega
      · change (a+BitVec.ofNat 64 i).toNat+1 ≤ a.toNat+v.length
        rw [off]; omega)
    rw [Musl.memLoad_of_memory hs hb,keep]
    simp [chunk,a])
  simpa only [addr,size] using copied

/-- All source predicates are on the original caller memory. The kernel reads
the original byte sequence after the stack stores and the pending phase change. -/
theorem Source.pending {c fd sp} {k : KernelData} (h : Source c sp) (input : Input c fd)
    (hs : k.currentSpace?=(prepared c).currentSpace?) (hb : k.backing=(prepared c).backing) :
    Buffers c k sp (outputBytes c) := by
  have f := frame c
  have start : (prepared c).currentSpace?=c.mem.currentSpace? := by obtain ⟨b,eq⟩ := f.eq; rw [eq]; rfl
  have view : LinuxUserProofs.Memory.space k=LinuxUserProofs.Memory.space (prepared c) := congrArg (·.getD {}) hs
  have base := view.trans f.space
  have vec := asIovecs input
  have region (v : Iovec) (mem : v∈entries c) : AddressSpace.isUserRange v.address v.length=true := by
    have size := h.user v mem
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]; omega
  have holds (vs : List Iovec) (sub : ∀ v∈vs,v∈entries c) : Contents k sp vs (vs.flatMap (chunk c.mem)) := by
    induction vs with
    | nil => exact .nil
    | cons v vs ih =>
      exact .cons List.length_ofFn (readChunk h v (sub v (by simp)) hs hb) (ih (fun b mem => sub b (by simp [mem])))
  refine ⟨hs.trans (start.trans h.selected),⟨⟨vec.1.1,Accessible.of_space' view vec.1.2⟩,?_⟩,h.low,?_,?_,?_,
    fun v hv => ⟨(h.read v hv).1,Accessible.of_space' base (h.read v hv).2⟩,holds _ (fun _ mem => mem),h.small⟩
  · intro i hi
    simpa only [Musl.memLoad_of_memory hs hb] using vec.2 i hi
  · intro address bp offset found
    rw [base] at found; rw [hb,f.nextPage]; exact h.allocated _ _ _ found
  · exact region (callerVec c) (by unfold entries; split <;> simp)
  · intro ne; exact region (bufferVec c) (by simp [entries,ne])

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
