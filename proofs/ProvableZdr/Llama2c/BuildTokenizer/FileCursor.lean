import ProvableZdr.Llama2c.BuildTokenizer.FileRead
import ProvableZdr.Llama2c.Musl.Stdio.FreadContents

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio ReadRequest

/-- `logical` is the first unread byte of the tokenizer file. fd 4 has
    already fetched exactly `unread` further bytes into the FILE window. -/
structure Cursor (m : KernelData) (fp : Ptr) (id : FileId) (bytes : List UInt8) (logical unread : Nat) : Prop where
  kernel : At m id (logical+unread)
  limit : logical+unread≤bytes.length
  cap : unread≤1024
  low : (field m fp 8 64).toNat+unread≤Memory.userLimit
  range : (field m fp 16 64).toNat=(field m fp 8 64).toNat+unread
  byte : ∀ i<unread, memLoad m (field m fp 8 64+BitVec.ofNat 64 i) 8=(bytes.getD (logical+i) 0).toBitVec

theorem Cursor.opened {a tid o rs H bytes} (run : Fopen.HeapAt a tid o rs H)
    (token : a.token=true) (nonnull : word o.values 0≠0) {old : FileTable} (table : a.caller.mem.currentFileTable?=some old) :
    Cursor o.store (word o.values 0) a.tokenizer bytes 0 0 := by
  have off := afterOpen run token nonnull table
  cases run with
  | denied _ _ null => exact (nonnull null).elim
  | failed _ _ _ _ _ _ _ null => exact (nonnull null).elim
  | opened _ _ _ _ end_ nz same store =>
    have f := (end_.opened nz).1
    rw [store] at off
    rw [same,store]
    exact ⟨off,Nat.zero_le _,by decide,by rw [f.rpos]; decide,by rw [f.rpos,f.rend]; rfl,by omega⟩

theorem Cursor.buffered {c k id bytes pos left}
    (h : Cursor c.mem (Fread.fp c) id bytes pos left) (copy : Fread.Buffered c k)
    (away : ∀ w∈Fread.regions c Fread.bufferWrites, Apart c.mem (Fread.first c) left w.1 w.2) :
    let taken := (Fread.takeCount c).toNat
    taken=min left (Fread.size c).toNat ∧
    Cursor k (Fread.fp c) id bytes (pos+taken) (left-taken) ∧
    ∀ i<taken, memLoad k (Fread.dst c+BitVec.ofNat 64 i) 8=(bytes.getD (pos+i) 0).toBitVec := by
  let take := (Fread.takeCount c).toNat
  have span : (Fread.last c).toNat=(Fread.first c).toNat+left := h.range
  have cnt : take=min left (Fread.size c).toNat := by
    unfold take Fread.takeCount; rw [Fread.clipped_length,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),span]
    simp
  have size : take≤left := cnt ▸ Nat.min_le_left ..
  have end_ : pos+take+(left-take)=pos+left := by omega
  have low : (Fread.first c).toNat+left≤Memory.userLimit := h.low
  have firstNat : (Fread.first c+Fread.takeCount c).toNat=(Fread.first c).toNat+take :=
    BitVec.toNat_add_of_lt (by change (Fread.first c).toNat+take<2^64; change _≤0x800000000000 at low; omega)
  refine ⟨cnt,⟨end_ ▸ h.kernel.kept copy.frame,end_ ▸ h.limit,by have := h.cap; omega,?_,?_,?_⟩,?_⟩
  · rw [copy.pos,firstNat]; omega
  · rw [copy.pos,copy.end_,firstNat,span]; omega
  · intro i hi
    have idx : take+i<left := by omega
    have add : Fread.first c+Fread.takeCount c+BitVec.ofNat 64 i=Fread.first c+BitVec.ofNat 64 (take+i) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 take=Fread.takeCount c from BitVec.ofNat_toNat 64 _]
    have addr := toNat_add_ofNat low idx
    rw [copy.pos,add,show pos+take+i=pos+(take+i) by omega]
    exact (copy.frame.load (n:=8) (by rw [addr]; omega) (fun w hw =>
      ((away w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm)).trans (h.byte _ idx)
  · intro i hi
    have eq := congrArg UInt8.toBitVec (copy.bytes i hi)
    simpa [memLoad] using eq.trans (show (memByte c.mem (Fread.first c+BitVec.ofNat 64 i)).toBitVec=_ from
      (by simpa [memLoad] using h.byte i (by omega)))

/-- The callback finishes with either an empty read window or the
    unconsumed suffix of this very reply. The offset includes the whole fetch. -/
theorem Transfer.cursor {a o id pos n bytes} (t : Transfer a o id pos n bytes)
    (ready : ReadFile.Ready a)
    (empty : field a.caller.mem (word a.caller.args 7) 8 64=field a.caller.mem (word a.caller.args 7) 16 64)
    (low : (field a.caller.mem (word a.caller.args 7) 8 64).toNat≤Memory.userLimit) :
    let got := (word o.values 0).toNat
    Cursor o.store (word a.caller.args 7) id bytes (pos+got) (n-got) := by
  let got := (word o.values 0).toNat
  have d : got=min n (word a.caller.args 2).toNat := t.delivered
  have le : got≤n := d ▸ Nat.min_le_left ..
  have sum : pos+got+(n-got)=pos+n := by omega
  have count : directLength a.caller+1=(word a.caller.args 2).toNat := by
    have h := ready.input.positive; change word a.caller.args 2≠0 at h; unfold directLength; bv_omega
  by_cases short : n≤directLength a.caller
  · have z : n-got=0 := by omega
    have eq := t.directOnly short
    refine ⟨sum ▸ t.next,sum ▸ t.available,by change n-got≤_; omega,?_,?_,?_⟩
    · change (field _ _ _ _).toNat+(n-got)≤_; rw [eq 8 (by simp),z,Nat.add_zero]; exact low
    · change _=_+(n-got); rw [eq 16 (by simp),eq 8 (by simp),z,Nat.add_zero,empty]
    · change ∀ i<n-got, _; omega
  · have l := t.buffer (by omega)
    have gotEq : got=directLength a.caller+1 := by omega
    let length := n-directLength a.caller
    have len : length≤1024 := by have lim := t.requested; change n≤directLength a.caller+1024 at lim; dsimp [length]; omega
    have bound := a.source.right.writable.1
    have bufferLow : a.buf.toNat+1024≤0x800000000000 := bound
    have bx : (a.buf+1).toNat=a.buf.toNat+1 := toNat_add_ofNat bound (by decide : 1<1024)
    have en : (a.buf+BitVec.ofNat 64 length).toNat=a.buf.toNat+length := by
      rw [BitVec.toNat_add_of_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    have first : field o.store (word a.caller.args 7) 8 64=a.buf+1 := l.first
    have last : field o.store (word a.caller.args 7) 16 64=a.buf+BitVec.ofNat 64 length := l.last
    have gap : n-got+1=length := by dsimp [length]; omega
    refine ⟨sum ▸ t.next,sum ▸ t.available,by change n-got≤_; omega,?_,?_,?_⟩
    · change (field _ _ _ 64).toNat+(n-got)≤0x800000000000; rw [first,bx]; omega
    · change (field _ _ _ 64).toNat=(field _ _ _ 64).toNat+(n-got); rw [first,last,bx,en]; omega
    · intro i hi
      change i<n-got at hi
      have byte := l.bytes (1+i) (by omega) (by change 1+i<length; omega)
      have idx : pos+(directLength a.caller+(1+i))=pos+got+i := by omega
      change memLoad _ (field _ _ 8 64+_) 8=_
      rw [first,BitVec.add_assoc,←show BitVec.ofNat 64 (1+i)=1+BitVec.ofNat 64 i from BitVec.ofNat_add ..]
      simpa only [idx] using byte

end ProvableZdr.Llama2c.BuildTokenizer.File
