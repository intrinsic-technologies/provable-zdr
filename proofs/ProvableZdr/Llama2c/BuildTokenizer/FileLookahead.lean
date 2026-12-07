import ProvableZdr.Llama2c.Musl.Stdio.ReadFileBytePost
import ProvableZdr.Llama2c.Musl.Stdio.FreadHistory

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio ReadRequest

/-- The callback fetched past its direct iovec. Its first buffered byte
    finished the user request and the remaining bytes stay inside FILE.buf. -/
structure Lookahead (a : ReadFile.Activation) (o : Fread.Out) (n : Nat) (source : Nat → BitVec 8) : Prop where
  first : memLoad o.store (word a.caller.args 7+8) 64=a.buf+1
  last : memLoad o.store (word a.caller.args 7+16) 64=a.buf+BitVec.ofNat 64 (n-directLength a.caller)
  bytes : ∀ i, 1≤i → i<n-directLength a.caller →
    memLoad o.store (a.buf+BitVec.ofNat 64 i) 8=source (directLength a.caller+i)

theorem lookahead {a : ReadFile.Activation} {n v m o} (ready : ReadFile.Ready a)
    (ret : ReadFile.Returned a.caller a.buf (BitVec.ofNat 64 n) v m o)
    (view : Memory.space m=Memory.space a.caller.mem) (bound : n≤requested a.caller)
    (long : directLength a.caller<n) (source : Nat → BitVec 8)
    (initial : ∀ i<n-directLength a.caller, memLoad m (a.buf+BitVec.ofNat 64 i) 8=source (directLength a.caller+i))
    (apart : Apart a.caller.mem a.buf 1024 (ReadReply.lastByte a.caller) 1) : Lookahead a o n source := by
  obtain ⟨ax,sp,_,act⟩ := ret
  have cap := a.source.small
  have maxSmall : maxRwCount < 2^63 := by decide
  have val : (BitVec.ofNat 64 n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have pos : 0<(BitVec.ofNat 64 n).toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega),val]; omega
  rw [ite_eq_left pos] at act
  unfold ReadFile.Positive at act
  rw [ite_eq_right (by rw [ax,val]; omega)] at act
  have endEq : word v 0-(word a.caller.args 2-1)+a.buf=a.buf+BitVec.ofNat 64 (n-directLength a.caller) := by
    have add : n-directLength a.caller+directLength a.caller=n := by omega
    have rawEq := congrArg (BitVec.ofNat 64) add
    rw [BitVec.ofNat_add] at rawEq
    rw [ax,←rawEq]
    have eq : BitVec.ofNat 64 (directLength a.caller)=word a.caller.args 2-1 := BitVec.ofNat_toNat 64 _
    rw [eq,BitVec.add_sub_cancel]; exact BitVec.add_comm ..
  refine ⟨act.2.2.1,act.2.2.2.1.trans endEq,?_⟩
  intro i _ hi
  have max := a.source.right.writable.1
  have iBuf : i<1024 := by change n≤directLength a.caller+1024 at bound; omega
  have addr := toNat_add_ofNat max iBuf
  have row : (a.buf,1024) ∈ ReadFile.kernelWrites a.caller a.buf := by simp
  have shrink {p k} (h : Apart a.caller.mem a.buf 1024 p k) : Apart m (a.buf+BitVec.ofNat 64 i) 1 p k :=
    Apart.of_space' view (h.symm.sub max (by rw [addr]; omega) (by rw [addr]; omega)).symm
  rw [act.2.1]
  apply ((ReadFile.fillFrame (scalar:=ReadFile.mode a.caller) (buf:=a.buf) (ending:=_) (m:=m) sp).load (n:=8)
    (by rw [addr]; omega) ?_).trans (initial i hi)
  intro q hq
  simp only [ReadFile.fillWrites,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact shrink (ready.layout.slots 8 _ row).symm
  · exact shrink (ready.input.file.apartFrame (ready.layout.file _ row) 8 16 (by decide) (by decide))
  · exact shrink (ready.input.file.apartFrame (ready.layout.file _ row) 8 8 (by decide) (by decide))
  · exact shrink apart

/-- A positive transfer wholly inside the direct iovec leaves the two read
    cursors exactly where the caller set them before the syscall. -/
theorem shortCursors {a : ReadFile.Activation} {n v m o} (r : ReadFile.Ready a)
    (ret : ReadFile.Returned a.caller a.buf (BitVec.ofNat 64 n) v m o)
    (across : ReadFile.Across a.caller a.buf m) (bound : n≤requested a.caller)
    (positive : 0<n) (short : n≤directLength a.caller) :
    ∀ off∈[8,16], field o.store (word a.caller.args 7) off 64=field a.caller.mem (word a.caller.args 7) off 64 := by
  obtain ⟨ax,sp,_,act⟩ := ret
  have cap := a.source.small
  have maxSmall : maxRwCount < 2^63 := by decide
  have val : (BitVec.ofNat 64 n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have pos : 0<(BitVec.ofNat 64 n).toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega),val]; omega
  rw [ite_eq_left pos] at act
  unfold ReadFile.Positive at act
  rw [ite_eq_left (by rw [ax,val]; exact short)] at act
  have fr : KeptBytes m o.store [(ReadFile.linkSlot a.caller,8)] := by
    rw [act.2]; change KeptBytes m _ [(StackWords.slot a.caller (8 : ReadFile.EpilogueSlot),8)]
    rw [←ReadFile.spillSlot sp]; exact KeptBytes.store _ _ _
  intro off member
  have hi : off+8≤232 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
  apply Eq.trans _ (across.field r.layout r.input off 64 hi (by decide))
  apply fr.load (r.input.file.readAt off 8 hi (by decide)).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' across.space (r.input.file.apartFrame (r.layout.stackFile 8) off 8 hi (by decide)).symm

/-- EOF and errno update FILE flags. The errno slot and normalizer spills
    stay apart from both FILE cursor fields, including on the error return. -/
theorem zeroCursors {a : ReadFile.Activation} {raw v m o} (r : ReadFile.Ready a)
    (ret : ReadFile.Returned a.caller a.buf raw v m o) (across : ReadFile.Across a.caller a.buf m)
    (nonpos : ¬0<raw.toInt) (extra : ReadFile.ScratchApart a.caller a.buf) :
    ∀ off∈[8,16], field o.store (word a.caller.args 7) off 64=field a.caller.mem (word a.caller.args 7) off 64 := by
  obtain ⟨_,sp,fs,actions⟩ := ret
  rw [ite_eq_right nonpos] at actions
  intro off member
  have hi : off+8≤232 ∧ 4≤off := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
  apply Eq.trans _ (across.field r.layout r.input off 64 hi.1 (by decide))
  apply actions.2.2.1.load (r.input.file.readAt off 8 hi.1 (by decide)).1
  intro w hw
  apply Apart.of_space' across.space
  rcases List.mem_append.mp hw with active|flag
  · exact (r.input.file.apartFrame (extra w (r.scratch.activeSubset across sp fs w active)) off 8 hi.1 (by decide)).symm
  · obtain rfl := List.mem_singleton.mp flag
    simpa using r.input.file.apartAt off 8 0 4 hi.1 (by decide) (by decide) (by decide) (.inr hi.2)

end ProvableZdr.Llama2c.BuildTokenizer.File
