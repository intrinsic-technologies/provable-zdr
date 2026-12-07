import ProvableZdr.Llama2c.Musl.Stdio.ReadFileBytePost
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

def prefixBytes (c : Call) : List (BitVec 8) :=
  List.ofFn fun i : Fin (takeCount c).toNat => (memByte c.mem (first c+BitVec.ofNat 64 i.val)).toBitVec

def refillBytes (a : ReadFile.Activation) (k : KernelState) (n : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin n => (FileContents.byte a.pages k.external.backing (a.source.file.file.openFile.offset+i.val)).toBitVec

/-- A byte string obtained by concatenating the original unread FILE prefix
and the actual inode slices selected by each positive syscall reply, in order. -/
inductive Delivered (c : Call) : Ptr → KernelData → Log → List (BitVec 8) → Prop
  | start {m} (initial : Buffered c m) : Delivered c (takeCount c) m [] (prefixBytes c)
  | next {n m prior bs a o before answers} (past : Delivered c n m prior bs)
      (step : RefillStep c n m a o [(before,.reply answers)]) (positive : word o.values 0≠0) :
      Delivered c (n+word o.values 0) o.store (prior++[(before,.reply answers)])
        (bs++refillBytes a before (word o.values 0).toNat)

/-- No later refill can overwrite the bytes already returned to fread's
destination. The physical write sets include the kernel iovecs and errno. -/
structure DestRoom (c : Call) : Prop where
  limit : (dst c).toNat+(size c).toNat≤Memory.userLimit
  mode : ∀ {n m log}, History c n m log → ∀ w ∈ modePhysical c, Apart m (dst c) n.toNat w.1 w.2
  callback : ∀ {n m log}, History c n m log → ∀ {o}, ModeResult c m o →
    ∀ {v}, Loop c v n → ∀ {a : ReadFile.Activation}, DataChild c n v o.store a.caller → ReadFile.Ready a →
      ∀ w ∈ ReadFile.footprint a.caller a.buf, Apart a.caller.mem (dst c) n.toNat w.1 w.2

theorem prefixLoad {c n} {m k : KernelData} (limit : (dst c).toNat+(size c).toNat≤Memory.userLimit) (upper : n≤(size c).toNat)
    {ws : List Range} (apart : ∀ w ∈ ws, Apart m (dst c) n w.1 w.2)
    (load : ∀ x width, x.toNat+width/8≤Memory.userLimit → (∀ w ∈ ws, Apart m x (width/8) w.1 w.2) → memLoad k x width=memLoad m x width)
    {i : Nat} (hi : i<n) : memLoad k (dst c+BitVec.ofNat 64 i) 8=memLoad m (dst c+BitVec.ofNat 64 i) 8 := by
  have low : (dst c).toNat+n≤Memory.userLimit := by omega
  have addr := toNat_add_ofNat low hi
  apply load _ _ (by rw [addr]; omega)
  intro w hw
  exact ((apart w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm

theorem modeByte {c n m log o i} (g : DestRoom c) (past : History c n m log) (upper : n.toNat≤(size c).toNat)
    (mode : ModeResult c m o) (hi : i<n.toNat) :
    memLoad o.store (dst c+BitVec.ofNat 64 i) 8=memLoad m (dst c+BitVec.ofNat 64 i) 8 :=
  prefixLoad g.limit upper (g.mode past) (fun _ _ => mode.exactFrame.load) hi

theorem RefillStep.earlier {c n m prior a o log i} (step : RefillStep c n m a o log)
    (past : History c n m prior) (g : DestRoom c) (upper : n.toNat≤(size c).toNat) (hi : i<n.toNat) :
    memLoad o.store (dst c+BitVec.ofNat 64 i) 8=memLoad m (dst c+BitVec.ofNat 64 i) 8 := by
  obtain ⟨oriented,mode,v,regs,child⟩ := step.oriented
  have link : KeptBytes oriented.store a.caller.mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  apply (prefixLoad g.limit upper (g.callback past mode regs child step.ready) (step.result.memory step.ready).2 hi).trans
  apply Eq.trans _ (modeByte g past upper mode hi)
  apply prefixLoad g.limit upper (ws:=[(childSlot c,8)]) _ (fun _ _ => link.load) hi
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' mode.frame.space (g.mode past _ List.mem_cons_self)

theorem History.contents {c n m log} (past : History c n m log) (g : DestRoom c) :
    ∃ bs, Delivered c n m log bs ∧ bs.length=n.toNat ∧ n.toNat≤(size c).toNat ∧
      ∀ i (hi : i<bs.length), memLoad m (dst c+BitVec.ofNat 64 i) 8=bs[i] := by
  induction past with
  | start initial =>
    refine ⟨_,.start initial,by simp [prefixBytes],?_,?_⟩
    · unfold takeCount; rw [clipped_length]; exact Nat.min_le_right ..
    · intro i hi
      simp only [prefixBytes,List.length_ofFn] at hi
      simpa [prefixBytes,memLoad] using congrArg UInt8.toBitVec (initial.bytes i hi)
  | @next n m prior a o log past step positive ih =>
    obtain ⟨bs,delivered,length,upper,bytes⟩ := ih
    obtain ⟨before,answers,rfl,newBytes⟩ := step.result.bytes step.ready positive
    obtain ⟨oriented,mode,v,regs,child⟩ := step.oriented
    rcases step.result.count step.ready with zero|⟨_,_,_,_,_,_,bound⟩
    · exact False.elim (positive zero)
    rw [child.count,BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at bound
    have limit := (size c).isLt
    have next : (n+word o.values 0).toNat=n.toNat+(word o.values 0).toNat := by bv_omega
    refine ⟨_,.next delivered step positive,by simp [refillBytes,length,next],by omega,?_⟩
    intro i hi
    by_cases old : i<bs.length
    · rw [List.getElem_append_left old]; exact (step.earlier past g upper (length ▸ old)).trans (bytes i old)
    · rw [List.getElem_append_right (by omega)]
      simp only [List.length_append,refillBytes,List.length_ofFn] at hi
      simp only [refillBytes,List.getElem_ofFn]
      have idx : i-bs.length < (word o.values 0).toNat := by omega
      have address : word a.caller.args 6+BitVec.ofNat 64 (i-bs.length)=dst c+BitVec.ofNat 64 i := by
        rw [child.dest,length]
        have eq : n.toNat+(i-n.toNat)=i := by omega
        have cast := congrArg (BitVec.ofNat 64) eq
        rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at cast
        rw [BitVec.add_assoc,cast]
      have byte := newBytes _ idx
      rwa [address] at byte

end ProvableZdr.Llama2c.Musl.Stdio.Fread
