import ProvableZdr.Gate.Contracts.CallSetup.PointPlacement
import ProvableZdr.Gate.Contracts.CallSetup.KeySlices
import ProvableZdr.Gate.Contracts.CallSetup.SealFrame
import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto X86 Prelude P256.Spec.Program.Routines
set_option maxRecDepth 8192

def PointSite.prefix : PointSite → P256Site
  | .firstPublic => .firstPublic | .secondPublic => .secondPublic | .decode => .decode | .agreement => .agreement

structure PointDescriptors (k : PointSite) (s : KernelState) : Prop where
  direction : s.RFLAGS.DF = 0
  heap : Control.frameWord s 0x4479d0 0
  words : ∀ i : Fin k.inputs.length, Control.frameWord s (k.ptr+8*i.val) k.inputs[i].start ∧
    Control.frameWord s (k.lens+8*i.val) k.inputs[i].size

/-- The register suffix is recovered in the same shape as the P-256 history
lemma. The descriptors are the earlier stores sent through this suffix. -/
def PointPrefix (k : PointSite) (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre first post, h = pre ++ first :: post ∧ Control.selected first.before ∧ first.before.RIP = k.prefix.start ∧
    s.RIP = k.prefix.callPC ∧ (∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ k.prefix.callPC)

structure PointEntryRegisters (k : PointSite) (s : KernelState) : Prop where
  ptr : reg s .rdi = k.ptr
  len : reg s .rdx = k.lens
  count : reg s .rsi = k.inputs.length
  output : reg s .rcx = 0x447bb0
  capacity : reg s .r8 = 73
  arena : reg s .r9 = 0x301000

theorem PointPrefix.registers {k h e w ret} (history : PointPrefix k h e.before) (inv : Invariant installed h e.before w)
    (call : CryptoCall .p256 e ret) : PointEntryRegisters k e.after := by
  obtain ⟨pre,first,tail,rfl,selected,start,finish,firstCall⟩ := history
  obtain ⟨di,si,dx,cx,cap,arena,_⟩ := p256_prefix inv k.prefix selected start finish firstCall
  have push := call_push inv.endpoint.refined.machine call
  refine ⟨(push.registers .rdi (by decide)).trans ((congrArg BitVec.toNat di).trans ?_),
    (push.registers .rdx (by decide)).trans ((congrArg BitVec.toNat dx).trans ?_),
    (push.registers .rsi (by decide)).trans ((congrArg BitVec.toNat si).trans ?_),
    (push.registers .rcx (by decide)).trans (congrArg BitVec.toNat cx),
    (push.registers .r8 (by decide)).trans (congrArg BitVec.toNat cap),
    (push.registers .r9 (by decide)).trans (congrArg BitVec.toNat arena)⟩
  all_goals cases k <;> rfl

theorem PointDescriptors.after {k h e ret} (src : PointDescriptors k e.before)
    (m : Control.MachineControl h e.before) (call : CryptoCall .p256 e ret) (pc : e.before.RIP.toNat = k.pc) :
    wordAt e.after (reg e.after .rsp+8) 0 ∧ ∀ i : Fin k.inputs.length,
      wordAt e.after (k.ptr+8*i.val) k.inputs[i].start ∧ wordAt e.after (k.lens+8*i.val) k.inputs[i].size := by
  have normal : e.before.RIP ≠ 0x40659f := by intro bad; rw [bad] at pc; cases k <;> contradiction
  have sp : reg e.before .rsp = 0x4479d0 := by rw [(call_stack m call).1,ite_eq_right normal]
  have afterSP : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
  refine ⟨by rw [afterSP,sp]; exact call_word m call (by rw [sp]; decide) (by decide) src.heap,?_⟩
  intro i
  obtain ⟨a,b⟩ := src.words i
  have small : i.val < 2 := Nat.lt_of_lt_of_le i.isLt (by cases k <;> decide)
  refine ⟨call_word m call ?_ ?_ a,call_word m call ?_ ?_ b⟩
  all_goals try rw [sp]
  all_goals cases k <;> simp only [PointSite.ptr,PointSite.lens] <;> omega

theorem PointSite.tables {e r} {v : EntryView e.after r} (k : PointSite) (env : KeyEntry (e := e) (im := .p256) v)
    (regs : PointEntryRegisters k e.after) (data : List ByteArray) (num : data.length = k.inputs.length)
    (seen : slicesAt e.after (reg e.after .rdi) (reg e.after .rdx) data)
    (words : ∀ i : Fin k.inputs.length, wordAt e.after (k.ptr+8*i.val) k.inputs[i].start ∧
      wordAt e.after (k.lens+8*i.val) k.inputs[i].size) :
    ∃ ss, inputBytes ss = data.toArray ∧ ValidInputs r ss ∧ readRegions r ss = k.reads := by
  have geom : ∀ c ∈ k.inputs, 0x4479d0 ≤ c.start ∧ c.start+c.size ≤ 0x554728 := by cases k <;> decide +kernel
  have tableBounds : 0x4479d0 ≤ k.ptr ∧ k.ptr+8*k.inputs.length ≤ 0x447bb0 ∧
      0x4479d0 ≤ k.lens ∧ k.lens+8*k.inputs.length ≤ 0x447bb0 := by cases k <;> decide
  let cell (i : Fin data.length) := k.inputs[i.val]'(num ▸ i.isLt)
  have bounds (i : Fin data.length) : 0x4479d0 ≤ (cell i).start ∧ (cell i).start+(cell i).size ≤ 0x554728 :=
    geom _ (List.getElem_mem _)
  have args (i : Fin data.length) : data[i].size = (cell i).size ∧ bytesAt e.after (cell i).start data[i] := by
    have g := bounds i
    have ⟨p,l⟩ := words ⟨i.val,num ▸ i.isLt⟩
    apply hkdf_descriptor v p l (by change (cell i).start < 2^64; omega) (by change (cell i).size < 2^64; omega)
    rw [← regs.ptr,← regs.len]
    exact seen _ _ (by simp)
  let ss : Array P256.Spec.Program.Routines.Input := Array.ofFn fun i : Fin data.length =>
    ⟨BitVec.ofNat 64 (cell i).start,data[i]⟩
  have size : ss.size = data.length := Array.size_ofFn
  have idata (i : Fin data.length) : ss[i.val]'(size.symm ▸ i.isLt) = ⟨BitVec.ofNat 64 (cell i).start,data[i]⟩ := by
    simp [ss]
  have sub (i : Fin data.length) : (ss[i.val]'(size.symm ▸ i.isLt)).region = cell i := by
    rw [idata]; obtain ⟨lo,hi⟩ := bounds i
    simp only [P256.Spec.Program.Routines.Input.region,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (cell i).start < 2^64 by omega),(args i).1]
  have pt : pointerTable r ss.size = ⟨k.ptr,8*k.inputs.length⟩ := by
    simp only [pointerTable,registerRegion,size,num,(congrArg BitVec.toNat (v.registers .rdi)).trans regs.ptr]
  have lt : lengthTable r ss.size = ⟨k.lens,8*k.inputs.length⟩ := by
    simp only [lengthTable,registerRegion,size,num,(congrArg BitVec.toNat (v.registers .rdx)).trans regs.len]
  refine ⟨ss,?_,⟨?_,?_,?_⟩,?_⟩
  · apply Array.ext <;> simp [ss,inputBytes]
  · rw [pt]; exact ⟨by change k.ptr ≠ 0; omega,by change k.ptr+8*k.inputs.length < 2^32; omega⟩
  · rw [lt]; exact ⟨by change k.lens ≠ 0; omega,by change k.lens+8*k.inputs.length < 2^32; omega⟩
  · intro j
    let i : Fin data.length := ⟨j.val,size ▸ j.isLt⟩
    have geom' := bounds i
    have lim : i.val < k.inputs.length := num ▸ i.isLt
    obtain ⟨p,l⟩ := words ⟨i.val,lim⟩
    unfold ValidInput
    simp only [pt,lt,Fin.getElem_fin]
    change (tableEntry _ i.val).Word64At _ _ ∧ (tableEntry _ i.val).Word64At _ _ ∧ _ ∧ _ ∧ _
    rw [sub i,idata i]
    refine ⟨v.word p (env.bss (k.ptr+8*i.val) 8 (by omega) (by omega)),?_,?_,by change (cell i).start+(cell i).size < 2^32; omega,?_⟩
    · rw [(args i).1]; exact v.word l (env.bss (k.lens+8*i.val) 8 (by omega) (by omega))
    · intro z; have := congrArg BitVec.toNat z
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (cell i).start < 2^64 by omega)] at this
      change (cell i).start = 0 at this; omega
    · have raw := hkdf_input env.footprint (args i).2 (by rw [(args i).1]; omega)
      simpa only [(args i).1] using raw.2
  · simp only [readRegions,pt,lt,reads,List.cons.injEq,true_and]
    apply List.ext_getElem
    · simp [size,num]
    · intro j hj _
      let i : Fin data.length := ⟨j,by simpa [size] using hj⟩
      simpa [i,cell] using sub i

end ProvableZdr.Gate.Proof.CallSetup
