import ProvableZdr.Llama2c.RunState.Sites
import ProvableZdr.Llama2c.RunState.HeapFrame
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.RunState.Field
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls

def spillWrites (f : Field) (v : Regs) : List Range :=
  let obj := word v 3
  let sp := word v 4
  match f with
  | .x => [(sp,4),(sp+12,4)]
  | .xb => [(obj,8),(sp+56,8)]
  | .xb2 => [(obj+8,8),(sp+48,8)]
  | .hb => [(obj+16,8),(sp+40,8)]
  | .hb2 => [(obj+24,8),(sp+32,8)]
  | .xq => [(obj+32,8)]
  | .xs | .hs => []
  | .hq => [(obj+40,8),(obj+48,8)]
  | .q => [(obj+56,8),(obj+64,8)]
  | .k => [(obj+72,8),(sp+24,8)]
  | .v => [(obj+80,8),(sp+16,8)]
  | .att => [(obj+88,8)]
  | .logits => [(obj+96,8)]
  | .keyCache => [(sp,8),(obj+104,8)]
  | .valueCache => [(obj+112,8)]

theorem spillFrame (f : Field) (v : Regs) (m : KernelData) : KeptBytes m (f.spill v m) (f.spillWrites v) := by
  cases f <;> first
    | exact KeptBytes.refl m []
    | exact KeptBytes.store ..
    | exact (KeptBytes.store ..).trans (KeptBytes.store ..)

def writes (f : Field) (v : Regs) := f.spillWrites v ++ [(word v 4-8,8)]

theorem pushFrame (f : Field) (v : Regs) (m : KernelData) : KeptBytes m (f.pushed v m) (f.writes v) :=
  (spillFrame f v m).trans (KeptBytes.store ..)

def child (f : Field) (v w : Regs) (m : KernelData) : Call := ⟨w,f.pushed v m⟩

theorem childRet {f v w m} (args : Args f v w) (room : Room v m) :
    (child f v w m).ret = f.pc := by
  change memLoad (memStore (f.spill v m) (word v 4-8) f.pc) (word w 4) 64=_
  rw [args.sp]
  exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ ((spillFrame f v m).writable room.push)

/-- The 1,184 bytes below the outer entry RSP cover all sixteen calloc
    frames. Local and RunState stores occur before the nested call. -/
theorem callocPre {f v w m} (args : Args f v w) (room : Room v m)
    {E H tp keep rsp below above} (heap : HeapHere E H tp keep m rsp below above)
    (inside : ∀ r ∈ f.writes v, Within r (windowRange rsp below above))
    (live : ∃ p n, (p,n)∈H.allocs)
    (sp : word v 4 = rsp-120) (deep : 1184 ≤ below) (top : 8 ≤ above)
    (eqCode : E.code = Img.code) (fs : word v 53 = tp) (df : v[22].get 1=0)
    (aligned : rsp.toNat % 16=8) (errno : Outside rsp below above (errnoAddr tp) 4)
    /- R35 room/auxv at run-state field calloc. -/
    (callocRoom : DataRoom (f.pushed v m) H (Budget.need f.bytes))
    (keepScratch : ∀ r ∈ keep, NumDisjoint r (rsp-1184,callocScratch)) :
    (callocSpec replyRule).pre ⟨child f v w m,E,H,tp,keep⟩ w (f.pushed v m) := by
  obtain ⟨p,n,owned⟩ := live
  have afterHeap := heap.keptSafe (initOfAlloc heap.inv owned) (pushFrame f v m)
    (fun r hr => safeWithin heap (inside r hr))
  have childSP : (child f v w m).rsp = rsp-128 := by
    change word w 4=_; rw [args.sp,sp]; bv_omega
  have eqNat := heap.window.at_ (k:=128) (by omega)
  change (rsp-128).toNat=rsp.toNat-128 at eqNat
  have alignedChild : (child f v w m).rsp.toNat % 16=8 := by
    rw [childSP,eqNat]; have low := heap.window.low; omega
  have ret : (child f v w m).Returnable := by
    constructor
    · change Readable (f.pushed v m) _ 8
      rw [childSP]
      exact afterHeap.window.readAt (k:=128) (by omega) (by omega)
    · rw [childRet args room]; cases f <;> decide
  have count : (word w 7).toNat = f.elements := by rw [args.count]; cases f <;> decide
  have width : (word w 6).toNat = f.width := by rw [args.size]; cases f <;> decide
  have paid : DataRoom (f.pushed v m) H (Budget.need ((word w 7).toNat * (word w 6).toNat)) := by
    rw [count,width]; exact callocRoom
  exact ⟨afterHeap.pre (k:=128) eqCode rfl childSP deep top ret
    ((congrArg Prod.fst args.controls).trans fs) (args.direction ▸ df)
    alignedChild errno (fun _ eq _ => Option.some.inj eq ▸ paid) keepScratch, heapReplyRule _⟩

end ProvableZdr.Llama2c.RunState.Field

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs Mallocng

/-- Reading A's post for one site gives its precise effect on the allocation list. -/
theorem callocResult {rule : KernelState × Decision → Prop} {c : HeapCall} {o rs} {f : Field}
    (post : (callocSpec rule).post c o rs)
    (nmemb : (word c.call.args 7).toNat = f.elements) (size : (word c.call.args 6).toNat = f.width) :
    HeapTrace c.call.mem.current rule rs ∧ ∃ H', HeapPost c o H' callocScratch (some ((word c.call.args 7).toNat * (word c.call.args 6).toNat)) ∧
      BytesKept c.call.mem o.store c.H.allocs ∧
      H'.allocs = (if word o.values 0 = 0 then c.H.allocs else (word o.values 0, f.bytes)::c.H.allocs) ∧
      (word o.values 0 ≠ 0 → Readable o.store (word o.values 0) f.bytes ∧ Writable c.E.code o.store (word o.values 0) f.bytes) := by
  obtain ⟨trace,H',heap,kept,outcome⟩ := post
  refine ⟨trace,H',heap,kept,?_⟩
  rcases outcome with ⟨z,live⟩ | ⟨_,nz,live,rd,wr⟩
  · exact ⟨by simpa only [ite_eq_left z] using live, fun h => (h z).elim⟩
  · rw [nmemb,size] at live rd wr
    exact ⟨by simpa only [ite_eq_right nz,Field.bytes] using live, fun _ => ⟨rd,wr⟩⟩

end ProvableZdr.Llama2c.RunState
