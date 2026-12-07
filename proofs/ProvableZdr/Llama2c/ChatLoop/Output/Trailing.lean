import ProvableZdr.Llama2c.ChatLoop.Output.FreeGame

namespace ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Stdio
open Alloc (sp)
set_option maxRecDepth 12000

/-- The epilogue reads these eight 64-bit words after putchar. -/
def watched (off : Nat) := off=8 ∨ off=2376 ∨ ∃ i : Fin 6, off=2328+8*i.val

private theorem watchedBound {off} (member : watched off) : off+8≤2384 := by
  rcases member with rfl|rfl|⟨i,rfl⟩ <;> omega

/-- Charge the reserved trailing LF, retain the token allocation and six
    register saves through the actual stdout path, then return via free.
    A negative putchar return still executes the epilogue. -/
theorem trailing {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {c v m tokens E H tp keep session files phase rule} (A : HeapContracts Img.image rule) (cover : HeapRuleAt (some tid) rule) (st : List (Frame KernelData))
    (stack : word v 4=sp c) (ctrl : savedControls v=savedControls c.args)
    (region : Musl.Fmt.Region m (sp c-8) 2392) (saves : Saved c m) (array : memLoad m (sp c+8) 64=tokens)
    (task : CallsTaskEntry m tid) (quiet : NoArmedTimer m) (win : InputWindow session H files phase m)
    (spent : outputUsed session m≤prefixLimit 512) (away : StackApart m files [(sp c-8,8)])
    (live : tokens=0 ∨ ∃ n, (tokens,n)∈H.allocs)
    (layout : ∀ p, Newline.Args .trailing v m p → InputWindow session H files phase p.mem →
      Newline.Layout p session files ∧ (∀ off ∈ [8,16], Newline.Protected p (stdin+off) 8) ∧
      (∀ off, watched off → Newline.Protected p (sp c+BitVec.ofNat 64 off) 8))
    (heap : ∀ p o rs a, Newline.Args .trailing v m p → Newline.Result p o rs → o.values[22]=v[22] →
      InputWindow session H files phase o.store → Tail c a o.values o.store tokens → HeapPre ⟨a,E,H,tp,keep⟩ a.args a.mem freeScratch none)
    (next : ∀ p printed io a o rs u, Newline.Args .trailing v m p → Newline.Result p printed io →
      InputWindow session H files phase printed.store → outputUsed session printed.store≤outputUsed session m+1 →
      Tail c a printed.values printed.store tokens → ReturnThread Img.image st o u → c.Returns o →
      (freeSpec rule).post ⟨a,E,H,tp,keep⟩ o rs →
      Q ((acc++callsObserved obs io)++callsObserved obs rs) u) :
    CallsSegment L tid obs Q (161+(freeBudget rule+9)) acc (Limit.finalLine v m st) := by
  have slot : Musl.Fmt.Region m (word v 4-8) 8 := by rw [stack]; simpa using region.sub 0 8 (by decide) (by decide)
  have room : Musl.Fmt.Region m (sp c) 2384 := by
    have sub := region.sub 8 2384 (by decide) (by decide)
    exact (show sp c-8+BitVec.ofNat 64 8=sp c from BitVec.sub_add_cancel ..) ▸ sub
  have cap : OutputRoom session m 1 := total (pos:=512) (by decide) spent (Nat.le_refl 1)
  apply Newline.game (K:=K) (L:=L) (Q:=Q) (obs:=obs) (acc:=acc) (v:=v) (m:=m) .trailing st slot (stack ▸ away) win cap quiet task (fun p args w => ⟨(layout p args w).1,(layout p args w).2.1⟩) (freeBudget rule+9)
  intro p o io args evidence abi rsp _ df after_ cost current
  have fr : KeptBytes m p.mem [(sp c-8,8)] := by rw [args.mem,stack]; exact KeptBytes.store _ _ _
  have geometry := layout p args (win.afterWrites fr away)
  have same (off : Nat) (member : watched off) :
      memLoad o.store (sp c+BitVec.ofNat 64 off) 64=memLoad m (sp c+BitVec.ofNat 64 off) 64 := by
    have bound := watchedBound member
    have addr : sp c+BitVec.ofNat 64 off=(sp c-8)+BitVec.ofNat 64 (8+off) := by rw [BitVec.ofNat_add]; bv_omega
    apply (evidence.load (room.readAt off 8 bound (by decide)).1 (geometry.2.2 off member)).trans
    rw [args.mem,stack,addr]
    exact region.skip0 _ rfl (by change 8+off+8≤2392 ∧ _; omega)
  have caller : sp c+2376=c.rsp := by unfold Alloc.sp Alloc.bottom; bv_omega
  have stable : Saved c o.store := ⟨fun i => (same _ (.inr (.inr ⟨i,rfl⟩))).trans (saves.bank i),
    caller ▸ (same 2376 (.inr (.inl rfl))).trans (caller ▸ saves.ret)⟩
  exact freeGame A cover st (rsp.trans stack) (abi.2.2.2.2.2.2.2.2.trans (args.controls.trans ctrl))
    (room.ofSpace (evidence.space.trans fr.space)) stable ((same 8 (.inl rfl)).trans array) current live
    (fun a tail => heap p o io a args evidence df after_ tail) (fun a out rs u => next p o io a out rs u args evidence after_ cost)

end ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
