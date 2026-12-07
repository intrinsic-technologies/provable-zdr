import Hkdf.Proofs.ExpandFromPrk.LoadBodyArgs
import Hkdf.Proofs.ExpandFromPrk.Arguments
import Hkdf.Proofs.ExpandFromPrk.BodyPre
import Hkdf.Proofs.Common.State

set_option autoImplicit false
namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem enterBodyObserved [Bindings] {initial s : RamState} {key : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode loadBodyArgsRows)
    (running : Running initial s) (args : Arguments initial s) (sp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x200013e4) (hmac : HmacAt s (slot initial 192) key ByteArray.empty) :
    ∃ u t, Advances (returnBoundary initial) 5 s u ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 5 (fun _ => False) ∧
      u.RIP = 0x200013fc ∧ pushAddr u = slot initial 384 ∧ MemWritable u (pushAddr u) 8 ∧
      Advances (returnBoundary initial) 1 u t ∧ ReadyBody initial t key := by
  have addr (i : Nat) (h : i ≤ 376) : rspOf s + BitVec.ofNat 64 i = slot initial (376-i) := by
    change stackPtr s + _ = _
    rw [sp]
    exact slot_add initial h
  have pre : LoadArgsPre s := by
    refine ⟨rip, ?_⟩
    intro i hi
    rcases (show i = 88 ∨ i = 96 by simpa using hi) with rfl | rfl
    all_goals rw [addr _ (by decide)]
    all_goals exact stack_readable stack running.allocated (by decide) (by decide)
  obtain ⟨u,exec,ready,_,effect,trace⟩ := loadBodyArgs_checked (returnBoundary initial) outside decode registered s
    (supportedMachine_readyToStep running.machine)
    (programText_slice (programLoaded_codeIn running.loaded) 0x13e4 bodyBytes (by decide) (by decide +kernel)) pre
  have noMem : WritesWithin (loadArgsEffect s).components #v[] := by
    intro c hc a ha
    simp [loadArgsEffect, Effect.components,Write.component,Operand.component] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha.elim
  have runU := running.of_agrees exec ready effect.agrees (by
    intro c hc a ha
    obtain ⟨r,hr,_⟩ := noMem c hc a ha
    simp at hr) (stack_avoids avoid) (by simp [loadArgsEffect,Effect.components])
  have spU : stackPtr u = slot initial 376 :=
    (effect.agrees.read (n := 64) (r := 4) (by simp [loadArgsEffect,Effect.components])).trans sp
  have step := call_rel32_effect_step 0x200013fc 0xde4f (by decide)
  obtain ⟨t,one,write,runT,push,ret⟩ := runU.call_stack_exact stack avoid spU (by decide) (by decide)
    0x13fc 5 (by decide) effect.rip step
    (programText_slice (programLoaded_codeIn runU.loaded) 0x13fc (encodeCallRel32 0xde4f)
      (by decide) (by decide +kernel)) (fun h => h)
    (boundary_ne_program outside (inProgram_of_textOffset 0xf250 (by decide)))
  have pushed : pushAddr u = slot initial 384 := by
    change stackPtr u - 8 = _
    rw [spU]
    unfold slot
    rw [BitVec.sub_sub]
    rfl
  have pushFrame : MemoryWriteFrame u t #v[slotRegion initial 384 8] := by
    apply push.agrees.memoryWriteFrame
    intro c hc a ha
    simp only [callEffect,pushEffect_components,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ha.elim
    · exact ⟨_,Vector.mem_singleton_self _,slot_contains_cover stack (by decide) (by decide) (pushed ▸ ha)⟩
    · exact ha.elim
  have total : MemoryWriteFrame s t #v[slotRegion initial 384 8] :=
    memoryWriteFrame_trans (frame_mono (effect.agrees.memoryWriteFrame noMem) (by simp)) pushFrame
  have keep (r : BitVec 5) (h : r ≠ 4) := push.agrees.read (n := 64) (r := r)
    (by simpa [callEffect,pushEffect_components] using h)
  obtain ⟨dst,table,count,out,len⟩ := effect.writes
  have ctx : t.regValue .rdi = slot initial 192 := (keep 7 (by decide)).trans
    (dst.trans (addr 184 (by decide)))
  have outT : t.regValue .rcx = initial.regValue .r8 := (keep 1 (by decide)).trans
    (out.trans (by rw [show rspOf s + 88 = _ from addr 88 (by decide)]; exact args.output))
  have lenT : t.regValue .r8 = initial.regValue .r9 := (keep 8 (by decide)).trans
    (len.trans (by rw [show rspOf s + 96 = _ from addr 96 (by decide)]; exact args.length))
  have hmacT : HmacAt t (t.regValue .rdi) key ByteArray.empty := by
    rw [ctx]
    exact hmac.of_copy (slot_agrees stack total (by decide) (by decide) (by
      intro r hr
      obtain rfl := Vector.mem_singleton.mp hr
      exact slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide))))
  have emptyTrace : _root_.Crypto.StoreTrace decode (returnBoundary initial) s 5 (fun _ => False) := trace.mono (by
    rintro a ⟨w,hw,ha⟩
    obtain ⟨r,hr,_⟩ := noMem w.component
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))) a ha
    simpa using hr)
  refine ⟨u,t,exec,emptyTrace,effect.rip,pushed,write,one, ⟨⟨runT, saved_of_separate stack args.toSavedRegisters total (by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide))),
    push.writes.1.trans pushed, outT, ret⟩, push.rip, ctx,
    (keep 6 (by decide)).trans (table.trans args.table),
    (keep 2 (by decide)).trans (count.trans args.count), lenT, hmacT⟩⟩
theorem enterBody [Bindings] {initial s : RamState} {key : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (running : Running initial s) (args : Arguments initial s) (sp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x200013e4) (hmac : HmacAt s (slot initial 192) key ByteArray.empty) :
    ∃ t, ReadyBody initial t key := by
  obtain ⟨_,t,_,_,_,_,_,_,body⟩ := enterBodyObserved stack avoid outside _ (_root_.Crypto.BlockRow.ignore _).checked
    running args sp rip hmac
  exact ⟨t,body⟩

end Hkdf.Proofs.ExpandFromPrk
