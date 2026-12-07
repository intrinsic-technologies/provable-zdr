import P256.Proofs.SecretKeyWrapper.DecoderPre
import P256.Proofs.SecretKeyFromBytes.Scalar.Entry.Setup
import P256.Proofs.SecretKeyFromBytes.Scalar.Entry.Zero
import P256.Proofs.SecretKeyFromBytes.Scalar.Entry.Arguments

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyWrapper
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure EntryState [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    InlineState initial s where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  rip : s.RIP = 0x101ae0
  source : s.regValue .rdi = stackPtr initial-144
  destination : s.regValue .rdx = stackPtr initial-176
  count : s.regValue .rsi = 32
  limbs : s.regValue .rcx = 4
  bits : s.regValue .r8 = 256
  inputBytes : (MemoryRegion.mk (stackPtr initial-144).toNat 32).HasBytes s.external input

theorem entry_component_within [Bindings] {initial s : RamState} {input : ByteArray}
    (hcall : ValidCall secretKeyFromBytes initial [input]) (state : InlineState initial s)
    {off len : Nat} (ho : off+len ≤ 168) {a : BitVec 64}
    (hv : (Component.mem (stackPtr s+BitVec.ofNat 64 off) len).Covers a) :
    (inlineWorkRegion initial).Contains a.toNat := by
  obtain ⟨slices,call⟩ := hcall
  rw [inline_stack_address state (by omega)] at hv
  exact inline_work_contains call.stackAvailable.1 (by omega) (by omega) hv

theorem scalar_entry_checked [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (entry : InlineEntry initial s input)
    (decode : RamState → Option (List Write))
    (setup : _root_.Crypto.BlockRow.Checked decode Entry.setupRows)
    (zero : _root_.Crypto.BlockRow.Checked decode Entry.zeroRows)
    (args : _root_.Crypto.BlockRow.Checked decode Entry.argumentRows) :
    ∃ t, Advances (returnBoundary initial) 10 s t ∧ EntryState initial t input ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 10 (fun a => (inlineWorkRegion initial).Contains a.toNat) := by
  obtain ⟨slices,call⟩ := hcall
  have hc : ValidCall secretKeyFromBytes initial [input] := ⟨slices,call⟩
  have hout := outer_boundary call hm hb
  have ps : Entry.SetupPre s := ⟨entry.rip,
    inline_stack_writable hc entry.toInlineState (by decide) (by decide),
    fun _ _ hb => inline_stack_code hc entry.toInlineState (by decide) hb⟩
  obtain ⟨u,ru,readyU,_,eu,traceU⟩ := Entry.setup_correct_checked (returnBoundary initial) hout decode setup s
    (readyToStep entry.machine entry.bindingsSupported)
    (programText_slice (programLoaded_codeIn entry.loaded) 0x1a9a Entry.setupBytes
      (by decide +kernel) (by decide +kernel)) ps
  have wu : WritesWithin (Entry.setupEffect s).components #v[inlineWorkRegion initial] := by
    intro c hc' a hv
    simp only [Entry.setupEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component_mem,Nat.reduceDiv,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨inlineWorkRegion initial,by simp,entry_component_within hc entry.toInlineState (by decide) hv⟩
    · exact hv.elim
  have su := entry.toInlineState.after_effect hc readyU eu.agrees wu
    (by simp [Entry.setupEffect,Effect.components])
  have pu : Entry.ZeroPre u := by
    refine ⟨eu.rip, ?_, ?_⟩
    · intro off ho
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      all_goals exact inline_stack_writable hc su (by decide) (by decide)
    · intro off ho co cl hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      all_goals exact inline_stack_code hc su (by decide) hb
  obtain ⟨v,rv,readyV,_,ev,traceV⟩ := Entry.zero_correct_checked (returnBoundary initial) hout decode zero u
    (readyToStep su.machine su.bindingsSupported)
    (programText_slice (programLoaded_codeIn su.loaded) 0x1aa2 Entry.zeroBytes
      (by decide +kernel) (by decide +kernel)) pu
  have wv : WritesWithin (Entry.zeroEffect u).components #v[inlineWorkRegion initial] := by
    intro c hc' a hv
    simp only [Entry.zeroEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component_mem,Nat.reduceDiv,List.append_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    all_goals exact ⟨inlineWorkRegion initial,by simp,entry_component_within hc su (by decide) hv⟩
  have sv := su.after_effect hc readyV ev.agrees wv
    (by simp [Entry.zeroEffect,Effect.components])
  obtain ⟨t,rt,readyT,_,et,traceT⟩ := Entry.argument_correct_checked (returnBoundary initial) hout decode args v
    (readyToStep sv.machine sv.bindingsSupported)
    (programText_slice (programLoaded_codeIn sv.loaded) 0x1ac6 Entry.argumentBytes
      (by decide +kernel) (by decide +kernel)) ev.rip
  have wt : WritesWithin (Entry.argumentEffect v).components #v[inlineWorkRegion initial] := by
    simp [WritesWithin,Entry.argumentEffect,Effect.components,Component.Covers]
  have st := sv.after_effect hc readyT et.agrees wt
    (by simp [Entry.argumentEffect,Effect.components]; decide)
  have inputU : (MemoryRegion.mk (stackPtr initial-144).toNat 32).HasBytes u.external input := by
    apply hasBytes_agrees_apart eu.agrees _ entry.inputBytes
    intro a len h
    simp only [Entry.setupEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component_mem,Nat.reduceDiv,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · cases h
      have ha : stackPtr s+36 = stackPtr initial-180 := by
        rw [entry.rsp]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl
      rw [ha]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · cases h
  have inputV : (MemoryRegion.mk (stackPtr initial-144).toNat 32).HasBytes v.external input := by
    apply hasBytes_agrees_apart ev.agrees _ inputU
    intro a len h
    simp only [Entry.zeroEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component_mem,Nat.reduceDiv,List.append_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h
    all_goals cases h
    · have ha : stackPtr u+64 = stackPtr initial-152 := by
        rw [su.rsp]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl
      rw [ha]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · have ha : stackPtr u+56 = stackPtr initial-160 := by
        rw [su.rsp]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl
      rw [ha]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · have ha : stackPtr u+48 = stackPtr initial-168 := by
        rw [su.rsp]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl
      rw [ha]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · have ha : stackPtr u+40 = stackPtr initial-176 := by
        rw [su.rsp]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl
      rw [ha]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have inputT : (MemoryRegion.mk (stackPtr initial-144).toNat 32).HasBytes t.external input := by
    apply hasBytes_agrees_apart et.agrees _ inputV
    simp [Entry.argumentEffect,Effect.components]
  obtain ⟨j,rj⟩ := entry.execution
  have writesInside {e : Effect} (within : WritesWithin e.components #v[inlineWorkRegion initial])
      (a : BitVec 64) (hit : _root_.Crypto.WritesByte e.writes a) : (inlineWorkRegion initial).Contains a.toNat := by
    obtain ⟨wr, written, covers⟩ := hit
    have component : wr.component ∈ e.components := by
      simp only [Effect.components, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map_of_mem written))
    obtain ⟨region, member, inside⟩ := within _ component a covers
    obtain rfl : region = inlineWorkRegion initial := by simpa using member
    exact inside
  have run := (ru.trans rv).trans rt
  have marked := ((traceU.mono (writesInside wu)).append ru (traceV.mono (writesInside wv))).append
    (ru.trans rv) (traceT.mono (writesInside wt))
  refine ⟨t, run, ⟨st,⟨j+10,rj.trans run⟩,et.rip,?_,?_,
    et.writes.2.2.1,et.writes.2.2.2.1,et.writes.2.2.2.2,inputT⟩, marked⟩
  · exact et.writes.1.trans (inline_stack_address sv (by decide))
  · exact et.writes.2.1.trans (inline_stack_address sv (by decide))

theorem scalar_entry [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (entry : InlineEntry initial s input) : ∃ t, EntryState initial t input := by
  obtain ⟨t, _, result, _⟩ := scalar_entry_checked hcall hb hm entry _
    (_root_.Crypto.BlockRow.ignore Entry.setupRows).checked
    (_root_.Crypto.BlockRow.ignore Entry.zeroRows).checked
    (_root_.Crypto.BlockRow.ignore Entry.argumentRows).checked
  exact ⟨t, result⟩

end P256.Proofs.SecretKeyFromBytes.Scalar
