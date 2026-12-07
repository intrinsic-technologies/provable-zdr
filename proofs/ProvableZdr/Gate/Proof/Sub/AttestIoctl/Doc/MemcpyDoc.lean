import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyDocStep
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyStatement
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.Kept.LibRows
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Census.Rows.F4011a0P07

/-! # The document memcpy leg

`memcpyDocLeg`: memcpy's RET `0x40681e` under the CALL `0x40309a`. The RET's frame comes from
`ret_origin_of_slot` (as in `memcpy_leg_stack`). At the CALL `rsp = 0x4479d0`
(`dispatcher.stack`) and `rdi = 0x5510e9` (`cpyRdi_at`); the CALL (`doc_call`) pushes only its
return slot `[0x4479c8, 0x4479d0)` and keeps every other GPR; the body is `copied_body` from the
`save` row with nothing copied; the RET changes no byte and no GPR but `rsp`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire Memcpy

/-- The CALL `0x40309a` (through the GOT slot `0x4072e8`): it enters memcpy, keeps every GPR
but `rsp` and the kernel tables, and writes only its return slot. -/
theorem doc_call {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40309a) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x4067f0 ∧ (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      stackPtr u = stackPtr s - 8 ∧ KernelTables s u ∧
      ∀ a, (∀ j < 8, (pushAddr s + BitVec.ofNat 64 j).toNat ≠ a) →
        Control.gateByte u a = Control.gateByte s a := by
  have m := inv.endpoint.refined.machine
  have spec := Census.F4011a0P07.step40309a inv sel pc step
  obtain ⟨row, _, rowPC, _⟩ := gateCallSite_of_length (pc := 0x40309a) (n := 6) (by decide +kernel)
  have ip : s.RIP = row.pc := pc.trans rowPC
  obtain ⟨_, stored⟩ := row.effect m sel ip step
  refine ⟨spec.2.2.1, fun r hr => row.register m sel ip step r hr, spec.2.1.1,
    (row.enter m sel ip step).2.2.2.1, ?_⟩
  intro a away
  apply gateByte_of_store_list m sel (stored.trans (applyWrites_byteStores ..))
  intro x mem
  simp only [callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, writeBytes,
    List.nil_append, List.append_nil] at mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  exact away j (List.mem_range.mp hj)

/-- PID 1 is selected at the source of every edge of a memcpy body (memcpy is a leaf). -/
theorem memcpy_body_selected {pre body : List Edge} {start s w}
    (solo : Solo pid1 start) (entry : start.RIP = 0x4067f0)
    (interval : FrameInterval body []) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    ∀ y ∈ body, Control.selected y.before := by
  intro y mem
  obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
  obtain ⟨a, pre'⟩ := Key.FrameInterval.prefix' interval (front := front ++ [y]) (back := back) (by simp)
  obtain ⟨m, p1, p2⟩ := Key.path_split' path
  obtain ⟨rfl, step, _⟩ := Key.path_head' p2
  obtain ⟨v, cut⟩ := inv.prefix (pre ++ front).length y (by simp)
  have atY : Invariant installed (pre ++ front) y.before v := by
    simpa only [← List.append_assoc, List.take_left] using cut
  have holds : ∀ {a'}, FrameInterval front a' → a' = [] ∧ Key.AtMemcpy y.before := fun iv =>
    field_in_leaf_frame Key.AtMemcpy (fun src old st => Key.atMemcpy_advance src old st)
      ⟨solo, .plain .save, entry⟩ iv p1 atY
  have atM : Key.AtMemcpy y.before := by
    rcases Key.FrameInterval.snoc_inv pre' with ⟨iv, _⟩ | ⟨_, _, _, iv, _⟩ | ⟨_, iv, _⟩
    · exact (holds iv).2
    · exact (holds iv).2
    · exact (holds iv).2
  exact Receive.selected_of_solo atM.1

/-- **The document memcpy leg.** -/
theorem memcpyDocLeg (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) : MemcpyDocLeg := by
  intro h0 e0 w0 i site inv0 sel0 pcMem _dec step siteMem chain
  have pc0 : e0.before.RIP = 0x40681e := by
    simp only [List.mem_singleton] at pcMem
    exact BitVec.eq_of_toNat_eq pcMem
  simp only [List.mem_singleton] at siteMem
  subst siteMem
  have lo : 0x400000 ≤ e0.before.RIP.toNat := by rw [pc0]; decide
  have hi : e0.before.RIP.toNat < 0x407000 := by rw [pc0]; decide
  have op : Qemu.image.byte (0x23000 + (e0.before.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [pc0]; decide +kernel
  obtain ⟨f, older, head, top⟩ := retAligned inv0 sel0 lo hi op
  have saved := liveFrames inv0 f (head ▸ List.mem_cons_self)
  obtain ⟨_, _, ext⟩ := gate_ret_step inv0.endpoint.refined.machine sel0 lo hi op step
  have selU : Control.selected e0.after := by simpa only [Control.selected, ext] using sel0
  have landed : parentAt e0.after e0.after.RIP := ⟨_, Control.activeContext selU.1 selU.2, rfl⟩
  obtain ⟨pre, body, c, j, split, olderEq, interval, arch, decision, selC, _, _, _, _, _, _⟩ :=
    ret_origin_of_slot inv0 sel0 lo hi op step landed head saved top
  have callNat : f.edge.before.RIP.toNat = 0x40309a := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact hd.symm
  have callPC : f.edge.before.RIP = 0x40309a := BitVec.eq_of_toNat_eq callNat
  have sites : Sub.Kept.callSites h0 = 0x40309a :: Sub.Kept.callSites pre := by
    rw [← callNat]; simp [Sub.Kept.callSites, head, olderEq]
  -- the CALL state and edge
  have outside : ¬ ChildWindow f.edge.before.RIP.toNat := by rw [callNat]; decide
  have soloC := dispatcher_solo arch.endpoint selC outside
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply arch.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext selC.1 selC.2)
    left
    change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4
    rw [callNat]; decide
  have spNat : (f.edge.before.regValue .rsp).toNat = 0x4479d0 := by rw [sp]; rfl
  obtain ⟨st, path⟩ := last_segment (e := f.edge) (split ▸ inv0.reached)
  rw [decision] at st
  obtain ⟨entry, regsE, spE, tables, frameE⟩ := doc_call arch selC callPC st
  have soloE : Solo pid1 f.edge.after := soloC.of_tables tables
  have invB : Invariant installed ((pre ++ [f.edge]) ++ body) e0.before w0 := by
    simpa [split] using inv0
  have first := Key.memcpy_first soloE entry interval path invB
  have machines : ∀ d ∈ body, ∃ h, Control.MachineControl h d.before := fun d mem => by
    obtain ⟨k, atEdge⟩ := List.getElem?_of_mem (List.mem_append_right (pre ++ [f.edge]) mem)
    obtain ⟨_, arch'⟩ := invB.prefix k d atEdge
    exact ⟨_, arch'.endpoint.refined.machine⟩
  have savedB := saved_body path soloE machines first ⟨.plain .save, entry⟩
  -- the RET edge
  obtain ⟨_, _, _, rspR, _, gprR, _⟩ :=
    Receive.memcpy_ret_step inv0.endpoint.refined.machine sel0 pc0 step
  have same : ∀ a, Control.gateByte e0.after a = Control.gateByte e0.before a := fun a => by
    unfold Control.gateByte; rw [ext]
  have keep (r : BitVec 5) (r4 : r ≠ 4) (callee : r ∈ ([3, 4, 5, 12, 13, 14, 15] : List (BitVec 5))) :
      e0.after.GPR[gprIndex r] = f.edge.before.GPR[gprIndex r] := ((gprR r r4).trans (savedB r callee)).trans (regsE r r4)
  have saved : CalleeSaved f.edge.before e0.after := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keep 3 (by decide) (by decide)
    · exact keep 5 (by decide) (by decide)
    · exact keep 12 (by decide) (by decide)
    · exact keep 13 (by decide) (by decide)
    · exact keep 14 (by decide) (by decide)
    · exact keep 15 (by decide) (by decide)
    · have e1 : e0.after.regValue .rsp = e0.before.regValue .rsp + 8 := rspR
      have e2 : e0.before.regValue .rsp = f.edge.after.regValue .rsp := savedB 4 (by decide)
      have e3 : f.edge.after.regValue .rsp = f.edge.before.regValue .rsp - 8 := spE
      rw [e1, e2, e3, BitVec.sub_add_cancel]
  refine ⟨pre, f.edge, body, c, split, sites, arch, selC, callNat, saved, ?_, fun y mem => by
    rcases List.mem_cons.mp mem with eq | m
    · exact eq ▸ selC
    · exact memcpy_body_selected soloE entry interval path invB y m⟩
  intro src dst n si di dx small srcFit dstFit apart stack readable
  have rdiC : f.edge.before.regValue .rdi = 0x5510e9 :=
    Kept.LibStores.cpyRdi_at arch (Pid1Entries.Phase.here_of selC)
      ⟨⟨0x403097, 0x40309a, []⟩, by simp [Kept.LibStores.cpyRdiRow],
        by change 0x403097 ≤ f.edge.before.RIP.toNat; rw [callNat]; decide,
        by change f.edge.before.RIP.toNat ≤ 0x40309a; rw [callNat]; decide, List.nil_prefix⟩
  have dstEq : dst = docDst := W_inj (by omega) (by decide) (di.symm.trans rdiC)
  subst dstEq
  rw [spNat] at stack ⊢
  have push : ∀ a, ¬ (0x4479c8 ≤ a ∧ a < 0x4479d0) →
      Control.gateByte f.edge.after a = Control.gateByte f.edge.before a := by
    intro a ha
    apply frameE
    intro k hk e
    change (f.edge.before.regValue .rsp - 8 + BitVec.ofNat 64 k).toNat = a at e
    rw [sp] at e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    change (0x4479c8 + k % 2^64) % 2^64 = a at e
    omega
  have srcOff : ∀ j < n, ¬ (0x4479c8 ≤ src + j ∧ src + j < 0x4479d0) := by
    intro j hj ⟨a1, a2⟩
    rcases stack with s1 | s1 <;> omega
  -- the body
  have siE : f.edge.after.regValue .rsi = W (src + 0) := (regsE 6 (by decide)).trans si
  have diE : f.edge.after.regValue .rdi = W (docDst + 0) := (regsE 7 (by decide)).trans di
  have dxE : f.edge.after.regValue .rdx = W n := (regsE 2 (by decide)).trans dx
  have S : Src f.edge.after src n :=
    ⟨small, srcFit, apart, fun j hj => by rw [push _ (srcOff j hj)]; exact readable j hj⟩
  let r0 : Row := ⟨.plain .save, MemcpyRegs.read f.edge.after, false⟩
  have mat0 : r0.Matches f.edge.after := ⟨entry, rfl, fun h => by cases h⟩
  have st0 : Stage src n r0 0 := ⟨siE, diE, rfl, dxE⟩
  have done := copied_body path soloE machines pc0 first S r0 0 mat0 st0 (Copied.start _ _)
  refine ⟨saved .r14 (by simp), saved .rbx (by simp), ?_, ?_⟩
  · intro j hj
    rw [same, done.copy j hj, push _ (srcOff j hj)]
  · intro a ha hs
    rw [same, done.frame a ha, push a hs]

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
