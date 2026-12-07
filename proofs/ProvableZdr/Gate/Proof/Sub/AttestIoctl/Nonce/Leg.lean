import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg

/-! # The memcpy leg with the caller's call stack

`memcpy_leg_stack` is `memcpy_leg_origin` that also returns the call sites below the RET's frame:
they are the CALL's own (`ret_origin_of_slot`). A row anchored at the RET under `site :: k` then
finds the CALL at a position under `k`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire

theorem memcpy_leg_stack (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (site : AttestMove)
    (sitePC : site = .save ∨ site = .intoRecord ∨ site = .record ∨ site = .reload)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP = 0x40681e) (_dec : e0.decision = .run i)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [site.callPC.toNat] <+: Sub.Kept.callSites h0) :
    ∃ pre call body c, h0 = pre ++ call :: body ∧
      Sub.Kept.callSites h0 = call.before.RIP.toNat :: Sub.Kept.callSites pre ∧
      Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.before.RIP = site.callPC ∧
      (call.before.regValue .rsi = BitVec.ofNat 64 site.source →
        call.before.regValue .rdi = BitVec.ofNat 64 site.dest →
        call.before.regValue .rdx = BitVec.ofNat 64 site.count →
        ∀ a v, 0x4479d0 ≤ moveOrigin site a →
          Control.gateByte call.before (moveOrigin site a) = some v →
          Control.gateByte e0.after a = some v) := by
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
  have callPC : f.edge.before.RIP = site.callPC := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact BitVec.eq_of_toNat_eq hd.symm
  have sites : Sub.Kept.callSites h0 = f.edge.before.RIP.toNat :: Sub.Kept.callSites pre := by
    simp [Sub.Kept.callSites, head, olderEq]
  refine ⟨pre, f.edge, body, c, split, sites, arch, selC, callPC, ?_⟩
  intro si di dx a v above read
  have outside : ¬ ChildWindow f.edge.before.RIP.toNat := by
    rw [callPC]; rcases sitePC with rfl | rfl | rfl | rfl <;> decide
  have soloC := dispatcher_solo arch.endpoint selC outside
  obtain ⟨st, path⟩ := last_segment (e := f.edge) (split ▸ inv0.reached)
  rw [decision] at st
  obtain ⟨entry, si', di', dx', mem, frame⟩ :=
    attest_memcpy_call arch.endpoint.refined.machine selC site callPC j st
  have soloE : Solo pid1 f.edge.after := soloC.of_tables (by unfold KernelTables; rw [mem])
  have invB : Invariant installed ((pre ++ [f.edge]) ++ body) e0.before w0 := by
    simpa [split] using inv0
  have first := memcpy_first soloE entry interval path invB
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply arch.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext selC.1 selC.2)
    left
    change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4
    rw [callPC]; rcases sitePC with rfl | rfl | rfl | rfl <;> decide
  have invW : Invariant installed (pre ++ f.edge :: body) e0.before w0 := by
    simpa [split] using inv0
  let row := moveRow site (f.edge.after.regValue .rax) (f.edge.after.regValue .rcx)
    (f.edge.after.regValue .r8)
  have mat : row.Matches f.edge.after :=
    ⟨entry, by simp [row, moveRow, MemcpyRegs.read, si'.trans si, di'.trans di, dx'.trans dx],
      fun h => by cases h⟩
  have pushed : Control.gateByte f.edge.after (moveOrigin site a) =
      Control.gateByte f.edge.before (moveOrigin site a) := by
    apply frame
    intro n hn
    change (f.edge.before.regValue .rsp - 8 + BitVec.ofNat 64 n).toNat ≠ _
    rw [sp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x4479c8 + n % 2^64) % 2^64 ≠ moveOrigin site a
    omega
  have moved := Memcpy.history path soloE
    (fun d mem => by
      obtain ⟨n, atEdge⟩ := List.getElem?_of_mem (List.mem_append_right (pre ++ [f.edge]) mem)
      obtain ⟨_, src⟩ := invB.prefix n d atEdge
      exact ⟨_, src.endpoint.refined.machine⟩)
    pc0 first row mat 40 (moveRow_safe ..) a v
    (by rw [moveOrigin_regs, pushed]; exact read)
  have same : Control.gateByte e0.after a = Control.gateByte e0.before a := by
    unfold Control.gateByte
    rw [ext]
  exact same.trans moved

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
