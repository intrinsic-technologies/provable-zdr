import ProvableZdr.Gate.Contracts.Wire.AttestCalledMove
import ProvableZdr.Gate.Contracts.CallSetup.MemcpyFrameInterval
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # A memcpy leg, from its RET back to its CALL

`memcpy_leg`: PID 1 runs memcpy's RET `0x40681e` while the top call frame comes from the CALL at
one of the four attest copy sites (`AttestMove.callPC`). Then the history splits at that CALL, and
if the CALL passed the site's `rsi`/`rdi`/`rdx`, the RET's after-state holds the copied bytes.

The RET's frame is found by `ret_origin_of_slot` (its frame interval is empty above the frame).
Inside the frame every state is a memcpy PC of a solo PID 1 (`field_in_leaf_frame`, applied to
each prefix of the interval), so no earlier edge of the body runs the RET: it would pop the frame.
The copy itself is the main proof's `attest_called_move`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- A solo PID 1 at a memcpy PC (the main proof's `MemcpyHolds` without its `rbx` conjunct). -/
def AtMemcpy (s : KernelState) : Prop :=
  Solo pid1 s ∧ ∃ op : Memcpy.Instruction, s.RIP = op.pc

/-- Copy of the main proof's `memcpyAdvance` (`Contracts/CallSetup/MemcpyFrameInterval.lean`, private),
without `rbx`. -/
theorem atMemcpy_advance {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (old : AtMemcpy e.before) (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ AtMemcpy e.after) ∨ stackChange e = .pop := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨solo,op,ip⟩ := old
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    have sel := Receive.selected_of_solo solo
    have m := inv.endpoint.refined.machine
    cases op with
    | plain o =>
      have pc : s.RIP = o.pc := ip
      obtain ⟨next,ext,_⟩ := memcpy_plain_step m sel o pc i step
      have tables : KernelTables s u := by unfold KernelTables; rw [ext]
      refine .inl ⟨stackChange_of_keepPC (by change gateKeepsFrames s.RIP.toNat = true; rw [pc]; cases o <;> decide +kernel),
        solo.of_tables tables,Memcpy.afterPlain o,next.trans ?_⟩
      cases o <;> rfl
    | moves p =>
      have pc : s.RIP = p.pc := ip
      have ext := (memcpy_step_stores m sel p pc i step).2
      have tables : KernelTables s u := by unfold KernelTables; rw [ext]
      refine .inl ⟨stackChange_of_keepPC (by change gateKeepsFrames s.RIP.toNat = true; rw [pc]; cases p <;> decide +kernel),
        solo.of_tables tables,?_⟩
      have next : p.next = (Memcpy.afterRepeat p).pc := by cases p <;> rfl
      by_cases empty : rcx.read s = 0
      · exact ⟨_,(memcpy_empty_registers m sel p pc i step empty).2.2.2.trans next⟩
      · have dest := (memcpy_step_registers m sel p pc i step empty).2.2.2
        split at dest
        · exact ⟨_,dest.trans next⟩
        · exact ⟨.moves p,dest⟩
    | ret =>
      change s.RIP = 0x40681e at ip
      obtain ⟨_,pop,_⟩ := gate_ret_execution m sel (by rw [ip]; decide) (by rw [ip]; decide)
        (by rw [ip]; decide +kernel) step
      exact .inr pop
  · obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have same : u.RIP = s.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,op,same.trans ip⟩
    · exact no.elim

/-- The last step of a frame interval. -/
theorem FrameInterval.snoc_inv {body : List Edge} {e : Edge} {a : List CallFrame}
    (iv : FrameInterval (body ++ [e]) a) :
    (FrameInterval body a ∧ stackChange e = .keep) ∨
      (∃ g a', a = g :: a' ∧ FrameInterval body a' ∧ stackChange e = .push g) ∨
      (∃ g, FrameInterval body (g :: a) ∧ stackChange e = .pop) := by
  generalize hb : body ++ [e] = b at iv
  cases iv with
  | start => simp at hb
  | keep prev hk =>
    obtain ⟨rfl, last⟩ := List.append_inj' hb rfl
    cases last
    exact .inl ⟨prev, hk⟩
  | push prev hp =>
    obtain ⟨rfl, last⟩ := List.append_inj' hb rfl
    cases last
    exact .inr (.inl ⟨_, _, rfl, prev, hp⟩)
  | pop prev hp =>
    obtain ⟨rfl, last⟩ := List.append_inj' hb rfl
    cases last
    exact .inr (.inr ⟨_, prev, hp⟩)

private theorem prefix_step {body : List Edge} {e : Edge}
    (whole : ∃ above, FrameInterval (body ++ [e]) above)
    (ih : ∀ {front back}, body = front ++ back → ∃ above, FrameInterval front above)
    {front back : List Edge} (eq : body ++ [e] = front ++ back) : ∃ above, FrameInterval front above := by
  rcases List.eq_nil_or_concat back with rfl | ⟨L, z, rfl⟩
  · simp only [List.append_nil] at eq
    exact eq ▸ whole
  · exact ih (List.append_inj' (show body ++ [e] = (front ++ L) ++ [z] by simpa using eq) rfl).1

/-- Every prefix of a frame interval is a frame interval (copy of
`Leg.FrameInterval.prefix`). -/
theorem FrameInterval.prefix' {body above} (iv : FrameInterval body above) :
    ∀ {front back}, body = front ++ back → ∃ above', FrameInterval front above' := by
  induction iv with
  | start =>
    intro front back eq
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨[], .start⟩
  | keep prev hk ih => exact prefix_step ⟨_, .keep prev hk⟩ ih
  | push prev hp ih => exact prefix_step ⟨_, .push prev hp⟩ ih
  | pop prev hp ih => exact prefix_step ⟨_, .pop prev hp⟩ ih

theorem path_split' {a : KernelState} {xs ys : List Edge} {t : KernelState}
    (p : DispatcherPath a (xs ++ ys) t) : ∃ m, DispatcherPath a xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, p⟩
  | cons x xs ih =>
    cases p with
    | cons step allow rest =>
      obtain ⟨m, p1, p2⟩ := ih rest
      exact ⟨m, .cons step allow p1, p2⟩

theorem path_head' {a : KernelState} {e : Edge} {rest : List Edge} {t : KernelState}
    (p : DispatcherPath a (e :: rest) t) :
    a = e.before ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      DispatcherPath e.after rest t := by
  cases p with
  | cons step _ r => exact ⟨rfl, step, r⟩

/-- Inside one memcpy frame no edge before the RET runs `0x40681e`. -/
theorem memcpy_first {pre body : List Edge} {start s w}
    (solo : Solo pid1 start) (entry : start.RIP = 0x4067f0)
    (interval : FrameInterval body []) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    ∀ y ∈ body, ∀ i, y.decision = .run i → y.before.RIP ≠ 0x40681e := by
  intro y mem i run ip
  obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
  obtain ⟨a, pre'⟩ := FrameInterval.prefix' interval (front := front ++ [y]) (back := back) (by simp)
  obtain ⟨m, p1, p2⟩ := path_split' path
  obtain ⟨rfl, step, _⟩ := path_head' p2
  obtain ⟨v, cut⟩ := inv.prefix (pre ++ front).length y (by simp)
  have atY : Invariant installed (pre ++ front) y.before v := by
    simpa only [← List.append_assoc, List.take_left] using cut
  have holds : ∀ {a'}, FrameInterval front a' → a' = [] ∧ AtMemcpy y.before := fun iv =>
    field_in_leaf_frame AtMemcpy (fun src old st => atMemcpy_advance src old st)
      ⟨solo, .plain .save, entry⟩ iv p1 atY
  have atM : AtMemcpy y.before := by
    rcases FrameInterval.snoc_inv pre' with ⟨iv, _⟩ | ⟨_, _, _, iv, _⟩ | ⟨_, iv, _⟩
    · exact (holds iv).2
    · exact (holds iv).2
    · exact (holds iv).2
  have pop : stackChange y = .pop := by
    have sel := Receive.selected_of_solo atM.1
    rcases y with ⟨b, d, u, es⟩
    change d = .run i at run
    subst run
    change b.RIP = 0x40681e at ip
    exact (gate_ret_execution atY.endpoint.refined.machine sel (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [ip]; decide +kernel) step).2.1
  rcases FrameInterval.snoc_inv pre' with ⟨_, keep⟩ | ⟨_, _, _, _, push⟩ | ⟨g, iv, _⟩
  · rw [pop] at keep; cases keep
  · rw [pop] at push; cases push
  · exact absurd (holds iv).1 (List.cons_ne_nil g a)

/-- **The memcpy leg.** A RET of memcpy whose top frame comes from the CALL at `site.callPC`. -/
theorem memcpy_leg (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (site : AttestMove)
    (sitePC : site = .save ∨ site = .intoRecord ∨ site = .record ∨ site = .reload)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP = 0x40681e) (_dec : e0.decision = .run i)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [site.callPC.toNat] <+: Sub.Kept.callSites h0) :
    ∃ pre call body c, h0 = pre ++ call :: body ∧ Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.before.RIP = site.callPC ∧
      (call.before.regValue .rsi = BitVec.ofNat 64 site.source →
        call.before.regValue .rdi = BitVec.ofNat 64 site.dest →
        call.before.regValue .rdx = BitVec.ofNat 64 site.count →
        ∀ j : Fin site.count, ∀ v, Control.gateByte call.before (site.source+j.val) = some v →
          Control.gateByte e0.after (site.dest+j.val) = some v) := by
  have lo : 0x400000 ≤ e0.before.RIP.toNat := by rw [pc0]; decide
  have hi : e0.before.RIP.toNat < 0x407000 := by rw [pc0]; decide
  have op : Qemu.image.byte (0x23000 + (e0.before.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [pc0]; decide +kernel
  obtain ⟨f, older, head, top⟩ := retAligned inv0 sel0 lo hi op
  have saved := liveFrames inv0 f (head ▸ List.mem_cons_self)
  obtain ⟨_, _, ext⟩ := gate_ret_step inv0.endpoint.refined.machine sel0 lo hi op step
  have selU : Control.selected e0.after := by simpa only [Control.selected, ext] using sel0
  have landed : parentAt e0.after e0.after.RIP := ⟨_, Control.activeContext selU.1 selU.2, rfl⟩
  obtain ⟨pre, body, c, j, split, _, interval, arch, decision, selC, _, _, _, _, _, _⟩ :=
    ret_origin_of_slot inv0 sel0 lo hi op step landed head saved top
  have callPC : f.edge.before.RIP = site.callPC := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact BitVec.eq_of_toNat_eq hd.symm
  refine ⟨pre, f.edge, body, c, split, arch, selC, callPC, ?_⟩
  intro si di dx k v read
  have outside : ¬ ChildWindow f.edge.before.RIP.toNat := by
    rw [callPC]; rcases sitePC with rfl | rfl | rfl | rfl <;> decide
  have soloC := dispatcher_solo arch.endpoint selC outside
  obtain ⟨st, path⟩ := last_segment (e := f.edge) (split ▸ inv0.reached)
  rw [decision] at st
  obtain ⟨entry, _, _, _, mem, _⟩ :=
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
  have moved := attest_called_move site (pre := pre) (post := body) (call := f.edge)
    (split ▸ inv0) soloC selC callPC decision pc0 first si di dx k read (by
      intro n hn
      change (f.edge.before.regValue .rsp - 8 + BitVec.ofNat 64 n).toNat ≠ _
      rw [sp]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (0x4479c8 + n % 2^64) % 2^64 ≠ site.source+k.val
      have low : 0x447ac8 ≤ site.source := by rcases sitePC with rfl | rfl | rfl | rfl <;> decide
      omega)
  have same : Control.gateByte e0.after (site.dest+k.val) = Control.gateByte e0.before (site.dest+k.val) := by
    unfold Control.gateByte
    rw [ext]
  exact same.trans moved

/-! ### Every byte of the RET state, by its origin -/

/-- The memcpy row of an `AttestMove` CALL (a copy of `AttestKeyMoves`' private `entryRow`). -/
def moveRow (site : AttestMove) (ax cx r8 : BitVec 64) : Memcpy.Row :=
  ⟨.plain .save,⟨ax,cx,BitVec.ofNat 64 site.count,BitVec.ofNat 64 site.source,
    BitVec.ofNat 64 site.dest,r8⟩,false⟩

theorem moveRow_safe (site : AttestMove) (ax cx r8 : BitVec 64) :
    Memcpy.checked 40 (moveRow site ax cx r8) = true := by
  change Memcpy.checked 40 (moveRow site 0 0 0) = true
  cases site <;> decide +kernel

/-- The address the RET state's byte at `a` comes from at the CALL. -/
def moveOrigin (site : AttestMove) (a : Nat) : Nat := Memcpy.origin 40 (moveRow site 0 0 0) a

theorem moveOrigin_regs (site : AttestMove) (ax cx r8 : BitVec 64) (a : Nat) :
    Memcpy.origin 40 (moveRow site ax cx r8) a = moveOrigin site a := by
  change Memcpy.origin 40 (moveRow site ax cx r8) a = Memcpy.origin 40 (moveRow site 0 0 0) a
  cases site <;> rfl

/-- **The memcpy leg, every byte.** As `memcpy_leg`, but for any address `a`: the RET's
after-state holds at `a` what the CALL's state held at `moveOrigin site a` (the copy source inside
the destination, `a` itself outside it), when that origin is above the CALL's push slot. -/
theorem memcpy_leg_origin (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (site : AttestMove)
    (sitePC : site = .save ∨ site = .intoRecord ∨ site = .record ∨ site = .reload)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP = 0x40681e) (_dec : e0.decision = .run i)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [site.callPC.toNat] <+: Sub.Kept.callSites h0) :
    ∃ pre call body c, h0 = pre ++ call :: body ∧ Invariant installed pre call.before c ∧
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
  obtain ⟨pre, body, c, j, split, _, interval, arch, decision, selC, _, _, _, _, _, _⟩ :=
    ret_origin_of_slot inv0 sel0 lo hi op step landed head saved top
  have callPC : f.edge.before.RIP = site.callPC := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact BitVec.eq_of_toNat_eq hd.symm
  refine ⟨pre, f.edge, body, c, split, arch, selC, callPC, ?_⟩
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
