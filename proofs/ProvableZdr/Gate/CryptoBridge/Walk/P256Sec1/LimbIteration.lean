import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LimbEntry
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import P256.Proofs.Program.LimbSelect.Loop.Iteration

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Program.LimbSelect
attribute [local instance] bodyBindings

private abbrev rhs : ScalarLoad := ⟨0x1191f0,4,.sib 2 (some 1) 3 .none,64,8⟩
private abbrev lhs : ScalarLoad := ⟨0x1191f4,4,.sib 7 (some 1) 3 .none,64,9⟩
private abbrev dst : ScalarStore := ⟨0x1191fe,4,.sib 7 (some 1) 3 .none,64,.move (.reg 9)⟩

private abbrev PreservesOperands {text} (tbl : BodyTable text) (pc : BitVec 64) : Prop :=
  ∀ reg ∈ ([7,1,4] : List (BitVec 5)), ∃ row, tbl.lookup pc.toNat = some row ∧
    ∀ k : KernelState, Component.reg reg ∉ (row.effect k).components

private theorem preserves1191f0 : PreservesOperands table 0x1191f0 := by
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

private theorem preserves1191f4 : PreservesOperands table 0x1191f4 := by
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

private theorem preserves1191f8 : PreservesOperands table 0x1191f8 := by
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

private theorem preserves1191fa : PreservesOperands table 0x1191fa := by
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

private theorem preserves1191fe : PreservesOperands table 0x1191fe := by
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

/-- One eight-instruction limb iteration reads the old destination before
selecting and writing the new value. The branch follows the exact raw index. -/
theorem limbIteration {h e ret state initial f g n m first j s t select index live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : LimbSelect.Pre s (returnBoundary initial))
    (source : v.Covers (registerRegion s .rdx 32)) (output : v.Covers (registerRegion s .rdi 32))
    (inside : ∀ a, (registerRegion s .rdi 32).Contains a → outerFrame w e a)
    (loop : LoopState s t select index) (bound : index < 4) (ip : t.RIP = 0x1191f0)
    (base : BodyAt w key v j 0x1191f0 live) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ LoopState s u select (index+1) ∧
      u.RIP = (if index+1 = 4 then 0x11920a else 0x1191f0) ∧
      BodyAt w key v (j+8) (if index+1 = 4 then 0x11920a else 0x1191f0) GuardOp.live := by
  obtain ⟨u,eight,next,ipU⟩ := iteration pre loop bound ip
  let positions tick := ∀ reg ∈ ([7,1,4] : List (BitVec 5)), ∀ {r p k},
    KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k →
      r.GPR[gprIndex reg] = t.GPR[gprIndex reg]
  have keep {tick pc target before after} (atRow : BodyAt w key v tick pc before)
      (later : BodyAt w key v (tick+1) target after) (old : positions tick) (pres : PreservesOperands table pc) :
      positions (tick+1) := by
    intro reg member
    exact RegisterEffect.AtPC.keepRegister (reg := reg) src atRow later (old reg member)
      ((forWrapper image (fun tbl => PreservesOperands tbl pc) pres) reg member)
  have start : positions j := by
    intro reg _ r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    rfl
  have p1 : BodyAt w key v (j+1) 0x1191f4 live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src rhs
      (forWrapper image (fun tbl => rhs.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) base
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    have addr : rhs.addr t = s.regValue .rdx + BitVec.ofNat 64 (8*index) := indexed_address (base := 2) (t := t) loop.rdx loop.rcx bound _
    change MemReadable t (rhs.addr t) 8 ∧ ∀ i < 8, v.watch (rhs.addr t + BitVec.ofNat 64 i)
    rw [addr]
    exact here.regionOperand entered past pre.sourceBounded pre.sourceAllocated source (by omega)
  have keep1 := keep base p1 start (by exact preserves1191f0)
  have offset {tick r p k} (pos : positions tick)
      (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch
        initial (runnerRAM v) e.after tick r p k) (pc : BitVec 64) :
      (AddrMode.sib 7 (some 1) 3 .none).addr r pc = s.regValue .rdi + BitVec.ofNat 64 (8*index) :=
    indexed_address (base := 7) (t := r) ((pos 7 (by simp) here).trans loop.rdi) ((pos 1 (by simp) here).trans loop.rcx) bound pc
  have p2 : BodyAt w key v (j+2) 0x1191f8 live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src lhs
      (forWrapper image (fun tbl => lhs.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p1
    intro r p k here
    have addr : lhs.addr r = s.regValue .rdi + BitVec.ofNat 64 (8*index) := offset keep1 here _
    change MemReadable r (lhs.addr r) 8 ∧ ∀ i < 8, v.watch (lhs.addr r + BitVec.ofNat 64 i)
    rw [addr]
    exact here.regionOperand entered (by omega) pre.outputBounded pre.outputAllocated output (by omega)
  have p3 : BodyAt w key v (j+3) 0x1191fa GuardOp.live := p2.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  have p4 : BodyAt w key v (j+4) 0x1191fe GuardOp.live := p3.guard key v rc ep call machine valid fp src (op := .cmov64 5 9 8)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have keep2 := keep p1 p2 keep1 (by exact preserves1191f4)
  have keep3 := keep p2 p3 keep2 (by exact preserves1191f8)
  have keep4 := keep p3 p4 keep3 (by exact preserves1191fa)
  have p5 : BodyAt w key v (j+5) 0x119202 GuardOp.live := by
    apply p4.advance src
    intro r p k here i
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr : dst.addr r = s.regValue .rdi + BitVec.ofNat 64 (8*index) := offset keep4 here _
    have data := (here.regionOperand entered (by omega) pre.outputBounded pre.outputAllocated output
      (offset := 8*index) (bytes := 8) (by omega)).1
    have write : DataWritable r (dst.addr r) 8 := addr ▸
      ⟨data.low,data.mem,PageTableEntriesApart.of_frames (output_tables pre (by omega) (by decide))⟩
    have rd := p4.paired.2 here
    have ready : KeyReady (ScalarStore.Incoming dst.op GuardOp.live) r p k :=
      ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f h.1,fun f h => rd.shadowFlags f h.1⟩
    obtain ⟨a,q,z,owned,ready,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here
      (forWrapper image (fun tbl => dst.Registered tbl) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl))
      (cur.fullCPU.rip.symm.trans (p4.rip here)) ready rfl rfl (by simp [ScalarStore.Live]) write (fun a hit => by
        obtain ⟨i,hi,rfl⟩ := hit
        rw [addr,BitVec.add_assoc,←BitVec.ofNat_add]
        exact inside _ (output_contains pre (by change i < 8 at hi; omega))) i
    exact ⟨a,q,z,owned,ready,held.rip⟩
  have keep5 := keep p4 p5 keep4 preserves1191fe
  have stack : StackAt (w := w) (key := key) v s (j+5) 0x119202 GuardOp.live 72 :=
    ⟨p5,fun here => (keep5 4 (by simp) here).trans loop.rsp⟩
  have inc : RegisterEffect.DeadBlock table 1 0x119202 0x119205 :=
    .last (RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)
  have p6 := StackAt.deadBlock key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.DeadBlock tbl 1 0x119202 0x119205) inc) stack
  have p7 : BodyAt w key v (j+7) 0x119208 GuardOp.live := p6.atPC.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  exact ⟨u,eight,next,ipU,p7.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 (-26))
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,toT.trans eight,ipU⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
