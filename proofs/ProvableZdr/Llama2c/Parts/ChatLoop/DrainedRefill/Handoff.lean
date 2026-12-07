import ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill.Route

namespace ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Musl.Stdio Llama2c.Calls Llama2c.ChatLoop Parts.Chat Parts.Chat.NativePrompt

private theorem timedByte {a b} (tm : TimersExpired a b) (x : Ptr) : memByte b x = memByte a x := by
  induction tm with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timedLoad {a b} (tm : TimersExpired a b) (x : Ptr) (n : Nat) : memLoad b x n = memLoad a x n :=
  memLoad_congr (fun _ _ => timedByte tm _)

theorem Preserved.timed {l entry H c m a b} (h : Preserved l entry H c m a) (tm : TimersExpired a b) :
    Preserved l entry H c m b := by
  refine ⟨h.persistent.afterTimers tm,Loop.stdioAfterTimers h.stdio tm,?_,(Guide.spentAfterTimers l tm).trans h.spent,
    (timedLoad tm _ 8).trans h.sentinel,fun x hx hs hd hi hb he => (timedByte tm x).trans (h.kept x hx hs hd hi hb he),
    tm.memory.1.trans h.space,?_⟩
  · have task := h.task
    clear h
    induction tm with
    | refl => exact task
    | expire _ _ _ _ _ ih => exact ih ⟨task.current,task.alone⟩
  · have fs := h.fs
    clear h
    induction tm with
    | refl => exact fs
    | expire _ _ _ _ _ ih => exact ih fs

theorem Null.timed {l entry H c m v phase o b} (h : Null l entry H c m v phase o) (tm : TimersExpired o.store b) :
    Null l entry H c m v phase {o with store := b} := by
  obtain ⟨consumed,result⟩ := h.result
  refine ⟨h.abi,h.flag,⟨consumed,?_⟩,h.mem.timed tm⟩
  cases result with
  | failed e split zero next => exact .failed e split zero (Guide.windowAfterTimers tm next)
  | line e split line returned next =>
    refine .line e split ⟨line.ok,line.room.ofSpace (congrArg (·.getD {}) tm.memory.1),?_⟩ returned (Guide.windowAfterTimers tm next)
    intro i hi; exact (timedLoad tm _ _).trans (line.bytes i hi)

theorem Byte.timed {l entry H c m v rem o b} (h : Byte l entry H c m v rem o) (tm : TimersExpired o.store b) :
    Byte l entry H c m v rem {o with store := b} := by
  refine ⟨h.value,h.flag,⟨?_,fun i hi => (timedLoad tm _ _).trans (h.frame.saved i hi),h.frame.low⟩,
    h.regs,h.pos,h.left,Guide.windowAfterTimers tm h.window,
    fun i hi => (timedByte tm _).trans (h.bytes i hi),h.mem.timed tm⟩
  intro i hi
  exact ⟨(h.frame.read i hi).1,Accessible.of_space' (congrArg (·.getD {}) tm.memory.1) (h.frame.read i hi).2⟩

set_option maxRecDepth 12000 in
theorem Preserved.mark {l ds H visits p x q y c dstOff} (first : Mark l ds H visits p x)
    (cur : Cursor l ds H visits q y) (g : FgetsGeom (atPrefix l ds) c dstOff)
    (h : Preserved l (atPrefix l ds) H c x.machine.external y.machine.external) :
    Mark l ds H visits q y := by
  let entry := atPrefix l ds
  have per := first.persistent
  have sp := g.sp48_bounds per
  have dst := g.dest_bounds per
  have low := per.window.low
  have high := per.window.high
  have hi := g.hDstHi
  have dn : (Musl.Stdio.Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact per.window.at_ (by omega)
  have sn : (mainBase entry + 384).toNat = (mainBase entry + 968).toNat - 584 := by
    rw [show mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 by bv_omega]
    exact per.window.at_ (by decide)
  change (c.rsp - 48).toNat = (mainBase entry + 968).toNat - 3408 ∧ _ at sp
  change _ ∧ (Musl.Stdio.Fgets.dest c).toNat + 512 ≤ (mainBase entry + 968).toNat - 2184 ∧ _ at dst
  change _ ≤ (mainBase entry + 968).toNat at low
  change (mainBase entry + 968).toNat + 56 ≤ _ at high
  have inv := first.machine ▸ first.paid.selected.1.inv
  have hs : (c.rsp - 48).toNat ≤ (mainBase entry + 968).toNat + 56 := by omega
  have hd : (mainBase entry + 968).toNat - 32712 ≤ (Musl.Stdio.Fgets.dest c).toNat ∧
      (Musl.Stdio.Fgets.dest c).toNat + 512 ≤ (mainBase entry + 968).toNat + 56 := by omega
  refine cur.mark h.persistent (h.kept.heapInv per inv h.space h.fs hs hd).1 ?_
  have eq := h.kept.loadAboveOutsideDest (a := mainBase entry + 384) (bits := 64) per sp.2.1
    (by omega) (by change _ + 8 ≤ _; omega) (.inr (by omega))
  change visits = 0 ↔ memLoad y.machine.external (mainBase entry + 384) 64 = 0
  rw [eq]; exact first.sorted

end ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
