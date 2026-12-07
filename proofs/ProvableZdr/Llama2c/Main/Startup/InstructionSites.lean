import ProvableZdr.Llama2c.Main.Startup.InstructionFetch

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 16000

/-- The offsets table returns zero for a missing index. Including it covers
    the exact lookup in Thread.pc for every block and instruction index. -/
noncomputable def checked (e : Entry KernelData) (skip : List (BitVec 64) := []) : Bool :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    let pc := e.place.base+BitVec.ofNat 64 off
    skip.contains pc || (decide (0x401000≤pc.toNat ∧ pc.toNat+15≤0x401000+69718) && ordinary pc)

theorem allowedAtEntry {x : State Img.image} {tid t e skip}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (entry : Img.image.entry t.fn=some e)
    (table : checked e skip=true) (active : (LinuxUser.Machine.ThreadContext.capture x.machine).RIP∉skip) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  let j := e.fn.code.firsts.get t.label+t.index
  have pc : Thread.pc Img.image t=some (e.place.pc e.fn.code j) := by
    simp only [Thread.pc,Thread.nextAddr,entry,Option.map_some]; rfl
  have rip := Option.some.inj ((fetch ag run).1.symm.trans pc)
  rw [rip] at active
  have mem : e.fn.code.offsets.get j∈0::Linux.Decode.tableVals e.fn.code.offsets :=
    (List.mem_cons).mpr (Linux.Decode.get_mem_vals _ _)
  have good := List.all_eq_true.mp table _ mem
  change (skip.contains (e.place.pc e.fn.code j) || (decide (_ ∧ _) && ordinary (e.place.pc e.fn.code j)))=true at good
  rw [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at good
  obtain ⟨size,form⟩ := good.resolve_left active
  obtain ⟨lo,hi⟩ := of_decide_eq_true size
  exact allowed ag run pc lo hi form

/-- Evaluate the static form selector with the equivalent linear list search
    for the form name. This keeps the kernel evaluation within the build cap. -/
macro "decode_sites" : tactic => `(tactic|
  (delta checked ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

private theorem joinChecks {α} {xs : List α} {p : α → Bool} {n : Nat}
    (front : (xs.take n).all p=true) (back : (xs.drop n).all p=true) : xs.all p=true := by
  have together : ((xs.take n)++(xs.drop n)).all p=true := by rw [List.all_append,front,back]; rfl
  simpa only [List.take_append_drop] using together

macro "decode_site_part" : tactic => `(tactic|
  (delta ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

/-- Check larger offset tables in groups of 96 instruction windows. -/
macro "decode_long_sites" : tactic => `(tactic|
  (delta checked
   iterate 8
     (refine joinChecks (n:=96) ?_ ?_
      · decode_site_part)
   decode_site_part))

end ProvableZdr.Llama2c.Main.Startup.Instruction
