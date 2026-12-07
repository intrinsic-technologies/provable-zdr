import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The AS and DATA stores read the full immediate from the preceding MOVABS. -/
theorem movabs {s u tid p i es} (c : LimitCall) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (atMove : (c = .addressSpace ∧ s.RIP.toNat = 0x404594) ∨
      (c = .data ∧ s.RIP.toNat = 0x4045c9)) (step : Engine.step P s (.run i) = .next u es) :
    word c u = BitVec.ofNat 64 (value c) ∧ u.RIP.toNat = c.storePc false := by
  let runAt (a : Nat) (site : PostBodySite a) (atSite : postBody? a = some site)
      (position : s.RIP.toNat = a) := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) position
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) atSite path ref position)
  rcases atMove with ⟨rfl,pc⟩ | ⟨rfl,pc⟩
  · let row := (postBody? 0x404594).get (by rfl)
    obtain ⟨_,ran,_,ip,eff,_,_⟩ := runAt _ row rfl pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact ⟨eff.writes,congrArg BitVec.toNat ip⟩
  · let dataRow := (postBody? 0x4045c9).get (by rfl)
    obtain ⟨_,ran,_,ip,eff,_,_⟩ := runAt _ dataRow rfl pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact ⟨eff.writes,congrArg BitVec.toNat ip⟩

private theorem append_bytes {s tid a xs ys} (low : taskBytes s tid a xs)
    (high : taskBytes s tid (a + xs.length) ys) : taskBytes s tid a (xs ++ ys) := by
  intro n inside
  by_cases first : n < xs.length
  · rw [List.getElem_append_left first]
    exact low n first
  · rw [List.getElem_append_right (by omega : xs.length ≤ n)]
    simp only [List.length_append] at inside
    have eq : a + n = a + xs.length + (n - xs.length) := by omega
    rw [eq]
    exact high _ (by omega)

/-- The final store leaves the complete syscall ABI pair in the tracked child.
CORE writes the soft word last. The other four write the hard word last. -/
theorem pair_after_store {s u tid p i es} (c : LimitCall) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc true) (step : Engine.step P s (.run i) = .next u es)
    (reg : word c s = BitVec.ofNat 64 (value c))
    (first : taskBytes s tid (address c false).toNat (leBytes 8 (value c))) :
    taskBytes u tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c))) := by
  obtain ⟨last,_,other⟩ := stored_frame c true path held ref pc step
  have repr : (BitVec.ofNat 64 (value c)).toNat = value c := by cases c <;> rfl
  rw [reg,repr] at last
  have kept : taskBytes u tid (address c false).toNat (leBytes 8 (value c)) := by
    intro n inside
    exact (other ⟨n,by simpa only [leBytes,List.length_map,List.length_range] using inside⟩).trans
      (first n inside)
  cases c <;> first | exact append_bytes kept last | exact append_bytes last kept

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
