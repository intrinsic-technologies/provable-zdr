import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenGrowth
import LinuxUserProofs.Process.MappingFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

abbrev pathBytes : List UInt8 := [47, 101, 110, 103, 105, 110, 101]
abbrev pathAddress : Nat := 0x407105

/-- The backing of the single page containing all eight bytes. A page newly
allocated by growth reads zero, so it cannot produce a different pathname. -/
def PathPage (k : KernelData) (sid : AddressSpaceId) : Prop :=
  ∃ sp pb, k.space? sid = some sp ∧ (sp.pages[0x407]?).bind (·.backing) = some pb ∧
    pb < k.backing.nextPage ∧
    (k.backing.read pb 0x105 = 0 ∨
      ∀ i : Fin 8, k.backing.read pb (0x105+i.val) = (pathBytes ++ [0])[i.val])

theorem PathPage.grow {k sid} (old : PathPage k sid) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    PathPage (StackGrowth.grow k id start count perm kind) sid := by
  obtain ⟨sp,pb,atSp,page,low,bytes⟩ := old
  let g := StackGrowth.grow k id start count perm kind
  have bound : g.backing.nextPage = k.backing.nextPage + count := VM.stackGrowth_nextPage ..
  have keep : g.backing.read pb 0x105 = 0 ∨
      ∀ i : Fin 8, g.backing.read pb (0x105+i.val) = (pathBytes ++ [0])[i.val] := by
    rcases bytes with nul | literal
    · exact .inl ((VM.stackGrowth_read_below k id start count pb 0x105 perm kind low (by decide)).trans nul)
    · exact .inr fun i => (VM.stackGrowth_read_below k id start count pb _ perm kind low
        (show 0x105+i.val < 4096 by omega)).trans (literal i)
  by_cases eqId : id = sid
  · subst sid
    obtain ⟨grown,atG,mapped⟩ := VM.stackGrowth_pages k id sp atSp start count perm kind
    by_cases empty : count = 0
    · subst count
      exact ⟨sp,pb,by simpa [StackGrowth.grow] using atSp,page,show pb < g.backing.nextPage by rw [bound]; exact Nat.lt_of_lt_of_le low (Nat.le_add_right ..),keep⟩
    · unfold AddressSpace.mapPages at mapped
      by_cases inside : start ≤ 0x407 ∧ 0x407 < start+count
      · let fresh := k.backing.nextPage + (0x407-start)
        refine ⟨grown,fresh,atG,?_,?_,.inl ?_⟩
        · rw [mapped,VM.mapRegion_pages _ _ _ _ empty]; simp only [inside]; rfl
        · change fresh < g.backing.nextPage
          rw [bound]; exact Nat.add_lt_add_left (show 0x407-start < count by omega) _
        · rw [VM.stackGrowth_backing _ _ _ _ _ _ empty]
          exact VM.read_clearPages_inside _ _ _ _ _ (by decide) (by dsimp [fresh]; omega)
      · refine ⟨grown,pb,atG,?_,?_,keep⟩
        · rw [mapped,VM.mapRegion_pages _ _ _ _ empty]; simpa only [inside,↓reduceIte] using page
        · change pb < g.backing.nextPage; rw [bound]; exact Nat.lt_of_lt_of_le low (Nat.le_add_right ..)
  · have peer : g.space? sid = k.space? sid := by
      dsimp only [g]; unfold StackGrowth.grow; split
      · rfl
      · rw [TwoProcessFrame.modifySpace_peer _ eqId _]
        exact TwoProcessFrame.modifySpace_peer _ eqId _
    exact ⟨sp,pb,peer.trans atSp,page,show pb < g.backing.nextPage by rw [bound]; exact Nat.lt_of_lt_of_le low (Nat.le_add_right ..),keep⟩

/-- Resolve a successful read to its actual physical page. -/
theorem backing_of_read {sp : AddressSpace} {bs : BackingStore} {addr b}
    (read : sp.readByte? bs .read addr = some b) :
    ∃ pb, (sp.pages[addr / BackingStore.pageSize]?).bind (·.backing) = some pb ∧
      bs.read pb (addr % BackingStore.pageSize) = b := by
  cases row : sp.mappingAt? addr with
  | none => simp [AddressSpace.readByte?,AddressSpace.resolve,row] at read
  | some m =>
    cases back : m.backing with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,row,back] at read
    | some pb =>
      have loc : LinuxUserProofs.Memory.location sp addr = some (pb, addr % BackingStore.pageSize) := by
        simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,row,back]
      refine ⟨pb,VM.location_backing_page loc,?_⟩
      simp [AddressSpace.readByte?,AddressSpace.resolve,row,back] at read
      exact read.2

private theorem copy_literal {sp : AddressSpace} {bs : BackingStore} {a : Nat} {want : List UInt8}
    (small : want.length < pathMax) (nz : ∀ v ∈ want, v ≠ 0)
    (bytes : ∀ i (hi : i < (want ++ [0]).length) v,
      sp.readByte? bs .read (a+i) = some v → v = (want ++ [0])[i])
    {path : List UInt8} (allocation : CopyPathAllocation)
    (copied : copyPath sp bs a allocation = .copied path) : path = want := by
  let f := privconst% LinuxUser.Syscalls.Files.PathCopy LinuxUser.Syscalls.Files.copyStringLoop
  have next (n off acc) : f sp bs a (n+1) off acc =
      (if !AddressSpace.isUserAddress (a+off) then .error .badAddress else
       match sp.readByte? bs .read (a+off) with
       | none => .error .badAddress
       | some b => if b = 0 then .copied acc.reverse else f sp bs a n (off+1) (b::acc)) := rfl
  have loop (xs : List UInt8) (fuel off : Nat) (acc : List UInt8)
      (size : xs.length < fuel) (clean : ∀ v ∈ xs, v ≠ 0)
      (literal : ∀ i (hi : i < (xs ++ [0]).length) v,
        sp.readByte? bs .read (a+(off+i)) = some v → v = (xs ++ [0])[i])
      (hit : f sp bs a fuel off acc = .copied path) : path = acc.reverse ++ xs := by
    induction xs generalizing fuel off acc with
    | nil =>
      cases fuel with
      | zero => contradiction
      | succ n =>
        rw [next] at hit
        split at hit <;> try cases hit
        split at hit <;> try cases hit
        rename_i b atB
        have zero := literal 0 (by decide) b (by simpa using atB)
        change b = 0 at zero
        simpa [zero] using (show path = _ from by simpa [zero] using hit.symm)
    | cons b xs ih =>
      cases fuel with
      | zero => contradiction
      | succ n =>
        rw [next] at hit
        split at hit <;> try cases hit
        split at hit <;> try cases hit
        rename_i v atV
        have same : v = b := literal 0 (by simp) v (by simpa using atV)
        subst v
        have ne := clean b List.mem_cons_self
        simp only [ne,↓reduceIte] at hit
        have go := ih n (off+1) (b::acc) (by simpa using size)
          (fun v mem => clean v (List.mem_cons_of_mem _ mem))
          (fun i bound v observed => by
            have val := literal (i+1) (by simpa using bound) v (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using observed)
            exact val) hit
        simpa [List.reverse_cons,List.append_assoc] using go
  cases allocation with
  | outOfMemory => cases copied
  | available =>
    unfold copyPath at copied
    cases copiedString : copyString sp bs a pathMax with
    | error err => rw [copiedString] at copied; cases copied
    | copied actual =>
      cases actual with
      | nil => rw [copiedString] at copied; cases copied
      | cons v vs =>
        rw [copiedString] at copied
        cases copied
        exact loop want pathMax 0 [] small nz (by simpa using bytes) copiedString

theorem PathPage.copied {k sid} (page : PathPage k sid) {sp}
    (atSp : k.space? sid = some sp) (allocation : CopyPathAllocation) {path}
    (copied : copyPath sp k.backing pathAddress allocation = .copied path) : path = pathBytes := by
  obtain ⟨_,pb,found,cell,_,shape⟩ := page
  cases Option.some.inj (found.symm.trans atSp)
  have read (i : Fin 8) (v : UInt8)
      (byte : sp.readByte? k.backing .read (pathAddress+i.val) = some v) :
      v = k.backing.read pb (0x105+i.val) := by
    obtain ⟨p,loc,value⟩ := backing_of_read byte
    have pageNo : (pathAddress+i.val)/BackingStore.pageSize = 0x407 := by change (0x407105+i.val)/4096 = _; omega
    have offset : (pathAddress+i.val)%BackingStore.pageSize = 0x105+i.val := by change (0x407105+i.val)%4096 = _; omega
    rw [pageNo,cell] at loc
    cases Option.some.inj loc
    exact offset ▸ value.symm
  rcases shape with zero | literal
  · have emp : path = [] := copy_literal (want := []) (by decide) (by simp)
      (by
        intro i hi v got
        have eq : i = 0 := by simpa using hi
        subst i
        exact (read 0 v got).trans zero) allocation copied
    subst path
    cases allocation with
    | outOfMemory => cases copied
    | available =>
      cases h : copyString sp k.backing pathAddress pathMax with
      | error e => simp [copyPath,h] at copied
      | copied xs => cases xs <;> simp [copyPath,h] at copied
  · exact copy_literal (want := pathBytes) (by decide) (by decide)
      (fun i hi v got => (read ⟨i,hi⟩ v got).trans (literal ⟨i,hi⟩)) allocation copied

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
