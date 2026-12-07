import ProvableZdr.Llama2c.ReadCheckpoint.ExitResources
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedLayout
import ProvableZdr.Llama2c.Calls.HeapHere
import ProvableZdr.Llama2c.ReadCheckpoint.DiagnosticFile

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng
open ProvableZdr.Llama2c.Exit.History

/-- Shutdown only compares live FILEs with the two hook words and its
    1024-byte scratch range. When the heap FILE list is empty these
    disjointness obligations disappear. -/
theorem physicalExitFootprint {caller : Call} {files : List OpenFileSlot} {above}
    (w : Window caller.mem caller.rsp 2208 above) (bottom : 0x419000≤caller.rsp.toNat-2208)
    (fs : word caller.args 53=0x418078)
    (tls : Readable caller.mem 0x418078 8 ∧ memLoad caller.mem 0x418078 64=0x418078)
    (cells : ExitCells caller.mem)
    (gap : ∀ f∈files, ∀ z∈[(0x417328,4),(Crt.Dtor.completed,1),exitStack caller],
      NumDisjoint z (f.ptr,Musl.Stdio.fileBytes))
    (fileLow : ∀ f ∈ files, f.ptr.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit) :
    (∃ c : Musl.ExitCall, c.args = caller.args ∧ c.mem = caller.mem ∧ Exit.Entry c ∧
      Exit.History.Geometry files c) ∧ StackApart caller.mem files [exitStack caller] := by
  let c : Musl.ExitCall := ⟨caller.args,caller.mem,0x418078,[Img.link "__do_global_dtors_aux"],
      ⟨16,[(Crt.Dtor.completed,1)],[(Crt.Dtor.weakSlot,0)]⟩,⟨fun _ => 0,fun _ n => n⟩⟩
  have depth := w.low
  have upper := w.high
  have stackAway (p : Ptr) (n k : Nat) (stop : p.toNat+n≤0x419000) (size : k≤2208) (bytes : Nat) (fit : bytes≤k) :
      Apart caller.mem p n (c.rsp-BitVec.ofNat 64 k) bytes := by
    apply w.injective.apart (Nat.le_trans stop (by decide)) (w.readAt size (Nat.le_trans fit (Nat.le_add_right _ _))).1
    left; change p.toNat+n≤(caller.rsp-BitVec.ofNat 64 k).toNat
    rw [w.at_ size]; omega
  have table {p : Ptr} (member : p=Crt.FiniArray.first ∨ p=Crt.Dtor.weakSlot) :
      ∀ r∈writes c, Apart caller.mem p 8 r.1 r.2 := by
    intro r hr
    simp only [writes,exitLockAddress,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact stackAway p 8 64 (by rcases member with rfl|rfl <;> decide) (by decide) 64 (by decide)
    all_goals rcases member with rfl|rfl <;> apply w.injective.apart <;> first | (unfold NumDisjoint; decide +kernel) | decide +kernel
  let fixed : List Range := [(0x417328,4),(Crt.Dtor.completed,1)]
  have nums : ∀ r∈Refill.globalWords, ∀ z∈fixed, NumDisjoint (r.1,r.2/8) z := by unfold NumDisjoint; decide +kernel
  have statics : ∀ p∈[stdin,stdout,stderr], ∀ z∈fixed, NumDisjoint (p,Musl.Stdio.fileBytes) z := by
    intro p hp z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hp with rfl|rfl|rfl <;> rcases hz with rfl|rfl <;> unfold NumDisjoint <;> decide
  have small : ∀ z∈fixed, z.1.toNat+z.2≤Memory.userLimit := by decide +kernel
  have stdLimit : ∀ p∈[stdin,stdout,stderr], p.toNat+Musl.Stdio.fileBytes≤0x418008 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have classified {p} (rep : Musl.Stdio.Exit.Represented files p) : p∈[stdin,stdout,stderr] ∨ ∃ f∈files, f.ptr=p := by
    rcases rep with rfl|rfl|rfl|heap
    all_goals first | exact .inr heap | exact .inl (by simp)
  have globalLow (r : Ptr×Nat) (hr : r∈Refill.globalWords) := (globalWords_in r hr).2
  have io : StackApart c.mem files fixed := by
    refine ⟨fun r hr z hz => w.injective.apart (Nat.le_trans (globalLow r hr) (by decide)) (small z hz) (nums r hr z hz),?_⟩
    intro p rep z hz
    rcases classified rep with stat|⟨f,member,rfl⟩
    · exact w.injective.apart (Nat.le_trans (stdLimit _ stat) (by decide)) (small z hz) (statics _ stat z hz)
    · exact w.injective.apart (fileLow f member) (small z hz) (gap f member z (List.mem_append_left [(exitStack caller)] hz)).symm
  have tid : c.tid≠0 := cells.tid.2
  have entry : ProvableZdr.Llama2c.Exit.Entry c := by
    refine ⟨?_,by change Readable _ (word caller.args 53) 8 ∧ memLoad _ (word caller.args 53) 64=0x418078; rw [fs]; exact tls,⟨cells.tid.1,tid⟩,cells.lock,?_,?_⟩
    · intro z member; rcases List.mem_cons.mp member with rfl|tail
      · exact ⟨w.readAt (k:=8) (by decide) (by omega),w.writeAt (k:=8) (n:=8) (by decide) (by decide)⟩
      · obtain rfl := List.mem_singleton.mp tail
        exact ⟨w.readAt (k:=16) (by decide) (by omega),w.writeAt (k:=16) (n:=8) (by decide) (by decide)⟩
    · change lockAddr.toNat/64=(lockAddr.toNat+4-1)/64; rw [exitLockAddress]; decide
    · intro p member z hz
      obtain rfl := List.mem_singleton.mp hz
      apply stackAway p 8 8 _ (by decide) 8 (by decide)
      change p∈[word caller.args 53,0x418078+0x30,lockAddr] at member
      rw [fs] at member
      rw [exitLockAddress] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl <;> decide +kernel
  have geometry : Geometry files c := by
    refine ⟨?_,cells.globals,table (.inl rfl),table (.inr rfl),stackAway _ 1 64 (by decide) (by decide) 64 (by decide),by rw [exitLockAddress]; exact io,cells.process⟩
    intro i j ne
    apply w.apartAt (k:=16+8*i.val) (k':=16+8*j.val) <;> have := i.isLt <;> have := j.isLt <;> first | omega | exact False.elim (ne (Fin.ext (by omega)))
  refine ⟨⟨c,rfl,rfl,entry,geometry⟩,⟨?_,?_⟩⟩
  · intro r hr z hz; obtain rfl := List.mem_singleton.mp hz
    exact stackAway _ _ 1024 (Nat.le_trans (globalLow r hr) (by decide)) (by decide) 1024 (by decide)
  · intro p rep z hz; obtain rfl := List.mem_singleton.mp hz
    rcases classified rep with stat|⟨f,member,rfl⟩
    · exact stackAway _ _ 1024 (Nat.le_trans (stdLimit _ stat) (by decide)) (by decide) 1024 (by decide)
    · exact w.injective.apart (fileLow f member) (w.readAt (k:=1024) (n:=1024) (by decide) (by omega)).1
        (gap f member (exitStack caller) (by simp)).symm

/-- Apply the physical shutdown footprint to the legacy stdio invariant. -/
theorem exitFootprint {x : ExitCtx} {above}
    (w : Window x.caller.mem x.caller.rsp 2208 above) (bottom : 0x419000≤x.caller.rsp.toNat-2208)
    (fs : word x.caller.args 53=0x418078)
    (tls : Readable x.caller.mem 0x418078 8 ∧ memLoad x.caller.mem 0x418078 64=0x418078)
    (cells : ExitCells x.caller.mem)
    (gap : ∀ f∈x.files, ∀ z∈[(0x417328,4),(Crt.Dtor.completed,1),exitStack x.caller],
      NumDisjoint z (f.ptr,Musl.Stdio.fileBytes))
    (inv : StdioInv x.session (FileHeap.owns x.heap) x.files x.phase x.caller.mem) :
    ExitEntryAt x ∧ StackApart x.caller.mem x.files [exitStack x.caller] :=
  physicalExitFootprint w bottom fs tls cells gap fun f h => (inv.heapFiles f h).2.2.1.readable.1

/-- The physical shutdown footprint of exit(1), including its seven
    disjoint hook slots and the lock and completion flag in .bss. -/
theorem exitLayout {x : ExitCtx} {E tp above}
    (w : Window x.caller.mem x.caller.rsp 2208 above)
    (g : StdioLayout E tp x.caller.rsp 2208 above)
    (fs : word x.caller.args 53=tp) (tls : ErrnoOk E x.caller.mem tp)
    (cells : ExitCells x.caller.mem)
    (gap : ∀ f∈x.files, ∀ p n, FileHeap.Foreign E p n → NumDisjoint (p,n) (f.ptr,Musl.Stdio.fileBytes))
    (inv : StdioInv x.session (FileHeap.owns x.heap) x.files x.phase x.caller.mem) :
    ExitEntryAt x ∧ StackApart x.caller.mem x.files [exitStack x.caller] := by
  obtain rfl := g.tpEq
  apply exitFootprint w g.stackBase fs ⟨tls.1,tls.2.1⟩ cells _ inv
  intro f member z hz
  apply gap f member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨_,g.dataSeg,by decide,by decide⟩
  · exact ⟨_,g.dataSeg,by decide,by decide⟩
  · have sub := HeapHere.within w (show InWindow x.caller.rsp 2208 above (exitStack x.caller) from
        ⟨1024,by decide,by change 1024≤1024+above; omega,rfl⟩)
    obtain ⟨r,inside,lo,hi⟩ := g.stackForeign
    exact ⟨r,inside,Nat.le_trans lo sub.1,Nat.le_trans sub.2 hi⟩

end ProvableZdr.Llama2c.ReadCheckpoint
