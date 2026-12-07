import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderList
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFile

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

abbrev SingleFileList (k : KernelData) (fp : Ptr) :=
  ListWords k ∧ Linked k 0 (memLoad k ListAdd.head 64) [⟨fp,.checkpoint⟩]

private theorem globalRange (w : Range) (mem : w ∈ listGlobals) :
    dataBase ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ dataBase+dataLen := by
  have bounds : ∀ w ∈ listGlobals, dataBase ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ dataBase+dataLen := by decide +kernel
  exact bounds w mem

theorem SingleFileList.move {k m fp} (h : SingleFileList k fp) (view : Memory.space m = Memory.space k)
    (words : ∀ a bits, (a,bits/8) ∈ listGlobals → Readable k a (bits/8) → memLoad m a bits = memLoad k a bits)
    (fields : ∀ off ∈ [104,112], field m fp off 64 = field k fp off 64) : SingleFileList m fp := by
  obtain ⟨old,head,prev,next⟩ := h
  exact ⟨⟨⟨Musl.Stdio.Exit.readableOfSpace view old.need.1,(words _ 8 (by decide) old.need.1).trans old.need.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view old.lock.1,(words _ 32 (by decide) old.lock.1).trans old.lock.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view old.head.1,Musl.Stdio.Exit.writableOfSpace view old.head.2⟩⟩,
    (words _ 64 (by decide) old.head.1).trans head,(fields 104 (by decide)).trans prev,(fields 112 (by decide)).trans next⟩

theorem SingleFileList.fread {c above initial id pages body pos o rs} (h : SingleFileList c.mem (Fread.fp c))
    (it : TimerItem c above initial id pages body pos) (post : Fread.Timer.regularSpec.post c o rs)
    (errno : Musl.errnoSlotOf c.args c.mem = 0x4180ac) : SingleFileList o.store (Fread.fp c) := by
  apply h.move (it.returnedState post).view _ (it.linkAtReturn errno post)
  intro a bits member rd
  exact it.staticLoad post rd (globalRange _ member) (errno ▸ by decide)

/-- Geometry of the one checkpoint FILE and the reader stack; every operation
    between the last fread and the fclose push leaves the selected mappings intact. -/
structure ListGeometry (k : KernelData) (fp sp : Ptr) : Prop where
  window : Window k sp 2208 488
  access : FileAccess k fp
  floor : dataBase+dataLen ≤ sp.toNat-2208
  stack : NumDisjoint (fp,Musl.Stdio.fileBytes) (windowRange sp 2208 488)
  statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (fp,Musl.Stdio.fileBytes)

theorem ListGeometry.item {c initial id pages body pos} (it : TimerItem c 488 initial id pages body pos) :
    ListGeometry c.mem (Fread.fp c) c.rsp := by
  have part : Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
  exact ⟨it.room.window,fileAccessOf it.state.file it.room.window.injective,it.below,
    NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩ it.room.offStack,
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part it.statics⟩

theorem ListGeometry.view {k m fp sp} (g : ListGeometry k fp sp) (view : Memory.space m = Memory.space k) :
    ListGeometry m fp sp := ⟨g.window.of_space view,WriteRequest.fileAccessOfSpace g.access view,g.floor,g.stack,g.statics⟩

private theorem ListGeometry.out {k fp sp} (g : ListGeometry k fp sp) {x : Range}
    (hx : x ∈ listGlobals) : Outside sp 2208 488 x.1 x.2 :=
  ⟨Nat.le_trans (globalRange _ hx).2 (by decide),.inl (Nat.le_trans (globalRange _ hx).2 g.floor)⟩

theorem SingleFileList.seek {a o rs} (h : SingleFileList a.caller.mem (Fseek.fp a.caller))
    (ready : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs)
    (geo : ListGeometry a.caller.mem (Fseek.fp a.caller) a.caller.rsp) : SingleFileList o.store (Fseek.fp a.caller) := by
  apply h.move (TimerReader.seekOffset ready post).view _ (TimerReader.seekFields ready post).2
  intro g bits mem rd
  have limits := globalRange _ mem
  apply (TimerReader.fseekSurvives ready post).load (Basic.Frame.Mapped.of_readable rd)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact geo.window.outApart (geo.out mem) ⟨32,by decide,by dsimp; omega,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact geo.window.injective.apart rd.1 ready.rep.readable.1
      (NumDisjoint.within (show Within (g,bits/8) (BitVec.ofNat 64 dataBase,dataLen) from limits) ⟨Nat.le_refl _,Nat.le_refl _⟩ geo.statics)

theorem SingleFileList.tell {a o rs} (h : SingleFileList a.caller.mem (Ftell.fp a.caller))
    (ready : Ftell.Public.Timer.Ready a) (post : Ftell.Public.Timer.Post a o rs)
    (geo : ListGeometry a.caller.mem (Ftell.fp a.caller) a.caller.rsp) :
    SingleFileList o.store (Ftell.fp a.caller) := by
  apply h.move (TimerReader.tellOffset post).view
  · intro g bits mem rd
    apply (TimerReader.ftellSurvives ready post).load (Basic.Frame.Mapped.of_readable rd)
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact geo.window.outApart (geo.out mem) ⟨24,by decide,by dsimp; omega,rfl⟩
  · intro off member
    have bound : off = 104 ∨ off = 112 := by simpa using member
    exact TimerReader.tellField ready post off 64 (by rcases bound with rfl|rfl <;> decide) (by decide)

/-- The intermediate reader stores either write into the same stack window or
    update the separate global group-size word. Both preserve the singleton. -/
theorem SingleFileList.stores {k m fp sp ws} (h : SingleFileList k fp)
    (geo : ListGeometry k fp sp) (frame : KeptBytes k m ws)
    (where_ : ∀ x ∈ ws, Within x (windowRange sp 2208 488) ∨ x = (0x417324,4)) : SingleFileList m fp := by
  let win := geo.window
  have data : Within ((0x417324 : Ptr),4) (BitVec.ofNat 64 dataBase,dataLen) := by unfold Within; decide
  have group : NumDisjoint (fp,Musl.Stdio.fileBytes) ((0x417324 : Ptr),4) :=
    (NumDisjoint.within data ⟨Nat.le_refl _,Nat.le_refl _⟩ geo.statics).symm
  have stack : NumDisjoint (fp,Musl.Stdio.fileBytes) (windowRange sp 2208 488) :=
    geo.stack
  have low {x : Range} (inside : Within x (windowRange sp 2208 488)) : x.1.toNat + x.2 ≤ Memory.userLimit := by
    have top := inside.2; rw [win.base] at top
    change x.1.toNat+x.2 ≤ sp.toNat-2208+(2208+488) at top
    have := win.high; have := win.low; omega
  have static {g bits} (member : (g,bits/8) ∈ listGlobals) (rd : Readable k g (bits/8)) :
      memLoad m g bits = memLoad k g bits := by
    apply frame.load rd.1
    intro x hx
    rcases where_ x hx with inside|rfl
    · apply win.injective.apart rd.1 (low inside)
      left
      have start := inside.1
      rw [win.base] at start
      exact Nat.le_trans (globalRange _ member).2 (Nat.le_trans geo.floor start)
    · have apart : ∀ y ∈ listGlobals, NumDisjoint y ((0x417324 : Ptr),4) := by unfold NumDisjoint; decide +kernel
      exact win.injective.apart rd.1 (by decide : (0x417324 : Ptr).toNat + 4 ≤ Memory.userLimit) (apart _ member)
  apply h.move frame.space (fun _ _ => static)
  intro off member
  have choice : off = 104 ∨ off = 112 := by simpa using member
  have bound : off+8 ≤ Musl.Stdio.fileBytes := by rcases choice with rfl|rfl <;> decide
  have addr := toNat_add_ofNat geo.access.read.1 (i:=off) (by change off < 232; change off+8 ≤ 232 at bound; omega)
  have sub : Within (fp+BitVec.ofNat 64 off,8) (fp,Musl.Stdio.fileBytes) := by
    unfold Within; dsimp only; rw [addr]; omega
  apply frame.load (geo.access.readAt off 8 bound (by decide)).1
  intro x hx; rcases where_ x hx with inside|rfl
  · exact win.injective.apart (by rw [addr]; have := geo.access.read.1; omega) (low inside) (NumDisjoint.within sub inside stack)
  · exact win.injective.apart (by rw [addr]; have := geo.access.read.1; omega)
      (by decide : (0x417324 : Ptr).toNat+4 ≤ Memory.userLimit) (NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ group)

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
