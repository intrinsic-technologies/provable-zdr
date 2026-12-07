import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadRange

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio
open Fgets (LineRoom)
open LinuxUserProofs.VM

/-- The deepest reader spill is 176 bytes below fgets's entry RSP.
    Everything else written on a successful fitting read lies in the input
    FILE, its static buffer or the 512-byte destination. -/
structure ReadAreas (c : Call) (p : Musl.Stdio.Ptr) (n : Nat) : Prop where
  room : Musl.Fmt.Region c.mem (c.rsp-176) 184
  stack : Apart c.mem p n (c.rsp-176) 184
  file : Apart c.mem p n stdin 232
  buffer : Apart c.mem p n ReadLine.buffer 1024
  dest : Apart c.mem p n (Fgets.dest c) 512

private theorem stackPart {c p n} (g : ReadAreas c p n) (d k : Nat)
    (depth : d≤176) (pos : 0<k) (length : k≤d+8) :
    Apart c.mem p n (c.rsp-BitVec.ofNat 64 d) k := by
  have addr : c.rsp-176+BitVec.ofNat 64 (176-d)=c.rsp-BitVec.ofNat 64 d := by
    rw [←BitVec.ofNat_sub_ofNat_of_le 176 d (by omega : d<2^64) depth]; bv_omega
  exact addr ▸ g.room.apartOut g.stack (176-d) k (by omega) pos

private theorem sliceApart {c p n} (g : ReadAreas c p n) (room : LineRoom c c.mem)
    {b : Fgets.Slice} (valid : b.valid) : Apart c.mem p n (b.ptr c) b.len := by
  have whole (ar : Fgets.Area) : Apart c.mem p n (ar.base c) ar.size := by
    cases ar with
    | dst => exact g.dest
    | file => exact g.file
    | saved i => exact stackPart g (8*i.val) 8 (by have := i.isLt; omega) (by decide) (by omega)
    | source =>
      exact g.buffer.sub (by decide) (by change ReadLine.buffer.toNat≤Fgets.first.toNat; decide)
        (by change Fgets.first.toNat+510≤ReadLine.buffer.toNat+1024; decide)
  have ptr := room.addr valid
  obtain ⟨_,bound⟩ := valid
  exact (whole b.area).sub (room.read b.area).1 (by omega) (by omega)

private theorem copied {a : Fgets.Prompt} {p n} (g : ReadAreas a.caller p n)
    (room : LineRoom a.caller a.caller.mem) (body : List UInt8) (fits : body.length≤510) :
    ∀ w∈outputWrites a.caller body, Apart a.caller.mem p n w.1 w.2 := by
  cases body with
  | nil =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · change Apart a.caller.mem p n (Fgets.dest a.caller) 1
      exact g.dest.sub (room.read .dst).1 (Nat.le_refl _) (by omega)
    · obtain rfl := List.mem_singleton.mp hw
      exact sliceApart g room (b:=Fgets.dstByte 1) (by decide)
  | cons h tail =>
    intro w hw
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    apply sliceApart g room
    have cap : tail.length≤509 := by simp at fits; omega
    rcases List.mem_append.mp hb with pre|post
    · exact (Fgets.preValid cap b pre).1
    · rcases List.mem_cons.mp post with rfl|other
      · decide
      · obtain rfl := List.mem_singleton.mp other
        exact ⟨by change 0<1; decide,by change tail.length+2+1≤512; omega⟩

private theorem readerBytes {a : Fgets.Prompt} {p n body inner v m reader}
    (g : ReadAreas a.caller p n) (fits : body.length≤510) (child : Fgets.Child a.caller inner)
    (after_ : Uflow.AfterToread inner v m) (r : Uflow.Reader inner m reader) :
    ∀ w∈(a.op body).writes reader, Apart reader.mem p n w.1 w.2 := by
  have innerSp : inner.rsp=a.caller.rsp-80 := child.sp
  have readerSp : reader.rsp=a.caller.rsp-112 := by rw [r.stack,Uflow.slot,innerSp]; bv_omega
  have view : Memory.space reader.mem=Memory.space a.caller.mem := by
    rw [r.memory,space_memStore,after_.frame.space,child.mem,(Fgets.called_frame a.caller).space]
  have scratch (d k : Nat) (hd : d≤176) (kpos : 0<k) (hk : k≤d+8) :=
    Apart.of_space' view (stackPart g d k hd kpos hk)
  have file : word reader.args 7=stdin := r.file.trans child.file
  intro w hw
  rcases List.mem_append.mp hw with spills|writes
  · obtain ⟨⟨i,src⟩,_,rfl⟩ := List.mem_map.mp spills
    change Apart reader.mem p n (reader.rsp-BitVec.ofNat 64 (8*i.val)) 8
    rw [readerSp,show a.caller.rsp-112-BitVec.ofNat 64 (8*i.val)=a.caller.rsp-BitVec.ofNat 64 (112+8*i.val) by
      rw [BitVec.ofNat_add]; bv_omega]
    exact scratch _ _ (by have := i.isLt; omega) (by decide) (by omega)
  · rcases List.mem_cons.mp writes with rfl|user
    · apply Apart.of_space' view
      exact g.buffer.sub (by decide) (Nat.le_refl _) (by change ReadLine.buffer.toNat+(body++[10]).length≤_; simp; omega)
    · rcases List.mem_cons.mp user with rfl|user
      · change Apart reader.mem p n (reader.rsp-64) 8
        rw [readerSp,show a.caller.rsp-112-64=a.caller.rsp-176 by bv_omega]
        exact scratch 176 8 (by decide) (by decide) (by decide)
      · rcases List.mem_cons.mp user with rfl|user
        · change Apart reader.mem p n (word reader.args 7+8) 16
          rw [file]; exact Apart.of_space' view (g.file.sub (by decide) (by decide) (by decide))
        · rcases List.mem_cons.mp user with rfl|user
          · change Apart reader.mem p n (word reader.args 7+8) 8
            rw [file]; exact Apart.of_space' view (g.file.sub (by decide) (by decide) (by decide))
          · obtain rfl := List.mem_singleton.mp user
            change Apart reader.mem p n (word reader.args 6+word reader.args 2-1) 1
            rw [r.dest,r.count,innerSp,show a.caller.rsp-80-9+1-1=a.caller.rsp-89 by bv_omega]
            exact scratch 89 1 (by decide) (by decide) (by decide)

/-- Disjointness from four explicit ranges suffices for arbitrary bytes kept
    through both fitting fgets paths, including the nested kernel read. -/
theorem ReadAreas.keeps {a : Fgets.Prompt} {p n body} (g : ReadAreas a.caller p n)
    (room : LineRoom a.caller a.caller.mem) (fits : body.length≤510) : KeepRange a body p n := by
  refine ⟨?_,?_,copied g room body fits⟩
  · intro w member
    obtain ⟨⟨i,src⟩,_,rfl⟩ := List.mem_map.mp member
    exact stackPart g (8*i.val) 8 (by have := i.isLt; omega) (by decide) (by omega)
  · intro inner child
    refine ⟨?_,fun v m after_ reader r => readerBytes g fits child after_ r⟩
    have view : Memory.space inner.mem=Memory.space a.caller.mem := child.mem ▸ (Fgets.called_frame a.caller).space
    have sp : inner.rsp=a.caller.rsp-80 := child.sp
    intro w member
    rcases List.mem_cons.mp member with rfl|rest
    · change Apart inner.mem p n (inner.rsp-8) 8
      rw [sp,show a.caller.rsp-80-8=a.caller.rsp-88 by bv_omega]
      exact Apart.of_space' view (stackPart g 88 8 (by decide) (by decide) (by decide))
    · rcases List.mem_cons.mp rest with rfl|rest
      · change Apart inner.mem p n (inner.rsp-32) 8
        rw [sp,show a.caller.rsp-80-32=a.caller.rsp-112 by bv_omega]
        exact Apart.of_space' view (stackPart g 112 8 (by decide) (by decide) (by decide))
      · rcases List.mem_cons.mp rest with rfl|rest
        · change Apart inner.mem p n (inner.rsp-40) 8
          rw [sp,show a.caller.rsp-80-40=a.caller.rsp-120 by bv_omega]
          exact Apart.of_space' view (stackPart g 120 8 (by decide) (by decide) (by decide))
        · obtain rfl := List.mem_singleton.mp rest
          exact child.file ▸ Apart.of_space' view g.file

end ProvableZdr.Llama2c.ChatLoop.Guide
