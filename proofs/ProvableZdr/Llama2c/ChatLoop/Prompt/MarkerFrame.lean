import ProvableZdr.Llama2c.ChatLoop.Prompt.Marker
import ProvableZdr.Llama2c.ChatLoop.Prompt.UserWindow

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- Every marker read spill, including __stdio_read's normalizer return
    word, lies between fgets RSP−176 and its return address. The EOF flag
    and __toread fields belong to stdin. -/
theorem markerWordOfApart {a : Fgets.Marker} {p n}
    (room : Musl.Fmt.Region a.caller.mem (a.caller.rsp-176) 184)
    (scratch : Apart a.caller.mem p n (a.caller.rsp-176) 184)
    (file : Apart a.caller.mem p n stdin Musl.Stdio.fileBytes) : MarkerWord a p n := by
  have part (d : Nat) (hd : d≤176) : Apart a.caller.mem p n (a.caller.rsp-BitVec.ofNat 64 d) 8 := by
    have atDepth : a.caller.rsp-176+BitVec.ofNat 64 (176-d)=a.caller.rsp-BitVec.ofNat 64 d := by
      rw [← BitVec.ofNat_sub_ofNat_of_le 176 d (by omega : d<2^64) hd]; bv_omega
    exact atDepth ▸ room.apartOut scratch (176-d) 8 (by omega) (by decide)
  constructor
  · intro w hw
    obtain ⟨⟨i,src⟩,_,rfl⟩ := List.mem_map.mp hw
    exact part (8*i.val) (by have := i.isLt; omega)
  · intro inner child
    have view := child.mem ▸ (Fgets.called_frame a.caller).space
    have sp : inner.rsp=a.caller.rsp-80 := child.sp
    constructor
    · intro w hw
      simp only [Uflow.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · change Apart inner.mem p n (inner.rsp-8) 8
        rw [sp,show a.caller.rsp-80-8=a.caller.rsp-88 by bv_omega]
        exact Apart.of_space' view (part 88 (by decide))
      · change Apart inner.mem p n (inner.rsp-32) 8
        rw [sp,show a.caller.rsp-80-32=a.caller.rsp-112 by bv_omega]
        exact Apart.of_space' view (part 112 (by decide))
      · change Apart inner.mem p n (inner.rsp-40) 8
        rw [sp,show a.caller.rsp-80-40=a.caller.rsp-120 by bv_omega]
        exact Apart.of_space' view (part 120 (by decide))
      · exact child.file ▸ Apart.of_space' view file
    · intro v m after_ c r w hw
      have csp : c.rsp=a.caller.rsp-112 := by rw [r.stack,Uflow.slot,sp]; bv_omega
      have cv : Memory.space c.mem=Memory.space a.caller.mem := by
        rw [r.memory,space_memStore,after_.frame.space,view]
      rcases List.mem_append.mp hw with spill|tail
      · obtain ⟨⟨i,src⟩,_,rfl⟩ := List.mem_map.mp spill
        change Apart c.mem p n (c.rsp-BitVec.ofNat 64 (8*i.val)) 8
        rw [csp,show a.caller.rsp-112-BitVec.ofNat 64 (8*i.val)=a.caller.rsp-BitVec.ofNat 64 (112+8*i.val) by
          rw [BitVec.ofNat_add]; bv_omega]
        exact Apart.of_space' cv (part _ (by have := i.isLt; omega))
      · rcases List.mem_cons.mp tail with rfl|last
        · change Apart c.mem p n (c.rsp-64) 8
          rw [csp,show a.caller.rsp-112-64=a.caller.rsp-176 by bv_omega]
          exact Apart.of_space' cv (part 176 (by decide))
        · obtain rfl := List.mem_singleton.mp last
          exact Apart.of_space' cv (file.sub (by decide) (Nat.le_refl _) (by decide))

/-- The public marker's frame, including chat's own CALL push, expressed
    in the coordinates of the 3,648-byte formatter region. -/
theorem markerRange {a : Fgets.Marker} {v m p n} (args : ReadArgs .again v m a.caller)
    (room : Prompt.Room m (word v 4))
    (stack : Apart m p n (Prompt.base (word v 4)+BitVec.ofNat 64 1144) 184)
    (file : Apart m p n stdin Musl.Stdio.fileBytes) :
    MarkerWord a p n ∧ Apart m p n (word v 4-8) 8 := by
  have view : Memory.space a.caller.mem=Memory.space m := args.mem ▸ (readFrame .again v m).space
  have depth : a.caller.rsp-176=Prompt.base (word v 4)+BitVec.ofNat 64 1144 := by
    rw [args.rsp]; unfold Prompt.base; bv_omega
  have region := room.sub 1144 184 (by decide) (by decide)
  have last := region.apartOut stack 176 8 (by decide) (by decide)
  have push : Prompt.base (word v 4)+BitVec.ofNat 64 1144+BitVec.ofNat 64 176=word v 4-8 := by
    unfold Prompt.base; bv_omega
  exact ⟨markerWordOfApart (depth ▸ region.ofSpace view) (depth ▸ Apart.of_space' view stack)
    (Apart.of_space' view file),push ▸ last⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
