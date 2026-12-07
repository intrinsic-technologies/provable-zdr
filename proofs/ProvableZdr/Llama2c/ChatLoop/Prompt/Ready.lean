import ProvableZdr.Llama2c.ChatLoop.Prompt.Sites
import ProvableZdr.Llama2c.ChatLoop.Prompt.Frame
import ProvableZdr.Llama2c.ChatLoop.Prompt.Tables
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFrame

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print
set_option maxRecDepth 15000

noncomputable def activation (s : Site) (v a : Regs) (m : KernelData) (sys user : Bytes) : PrintCall :=
  ⟨⟨a,memStore (filled s (word v 4) m) (word v 4-8) s.pc⟩,s.format,firstArg s sys user,user⟩

structure Sources (s : Site) (v : Regs) (m : KernelData) (sys user : Bytes) : Prop where
  sysLen : sys.length≤511
  userLen : user.length≤511
  sysText : s=.system → CString m (word v 4+144) sys
  userText : CString m (word v 4+656) user
  table : ∀ w∈tables, TableAt m w [] ∧ Apart m w.addr w.size (base (word v 4)) 3648
  df : v[22].get 1=0

theorem returnAddress {s v a m sys user} (room : Room m (word v 4)) (passed : Passed s v a) :
    (activation s v a m sys user).ret=s.pc := by
  let sp := word v 4
  have write := (room.ofSpace (filledSpace s sp m)).writeAt 1320 8 (by decide) (by decide)
  have addr : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
  rw [addr] at write
  change memLoad _ (word a 4) 64=s.pc
  rw [passed.rsp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ write

/-- The stack and string geometry B3's precise contract requires, at the
    activation just built by the hardware. -/
theorem ready {s v a m sys user} (e : Entry s v m) (passed : Passed s v a) (src : Sources s v m sys user) :
    SprintfEntry (activation s v a m sys user) := by
  let sp := word v 4
  let c := activation s v a m sys user
  let len := (s.format.render (firstArg s sys user) user).length+1
  have room : Room m sp := e.room
  change SprintfEntry c
  have frame : KeptBytes m c.mem (slots s sp++[(sp-8,8)]) := (filledFrame s sp m).trans (KeptBytes.store ..)
  have rsp : c.rsp=sp-8 := passed.rsp
  have scratchBase : (scratch c).1=base sp := by change c.rsp-1320=sp-1328; rw [rsp]; bv_omega
  have dest : (output c).1=sp+1168 := passed.dst
  have dstSize : (output c).2=len := rfl
  have fmt : word c.args 6=sp+96 := passed.fmt
  have fst : word c.args 2=atOff sp (firstOff s) := passed.first
  have last (h : s=.system) : word c.args 1=sp+656 := passed.second h
  have pos := toNat_add_ofNat room.read.1 (by decide : 1320<3648)
  have pushAt : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
  rw [pushAt] at pos
  have inUser := room.read.1
  have spBase : sp.toNat=(base sp).toNat+1328 := by
    have p := toNat_add_ofNat room.read.1 (by decide : 1328<3648)
    change (base sp+BitVec.ofNat 64 (1328+0)).toNat=_ at p
    rwa [offset sp 0,BitVec.add_zero] at p
  have idx {i : Nat} (h : i<2320) : (atOff sp i).toNat=sp.toNat+i := by
    have p := toNat_add_ofNat room.read.1 (by omega : 1328+i<3648)
    rw [offset] at p
    change (sp+BitVec.ofNat 64 i).toNat=sp.toNat+i; omega
  have nonzero {i : Nat} (h : i<2320) : atOff sp i≠0 := by
    intro z; have addr := idx h; rw [z] at addr; change 0=sp.toNat+i at addr; omega
  have same := frame.space
  have geo := geometry s (room.ofSpace same) src.sysLen src.userLen
  have sz : len≤1057 := by
    cases s <;> simp only [len,Site.format,firstArg,rendered_size] <;> simp <;> have := src.sysLen <;> have := src.userLen <;> omega
  have dstRoom : Region c.mem (sp+1168) len := by
    have r := (room.ofSpace same).sub (1328+1168) len (by omega) (Nat.succ_pos _)
    rw [offset] at r; exact r
  have stack : Region c.mem (base sp) 1328 := by
    have r := (room.ofSpace same).sub 0 1328 (by decide) (by decide)
    simpa only [BitVec.add_zero] using r
  have pushRead := (room.ofSpace same).readAt 1320 8 (by decide) (by decide)
  rw [pushAt] at pushRead
  have ret : c.ret=s.pc := returnAddress room passed
  have align : HMod.hMod c.rsp.toNat 16=8 := by
    rw [rsp,pos]
    have h : HMod.hMod sp.toNat 16=0 := e.aligned
    omega
  have shrink {p n} (dj : Apart c.mem p n (base sp) 1328) : Apart c.mem p n (scratch c).1 (scratch c).2 := by
    rw [scratchBase]; apply dj.sub stack.read.1 <;> change _≤_ <;> simp [sprintfFrame]
  have firstStr : CString m (atOff sp (firstOff s)) (firstArg s sys user) := by
    cases s with
    | first | repeatUser => exact src.userText
    | system => exact src.sysText rfl
  have allFirst := inputApart room s (i:=firstOff s) (len:=(firstArg s sys user).length+1)
    (by cases s <;> decide) (by omega) (by cases s <;> simp [firstOff,firstArg] <;> have := src.userLen <;> have := src.sysLen <;> omega)
  have afterFirst := Musl.Fmt.Print.stringAfterWrites firstStr frame allFirst
  have afterUser := Musl.Fmt.Print.stringAfterWrites src.userText frame
    (inputApart room s (i:=656) (by decide) (Nat.succ_pos _) (by have := src.userLen; omega))
  have templateLength : s.format.template.length+1≤40 := by cases s <;> decide +kernel
  have dj := (room.ofSpace (filledSpace s sp m)).apartAt (1328+96) (s.format.template.length+1) 1320 8
    (by omega) (by decide) (by omega) (by decide) (by omega)
  rw [offset,pushAt] at dj
  have template := Musl.Fmt.Print.stringAfterWrites (filledString s room) (KeptBytes.store (filled s sp m) (sp-8) s.pc)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact dj)
  refine ⟨⟨rsp ▸ pushRead,ret ▸ (by cases s <;> decide +kernel)⟩,?_,align,passed.df ▸ src.df,passed.zeros,geo.intMax,
    dest ▸ dstRoom,?_,?_,?_,?_,?_⟩
  · change 1320≤c.rsp.toNat ∧ Region c.mem (scratch c).1 1328
    exact ⟨rsp ▸ (by omega),scratchBase ▸ stack⟩
  · rw [dest,dstSize,scratchBase]; exact geo.destScratch
  · rw [fmt]
    refine ⟨template,shrink geo.templateScratch,?_⟩
    rw [dest,dstSize]; exact geo.templateDest
  · rw [fst]
    refine ⟨nonzero (i:=firstOff s) (by cases s <;> decide),afterFirst,shrink geo.firstScratch,?_⟩
    rw [dest,dstSize]; exact geo.firstDest
  · intro yes
    change s.format.hasSecond=true at yes
    have sys : s=.system := by cases s <;> first | rfl | cases yes
    rw [last sys]
    refine ⟨nonzero (i:=656) (by decide),afterUser,shrink (geo.second yes).1,?_⟩
    rw [dest,dstSize]; exact (geo.second yes).2
  · intro w member
    obtain ⟨known,apart⟩ := src.table w member
    have tab := tableAfterWrites known frame (outside room apart s)
    refine ⟨tab.readable,tab.load,?_⟩
    intro r inWrites
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inWrites
    rcases inWrites with rfl|rfl
    · have away := room.apartOut apart 0 1328 (by decide) (by decide)
      simp only [BitVec.add_zero] at away; exact shrink (Apart.of_space' same away)
    · have limit : 1328+1168+len≤3648 := by omega
      have away := room.apartOut apart (1328+1168) len limit (Nat.succ_pos _)
      rw [offset] at away; rw [dest,dstSize]; exact Apart.of_space' same away

end ProvableZdr.Llama2c.ChatLoop.Prompt
