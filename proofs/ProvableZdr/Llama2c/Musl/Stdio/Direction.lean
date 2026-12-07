import X86Proofs.VM.Preserve
import ProvableZdr.Llama2c.Musl.Fn.Memchr
import ProvableZdr.Llama2c.Musl.Stdio.ReadReply

namespace ProvableZdr.Llama2c.Musl.Stdio.Direction
open LinuxUserProofs.VM X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Img

/-- The functions reachable from fgets, fopen and __fdopen through the frozen direct calls and
indirect target lists. Syscall instructions expose their argument registers. -/
def names : List Sym := [
  "memchr", "__stdio_read", "__syscall_ret", "__errno_location", "__uflow", "__toread", "__stdio_write",
  "__stdout_write", "sn_write", "memcpy", "string_read", "fgets", "__lockfile", "__unlockfile",
  "__fdopen", "__libc_malloc_impl", "__lock", "__malloc_alloc_meta", "__mmap", "__mprotect", "__munmap", "__ofl_add", "__ofl_lock", "__ofl_unlock", "__strchrnul", "__unlock", "__vm_wait", "alloc_slot", "malloc", "memset", "strchr", "strlen", "fopen", "__fmodeflags",
  "fclose", "fflush", "__stdio_close", "__aio_close", "__stdio_seek", "__lseek", "__unlist_locked_file", "free", "__libc_free", "get_meta", "nontrivial_free", "__fseeko_unlocked", "__ftello_unlocked", "fseek", "ftell"]

def checkedEdge {n} (e : Edge Target Target.sig n) : Bool :=
  match e with
  | ⟨.local _,args⟩ | ⟨.sys,args⟩ | ⟨.trap,args⟩ => (args[22]'(by change 22 < Reg.count; decide)).val == 22
  | ⟨.fn g,args⟩ => names.contains g && (args[22]'(by change 22 < Reg.count; decide)).val == 22
  | _ => false

def checked {n} : Body KernelData n → Bool
  | .letOp _ _ next => checked next
  | .terminate (.br e) => checkedEdge e
  | .terminate (.condBr _ u v) => checkedEdge u && checkedEdge v
  | .terminate (.switchBr _ cases) => cases.all (fun item => checkedEdge item.2)
  | .terminate (.switchCall _ cases c) => (match c.target with | .local _ => true | _ => false) && cases.all (fun item => checkedEdge item.2)
  | .terminate (.call e c) => (match c.target with | .local _ => true | _ => false) && checkedEdge e
  | .terminate (.ret vs _) => vs[22].val == 22

def framesOk : List (Frame KernelData) → Prop
  | [] => True
  | .call f _ _ :: rest => f ∈ names ∧ framesOk rest
  | _ => False

def Start (d : Value) (t : Thread KernelData) : Prop :=
  ∃ (f : Sym) (b : Nat) (args : Regs), ∃ m stack, f ∈ names ∧ framesOk stack ∧ args[22] = d ∧ Thread.enter image f b args m stack = some t

def Good (d : Value) : Thread.Outcome KernelData → Prop
  | .next u => Start d u
  | .done o => o.values[22] = d
  | .kernel args _ _ => args[22] = d
  | .stuck => True

private theorem enter {f v m s d} (fn : f ∈ names) (fs : framesOk s) (reg : v[22] = d) (b : Nat) :
    Good d (.ofOption (Thread.enter image f b v m s)) := by
  cases h : Thread.enter image f b v m s with
  | none => trivial
  | some t => exact ⟨f,b,v,m,s,fn,fs,reg,h⟩

private theorem enterFn {f v m s d} (fn : f ∈ names) (fs : framesOk s) (reg : v[22] = d) :
    Good d (.ofOption (Thread.enterFn image f v m s)) := by
  unfold Thread.enterFn
  split
  · trivial
  · apply enter fn fs reg

private theorem returned {s d} (fs : framesOk s) (o : Output Value KernelData Reg.count) (val : o.values[22] = d) :
    Good d (Thread.ret image s o) := by
  cases s with
  | nil => exact val
  | cons fr rest =>
    cases fr with
    | call f b g =>
      rw [Thread.ret_call]; split
      · exact enter fs.1 fs.2 val _
      · trivial
    | restorer => exact fs.elim
    | signal => exact fs.elim

private theorem same {n} (v : Values Value n) (h : 22 < n) {r : Nat} (map : Vector (Fin n) r)
    (width : 22 < r) (eq : map[22].val = 22) : (v.select map)[22] = v[22] := by
  rw [Values.getElem_select]
  have idx : map[22] = (⟨22,h⟩ : Fin n) := Fin.ext eq
  exact congrArg (fun i : Fin n => v[i.val]) idx

private theorem br {n} (v : Values Value n) (h : 22 < n) (m : KernelData) {f s} (fn : f ∈ names)
    (fs : framesOk s) (b : Nat) (e : Edge Target Target.sig n) (ok : checkedEdge e = true) :
    Good v[22] (Thread.transfer image f b s (.jump (e.eval v m))) := by
  obtain ⟨target,args⟩ := e
  cases target with
  | «local» i => exact enter fn fs (same v h args (by change 22 < Reg.count; decide) (beq_iff_eq.mp ok)) _
  | fn g =>
    obtain ⟨member,eq⟩ := Bool.and_eq_true_iff.mp ok
    exact enterFn (List.contains_iff_mem.mp member) fs (same v h args (by change 22 < Reg.count; decide) (beq_iff_eq.mp eq))
  | sys | trap => trivial
  | _ => contradiction

private theorem call {n} (v : Values Value n) (h : 22 < n) (m : KernelData) {f s} (fn : f ∈ names)
    (fs : framesOk s) (b : Nat) (e : Edge Target Target.sig n) (k : Nat)
    (rest : CFG.StackFrame Value Target Target.sig Reg.count) (target : rest.target = .local k)
    (ok : checkedEdge e = true) :
    Good v[22] (Thread.transfer image f b s (.call (e.eval v m) rest)) := by
  obtain ⟨j,kept,arity,guard⟩ := rest
  cases target
  obtain ⟨name,args⟩ := e
  cases name with
  | «local» i => exact enter fn (s:=.call f k guard :: s) ⟨fn,fs⟩ (same v h args (by change 22 < Reg.count; decide) (beq_iff_eq.mp ok)) _
  | fn g =>
    obtain ⟨member,eq⟩ := Bool.and_eq_true_iff.mp ok
    exact enterFn (List.contains_iff_mem.mp member) (s:=.call f k guard :: s) ⟨fn,fs⟩
      (same v h args (by change 22 < Reg.count; decide) (beq_iff_eq.mp eq))
  | sys | trap => exact same v h args (by change 22 < Reg.count; decide) (beq_iff_eq.mp ok)
  | _ => contradiction

private theorem run {n} (body : Body KernelData n) (ok : checked body = true) {f s}
    (fn : f ∈ names) (fs : framesOk s) (b : Nat) (v : Values Value n) (m : KernelData) (h : 22 < n) :
    Good v[22] (Thread.transfer image f b s (body.eval (dialect image.code) v m)) := by
  induction body generalizing m with
  | letOp op args next ih =>
    rw [Block.eval]; split
    · rename_i val m' heq
      simpa only [Vector.getElem_push_lt (h:=h)] using ih ok (v.push val) m' (by omega)
    · trivial
  | terminate term =>
    cases term with
    | br e => exact br v h m fn fs b e ok
    | condBr i x y =>
      rw [Block.eval,Terminator.eval]; split
      · exact br v h m fn fs b x (Bool.and_eq_true_iff.mp ok).1
      · exact br v h m fn fs b y (Bool.and_eq_true_iff.mp ok).2
    | switchBr i cases =>
      rw [Block.eval,Terminator.eval]; split
      · rename_i e he
        exact br v h m fn fs b e (List.all_eq_true.mp ok _ (mem_of_lookup_edge he))
      · trivial
    | switchCall i cases c =>
      have pair := Bool.and_eq_true_iff.mp ok
      rw [Block.eval,Terminator.eval]; split
      · rename_i e he
        have valid := List.all_eq_true.mp pair.2 _ (mem_of_lookup_edge he)
        cases loc : c.target with
        | «local» k => exact call v h m fn fs b e k (c.eval v) loc valid
        | _ => simp [loc] at pair
      · trivial
    | call e c =>
      have pair := Bool.and_eq_true_iff.mp ok
      cases loc : c.target with
      | «local» k => exact call v h m fn fs b e k (c.eval v) loc pair.2
      | _ => simp [loc] at pair
    | ret vs tag => exact returned fs _ (same v h vs (by decide) (beq_iff_eq.mp ok))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem tables {f F} (fn : f ∈ names) (look : image.func f = some F) {b body}
    (entry : F.blocks b = some body) : checked body = true := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at fn
  rcases fn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Memchr.lookup] at look; cases look
    exact Table.all_get? (t:=Fn.memchr.blockTable place_memchr) (p:=checked) (by rfl) entry
  · have get : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__stdio_read.blockTable place___stdio_read) (p:=checked) (by rfl) entry
  · have get : image.func "__syscall_ret" = some (Fn.__syscall_ret.ir place___syscall_ret) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__syscall_ret.fn,place___syscall_ret⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__syscall_ret")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__syscall_ret.blockTable place___syscall_ret) (p:=checked) (by rfl) entry
  · have get : image.func "__errno_location" = some (Fn.__errno_location.ir place___errno_location) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__errno_location.fn,place___errno_location⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__errno_location")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__errno_location.blockTable place___errno_location) (p:=checked) (by rfl) entry
  · have get : image.func "__uflow" = some (Fn.__uflow.ir place___uflow) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__uflow.fn,place___uflow⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__uflow")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__uflow.blockTable place___uflow) (p:=checked) (by rfl) entry
  · have get : image.func "__toread" = some (Fn.__toread.ir place___toread) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__toread.fn,place___toread⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__toread")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__toread.blockTable place___toread) (p:=checked) (by rfl) entry
  · have get : image.func "__stdio_write" = some (Fn.__stdio_write.ir place___stdio_write) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__stdio_write")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__stdio_write.blockTable place___stdio_write) (p:=checked) (by rfl) entry
  · have get : image.func "__stdout_write" = some (Fn.__stdout_write.ir place___stdout_write) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdout_write.fn,place___stdout_write⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__stdout_write")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__stdout_write.blockTable place___stdout_write) (p:=checked) (by rfl) entry
  · have get : image.func "sn_write" = some (Fn.sn_write.ir place_sn_write) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.sn_write.fn,place_sn_write⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "sn_write")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.sn_write.blockTable place_sn_write) (p:=checked) (by rfl) entry
  · have get : image.func "memcpy" = some (Fn.memcpy.ir place_memcpy) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.memcpy.fn,place_memcpy⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "memcpy")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.memcpy.blockTable place_memcpy) (p:=checked) (by rfl) entry
  · have get : image.func "string_read" = some (Fn.string_read.ir place_string_read) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.string_read.fn,place_string_read⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "string_read")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.string_read.blockTable place_string_read) (p:=checked) (by rfl) entry
  · have get : image.func "fgets" = some (Fn.fgets.ir place_fgets) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fgets.fn,place_fgets⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "fgets")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.fgets.blockTable place_fgets) (p:=checked) (by rfl) entry
  · have get : image.func "__lockfile" = some (Fn.__lockfile.ir place___lockfile) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__lockfile.fn,place___lockfile⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__lockfile")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__lockfile.blockTable place___lockfile) (p:=checked) (by rfl) entry
  · have get : image.func "__unlockfile" = some (Fn.__unlockfile.ir place___unlockfile) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__unlockfile.fn,place___unlockfile⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__unlockfile")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__unlockfile.blockTable place___unlockfile) (p:=checked) (by rfl) entry
  · have get : image.func "__fdopen" = some (Fn.__fdopen.ir place___fdopen) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fdopen.fn,place___fdopen⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__fdopen")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__fdopen.blockTable place___fdopen) (p:=checked) (by rfl) entry
  · have get : image.func "__libc_malloc_impl" = some (Fn.__libc_malloc_impl.ir place___libc_malloc_impl) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__libc_malloc_impl.fn,place___libc_malloc_impl⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__libc_malloc_impl")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__libc_malloc_impl.blockTable place___libc_malloc_impl) (p:=checked) (by rfl) entry
  · have get : image.func "__lock" = some (Fn.__lock.ir place___lock) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__lock.fn,place___lock⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__lock")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__lock.blockTable place___lock) (p:=checked) (by rfl) entry
  · have get : image.func "__malloc_alloc_meta" = some (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__malloc_alloc_meta.fn,place___malloc_alloc_meta⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__malloc_alloc_meta")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__malloc_alloc_meta.blockTable place___malloc_alloc_meta) (p:=checked) (by rfl) entry
  · have get : image.func "__mmap" = some (Fn.__mmap.ir place___mmap) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__mmap.fn,place___mmap⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__mmap")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__mmap.blockTable place___mmap) (p:=checked) (by rfl) entry
  · have get : image.func "__mprotect" = some (Fn.__mprotect.ir place___mprotect) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__mprotect.fn,place___mprotect⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__mprotect")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__mprotect.blockTable place___mprotect) (p:=checked) (by rfl) entry
  · have get : image.func "__munmap" = some (Fn.__munmap.ir place___munmap) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__munmap.fn,place___munmap⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__munmap")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__munmap.blockTable place___munmap) (p:=checked) (by rfl) entry
  · have get : image.func "__ofl_add" = some (Fn.__ofl_add.ir place___ofl_add) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ofl_add.fn,place___ofl_add⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__ofl_add")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__ofl_add.blockTable place___ofl_add) (p:=checked) (by rfl) entry
  · have get : image.func "__ofl_lock" = some (Fn.__ofl_lock.ir place___ofl_lock) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ofl_lock.fn,place___ofl_lock⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__ofl_lock")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__ofl_lock.blockTable place___ofl_lock) (p:=checked) (by rfl) entry
  · have get : image.func "__ofl_unlock" = some (Fn.__ofl_unlock.ir place___ofl_unlock) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ofl_unlock.fn,place___ofl_unlock⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__ofl_unlock")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__ofl_unlock.blockTable place___ofl_unlock) (p:=checked) (by rfl) entry
  · have get : image.func "__strchrnul" = some (Fn.__strchrnul.ir place___strchrnul) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__strchrnul.fn,place___strchrnul⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__strchrnul")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__strchrnul.blockTable place___strchrnul) (p:=checked) (by rfl) entry
  · have get : image.func "__unlock" = some (Fn.__unlock.ir place___unlock) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__unlock.fn,place___unlock⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__unlock")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__unlock.blockTable place___unlock) (p:=checked) (by rfl) entry
  · have get : image.func "__vm_wait" = some (Fn.__vm_wait.ir place___vm_wait) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__vm_wait.fn,place___vm_wait⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__vm_wait")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__vm_wait.blockTable place___vm_wait) (p:=checked) (by rfl) entry
  · have get : image.func "alloc_slot" = some (Fn.alloc_slot.ir place_alloc_slot) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.alloc_slot.fn,place_alloc_slot⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="alloc_slot")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.alloc_slot.blockTable place_alloc_slot) (p:=checked) (by rfl) entry
  · have get : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.malloc.blockTable place_malloc) (p:=checked) (by rfl) entry
  · have get : image.func "memset" = some (Fn.memset.ir place_memset) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.memset.fn,place_memset⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="memset")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.memset.blockTable place_memset) (p:=checked) (by rfl) entry
  · have get : image.func "strchr" = some (Fn.strchr.ir place_strchr) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.strchr.fn,place_strchr⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="strchr")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.strchr.blockTable place_strchr) (p:=checked) (by rfl) entry
  · have get : image.func "strlen" = some (Fn.strlen.ir place_strlen) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.strlen.fn,place_strlen⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="strlen")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.strlen.blockTable place_strlen) (p:=checked) (by rfl) entry
  · have get : image.func "fopen" = some (Fn.fopen.ir place_fopen) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fopen.fn,place_fopen⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.fopen.blockTable place_fopen) (p:=checked) (by rfl) entry
  · have get : image.func "__fmodeflags" = some (Fn.__fmodeflags.ir place___fmodeflags) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fmodeflags.fn,place___fmodeflags⟩)
        (i:=entries.findIdx (fun e => e.fn.name=="__fmodeflags")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__fmodeflags.blockTable place___fmodeflags) (p:=checked) (by rfl) entry
  · have get : image.func "fclose" = some (Fn.fclose.ir place_fclose) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fclose.fn,place_fclose⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "fclose")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.fclose.blockTable place_fclose) (p:=checked) (by rfl) entry
  · have get : image.func "fflush" = some (Fn.fflush.ir place_fflush) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fflush.fn,place_fflush⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "fflush")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.fflush.blockTable place_fflush) (p:=checked) (by rfl) entry
  · have get : image.func "__stdio_close" = some (Fn.__stdio_close.ir place___stdio_close) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_close.fn,place___stdio_close⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__stdio_close")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__stdio_close.blockTable place___stdio_close) (p:=checked) (by rfl) entry
  · have get : image.func "__aio_close" = some (Fn.__aio_close.ir place___aio_close) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__aio_close.fn,place___aio_close⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__aio_close")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__aio_close.blockTable place___aio_close) (p:=checked) (by rfl) entry
  · have get : image.func "__stdio_seek" = some (Fn.__stdio_seek.ir place___stdio_seek) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_seek.fn,place___stdio_seek⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__stdio_seek")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__stdio_seek.blockTable place___stdio_seek) (p:=checked) (by rfl) entry
  · have get : image.func "__lseek" = some (Fn.__lseek.ir place___lseek) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__lseek.fn,place___lseek⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__lseek")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__lseek.blockTable place___lseek) (p:=checked) (by rfl) entry
  · have get : image.func "__unlist_locked_file" = some (Fn.__unlist_locked_file.ir place___unlist_locked_file) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__unlist_locked_file.fn,place___unlist_locked_file⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__unlist_locked_file")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__unlist_locked_file.blockTable place___unlist_locked_file) (p:=checked) (by rfl) entry
  · have get : image.func "free" = some (Fn.free.ir place_free) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.free.fn,place_free⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "free")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.free.blockTable place_free) (p:=checked) (by rfl) entry
  · have get : image.func "__libc_free" = some (Fn.__libc_free.ir place___libc_free) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__libc_free.fn,place___libc_free⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__libc_free")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__libc_free.blockTable place___libc_free) (p:=checked) (by rfl) entry
  · have get : image.func "get_meta" = some (Fn.get_meta.ir place_get_meta) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.get_meta.fn,place_get_meta⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "get_meta")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.get_meta.blockTable place_get_meta) (p:=checked) (by rfl) entry
  · have get : image.func "nontrivial_free" = some (Fn.nontrivial_free.ir place_nontrivial_free) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.nontrivial_free.fn,place_nontrivial_free⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "nontrivial_free")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.nontrivial_free.blockTable place_nontrivial_free) (p:=checked) (by rfl) entry
  · have get : image.func "__fseeko_unlocked" = some (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fseeko_unlocked.fn,place___fseeko_unlocked⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__fseeko_unlocked")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__fseeko_unlocked.blockTable place___fseeko_unlocked) (p:=checked) (by rfl) entry
  · have get : image.func "__ftello_unlocked" = some (Fn.__ftello_unlocked.ir place___ftello_unlocked) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ftello_unlocked.fn,place___ftello_unlocked⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "__ftello_unlocked")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.__ftello_unlocked.blockTable place___ftello_unlocked) (p:=checked) (by rfl) entry
  · have get : image.func "fseek" = some (Fn.fseek.ir place_fseek) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fseek.fn,place_fseek⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "fseek")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.fseek.blockTable place_fseek) (p:=checked) (by rfl) entry
  · have get : image.func "ftell" = some (Fn.ftell.ir place_ftell) :=
      Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.ftell.fn,place_ftell⟩)
        (i:=entries.findIdx (fun e => e.fn.name == "ftell")) rfl
    rw [get] at look; cases look
    exact Table.all_get? (t:=Fn.ftell.blockTable place_ftell) (p:=checked) (by rfl) entry

theorem step {d t} (start : Start d t) : Good d (t.blockStep image) := by
  obtain ⟨f,b,v,m,s,fn,fs,rfl,atBlock⟩ := start
  unfold Thread.enter at atBlock
  split at atBlock
  · contradiction
  · rename_i F lookup
    split at atBlock
    · contradiction
    · rename_i body valid
      cases atBlock
      rw [Thread.blockStep_enter lookup]
      exact run body (tables fn lookup valid) fn fs b v m (by decide)

theorem exec {d t o} (path : Thread.Exec image t o) (start : Start d t) : o.values[22] = d := by
  induction path with
  | done h => exact (show Good d (.done _) from h ▸ step start)
  | next h _ ih => exact ih (show Good d (.next _) from h ▸ step start)

theorem within {f b B t o v m} (fn : f ∈ names) (entry : Thread.enter image f b v m [] = some t)
    (path : ExecWithin image B t o) : o.values[22] = v[22] :=
  exec path.exec ⟨f,b,v,m,[],fn,trivial,rfl,entry⟩

/-- SSA operations only append to the scope. The block's final transfer
still selects the original direction flag after any partial instruction. -/
def CursorOk (d : Value) (cur : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count) : Prop :=
  ∃ size : 22 < cur.size, cur.scope[22] = d ∧ checked cur.body = true

def Running (d : Value) (t : Thread KernelData) : Prop :=
  t.fn ∈ names ∧ framesOk t.stack ∧ CursorOk d t.cursor

theorem Start.running {d t} (st : Start d t) : Running d t := by
  obtain ⟨f,b,v,m,s,fn,fs,rfl,entry⟩ := st
  unfold Thread.enter at entry
  split at entry
  · contradiction
  · rename_i F lookup
    split at entry
    · contradiction
    · rename_i body ok; cases entry
      exact ⟨fn,fs,by change 22 < Reg.count; decide,rfl,tables fn lookup ok⟩

private theorem advance {count} {cur u} {d} (h : CursorOk d cur)
    (next : cur.advance (dialect image.code) count = some u) : CursorOk d u := by
  induction count generalizing cur with
  | zero => cases next; exact h
  | succ n ih =>
    obtain ⟨v,body,m⟩ := cur
    cases body with
    | terminate term => cases next; exact h
    | letOp op args body =>
      simp only [Cursor.advance,Block.advance] at next
      split at next
      · rename_i val m' eq
        obtain ⟨width,df,ok⟩ := h
        apply ih (cur:=⟨v.push val,body,m'⟩) _ next
        exact ⟨by dsimp at width ⊢; omega,(Vector.getElem_push_lt width).trans df,ok⟩
      · contradiction

theorem instr {d t u} (st : Running d t) (next : t.step image = .next u) : Running d u := by
  obtain ⟨fn,fs,width,df,ok⟩ := st
  unfold Thread.step at next
  split at next
  · contradiction
  · dsimp only at next
    split at next
    · split at next
      · rename_i cur adv
        cases next
        exact ⟨fn,fs,advance ⟨width,df,ok⟩ adv⟩
      · contradiction
    · have good := run t.cursor.body ok fn fs t.label t.cursor.scope t.cursor.store width
      change Thread.transfer image t.fn t.label t.stack (Block.eval _ _ _ _) = _ at next
      rw [next,df] at good; exact Start.running good

theorem startFn {f args m s t} (fn : f ∈ names) (fs : framesOk s)
    (ent : Thread.enterFn image f args m s = some t) : Running args[22] t := by
  unfold Thread.enterFn at ent; split at ent
  · contradiction
  · exact Start.running ⟨f,_,args,m,s,fn,fs,rfl,ent⟩

theorem steps {d t u n} (path : StepsLe image n t u) (st : Running d t) : Running d u := by
  obtain ⟨_,bound,p⟩ := path
  clear bound
  induction p with
  | zero => exact st
  | succ h _ ih => exact ih (instr st h)

theorem enterFnDF {f args m s t d} (ent : Thread.enterFn image f args m s = some t)
    (st : Running d t) : args[22] = d := by
  unfold Thread.enterFn at ent; split at ent
  · contradiction
  · unfold Thread.enter at ent; split at ent
    · contradiction
    · split at ent
      · contradiction
      · cases ent; exact st.2.2.choose_spec.1

/-- Add arbitrary outer frames after establishing register flow in the
function and its actual nested calls. -/
theorem prefixUnder {t u n} (path : StepsLe image n t u) (s : List (Frame KernelData)) :
    StepsLe image n (t.withStack (t.stack++s)) (u.withStack (u.stack++s)) := by
  obtain ⟨k,h,steps⟩ := path; exact ⟨k,h,steps.append s⟩

theorem nestedPrefix {f g a m v k t u fr n} (name : f ∈ names)
    (start : Thread.enterFn image f a m [] = some t) (child : Thread.enterFn image g v k [fr] = some u)
    (route : StepsLe image n t u) (s : List (Frame KernelData)) :
    ∃ t' u', Thread.enterFn image f a m s = some t' ∧ Thread.enterFn image g v k (fr::s) = some u' ∧
      StepsLe image n t' u' ∧ v[22] = a[22] := by
  have flag := enterFnDF child (steps route (startFn (s:=[]) name trivial start))
  have path := prefixUnder route s
  rw [Thread.enterFn_stack_eq start,Thread.enterFn_stack_eq child] at path
  refine ⟨_,_,?_,?_,path,flag⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,start]; rfl
  · rw [Thread.enterFn_stack (stack:=[fr]) (fr::s),child]; rfl

/-- A tail jump into another checked function carries DF and leaves the
caller's frame list untouched. -/
theorem tailPrefix {f g a m v k t u n} (name : f ∈ names)
    (start : Thread.enterFn image f a m [] = some t) (child : Thread.enterFn image g v k [] = some u)
    (route : StepsLe image n t u) (s : List (Frame KernelData)) :
    ∃ t' u', Thread.enterFn image f a m s = some t' ∧ Thread.enterFn image g v k s = some u' ∧
      StepsLe image n t' u' ∧ v[22] = a[22] := by
  have flag := enterFnDF child (steps route (startFn (s:=[]) name trivial start))
  have path := prefixUnder route s
  rw [Thread.enterFn_stack_eq start,Thread.enterFn_stack_eq child] at path
  refine ⟨_,_,?_,?_,path,flag⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,start]; rfl
  · rw [Thread.enterFn_stack (stack:=[]) s,child]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Direction
