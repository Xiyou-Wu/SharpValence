import Lean_Code.Proofs.B175.Scan
import Lean_Code.Foundations.Geometry.Orientation

/-! The 175 tetrahedra are numbered by the two fans, four B copies and F. All face
permutations are odd. Their inverses are verified by a twelve-entry table. -/
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
def mateNat (n : ℕ) : ℕ :=
  ((if n < 256 then 0x908503e09103d03f05103103c03e04e09e00803d03b0a203a03c04c07c03903b04905200703a03805d03703904709a0360380440890060370350490340360420700330350a401000503409102802f08007306b01f08308103e01807d07f09601d03208304d02a08407d0a801a07f08205702202a07904001c08208007d01702c02e08d05d02806901101502702903302607e0280650250760270220140240260410230780250aa01202202406602102c02302602008402204601101f02100d01e03102006100f01d01f08701c02f01e09c01b02b01d09500e01a01c05901902d01b04500c01801a0840170300190a007b02a0180a700401505c0680140280160ac01302501507500301201407901102301305301002001202900200f01103400e01e01007100d01b00f06000100c00e02000b01900d04700a07b00c08b00006800b0a30080ae03f08500700903c08800600803908b00500703608e0ae0060330910030160ae05c00201300405f00101000306200000d0020650ae00a001068 else (if n < 512 then 0x6c02d0300a907407c02709206e03002e02b06907e08003b00b07a01706306707907b08507802c07a01307702407907406607607809307502607705806407407601407307e07507807203207409806307107305f07008307200f06106f07103506e08107004a06d07d06f04306006c06e0ab06b07f06d09705e06a06c03206908206b04e02907c06a05500006700a01606607a06805a0650770670230010640660270630750650a506207206407b00206106308606007006201f05f06d06100e00305e06007205d06b05f09905c02905e03900401605d05105809c0a90940480aa0ac0670410a80a601b0460ac05b0760530a60ad02d0430ab0a808004b0a20530690450a90ab0a604005705501208609205103a03e05205005c04f0510a708e04e05009f04b03d04f04d06a04c04e0a102f03b04d04b08f04a04c05504f04904b0ad06f03a04a04803604704905a08a03804804600c04504705802104404605401a03704504308204204405606e0350430410ad0400420590250a404105302c else 0x40090050aa04a05704209a05805a01509305605406d09805a0ad0240a505405b07f09505905602e09d0500a50170970570590540920a90a70640340400a308c0900a40a200a0a10a305503c0a00a204d09d08f0a109f01809e0a004f08108d09f09d03d09c09e0a70a109b09d05b01d08c09c09a08809909b0ac03808a09a09805e0970990aa0730960980a606c0890970950300940960a801c08709509305b0920940ab0770520930a507e00503309003f08f0910a308308e0900a004c00608f08d05008c08e09e02a08b08d09b0a400708c08a00b08908b09904808808a09603700808908709b08608809401e08508705206200908603f07a08102e02101907103102f09006a02b02d04406f08403109f07c03202b056)) >>> ((n % 256) * 12)) % 4096
def permNat (n : ℕ) : ℕ :=
  ((if n < 256 then 0x21100122002220100120002220100120002020110122002220110210020202010002220002020210020002200120011121122220012222100120201021200121201201222012202201212010012020102022011220102020012220122020012220122022012120102020012108290029002900298029201b202b202b202b102b else (if n < 512 then 0x202021002000220012001112112222001222210012020102120012120120122201220220121201001202010202281122010202081222012202081222012202281212010202081212102220022012220020222002102220220022012211101100002201001022012012200122011012020100120002020110122201201220020 else 0x11bb2102220022012220020222002102220220022012211101100002201001022012012200122011012020100120002020110122201201220020411001220022401001200022401001200020401101220022401102100202020100022200)) >>> ((n % 256) * 4)) % 16
def entry (n : ℕ) : ℕ :=
  (0x4b27931ec6728d39e16cd8b4 >>> ((n % 256) * 2)) % 4
def inverseCode (n : ℕ) : ℕ :=
  (0x8a4b75693210 >>> ((n % 256) * 4)) % 16

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

abbrev Code := Fin 12
def inv (c : Code) : Code := ⟨inverseCode c.val % 12, Nat.mod_lt _ (by decide)⟩
def act (c : Code) (i : Idx) : Idx := ⟨entry (4*c.val + i.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem cancel : ∀ c i, act (inv c) (act c i) = i := by decide +kernel
theorem double : ∀ c, inv (inv c) = c := by decide +kernel

def oddLabel (c : Code) : Equiv.Perm Idx where
  toFun := act c
  invFun := act (inv c)
  left_inv := cancel c
  right_inv i := by simpa only [double] using cancel (inv c) i

theorem odd_inv (c : Code) : oddLabel (inv c) = (oddLabel c).symm :=
  Equiv.ext fun _ => rfl

theorem odd_sign (c : Code) : Equiv.Perm.sign (oddLabel c) = -1 := by
  fin_cases c
  · have H : oddLabel 0 = Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 0) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 1 = Equiv.swap 1 2 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 1) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 2 = Equiv.swap 1 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 2) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 3 = Equiv.swap 0 1 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 3) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 4 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 4) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  · have H : oddLabel 5 = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 5) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  · have H : oddLabel 6 = Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 6) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  · have H : oddLabel 7 = Equiv.swap 0 2 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 7) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 8 = Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 8) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  · have H : oddLabel 9 = Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 9) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  · have H : oddLabel 10 = Equiv.swap 0 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 10) = -1
    rw [H, Equiv.Perm.sign_swap (by decide)]
  · have H : oddLabel 11 = Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    change Equiv.Perm.sign (oddLabel 11) = -1
    rw [H, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp

def mate (t : Tet) (i : Idx) : Tet :=
  ⟨mateNat (4*t.val+i.val) % 175, Nat.mod_lt _ (by decide)⟩
def code (t : Tet) (i : Idx) : Code :=
  ⟨permNat (4*t.val+i.val) % 12, Nat.mod_lt _ (by decide)⟩

def good (t : Tet) (i : Idx) : Bool :=
  let u := mate t i
  let c := code t i
  let j := act c i
  decide (u ≠ t ∧ mate u j = t ∧ code u j = inv c)

def checkFace (n : ℕ) : Bool :=
  good ⟨(n / 4) % 175, Nat.mod_lt _ (by decide)⟩ ⟨n % 4,Nat.mod_lt _ (by decide)⟩

end CFMPA.B175
