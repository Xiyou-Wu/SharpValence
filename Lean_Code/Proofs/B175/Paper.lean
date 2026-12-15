import Lean_Code.Proofs.B175.Data

/-! CFMP-B v3, Table 1 and Appendix A. A true shift flag means two
sheets. The five subscript-A entries are checked against the fans. Face
triples use the paper's vertex order throughout. -/
namespace CFMPA.B175.Paper
open CFMP7

abbrev Triple := ℕ × ℕ × ℕ
abbrev Side := ℕ × Bool
structure Row where
  positive : Bool
  left : Side
  middle : Side
  right : Side
  base : Option Triple

def row : ℕ → Row
  | 0 => ⟨true, (5,false), (36,true), (38,true), some (30, 0, 3)⟩
  | 1 => ⟨false, (95,true), (8,false), (0,false), some (6, 4, 3)⟩
  | 2 => ⟨false, (47,false), (10,false), (4,false), some (20, 4, 1)⟩
  | 3 => ⟨true, (14,false), (7,false), (29,true), some (22, 5, 0)⟩
  | 4 => ⟨false, (53,false), (17,false), (9,false), some (4, 3, 2)⟩
  | 5 => ⟨false, (62,false), (19,false), (13,false), some (21, 3, 2)⟩
  | 6 => ⟨true, (23,false), (16,false), (20,true), none⟩
  | 7 => ⟨false, (68,false), (26,false), (18,false), some (31, 2, 0)⟩
  | 8 => ⟨false, (77,false), (28,false), (22,false), some (32, 3, 1)⟩
  | 9 => ⟨true, (32,false), (25,false), (11,true), some (29, 2, 2)⟩
  | 10 => ⟨false, (83,false), (35,false), (27,false), some (25, 2, 2)⟩
  | 11 => ⟨false, (92,false), (37,false), (31,false), some (39, 4, 3)⟩
  | 12 => ⟨true, (1,true), (34,false), (2,true), some (12, 4, 2)⟩
  | 13 => ⟨false, (98,false), (44,false), (93,true), some (34, 3, 3)⟩
  | 14 => ⟨false, (116,false), (46,false), (40,false), some (27, 4, 3)⟩
  | 15 => ⟨true, (50,false), (43,false), (6,false), some (40, 3, 2)⟩
  | 16 => ⟨false, (107,false), (52,false), (45,false), some (18, 2, 1)⟩
  | 17 => ⟨true, (56,false), (49,false), (12,false), some (38, 0, 1)⟩
  | 18 => ⟨false, (101,false), (59,false), (51,false), none⟩
  | 19 => ⟨false, (113,false), (61,false), (55,false), some (23, 1, 3)⟩
  | 20 => ⟨true, (65,false), (58,false), (15,false), none⟩
  | 21 => ⟨false, (119,false), (67,false), (60,false), none⟩
  | 22 => ⟨true, (71,false), (64,false), (21,false), none⟩
  | 23 => ⟨false, (120,true), (74,false), (66,false), none⟩
  | 24 => ⟨false, (104,false), (76,false), (70,false), some (28, 4, 0)⟩
  | 25 => ⟨true, (80,false), (73,false), (24,false), none⟩
  | 26 => ⟨false, (84,true), (82,false), (75,false), some (37, 4, 3)⟩
  | 27 => ⟨true, (86,false), (79,false), (30,false), none⟩
  | 28 => ⟨false, (78,true), (89,false), (81,false), none⟩
  | 29 => ⟨false, (102,true), (91,false), (85,false), none⟩
  | 30 => ⟨true, (94,false), (88,false), (33,false), none⟩
  | 31 => ⟨true, (41,true), (90,false), (3,true), none⟩
  | 32 => ⟨true, (110,false), (103,false), (39,false), none⟩
  | 33 => ⟨true, (108,true), (115,true), (54,false), some (33, 3, 2)⟩
  | 34 => ⟨true, (87,true), (97,false), (72,false), none⟩
  | 35 => ⟨true, (114,true), (106,true), (48,false), some (36, 2, 1)⟩
  | 36 => ⟨true, (99,true), (121,true), (96,false), none⟩
  | 37 => ⟨true, (117,true), (122,false), (57,false), none⟩
  | 38 => ⟨true, (105,true), (100,true), (42,false), none⟩
  | 39 => ⟨true, (111,true), (118,true), (63,false), none⟩
  | 40 => ⟨true, (69,true), (109,true), (112,false), none⟩
  | _ => ⟨false,(0,false),(0,false),(0,false),none⟩

def fan (i j : ℕ) := 5*(i%2) + if i < 2 then j else 4-j
def block (i k : ℕ) := 10 + 41*(i%4) + k

def swap12 (n v : ℕ) : ℕ :=
  let pos := if n < 10 then n / 5 == 1 else if n == 174 then false
    else ((n-10)/41%2 == 0) == (row ((n-10)%41)).positive
  if pos then v else if v == 1 then 2 else if v == 2 then 1 else v

def vertex (n v : ℕ) : Fin 4 := ⟨swap12 n v % 4, Nat.mod_lt _ (by decide)⟩

def matchesFace (a : ℕ) (x : Triple) (b : ℕ) (y : Triple) : Bool :=
  let t : Tet := ⟨a % 175, Nat.mod_lt _ (by decide)⟩
  let i := vertex a (6 - (x.1 + x.2.1 + x.2.2))
  let p := P.label t i
  a < 175 && (P.mate t i).val == b &&
    p (vertex a x.1) == vertex b y.1 &&
    p (vertex a x.2.1) == vertex b y.2.1 &&
    p (vertex a x.2.2) == vertex b y.2.2

def side (r : ℕ) (positive : Bool) : Triple :=
  if positive then (0,1+(r+1)%3,1+(r+2)%3) else (0,1+(r+2)%3,1+(r+1)%3)

def lateral (i k r : ℕ) (s : Side) : Bool :=
  let l := s.1 / 3
  let u := s.1 % 3
  if r == 2 && k ≤ 12 && k % 3 == 0 then
    s == (3*(12-k)+2,true) &&
    matchesFace (fan i (k/3)) (if i < 2 then (0,2,3) else (1,3,2))
      (block i k) (0,1,2)
  else
    matchesFace (block i k) (side r true) (block (i + if s.2 then 2 else 0) l)
      (side u ((row k).positive != (row l).positive))

def baseVertices : ℕ → Triple
  | 0 => (1,2,3)
  | 1 => (2,3,1)
  | 2 => (3,1,2)
  | 3 => (1,3,2)
  | 4 => (3,2,1)
  | _ => (2,1,3)

def checkBlock (n : ℕ) : Bool :=
  let i := n/41
  let k := n%41
  let b := row k
  lateral i k 0 b.left && lateral i k 1 b.middle && lateral i k 2 b.right &&
    match b.base with
    | none => true
    | some (l,p,s) => matchesFace (block i k) (1,2,3) (block (i+s) l) (baseVertices p)

def checkFan (i : ℕ) : Bool :=
  matchesFace (fan i 0) (0,1,2) 174 (i,i+2,i+1) &&
  matchesFace (fan i 4) (0,1,3) 174 (i,i+2,(i+3)%4) &&
  scan (fun j => matchesFace (fan i j) (0,1,3) (fan i (j+1)) (0,1,2)) 0 4

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem fans : RangeOK checkFan 0 2 := scan_sound (size := 2) (by decide +kernel)

private theorem blocks0 : RangeOK checkBlock 0 20 :=
  scan_sound (start := 0) (size := 20) (by decide +kernel)
private theorem blocks1 : RangeOK checkBlock 20 41 :=
  scan_sound (start := 20) (size := 21) (by decide +kernel)
private theorem blocks2 : RangeOK checkBlock 41 61 :=
  scan_sound (start := 41) (size := 20) (by decide +kernel)
private theorem blocks3 : RangeOK checkBlock 61 82 :=
  scan_sound (start := 61) (size := 21) (by decide +kernel)
private theorem blocks4 : RangeOK checkBlock 82 102 :=
  scan_sound (start := 82) (size := 20) (by decide +kernel)
private theorem blocks5 : RangeOK checkBlock 102 123 :=
  scan_sound (start := 102) (size := 21) (by decide +kernel)
private theorem blocks6 : RangeOK checkBlock 123 143 :=
  scan_sound (start := 123) (size := 20) (by decide +kernel)
private theorem blocks7 : RangeOK checkBlock 143 164 :=
  scan_sound (start := 143) (size := 21) (by decide +kernel)
theorem table_one : RangeOK checkBlock 0 164 :=
  glue (glue (glue blocks0 blocks1) (glue blocks2 blocks3))
    (glue (glue blocks4 blocks5) (glue blocks6 blocks7))

end CFMPA.B175.Paper
