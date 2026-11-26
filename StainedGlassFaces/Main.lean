import StainedGlassFaces.FiniteCertificates

namespace StainedGlassFaces

/-- A chord is encoded by its abscissae at heights zero and two. -/
abbrev Line := Int × Int

/-- Homogeneous coordinates: x = k/(s+t), y = 2t/(s+t). -/
structure Point where
  s : Int
  t : Int
  k : Int
deriving DecidableEq, Repr

def Point.val (p : Point) (e : Line) := p.s * e.1 + p.t * e.2
abbrev Grid (n : Int) (e : Line) := 0 ≤ e.1 ∧ e.1 ≤ n ∧ 0 ≤ e.2 ∧ e.2 ≤ n
abbrev LeftFan (n : Int) (e : Line) := 1 ≤ e.1 ∧ e.1 ≤ n ∧ e.2 = -e.1
abbrev RightFan (n : Int) (e : Line) :=
  0 ≤ e.1 ∧ e.1 < n ∧ e.2 = 2*n-e.1
def Lines (n : Int) (e : Line) := Grid n e ∨ LeftFan n e ∨ RightFan n e
abbrev Lower (p : Point) := 0 < p.t ∧ p.t < p.s
def Full (p : Point) := 0 < p.t ∧ 0 < p.s

/-- The witness lies strictly between every other pair of bounding half-planes. -/
def LeftWall (lines : Line → Prop) (domain : Point → Prop) (p : Point) (e : Line) :=
  lines e ∧ p.val e < p.k ∧ ∃ q, domain q ∧ q.val e = q.k ∧
    ∀ f, lines f → f ≠ e →
      (if p.val f < p.k then q.val f < q.k else q.k < q.val f)

private theorem below {S : Line → Prop} {p q : Point} {e : Line} (h : ∀ f, S f → f ≠ e →
    (if Point.val p f < p.k then Point.val q f < q.k else q.k < q.val f))
    {f} (hf : S f) (hne : f ≠ e) (hp : p.val f < p.k) : q.val f < q.k := by
  simpa [hp] using h f hf hne

private theorem forced {S : Line → Prop} {p q : Point} {e f : Line}
    (h : ∀ g, S g → g ≠ e →
      (if p.val g < p.k then q.val g < q.k else q.k < q.val g))
    (he : p.val e < p.k) (hf : S f) (hq : q.val f ≤ q.k) : p.val f < p.k := by
  by_cases hfe : f = e
  · simpa [hfe] using he
  · apply Classical.byContradiction; intro hp
    have := h f hf hfe
    simp [hp] at this
    omega

private theorem domin {p : Point} (hp : Full p) {a b c d : Int}
    (h : a ≤ c) (h' : b ≤ d) : p.val (a,b) ≤ p.val (c,d) := by
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left h (by have := hp.2; omega))
    (Int.mul_le_mul_of_nonneg_left h' (by have := hp.1; omega))

/-- Three left supports with strictly descending bottom endpoints are impossible. -/
theorem gridTriple {n : Int} {p : Point} {a b c d e f : Int}
    (hac : c < a) (hce : e < c)
    (A : LeftWall (Grid n) Full p (a,b))
    (B : LeftWall (Grid n) Full p (c,d))
    (C : LeftWall (Grid n) Full p (e,f)) : False := by
  obtain ⟨ga,pa,u,hu,eu,wu⟩ := A
  obtain ⟨gb,pb,v,hv,ev,wv⟩ := B
  obtain ⟨gc,pc,w,hw,ew,ww⟩ := C
  have neAC : (a,b) ≠ (c,d) := by intro h; have := congrArg Prod.fst h; simp at this; omega
  have neCE : (c,d) ≠ (e,f) := by intro h; have := congrArg Prod.fst h; simp at this; omega
  have vu := below wv ga neAC pa
  have vw := below wv gc (Ne.symm neCE) pc
  have uv := below wu gb (Ne.symm neAC) pb
  have wv' := below ww gb neCE pb
  have hbd : b < d := by
    apply Classical.byContradiction; intro hh
    have := domin hv (Int.le_of_lt hac) (show d ≤ b by omega)
    omega
  have hdf : d < f := by
    apply Classical.byContradiction; intro hh
    have := domin hw (Int.le_of_lt hce) (show f ≤ d by omega)
    omega
  let i := min (a-c) (c-e)
  let j := min (d-b) (f-d)
  have hi : 0 < i := by dsimp [i]; omega
  have hj : 0 < j := by dsimp [j]; omega
  let m : Line := (c-i,d+j)
  let l : Line := (c+i,d-j)
  have gm : Grid n m := by
    simp only [Grid, m, i, j] at *; omega
  have gl : Grid n l := by
    simp only [Grid, l, i, j] at *; omega
  have nm : m ≠ (c,d) := by intro h; have := congrArg Prod.fst h; dsimp [m] at this; omega
  have nl : l ≠ (c,d) := by intro h; have := congrArg Prod.fst h; dsimp [l] at this; omega
  have balance (z : Point) : z.val l + z.val m = 2*z.val (c,d) := by
    simp [Point.val,l,m,Int.mul_add,Int.mul_sub]; omega
  have pm : p.val m < p.k := by
    by_cases h : c-e ≤ a-c
    · have hdom : u.val m ≤ u.val (e,f) := domin hu
                    (by dsimp [m,i]; omega) (by dsimp [m,j]; omega)
      have h' := below wu gc (by intro he; have := congrArg Prod.fst he; simp at this; omega) pc
      exact forced wu pa gm (by omega)
    · have hd : u.val (a,b) ≤ u.val l := by
        apply domin hu <;> dsimp [l,i,j] <;> omega
      have := balance u
      exact forced wu pa gm (by omega)
  have pl : p.val l < p.k := by
    by_cases h : d-b ≤ f-d
    · have hd : w.val l ≤ w.val (a,b) := by
        apply domin hw <;> dsimp [l,i,j] <;> try omega
      have h' := below ww ga (by intro he; have := congrArg Prod.fst he; simp at this; omega) pa
      exact forced ww pc gl (by omega)
    · have hd : w.val (e,f) ≤ w.val m := by
        apply domin hw <;> dsimp [m,i,j] <;> try omega
      have := balance w
      exact forced ww pc gl (by omega)
  have := below wv gm nm pm
  have := below wv gl nl pl
  have := balance v
  omega





/-- A list of at most k labels covers all supports. Repetitions are harmless. -/
def Bounded {α : Type} (k : Nat) (P : α → Prop) :=
  ∃ xs : List α, xs.length ≤ k ∧ ∀ a, P a → a ∈ xs

private theorem coverTwo {α : Type} {P : α → Prop}
    (h : ∀ a b c, P a → P b → P c → a ≠ b → b ≠ c → a ≠ c → False) :
    Bounded 2 P := by
  classical
  by_cases ha : ∃ a, P a
  · obtain ⟨a,ha⟩ := ha
    by_cases hb : ∃ b, P b ∧ a ≠ b
    · obtain ⟨b,hb,hab⟩ := hb
      exact ⟨[a,b], by simp, by
        intro c hc
        by_cases hca : c = a
        · simp [hca]
        by_cases hcb : c = b
        · simp [hcb]
        exact (h a b c ha hb hc hab (Ne.symm hcb) (Ne.symm hca)).elim⟩
    · exact ⟨[a], by simp, by grind⟩
  · exact ⟨[], by simp, by grind⟩

private theorem incompatible {S : Line → Prop} {D : Point → Prop} {p e f}
    (A : LeftWall S D p e) (B : LeftWall S D p f) (hn : e ≠ f)
    (h : ∀ q, D q → q.val e ≤ q.val f) : False := by
  obtain ⟨_,_,q,hq,eq,w⟩ := A
  have := below w B.1 (Ne.symm hn) B.2.1
  have := h q hq
  omega

theorem gridLeftTwo (n : Int) (p : Point) : Bounded 2 (LeftWall (Grid n) Full p) := by
  apply coverTwo
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ A B C ab bc ac
  have diff {i j k l : Int} (X : LeftWall (Grid n) Full p (i,j))
      (Y : LeftWall (Grid n) Full p (k,l)) (ne : (i,j) ≠ (k,l)) : i ≠ k := by
    rintro rfl
    by_cases h : j ≤ l
    · exact incompatible X Y ne (fun _ hq => domin hq (Int.le_refl _) h)
    · exact incompatible Y X (Ne.symm ne) (fun _ hq => domin hq (Int.le_refl _) (by omega))
  have := diff A B ab
  have := diff B C bc
  have := diff A C ac
  by_cases h : a > c <;> by_cases h' : c > e <;> by_cases h'' : a > e <;>
        first | omega | exact gridTriple (by omega) (by omega) A B C
                      | exact gridTriple (by omega) (by omega) A C B
                      | exact gridTriple (by omega) (by omega) B A C
                      | exact gridTriple (by omega) (by omega) B C A
                      | exact gridTriple (by omega) (by omega) C A B
                      | exact gridTriple (by omega) (by omega) C B A



/-- Full rectangle or reflected lower strip. Both have two horizontal boundaries. -/
inductive Strip | full | lower deriving DecidableEq
def Strip.inside : Strip → Point → Prop
  | .full => Full
  | .lower => Lower

def Strip.boundary (s : Strip) (top : Bool) (q : Point) : Prop :=
  if !top then q.t = 0 ∧ 0 < q.s else
    match s with
    | .full => q.s = 0 ∧ 0 < q.t
    | .lower => q.s = q.t ∧ 0 < q.t

/-- Reflection in the vertical centre line, exchanging left and right. -/
def reflect (n : Int) (p : Point) : Point := {p with k := n*(p.s+p.t)-p.k}
def mirror (n : Int) (e : Line) : Line := (n-e.1,n-e.2)

private theorem mirrorVal (n : Int) (q : Point) (e : Line) :
    q.val (mirror n e) = n*(q.s+q.t)-q.val e := by
  simp [Point.val,mirror,Int.mul_sub,Int.mul_add,Int.mul_comm]; omega

def Horizontal (S : Line → Prop) (s : Strip) (p : Point) (top : Bool) :=
  ∃ q, s.boundary top q ∧ ∀ e, S e →
    (if p.val e < p.k then q.val e < q.k else q.k < q.val e)

def Regular (S : Line → Prop) (p : Point) := ∀ e, S e → p.val e ≠ p.k

/-- Left and right labels both use left-oriented coordinates. -/
inductive Side | left (e : Line) | right (e : Line) | horizontal (top : Bool)
deriving DecidableEq, Repr
def Wall (S : Line → Prop) (n : Int) (s : Strip) (p : Point) : Side → Prop
  | .left e => LeftWall S s.inside p e
  | .right e => LeftWall S s.inside (reflect n p) e
  | .horizontal b => Horizontal S s p b

private theorem restrictLeft {S T : Line → Prop} {D E : Point → Prop} {p f}
    (h : LeftWall S D p f) (hf : T f) (hs : ∀ e, T e → S e)
    (hd : ∀ q, D q → E q) : LeftWall T E p f := by
  obtain ⟨_,hp,q,hq,eq,w⟩ := h
  exact ⟨hf,hp,q,hd q hq,eq,fun e he => w e (hs e he)⟩

private theorem fullOfInside {s : Strip} {q} (h : s.inside q) : Full q := by
  cases s with
  | full => exact h
  | lower => exact ⟨h.1,Int.lt_trans h.1 h.2⟩

private theorem coverOne {α : Type} {P : α → Prop}
    (h : ∀ e f, P e → P f → e ≠ f → False) : Bounded 1 P := by
  classical
  by_cases ha : ∃ a, P a
  · obtain ⟨a,ha⟩ := ha
    exact ⟨[a],by simp,by grind⟩
  · exact ⟨[],by simp,by grind⟩

private theorem capLeft (n : Int) (s : Strip) (p : Point) (b : Bool)
    (H : Horizontal (Grid n) s p b) : Bounded 1 (LeftWall (Grid n) s.inside p) := by
  obtain ⟨z,hz,wz⟩ := H
  apply coverOne
  rintro ⟨a,b'⟩ ⟨c,d⟩ A B ne
  have az := wz _ A.1
  have bz := wz _ B.1
  simp only [A.2.1,B.2.1,ite_true] at az bz
  -- The lexicographically best labelled grid point dominates both proposed walls.
  have contradictionWith (g : Line) (hg : Grid n g) (hz' : z.val g < z.k)
      (ha : ∀ q, s.inside q → q.val (a,b') ≤ q.val g)
      (hb : ∀ q, s.inside q → q.val (c,d) ≤ q.val g) : False := by
    have pg : p.val g < p.k := by
      apply Classical.byContradiction; intro h
      have := wz g hg
      simp [h] at this
      omega
    have eqv {f} (F : LeftWall (Grid n) s.inside p f)
        (hd : ∀ q, s.inside q → q.val f ≤ q.val g) : g = f := by
      apply Classical.byContradiction; intro hh
      obtain ⟨_,_,q,hq,eq,w⟩ := F
      have := below w hg hh pg
      have := hd q hq
      omega
    exact ne ((eqv A ha).symm.trans (eqv B hb))
  have ga := A.1
  have gb := B.1
  simp only [Grid] at ga gb
  cases b with
  | false =>
    obtain ⟨ht,hs⟩ : z.t = 0 ∧ 0 < z.s := hz
    apply contradictionWith (max a c,n) (by simp [Grid]; omega)
    · simp [Point.val,ht] at *
      by_cases h : a ≤ c <;> simp [Int.max_def,h] <;> assumption
    · intro q hq; apply domin (fullOfInside hq) <;> omega
    · intro q hq; apply domin (fullOfInside hq) <;> omega
  | true =>
    cases s with
    | full =>
      obtain ⟨hs,ht⟩ : z.s = 0 ∧ 0 < z.t := hz
      apply contradictionWith (n,max b' d) (by simp [Grid]; omega)
      · simp [Point.val,hs] at *
        by_cases h : b' ≤ d <;> simp [Int.max_def,h] <;> assumption
      · intro q hq; apply domin hq <;> omega
      · intro q hq; apply domin hq <;> omega
    | lower =>
      obtain ⟨hst,ht⟩ : z.s = z.t ∧ 0 < z.t := hz
      let total := max (a+b') (c+d)
      let x := min n total
      apply contradictionWith (x,total-x) (by dsimp [Grid,x,total]; omega)
      · simp only [Point.val,hst] at *
        rw [← Int.mul_add, show x+(total-x) = total by omega]
        dsimp [total]
        by_cases h : a+b' ≤ c+d <;>
          simp [Int.max_def,h,Int.mul_add] <;> assumption
      all_goals
        intro q hq
        have hpos : 0 ≤ q.s-q.t := by have := hq.2; omega
        have hpos' : 0 ≤ q.t := by have := hq.1; omega
        have eqn (u v : Int) : q.val (u,v) = (q.s-q.t)*u+q.t*(u+v) := by
          simp [Point.val,Int.sub_mul,Int.mul_add]; omega
        rw [eqn,eqn]
        apply Int.add_le_add
        · apply Int.mul_le_mul_of_nonneg_left _ hpos; dsimp [x,total]; omega
        · apply Int.mul_le_mul_of_nonneg_left _ hpos'; dsimp [x,total]; omega


private theorem mirrorCap {n p s b} (reg : Regular (Grid n) p)
    (h : Horizontal (Grid n) s p b) : Horizontal (Grid n) s (reflect n p) b := by
  obtain ⟨q,hq,w⟩ := h
  refine ⟨reflect n q,hq,?_⟩
  intro e ge
  have gm : Grid n (mirror n e) := by simp [Grid,mirror] at *; omega
  have hp := reg _ gm
  have hw := w _ gm
  simp only [mirrorVal] at hp hw
  simp only [reflect,Point.val] at *
  grind

private theorem gridTwoStrip {n : Int} {p : Point} {s : Strip} : Bounded 2 (LeftWall (Grid n) s.inside p) := by
  obtain ⟨xs,hx,w⟩ := gridLeftTwo n p
  exact ⟨xs,hx,fun e h => w e (restrictLeft h h.1 (fun _ x => x) (fun _ => fullOfInside))⟩

theorem chordSides (n : Int) (s : Strip) (p : Point) (reg : Regular (Grid n) p) :
    Bounded 4 (Wall (Grid n) n s p) := by
  classical
  by_cases H : ∃ b, Horizontal (Grid n) s p b
  · obtain ⟨b,h⟩ := H
    obtain ⟨l,hl,wl⟩ := capLeft n s p b h
    obtain ⟨r,hr,wr⟩ := capLeft n s _ b (mirrorCap reg h)
    refine ⟨l.map Side.left ++ r.map Side.right ++ [.horizontal false,.horizontal true],
      by simp; omega,?_⟩
    intro e he
    cases e with
    | left e => simp [wl e he]
    | right e => simp [wr e he]
    | horizontal b => cases b <;> simp
  · obtain ⟨l,hl,wl⟩ := gridTwoStrip (n:=n) (p:=p) (s:=s)
    obtain ⟨r,hr,wr⟩ := gridTwoStrip (n:=n) (p:=reflect n p) (s:=s)
    refine ⟨l.map Side.left ++ r.map Side.right, by simp; omega,?_⟩
    intro e he
    cases e with
    | left e => simp [wl e he]
    | right e => simp [wr e he]
    | horizontal b => exact (H ⟨b,he⟩).elim

theorem oneRowFour (n : Nat) (p : Point) (reg : Regular (Grid n) p) :
    Bounded 4 (Wall (Grid n) n .full p) := chordSides n .full p reg

private theorem pencilOne (n : Int) (right : Bool) (p : Point) :
    Bounded 1 (fun e => LeftWall (Lines n) Lower p e ∧
      (if right then RightFan n e else LeftFan n e)) := by
  apply coverOne
  intro e f A B ne
  have formula (q : Point) (g : Line)
      (hg : if right then RightFan n g else LeftFan n g) :
      q.val g = (q.s-q.t)*g.1 + (if right then q.t*(2*n) else 0) := by
    cases right <;> simp_all [RightFan,LeftFan,Point.val,Int.sub_mul,Int.mul_sub,Int.mul_neg]
    all_goals omega
  have ord {g h : Line} (G : if right then RightFan n g else LeftFan n g)
      (H : if right then RightFan n h else LeftFan n h) (le : g.1 ≤ h.1)
      (q : Point) (hq : Lower q) : q.val g ≤ q.val h := by
    rw [formula q g G,formula q h H]
    have := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ q.s-q.t by have := hq.2; omega)
    omega
  rcases Int.le_total e.1 f.1 with h|h
  · exact incompatible A.1 B.1 ne (ord A.2 B.2 h)
  · exact incompatible B.1 A.1 (Ne.symm ne) (ord B.2 A.2 h)

/-- The upper half is encoded after reflection in y=1. -/
theorem twoRowEight (n : Nat) (p : Point) (reg : Regular (Lines n) p) :
    Bounded 8 (Wall (Lines n) n .lower p) := by
  have inc (e : Line) : Grid n e → Lines n e := Or.inl
  obtain ⟨xs,hx,wx⟩ := chordSides n .lower p (fun e h => reg e (inc e h))
  have extra (q : Point) : ∃ l : List Line, l.length ≤ 2 ∧
      ∀ e, LeftWall (Lines n) Lower q e → ¬ Grid n e → e ∈ l := by
    obtain ⟨a,ha,wa⟩ := pencilOne n false q
    obtain ⟨b,hb,wb⟩ := pencilOne n true q
    refine ⟨a++b,by simp; omega,?_⟩
    intro e he hg
    rcases he.1 with h|h|h
    · exact (hg h).elim
    · exact List.mem_append_left _ (wa e ⟨he,h⟩)
    · exact List.mem_append_right _ (wb e ⟨he,h⟩)
  obtain ⟨l,hl,wl⟩ := extra p
  obtain ⟨r,hr,wr⟩ := extra (reflect n p)
  refine ⟨xs ++ (l.map Side.left ++ r.map Side.right),by simp; omega,?_⟩
  intro e he
  cases e with
  | horizontal b =>
    obtain ⟨q,hq,w⟩ := he
    exact List.mem_append_left _ (wx _ ⟨q,hq,fun e h => w e (inc e h)⟩)
  | left e =>
    by_cases hg : Grid n e
    · exact List.mem_append_left _ (wx (.left e) (restrictLeft he hg inc (fun _ h => h)))
    · simp [wl e he hg]
  | right e =>
    by_cases hg : Grid n e
    · exact List.mem_append_left _ (wx (.right e) (restrictLeft he hg inc (fun _ h => h)))
    · simp [wr e he hg]


/-- Weak inequalities describing the closed cell along a non-horizontal line. -/
def WeakAt (S : Line → Prop) (p : Point) (e : Line) (q : Point) :=
  q.val e = q.k ∧ ∀ f, S f →
    (if p.val f < p.k then q.val f ≤ q.k else q.k ≤ q.val f)

/-- Two distinct points on the segment, written with a common denominator. -/
def SegmentWall (S : Line → Prop) (s : Strip) (p : Point) (e : Line) :=
  S e ∧ p.val e < p.k ∧ ∃ u v, s.inside u ∧ s.inside v ∧
    u.s+u.t = v.s+v.t ∧ u.s ≠ v.s ∧ WeakAt S p e u ∧ WeakAt S p e v

private theorem uniqueThrough {u v : Point} {a b c d : Int}
    (ht : u.s+u.t = v.s+v.t) (hs : u.s ≠ v.s) (hp : 0 < u.s+u.t)
    (hu : u.val (a,b) = u.val (c,d)) (hv : v.val (a,b) = v.val (c,d)) :
    (a,b) = (c,d) := by
  simp only [Point.val] at hu hv
  have h : (u.s-v.s)*((a-c)-(b-d)) = 0 := by grind
  have : (a-c)-(b-d) = 0 := by rcases Int.mul_eq_zero.mp h with h|h <;> omega
  have h' : (u.s+u.t)*(b-d) = 0 := by grind
  rcases Int.mul_eq_zero.mp h' with h|h <;> simp_all <;> omega

private def shifted (q : Point) (e : Line) (m d : Int) : Point :=
  ⟨m*q.s+d, m*q.t-d, m*q.k+d*(e.1-e.2)⟩

private theorem shiftEval (q : Point) (e f : Line) (m d : Int) :
    (shifted q e m d).val f - (shifted q e m d).k =
    m*(q.val f-q.k)+d*((f.1-f.2)-(e.1-e.2)) := by
  simp only [Point.val,shifted]; grind

private theorem shiftInside {q : Point} {s : Strip} {e m d}
    (h : s.inside q) (hm : 3 ≤ m) (hd : d = 1 ∨ d = -1) :
    s.inside (shifted q e m d) := by
  have pos (v : Int) (hv : 0 < v) : 3 ≤ m*v := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show 0 ≤ m by omega)
    omega
  cases s with
  | full =>
    have := pos _ h.1
    have := pos _ h.2
    change 0 < m*q.t-d ∧ 0 < m*q.s+d
    omega
  | lower =>
    have := pos _ h.1
    have := pos (q.s-q.t) (by have := h.2; omega)
    rw [Int.mul_sub] at this
    change 0 < m*q.t-d ∧ m*q.t-d < m*q.s+d
    omega

/-- A strict single-line witness is equivalent to a positive-length side.
    B bounds endpoint differences of the finite line set. -/
theorem segmentWall_iff {S : Line → Prop} {s : Strip} {p : Point} {e : Line}
    (B : Int) (hB : 0 ≤ B) (bound : ∀ f, S f → -B ≤ f.1-f.2 ∧ f.1-f.2 ≤ B) :
    SegmentWall S s p e ↔ LeftWall S s.inside p e := by
  constructor
  · rintro ⟨he,pe,u,v,iu,iv,ht,hs,⟨eu,wu⟩,⟨ev,wv⟩⟩
    let q : Point := ⟨u.s+v.s,u.t+v.t,u.k+v.k⟩
    have sum (f : Line) : q.val f = u.val f + v.val f := by
      simp [q,Point.val,Int.add_mul]; omega
    refine ⟨he,pe,q,?_,by rw [sum,eu,ev],?_⟩
    · cases s <;> exact ⟨Int.add_pos iu.1 iv.1, by
        first | exact Int.add_pos iu.2 iv.2 | exact Int.add_lt_add iu.2 iv.2⟩
    · intro f hf hn
      have h1 := wu f hf
      have h2 := wv f hf
      have diff : ¬ (u.val f = u.k ∧ v.val f = v.k) := by
        rintro ⟨x,y⟩
        have hfull := fullOfInside iu
        exact hn (uniqueThrough ht hs (Int.add_pos hfull.2 hfull.1) (x.trans eu.symm) (y.trans ev.symm))
      rw [sum]; change (if _ then _ < u.k+v.k else u.k+v.k < _)
      split <;> rename_i h <;> simp [h] at h1 h2 <;> omega
  · rintro ⟨he,pe,q,iq,eq,w⟩
    let m := 2*B+3
    have hm : 3 ≤ m := by dsimp [m]; omega
    have shift (d : Int) (hd : d = 1 ∨ d = -1) : WeakAt S p e (shifted q e m d) := by
      have onEdge : (shifted q e m d).val e = (shifted q e m d).k := by
        have := shiftEval q e e m d; simp [eq] at this; omega
      refine ⟨onEdge,?_⟩
      intro f hf
      by_cases same : f = e
      · subst f; simp [pe,onEdge]
      have hh := w f hf same
      have off := shiftEval q e f m d
      have b1 := bound f hf
      have b2 := bound e he
      have scale (i : Int) (hi : 1 ≤ i) : m ≤ m*i := by
        have := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ m by omega)
        omega
      split <;> rename_i h <;> simp [h] at hh
      · have big := scale (q.k-q.val f) (by omega)
        rw [Int.mul_sub] at big off
        rcases hd with rfl|rfl <;> simp [m] at off big ⊢ <;> omega
      · have big := scale (q.val f-q.k) (by omega)
        rw [Int.mul_sub] at big off
        rcases hd with rfl|rfl <;> simp [m] at off big ⊢ <;> omega
    exact ⟨he,pe,shifted q e m 1,shifted q e m (-1),
      shiftInside iq hm (Or.inl rfl),shiftInside iq hm (Or.inr rfl),
      by simp [shifted] <;> omega,by simp [shifted] <;> omega,
      shift 1 (Or.inl rfl),shift (-1) (Or.inr rfl)⟩


def HorizontalSegment (S : Line → Prop) (s : Strip) (p : Point) (b : Bool) :=
  ∃ u v, s.boundary b u ∧ s.boundary b v ∧ u.s = v.s ∧ u.t = v.t ∧ u.k < v.k ∧
    ∀ e, S e → (if p.val e < p.k then u.val e ≤ u.k else v.k ≤ v.val e)

theorem horizontalSegment_iff {S s p b} :
    HorizontalSegment S s p b ↔ Horizontal S s p b := by
  constructor
  · rintro ⟨u,v,bu,_,hs,ht,hk,w⟩
    let q : Point := ⟨2*u.s,2*u.t,u.k+v.k⟩
    refine ⟨q,?_,?_⟩
    · cases b <;> cases s <;> simp [Strip.boundary,q] at bu ⊢ <;> omega
    · intro e he
      have := w e he
      have eq : q.val e = 2*u.val e := by simp [q,Point.val]; grind
      have eq' : v.val e = u.val e := by simp [Point.val,hs,ht]
      change (if _ then _ < u.k+v.k else u.k+v.k < _)
      split <;> rename_i h <;> simp [h] at this <;> omega
  · rintro ⟨q,bq,w⟩
    let u : Point := ⟨2*q.s,2*q.t,2*q.k-1⟩
    let v : Point := ⟨2*q.s,2*q.t,2*q.k+1⟩
    refine ⟨u,v,?_,?_,rfl,rfl,by dsimp [u,v]; omega,?_⟩
    · cases b <;> cases s <;> simp [Strip.boundary,u] at bq ⊢ <;> omega
    · cases b <;> cases s <;> simp [Strip.boundary,v] at bq ⊢ <;> omega
    · intro e he
      have := w e he
      have eq : u.val e = 2*q.val e := by simp [u,Point.val]; grind
      have eq' : v.val e = u.val e := rfl
      change (if _ then _ ≤ 2*q.k-1 else 2*q.k+1 ≤ _)
      split <;> rename_i h <;> simp [h] at this <;> omega

/-- A chamber represented by an interior rational point and its strict signs. -/
structure Cell (n : Nat) (s : Strip) (S : Line → Prop) where
  point : Point
  interior : s.inside point
  xPos : 0 < point.k
  xBound : point.k < (n : Int)*(point.s+point.t)
  regular : Regular S point

def SegmentSide (n : Nat) (S : Line → Prop) (s : Strip) (p : Point) : Side → Prop
  | .left e => SegmentWall S s p e
  | .right e => SegmentWall S s (reflect n p) e
  | .horizontal b => HorizontalSegment S s p b

private theorem segmentCover {n k : Nat} {S s p} (B : Int) (hB : 0 ≤ B)
    (bd : ∀ f, S f → -B ≤ f.1-f.2 ∧ f.1-f.2 ≤ B)
    (h : Bounded k (Wall S n s p)) : Bounded k (SegmentSide n S s p) := by
  obtain ⟨xs,hx,wx⟩ := h
  refine ⟨xs,hx,?_⟩
  intro e he
  cases e with
  | left e => exact wx (.left e) ((segmentWall_iff B hB bd).mp he)
  | right e => exact wx (.right e) ((segmentWall_iff B hB bd).mp he)
  | horizontal b => exact wx (.horizontal b) (horizontalSegment_iff.mp he)

theorem oneRowSegmentBound (n : Nat) (c : Cell n .full (Grid n)) :
    Bounded 4 (SegmentSide n (Grid n) .full c.point) := by
  apply segmentCover n (by omega) _ (oneRowFour n c.point c.regular)
  intro f hf; simp [Grid] at hf; omega

/-- Faces in either half, using inward height measured from that half's outer row. -/
theorem twoRowSegmentBound (n : Nat) (c : Cell n .lower (Lines n)) :
    Bounded 8 (SegmentSide n (Lines n) .lower c.point) := by
  apply segmentCover (2*n) (by omega) _ (twoRowEight n c.point c.regular)
  intro f hf
  rcases hf with h|h|h <;> simp [Grid,LeftFan,RightFan] at h <;> omega


private def indexList (n : Nat) := (List.range (n+1)).map Int.ofNat

private theorem memIndex {n : Nat} {a : Int} (ha : 0 ≤ a) (hb : a ≤ n) :
    a ∈ indexList n := by
  apply List.mem_map.mpr
  exact ⟨a.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg ha⟩

private def candidates (n : Nat) : List Line :=
  (indexList n).flatMap fun a =>
    ((a,-a) :: (a,2*(n : Int)-a) :: (indexList n).map (fun b => (a,b)))

private theorem memCandidates {n : Nat} {f : Line} (hf : Lines n f) :
    f ∈ candidates n := by
  obtain ⟨a,b⟩ := f
  apply List.mem_flatMap.mpr
  rcases hf with h|h|h
  · exact ⟨a,memIndex h.1 h.2.1, by simp [memIndex h.2.2.1 h.2.2.2]⟩
  · simp only [LeftFan] at h
    obtain ⟨ha,hb,rfl⟩ := h
    exact ⟨a,memIndex (by omega) hb,by simp⟩
  · simp only [RightFan] at h
    obtain ⟨ha,hb,rfl⟩ := h
    exact ⟨a,memIndex ha (by omega),by simp⟩

set_option maxRecDepth 8192 in
private def entryOK (n : Nat) (p : Point) (entry : Side × Point) : Bool :=
  let (side,q) := entry
  let test (r : Point) (e : Line) :=
    decide ((Grid n e ∨ LeftFan n e ∨ RightFan n e) ∧
      r.val e < r.k ∧ Lower q ∧ q.val e = q.k) &&
    (candidates n).all fun f => decide (f = e ∨
      (if r.val f < r.k then q.val f < q.k else q.k < q.val f))
  match side with
  | .left e => test p e
  | .right e => test (reflect n p) e
  | .horizontal _ => false

private theorem entrySound {n p z} (h : entryOK n p z = true) :
    Wall (Lines n) n .lower p z.1 := by
  obtain ⟨side,q⟩ := z
  cases side with
  | horizontal => simp [entryOK] at h
  | _ e =>
    simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨h.1.1,h.1.2.1,q,h.1.2.2.1,h.1.2.2.2,fun f hf hn =>
      (h.2 f (memCandidates hf)).resolve_left hn⟩

private theorem certLower {n k : Nat} {p : Point} (xs : List (Side × Point))
    (ok : xs.all (entryOK n p) = true) (nd : (xs.map Prod.fst).Nodup)
    (len : k < xs.length) : ¬ Bounded k (Wall (Lines n) n .lower p) := by
  rintro ⟨ys,hy,wy⟩
  have sub : xs.map Prod.fst ⊆ ys := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact wy _ (entrySound (List.all_eq_true.mp ok _ hz))
  have := nd.length_le_of_subset sub
  simp at this; omega

private def walls9 : List (Side × Point) := [
  (.left (7,-7),⟨505,111,2758⟩), (.left (5,2),⟨89,21,487⟩),
  (.left (4,6),⟨111,29,618⟩), (.left (1,17),⟨351,97,2000⟩),
  (.right (1,17),⟨351,97,2000⟩), (.right (4,6),⟨111,29,618⟩),
  (.right (5,2),⟨89,21,487⟩), (.right (7,-7),⟨505,111,2758⟩)]

private def walls18 : List (Side × Point) := [
  (.left (14,-14),⟨1973,463,21140⟩), (.left (10,3),⟨169,41,1813⟩),
  (.left (7,15),⟨191,49,2072⟩), (.left (2,34),⟨1633,431,17920⟩),
  (.right (7,18),⟨342,88,3978⟩), (.right (11,2),⟨169,41,1941⟩),
  (.right (15,-15),⟨1973,463,22650⟩)]

private theorem regCert {n : Nat} {p : Point}
    (h : (candidates n).all (fun e => decide (p.val e ≠ p.k)) = true) :
    Regular (Lines n) p := fun e he =>
  of_decide_eq_true (List.all_eq_true.mp h e (memCandidates he))

set_option maxRecDepth 8192 in
theorem eightAtNine : ∃ c : Cell 9 .lower (Lines 9),
    ¬ Bounded 7 (Wall (Lines 9) 9 .lower c.point) := by
  let p : Point := ⟨8,2,45⟩
  exact ⟨⟨p,by change Lower p; decide,by decide,by decide,regCert (by decide)⟩,
    certLower walls9 (by decide) (by decide) (by decide)⟩

set_option maxRecDepth 8192 in
theorem sevenAtEighteen : ∃ c : Cell 18 .lower (Lines 18),
    ¬ Bounded 6 (Wall (Lines 18) 18 .lower c.point) := by
  let p : Point := ⟨8,2,87⟩
  exact ⟨⟨p,by change Lower p; decide,by decide,by decide,regCert (by decide)⟩,
    certLower walls18 (by decide) (by decide) (by decide)⟩


private theorem mirrorLines {n : Nat} {e : Line} (h : Lines n e) : Lines n (mirror n e) := by
  rcases h with h|h|h
  · left; simp [Grid,mirror] at *; omega
  · right; right; simp [LeftFan,RightFan,mirror] at *; omega
  · right; left; simp [LeftFan,RightFan,mirror] at *; omega

private theorem reflectedCap {n : Nat} {p b} (reg : Regular (Lines n) p)
    (h : Horizontal (Lines n) .lower p b) :
    Horizontal (Lines n) .lower (reflect n p) b := by
  obtain ⟨q,hq,w⟩ := h
  refine ⟨reflect n q,hq,?_⟩
  intro e ge
  have gm := mirrorLines ge
  have hp := reg _ gm
  have hw := w _ gm
  simp only [mirrorVal] at hp hw
  simp only [reflect,Point.val] at *
  grind

private theorem capExtra {n : Nat} {p b} (hp : p.k < (n : Int)*(p.s+p.t))
    (cap : Horizontal (Lines n) .lower p b) :
    Bounded 1 (fun e => LeftWall (Lines n) Lower p e ∧ ¬ Grid n e) := by
  obtain ⟨q,hq,wh⟩ := cap
  cases b with
  | false =>
    obtain ⟨ht,_⟩ : q.t = 0 ∧ 0 < q.s := hq
    obtain ⟨xs,hx,wx⟩ := pencilOne n true p
    refine ⟨xs,hx,?_⟩
    intro e ⟨he,ng⟩
    rcases he.1 with g|l|r
    · exact (ng g).elim
    · let f : Line := (e.1,n)
      have gf : Grid n f := by dsimp [Grid,f]; have := l.1; have := l.2.1; omega
      have ne : f ≠ e := by
        intro eq
        have := congrArg Prod.snd eq
        have := l.2.2; have := l.1; dsimp [f] at *; omega
      have signE := wh e he.1
      simp [he.2.1] at signE
      have same : q.val f = q.val e := by simp [Point.val,f,ht]
      have signF := wh f (Or.inl gf)
      have pf : p.val f < p.k := by grind
      obtain ⟨_,_,z,hz,ez,wz⟩ := he
      have := below wz (Or.inl gf) ne pf
      have hd : z.val e ≤ z.val f := domin (fullOfInside (s:=.lower) hz)
        (Int.le_refl _) (by have := l.2.2; have := l.1; omega)
      omega
    · exact wx e ⟨he,r⟩
  | true =>
    obtain ⟨hst,_⟩ : q.s = q.t ∧ 0 < q.t := hq
    obtain ⟨xs,hx,wx⟩ := pencilOne n false p
    refine ⟨xs,hx,?_⟩
    intro e ⟨he,ng⟩
    rcases he.1 with g|l|r
    · exact (ng g).elim
    · exact wx e ⟨he,l⟩
    · have gn : Lines n (n,n) := Or.inl ⟨by omega,by omega,by omega,by omega⟩
      have hh := wh _ gn
      have pp : ¬ p.val (n,n) < p.k := by
        simp [Point.val] at *; grind
      simp only [pp,ite_false] at hh
      have heq : q.val e = q.val (n,n) := by
        have := r.2.2
        simp [Point.val,hst]; grind
      have eh := wh e he.1
      simp only [he.2.1,ite_true] at eh
      omega

/-- The six-side estimate for every face with a horizontal side, at every width. -/
theorem horizontalFaceSix {n : Nat} (c : Cell n .lower (Lines n)) {b}
    (cap : Horizontal (Lines n) .lower c.point b) :
    Bounded 6 (Wall (Lines n) n .lower c.point) := by
  have inc (e : Line) : Grid n e → Lines n e := Or.inl
  obtain ⟨xs,hx,wx⟩ := chordSides n .lower c.point (fun e h => c.regular e (inc e h))
  obtain ⟨l,hl,wl⟩ := capExtra c.xBound cap
  have hp : (reflect n c.point).k < (n : Int)*(c.point.s+c.point.t) := by
    have := c.xPos; dsimp [reflect]; omega
  obtain ⟨r,hr,wr⟩ := capExtra (p:=reflect n c.point) hp (reflectedCap c.regular cap)
  refine ⟨xs ++ (l.map Side.left ++ r.map Side.right),by simp; omega,?_⟩
  intro e he
  cases e with
  | horizontal b =>
    obtain ⟨q,hq,w⟩ := he
    exact List.mem_append_left _ (wx _ ⟨q,hq,fun e h => w e (inc e h)⟩)
  | left e =>
    by_cases hg : Grid n e
    · exact List.mem_append_left _ (wx (.left e) (restrictLeft he hg inc (fun _ h => h)))
    · simp [wl e ⟨he,hg⟩]
  | right e =>
    by_cases hg : Grid n e
    · exact List.mem_append_left _ (wx (.right e) (restrictLeft he hg inc (fun _ h => h)))
    · simp [wr e ⟨he,hg⟩]


/-- Physical lattice vertices before selecting either half of the rectangle. -/
def BoundaryVertex (n : Nat) (x y : Int) :=
  (0 ≤ x ∧ x ≤ n ∧ (y = 0 ∨ y = 2)) ∨ ((x = 0 ∨ x = n) ∧ y = 1)

def inwardHeight (upper : Bool) (y : Int) := if upper then 2-y else y

private theorem boundaryInward {n x y} (u : Bool) :
    BoundaryVertex n x (inwardHeight u y) ↔ BoundaryVertex n x y := by
  cases u <;> simp [BoundaryVertex,inwardHeight] <;> omega

/-- A physical segment from the outer row to a vertex strictly inward.
    The endpoints are distinct since their inward heights differ. -/
def BoundaryChord (n : Nat) (upper : Bool) (e : Line) :=
  ∃ y x' y' : Int, BoundaryVertex n e.1 y ∧ BoundaryVertex n x' y' ∧
    inwardHeight upper y = 0 ∧ 0 < inwardHeight upper y' ∧
    2*x' = (2-inwardHeight upper y')*e.1 + inwardHeight upper y'*e.2

theorem boundaryChord_iff (n : Nat) (upper : Bool) (e : Line) :
    BoundaryChord n upper e ↔ Lines n e := by
  constructor
  · rintro ⟨y,x',y',hv,hw,hy,hy',eq⟩
    replace hv := (boundaryInward upper).mpr hv
    replace hw := (boundaryInward upper).mpr hw
    rw [hy] at hv
    have base : 0 ≤ e.1 ∧ e.1 ≤ n := by simp [BoundaryVertex] at hv; omega
    rcases hw with ⟨_,_,h|h⟩|⟨h|h,h'⟩
    · omega
    · left; rw [h] at eq; simp [Grid]; omega
    · rw [h'] at eq
      simp at eq
      by_cases z : e.1 = 0
      · left; simp [Grid]; omega
      · right; left; simp [LeftFan]; omega
    · rw [h'] at eq
      simp at eq
      by_cases z : e.1 = n
      · left; simp [Grid]; omega
      · right; right; simp [RightFan]; omega
  · intro h
    have make (x v : Int) (ha : 0 ≤ e.1 ∧ e.1 ≤ n) (hb : BoundaryVertex n x v)
        (hv : 0 < v) (eq : 2*x = (2-v)*e.1+v*e.2) : BoundaryChord n upper e := by
      have outer : BoundaryVertex n e.1 0 := Or.inl ⟨ha.1,ha.2,Or.inl rfl⟩
      refine ⟨inwardHeight upper 0,x,inwardHeight upper v,
        (boundaryInward upper).mpr outer,(boundaryInward upper).mpr hb,?_⟩
      cases upper <;> simp [inwardHeight,show 2-(2-v) = v by omega] <;> omega
    rcases h with h|h|h
    · apply make e.2 2 ⟨h.1,h.2.1⟩ (Or.inl ⟨h.2.2.1,h.2.2.2,Or.inr rfl⟩) (by decide)
      simp
    · apply make 0 1 ⟨by have := h.1; omega,h.2.1⟩ (Or.inr ⟨Or.inl rfl,rfl⟩) (by decide)
      simp [h.2.2]; omega
    · apply make n 1 ⟨h.1,by have := h.2.1; omega⟩ (Or.inr ⟨Or.inr rfl,rfl⟩) (by decide)
      simp [h.2.2]; omega

theorem boundarySegmentBound (n : Nat) (upper : Bool)
    (c : Cell n .lower (BoundaryChord n upper)) :
    Bounded 8 (SegmentSide n (BoundaryChord n upper) .lower c.point) := by
  have eq : BoundaryChord n upper = Lines n :=
    funext fun e => propext (boundaryChord_iff n upper e)
  revert c
  rw [eq]
  exact twoRowSegmentBound n


/-- At height U=u/v in the fan chart, this is v times the chord abscissa X. -/
def projected (e : Line) (u v : Int) := v*e.1+u*(e.1+e.2)

/-- A small odd numerator supplies an explicit pair of grid chords. Their
    average passes through the fan corner; both meet at U=h/(2d). -/
theorem symmetricGridCut {n A k h d : Int} (hk : 0 < k) (ha : k ≤ A)
    (han : A ≤ n) (hh : 0 < h) (hd : h ≤ d) (hs : 3*d ≤ k)
    (ok : ∃ j, k = 2*j+1) (oh : ∃ j, h = 2*j+1) :
    ∃ f g : Line, Grid n f ∧ Grid n g ∧ f ≠ g ∧
      projected f k (2*n) + projected g k (2*n) = 4*n*A ∧
      projected f h (2*d) = projected g h (2*d) := by
  obtain ⟨j,rfl⟩ := ok
  obtain ⟨b,rfl⟩ := oh
  let i := A-j+b
  let i' := A-j-b-1
  let f : Line := (i,n-d-i)
  let g : Line := (i',n+d-i')
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · dsimp [Grid,f,i]; omega
  · dsimp [Grid,g,i']; omega
  · intro he
    have := congrArg Prod.fst he
    dsimp [f,g,i,i'] at this; omega
  · dsimp [projected,f,g,i,i']; grind
  · dsimp [projected,f,g,i,i']; grind

/-- Exact conversion between strict witnesses and segment sides for the physical lines. -/
theorem boundarySide_iff (n : Nat) (u : Bool) (p : Point) (side : Side) :
    SegmentSide n (BoundaryChord n u) .lower p side ↔ Wall (Lines n) n .lower p side := by
  rw [show BoundaryChord n u = Lines n from funext fun e => propext (boundaryChord_iff n u e)]
  have bd (f : Line) (hf : Lines n f) : -(2*(n : Int)) ≤ f.1-f.2 ∧ f.1-f.2 ≤ 2*n := by
    rcases hf with h|h|h <;> simp [Grid,LeftFan,RightFan] at * <;> omega
  cases side with
  | horizontal => exact horizontalSegment_iff
  | left | right => exact segmentWall_iff _ (by omega) bd

theorem horizontalBoundarySix (n : Nat) (u : Bool) (c : Cell n .lower (BoundaryChord n u))
    {b} (hb : SegmentSide n (BoundaryChord n u) .lower c.point (.horizontal b)) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  have eqn : BoundaryChord n u = Lines n := funext fun e => propext (boundaryChord_iff n u e)
  let c' : Cell n .lower (Lines n) :=
    ⟨c.point,c.interior,c.xPos,c.xBound,by rw [← eqn]; exact c.regular⟩
  obtain ⟨xs,len,cover⟩ := horizontalFaceSix c' ((boundarySide_iff ..).mp hb)
  exact ⟨xs,len,fun e he => cover e ((boundarySide_iff ..).mp he)⟩

private theorem physicalLower {n cap : Nat} (u : Bool)
    (h : ∃ c : Cell n .lower (Lines n), ¬ Bounded cap (Wall (Lines n) n .lower c.point)) :
    ∃ c : Cell n .lower (BoundaryChord n u),
      ¬ Bounded cap (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨⟨c.point,c.interior,c.xPos,c.xBound,fun e he =>
    c.regular e ((boundaryChord_iff ..).mp he)⟩,?_⟩
  rintro ⟨xs,len,cover⟩
  exact hc ⟨xs,len,fun e he => cover e ((boundarySide_iff n u ..).mpr he)⟩

theorem physicalSharpExamples (u : Bool) :
    (∃ c : Cell 9 .lower (BoundaryChord 9 u),
      ¬ Bounded 7 (SegmentSide 9 (BoundaryChord 9 u) .lower c.point)) ∧
    (∃ c : Cell 18 .lower (BoundaryChord 18 u),
      ¬ Bounded 6 (SegmentSide 18 (BoundaryChord 18 u) .lower c.point)) :=
  ⟨physicalLower u eightAtNine,physicalLower u sevenAtEighteen⟩

/-- The residual after clearing the positive denominator of the projective chart.
    The two chart coordinates here are x=t*D*(X-A) and z=D*(t*U-1). -/
theorem chartGridResidual (p : Point) (A j t h D : Int) :
    (t*j+h)*(D*(t*p.t-(p.s-p.t))) - t*D*(p.k-A*(p.s-p.t)) + D*h*(p.s-p.t) =
    D*t*(p.val (A-j,(t+1)*j+h-A)-p.k) := by
  simp only [Point.val]
  grind

/-- Endpoint comparison in the normalized chart. All denominators are positive. -/
theorem chartPinch {l r z den a b : Int} (hl : 0 < l) (hr : 0 < r) (hd : 0 < den)
    (lower : a*den < l*z) (upper : r*z < b*den) : a*r < b*l := by
  have h₁ := Int.mul_lt_mul_of_pos_left lower hr
  have h₂ := Int.mul_lt_mul_of_pos_left upper hl
  apply Classical.byContradiction
  intro neg
  have hn : b*l ≤ a*r := by omega
  have h₃ := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hd)
  grind

/-- A block of floor(k/a)+1 consecutive residues with step a comes within a of
    a multiple of k from each side. Reverse the block for a negative step. -/
theorem columnBlockRounding (start k a : Int) (ha : 0 < a) (hk : a ≤ k) :
    (∃ i m : Int, 0 ≤ i ∧ i ≤ k/a ∧ 0 ≤ start+a*i-k*m ∧ start+a*i-k*m < a) ∧
    (∃ i m : Int, 0 ≤ i ∧ i ≤ k/a ∧ 0 < k*m-(start+a*i) ∧ k*m-(start+a*i) ≤ a) := by
  let r := start % k
  let i := (k-1-r)/a
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < k := Int.emod_lt_of_pos _ (by omega)
  have base : r + k*(start/k) = start := Int.emod_add_mul_ediv ..
  have hi : 0 ≤ i := Int.ediv_nonneg (by omega) (by omega)
  have cap : i ≤ k/a := Int.ediv_le_ediv ha (by omega)
  have rem := Int.emod_add_mul_ediv (k-1-r) a
  have remLo := Int.emod_nonneg (k-1-r) (show a ≠ 0 by omega)
  have remHi := Int.emod_lt_of_pos (k-1-r) ha
  change (k-1-r)%a + a*i = k-1-r at rem
  have near : k-a ≤ r+a*i ∧ r+a*i < k := by omega
  constructor
  · by_cases h : i+1 ≤ k/a
    · exact ⟨i+1,start/k+1,by omega,h,by grind,by grind⟩
    · have eq : i = k/a := by omega
      have remK := Int.emod_add_mul_ediv k a
      rw [← eq] at remK
      have remKH := Int.emod_lt_of_pos k ha
      exact ⟨0,start/k,by omega,by omega,by grind,by grind⟩
  · exact ⟨i,start/k+1,hi,cap,by grind,by grind⟩

/-- Integer form of the last step of the column-spacing estimate (n>361, k>n/2). -/
theorem columnDeviationSix {a k : Int} (hk : 181 ≤ k) (ha : 0 ≤ a) (half : 2*a ≤ k)
    (spacing : 2*a*(2*k-3*a) < 24*k+30*a) : a ≤ 6 := by
  have h₁ := Int.mul_nonneg ha (show 0 ≤ k-2*a by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-2*a by omega) (show 0 ≤ (15:Int) by decide)
  have hak : a*k < 39*k := by grind
  have small : a < 39 := by
    apply Classical.byContradiction
    intro neg
    have hn : 39 ≤ a := by omega
    have := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ k by omega)
    omega
  apply Classical.byContradiction
  intro bad
  have coarse := Int.mul_nonneg (show 0 ≤ a-7 by omega) (show 0 ≤ 4*k-6*a-30 by omega)
  by_cases large : 10 ≤ a
  · have product := Int.mul_nonneg (show 0 ≤ a-10 by omega) (show 0 ≤ 4*k-6*a-30 by omega)
    grind
  · grind

/-- The two near-endpoint column tests force a small deviation. B is the
    block length; the two endpoint bounds are written with denominators cleared. -/
theorem columnEndpointDeviation {n k A l h a B : Int} (hk : 181 ≤ k) (hkn : k ≤ n)
    (hA : A ≤ n) (pos : 0 < a) (half : 2*a ≤ k) (block : a*B ≤ a+k)
    (left : (2*n+k)*l ≤ A*k + (2*n+k)*B)
    (right : (A+n)*k - (2*n+k)*B ≤ (2*n+k)*h)
    (spacing : 2*n*(h-l) < a*(h+l+2)) : a ≤ 6 := by
  have hn : 0 < n := by omega
  have vpos : 0 < 2*n+k := by omega
  have hl := Int.mul_le_mul_of_nonneg_left left (show 0 ≤ 2*n+a by omega)
  have hr := Int.mul_le_mul_of_nonneg_left right (show 0 ≤ 2*n-a by omega)
  have hs := Int.mul_lt_mul_of_pos_left spacing vpos
  have hAk := Int.mul_le_mul_of_nonneg_right hA (show 0 ≤ k by omega)
  have hAa := Int.mul_le_mul_of_nonneg_left hAk (show 0 ≤ a by omega)
  have raw : (2*n-3*a)*n*k < (4*n*B+2*a)*(2*n+k) := by grind
  have hraw := Int.mul_lt_mul_of_pos_left raw pos
  have hstep := Int.mul_le_mul_of_nonneg_left block
    (Int.mul_nonneg (show 0 ≤ 4*n by omega) (Int.le_of_lt vpos))
  have strong : a*(2*n-3*a)*n*k < (4*n*(a+k)+2*a*a)*(2*n+k) := by grind
  have cmp : (2*k-3*a)*(2*n+k) ≤ 3*k*(2*n-3*a) := by
    have := Int.mul_nonneg (show 0 ≤ n-k by omega) (show 0 ≤ 2*k+6*a by omega)
    grind
  have cmp' := Int.mul_le_mul_of_nonneg_left cmp
    (Int.mul_nonneg (Int.le_of_lt pos) (Int.le_of_lt hn))
  have reduced : a*(2*k-3*a)*(2*n+k)*n < 3*(4*n*(a+k)+2*a*a)*(2*n+k) := by grind
  have hred : a*(2*k-3*a)*n < 3*(4*n*(a+k)+2*a*a) := by
    apply Classical.byContradiction
    intro neg
    have le : 3*(4*n*(a+k)+2*a*a) ≤ a*(2*k-3*a)*n := by omega
    have := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt vpos)
    grind
  apply columnDeviationSix hk (Int.le_of_lt pos) half
  apply Classical.byContradiction
  intro neg
  have le : 24*k+30*a ≤ 2*a*(2*k-3*a) := by omega
  have := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt hn)
  have := Int.mul_nonneg (show 0 ≤ n-2*a by omega) (Int.le_of_lt pos)
  grind

/-- Choose a grid-column index within each end block with the desired rounding direction. -/
private theorem nearColumn (n k a t J : Int) (ha : 0 < a) (hk : a ≤ k)
    (hs : 2*n = t*k+a ∨ 2*n = t*k-a) (above : Bool) :
    ∃ j m : Int, J ≤ j ∧ j ≤ J+k/a ∧
      (if above then 0 ≤ k*m-2*n*j ∧ k*m-2*n*j ≤ a
       else 0 ≤ 2*n*j-k*m ∧ 2*n*j-k*m ≤ a) := by
  have useBlock (base dir : Int) (step : 2*n*dir = t*k*dir+a)
      (bounds : ∀ i : Int, 0 ≤ i → i ≤ k/a → J ≤ base+dir*i ∧ base+dir*i ≤ J+k/a) :
      ∃ j m : Int, J ≤ j ∧ j ≤ J+k/a ∧
        (if above then 0 ≤ k*m-2*n*j ∧ k*m-2*n*j ≤ a
         else 0 ≤ 2*n*j-k*m ∧ 2*n*j-k*m ≤ a) := by
    obtain ⟨down,up⟩ := columnBlockRounding (2*n*base) k a ha hk
    cases above
    · obtain ⟨i,m,il,ir,lo,hi⟩ := down
      have eq := congrArg (fun x : Int => x*i) step
      exact ⟨base+dir*i,m+t*dir*i,(bounds _ il ir).1,(bounds _ il ir).2,by simp; grind⟩
    · obtain ⟨i,m,il,ir,lo,hi⟩ := up
      have eq := congrArg (fun x : Int => x*i) step
      exact ⟨base+dir*i,m+t*dir*i,(bounds _ il ir).1,(bounds _ il ir).2,by simp; grind⟩
  rcases hs with plus|minus
  · exact useBlock J 1 (by grind) (by intros; grind)
  · exact useBlock (J+k/a) (-1) (by grind) (by intros; grind)

/-- A common strict endpoint solution for all interior columns forces |2n-tk| ≤ 6.
    num/den represents the reciprocal height T' on the opposite fan wall. -/
theorem spanningColumnDeviation {n k A D t a num den : Int}
    (hk : 181 ≤ k) (hkn : k ≤ n) (kA : k ≤ A) (hA : A ≤ n) (low : 2*n ≤ 4*k)
    (half : 2*a ≤ k) (hs : 2*n = t*k+a ∨ 2*n = t*k-a)
    (dir : D = 1 ∨ D = -1) (hd : 0 < den)
    (col : ∀ j m : Int, A*k < (2*n+k)*j → (2*n+k)*j < (A+n)*k →
      (k*m ≤ 2*n*j → m*den < (j+D)*num) ∧
      (2*n*j ≤ k*m → (j+D)*num < m*den)) : a ≤ 6 := by
  by_cases done : a ≤ 6
  · exact done
  have pos : 0 < a := by omega
  let V := 2*n+k
  let B := k/a+1
  let J := A*k/V+1
  let H := ((A+n)*k-1)/V
  have vp : 0 < V := by dsimp [V]; omega
  have width : a*B ≤ a+k := by
    have := Int.emod_add_mul_ediv k a
    have := Int.emod_nonneg k (show a ≠ 0 by omega)
    dsimp [B]; grind
  have bpos : 1 ≤ B := by
    have := Int.ediv_nonneg (show 0 ≤ k by omega) (Int.le_of_lt pos)
    dsimp [B]; omega
  have span : 3*B < k := by
    have := Int.mul_nonneg (show 0 ≤ a-7 by omega) (show 0 ≤ B-1 by omega)
    grind
  have gap : V*B < n*k := by
    have := Int.mul_lt_mul_of_pos_left span (show 0 < n by omega)
    have := Int.mul_nonneg (show 0 ≤ 3*n-V by dsimp [V]; omega) (show 0 ≤ B by omega)
    grind
  have jBounds : A*k < V*J ∧ V*J ≤ A*k+V := by
    have := Int.emod_add_mul_ediv (A*k) V
    have := Int.emod_lt_of_pos (A*k) vp
    have := Int.emod_nonneg (A*k) (show V ≠ 0 by omega)
    dsimp [J]; grind
  have hBounds : V*H < (A+n)*k ∧ (A+n)*k-V ≤ V*H := by
    have := Int.emod_add_mul_ediv ((A+n)*k-1) V
    have := Int.emod_lt_of_pos ((A+n)*k-1) vp
    have := Int.emod_nonneg ((A+n)*k-1) (show V ≠ 0 by omega)
    dsimp [H]; grind
  obtain ⟨l,m,lj,lj',lm⟩ := nearColumn n k a t J pos (by omega) hs (decide (D=1))
  obtain ⟨h,r,hj,hj',hr⟩ := nearColumn n k a t (H-k/a) pos (by omega) hs (decide (D=-1))
  have hL : A*k < V*l ∧ V*l ≤ A*k+V*B := by
    have := Int.mul_le_mul_of_nonneg_left lj (Int.le_of_lt vp)
    have := Int.mul_le_mul_of_nonneg_left lj' (Int.le_of_lt vp)
    dsimp [B]; grind
  have hH : (A+n)*k-V*B ≤ V*h ∧ V*h < (A+n)*k := by
    have := Int.mul_le_mul_of_nonneg_left hj (Int.le_of_lt vp)
    have := Int.mul_le_mul_of_nonneg_left hj' (Int.le_of_lt vp)
    dsimp [B]; grind
  have lc := col l m hL.1 (by change V*l < _; grind)
  have rc := col h r (by change _ < V*h; grind) hH.2
  have base : 2*V ≤ A*k := by
    have := Int.mul_nonneg (show 0 ≤ A-10 by omega) (show 0 ≤ k by omega)
    dsimp [V]; grind
  have units (j : Int) (bound : A*k < V*j) : 0 < j+D := by
    rcases dir with eq|eq <;> apply Classical.byContradiction <;> intro neg
    all_goals
      have := Int.mul_nonneg (show 0 ≤ 2-j by omega) (Int.le_of_lt vp)
      grind
  have ul := units l hL.1
  have uh := units h (by grind)
  apply columnEndpointDeviation hk hkn hA pos half width hL.2 hH.1
  rcases dir with rfl|rfl
  · simp at lm hr
    have cr := chartPinch uh ul hd (rc.1 (by omega)) (lc.2 (by omega))
    have := Int.mul_lt_mul_of_pos_left cr (show 0 < k by omega)
    have := Int.mul_nonneg (show 0 ≤ k*r-2*n*h+a by omega) (Int.le_of_lt ul)
    have := Int.mul_nonneg (show 0 ≤ 2*n*l+a-k*m by omega) (Int.le_of_lt uh)
    grind
  · simp at lm hr
    have cr := chartPinch ul uh hd (lc.1 (by omega)) (rc.2 (by omega))
    have := Int.mul_lt_mul_of_pos_left cr (show 0 < k by omega)
    have := Int.mul_nonneg (show 0 ≤ k*m-2*n*l+a by omega) (Int.le_of_lt uh)
    have := Int.mul_nonneg (show 0 ≤ 2*n*h+a-k*r by omega) (Int.le_of_lt ul)
    grind

/-- Strict signs of the actual grid at the opposite vertical wall X=A+D.
    num/den is its reciprocal height. Equality at the corner is impossible. -/
def EndpointSigns (n A k D num den : Int) : Prop :=
  ∀ j m : Int, Grid n (A-j,m-(A-j)) →
    (k*m ≤ 2*n*j → m*den < (j+D)*num) ∧
    (2*n*j ≤ k*m → (j+D)*num < m*den)

private theorem interiorColumnSigns {n k A D num den : Int}
    (kp : 0 < k) (kA : k ≤ A) (hA : A ≤ n) (hd : 0 < den)
    (grid : EndpointSigns n A k D num den) :
    ∀ j m : Int, A*k < (2*n+k)*j → (2*n+k)*j < (A+n)*k →
      (k*m ≤ 2*n*j → m*den < (j+D)*num) ∧
      (2*n*j ≤ k*m → (j+D)*num < m*den) := by
  intro j m lt gt
  have jp : 0 ≤ j := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonneg (show 0 ≤ -j by omega) (show 0 ≤ 2*n+k by omega)
    have := Int.mul_nonneg (show 0 ≤ A by omega) (Int.le_of_lt kp)
    grind
  have jA : j ≤ A := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonneg (show 0 ≤ j-A by omega) (show 0 ≤ 2*n+k by omega)
    have := Int.mul_nonneg (show 0 ≤ 2*A-k by omega) (show 0 ≤ n by omega)
    grind
  let lo := 2*n*j/k
  let rem := (2*n*j)%k
  have remLo : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have remHi : rem < k := Int.emod_lt_of_pos _ kp
  have splitEq : rem+k*lo = 2*n*j := Int.emod_add_mul_ediv ..
  have order (x y : Int) (h : k*x < k*(y+1)) : x ≤ y := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonneg (Int.le_of_lt kp) (show 0 ≤ x-y-1 by omega)
    grind
  have bottom : A-j ≤ lo := order _ _ (by grind)
  have top : lo+1 ≤ A-j+n := order _ _ (by grind)
  have mem (v : Int) (hv : lo ≤ v) (hv' : v ≤ lo+1) : Grid n (A-j,v-(A-j)) := by
    dsimp [Grid]; omega
  obtain ⟨lower,upper⟩ := grid j lo (mem _ (by omega) (by omega))
  have next := (grid j (lo+1) (mem _ (by omega) (by omega))).2
  constructor
  · intro h
    have ord := order m lo (by grind)
    have := Int.mul_le_mul_of_nonneg_right ord (Int.le_of_lt hd)
    exact Int.lt_of_le_of_lt this (lower (by omega))
  · intro h
    by_cases eq : rem = 0
    · have ord := order lo m (by grind)
      exact Int.lt_of_lt_of_le (upper (by omega))
        (Int.mul_le_mul_of_nonneg_right ord (Int.le_of_lt hd))
    · have ord := order (lo+1) m (by grind)
      exact Int.lt_of_lt_of_le (next (by grind))
        (Int.mul_le_mul_of_nonneg_right ord (Int.le_of_lt hd))

/-- For an interior column the two bracketing integer slopes are genuine grid chords.
    Consequently all column inequalities follow from the endpoint signs of grid chords. -/
theorem gridEndpointDeviation {n k A D t a num den : Int}
    (hk : 181 ≤ k) (hkn : k ≤ n) (kA : k ≤ A) (hA : A ≤ n) (low : 2*n ≤ 4*k)
    (half : 2*a ≤ k) (hs : 2*n = t*k+a ∨ 2*n = t*k-a)
    (dir : D = 1 ∨ D = -1) (hd : 0 < den)
    (grid : EndpointSigns n A k D num den) : a ≤ 6 := by
  apply spanningColumnDeviation hk hkn kA hA low half hs dir hd
  exact interiorColumnSigns (by omega) kA hA hd grid

/-- All members of a normalized pencil with intermediate denominators obey
    the same strict half-plane test if the two extreme members do. -/
theorem chartPencilExtrema {lo m hi z rhs : Int} (hm : lo ≤ m) (hm' : m ≤ hi) :
    (rhs < lo*z ∧ rhs < hi*z → rhs < m*z) ∧
    (lo*z < rhs ∧ hi*z < rhs → m*z < rhs) := by
  by_cases hz : 0 ≤ z
  · have := Int.mul_le_mul_of_nonneg_right hm hz
    have := Int.mul_le_mul_of_nonneg_right hm' hz
    omega
  · have := Int.mul_le_mul_of_nonpos_right hm (show z ≤ 0 by omega)
    have := Int.mul_le_mul_of_nonpos_right hm' (show z ≤ 0 by omega)
    omega

/-- Two explicit grid chords exclude the entire t=3 family. The first is
    weakly below the corner, the second weakly above. At the opposite
    vertical edge their order is reversed or equal. -/
theorem threeColumnGridCut {n k A s D : Int} (hn : 362 ≤ n)
    (family : 2*n = 3*k+s) (small : -6 ≤ s ∧ s ≤ 6) (odd : ∃ u, k = 2*u+1)
    (offset : n-31 ≤ A ∧ A ≤ n) (dir : D = -1 ∨ D = 1) :
    let l := (n+8)/4
    let r := (2*n-40)/4
    ∃ h g : Int, Grid n (A-l,4*l+h-A) ∧ Grid n (A-r,4*r+g-A) ∧
      0 < 3*l+h ∧ 0 < 3*r+g ∧ D*(s*l-k*h) ≤ 0 ∧ 0 ≤ D*(s*r-k*g) ∧
      (3-D*g)*(3*l+h) ≤ (3-D*h)*(3*r+g) := by
  obtain ⟨u,hu⟩ := odd
  have casesS : s = -5 ∨ s = -3 ∨ s = -1 ∨ s = 1 ∨ s = 3 ∨ s = 5 := by omega
  dsimp only
  rcases casesS with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases dir with rfl|rfl
  · exact ⟨-2,-3,by simp [Grid]; omega⟩
  · exact ⟨-1,-4,by simp [Grid]; omega⟩
  · exact ⟨-2,-2,by simp [Grid]; omega⟩
  · exact ⟨-1,-3,by simp [Grid]; omega⟩
  · exact ⟨-1,0,by simp [Grid]; omega⟩
  · exact ⟨0,-1,by simp [Grid]; omega⟩
  · exact ⟨0,1,by simp [Grid]; omega⟩
  · exact ⟨1,0,by simp [Grid]; omega⟩
  · exact ⟨1,3,by simp [Grid]; omega⟩
  · exact ⟨2,2,by simp [Grid]; omega⟩
  · exact ⟨1,4,by simp [Grid]; omega⟩
  · exact ⟨2,3,by simp [Grid]; omega⟩

theorem threeColumnNoEndpoint {n k A s D num den : Int} (hn : 362 ≤ n)
    (family : 2*n = 3*k+s) (small : -6 ≤ s ∧ s ≤ 6) (odd : ∃ u, k = 2*u+1)
    (offset : n-31 ≤ A ∧ A ≤ n) (dir : D = -1 ∨ D = 1) (hd : 0 < den)
    (grid : EndpointSigns n A k D num den) : False := by
  let l := (n+8)/4
  let r := (2*n-40)/4
  obtain ⟨h,g,gl,gr,ml,mr,sl,sr,cut⟩ := threeColumnGridCut hn family small odd offset dir
  have left := grid l (3*l+h) (by change Grid n (A-l, (3*l+h)-(A-l)); rw [show (3*l+h)-(A-l) = 4*l+h-A by omega]; exact gl)
  have right := grid r (3*r+g) (by change Grid n (A-r, (3*r+g)-(A-r)); rw [show (3*r+g)-(A-r) = 4*r+g-A by omega]; exact gr)
  change D*(s*l-k*h) ≤ 0 at sl
  change 0 ≤ D*(s*r-k*g) at sr
  change (3-D*g)*(3*l+h) ≤ (3-D*h)*(3*r+g) at cut
  have ul : 0 < l+D := by dsimp [l]; omega
  have ur : 0 < r+D := by dsimp [r]; omega
  have el := congrArg (fun x : Int => x*l) family
  have er := congrArg (fun x : Int => x*r) family
  rcases dir with rfl|rfl
  · have := chartPinch ul ur hd (left.1 (by grind)) (right.2 (by grind))
    grind
  · have := chartPinch ur ul hd (right.1 (by grind)) (left.2 (by grind))
    grind

/-- Encode a physical left or right wall using the module's reflected right labels. -/
def wallLabel (n : Int) (left : Bool) (e : Line) : Side :=
  if left then .left e else .right (mirror n e)

/-- A witness in the original coordinates, including for walls encoded by reflection. -/
private theorem physicalWitness {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    {e : Line} (left : Bool)
    (hw : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n left e)) :
    (if left then c.point.val e < c.point.k else c.point.k < c.point.val e) ∧
    ∃ q, Lower q ∧ q.val e = q.k ∧ ∀ f, Lines n f → f ≠ e →
        (if c.point.val f < c.point.k then q.val f < q.k else q.k < q.val f) := by
  have wall := (boundarySide_iff ..).mp hw
  cases left with
  | true => exact ⟨wall.2.1,wall.2.2⟩
  | false =>
    change LeftWall (Lines n) Lower (reflect n c.point) (mirror n e) at wall
    obtain ⟨_,sign,q,hq,eq,w⟩ := wall
    rw [mirrorVal] at sign eq
    dsimp [reflect,Point.val] at sign eq
    refine ⟨by simp [Point.val]; omega,reflect n q,hq,by dsimp [reflect,Point.val]; omega,?_⟩
    intro f gf ne
    have mn : mirror n f ≠ mirror n e := by
      intro same
      have eq₁ := congrArg Prod.fst same
      have eq₂ := congrArg Prod.snd same
      apply ne; apply Prod.ext <;> simp [mirror] at * <;> omega
    have h := w (mirror n f) (mirrorLines gf) mn
    rw [mirrorVal,mirrorVal] at h
    have reg := c.regular f ((boundaryChord_iff ..).mpr gf)
    dsimp [reflect,Point.val] at h reg ⊢
    grind

private theorem signAtWall {p q : Point} {e f : Line} {n : Int}
    (w : ∀ g, Lines n g → g ≠ e →
      (if p.val g < p.k then q.val g < q.k else q.k < q.val g))
    (hf : Lines n f) (ne : f ≠ e) :
    (p.val f < p.k → q.val f < q.k) ∧ (¬ p.val f < p.k → q.k < q.val f) := by
  have h := w f hf ne
  by_cases b : p.val f < p.k <;> simp [b] at h ⊢ <;> omega

/-- With both consecutive L walls and the incident R wall present, every grid
    chord has the strict endpoint signs used in the column arguments. -/
private theorem fanCornerEndpointData {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (A b D : Int) (dir : D = 1 ∨ D = -1)
    (ha : 1 ≤ A ∧ A ≤ n) (ha' : 1 ≤ A+D ∧ A+D ≤ n) (hb : 0 ≤ b ∧ b < n)
    (first : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=1)) (A,-A)))
    (last : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=-1)) (A+D,-(A+D))))
    (fan : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=-1)) (b,2*↑n-b))) :
    ∃ num den : Int, 0 < num ∧ 0 < den ∧ EndpointSigns n A (A-b) D num den ∧
      ∀ j m, Grid n (A-j,m-(A-j)) →
        (c.point.val (A-j,m-(A-j)) < c.point.k ↔ m*den < (j+D)*num) := by
  let N : Int := n
  let L : Line := (A,-A)
  let M : Line := (A+D,-(A+D))
  let R : Line := (b,2*N-b)
  have la : LeftFan N L := ⟨ha.1,ha.2,rfl⟩
  have rb : RightFan N R := ⟨hb.1,hb.2,rfl⟩
  have gL : Lines N L := Or.inr (Or.inl la)
  have gR : Lines N R := Or.inr (Or.inr rb)
  have diff : L ≠ R := by
    intro eq; have := congrArg Prod.snd eq; dsimp [L,R,N] at *; omega
  obtain ⟨psL,q,hq,eq,wq⟩ := physicalWitness c _ first
  obtain ⟨_,v,hv,ev,wv⟩ := physicalWitness c _ last
  obtain ⟨psR,r,hr,er,wr⟩ := physicalWitness c _ fan
  have hRL := signAtWall wr gL diff
  have hLR := signAtWall wq gR (Ne.symm diff)
  have qr : 0 < D*(2*N*q.t-(A-b)*(q.s-q.t)) := by
    rcases dir with rfl|rfl <;> simp at psR <;> dsimp [Point.val,L,R] at eq hLR psR <;> grind
  have rr : 0 < D*(r.k-A*(r.s-r.t)) := by
    rcases dir with rfl|rfl <;> simp at psL <;> dsimp [Point.val,L] at hRL psL <;> grind
  refine ⟨v.s-v.t,v.t,by have := hv.2; omega,hv.1,?_,?_⟩
  case refine_2 =>
    intro j m ge
    let f : Line := (A-j,m-(A-j))
    have ne : f ≠ M := by intro eq; have := congrArg Prod.snd eq; dsimp [M,f,Grid] at *; omega
    have sv := signAtWall wv (Or.inl ge : Lines N f) ne
    have val : v.val f-v.k = m*v.t-(j+D)*(v.s-v.t) := by dsimp [Point.val,M,f] at *; grind
    change c.point.val f < c.point.k ↔ _
    by_cases hp : c.point.val f < c.point.k
    · have := sv.1 hp; omega
    · have := sv.2 hp; omega
  intro j m ge
  let f : Line := (A-j,m-(A-j))
  have gf : Lines N f := Or.inl ge
  have gl : f ≠ L := by intro eq; have := congrArg Prod.snd eq; dsimp [L,f,Grid] at *; omega
  have gm : f ≠ M := by intro eq; have := congrArg Prod.snd eq; dsimp [M,f,Grid] at *; omega
  have gr : f ≠ R := by intro eq; have := congrArg Prod.snd eq; dsimp [N,R,f,Grid] at *; omega
  have sq := signAtWall wq gf gl
  have sr := signAtWall wr gf gr
  have sv := signAtWall wv gf gm
  have vEval : v.val f-v.k = m*v.t-(j+D)*(v.s-v.t) := by
    dsimp [Point.val,M,f] at *; grind
  let C := (A-b)*m-2*N*j
  have qEval : 2*N*(q.val f-q.k) = C*(q.s-q.t)+m*(2*N*q.t-(A-b)*(q.s-q.t)) := by
    dsimp [C,Point.val,L,f] at *; grind
  have rEval : 2*N*(r.val f-r.k) = C*(r.s-r.t)+(m-2*N)*(r.k-A*(r.s-r.t)) := by
    dsimp [C,Point.val,R,f] at *
    have rel := congrArg (fun x : Int => m*x) er
    have rel' := congrArg (fun x : Int => 2*N*x) er
    grind
  have mm : 0 ≤ m ∧ m ≤ 2*N := by dsimp [Grid,N] at *; omega
  have np : 0 < 2*N := by dsimp [N]; omega
  have qp : 0 < q.s-q.t := by have := hq.2; omega
  have rp : 0 < r.s-r.t := by have := hr.2; omega
  have order (x y d : Int) (hp : 0 < d) (hx : x < y) : d*(x-y) < 0 := by
    have := Int.mul_lt_mul_of_pos_left hx hp
    grind
  change ((A-b)*m ≤ 2*N*j → _) ∧ (2*N*j ≤ (A-b)*m → _)
  constructor
  · intro hc
    have hc : C ≤ 0 := by dsimp [C]; omega
    have qC := Int.mul_nonpos_of_nonpos_of_nonneg hc (Int.le_of_lt qp)
    have rC := Int.mul_nonpos_of_nonpos_of_nonneg hc (Int.le_of_lt rp)
    by_cases below : c.point.val f < c.point.k
    · have := sv.1 below; omega
    · have qPos := order _ _ _ np (sq.2 below)
      have rPos := order _ _ _ np (sr.2 below)
      rcases dir with rfl|rfl
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show m-2*N ≤ 0 by omega)
            (show 0 ≤ r.k-A*(r.s-r.t) by grind)
        grind
      · have := Int.mul_nonpos_of_nonneg_of_nonpos mm.1
            (show 2*N*q.t-(A-b)*(q.s-q.t) ≤ 0 by grind)
        grind
  · intro hc
    have hc : 0 ≤ C := by dsimp [C]; omega
    have qC := Int.mul_nonneg hc (Int.le_of_lt qp)
    have rC := Int.mul_nonneg hc (Int.le_of_lt rp)
    by_cases below : c.point.val f < c.point.k
    · have qNeg := order _ _ _ np (sq.1 below)
      have rNeg := order _ _ _ np (sr.1 below)
      rcases dir with rfl|rfl
      · have := Int.mul_nonneg mm.1 (show 0 ≤ 2*N*q.t-(A-b)*(q.s-q.t) by grind)
        grind
      · have := Int.mul_nonneg (show 0 ≤ 2*N-m by omega) (show 0 ≤ A*(r.s-r.t)-r.k by grind)
        grind
    · have := sv.2 below; omega

/-- With both consecutive L walls and the incident R wall present, every grid
    chord has the strict endpoint signs used in the column arguments. -/
theorem fanCornerEndpointSigns {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (A b D : Int) (dir : D = 1 ∨ D = -1)
    (ha : 1 ≤ A ∧ A ≤ n) (ha' : 1 ≤ A+D ∧ A+D ≤ n) (hb : 0 ≤ b ∧ b < n)
    (first : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=1)) (A,-A)))
    (last : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=-1)) (A+D,-(A+D))))
    (fan : SegmentSide n (BoundaryChord n u) .lower c.point
      (wallLabel n (decide (D=-1)) (b,2*↑n-b))) :
    ∃ num den : Int, 0 < num ∧ 0 < den ∧ EndpointSigns n A (A-b) D num den := by
  obtain ⟨num,den,np,dp,g,_⟩ := fanCornerEndpointData c A b D dir ha ha' hb first last fan
  exact ⟨num,den,np,dp,g⟩

/-- A grid chord through the corner forces opposite strict signs at the far wall. -/
theorem endpointSignsOdd {n A k D num den : Int} (hk : 0 ≤ k) (hkA : k ≤ A)
    (hA : A ≤ n) (g : EndpointSigns n A k D num den) : ∃ u, k = 2*u+1 := by
  refine ⟨k/2, ?_⟩
  by_cases even : k = 2*(k/2)
  · have h := g (k/2) n (by simp [Grid]; omega)
    have eq := congrArg (fun x : Int => x*n) even
    have eq' : k*n = 2*n*(k/2) := by grind
    have := h.1 (Int.le_of_eq eq')
    have := h.2 (Int.le_of_eq eq'.symm)
    omega
  · omega

/-- The forward direction for k = 3 is pinched at every width from 24 on. -/
theorem threeForwardNoEndpoint {n A num den : Int} (hn : 24 ≤ n)
    (ha : 3 ≤ A) (hb : A ≤ n) (hd : 0 < den)
    (g : EndpointSigns n A 3 1 num den) : False := by
  have atThree := (g 3 (A+n-3) (by simp [Grid]; omega)).1 (by omega)
  have atZero := (g 0 A (by simp [Grid]; omega)).2 (by omega)
  have outer := chartPinch (by decide) (by decide) hd atThree atZero
  by_cases h : 3*(A-1) ≤ 2*n
  · let m := (2*n+2)/3
    let v := min (A+n-2) (4*n/3)
    have atOne := (g 1 m (by simp [Grid,m]; omega)).2 (by dsimp [m]; omega)
    have atTwo := (g 2 v (by simp [Grid,v]; omega)).1 (by dsimp [v]; omega)
    have := chartPinch (by decide) (by decide) hd atTwo atOne
    dsimp [m,v] at *
    omega
  · let v := (4*n+2)/3
    have atOne := (g 1 (A-1) (by simp [Grid]; omega)).2 (by omega)
    have atTwo := (g 2 v (by simp [Grid,v]; omega)).2 (by dsimp [v]; omega)
    have := chartPinch (by decide) (by decide) hd atThree atOne
    have := chartPinch (by decide) (by decide) hd atThree atTwo
    dsimp [v] at *
    omega

#print axioms endpointSignsOdd
#print axioms threeForwardNoEndpoint

private abbrev FanSlot (n : Nat) (p : Point) (r : Bool) (e : Line) :=
  LeftWall (Lines n) Lower p e ∧ (if r then RightFan n e else LeftFan n e)

private theorem fanSlotCover (n : Nat) (p : Point) (r : Bool) [Decidable (∃ e, FanSlot n p r e)] :
    Bounded (if ∃ e, FanSlot n p r e then 1 else 0) (FanSlot n p r) := by
  split
  · exact pencilOne n r p
  · rename_i no
    exact ⟨[],by decide,fun e he => (no ⟨e,he⟩).elim⟩

private def FanTriple (n : Nat) (p : Point) :=
  (∃ e, FanSlot n p false e) ∧ (∃ e, FanSlot n (reflect n p) true e) ∧
    ((∃ e, FanSlot n p true e) ∨ (∃ e, FanSlot n (reflect n p) false e))

private theorem reflect_twice (n : Int) (p : Point) : reflect n (reflect n p) = p := by
  cases p; simp [reflect]; omega

private theorem fanTripleOrReflected {n : Nat} {p : Point} (reg : Regular (Lines n) p)
    (large : ¬ Bounded 6 (Wall (Lines n) n .lower p)) :
    FanTriple n p ∨ FanTriple n (reflect n p) := by
  classical
  apply Classical.byContradiction
  intro no
  simp only [FanTriple,reflect_twice] at no
  obtain ⟨a,ha,wa⟩ := fanSlotCover n p false
  obtain ⟨b,hb,wb⟩ := fanSlotCover n p true
  obtain ⟨c,hc,wc⟩ := fanSlotCover n (reflect n p) false
  obtain ⟨d,hd,wd⟩ := fanSlotCover n (reflect n p) true
  have inc (e : Line) : Grid n e → Lines n e := Or.inl
  obtain ⟨g,hg,wg⟩ := chordSides n .lower p (fun e h => reg e (inc e h))
  apply large
  refine ⟨g ++ (a++b).map Side.left ++ (c++d).map Side.right, ?_, ?_⟩
  · simp only [List.length_append,List.length_map]
    by_cases A : ∃ e, FanSlot n p false e <;> by_cases B : ∃ e, FanSlot n p true e <;>
      by_cases C : ∃ e, FanSlot n (reflect n p) false e <;>
      by_cases E : ∃ e, FanSlot n (reflect n p) true e <;>
      simp_all only [ite_true,ite_false,and_true,and_false,
        or_true,or_false,not_true_eq_false] <;> omega
  · intro s hs
    cases s with
    | horizontal v =>
      obtain ⟨q,hq,w⟩ := hs
      have := wg (.horizontal v) ⟨q,hq,fun e h => w e (inc e h)⟩
      simp [this]
    | left e =>
      rcases hs.1 with h|h|h
      · have := wg (.left e) (restrictLeft hs h inc (fun _ x => x))
        simp [this]
      · simp [wa e ⟨hs,h⟩]
      · simp [wb e ⟨hs,h⟩]
    | right e =>
      rcases hs.1 with h|h|h
      · have := wg (.right e) (restrictLeft hs h inc (fun _ x => x))
        simp [this]
      · simp [wc e ⟨hs,h⟩]
      · simp [wd e ⟨hs,h⟩]

private def reflectCell {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u)) :
    Cell n .lower (BoundaryChord n u) where
  point := reflect n c.point
  interior := c.interior
  xPos := by have := c.xBound; dsimp [reflect]; omega
  xBound := by have := c.xPos; dsimp [reflect]; omega
  regular := by
    intro e he
    have reg := c.regular (mirror n e)
      ((boundaryChord_iff ..).mpr (mirrorLines ((boundaryChord_iff ..).mp he)))
    rw [mirrorVal] at reg
    dsimp [reflect,Point.val] at reg ⊢
    omega

private theorem fanConsecutive {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    {a z : Int} (ha : 1 ≤ a) (hz : z ≤ n)
    (l : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n true (a,-a)))
    (r : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n false (z,-z))) :
    z = a+1 := by
  obtain ⟨pl,q,iq,eq,wq⟩ := physicalWitness c true l
  obtain ⟨pr,v,iv,ev,wv⟩ := physicalWitness c false r
  have formula (p : Point) (x : Int) : p.val (x,-x) = (p.s-p.t)*x := by
    simp [Point.val,Int.sub_mul,Int.mul_neg]; omega
  simp only [ite_true,Bool.false_eq_true,ite_false,formula] at pl pr eq ev
  have mono (p : Point) (hp : Lower p) {x y : Int} (h : x ≤ y) :
      (p.s-p.t)*x ≤ (p.s-p.t)*y :=
    Int.mul_le_mul_of_nonneg_left h (by have := hp.2; omega)
  by_cases ord : z ≤ a
  · have := mono _ c.interior ord; omega
  by_cases gap : a+1 < z
  · let f : Line := (a+1,-(a+1))
    have gf : Lines n f := Or.inr (Or.inl ⟨by dsimp [f]; omega,by dsimp [f]; omega,rfl⟩)
    have sw := signAtWall wq gf (by intro e; have := congrArg Prod.fst e; dsimp [f] at this; omega)
    have sv := signAtWall wv gf (by intro e; have := congrArg Prod.fst e; dsimp [f] at this; omega)
    by_cases side : c.point.val f < c.point.k
    · have h := sw.1 side
      have := mono q iq (show a ≤ a+1 by omega)
      dsimp [f] at h; rw [formula] at h; omega
    · have h := sv.2 side
      have := mono v iv (show a+1 ≤ z by omega)
      dsimp [f] at h; rw [formula] at h; omega
  · omega

/-- The physical sides retained by the reduction, with A at the intersection
    of the incident fans and A+D on the opposite vertical of the chart. -/
structure FanCorner {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (A b D : Int) : Prop where
  dir : D = 1 ∨ D = -1
  base : 1 ≤ A ∧ A ≤ n
  opposite : 1 ≤ A+D ∧ A+D ≤ n
  rightIndex : 0 ≤ b ∧ b < n
  first : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n (decide (D=1)) (A,-A))
  last : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n (decide (D=-1)) (A+D,-(A+D)))
  fan : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n (decide (D=-1)) (b,2*↑n-b))

private theorem tripleCorner {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (tr : FanTriple n c.point) : ∃ A b D, FanCorner c A b D := by
  obtain ⟨⟨⟨a,y⟩,wa,ha⟩,⟨⟨i,j⟩,wi,hi⟩,other⟩ := tr
  change LeftFan n (a,y) at ha
  change RightFan n (i,j) at hi
  dsimp [LeftFan] at ha
  dsimp [RightFan] at hi
  obtain ⟨ap,an,rfl⟩ := ha
  obtain ⟨ip,inn,rfl⟩ := hi
  let z := (n : Int)-i
  have m : mirror n (z,-z) = (i,2*↑n-i) := by apply Prod.ext <;> dsimp [mirror,z] <;> omega
  have l := (boundarySide_iff n u c.point (.left (a,-a))).mpr wa
  have r : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n false (z,-z)) := by
    apply (boundarySide_iff ..).mpr
    simpa [wallLabel,m,Wall,Strip.inside] using wi
  have zn : z ≤ n := by dsimp [z]; omega
  have eq := fanConsecutive c ap zn l r
  rcases other with ⟨⟨b,v⟩,wb,hb⟩|⟨⟨b,v⟩,wb,hb⟩
  · change RightFan n (b,v) at hb
    dsimp [LeftFan,RightFan] at hb
    obtain ⟨bp,bn,rfl⟩ := hb
    refine ⟨z,b,-1,Or.inr rfl,⟨by omega,zn⟩,⟨by omega,by omega⟩,⟨bp,bn⟩,r,?_,?_⟩
    · simpa [show z + -1 = a by omega,wallLabel] using l
    · exact (boundarySide_iff ..).mpr wb
  · change LeftFan n (b,v) at hb
    dsimp [LeftFan,RightFan] at hb
    obtain ⟨bp,bn,rfl⟩ := hb
    let d := (n : Int)-b
    have md : mirror n (d,2*↑n-d) = (b,-b) := by apply Prod.ext <;> dsimp [mirror,d] <;> omega
    refine ⟨a,d,1,Or.inl rfl,⟨ap,an⟩,⟨by omega,by omega⟩,⟨by dsimp [d]; omega,by dsimp [d]; omega⟩,l,?_,?_⟩
    · simpa [eq] using r
    · apply (boundarySide_iff ..).mpr
      simpa [wallLabel,md,Wall,Strip.inside] using wb

/-- A right-fan witness lies below the upper left-fan wall on the same face. -/
private theorem rightIndexLtUpper {n : Nat} {u side : Bool} (c : Cell n .lower (BoundaryChord n u))
    {z b : Int} (hz : LeftFan n (z,-z)) (hb : RightFan n (b,2*↑n-b))
    (r : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n false (z,-z)))
    (f : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n side (b,2*↑n-b))) : b < z := by
  obtain ⟨above,_,_,_,_⟩ := physicalWitness c false r
  obtain ⟨_,q,hq,eq,w⟩ := physicalWitness c side f
  have ne : (z,-z) ≠ (b,2*(n : Int)-b) := by
    intro he
    have := congrArg Prod.fst he
    have := congrArg Prod.snd he
    dsimp at *; have := hz.1; omega
  have h := (signAtWall w (Or.inr (Or.inl hz)) ne).2 (by simp at above; omega)
  apply Classical.byContradiction
  intro neg
  have ord := Int.mul_le_mul_of_nonneg_left (show z ≤ b by omega)
    (show 0 ≤ q.s-q.t by have := hq.2; omega)
  have := Int.mul_nonneg (show 0 ≤ 2*(n : Int) by omega) (Int.le_of_lt hq.1)
  dsimp [Point.val] at h eq
  grind

theorem FanCorner.parameters {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) :
    0 < A-b ∧ (∃ v, A-b = 2*v+1) ∧
    ∃ num den, 0 < num ∧ 0 < den ∧ EndpointSigns n A (A-b) D num den := by
  obtain ⟨num,den,np,dp,g⟩ := fanCornerEndpointSigns c A b D h.dir h.base h.opposite
    h.rightIndex h.first h.last h.fan
  have rb : RightFan n (b,2*↑n-b) := ⟨h.rightIndex.1,h.rightIndex.2,rfl⟩
  have nonneg : 0 ≤ A-b := by
    rcases h.dir with rfl|rfl
    · have := rightIndexLtUpper c (side:=false) ⟨h.opposite.1,h.opposite.2,rfl⟩ rb h.last h.fan
      omega
    · have := rightIndexLtUpper c (side:=true) ⟨h.base.1,h.base.2,rfl⟩ rb h.first h.fan
      omega
  obtain ⟨v,hv⟩ := endpointSignsOdd nonneg (by have := h.rightIndex.1; omega) h.base.2 g
  exact ⟨by omega,⟨v,hv⟩,num,den,np,dp,g⟩

/-- Every face exceeding six sides has an incident fan corner, in its own
    coordinates or after reflection in the vertical centre line. -/
theorem exceedsSix_has_fanCorner {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (large : ¬ Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point)) :
    ∃ c' : Cell n .lower (BoundaryChord n u),
      (c'.point = c.point ∨ c'.point = reflect n c.point) ∧ ∃ A b D, FanCorner c' A b D := by
  have reg : Regular (Lines n) c.point := fun e he => c.regular e ((boundaryChord_iff ..).mpr he)
  have high : ¬ Bounded 6 (Wall (Lines n) n .lower c.point) := by
    rintro ⟨xs,len,cov⟩
    exact large ⟨xs,len,fun s hs => cov s ((boundarySide_iff ..).mp hs)⟩
  rcases fanTripleOrReflected reg high with h|h
  · exact ⟨c,Or.inl rfl,tripleCorner c h⟩
  · exact ⟨reflectCell c,Or.inr rfl,tripleCorner (reflectCell c) h⟩

#print axioms exceedsSix_has_fanCorner
#print axioms FanCorner.parameters

/-- The two extreme interior columns bound the reciprocal height and the
    horizontal offset simultaneously, with all denominators cleared. -/
theorem endpointCoarseBound {n k A D num den : Int} (hk : 5 ≤ k) (kA : k ≤ A)
    (hA : A ≤ n) (dir : D = 1 ∨ D = -1) (dp : 0 < den) (np : 0 < num)
    (g : EndpointSigns n A k D num den) :
    ((2*n-k)*n-2*A*k)*k < 2*(2*n+k)*(2*n+k) := by
  let V := 2*n+k
  let l := A*k/V+1
  let h := ((A+n)*k-1)/V
  have vp : 0 < V := by dsimp [V]; omega
  have span : V < n*k := by
    have := Int.mul_nonneg (show 0 ≤ k-5 by omega) (show 0 ≤ n by omega)
    dsimp [V]; grind
  have jl : A*k < V*l ∧ V*l ≤ A*k+V := by
    have := Int.emod_add_mul_ediv (A*k) V
    have := Int.emod_lt_of_pos (A*k) vp
    have := Int.emod_nonneg (A*k) (show V ≠ 0 by omega)
    dsimp [l]; grind
  have jh : (A+n)*k-V ≤ V*h ∧ V*h < (A+n)*k := by
    have := Int.emod_add_mul_ediv ((A+n)*k-1) V
    have := Int.emod_lt_of_pos ((A+n)*k-1) vp
    have := Int.emod_nonneg ((A+n)*k-1) (show V ≠ 0 by omega)
    dsimp [h]; grind
  have bounds (j : Int) (lb : A*k < V*j) (ub : V*j < (A+n)*k) :
      0 < j+D ∧ (2*n*j-k)*den < (j+D)*(k*num) ∧ (j+D)*(k*num) < (2*n*j+k)*den := by
    let m := (2*n*j)/k
    have splitEq := Int.emod_add_mul_ediv (2*n*j) k
    have remLo := Int.emod_nonneg (2*n*j) (show k ≠ 0 by omega)
    have remHi := Int.emod_lt_of_pos (2*n*j) (show 0 < k by omega)
    have bot : k*m ≤ 2*n*j ∧ 2*n*j-k < k*m := by dsimp [m]; omega
    have top : 2*n*j ≤ k*(m+1) := by grind
    have col := interiorColumnSigns (by omega) kA hA dp g
    have b := (col j m lb ub).1 bot.1
    have t := (col j (m+1) lb ub).2 top
    have jp : 0 ≤ j := by
      apply Classical.byContradiction; intro neg
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt vp) (show j ≤ 0 by omega)
      have := Int.mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ k by omega)
      omega
    have mp : 0 ≤ m := Int.ediv_nonneg (Int.mul_nonneg (by omega) jp) (by omega)
    have unit : 0 < j+D := by
      apply Classical.byContradiction; intro neg
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show j+D ≤ 0 by omega) (Int.le_of_lt np)
      have := Int.mul_nonneg mp (Int.le_of_lt dp)
      omega
    have := Int.mul_lt_mul_of_pos_left b (show 0 < k by omega)
    have := Int.mul_lt_mul_of_pos_left t (show 0 < k by omega)
    have := Int.mul_lt_mul_of_pos_right bot.2 dp
    have := Int.mul_le_mul_of_nonneg_right bot.1 (Int.le_of_lt dp)
    exact ⟨unit,by grind,by grind⟩
  have bl := bounds l jl.1 (by grind)
  have bh := bounds h (by grind) jh.2
  have spacing : 2*n*(h-l) < k*(h+l+2) := by
    rcases dir with rfl|rfl
    · have := chartPinch bh.1 bl.1 dp bh.2.1 bl.2.2
      grind
    · have := chartPinch bl.1 bh.1 dp bl.2.1 bh.2.2
      grind
  have := Int.mul_lt_mul_of_pos_left spacing vp
  have := Int.mul_le_mul_of_nonneg_left jl.2 (show 0 ≤ 2*n+k by omega)
  have := Int.mul_le_mul_of_nonneg_left jh.1 (show 0 ≤ 2*n-k by omega)
  dsimp [V] at *
  grind

#print axioms endpointCoarseBound

private theorem coarseSlopeCut {n k c : Int} (hk : 5 ≤ k)
    (raw : (2*n-3*k)*n*k < 2*(2*n+k)*(2*n+k))
    (constant : 4*(c+1)*(c+1) ≤ k*c*(c-3))
    (linear : 8*(c+1) ≤ k*(2*c-3)) : 2*n < c*k := by
  apply Classical.byContradiction
  intro neg
  let x := 2*n-c*k
  have xp : 0 ≤ x := by dsimp [x]; omega
  have := Int.mul_nonneg (show 0 ≤ k*c*(c-3)-4*(c+1)*(c+1) by omega)
    (Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k by omega))
  have := Int.mul_nonneg (show 0 ≤ k*(2*c-3)-8*(c+1) by omega)
    (Int.mul_nonneg (show 0 ≤ k by omega) xp)
  have := Int.mul_nonneg (show 0 ≤ k-4 by omega) (Int.mul_nonneg xp xp)
  dsimp [x] at *
  grind

/-- At large widths the only k ≥ 5 corner parameters are in the t = 2
    family. In particular the offset n-A is at most three. -/
theorem largeEndpointTwo {n k A D num den : Int} (hn : 362 ≤ n) (hk : 5 ≤ k)
    (kA : k ≤ A) (hA : A ≤ n) (dir : D = 1 ∨ D = -1)
    (np : 0 < num) (dp : 0 < den) (g : EndpointSigns n A k D num den) :
    0 ≤ n-A ∧ n-A ≤ n-k ∧ 0 ≤ n-k ∧ n-k ≤ 3 := by
  have coarse := endpointCoarseBound hk kA hA dir dp np g
  have raw : (2*n-3*k)*n*k < 2*(2*n+k)*(2*n+k) := by
    have := Int.mul_nonneg (show 0 ≤ n-A by omega) (Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k by omega))
    grind
  have cut := coarseSlopeCut (c:=24) hk raw (by omega) (by omega)
  have big : 26 ≤ k := by omega
  have low := coarseSlopeCut (c:=4) hk raw (by omega) (by omega)
  have kp : 0 < k*k := Int.mul_pos (by omega) (by omega)
  have upper : 2*(2*n+k)*(2*n+k) ≤ 50*k*k := by
    have := Int.mul_nonneg (show 0 ≤ 4*k-2*n by omega) (show 0 ≤ 6*k+2*n by omega)
    grind
  have near : 4*n < 7*k := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonneg (show 0 ≤ 4*n-7*k by omega)
      (Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ k by omega))
    have := Int.mul_nonneg (show 0 ≤ n-100 by omega) (Int.le_of_lt kp)
    grind
  by_cases two : 4*n ≤ 5*k
  · have dev := gridEndpointDeviation (t:=2) (a:=2*n-2*k) (by omega) (by omega)
        kA hA (by omega) (by omega) (Or.inl (by omega)) dir dp g
    omega
  · let s := 2*n-3*k
    have fam : 2*n = 3*k+s := by dsimp [s]; omega
    have small : -6 ≤ s ∧ s ≤ 6 := by
      by_cases pos : 0 ≤ s
      · have := gridEndpointDeviation (by omega) (by omega) kA hA (by omega)
          (show 2*s ≤ k by omega) (Or.inl fam) dir dp g
        omega
      · have := gridEndpointDeviation (t:=3) (by omega) (by omega) kA hA (by omega)
          (show 2*(-s) ≤ k by omega) (Or.inr (by omega)) dir dp g
        omega
    have off : n-31 ≤ A := by
      apply Classical.byContradiction
      intro neg
      have := Int.mul_nonneg (show 0 ≤ n-A-31 by omega) (Int.le_of_lt kp)
      have := Int.mul_nonneg (show 0 ≤ s+6 by omega)
        (Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ k by omega))
      have := Int.mul_nonneg (show 0 ≤ 2*k-n by omega) (show 0 ≤ k by omega)
      dsimp [s] at *
      grind
    exact (threeColumnNoEndpoint hn fam small (endpointSignsOdd (by omega) kA hA g)
      ⟨off,hA⟩ dir.symm dp g).elim

#print axioms largeEndpointTwo

theorem FanCorner.gridSide {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) {i v : Int} (hf : Grid n (i,v)) :
    c.point.val (i,v) < c.point.k ↔ (A-b)*(i+v) < 2*n*(A-i) := by
  obtain ⟨num,den,_,_,g,side⟩ := fanCornerEndpointData c A b D h.dir h.base h.opposite
    h.rightIndex h.first h.last h.fan
  let j := A-i
  let m := i+v
  have e : (A-j,m-(A-j)) = (i,v) := by apply Prod.ext <;> dsimp [j,m] <;> omega
  have mem : Grid n (A-j,m-(A-j)) := e.symm ▸ hf
  have ord := g j m mem
  rw [← e,side j m mem]
  change m*den < (j+D)*num ↔ (A-b)*m < 2*(n : Int)*j
  omega

/-- When k = 1 every grid chord has the same sign as on the bottom
    interval between columns A-1 and A. -/
theorem FanCorner.unitSix {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) (hk : A-b = 1) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  classical
  by_cases horiz : ∃ t, SegmentSide n (BoundaryChord n u) .lower c.point (.horizontal t)
  · obtain ⟨t,ht⟩ := horiz
    exact horizontalBoundarySix n u c ht
  have reg : Regular (Grid n) c.point :=
    fun e he => c.regular e ((boundaryChord_iff ..).mpr (Or.inl he))
  have cap : Horizontal (Grid n) .lower c.point false := by
    refine ⟨⟨2,0,2*A-1⟩,⟨rfl,by change (0:Int) < 2; decide⟩,?_⟩
    rintro ⟨i,v⟩ hf
    have rule := h.gridSide hf
    have base := h.base
    dsimp [Grid] at hf
    rw [hk] at rule
    by_cases lt : i < A
    · have ord := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A-i by omega)
          (show 0 ≤ 2*(n : Int) by omega)
      have side : c.point.val (i,v) < c.point.k := rule.mpr (by grind)
      simp only [side,ite_true]; dsimp [Point.val]; omega
    · have ord := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(n : Int) by omega)
          (show A-i ≤ 0 by omega)
      have side : ¬ c.point.val (i,v) < c.point.k := by intro hp; have := rule.mp hp; omega
      simp only [side,ite_false]; dsimp [Point.val]; omega
  have cover (p : Point) (bot : Horizontal (Grid n) .lower p false) :
      Bounded 3 (LeftWall (Lines n) Lower p) := by
    obtain ⟨g,hg,wg⟩ := capLeft n .lower p false bot
    obtain ⟨l,hl,wl⟩ := pencilOne n false p
    obtain ⟨r,hr,wr⟩ := pencilOne n true p
    refine ⟨g++l++r,by simp; omega,?_⟩
    intro e he
    rcases he.1 with h|h|h
    · have := wg e (restrictLeft he h (fun _ => Or.inl) (fun _ x => x))
      simp [this]
    · simp [wl e ⟨he,h⟩]
    · simp [wr e ⟨he,h⟩]
  obtain ⟨l,hl,wl⟩ := cover _ cap
  obtain ⟨r,hr,wr⟩ := cover _ (mirrorCap reg cap)
  refine ⟨l.map Side.left ++ r.map Side.right,by simp; omega,?_⟩
  intro s hs
  have w := (boundarySide_iff ..).mp hs
  cases s with
  | left e => simp [wl e w]
  | right e => simp [wr e w]
  | horizontal t => exact (horiz ⟨t,hs⟩).elim

#print axioms FanCorner.unitSix

private theorem mirror_twice (n : Int) (e : Line) : mirror n (mirror n e) = e := by
  apply Prod.ext <;> dsimp [mirror] <;> omega

private def ClosedAt (n : Nat) (p q : Point) :=
  ∀ f, Lines n f → (if p.val f < p.k then q.val f ≤ q.k else q.k ≤ q.val f)

/-- Cover the physical supporting lines. Regularity determines the side label. -/
private theorem coverPhysical {n : Nat} {u : Bool} (c : Cell n .lower (BoundaryChord n u))
    (xs : List Line) (len : xs.length ≤ 6)
    (cover : ∀ q, Lower q → ClosedAt n c.point q → ∀ e, Lines n e → q.val e = q.k →
      (∀ f, Lines n f → f ≠ e →
        (if c.point.val f < c.point.k then q.val f < q.k else q.k < q.val f)) → e ∈ xs) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  classical
  by_cases horiz : ∃ t, SegmentSide n (BoundaryChord n u) .lower c.point (.horizontal t)
  · obtain ⟨t,ht⟩ := horiz
    exact horizontalBoundarySix n u c ht
  let label := fun e => wallLabel n (decide (c.point.val e < c.point.k)) e
  refine ⟨xs.map label,by simpa using len,?_⟩
  have mem {e} (s : Bool) (he : Lines n e)
      (hs : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n s e)) :
      wallLabel n s e ∈ xs.map label := by
    obtain ⟨sign,q,hq,eq,w⟩ := physicalWitness c s hs
    have closed : ClosedAt n c.point q := by
      intro f hf
      by_cases same : f = e
      · subst f; split <;> omega
      · have h := w f hf same
        by_cases side : c.point.val f < c.point.k <;> simpa only [side,ite_true,ite_false] using (show (if c.point.val f < c.point.k then q.val f ≤ q.k else q.k ≤ q.val f) from by split <;> split at h <;> omega)
    have el := cover q hq closed e he eq w
    have lab : label e = wallLabel n s e := by
      cases s with
      | true => simp at sign; simp [label,sign]
      | false => simp at sign; simp [label,show ¬ c.point.val e < c.point.k from by omega]
    exact List.mem_map.mpr ⟨e,el,lab⟩
  intro s hs
  have h := (boundarySide_iff ..).mp hs
  cases s with
  | left e => exact mem true h.1 hs
  | right e =>
    have hm := mem (e:=mirror n e) false (mirrorLines h.1)
      (by simpa [wallLabel,mirror_twice] using hs)
    simpa [wallLabel,mirror_twice] using hm
  | horizontal t => exact (horiz ⟨t,hs⟩).elim

private theorem closedGrid {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) {q : Point} (hc : ClosedAt n c.point q)
    {i v : Int} (hf : Grid n (i,v)) :
    ((A-b)*(i+v) < 2*n*(A-i) → q.val (i,v) ≤ q.k) ∧
    (2*n*(A-i) ≤ (A-b)*(i+v) → q.k ≤ q.val (i,v)) := by
  have hq := hc _ (Or.inl hf)
  simp only [h.gridSide hf] at hq
  split at hq <;> constructor <;> intro h <;> omega

private theorem closedFan {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {q e side} (he : Lines n e) (hc : ClosedAt n c.point q)
    (hs : SegmentSide n (BoundaryChord n u) .lower c.point (wallLabel n side e)) :
    if side then q.val e ≤ q.k else q.k ≤ q.val e := by
  have sign := (physicalWitness c side hs).1
  have bound := hc _ he
  cases side <;> simp at sign ⊢ <;> split at bound <;> omega

/-- With k = 3 and D = -1, the only possible grid supports are the lowest
    chord in column one and the two chords bracketing 4n/3 in column two. -/
theorem FanCorner.threeBackSix {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b : Int} (h : FanCorner c A b (-1)) (hk : A-b = 3) (hn : 19 ≤ n) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  let N : Int := n
  let m := 4*N/3
  let G (j r : Int) : Line := (A-j,r-(A-j))
  let L (z : Int) : Line := (z,-z)
  let R (z : Int) : Line := (z,2*N-z)
  have ha := h.base
  have hb := h.rightIndex
  have nn : 19 ≤ N := by dsimp [N]; omega
  obtain ⟨_,_,num,den,_,dp,g⟩ := h.parameters
  rw [hk] at g
  have gm : ∀ j r, 0 ≤ A-j → A-j ≤ N → A-j ≤ r → r ≤ A-j+N → Grid n (G j r) := by
    intro j r h1 h2 h3 h4; dsimp [Grid,G,N] at *; omega
  have one := gm 1 (A-1) (by omega) (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)
  have above : 2*N < 3*(A-1) := by
    by_cases small : 3*(A-1) ≤ 2*N
    · have := (g 1 (A-1) one).1 (by simpa [N] using small)
      have := Int.mul_nonneg (show 0 ≤ A-1 by omega) (Int.le_of_lt dp)
      grind
    · omega
  have mid : Grid n (G 2 m) := by apply gm <;> dsimp [m,N] at * <;> omega
  have next : Grid n (G 2 (m+1)) := by apply gm <;> dsimp [m,N] at * <;> omega
  have md : 3*m < 4*N := by
    have both := g 2 m mid
    dsimp [m,N] at *; omega
  apply coverPhysical c [L A,L (A-1),R b,G 1 (A-1),G 2 m,G 2 (m+1)] (by simp)
  intro q iq closed e he eq _
  let H := q.s-q.t
  have hp : 0 < H := by have := iq.2; dsimp [H]; omega
  have tp := iq.1
  have ll := closedFan (c:=c) (side:=false) (e:=L A)
    (Or.inr (Or.inl ⟨ha.1,ha.2,rfl⟩)) closed h.first
  have lr := closedFan (c:=c) (side:=true) (e:=L (A-1))
    (Or.inr (Or.inl ⟨h.opposite.1,h.opposite.2,rfl⟩)) closed h.last
  have rr := closedFan (c:=c) (side:=true) (e:=R b)
    (Or.inr (Or.inr ⟨hb.1,hb.2,rfl⟩)) closed h.fan
  have lo : H*(A-1) ≤ q.k := by dsimp [Point.val,L,H] at *; grind
  have hi : q.k ≤ H*A := by dsimp [Point.val,L,H] at *; grind
  have fan : H*b+q.t*(2*N) ≤ q.k := by dsimp [Point.val,R,H] at *; grind
  have cg (j v : Int) (mem : Grid n (G j v)) :
      (3*v < 2*N*j → H*(A-j)+q.t*v ≤ q.k) ∧
      (2*N*j ≤ 3*v → q.k ≤ H*(A-j)+q.t*v) := by
    have o := closedGrid h closed mem
    rw [hk] at o
    dsimp [G,Point.val,H,N] at *
    grind
  have on := (cg _ _ one).2 (by omega)
  have ml := (cg _ _ mid).1 (by omega)
  have mh := (cg _ _ next).2 (by dsimp [m]; omega)
  obtain ⟨i,v⟩ := e
  have value : H*i+q.t*(i+v) = q.k := by dsimp [H,Point.val] at *; grind
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases he with grid|left|right
  · dsimp [Grid] at grid
    let j := A-i
    have jp : 1 ≤ j := by
      apply Classical.byContradiction; intro neg
      have := Int.mul_nonneg (show 0 ≤ i-A by dsimp [j] at neg; omega) (Int.le_of_lt hp)
      have := Int.mul_pos (show 0 < i+v by dsimp [j] at neg; omega) tp
      grind
    have j2 : j ≤ 2 := by
      apply Classical.byContradiction; intro neg
      have := Int.mul_nonneg (show 0 ≤ b-i by dsimp [j] at neg; omega) (Int.le_of_lt hp)
      have := Int.mul_pos (show 0 < 2*N-i-v by dsimp [j,N] at *; omega) tp
      grind
    by_cases j1 : j = 1
    · have ii : i = A-1 := by dsimp [j] at *; omega
      have vv : v = 0 := by
        by_cases pos : 0 < v
        · have := Int.mul_pos pos tp; subst i; grind
        · omega
      right; right; right; left
      apply Prod.ext <;> dsimp [G] <;> omega
    · have ii : i = A-2 := by dsimp [j] at *; omega
      have rng : m ≤ i+v ∧ i+v ≤ m+1 := by
        constructor
        · apply Classical.byContradiction; intro neg
          have := Int.mul_lt_mul_of_pos_left (show i+v < m by omega) tp
          grind
        · apply Classical.byContradiction; intro neg
          have := Int.mul_lt_mul_of_pos_left (show m+1 < i+v by omega) tp
          grind
      right; right; right; right
      by_cases eqm : i+v = m
      · left; apply Prod.ext <;> dsimp [G] <;> omega
      · right; apply Prod.ext <;> dsimp [G] <;> omega
  · dsimp [LeftFan] at left
    have bounds : A-1 ≤ i ∧ i ≤ A := by
      constructor
      · apply Classical.byContradiction; intro neg
        have := Int.mul_lt_mul_of_pos_left (show i < A-1 by omega) hp
        obtain ⟨_,_,rfl⟩ := left; grind
      · apply Classical.byContradiction; intro neg
        have := Int.mul_lt_mul_of_pos_left (show A < i by omega) hp
        obtain ⟨_,_,rfl⟩ := left; grind
    by_cases eqi : i = A
    · left; apply Prod.ext <;> dsimp [L] <;> omega
    · right; left; apply Prod.ext <;> dsimp [L] <;> omega
  · dsimp [RightFan] at right
    have eqi : i = b := by
      rcases Int.lt_trichotomy i b with lt|eqi|gt
      · have := Int.mul_lt_mul_of_pos_left lt hp
        dsimp [N] at *; obtain ⟨_,_,rfl⟩ := right; grind
      · exact eqi
      · have := Int.mul_le_mul_of_nonneg_left (show A-2 ≤ i by omega) (Int.le_of_lt hp)
        have := Int.mul_lt_mul_of_pos_left (show m+1 < 2*N by dsimp [m]; omega) tp
        dsimp [N] at *; obtain ⟨_,_,rfl⟩ := right; grind
    right; right; left; apply Prod.ext <;> dsimp [R,N] <;> omega

#print axioms FanCorner.threeBackSix

private theorem twoGridPinch {n A k D num den l r a b : Int}
    (dp : 0 < den) (g : EndpointSigns n A k D num den)
    (gl : Grid n (A-l,3*l+a-A)) (gr : Grid n (A-r,3*r+b-A))
    (lp : 0 < l+D) (rp : 0 < r+D)
    (sl : k*a ≤ (2*n-2*k)*l) (sr : (2*n-2*k)*r ≤ k*b)
    (cut : (b-2*D)*(l+D) ≤ (a-2*D)*(r+D)) : False := by
  have lo := (g l (2*l+a) (by dsimp [Grid] at gl ⊢; omega)).1
  have hi := (g r (2*r+b) (by dsimp [Grid] at gr ⊢; omega)).2
  have := chartPinch lp rp dp (lo (by grind)) (hi (by grind))
  grind

set_option maxHeartbeats 2000000 in
/-- The grid-endpoint tests leave five residue cases in the near-2 family. -/
theorem twoColumnResidues {n A k D num den : Int} (hn : 19 ≤ n)
    (range : 0 ≤ n-A ∧ n-A ≤ n-k ∧ n-k ≤ 3) (ha : A+D ≤ n)
    (odd : ∃ v, k = 2*v+1) (dir : D = 1 ∨ D = -1)
    (dp : 0 < den) (g : EndpointSigns n A k D num den) :
    (n-k = 1 ∧ D = -1 ∧ (n%6 = 2 ∨ (n%6 = 4 ∧ n-A = 0))) ∨
    (n-k = 3 ∧ D = 1 ∧ n%6 = 2 ∧ (n-A = 1 ∨ n-A = 2)) := by
  apply Classical.byContradiction
  intro neg
  let w := n/6
  have pin (l r a b : Int) {d : Int} (eqd : 2*n-2*k = d)
      (gl : Grid n (A-l,3*l+a-A)) (gr : Grid n (A-r,3*r+b-A))
      (lp : 0 < l+D) (rp : 0 < r+D) (sl : k*a ≤ d*l) (sr : d*r ≤ k*b)
      (cut : (b-2*D)*(l+D) ≤ (a-2*D)*(r+D)) : False :=
    twoGridPinch dp g gl gr lp rp (eqd ▸ sl) (eqd ▸ sr) cut
  obtain ⟨v,hv⟩ := odd
  have ds : n-k = 0 ∨ n-k = 1 ∨ n-k = 2 ∨ n-k = 3 := by omega
  rcases ds with hd|hd|hd|hd
  · have os : n-A = 0 := by omega
    rcases dir with rfl|rfl
    · omega
    · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
      rcases mods with hr|hr|hr
      · apply pin (3*w) (3*w) (0) (0) (d:=0) <;> (try dsimp [Grid,w]) <;> omega
      · apply pin (3*w) (3*w) (0) (0) (d:=0) <;> (try dsimp [Grid,w]) <;> omega
      · apply pin (3*w) (3*w) (0) (0) (d:=0) <;> (try dsimp [Grid,w]) <;> omega
  · have os : n-A = 0 ∨ n-A = 1 := by omega
    rcases os with ho|ho
    · rcases dir with rfl|rfl
      · omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (4*w-1) (0) (2) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
        · omega
        · omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (3*w) (2*w) (1) (1) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (2*w) (1) (1) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (3*w) (1) (1) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (4*w-1) (0) (2) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
        · omega
        · apply pin (2*w+1) (3*w+1) (0) (1) (d:=2) <;> (try dsimp [Grid,w]) <;> omega
  · have os : n-A = 0 ∨ n-A = 1 ∨ n-A = 2 := by omega
    rcases os with ho|ho|ho
    · rcases dir with rfl|rfl
      · omega
      · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w-1) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+2) (4*w+1) (1) (3) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
        rcases mods with hr|hr|hr
        · apply pin (3*w) (2*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (2*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (3*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w-1) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
        rcases mods with hr|hr|hr
        · apply pin (3*w) (2*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (2*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (4*w) (3*w) (2) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w-1) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (3*w) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (1) (2) (d:=4) <;> (try dsimp [Grid,w]) <;> omega
  · have os : n-A = 0 ∨ n-A = 1 ∨ n-A = 2 ∨ n-A = 3 := by omega
    rcases os with ho|ho|ho|ho
    · rcases dir with rfl|rfl
      · omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w) (2) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (3*w) (2) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (2) (3) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (2*w-1) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · omega
        · apply pin (4*w+1) (2*w) (4) (3) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w) (2) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (4*w-1) (1) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (2) (3) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (2*w-1) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · omega
        · apply pin (3*w) (2*w) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w) (2) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (4*w-1) (1) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w+1) (3*w) (2) (3) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
    · rcases dir with rfl|rfl
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (2*w-1) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (2*w-1) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (3*w) (2*w) (2) (2) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
      · have mods : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by omega
        rcases mods with hr|hr|hr
        · apply pin (2*w) (3*w) (2) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (4*w-1) (1) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega
        · apply pin (2*w) (4*w) (1) (4) (d:=6) <;> (try dsimp [Grid,w]) <;> omega

#print axioms twoColumnResidues

private def UnderPair (M U K V m B : Int) :=
  (M ≤ m ∧ M*B ≤ m*U) ∨
  (m ≤ K ∧ K*(B+2) ≤ m*(V+2)) ∨
  (K ≤ m ∧ m ≤ M ∧ (M-K)*B ≤ (U-V)*m+M*V-K*U)

/-- A line through an interior wall witness cannot lie below this two-piece
    envelope. The three alternatives cover the two ends and their junction. -/
private theorem pairObstruction {M U K V m B y x H : Int}
    (hp : 0 < H) (mp : 0 < m) (order : K < M)
    (xl : 0 ≤ x) (xr : x ≤ 2*H) (eq : m*y = x+B*H)
    (g : x+U*H < M*y) (f : x+V*H < K*y) (test : UnderPair M U K V m B) : False := by
  rcases test with ⟨mm,b⟩|⟨mm,b⟩|⟨km,mm,b⟩
  · have := Int.mul_lt_mul_of_pos_left g mp
    have := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
    have := Int.mul_nonneg (show 0 ≤ m-M by omega) xl
    have := congrArg (fun z : Int => M*z) eq
    grind
  · have := Int.mul_lt_mul_of_pos_left f mp
    have := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
    have := Int.mul_nonneg (show 0 ≤ K-m by omega) (show 0 ≤ 2*H-x by omega)
    have := congrArg (fun z : Int => K*z) eq
    grind
  · have := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
    have := congrArg (fun z : Int => (M-K)*z) eq
    by_cases lt : K < m
    · have := Int.mul_lt_mul_of_pos_left g (show 0 < m-K by omega)
      have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt f) (show 0 ≤ M-m by omega)
      grind
    · have := Int.mul_lt_mul_of_pos_left f (show 0 < M-m by omega)
      grind

private theorem cornerRightFanSide {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D i : Int} (h : FanCorner c A b D) (hi : 0 ≤ i ∧ i < n) :
    c.point.val (i,2*(n : Int)-i) < c.point.k ↔ i < b ∨ (i = b ∧ D = -1) := by
  obtain ⟨sign,q,hq,eq,w⟩ := physicalWitness c _ h.fan
  by_cases same : i = b
  · subst i; rcases h.dir with rfl|rfl <;> simp at sign ⊢ <;> omega
  · have ne : (i,2*(n : Int)-i) ≠ (b,2*(n : Int)-b) := by intro e; exact same (congrArg Prod.fst e)
    have v := signAtWall w (Or.inr (Or.inr ⟨hi.1,hi.2,rfl⟩)) ne
    have pos : 0 < q.s-q.t := by have := hq.2; omega
    by_cases less : i < b
    · have := Int.mul_lt_mul_of_pos_left less pos
      by_cases below : c.point.val (i,2*(n : Int)-i) < c.point.k
      · simp [below,less]
      · have := v.2 below; dsimp [Point.val] at *; grind
    · have := Int.mul_lt_mul_of_pos_left (show b < i by omega) pos
      by_cases below : c.point.val (i,2*(n : Int)-i) < c.point.k
      · have := v.1 below; dsimp [Point.val] at *; grind
      · simp [below,less,same]

private def mass (e : Line) := e.1+e.2
private def intercept (o E : Int) (e : Line) := E*(2*(o-e.1)-mass e)
private def chartSide (n A k b D : Int) (e : Line) :=
  (Grid n e ∧ k*mass e < 2*n*(A-e.1)) ∨
    (RightFan n e ∧ (e.1 < b ∨ (e.1 = b ∧ D = -1)))

private theorem cornerChartSide {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) {e : Line} (he : Grid n e ∨ RightFan n e) :
    c.point.val e < c.point.k ↔ chartSide n A (A-b) b D e := by
  obtain ⟨i,v⟩ := e
  rcases he with gr|rf
  · have nr : ¬ RightFan n (i,v) := by dsimp [Grid,RightFan] at *; omega
    constructor
    · intro p; exact Or.inl ⟨gr,(h.gridSide gr).mp p⟩
    · rintro (⟨_,p⟩|⟨p,_⟩)
      · exact (h.gridSide gr).mpr p
      · exact (nr p).elim
  · have ng : ¬ Grid n (i,v) := by dsimp [Grid,RightFan] at *; omega
    have z : v = 2*(n : Int)-i := rf.2.2
    subst v
    have law := cornerRightFanSide h (i:=i) ⟨rf.1,rf.2.1⟩
    constructor
    · intro p; exact Or.inr ⟨rf,law.mp p⟩
    · rintro (⟨p,_⟩|⟨_,p⟩)
      · exact (ng p).elim
      · exact law.mpr p

private def PairValid (n A k b D o E : Int) (g f : Line) :=
  let allowed := fun e => Grid n e ∨ RightFan n e
  let hasSide :=  fun e => chartSide n A k b D e ↔ E = -1
  allowed g ∧ allowed f ∧ hasSide g ∧ hasSide f ∧ mass f < mass g ∧
    ∀ e, allowed e → hasSide e → UnderPair (mass g) (intercept o E g)
      (mass f) (intercept o E f) (mass e) (intercept o E e)

private theorem cornerPairCover {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) (a : Int)
    (order : (A = a ∧ D = 1) ∨ (A = a+1 ∧ D = -1))
    (g f l r : Line)
    (right : PairValid n A (A-b) b D a 1 g f)
    (left : PairValid n A (A-b) b D (a+1) (-1) l r) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  let L (i : Int) : Line := (i,-i)
  apply coverPhysical c [L a,L (a+1),g,f,l,r] (by simp)
  intro q iq cl e he eq strict
  let H := q.s-q.t
  have hp : 0 < H := by have := iq.2; dsimp [H]; omega
  have fanBounds : H*a ≤ q.k ∧ q.k ≤ H*(a+1) := by
    have first := closedFan (c:=c) (Or.inr (Or.inl ⟨h.base.1,h.base.2,rfl⟩)) cl h.first
    have last := closedFan (c:=c) (Or.inr (Or.inl ⟨h.opposite.1,h.opposite.2,rfl⟩)) cl h.last
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [Point.val,H] at first last ⊢ <;> grind only
  by_cases inside : e ∈ [L a,L (a+1),g,f,l,r]
  · exact inside
  exfalso
  have run (o E : Int) (G F : Line) (v : PairValid n A (A-b) b D o E G F)
      (neG : G ≠ e) (neF : F ≠ e) (orient : (E=1 ∧ o=a) ∨ (E= -1 ∧ o=a+1))
      (mem : Grid n e ∨ RightFan n e) (side : chartSide n A (A-b) b D e ↔ E= -1) : False := by
    obtain ⟨mg,mf,sg,sf,orderM,all⟩ := v
    let x := 2*E*(q.k-o*H)
    let y := E*(2*q.t-H)
    have identity (z : Line) : mass z*y-x-intercept o E z*H = 2*E*(q.val z-q.k) := by
      dsimp [x,y,H,mass,intercept,Point.val]; grind
    have active (z : Line) (hz : Grid n z ∨ RightFan n z)
        (sz : chartSide n A (A-b) b D z ↔ E= -1) (ne : z ≠ e) :
        x+intercept o E z*H < mass z*y := by
      have sign := (cornerChartSide h hz).trans sz
      have wz := strict z (hz.elim Or.inl (fun r => Or.inr (Or.inr r))) ne
      have rel := identity z
      rcases orient with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split at wz <;> grind
    have mp : 0 < mass e := by
      have ap : 1 ≤ a := by rcases order with z|z <;> have := h.opposite <;> have := h.base <;> omega
      have := Int.mul_le_mul_of_nonneg_left ap (Int.le_of_lt hp)
      rcases mem with gr|rf
      · by_cases pos : 0 < mass e
        · exact pos
        · obtain ⟨i,v⟩ := e
          dsimp [Grid,mass] at gr pos
          have zi : i = 0 := by omega
          have zv : v = 0 := by omega
          simp [zi,zv,Point.val] at eq
          omega
      · dsimp [mass,RightFan] at *; grind
    apply pairObstruction hp mp orderM (y:=y) (x:=x) (B:=intercept o E e) (U:=intercept o E G) (V:=intercept o E F)
    · rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [x]; all_goals grind
    · rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [x]; all_goals grind
    · have t := identity e; simp only [eq,Int.sub_self,Int.mul_zero] at t; omega
    · exact active G mg sg neG
    · exact active F mf sf neF
    · exact all e mem side
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at inside
  by_cases mem : Grid n e ∨ RightFan n e
  · by_cases side : chartSide n A (A-b) b D e
    · exact run _ _ _ _ left (Ne.symm inside.2.2.2.2.1) (Ne.symm inside.2.2.2.2.2)
        (Or.inr ⟨rfl,rfl⟩) mem (by simp [side])
    · exact run _ _ _ _ right (Ne.symm inside.2.2.1) (Ne.symm inside.2.2.2.1)
        (Or.inl ⟨rfl,rfl⟩) mem (by simp [side])
  · obtain ⟨i,v⟩ := e
    rcases he with gr|lf|rf
    · exact mem (Or.inl gr)
    · dsimp [LeftFan] at lf
      obtain ⟨_,_,rfl⟩ := lf
      have val : H*i = q.k := by dsimp [H,Point.val] at *; grind
      rcases Int.lt_trichotomy i a with lt|rfl|gt
      · have := Int.mul_lt_mul_of_pos_left lt hp; omega
      · exact inside.1 rfl
      · by_cases z : i = a+1
        · exact inside.2.1 (by simp [L,z])
        · have := Int.mul_lt_mul_of_pos_left (show a+1 < i by omega) hp; omega
    · exact mem (Or.inr rf)

private theorem underPairMono {M U K V m B C : Int} (h : UnderPair M U K V m C)
    (mk : K ≤ M) (kp : 0 ≤ K) (bc : B ≤ C) : UnderPair M U K V m B := by
  rcases h with ⟨s,h⟩|⟨s,h⟩|⟨s,t,h⟩
  · have := Int.mul_le_mul_of_nonneg_left bc (show 0 ≤ M by omega)
    exact Or.inl ⟨s,by omega⟩
  · have := Int.mul_le_mul_of_nonneg_left (show B+2 ≤ C+2 by omega) kp
    exact Or.inr (Or.inl ⟨s,by omega⟩)
  · have := Int.mul_le_mul_of_nonneg_left bc (show 0 ≤ M-K by omega)
    exact Or.inr (Or.inr ⟨s,t,by omega⟩)

/-- In the dual chart a grid point below the active envelope satisfies a
    single angular inequality. The neighbouring right-fan points are ordered
    by their first coordinate. -/
private theorem chartAngular {n A k b D o E i v B : Int} (np : 0 < n)
    (orient : E = 1 ∨ E = -1) (hb : b = A-k)
    (hb' : B = intercept o E (i,v)) (he : Grid n (i,v) ∨ RightFan n (i,v))
    (side : chartSide n A k b D (i,v) ↔ E = -1) :
    n*B ≤ -(E*(n-k))*(i+v)+(2*E*(o-A))*n := by
  have eq := congrArg (fun x : Int => n*x) hb'
  dsimp [intercept,mass] at eq
  rcases he with grid|rf
  · have nr : ¬ RightFan n (i,v) := by dsimp [Grid,RightFan] at *; omega
    have rule : k*(i+v) < 2*n*(A-i) ↔ E = -1 := by
      constructor
      · intro p; exact side.mp (Or.inl ⟨grid,p⟩)
      · intro p
        rcases side.mpr p with ⟨_,lt⟩|⟨im,_⟩
        · exact lt
        · exact (nr im).elim
    rcases orient with rfl|rfl <;> grind
  · have ng : ¬ Grid n (i,v) := by dsimp [RightFan,Grid] at *; omega
    have rule : (i<b ∨ (i=b ∧ D= -1)) ↔ E= -1 := by
      constructor
      · intro p; exact side.mp (Or.inr ⟨rf,p⟩)
      · intro p
        rcases side.mpr p with ⟨im,_⟩|⟨_,p⟩
        · exact (ng im).elim
        · exact p
    have vv : v = 2*n-i := rf.2.2
    subst v b
    rcases orient with rfl|rfl
    · have := Int.mul_nonneg (show 0 ≤ i-(A-k) by grind) (Int.le_of_lt np); grind
    · have := Int.mul_nonneg (show 0 ≤ A-k-i by grind) (Int.le_of_lt np); grind

private theorem pairFromArithmetic {n A k b D o E c z M U K V : Int} {g f : Line}
    (np : 0 < n) (dir : E=1 ∨ E= -1) (bk : b=A-k)
    (coef : c= -(E*(n-k))) (shift : z=2*E*(o-A))
    (gm : mass g = M) (gb : intercept o E g = U)
    (fm : mass f = K) (fb : intercept o E f = V)
    (mg : Grid n g ∨ RightFan n g) (mf : Grid n f ∨ RightFan n f)
    (sg : chartSide n A k b D g ↔ E= -1) (sf : chartSide n A k b D f ↔ E= -1)
    (ord : K < M)
    (test : ∀ i v B : Int, (Grid n (i,v) ∨ RightFan n (i,v)) →
      (RightFan n (i,v) → ((i<b ∨ (i=b ∧ D= -1)) ↔ E= -1)) →
      B = E*(2*(o-i)-(i+v)) → n*B ≤ c*(i+v)+z*n → UnderPair M U K V (i+v) B) :
    PairValid n A k b D o E g f := by
  refine ⟨mg,mf,sg,sf,by omega,?_⟩
  rintro ⟨i,v⟩ he hs
  rw [gm,gb,fm,fb]
  apply test i v _ he _ rfl
  · rw [coef,shift]
    exact chartAngular np dir bk rfl he hs
  · intro rf
    have ng : ¬Grid n (i,v) := by dsimp [Grid,RightFan] at *; omega
    constructor
    · intro p; exact hs.mp (Or.inr ⟨rf,p⟩)
    · intro p; rcases hs.mpr p with ⟨gg,_⟩|⟨_,z⟩
      · exact (ng gg).elim
      · exact z

private theorem angleCap {n B c z m : Int} (hn : 0 < n) (hm : 0 ≤ m ∧ m ≤ 2*n)
    (hc : c ≤ 3) (hz : z ≤ 2) (ang : n*B ≤ c*m+z*n) : B ≤ 8 := by
  apply Classical.byContradiction; intro neg
  have := Int.mul_le_mul_of_nonneg_left (show 9 ≤ B by omega) (Int.le_of_lt hn)
  have := Int.mul_le_mul_of_nonneg_right hc hm.1
  have := Int.mul_le_mul_of_nonneg_right hz (Int.le_of_lt hn)
  grind

local macro "check_pair_intercepts" n:term : tactic =>
  `(tactic|
    (intro i v B mem fan eq angle
     have rng : 0 ≤ i+v ∧ i+v ≤ 2*$n := by
       rcases mem with h|h <;> dsimp [Grid,RightFan] at h <;> omega
     have cap := angleCap (by omega) rng (by decide) (by decide) angle
     dsimp [Grid,RightFan] at mem fan
     by_cases low : B ≤ -8
     · apply underPairMono (C:= -8) _ (by omega) (by omega) low
       unfold UnderPair; omega
     · have opts : B= -7 ∨ B= -6 ∨ B= -5 ∨ B= -4 ∨ B= -3 ∨ B= -2 ∨ B= -1 ∨
            B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=6 ∨ B=7 ∨ B=8 := by omega
       rcases opts with opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt
       all_goals rw [opt] at eq angle ⊢; unfold UnderPair; omega))

private theorem twoPairCase1 (w : Int) (hw : 19 ≤ 6*w+2) :
    ∃ g f l r : Line, PairValid (6*w+2) (6*w+2) (6*w+1) (1) (-1) (6*w+1) 1 g f ∧
      PairValid (6*w+2) (6*w+2) (6*w+1) (1) (-1) (6*w+2) (-1) l r := by
  refine ⟨(2,12*w+2),(3*w+2,3*w-1),(1,12*w+3),(3*w+1,3*w+2),?_,?_⟩
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+1) (U:=-6) (V:=-3) (c:=-1) (z:=-2)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+3) (U:=2) (V:=1) (c:=1) (z:=0)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega

private theorem twoPairCase2 (w : Int) (hw : 19 ≤ 6*w+2) :
    ∃ g f l r : Line, PairValid (6*w+2) (6*w+1) (6*w+1) (0) (-1) (6*w) 1 g f ∧
      PairValid (6*w+2) (6*w+1) (6*w+1) (0) (-1) (6*w+1) (-1) l r := by
  refine ⟨(1,12*w+3),(3*w+1,3*w),(0,12*w+4),(3*w,3*w+3),?_,?_⟩
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+1) (U:=-6) (V:=-3) (c:=-1) (z:=-2)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+3) (U:=2) (V:=1) (c:=1) (z:=0)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega

private theorem twoPairCase3 (w : Int) (hw : 19 ≤ 6*w+4) :
    ∃ g f l r : Line, PairValid (6*w+4) (6*w+4) (6*w+3) (1) (-1) (6*w+3) 1 g f ∧
      PairValid (6*w+4) (6*w+4) (6*w+3) (1) (-1) (6*w+4) (-1) l r := by
  refine ⟨(2*w+2,6*w+4),(3*w+3,3*w),(1,12*w+7),(3*w+2,3*w+3),?_,?_⟩
  · apply pairFromArithmetic (M:=8*w+6) (K:=6*w+3) (U:=-4) (V:=-3) (c:=-1) (z:=-2)
    case test => check_pair_intercepts (6*w+4)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega
  · apply pairFromArithmetic (M:=12*w+8) (K:=6*w+5) (U:=2) (V:=1) (c:=1) (z:=0)
    case test => check_pair_intercepts (6*w+4)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega

private theorem twoPairCase4 (w : Int) (hw : 19 ≤ 6*w+2) :
    ∃ g f l r : Line, PairValid (6*w+2) (6*w+1) (6*w-1) (2) (1) (6*w+1) 1 g f ∧
      PairValid (6*w+2) (6*w+1) (6*w-1) (2) (1) (6*w+2) (-1) l r := by
  refine ⟨(2,12*w+2),(3*w+2,3*w-1),(1,12*w+3),(3*w+1,3*w+2),?_,?_⟩
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+1) (U:=-6) (V:=-3) (c:=-3) (z:=0)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+3) (U:=2) (V:=1) (c:=3) (z:=-2)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega

private theorem twoPairCase5 (w : Int) (hw : 19 ≤ 6*w+2) :
    ∃ g f l r : Line, PairValid (6*w+2) (6*w) (6*w-1) (1) (1) (6*w) 1 g f ∧
      PairValid (6*w+2) (6*w) (6*w-1) (1) (1) (6*w+1) (-1) l r := by
  refine ⟨(1,12*w+3),(3*w+1,3*w),(0,12*w+4),(3*w,3*w+3),?_,?_⟩
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+1) (U:=-6) (V:=-3) (c:=-3) (z:=0)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega
  · apply pairFromArithmetic (M:=12*w+4) (K:=6*w+3) (U:=2) (V:=1) (c:=3) (z:=-2)
    case test => check_pair_intercepts (6*w+2)
    all_goals first | (dsimp [chartSide,intercept,mass,RightFan,Grid]; grind only) | omega

set_option maxHeartbeats 1000000 in
/-- The remaining near-2 residues each have two fan walls and at most two
    supporting lines on each of the two chart envelopes. -/
theorem FanCorner.twoColumnSix {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) (hn : 19 ≤ n) (gap : (n : Int)-(A-b) ≤ 3) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  obtain ⟨_,odd,num,den,_,dp,g⟩ := h.parameters
  have ha := h.base
  have hb := h.rightIndex
  have hd := h.opposite
  have res := twoColumnResidues (by omega) (by omega) hd.2 odd h.dir dp g
  let w := (n : Int)/6
  have opts : ((n:Int)%6 = 2 ∧ (n:Int)-(A-b) = 1 ∧ (n:Int)-A = 0 ∧ D = -1) ∨
      ((n:Int)%6 = 2 ∧ (n:Int)-(A-b) = 1 ∧ (n:Int)-A = 1 ∧ D = -1) ∨
      ((n:Int)%6 = 4 ∧ (n:Int)-(A-b) = 1 ∧ (n:Int)-A = 0 ∧ D = -1) ∨
      ((n:Int)%6 = 2 ∧ (n:Int)-(A-b) = 3 ∧ (n:Int)-A = 1 ∧ D = 1) ∨
      ((n:Int)%6 = 2 ∧ (n:Int)-(A-b) = 3 ∧ (n:Int)-A = 2 ∧ D = 1) := by
    rcases res with ⟨hk,rfl,hr|⟨hr,ho⟩⟩|⟨hk,rfl,hr,ho|ho⟩
    · by_cases z : (n:Int)-A=0
      · exact Or.inl ⟨hr,hk,z,rfl⟩
      · exact Or.inr (Or.inl ⟨hr,hk,by omega,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr,hk,ho,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr,hk,ho,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr,hk,ho,rfl⟩)))
  rcases opts with ⟨hr,hk,ho,rfl⟩|⟨hr,hk,ho,rfl⟩|⟨hr,hk,ho,rfl⟩|⟨hr,hk,ho,rfl⟩|⟨hr,hk,ho,rfl⟩
  · have en : (n:Int) = 6*w+2 := by dsimp [w]; omega
    obtain ⟨g₁,g₂,g₃,g₄,rs,ls⟩ := twoPairCase1 w (by omega)
    apply cornerPairCover h (6*w+1) (by right; omega) g₁ g₂ g₃ g₄
    all_goals rw [show A-b = 6*w+1 by omega,show b = 1 by omega,
      show A = 6*w+2 by omega,en]
    · exact rs
    · rwa [show (6*w+1)+1 = 6*w+2 by omega]
  · have en : (n:Int) = 6*w+2 := by dsimp [w]; omega
    obtain ⟨g₁,g₂,g₃,g₄,rs,ls⟩ := twoPairCase2 w (by omega)
    apply cornerPairCover h (6*w) (by right; omega) g₁ g₂ g₃ g₄
    all_goals rw [show A-b = 6*w+1 by omega,show b = 0 by omega,
      show A = 6*w+1 by omega,en]
    · exact rs
    · rwa [show (6*w)+1 = 6*w+1 by omega]
  · have en : (n:Int) = 6*w+4 := by dsimp [w]; omega
    obtain ⟨g₁,g₂,g₃,g₄,rs,ls⟩ := twoPairCase3 w (by omega)
    apply cornerPairCover h (6*w+3) (by right; omega) g₁ g₂ g₃ g₄
    all_goals rw [show A-b = 6*w+3 by omega,show b = 1 by omega,
      show A = 6*w+4 by omega,en]
    · exact rs
    · rwa [show (6*w+3)+1 = 6*w+4 by omega]
  · have en : (n:Int) = 6*w+2 := by dsimp [w]; omega
    obtain ⟨g₁,g₂,g₃,g₄,rs,ls⟩ := twoPairCase4 w (by omega)
    apply cornerPairCover h (6*w+1) (by left; omega) g₁ g₂ g₃ g₄
    all_goals rw [show A-b = 6*w-1 by omega,show b = 2 by omega,
      show A = 6*w+1 by omega,en]
    · exact rs
    · rwa [show (6*w+1)+1 = 6*w+2 by omega]
  · have en : (n:Int) = 6*w+2 := by dsimp [w]; omega
    obtain ⟨g₁,g₂,g₃,g₄,rs,ls⟩ := twoPairCase5 w (by omega)
    apply cornerPairCover h (6*w) (by left; omega) g₁ g₂ g₃ g₄
    all_goals rw [show A-b = 6*w-1 by omega,show b = 1 by omega,
      show A = 6*w by omega,en]
    · exact rs
    · rwa [show (6*w)+1 = 6*w+1 by omega]

#print axioms FanCorner.twoColumnSix

private theorem fanCornerSix {n : Nat} {u : Bool} {c : Cell n .lower (BoundaryChord n u)}
    {A b D : Int} (h : FanCorner c A b D) (hn : 19 ≤ n) :
    Bounded 6 (SegmentSide n (BoundaryChord n u) .lower c.point) := by
  obtain ⟨pos,odd,num,den,np,dp,g⟩ := h.parameters
  by_cases unit : A-b = 1
  · exact h.unitSix unit
  by_cases near : (n:Int)-(A-b) ≤ 3
  · exact h.twoColumnSix hn near
  have kA : A-b ≤ A := by have := h.rightIndex.1; omega
  by_cases back : A-b=3 ∧ D= -1
  · obtain ⟨eq,rfl⟩ := back
    exact h.threeBackSix eq hn
  have three : A-b=3 → D=1 ∧ n<24 := by
    intro eq
    rcases h.dir with rfl|rfl
    · refine ⟨rfl,?_⟩
      by_cases big : 24 ≤ n
      · rw [eq] at g
        exact (threeForwardNoEndpoint (by omega) (by omega) h.base.2 dp g).elim
      · omega
    · exact (back ⟨eq,rfl⟩).elim
  by_cases big : 362 ≤ n
  · have hk : 5 ≤ A-b := by
      obtain ⟨v,hv⟩ := odd
      by_cases eq : A-b=3
      · have := three eq; omega
      · omega
    have := largeEndpointTwo (by omega) hk kA h.base.2 h.dir np dp g
    omega
  · apply False.elim
    apply Finite.noEndpoint n hn (by omega) (by obtain ⟨v,hv⟩ := odd; omega)
      (by omega) odd kA h.base.2 h.opposite.2 h.dir three
      (fun hk => endpointCoarseBound hk kA h.base.2 h.dir dp np g) np dp
    intro j m a b e f
    exact g j m ⟨a,b,e,f⟩

private def swapWall : Side → Side
  | .left e => .right e
  | .right e => .left e
  | .horizontal b => .horizontal b

theorem twoRowSixFromNineteen (n : Nat) (hn : 19 ≤ n) (upper : Bool)
    (c : Cell n .lower (BoundaryChord n upper)) :
    Bounded 6 (SegmentSide n (BoundaryChord n upper) .lower c.point) := by
  apply Classical.byContradiction
  intro large
  obtain ⟨d,orientation,A,b,D,h⟩ := exceedsSix_has_fanCorner c large
  obtain ⟨xs,len,all⟩ := fanCornerSix h hn
  rcases orientation with eq|eq
  · exact large ⟨xs,len,fun s hs => all s (eq ▸ hs)⟩
  apply large
  refine ⟨xs.map swapWall,by simpa using len,?_⟩
  intro s hs
  have w := (boundarySide_iff ..).mp hs
  cases s with
  | horizontal t => exact (large (horizontalBoundarySix n upper c hs)).elim
  | left e =>
    apply List.mem_map.mpr
    refine ⟨.right e,all _ ((boundarySide_iff ..).mpr ?_),rfl⟩
    change LeftWall _ Lower (reflect n d.point) e
    rwa [eq,reflect_twice]
  | right e =>
    apply List.mem_map.mpr
    refine ⟨.left e,all _ ((boundarySide_iff ..).mpr ?_),rfl⟩
    rw [eq]; exact w

/-- The two universal side bounds and the witnesses for the bound eight
    and the first width from which the bound six holds. -/
theorem conjecture6_2 (upper : Bool) :
    (∀ n (c : Cell n .lower (BoundaryChord n upper)),
      Bounded 8 (SegmentSide n (BoundaryChord n upper) .lower c.point)) ∧
    (∀ n, 19 ≤ n → ∀ c : Cell n .lower (BoundaryChord n upper),
      Bounded 6 (SegmentSide n (BoundaryChord n upper) .lower c.point)) ∧
    (∃ c : Cell 9 .lower (BoundaryChord 9 upper),
      ¬ Bounded 7 (SegmentSide 9 (BoundaryChord 9 upper) .lower c.point)) ∧
    (∃ c : Cell 18 .lower (BoundaryChord 18 upper),
      ¬ Bounded 6 (SegmentSide 18 (BoundaryChord 18 upper) .lower c.point)) :=
  ⟨fun n => boundarySegmentBound n upper,fun n hn => twoRowSixFromNineteen n hn upper,
    physicalSharpExamples upper⟩

#print axioms twoRowSixFromNineteen
#print axioms conjecture6_2

#print axioms fanCornerEndpointSigns
#print axioms threeColumnNoEndpoint
#print axioms gridEndpointDeviation
#print axioms threeColumnGridCut
#print axioms spanningColumnDeviation
#print axioms columnEndpointDeviation
#print axioms chartPencilExtrema
#print axioms boundarySide_iff
#print axioms horizontalBoundarySix
#print axioms physicalSharpExamples
#print axioms chartGridResidual
#print axioms chartPinch
#print axioms columnBlockRounding
#print axioms columnDeviationSix
#print axioms symmetricGridCut
#print axioms boundaryChord_iff
#print axioms boundarySegmentBound
#print axioms horizontalFaceSix
#print axioms eightAtNine
#print axioms sevenAtEighteen
#print axioms gridTriple
#print axioms gridLeftTwo
#print axioms chordSides
#print axioms oneRowFour
#print axioms twoRowEight
#print axioms segmentWall_iff
#print axioms horizontalSegment_iff
#print axioms oneRowSegmentBound
#print axioms twoRowSegmentBound
end StainedGlassFaces
