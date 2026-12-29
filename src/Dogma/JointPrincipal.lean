import Dogma.JointPrincipalLedger


set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal
open Tape

def applied (n : Nat) (z : Balance) : Side → Nat
  | .debtor => z.debt.free-z.debt.face
  | .surety => n-z.debt.free

def excess (z : Balance) : Side → Nat
  | .debtor => z.excessD
  | .surety => z.excessP

structure Statement (n : Nat) (z : Balance) (c : Column) (es : List Row) : Prop where
  full : Full z
  ledger : ∀ s, applied n z s + excess z s = received s c es
  shared : applied n z .debtor + applied n z .surety + z.debt.face = n
  rest : z.debt.face = n-(received .debtor c es + received .surety c es)
  settled : settle n (received .debtor c es + received .surety c es) =
    ⟨applied n z .debtor + applied n z .surety, z.debt.face, z.excessD+z.excessP⟩

theorem statement {n z c es}
    (h : Limits (startAt n) z (received .debtor c es) (received .surety c es)) :
    Statement n z c es := by
  simp only [Limits,startAt,Full] at h
  refine ⟨h.1,?_,?_,h.2.1,?_⟩
  · intro s;cases s <;> simp only [applied,excess] <;> omega
  · simp only [applied];omega
  · rw [settle_iff];simp only [Balances,applied];omega

theorem accounts {f t es z} (h : evaluate f t es=some z) :
    Statement f.due.capital z.capital Parts.capital (visible t es) ∧
    Statement f.due.interest z.interest Parts.interest (visible t es) := by
  have a := ((evaluate_iff ..).mp h).2
  obtain ⟨b,c⟩ := limits (z:=beginAt f) ⟨Nat.le_refl _,Nat.le_refl _⟩ a
  exact ⟨statement b,statement c⟩

theorem covered {f t es z} (h : evaluate f t es=some z) : Covered z :=
  ⟨(accounts h).1.full,(accounts h).2.full⟩


def money (s : Side) : List Row → Nat
  | [] => 0
  | e::es => (match e.what with
    | .pay j _ m _ => if s=j then m.units else 0
    | _ => 0) + money s es

theorem breakdown {f es} (h : ∀ e∈es, Documented f e) (s) :
    money s es=received s Parts.capital es + received s Parts.interest es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have a := (h e (by simp)).2.2.2.2
    have b := ih (fun y u => h y (by simp [u]))
    cases v : e.what with
    | ask j w q => cases j <;> simp [money,received,v,project,gross,b]
    | both => simp [money,received,v,project,gross,b]
    | pay j r m q =>
      simp only [Directed,v,Parts.total] at a
      by_cases g : s=j
      · subst j;simp [money,received,v,project,gross,b,a.2];omega
      simp [money,received,v,project,gross,b,g]

def credited (f : Case) (z : State) (s : Side) : Parts :=
  ⟨applied f.due.capital z.capital s,applied f.due.interest z.interest s⟩
def extra (z : State) (s : Side) : Parts :=
  ⟨excess z.capital s,excess z.interest s⟩

theorem byTitle {f t es z} (h : evaluate f t es=some z) (s) :
    (credited f z s).total+(extra z s).total=money s (visible t es) := by
  rw [breakdown ((evaluate_iff ..).mp h).1.rows,← (accounts h).1.ledger,← (accounts h).2.ledger]
  simp only [Parts.total,credited,extra];omega

theorem ceiling {f t es z} (h : evaluate f t es=some z) :
    (credited f z .debtor).total+(credited f z .surety).total+(left z).total=f.due.total ∧
    (∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+(credited f z .surety).total≤n) := by
  have a := (accounts h).1.shared
  have b := (accounts h).2.shared
  have c := ((evaluate_iff ..).mp h).1.opening.funds
  simp only [credited,left,Parts.total] at *
  exact ⟨by omega,fun n e => by have := c n e;omega⟩

def Satisfied (f : Case) (es : List Row) :=
  f.due.capital ≤ received .debtor Parts.capital es + received .surety Parts.capital es ∧
  f.due.interest ≤ received .debtor Parts.interest es + received .surety Parts.interest es

theorem exhausted {f t es z} (h : evaluate f t es=some z) :
    (left z).total=0 ↔ Satisfied f (visible t es) := by
  have a := (accounts h).1.rest
  have b := (accounts h).2.rest
  simp only [left,Parts.total,Satisfied];omega



theorem extend {f t es z} (h : evaluate f t es=some z) (ys w) :
    evaluate f t (es++ys)=some w ↔
      Admitted f t (visible t (es++ys)) ∧ play z (visible t ys)=some w := by
  have ok := (play_iff (z:=beginAt f) ⟨Nat.le_refl _,Nat.le_refl _⟩ _ _).mpr
    ((evaluate_iff ..).mp h).2
  rw [evaluate_iff,Allowed,← play_iff (z:=beginAt f) ⟨Nat.le_refl _,Nat.le_refl _⟩]
  have splitView (xs : List Row) : visible t (xs++ys)=visible t xs ++ visible t ys := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      cases m : e.time.through t <;> simp [visible,m] at ih ⊢ <;> exact ih
  rw [splitView,play_append,ok];rfl

def Fits (z : State) (x : Parts) :=
  x.capital≤(left z).capital ∧ x.interest≤(left z).interest

theorem single {z} (a : Covered z) (s w x y) :
    move z (.ask s w x)=some y ↔ Fits z x ∧ y=z := by
  rw [move_iff a]
  cases s <;> cases y <;> cases z <;>
    simp [Transition,project,One,Fits,left,and_assoc,and_left_comm,and_comm]

theorem together {z} (a : Covered z) (d x p y w) :
    move z (.both d x p y)=some w ↔ Fits z x ∧ Fits z y ∧ w=z := by
  rw [move_iff a]
  cases w;cases z
  simp [Transition,project,One,Fits,left,and_assoc,and_left_comm,and_comm]

theorem orders {z} (a : Covered z) (d x p y w) :
    (move z (.both d x p y)=some w ↔
      ∃ u, move z (.ask .debtor d x)=some u ∧ move u (.ask .surety p y)=some w) ∧
    (move z (.both d x p y)=some w ↔
      ∃ u, move z (.ask .surety p y)=some u ∧ move u (.ask .debtor d x)=some w) := by
  simp only [together a,single a]
  constructor
  · constructor
    · rintro ⟨r,s,v⟩;exact ⟨z,⟨r,rfl⟩,(single a ..).mpr ⟨s,v⟩⟩
    rintro ⟨_,⟨r,rfl⟩,q⟩; exact ⟨r,(single a ..).mp q⟩
  constructor
  · rintro ⟨r,s,v⟩;exact ⟨z,⟨s,rfl⟩,(single a ..).mpr ⟨r,v⟩⟩
  rintro ⟨_,⟨s,rfl⟩,q⟩
  obtain ⟨r,e⟩ := (single a ..).mp q
  exact ⟨r,s,e⟩



def writ (f : Case) (s : Side) (x : Parts) : Writ :=
  let b := title f s
  ⟨b.creditor,b.debtor,b.key,f.packet.debt.currency,x.total⟩

theorem writ_iff {f} (a : Opening f) (s x) :
    DemandOn (title f s) (writ f s x) x ↔ 0<x.total := by
  simp [DemandOn,writ,((titles f a).2.2.2.2 s).1]

def May (f : Case) (z : State) (s : Side) (x : Parts) :=
  ∃ d w, DemandOn (title f s) d x ∧ move z (.ask s d x)=some w

theorem choose {f t es z} (h : evaluate f t es=some z) (s x) :
    May f z s x ↔ 0<x.total ∧ Fits z x := by
  have a := covered h
  constructor
  · rintro ⟨d,w,⟨_,_,_,_,q,pos⟩,r⟩
    exact ⟨q ▸ pos,((single a ..).mp r).1⟩
  rintro ⟨pos,r⟩
  exact ⟨_,z,(writ_iff ((evaluate_iff ..).mp h).1.opening s x).mpr pos,
    (single a ..).mpr ⟨r,rfl⟩⟩

theorem jointChoice {f t es z} (h : evaluate f t es=some z) (x y w) :
    (∃ d p, DemandOn (title f .debtor) d x ∧ DemandOn (title f .surety) p y ∧
      move z (.both d x p y)=some w) ↔ May f z .debtor x ∧ May f z .surety y ∧ w=z := by
  have a := covered h
  have op := ((evaluate_iff ..).mp h).1.opening
  rw [choose h,choose h]
  constructor
  · rintro ⟨d,p,⟨_,_,_,_,q,i⟩,⟨_,_,_,_,r,j⟩,u⟩
    obtain ⟨m,n,v⟩ := (together a ..).mp u
    exact ⟨⟨q ▸ i,m⟩,⟨r ▸ j,n⟩,v⟩
  rintro ⟨⟨i,m⟩,⟨j,n⟩,v⟩
  exact ⟨_,_,(writ_iff op _ _).mpr i,(writ_iff op _ _).mpr j,(together a ..).mpr ⟨m,n,v⟩⟩

theorem noMore {f t es z} (h : evaluate f t es=some z) (s) :
    (¬ ∃ x, May f z s x) ↔ Satisfied f (visible t es) := by
  rw [← exhausted h]
  simp only [choose h,Fits,Parts.total]
  constructor
  · intro a
    apply Classical.byContradiction
    intro pos
    exact a ⟨left z,by omega,Nat.le_refl _,Nat.le_refl _⟩
  rintro e ⟨x,v⟩;omega



theorem occurrence {α : Type} {xs : List (Item α)} (a : Trace.Admissible xs)
    {e : Item α} (m : e ∈ xs) : xs.filter (fun u => u.uid==e.uid)=[e] := by
  have noneOf (ys : List (Item α)) (g : ∀ y∈ys, e.uid≠y.uid) :
      ys.filter (fun u => u.uid==e.uid)=[] := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      have v := Ne.symm (g b (by simp))
      have x := ih (fun y h => g y (by simp [h]))
      simp [v,x]
  induction a with
  | nil => cases m
  | cons b ys _ s ih =>
    rcases List.mem_cons.mp m with eq|u
    · subst b
      simp [noneOf ys (fun y h => (s y h).1)]
    simp [(s e u).1,ih u]

theorem identified {f t es z} (h : evaluate f t es=some z) {e}
    (v : e∈visible t es) {s r m q} (p : e.what=.pay s r m q) :
    (visible t es).filter (fun a => a.uid==e.uid)=[e] ∧
    (receipts (visible t es)).filter (fun a => a.uid==r)=[⟨r,e.deal,e.time,e⟩] ∧
    m.forKey=(title f s).key ∧ m.giver=(title f s).debtor ∧
    m.recipient=(title f s).creditor ∧ m.object=.money f.packet.debt.currency ∧
    0<m.units ∧ m.units=q.capital+q.interest := by
  have ok := ((evaluate_iff ..).mp h).1
  exact ⟨occurrence ok.order v,occurrence ok.refs (receipt_mem v p),paidOn ok v p⟩


theorem nextRow {f t es z} (h : evaluate f t es=some z) (e : Row)
    (seen : e.time.through t=true) (w) :
    evaluate f t (es++[e])=some w ↔
      Admitted f t (visible t (es++[e])) ∧ move z e.what=some w := by
  rw [extend h]
  have a : visible t [e]=[e] := by simp [visible,seen]
  rw [a]
  cases k : move z e.what <;> simp [play,k]

theorem nextAsk {f t es z} (h : evaluate f t es=some z) (e : Row)
    (seen : e.time.through t=true) {s d x} (v : e.what=.ask s d x) (w) :
    evaluate f t (es++[e])=some w ↔
      Admitted f t (visible t (es++[e])) ∧ Fits z x ∧ w=z := by
  rw [nextRow h e seen,v,single (covered h)]

theorem nextBoth {f t es z} (h : evaluate f t es=some z) (e : Row)
    (seen : e.time.through t=true) {d x p y} (v : e.what=.both d x p y) (w) :
    evaluate f t (es++[e])=some w ↔
      Admitted f t (visible t (es++[e])) ∧ Fits z x ∧ Fits z y ∧ w=z := by
  rw [nextRow h e seen,v,together (covered h)]



def spill (b : Balance) (s : Side) (n : Nat) : Balance :=
  match s with
  | .debtor => {b with excessD:=b.excessD+n}
  | .surety => {b with excessP:=b.excessP+n}

theorem afterFull {f t es z} (h : evaluate f t es=some z)
    (done : Satisfied f (visible t es)) (e : Row) (seen : e.time.through t=true)
    {s r m x} (v : e.what=.pay s r m x) (w) :
    evaluate f t (es++[e])=some w ↔
      Admitted f t (visible t (es++[e])) ∧
      w=⟨spill z.capital s x.capital,spill z.interest s x.interest⟩ := by
  have both := (exhausted h).mpr done
  simp only [Parts.total,left] at both
  have nothing (b : Balance) (a : b.debt.face=0) (n : Nat) :
      step b (.cash s n)=some (spill b s n) := by
    obtain ⟨⟨d,p⟩,u,j⟩ := b
    change d=0 at a
    subst d
    cases s <;> simp [step,add,spill]
  rw [nextRow h e seen,v]
  simp only [move,project,nothing z.capital (by omega),nothing z.interest (by omega)]
  simp [eq_comm (a:=w)]


def isClaim : Doc → Bool
  | .pay .. => false
  | _ => true

theorem blocked {f t es z} (h : evaluate f t es=some z)
    (done : Satisfied f (visible t es)) (e : Row) (seen : e.time.through t=true)
    (claim : isClaim e.what=true) : evaluate f t (es++[e])=none := by
  cases ans : evaluate f t (es++[e]) with
  | none => rfl
  | some w =>
    obtain ⟨a,b⟩ := (nextRow h e seen w).mp ans
    have u : e∈visible t (es++[e]) :=
      List.mem_filter.mpr ⟨Joint.append.mpr (Or.inr (by simp)),seen⟩
    have v := (a.rows e u).2.2.2.2
    have reject (s d x) (ok : DemandOn (title f s) d x) (r : Fits z x) : False :=
      (noMore h s).mpr done ⟨x,d,z,ok,(single (covered h) ..).mpr ⟨r,rfl⟩⟩
    cases g : e.what with
    | ask s d x =>
      simp only [Directed,g] at v
      rw [g,single (covered h)] at b
      exact False.elim (reject s d x v b.1)
    | both d x p y =>
      simp only [Directed,g] at v
      rw [g,together (covered h)] at b
      exact False.elim (reject .debtor d x v.1 b.1)
    | pay => simp [g,isClaim] at claim



theorem formerBoundary {c k v e t es s n w}
    (h : ∃ ys, Choice.Path.Marked.byPact c k v e t es=some ys ∧
      Choice.Path.Outcome.mk s n (some w) ∈ ys)
    {a b} (x : a∈Choice.Path.Marked.seen t es)
    (y : b∈Choice.Path.Marked.seen t es) : a.what.part=b.what.part := by
  obtain ⟨_,_,_,_,_,u⟩ := (Choice.Path.Marked.contractTape ..).mp h
  obtain ⟨_,_,_,_,_,_,j,_⟩ := (Choice.Path.Marked.allowed ..).mp u
  exact (j a x).1.trans (j b y).1.symm

end Dogma.Personal.Routes.JointPrincipal
