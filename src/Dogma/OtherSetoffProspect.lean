import Dogma.OtherSetoffBook
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Delegated.Terms.Prospect



def delivered (b : Book) (k : Moment) : Book :=
  let d := b.claims
  {b with claims:={d with notice:={d.notice with what:={d.notice.what with received:=some k}}}}

def effect (v : Reading) (b : Book) (k : Moment) := operative v b.claims k

structure Plan where
  role : Foreign.Reason
  balance : Bal
  deriving Repr, DecidableEq

def answer (v : Reading) (b : Book) (k : Moment) (p : Plan) : Answer :=
  ⟨p.role,effect v b k,p.balance⟩

def preview (v : Reading) (b : Book) (c : Clock) (s : Size) (k : Moment) :=
  if b.claims.notice.what.received.isNone then
    (report v (delivered b k) c s (effect v b k)).map fun r => Plan.mk r.role r.balance
  else []

def Grounds (v : Reading) (b : Book) (c : Clock) (s : Size) (k : Moment) (p : Plan) :=
  let d := b.claims
  b.claims.notice.what.received=none ∧ Identified d ∧ sameKind d.active d.passive=true ∧
    ∃ t x, d.delegated=some t ∧ Review b t k c s ∧ Power v d k c s t ∧
    Consumed (sheet d).start x d.notice.what.amount ∧ Basis v d k c s t p.role ∧
    p.balance={x with cash:=b.cash}

def Open (v : Reading) (b : Book) (c : Clock) (s : Size) (k : Moment) (p : Plan) :=
  Grounds v b c s k p ∧ b.claims.notice.time.through k=true ∧ Clear v b.claims (effect v b k)

theorem actual (v b c s k p cut) :
    b.claims.notice.what.received=none ∧
      answer v b k p ∈ report v (delivered b k) c s cut ↔
    Open v b c s k p ∧ (effect v b k).through cut=true := by
  rw [reported]
  constructor
  · rintro ⟨n,t,i,x,de,j,r,⟨a,u,w,y,t',h,d,sent,limit,ok,g⟩,z,basis,_,m⟩
    change some k=some i at j
    change some k=some y at h
    cases Option.some.inj j
    cases Option.some.inj h
    cases Option.some.inj (de.symm.trans d)
    exact ⟨⟨⟨n,a,(kind_iff ..).mpr ⟨u,w⟩,t,x,de,r,g,z,basis,m⟩,sent,ok⟩,limit⟩
  · rintro ⟨⟨⟨n,a,tg,t,x,de,r,g,z,basis,m⟩,sent,ok⟩,limit⟩
    obtain ⟨u,w⟩ := (kind_iff ..).mp tg
    exact ⟨n,t,k,x,de,rfl,r,⟨a,u,w,k,t,rfl,de,sent,limit,ok,g⟩,z,basis,rfl,m⟩

theorem stamp (v b c s k cut r)
    (m : r ∈ report v (delivered b k) c s cut) : r.atDate=effect v b k := by
  obtain ⟨_,i,_,_,h,_,_,_,_,j,_⟩ := (reported ..).mp m
  change some k=some i at h
  cases Option.some.inj h
  exact j

theorem preview_iff (v b c s k p) :
    p ∈ preview v b c s k ↔ Open v b c s k p := by
  have self : (effect v b k).through (effect v b k)=true := by simp [Moment.through]
  rw [←and_iff_left self (a:=Open v b c s k p),←actual]
  unfold preview
  cases b.claims.notice.what.received with
  | some _ => simp
  | none =>
    simp only [Option.isNone,List.mem_map,if_true,true_and]
    constructor
    · rintro ⟨⟨a,t,x⟩,m,rfl⟩
      have tm : t=effect v b k := stamp _ _ _ _ _ _ _ m
      cases tm
      exact m
    intro m
    exact ⟨_,m,rfl⟩

theorem realized (v b c s k p cut) :
    p ∈ preview v b c s k ∧ (effect v b k).through cut=true ↔
    b.claims.notice.what.received=none ∧
      answer v b k p ∈ report v (delivered b k) c s cut := by
  rw [preview_iff,actual]

theorem unopened (v b c s k p) (h : p ∈ preview v b c s k) (u base date) :
    report v b u base date=[] := by
  have n := ((preview_iff ..).mp h).1.1
  cases t : b.claims.delegated <;> simp [report,n,t]

theorem prohibited (v b c s k p y)
    (g : y ∈ b.claims.active.bars ∨ y ∈ b.claims.passive.bars) :
    p ∉ preview v b c s k := by
  rw [preview_iff]
  rintro ⟨_,_,_,_,a,d,_⟩
  simp [a,d] at g

def immediate (v : Reading) (b : Book) (c : Clock) (s : Size) :=
  preview {v with early:=.whenReceived} b c s b.claims.notice.time

theorem immediate_iff (v b c s p) :
    p ∈ immediate v b c s ↔ Grounds v b c s b.claims.notice.time p ∧
      Clear v b.claims b.claims.notice.time := by
  rw [immediate,preview_iff]
  change Grounds v b c s b.claims.notice.time p ∧
    b.claims.notice.time.through b.claims.notice.time=true ∧ Clear v b.claims b.claims.notice.time ↔ _
  simp [Moment.through]

end Dogma.Offset.Delegated.Terms.Prospect
