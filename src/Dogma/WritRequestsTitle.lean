import Dogma.WritRequestsDuties
import Dogma.SecondaryPartSame




set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement.Writ.Requests
open Triangle Triangle.Opposition Means.Instant

inductive Share where
  | maximum
  | overlap (units : Nat)
  deriving Repr, DecidableEq

def allocate (s : Share) (p : Payment) (r : Result) : Option Nat :=
  let total := r.booked.principalLeft
  let asked := p.x.demand.what.amount
  match s with
  | .maximum => some (PartCall.allocation p r).most
  | .overlap n =>
    let left := asked-n
    if decide (n≤asked) && Means.path total asked (min (further p) total) 0 left left
    then some (min left p.actual.what.units) else none

def Split (s : Share) (p : Payment) (r : Result) (k : Nat) :=
  let total := r.booked.principalLeft
  let asked := p.x.demand.what.amount
  match s with
  | .maximum => k=(PartCall.allocation p r).most
  | .overlap n => ∃ left,left+n=asked ∧
    Means.Course total asked (min (further p) total) 0 left left ∧ k=min left p.actual.what.units

theorem split_iff (s p r k) : allocate s p r=some k ↔ Split s p r k := by
  cases s with
  | maximum => simp [allocate,Split,eq_comm]
  | overlap n =>
    simp only [allocate,Split,gate,Bool.and_eq_true,decide_eq_true_eq,Means.path_iff,Option.some.injEq]
    constructor
    · rintro ⟨⟨le,g⟩,rfl⟩
      exact ⟨_,Nat.sub_add_cancel le,g,rfl⟩
    · rintro ⟨left,e,g,rfl⟩
      have h : p.x.demand.what.amount-n=left := by omega
      rw [h]
      exact ⟨⟨by omega,g⟩,rfl⟩

theorem allShares (p : Payment) (r : Result) (k : Nat)
    (le : p.x.demand.what.amount≤r.booked.principalLeft) :
    (∃ n,allocate (.overlap n) p r=some k) ↔
      (PartCall.allocation p r).least≤k ∧ k≤(PartCall.allocation p r).most := by
  rw [PartCall.allocation,←PartCall.interval _ _ _ _ _ le]
  simp only [split_iff,Split,PartCall.Allocation]
  constructor
  · rintro ⟨_,l,_,path,eq⟩
    exact ⟨l,path,eq⟩
  · rintro ⟨l,path,eq⟩
    have bound := (Means.same _ _ _ _ _ _ path).2.2.2.2.1
    exact ⟨_,l,Nat.add_sub_of_le bound,path,eq⟩

def origin (s : Share) (x : Start) (w : Clock) (p : Payment) (es : List Answer) : Option Title := do
  if posted p es && Warning.defaultRoute p.x.file.relation.basis==.recourse then
    let r ← admitted x w p es
    let n ← allocate s p r
    if decide (0<n) then some (title p n) else none
  else none

def Entitled (s : Share) (x : Start) (w : Clock) (p : Payment) (es : List Answer) (t : Title) :=
  posted p es=true ∧ Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
  ∃ r,Admitted x w p es r ∧ ∃ n, Split s p r n ∧ 0<n ∧ t=title p n

theorem originates (s x w p es t) : origin s x w p es=some t ↔ Entitled s x w p es t := by
  unfold origin
  rw [gate]
  simp only [Bool.and_eq_true,beq_iff_eq,bind,Option.bind_eq_some,branch,split_iff,gate]
  simp only [decide_eq_true_eq,Option.some.injEq,Entitled,and_assoc]
  simp only [eq_comm (a:=t)]

theorem cap (x w p es r) (ok : Admitted x w p es r) :
    (PartCall.allocation p r).most=(charge p r p.x.file.relation.debt.units).used := by
  have sum := (availableAmount x w p es r ok).2.2.2.1
  simp only [PartCall.allocation,PartCall.span,charge,previously,Triangle.initial]
  omega

theorem maximum (x w p es t) :
    origin .maximum x w p es=some t ↔ effect x w p es=some (.recourse t) := by
  rw [originates,recourse]
  constructor
  · rintro ⟨ok,d,r,a,n,e,pos,rfl⟩
    have k := Eq.trans (show n=(PartCall.allocation p r).most from e) (cap _ _ _ _ _ a)
    rw [k] at pos ⊢
    exact ⟨d,_,(book ..).mpr ⟨ok,Nat.le_refl _,r,a,rfl⟩,pos,rfl⟩
  · rintro ⟨d,f,b,pos,rfl⟩
    obtain ⟨ok,_,r,a,rfl⟩ := (book ..).mp b
    exact ⟨ok,d,r,a,_,(cap _ _ _ _ _ a).symm,pos,rfl⟩

theorem bounds {s x w p es t} (ok : origin s x w p es=some t) :
    t=title p t.amount ∧ 0<t.amount ∧ t.amount≤p.actual.what.units ∧
    t.amount≤p.x.demand.what.amount ∧ t.amount≤p.x.file.relation.bound ∧
    ∃ r,Admitted x w p es r ∧
      PartCall.Allocation r.booked.principalLeft p.x.demand.what.amount (further p)
        p.actual.what.units t.amount ∧
      effect x w p es=some (.recourse (title p (PartCall.allocation p r).most)) := by
  obtain ⟨sent,d,r,a,k,g,pos,rfl⟩ := (originates ..).mp ok
  obtain ⟨_,le,limit,_⟩ := availableAmount _ _ _ _ _ a
  obtain ⟨lo,hi,cash,_⟩ := PartCall.arithmetic _ _ (further p) p.actual.what.units le
  have range : (PartCall.allocation p r).least≤k ∧ k≤(PartCall.allocation p r).most := by
    cases s with
    | maximum =>
      change k=(PartCall.allocation p r).most at g
      rw [g]
      exact ⟨lo,Nat.le_refl _⟩
    | overlap n => exact (allShares p r k le).mp ⟨n,(split_iff ..).mpr g⟩
  have ask := Nat.le_trans range.2 hi
  refine ⟨rfl,pos,Nat.le_trans range.2 cash,ask,Nat.le_trans ask limit,r,a,
    (PartCall.interval _ _ _ _ _ le).mpr range,?_⟩
  exact (maximum ..).mp ((originates ..).mpr
    ⟨sent,d,r,a,_,rfl,Nat.lt_of_lt_of_le pos range.2,rfl⟩)





structure File where
  start : Start
  clock : Clock
  mode : Mode
  horizon : Warning.Horizon
  share : Share
  p : Payment
  es : List Answer
  notices : Notice.File
  objection : Objection
  complete : Evidence

def dated (s : File) (c : Moment) : Payment := {s.p with cut:=c}

def root (s : File) (c : Moment) :=
  origin s.share s.start s.clock (dated s c) s.es

def checkAt (s : File) (c : Moment) :=
  attend s.mode s.horizon (dated s c) s.es s.notices

def Conditions (s : File) (c : Moment) (b : Bool) :=
  Tested s.mode s.horizon (dated s c) s.es s.notices b

theorem fixed {s c d t u} (old : root s c=some t) (new : root s d=some u) : t=u := by
  obtain ⟨_,_,r,a,n,g,_,rfl⟩ := (originates ..).mp old
  obtain ⟨_,_,r',a',n',g',_,rfl⟩ := (originates ..).mp new
  have er : r=r' := Option.some.inj (((branch ..).mpr a).symm.trans ((branch ..).mpr a'))
  subst r'
  have en : n=n' := Option.some.inj (((split_iff ..).mpr g).symm.trans ((split_iff ..).mpr g'))
  subst n'
  rfl

def volume (e : Step) := match e.what with
  | .ask t => t.amount
  | .pay _ d => d.units

def allow (p : Payment) (limit left : Nat) (e : Step) :=
  receipt p limit e && decide (volume e≤left)

def Within (p : Payment) (limit left : Nat) (e : Step) :=
  let a := p.x.file.relation
  match e.what with
  | .ask t => t=title p t.amount ∧ 0<t.amount ∧ t.amount≤limit ∧ t.amount≤left
  | .pay t d => t=title p limit ∧ d.giver=a.debt.debtor ∧ d.recipient=a.additional ∧
      d.forKey=p.actual.uid ∧ d.object=a.debt.object ∧ 0<d.units ∧ d.units≤left

theorem within (p limit left e) : allow p limit left e=true ↔ Within p limit left e := by
  cases h : e.what <;> simp [h,allow,receipt,volume,Within,and_assoc]

theorem enough {p limit left e} (h : Within p limit left e) : cents e≤left := by
  cases q : e.what <;> simp only [Within,cents,q] at h ⊢
  · exact Nat.zero_le _
  · exact h.2.2.2.2.2.2

structure Row where
  event : Step
  before : Nat
  after : Nat
  met : Bool
  mayObject : Option Evidence
  deriving Repr, DecidableEq

structure Account where
  rows : List Row
  left : Nat
  deriving Repr, DecidableEq

def answerFor (s : File) (e : Step) (b : Bool) :=
  match e.what with
  | .ask _ => some (power b s.objection.heldThen)
  | .pay _ _ => none

def prepend (s : File) (e : Step) (k : Nat) (b : Bool) (rest : Account) : Account :=
  ⟨⟨e,k,k-cents e,b,answerFor s e b⟩::rest.rows,rest.left⟩



def walk (s : File) (limit : Nat) : Nat → List Step → Option Account
  | k,[] => some ⟨[],k⟩
  | k,e::es =>
    if allow s.p limit k e then do
      let b ← checkAt s e.time
      (walk s limit (k-cents e) es).map (prepend s e k b)
    else none

inductive Journal (s : File) (limit : Nat) : Nat → List Step → Account → Prop where
  | nil (k) : Journal s limit k [] ⟨[],k⟩
  | add {k e es n b out} (legal : Within s.p limit k e)
      (seen : Conditions s e.time b) (amount : cents e+n=k)
      (tail : Journal s limit n es out) :
      Journal s limit k (e::es) ⟨⟨e,k,n,b,answerFor s e b⟩::out.rows,out.left⟩

theorem accounted (s limit k xs out) :
    walk s limit k xs=some out ↔ Journal s limit k xs out := by
  induction xs generalizing k out with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil _
    · intro h
      cases h
      rfl
  | cons e es ih =>
    rw [walk,gate,within]
    simp only [bind,Option.bind_eq_some,Option.map_eq_some',ih,checkAt,tested]
    constructor
    · rintro ⟨leg,b,seen,r,tail,rfl⟩
      exact .add leg seen (Nat.add_sub_of_le (enough leg)) tail
    · intro h
      cases h with
      | @add _ _ _ n b r leg seen amt tail =>
        have eq : k-cents e=n := by omega
        rw [eq]
        exact ⟨leg,b,seen,r,tail,by simp [prepend,eq]⟩

theorem conserved {s limit k xs out} (h : Journal s limit k xs out) :
    repaid xs+out.left=k ∧ out.rows.map Row.event=xs := by
  induction h with
  | nil => simp [repaid]
  | add _ _ amount _ ih =>
    simp only [repaid,List.map_cons,ih.2]
    exact ⟨by omega,True.intro⟩

def combine (first last : Account) : Account := ⟨first.rows++last.rows,last.left⟩

theorem continueAt (s limit k xs ys) :
    walk s limit k (xs++ys) =
      (walk s limit k xs).bind (fun a => (walk s limit a.left ys).map (combine a)) := by
  induction xs generalizing k with
  | nil => cases z : walk s limit k ys <;> simp [walk,Option.bind,z,combine]
  | cons e es ih =>
    rw [List.cons_append,walk,walk,ih]
    cases allow s.p limit k e <;> cases checkAt s e.time <;>
      cases walk s limit (k-cents e) es <;> simp [Option.bind,prepend,combine,Function.comp_def]
    rfl

end Dogma.Secondary.Correspondence.Settlement.Writ.Requests
