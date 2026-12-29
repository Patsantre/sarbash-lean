import Dogma.DeedWitness
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Bargains.Deed
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime




inductive Path where
  | book
  | price (v : Clause)

def extract (b : Sale) (cut seen : Stamp) : Path → Option Extract
  | .book => match b.atTime cut seen with
    | .ok s => some s
    | .error _ => none
  | .price v => (calculate b cut seen v).map (·.sheet)

def Recorded (b : Sale) (cut seen : Stamp) (s : Extract) : Path → Prop
  | .book => b.atTime cut seen=.ok s
  | .price v => ∃ r, PriceTime.Explains b cut seen v r ∧ r.sheet=s

theorem extract_iff (b cut seen path s) : extract b cut seen path=some s ↔
    Recorded b cut seen s path := by
  cases path
  · cases j : b.atTime cut seen <;> simp [extract,Recorded,j]
  simp only [extract,Recorded,←calculate_iff]
  cases calculate b cut seen _ <;> simp

inductive Function where
  | confirms
  | condition
  deriving DecidableEq, Repr

structure Query where
  id : Key
  doc : Key
  cut : Stamp
  seen : Stamp
  view : Separate.RuleAtSigning
  path : Path

abbrev Row := Position Key Person Object



def row (s : Extract) (id : Key) : Option Row :=
  match s.positions.filter (fun p => p.right==id) with
  | [p] => some p
  | _ => none

theorem row_iff (s id p) : row s id=some p ↔
    s.positions.filter (fun y => y.right==id)=[p] := by
  unfold row; split <;> simp_all

def permitted (b : Sale) (q : Query) (p : Row) : Function → Bool
  | .confirms => p.instrument==some .contract || p.instrument==some .paidPrice
  | .condition => b.contract.closing==.separateAct q.doc && p.instrument==some .bilateralAct

def Fits (b : Sale) (q : Query) (p : Row) : Function → Prop
  | .confirms => p.instrument=some .contract ∨ p.instrument=some .paidPrice
  | .condition => b.contract.closing=.separateAct q.doc ∧ p.instrument=some .bilateralAct

theorem permits (b q p y) : permitted b q p y=true ↔ Fits b q p y := by
  cases y <;> simp [permitted,Fits]

def boundary (signed moved : Stamp) : Function → Stamp
  | .confirms => moved
  | .condition => signed

def floor (q : Query) (time : Stamp) : Option Stamp :=
  match q.view with
  | .each => some time
  | .last => none

def date (b : Sale) (q : Query) (time : Stamp) : Option Stamp :=
  (b.contract.mutual b.facts.declarations q.doc (.convey q.id) q.cut (floor q time)).filter
    fun d => !d.before time

theorem date_iff (b q time d) : date b q time=some d ↔
    Joint b.contract b.facts.declarations q.doc q.id q.cut (floor q time) d ∧ UpTo time d := by
  rw [date,←mutual_iff]
  cases h : b.contract.mutual b.facts.declarations q.doc (.convey q.id) q.cut (floor q time) with
  | none => simp [Option.filter]
  | some t =>
    by_cases e : t=d
    · subst t; simp [Option.filter,UpTo]
    cases k : t.before time <;> simp [Option.filter,k,e]

def Timing (moved d : Stamp) : Function → Prop
  | .condition => UpTo d moved
  | .confirms => UpTo moved d

def timed (moved d : Stamp) : Function → Bool
  | .condition => !moved.before d
  | .confirms => !d.before moved

theorem timely (moved d y) : timed moved d y=true ↔ Timing moved d y := by
  cases y <;> simp [timed,Timing,UpTo]

def normal (b : Sale) (q : Query) :=
  b.contract.assignor != b.contract.assignee && q.doc != b.contract.document &&
    b.contract.statute.isNone && b.facts.judgments.isEmpty && !q.seen.before q.cut

def Normal (b : Sale) (q : Query) :=
  b.contract.assignor≠b.contract.assignee ∧ q.doc≠b.contract.document ∧
  b.contract.statute=none ∧ b.facts.judgments=[] ∧ UpTo q.cut q.seen

theorem normal_iff (b q) : normal b q=true ↔ Normal b q := by
  cases h : b.contract.statute <;> cases j : b.facts.judgments <;>
    simp [normal,Normal,h,j,List.isEmpty,UpTo,and_assoc]

structure Finding where
  sheet : Extract
  pos : Row
  signed : Stamp
  which : Future.Kind
  moved : Stamp
  deed : Stamp

def decode (b : Sale) (q : Query) (y : Function) (s : Extract) : Option Finding := do
  let .binding a := s.ground | none
  let p ← row s q.id
  let .identified i t := p.stage | none
  let d ← date b q (boundary a t y)
  if normal b q && p.finding==some .passed && permitted b q p y &&
    !t.before a && !q.cut.before t && timed t d y then
    return ⟨s,p,a,i,t,d⟩
  else none

def evaluate (b : Sale) (q : Query) (y : Function) :=
  (extract b q.cut q.seen q.path).bind (decode b q y)

def Certified (b : Sale) (q : Query) (y : Function) (z : Finding) :=
  Recorded b q.cut q.seen z.sheet q.path ∧ Normal b q ∧
  z.sheet.ground=.binding z.signed ∧
  z.sheet.positions.filter (fun p => p.right==q.id)=[z.pos] ∧
  z.pos.stage=.identified z.which z.moved ∧ z.pos.finding=some .passed ∧
  Fits b q z.pos y ∧ UpTo z.signed z.moved ∧ UpTo z.moved q.cut ∧
  Joint b.contract b.facts.declarations q.doc q.id q.cut
    (floor q (boundary z.signed z.moved y)) z.deed ∧
  UpTo (boundary z.signed z.moved y) z.deed ∧ Timing z.moved z.deed y

theorem evaluate_iff (b q y z) : evaluate b q y=some z ↔ Certified b q y z := by
  simp only [Certified,←extract_iff,←row_iff,←normal_iff,←permits,←timely]
  have test (p u : Stamp) : (!u.before p)=true ↔ UpTo p u := by simp [UpTo]
  constructor
  · intro h
    obtain ⟨s,m,r⟩ := Option.bind_eq_some.mp h
    unfold decode at r
    split at r
    · rename_i a g
      obtain ⟨p,j,w⟩ := Option.bind_eq_some.mp r
      split at w
      · rename_i i t k
        obtain ⟨d,e,r⟩ := Option.bind_eq_some.mp w
        split at r
        · rename_i f
          cases Option.some.inj r
          simp only [Bool.and_eq_true,test] at f
          obtain ⟨⟨⟨⟨⟨n,v⟩,l⟩,aa⟩,tt⟩,u⟩ := f
          obtain ⟨pair,gg⟩ := (date_iff ..).mp e
          exact ⟨m,n,g,j,k,eq_of_beq v,l,aa,tt,pair,gg,u⟩
        contradiction
      contradiction
    contradiction
  · cases z with
    | mk s p a i t d =>
      rintro ⟨m,n,g,j,k,v,l,aa,tt,pair,gg,u⟩
      simp only at m g j k v l aa tt pair gg u
      have dx := (date_iff b q (boundary a t y) d).mpr ⟨pair,gg⟩
      simp [evaluate,m,decode,g,j,k,dx,n,v,l,u]
      exact ⟨aa,tt⟩

end Dogma.Cession.Bargains.Deed
