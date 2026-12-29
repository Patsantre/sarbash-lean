import Dogma.JoinedPayWindup
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset
structure Conclusion where
  holder : Person
  firstPart : Tape
  setoff : Reduction
  secondPart : Tape
  written : Nat
  ended : Nat
  preserved : Nat
  deriving Repr, DecidableEq

def result (b : File) (p : Plan) : Conclusion :=
  let f := b.original
  let l := applyAll f (first f) (early b)
  let u := settle f p l.balance
  let r := applyAll f u.rest (late b)
  ⟨f.sale.buyer,l,u,r,r.balance.openDebt,u.reciprocal,keep f p r.balance⟩

def Valid (b : File) (p : Plan) (y : Conclusion) :=
  let f := b.original
  y.holder=f.sale.buyer ∧
  Accounts f (first f) (early b) y.firstPart ∧
  Setoff f p y.firstPart.balance y.setoff ∧
  Accounts f y.setoff.rest (late b) y.secondPart ∧
  y.written=y.secondPart.balance.openDebt ∧ y.ended=y.setoff.reciprocal ∧
  Extent f.InTime y.secondPart.balance.secured f.court.amount f.court.amount y.preserved

theorem initial (b : File) (h : Regular b) : (first b.original).Safe :=
  h.1.2.1.2.2.2.1

theorem result_iff (b : File) (h : Regular b) (p : Plan) (y : Conclusion) :
    result b p=y ↔ Valid b p y := by
  let f := b.original
  let l := applyAll f (first f) (early b)
  let u := settle f p l.balance
  let r := applyAll f u.rest (late b)
  have w := initial b h
  have lw : l.balance.Safe := (total f _ w (early b)).2.2.2.2
  have uw : u.rest.Safe := (safe f h.1 p _ lw).2.2.2.2.2
  constructor
  · rintro rfl
    exact ⟨rfl,(tape_iff f h.1 _ w _ _).mp rfl,(setoff_iff f h.1 p _ lw _).mp rfl,
      (tape_iff f h.1 _ uw _ _).mp rfl,rfl,rfl,(keep_iff f p r.balance _).mp rfl⟩
  · rcases y with ⟨k,i,j,o,a,d,m⟩
    rintro ⟨e,t,v,z,ac,dc,q⟩
    change k=f.sale.buyer at e
    change a=o.balance.openDebt at ac
    change d=j.reciprocal at dc
    subst k; subst a; subst d
    have ti : l=i := (tape_iff f h.1 _ w _ _).mpr t
    subst i
    have sj : u=j := (setoff_iff f h.1 p _ lw _).mpr v
    subst j
    have to : r=o := (tape_iff f h.1 _ uw _ _).mpr z
    subst o
    have qm := (keep_iff f p r.balance m).mpr q
    subst m
    rfl

def rows (b : File) : List (Plan × Conclusion) :=
  if b.original.gate=.ready ∧ inside b=true then
    b.original.plans.map fun p => (p,result b p)
  else []

structure Report where
  file : File
  stage : Events.Gate
  datesAndPayer : Bool
  answers : List (Plan × Conclusion)

def run (b : File) : Report := ⟨b,b.original.gate,inside b,rows b⟩

theorem run_iff (b : File) (p : Plan) (y : Conclusion) :
    (p,y) ∈ (run b).answers ↔
    Regular b ∧ b.original.other.noBar.allows p.noBar=true ∧ Valid b p y := by
  change (p,y) ∈ rows b ↔ _
  unfold rows
  split
  · rename_i g
    have h := (ready b).mp g
    simp only [List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨q,l,rfl,z⟩
      exact ⟨h,(b.original.listed q).mp l,(result_iff b h q y).mp z⟩
    · rintro ⟨_,l,v⟩
      exact ⟨p,(b.original.listed p).mpr l,rfl,(result_iff b h p y).mpr v⟩
  · rename_i bad
    exact iff_of_false (List.not_mem_nil _) fun h => bad ((ready b).mpr h.1)

end Dogma.Joined.Payments
