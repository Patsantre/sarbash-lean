import Dogma.GuaranteeExceptionTests


set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside
def separated (x : File) (b : Business) (y : Extra) :=
  b.history.all (fun e => e.uid != y.paid.uid && e.time != y.paid.time &&
    e.time != x.paid.time && e.time != thenDue x)

def combined (x : File) (b : Business) (y : Extra) (u : Approach) (s : ExceptionScope) := do
  let n ← facts x b
  let w ← report x u
  let c ← together x y u s
  if separated x b y then some (n,w.1,w.2.1,c) else none

theorem combination (x b y u s n f g p q) :
    combined x b y u s=some (n,f,g,p,q) ↔
      facts x b=some n ∧ report x u=some (f,g,p) ∧
      additional x y=true ∧ part (text x) y.paid .sanction x.cut s x.grants=q ∧
      (∀ e ∈ b.history, e.uid≠y.paid.uid ∧ e.time≠y.paid.time ∧
        e.time≠x.paid.time ∧ e.time≠thenDue x) := by
  cases h : facts x b with
  | none => simp [combined,h]
  | some z =>
    cases k : report x u with
    | none => simp [combined,h,k,together]
    | some a =>
      obtain ⟨j,t,l⟩ := a
      cases o : additional x y <;>
        simp [combined,h,k,together,o,separated,and_assoc,and_left_comm,and_comm]

theorem unique {x b y u s n f g p q} (h : combined x b y u s=some (n,f,g,p,q)) :
    Trace.Admissible b.history ∧ x.paid.uid≠y.paid.uid ∧
      (∀ e ∈ b.history, e.uid≠x.request.main.demand ∧ e.uid≠x.paid.uid ∧ e.uid≠y.paid.uid) ∧
      p+q≤x.paid.what.units+y.paid.what.units := by
  obtain ⟨m,r,w,c,a⟩ := (combination ..).mp h
  obtain ⟨e,_,d,_⟩ := (earned ..).mp m
  obtain ⟨i,_,_,v⟩ := overall ((both x y u s p q).mpr ⟨⟨f,g,r⟩,w,c⟩)
  simp only [terms,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at e
  exact ⟨d,i,fun l t => ⟨(e.2 l t).1,(e.2 l t).2,(a l t).1⟩,v⟩

namespace Trial
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
def shared (b : Business) := combined {z with grants:=[pact]} b c .internal .common
def conflict := {sale with history:=[{e with uid:=c.paid.uid}]}
theorem common :
    facts z conflict=some 100 ∧ run [pact] .common=some (100,5) ∧
    shared conflict=none ∧ shared sale=some (100,true,true,100,5) ∧
    shared {sale with history:=[e,advance]}=none ∧
    shared {sale with history:=[{e with time:=⟨8,9⟩},{advance with time:=⟨9,0⟩}]}=
      some (82,true,true,100,5) ∧
    shared {sale with history:=[e,{advance with time:=c.paid.time}]}=none ∧
    shared {sale with history:=[e,{advance with time:=z.paid.time}]}=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Guarantee.Recourse.Inside
