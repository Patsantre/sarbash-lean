import Dogma.OriginPurpose


set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Origin.Purpose

def statement (a : Action) (q : Option Bond) (x : Change) (ds : List Declaration) (p : Person) : Evidence :=
  match List.filter (concerns a q x p) ds with
  | [] => .unknown
  | [d] => d.directed
  | _ => .conflict

theorem yes (a q x) (ds : List Declaration) (p : Person) :
    statement a q x ds p=.yes ↔ agrees a q x ds p=true := by
  cases h : ds.filter (concerns a q x p) with
  | nil => simp [statement,agrees,h]
  | cons y ys => cases ys <;> simp [statement,agrees,h]

def confirm (a : Action) (q : Option Bond) (x : Change) (ds : List Declaration) : Evidence :=
  let s := (people a).map (statement a q x ds)
  if s.any (· == .conflict) then .conflict
  else if s.any (· == .no) then .no
  else if s.all (· == .yes) then .yes else .unknown

theorem clear (s : List Evidence) :
    (if s.any (· == .conflict) then Evidence.conflict
      else if s.any (· == .no) then .no
      else if s.all (· == .yes) then .yes else .unknown)=.yes ↔
        ∀ e∈s, e=Evidence.yes := by
  constructor
  · split
    · intro h; cases h
    split
    · intro h; cases h
    split
    · rename_i h; simpa [List.all_eq_true] using fun _ : Evidence.yes=Evidence.yes => h
    · intro h; cases h
  intro h
  have k : ¬ s.any (· == .conflict)=true := by
    simp only [List.any_eq_true,beq_iff_eq]
    rintro ⟨e,m,rfl⟩
    cases h _ m
  have j : ¬ s.any (· == .no)=true := by
    simp only [List.any_eq_true,beq_iff_eq]
    rintro ⟨e,m,rfl⟩
    cases h _ m
  simp [k,j,List.all_eq_true]
  exact h

theorem confirmed (a q x ds) :
    confirm a q x ds=.yes ↔ AllDirected a q x ds := by
  unfold confirm
  rw [clear]
  simp [AllDirected,List.mem_map,yes,exactly]

theorem qualification (a q x ds e) :
    lawfully a q x ds=some e ↔ applyAction a q x=some e ∧ confirm a q x ds=.yes := by
  rw [confirmed,effect,action_iff]

open Rescue

structure Published where
  offer : Item Promise
  intent : Evidence
  deriving DecidableEq, Repr

def announcement (d : File) (w : Published) :=
  if d.announced=some w.offer then w.intent else Evidence.unknown

def entitlements (d : File) (w : Published) : Evidence × Option Bond × Option Bond :=
  (announcement d w,if announcement d w = .yes then reward d else none,expenses d)

theorem announced (d w z) :
    (entitlements d w).2.1=some z ↔
      d.announced=some w.offer ∧ w.intent=.yes ∧ reward d=some z := by
  by_cases h : d.announced=some w.offer <;>
    simp [entitlements,announcement,h,Defects.if_result]

theorem independent (d : File) (c : Item Care) (w w' : Published) (j : Bool) :
    (entitlements {d with support:=some {c with what:={c.what with soughtPayment:=j}}} w).2.2 =
    (entitlements {d with support:=some c} w').2.2 := by
  exact will_irrelevant d c j

theorem statute (d w z r) (h : (entitlements d w).2.2=some z) (j : Bool) :
    ∃ c u, d.support=some c ∧ d.back=some u ∧ c.uid=z.source ∧
      c.deal=z.deal ∧ c.what.animal=u.animal ∧
      z.creditor=c.what.keeper ∧ z.debtor=u.toWhom ∧ z.units=c.what.cost ∧
      raw r ⟨u.returned.through d.cutoff,.conduct,.code⟩ j=some z.basis := by
  obtain ⟨c,u,a,b,i,l,k,p,q,m,_,v⟩ := FactSource.careSource d z r h
  refine ⟨c,u,a,b,i,l,k,p,q,m,?_⟩
  simpa [raw,transaction] using v
end Dogma.Origin.Purpose
