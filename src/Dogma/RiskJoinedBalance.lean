import Dogma.RiskJoinedMarks


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
open Sale.Document (Ledger account)

def add (x y : Ledger) : Ledger :=
  ⟨x.granted+y.granted,x.used+y.used,x.remains+y.remains,x.surplus+y.surplus⟩

def total : List Row → Ledger
  | [] => ⟨0,0,0,0⟩
  | r::rs => add (statement r) (total rs)

def list (rs : List Row) := rs.map (fun r => (key r,statement r))

def answer (b : Book) :=
  if verify b then some (list b.rows,total b.rows) else none

theorem answer_iff (b rs v) :
    answer b = some (rs,v) ↔ Sound b ∧ list b.rows = rs ∧ total b.rows = v := by
  simp only [answer,Defects.if_result,verify_iff,Option.some.injEq,Prod.mk.injEq,and_assoc]

theorem perCase {b rs v} (h : answer b = some (rs,v)) (i a) :
    (i,a) ∈ rs ↔ ∃ r ∈ b.rows, key r = i ∧ statement r = a ∧
      bill r.caseFile r.extra (some b.decision) Survival.standard =
        some (paid r.caseFile,.yes,[(.valid,some a)]) := by
  obtain ⟨s,rfl,_⟩ := (answer_iff _ _ _).mp h
  simp only [list,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,p,k,rfl⟩
    exact ⟨r,p,k,rfl,single (s.2.2.1 r p)⟩
  · rintro ⟨r,p,k,a,_⟩
    exact ⟨r,p,k,a⟩

def wired (rs : List Row) := rs.bind (fun r => r.caseFile.payments)
def charged : List Row → Nat
  | [] => 0
  | r::rs => (gross r).getD 0 + charged rs

theorem plus (xs ys) :
    Recovery.sum (xs ++ ys) = Recovery.sum xs + Recovery.sum ys := by
  induction xs with
  | nil => simp [Recovery.sum]
  | cons x xs ih =>
                    change x.what.units + Recovery.sum (xs ++ ys) = (x.what.units + Recovery.sum xs) + _
                    rw [ih,Nat.add_assoc]

theorem ledger {b : Book} {rs} (h : ∀ r ∈ rs, Checked b r) :
    (total rs).granted = charged rs ∧
    (total rs).used + (total rs).remains = (total rs).granted ∧
    (total rs).used + (total rs).surplus = Recovery.sum (wired rs) := by
  induction rs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    have c := cash (h r (List.mem_cons_self ..))
    obtain ⟨u,v,w⟩ := ih (fun x p => h x (List.mem_cons_of_mem _ p))
    have split : wired (r::rs) = r.caseFile.payments ++ wired rs := rfl
    rw [split,plus,← c]
    simp only [total,add,statement,account,charged]
    omega

theorem balance {b rs v} (h : answer b = some (rs,v)) :
    v.granted = charged b.rows ∧ v.used + v.remains = v.granted ∧
    v.used + v.surplus = Recovery.sum (wired b.rows) := by
  obtain ⟨s,_,rfl⟩ := (answer_iff _ _ _).mp h
  exact ledger s.2.2.1

theorem oneSuit {b r} (h : Checked b r) {x} (m : x ∈ expenses r) :
    x.event = key r := by
  have p := (inspected _ _).mp h.2.2.2.2.2.2.2.1
  have aux (f : File) (a : admissible f = true) : f.facts.loss.event = f.facts.incident.key := by
    simp only [admissible,Bool.and_eq_true] at a
    exact ((related _ _ _ _).mp a.1.2).1
  rw [← h.2.2.2.1]
  rcases List.mem_cons.mp m with rfl | e
  · exact aux _ p.1
  · exact aux _ (p.2.2.2.1 x e)

theorem cannotShift {b rs v r t} (h : answer b = some (rs,v)) (p : r ∈ b.rows)
    (q : t ∈ b.rows) (k : key r ≠ key t) {x y : Loss} (u : x ∈ expenses r) (w : y ∈ expenses t) :
    x.unit ≠ y.unit := by
  intro d
  have s := ((answer_iff _ _ _).mp h).1
  have z := noExpenseTwice s p q u w d
  subst y
  exact k ((oneSuit (s.2.2.1 _ p) u).symm.trans (oneSuit (s.2.2.1 _ q) w))

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
