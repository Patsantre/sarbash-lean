import Dogma.DefenceTogether


set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

def make (es : Cash) (r : Item Bond) (b : Bond) (z : Outcome) : Over.Answer :=
  let cash := balance b r.time es
  let q := settle cash.openAmount r.what.units
  ⟨b,cash,q,if 0 < q.credited then some z else none⟩

def read (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut) : List (Cash × Over.Answer) :=
  match Over.inspect c a h x w v r d {p with cash:=[]} with
  | none => []
  | some (b,k) =>
    if matchesBook a h r p b then
      (atClaim r.time (seen p r)).map fun es => (es,make es r b (resolve h d r.time cut k))
    else []

theorem entry (c a h x w v r d p cut es u) :
    (es,u) ∈ read c a h x w v r d p cut ↔
    ∃ b k, Over.inspect c a h x w v r d {p with cash:=[]} = some (b,k) ∧
       Checked a h r p b ∧ CutAt r.time (seen p r) es ∧
       make es r b (resolve h d r.time cut k) = u := by
  unfold read
  cases Over.inspect c a h x w v r d {p with cash:=[]} with
  | none => simp
  | some y =>
    cases y with
    | mk b k =>
      by_cases g : matchesBook a h r p b = true
      · simp [g,List.mem_map,earlier_iff,←matches_iff]
        constructor
        · rintro ⟨_,w,rfl,q⟩; exact ⟨b,k,⟨rfl,rfl⟩,g,w,q⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,_,w,q⟩; exact ⟨es,w,rfl,q⟩
      · simp [g,←matches_iff]

def Answered (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut)
    (es : Cash) (u : Over.Answer) :=
  Over.RegisteredClaim c a h x r d {p with cash:=[]} u.title ∧
  Checked a h r p u.title ∧ CutAt r.time (seen p r) es ∧
  (∃ n, Received u.title r.time es n ∧ Balances u.title.units n u.cash) ∧
  Balances u.cash.openAmount r.what.units u.demand ∧
  ∃ z, Meaning c h w v r d cut z ∧
    (if 0 < u.demand.credited then some z else none) = u.plea

theorem answer_iff (c a h x w v r d p cut es u) :
    (es,u) ∈ read c a h x w v r d p cut ↔ Answered c a h x w v r d p cut es u := by
  rw [entry]
  constructor
  · rintro ⟨b,k,y,ch,t,rfl⟩
    obtain ⟨g,loss⟩ := (Over.inspect_iff ..).mp y
    exact ⟨g,ch,t,(Dogma.balance_iff ..).mp rfl,(Dogma.settle_iff ..).mp rfl,_,
      (resolve_iff loss _).mp rfl,rfl⟩
  rintro ⟨g,ch,a1,q,e,z,m,t⟩
  have i : ∃ k : Bool, k = true ↔ Forfeit c h w v d := by
    by_cases u : Forfeit c h w v d
    · exact ⟨true,iff_of_true rfl u⟩
    · exact ⟨false,iff_of_false Bool.false_ne_true u⟩
  obtain ⟨k,i⟩ := i
  refine ⟨u.title,k,(Over.inspect_iff ..).mpr ⟨g,i⟩,ch,a1,?_⟩
  have r1 := (Dogma.balance_iff ..).mpr q
  have r2 := (Dogma.settle_iff ..).mpr e
  simp only [make,r1,r2,(resolve_iff i z).mpr m,t]

theorem available {c a h x w v r d p cut es u}
    (ok : (es,u) ∈ read c a h x w v r d p cut) (z) :
    u.plea = some z ↔ 0 < u.demand.credited ∧ Meaning c h w v r d cut z := by
  obtain ⟨b,k,m,_,_,rfl⟩ := (entry ..).mp ok
  have loss := ((Over.inspect_iff ..).mp m).2
  simp only [make,←resolve_iff loss z]
  split <;> rename_i cond <;> simp [cond]

theorem silent {c a h x w v r d p cut es u}
    (ok : (es,u) ∈ read c a h x w v r d p cut) (no : Omission.Absent h.raw) :
    u.plea = some .mayRaise ↔
      0 < u.demand.credited ∧ InForce h d r.time ∧ Within h d cut := by
  rw [available ok,Meaning]
  refine ⟨fun ⟨a,b,g,_⟩ => ⟨a,b,g⟩,?_⟩
  rintro ⟨i,j,l⟩
  refine ⟨i,j,l,?_⟩
  rintro ⟨_,e,_⟩
  obtain ⟨_,_,_,_,title,_⟩ := ((answer_iff ..).mp ok).1
  have t := (trigger_iff title.1 w).mpr e
  rw [← Surplus.service,Omission.silent _ no w] at t
  contradiction

end Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
