import Dogma.ImpedimentTrials
set_option autoImplicit false
namespace Dogma.Impediment


def options (b : Bond) (p : Bool) (xs : List Route) (permanent : Bool) : Scenario :=
  ⟨xs.any (fun x => fits b p x && x.who==b.debtor),
   xs.any (fun x => fits b p x && x.who != b.debtor),permanent⟩

theorem someWay (b p xs k) :
    ((options b p xs k).self || (options b p xs k).carrier)=true ↔
      ∃ x ∈ xs, Meets b p x := by
  simp only [options,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,means,
    beq_iff_eq,bne_iff_ne]
  constructor
  · rintro (⟨x,h,g,_⟩|⟨x,h,g,_⟩) <;> exact ⟨x,h,g⟩
  · rintro ⟨x,h,g⟩
    by_cases e : x.who=b.debtor
    · exact Or.inl ⟨x,h,g,e⟩
    · exact Or.inr ⟨x,h,g,e⟩

theorem closed (b p xs k) :
    blocked (options b p xs k)=true ↔ (¬∃ x ∈ xs, Meets b p x) ∧ k=true := by
  rw [obstacle,←someWay b p xs k]
  simp [Bool.or_eq_true,not_or,and_assoc]
  exact fun _ _ => rfl




structure Survey where
  duty : Bond
  date : Moment
  personal : Bool
  routes : List Route
  complete : Bool
  permanent : Bool
  deriving Repr, DecidableEq

def Survey.loss (s : Survey) : Loss :=
  ⟨s.duty,s.date,true,options s.duty s.personal s.routes s.permanent⟩

def Survey.ready (s : Survey) (a : Origin) (t : Moment) :=
  s.duty==a.b && a.formed.earlier s.date && s.date.through t &&
  a.formed.through t && !blocked a.initial && decide (0<a.b.units) && a.b.conduct==.doAct

def Survey.way (s : Survey) := existsWay s.duty s.personal s.routes s.complete

def Survey.possibleWithoutBan (s : Survey) :=
  s.routes.any fun x => fits s.duty s.personal {x with legal:=true}

def byRoutes (r : Reading) (a : Origin) (s : Survey) (t : Moment) (x : Risk) :=
  if s.ready a t && ((s.complete && !s.possibleWithoutBan) || !s.permanent || s.way==.yes) then
    decideAt r a s.loss t x
  else none

theorem hardEnough (r a s t x) (ok : Survey.ready s a t=true)
    (available : s.way=.yes) : byRoutes r a s t x=some .ordinary := by
  simp only [byRoutes,ok,available,beq_self_eq_true,Bool.or_true,Bool.and_true,if_true]
  simp [Survey.ready,and_assoc] at ok
  apply (remains ..).mpr
  refine ⟨⟨ok.2.2.2.1,ok.2.2.2.2.1⟩,?_⟩
  intro h
  have k := ((obstacle ..).mpr h.2.2.2.2)
  exact ((closed ..).mp k).1 ((proven ..).mp available)

theorem costly (r a s t x) (ok : Survey.ready s a t=true)
    (p : Route) (q : Meets s.duty s.personal p) (n : Nat) :
    byRoutes r a {s with routes:={p with cost:=n}::s.routes} t x=some .ordinary :=
  hardEnough _ _ _ _ _ ok (detour _ _ _ _ _ _ q)

theorem ifEnded (r a s t x) (ok : byRoutes r a s t x=some .ended) :
    s.duty=a.b ∧ s.complete=true ∧ s.way=.no ∧ s.possibleWithoutBan=false ∧ s.permanent=true ∧
    a.formed.earlier s.date=true ∧ s.date.through t=true := by
  unfold byRoutes at ok
  split at ok
  · rename_i h
    obtain ⟨_,⟨b,_,g,k,y⟩,_⟩ := (ended ..).mp ok
    obtain ⟨z,p⟩ := (closed ..).mp ((obstacle ..).mpr y)
    have no : s.way≠.yes := fun j => z ((proven ..).mp j)
    have ⟨e,f⟩ : s.complete=true ∧ s.possibleWithoutBan=false := by
      simpa [p,no] using ((Bool.and_eq_true ..).mp h).2
    exact ⟨b,e,(excluded ..).mpr ⟨e,z⟩,f,p,g,k⟩
  · contradiction

namespace Trials
def roads : Survey := ⟨picture,lost.when,false,[short,way],false,true⟩
def fromRecord (s : Survey) := byRoutes .oldEnds sale s t nobody

theorem costlyPath :
    fromRecord roads=some .ordinary ∧
    fromRecord {roads with routes:=[{way with cost:=99999999}]}=some .ordinary ∧
    fromRecord {roads with personal:=true}=none ∧
    fromRecord {roads with personal:=true,complete:=true}=some .ended ∧
    fromRecord {roads with personal:=true,permanent:=false}=some .ordinary ∧
    fromRecord {roads with routes:=[short]}=none ∧
    fromRecord {roads with duty:={picture with source:=2}}=none ∧
    fromRecord {roads with date:=⟨20,1⟩}=none := by
  repeat' first | apply And.intro | rfl
end Trials



structure Cover where
  original : Bond
  surety : Personal.End.Bond

def matchesDebt (a : Origin) (e : Loss) (z : Cover) :=
  let b := z.surety
  z.original==a.b && b.debt==a.b.key && b.lender==a.b.creditor &&
  b.warranty != b.debt && b.guarantor != a.b.debtor && b.guarantor != b.lender &&
  a.b.creditor != a.b.debtor && b.opens.through e.when && e.when.through b.closes

def support (r : Reading) (a : Origin) (e : Loss) (t : Moment) (x : Risk)
    (v : Personal.End.Reading) (z : Cover) (ds : List Personal.End.Demand)
    (unpaid : Nat → Bool) (i : Nat) :=
  if matchesDebt a e z && !x.debtor && !x.creditor &&
     decide (i<z.surety.cap ∧ i<a.b.units) && unpaid i && decide (decideAt r a e t x=some .ended)
  then some (Personal.End.keeps v z.surety e.when ds unpaid .impossible i) else none

theorem specificCause (r a e t x v z ds unpaid i) :
    support r a e t x v z ds unpaid i=some false ↔
      z.original=a.b ∧ z.surety.debt=a.b.key ∧ z.surety.lender=a.b.creditor ∧
      z.surety.warranty≠z.surety.debt ∧ z.surety.guarantor≠a.b.debtor ∧
      z.surety.guarantor≠z.surety.lender ∧ a.b.creditor≠a.b.debtor ∧
      z.surety.opens.through e.when=true ∧ e.when.through z.surety.closes=true ∧
      x.debtor=false ∧ x.creditor=false ∧ i<z.surety.cap ∧ i<a.b.units ∧ unpaid i=true ∧
      Main a t ∧ Later a e t := by
  have k : Personal.End.keeps v z.surety e.when ds unpaid .impossible i=false :=
    Personal.End.terminated _ _ _ _ _ _ (by decide) (by decide) _
  simp [support,matchesDebt,k,ended,and_assoc]
  exact fun _ _ _ _ _ _ _ _ _ hd hc _ _ _ _ _ _ => ⟨hd,hc⟩


namespace Delay
open Redress.Delay Redress.Delay.Trials
open Redress.Fault.Trials (day)

def rolled : Origin := ⟨sale,⟨0,0⟩,⟨true,false,true⟩⟩
def lossAt (n : Nat) : Loss := ⟨sale,day n,true,⟨false,false,true⟩⟩
def answers (c : Calendar) (u : Onset) (excused : Bool) (n : Nat) :=
  fromDelay (lossAt n) 0 true u c (fault 2 excused) (day 8)
def fateOf (c : Calendar) (u : Onset) (excused : Bool) (n : Nat) :=
  decideAt .tieRemains rolled (lossAt n) (day 8) ⟨answers c u excused n,false,false⟩

theorem calendar :
    fateOf base .late false 4=some .noPerformance ∧
    fateOf base .late false 2=some .ended ∧
    fateOf blink .late false 4=some .ended ∧
    fateOf base .late true 4=some .noPerformance ∧
    fateOf base .liable true 4=some .ended ∧
    fateOf base .liable false 4=some .noPerformance := by
  repeat' first | apply And.intro | rfl
end Delay
end Dogma.Impediment
