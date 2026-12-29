import Dogma.InsolventEvidence


set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Source
abbrev Transfer := Item Delivery

structure Proof where
  registry : Key
  item : Transfer
  known : Moment
  estate : Evidence
  deriving Repr, DecidableEq

def related (d : Case) (s : Moment) (y : Transfer) (w : Proof) :=
  w.registry==d.registry && w.item.uid==y.uid && w.known.through s

def origin (d : Case) (s : Moment) (y : Transfer) (xs : List Proof) (v : Evidence) :=
  let found := xs.filter (related d s y)
  !found.isEmpty && found.all fun w =>
    w.item==y && y.time.through w.known && w.estate==v

theorem allProofs (d s y xs v) : origin d s y xs v=true ↔
    (∃ w∈xs,related d s y w=true) ∧
    ∀ w∈xs,related d s y w=true → w.item=y ∧ y.time.through w.known=true ∧ w.estate=v := by
  have seen (z : List Proof) : (!z.isEmpty)=true ↔ ∃ w,w∈z := by
    cases z with
    | nil => simp [List.isEmpty]
    | cons a r => exact ⟨fun _ => ⟨a,.head _⟩,fun _ => rfl⟩
  simp [origin,seen,List.mem_filter,List.all_eq_true,and_assoc]

theorem exclusive {d s y xs u v} (a : origin d s y xs u=true) (b : origin d s y xs v=true) :
    u=v := by
  obtain ⟨⟨w,m,k⟩,f⟩ := (allProofs ..).mp a
  exact (f _ m k).2.2.symm.trans (((allProofs ..).mp b).2 _ m k).2.2

def amounts (d : Case) (s : Moment) (xs : List Proof) (ys : List Transfer) :=
  if ys.all (fun y => origin d s y xs .yes || origin d s y xs .no) then
    some (units (ys.filter (fun y => origin d s y xs .yes)))
  else none

theorem attributed (d s xs ys n) : amounts d s xs ys=some n ↔
    (∀ y∈ys,origin d s y xs .yes=true ∨ origin d s y xs .no=true) ∧
    units (ys.filter (fun y => origin d s y xs .yes))=n := by
  simp [amounts,List.all_eq_true]

def before (d : Case) (y : Transfer) := y.time.earlier d.openAt
def rows (d : Case) (c : Moment) := stream d.origin c d.openFor d.origin.steps
def early (d : Case) (c : Moment) := (rows d c).filter (before d)
def later (d : Case) (c : Moment) := (rows d c).filter (fun y => !before d y)
def apart (d : Case) (c : Moment) := (rows d c).all (fun y => y.time != d.openAt)

structure Statement where
  loss : Loss
  beforeOpening : Nat
  during : Nat
  fromEstate : Option Nat
  deriving Repr, DecidableEq

def separate (d : Case) (c s : Moment) (xs : List Proof) :=
  if apart d c then
    (finish d c s).map fun r => Statement.mk r (units (early d c)) (units (later d c))
      (amounts d s xs (later d c))
  else none

theorem splitSum (f : Transfer → Bool) (ys : List Transfer) :
    units (ys.filter f)+units (ys.filter (fun y => !f y))=units ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases e : f y <;> simp only [List.filter,e,Bool.not_false,Bool.not_true,units] <;> omega

theorem partition {d c s xs z} (h : separate d c s xs=some z) :
    finish d c s=some z.loss ∧ z.beforeOpening+z.during=z.loss.returned ∧
    z.fromEstate=amounts d s xs (later d c) ∧
    (∀ n,z.fromEstate=some n → n≤z.during) ∧
    ∀ y∈later d c, d.openAt.earlier y.time=true ∧ y.time.earlier d.endRecord.when=true := by
  unfold separate at h
  split at h
  · rename_i g
    obtain ⟨a,w,rfl⟩ := Option.map_eq_some.mp h
    have t := loss w
    refine ⟨w,?_,rfl,?_,?_⟩
    · rw [t.2.2.1]
      exact (splitSum (before d) (rows d c)).trans (exactSum ..)
    · intro n m
      rw [←((attributed ..).mp m).2]
      exact Nat.le.intro (splitSum _ _)
    · intro y m
      obtain ⟨i,j⟩ := List.mem_filter.mp m
      have ne := (bne_iff_ne ..).mp ((List.all_eq_true ..).mp g y i)
      have after := ((Moment.total y.time d.openAt).resolve_left (by simpa using j)).resolve_left ne
      obtain ⟨e,b,u,rfl⟩ := (originOf ..).mp i
      exact ⟨after,t.2.2.2.2 e b u⟩
  contradiction
end Dogma.Plural.ShareBack.Fraction.Insolvent.Source
