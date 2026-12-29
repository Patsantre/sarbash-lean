import Dogma.PaperCureLoss




set_option autoImplicit false
namespace Dogma.Personal.PaperCure
open LaterPapers

structure Motion where
  loss : Key
  basis : Key
  receipt : Key
  fromParty : Person
  against : Person
  units : Nat
  deriving Repr, DecidableEq


structure Ruling where
  motion : Key
  units : Nat
  deriving Repr, DecidableEq

structure Docket where
  loss : Key
  expense : Episode
  origin : Period
  request : Option (Item Motion)
  decision : Option (Item Ruling)
  deriving Repr, DecidableEq

def Matches (x : Input) (d : Docket) (q : Item Motion) :=
  q.deal = x.b.payment.primary.b.deal ∧ q.what.loss = d.loss ∧
  q.what.basis = d.expense.basis ∧ q.what.receipt = x.b.payment.paid.delivery.uid ∧
  q.what.fromParty = d.expense.claimant ∧ q.what.against = d.expense.against ∧
  d.expense.atTime.through q.time = true ∧ q.time.through x.b.cut = true ∧
  0 < q.what.units

instance (x d q) : Decidable (Matches x d q) := by unfold Matches; infer_instance


def filed (x : Input) (d : Docket) : Option (Option Nat) :=
  if address x d.expense then
    match d.request with
    | none => some none
    | some q => if Matches x d q then some (some q.what.units) else none
  else none

def Petition (x : Input) (d : Docket) (a : Option Nat) :=
  Addressed x d.expense ∧
  ((d.request = none ∧ a = none) ∨
    ∃ q, d.request = some q ∧ Matches x d q ∧ a = some q.what.units)

theorem filed_iff (x d a) : filed x d = some a ↔ Petition x d a := by
  cases r : d.request <;> simp [filed,Petition,r,← address_iff]
  · exact fun _ => eq_comm
  · split <;> rename_i h <;> simp [h]
    exact fun _ => eq_comm



def room (x : Input) (d : Docket) (k : Reading) : Option Nat :=
  (examine x d.expense d.origin k).bind fun f =>
    if (fixedPart f.ground).isNone then
      (filed x d).map fun a => min f.sum (a.getD 0)
    else none

def Ceiling (x : Input) (d : Docket) (k : Reading) (n : Nat) :=
  ∃ f a, Admissible x d.expense d.origin k f ∧ Damages f.ground ∧
    Petition x d a ∧ n = min f.sum (a.getD 0)

theorem lossPart (g : LaterPapers.Ground) : (fixedPart g).isNone = true ↔ Damages g := by
  cases g <;> simp [fixedPart,Damages]

theorem room_iff (x d k n) : room x d k = some n ↔ Ceiling x d k n := by
  unfold room Ceiling
  rw [Option.bind_eq_some]
  simp only [← examine_iff,← filed_iff,← lossPart]
  constructor
  · rintro ⟨f,h,w⟩
    split at w
    · rename_i loss
      obtain ⟨a,p,rfl⟩ := Option.map_eq_some.mp w
      exact ⟨f,a,h,loss,p,rfl⟩
    · cases w
  · rintro ⟨f,a,h,l,p,rfl⟩
    exact ⟨f,h,by rw [if_pos l,p]; rfl⟩



def canGrant (x : Input) (d : Docket) (k : Reading) (n : Nat) :=
  (fun cap => decide (0 < n ∧ n ≤ cap)) <$> room x d k

theorem canGrant_iff (x d k n) :
    canGrant x d k n = some true ↔
      ∃ f q, Admissible x d.expense d.origin k f ∧ Damages f.ground ∧
        d.request = some q ∧ Matches x d q ∧ 0 < n ∧ n ≤ f.sum ∧ n ≤ q.what.units := by
  rw [canGrant,Option.map_eq_some]
  simp only [room_iff,Ceiling,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨f,a,h,l,⟨_,p⟩,rfl⟩,pos,cap⟩
    rcases p with ⟨_,rfl⟩|⟨q,r,m,rfl⟩
    · simp at cap; omega
    · exact ⟨f,q,h,l,r,m,pos,(Nat.le_min.mp cap).1,(Nat.le_min.mp cap).2⟩
  · rintro ⟨f,q,h,l,r,m,pos,a,b⟩
    exact ⟨_,⟨f,_,h,l,⟨h.2.2.1,.inr ⟨q,r,m,rfl⟩⟩,rfl⟩,pos,Nat.le_min.mpr ⟨a,b⟩⟩

def InReply (x : Input) (q : Item Motion) (j : Item Ruling) :=
  j.deal = q.deal ∧ j.what.motion = q.uid ∧ j.uid ≠ q.uid ∧
  q.time.earlier j.time = true ∧ j.time.through x.b.cut = true

instance (x q j) : Decidable (InReply x q j) := by unfold InReply; infer_instance



def award (x : Input) (d : Docket) (k : Reading) : Option (Option Nat) :=
  (room x d k).bind fun cap =>
    match d.decision, d.request with
    | none, _ => some none
    | some j, some q =>
      if InReply x q j ∧ j.what.units ≤ cap then some (some j.what.units) else none
    | some _, none => none

def JudicialRecord (x : Input) (d : Docket) (k : Reading) (out : Option Nat) :=
  ∃ cap, Ceiling x d k cap ∧
    ((d.decision = none ∧ out = none) ∨
     ∃ j q, d.decision = some j ∧ d.request = some q ∧ InReply x q j ∧
       j.what.units ≤ cap ∧ out = some j.what.units)

theorem award_iff (x d k out) : award x d k = some out ↔ JudicialRecord x d k out := by
  unfold award JudicialRecord
  rw [Option.bind_eq_some]
  simp only [room_iff]
  refine exists_congr fun cap => and_congr_right fun _ => ?_
  cases d.decision <;> cases d.request <;> simp [eq_comm,and_assoc]
  split <;> simp_all
  rename_i h
  intro a b
  exact False.elim (Nat.not_le.mpr (h a) b)

theorem granted_iff (x d k n) (pos : 0 < n) :
    award x d k = some (some n) ↔ canGrant x d k n = some true ∧
      ∃ j q, d.decision = some j ∧ d.request = some q ∧ InReply x q j ∧ n = j.what.units := by
  rw [award_iff,canGrant,Option.map_eq_some]
  simp only [JudicialRecord,Option.some.injEq,Option.some_ne_none,and_false,false_or,
    room_iff,decide_eq_true_eq,pos,true_and]
  constructor
  · rintro ⟨cap,c,j,q,v,p,r,h,rfl⟩
    exact ⟨⟨cap,c,h⟩,j,q,v,p,r,rfl⟩
  · rintro ⟨⟨cap,c,h⟩,j,q,v,p,r,rfl⟩
    exact ⟨cap,c,j,q,v,p,r,h,rfl⟩

theorem limits (x d k n) (h : canGrant x d k n = some true) :
    d.expense.related = .yes ∧ d.expense.covered + n ≤ d.expense.gross := by
  obtain ⟨f,_,a,l,_,_,pos,le,_⟩ := (canGrant_iff ..).mp h
  have v := (damages_iff _ _ _ _ f (Nat.lt_of_lt_of_le pos le) l).mp ((examine_iff ..).mpr a)
  obtain ⟨r,t⟩ := v.2.2.2.2.2.2
  exact ⟨r,Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq t)⟩




def register (x : Input) (ds : List Docket) (k : Reading) :=
  if EventKeys.distinct (ds.map Docket.loss) then
    some (ds.map fun d => (d.loss,award x d k))
  else none

theorem register_iff (x ds k rows) :
    register x ds k = some rows ↔ EventKeys.Unique (ds.map Docket.loss) ∧
      rows = ds.map (fun d => (d.loss,award x d k)) := by
  simp [register,EventKeys.distinct_iff]
  exact fun _ => eq_comm

theorem noSecond (x d ds k) (same : ∃ d' ∈ ds, d'.loss = d.loss) :
    register x (d :: ds) k = none := by
  obtain ⟨d',m,id⟩ := same
  have mem : d.loss ∈ ds.map Docket.loss := List.mem_map.mpr ⟨d',m,id⟩
  have bad : ¬ EventKeys.Unique (d.loss :: ds.map Docket.loss) := by
    intro h; cases h; contradiction
  simp [register,EventKeys.distinct_iff,bad]

end Dogma.Personal.PaperCure
