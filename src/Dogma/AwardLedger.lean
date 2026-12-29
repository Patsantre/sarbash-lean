import Dogma.AwardRoom


set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Injury.Selection.Awards
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)

inductive Entry where
  | filing (x : Action)
  | award (x : Action) (request : Key) (n : Nat)
  | receipt (k : Remedy) (d : Delivery) (order : Option Key)
  deriving DecidableEq
abbrev Line := Item Entry
abbrev Book := List Line

def action (w : Line) : Option (Item Action) :=
  match w.what with
  | .filing a | .award a _ _ => some ⟨w.uid,w.deal,w.time,a⟩
  | _ => none

def claim (a : Pair) (k : Remedy) := if k=.penalty then a.charge else a.loss

def request (w : Line) : Option Key :=
  match w.what with
  | .award _ i _ => some i
  | _ => none

def beforeLine (b : Book) (w : Line) := b.filter fun x => x.time.earlier w.time
def amount (b : Book) (measure : Entry → Nat) : Nat :=
  match b with
  | [] => 0
  | x::xs => measure x.what+amount xs measure

def toward (i : Key) : Entry → Nat
  | .receipt _ d (some j) => if i=j then d.units else 0
  | _ => 0
def awarded (k : Remedy) : Entry → Nat
  | .award x _ n => if x.remedy=k then n else 0
  | _ => 0
def fresh (k : Remedy) : Entry → Nat
  | .receipt v d none => if v=k then d.units else 0
  | _ => 0
def paid (k : Remedy) : Entry → Nat
  | .receipt v d _ => if v=k then d.units else 0
  | _ => 0
def attached (k : Remedy) : Entry → Nat
  | .receipt v d (some _) => if v=k then d.units else 0
  | _ => 0

def charged (b : Book) (k : Remedy) := amount b (awarded k)+amount b (fresh k)
def unpaid (b : Book) (k : Remedy) := amount b (awarded k)-amount b (attached k)
def covered (b : Book) (k : Remedy) := decide (amount b (attached k)≤amount b (awarded k))

theorem divided (b k) : amount b (paid k)=amount b (fresh k)+amount b (attached k) := by
  induction b with
  | nil => rfl
  | cons w xs ih =>
    cases e : w.what with
    | filing x => simp [amount,e,paid,fresh,attached,ih]
    | award x m n => simp [amount,e,paid,fresh,attached,ih]
    | receipt v d ref => cases ref <;> simp [amount,e,paid,fresh,attached,ih] <;> omega

theorem accounted (b k) (h : covered b k=true) :
    amount b (paid k)+unpaid b k=charged b k := by
  have g := divided b k
  simp only [covered,decide_eq_true_eq] at h
  unfold unpaid charged
  omega

def asked (k : Remedy) (w : Line) :=
  match w.what with | .filing y => y.remedy==k | _ => false
def decided (k : Remedy) (w : Line) :=
  match w.what with | .award x _ _ => x.remedy==k | _ => false

def correct (t : Event) (a : Pair) (cut s : Moment) (b : Book) (w : Line) :=
  match w.what with
  | .filing x => filed t s ⟨w.uid,w.deal,w.time,x⟩
  | .award x i n =>
    let y : Item Action := ⟨w.uid,w.deal,w.time,x⟩
    qualifies .recovery t cut y && evidence s y==Evidence.yes &&
      decide (0<n ∧ amount b (toward w.uid)≤n) &&
      (beforeLine b w).any (fun z => z.uid==i && asked x.remedy z)
  | .receipt k d ref =>
    t.stamp.earlier w.time && (claim a k).direct ⟨w.uid,w.deal,w.time,d⟩ &&
      ref.all (fun i => (beforeLine b w).any (fun z => z.uid==i && decided k z))

def sound (t : Event) (a : Pair) (s : Moment) (b : Book) (x : Item Action) :=
  Trace.ordered (b++[⟨x.uid,x.deal,x.time,.filing x.what⟩]) &&
  EventKeys.distinct (b.filterMap request) && filed t s x &&
  b.all (correct t a x.time s b) && covered b .penalty && covered b .damages

theorem sound_iff (t a s b x) : sound t a s b x=true ↔
    Trace.Admissible (b++[⟨x.uid,x.deal,x.time,.filing x.what⟩]) ∧
    EventKeys.Unique (b.filterMap request) ∧ filed t s x=true ∧
    (∀ w∈b, correct t a x.time s b w=true) ∧ covered b .penalty=true ∧ covered b .damages=true := by
  simp only [sound,Trace.ordered_iff,Bool.and_eq_true,EventKeys.distinct_iff,List.all_eq_true,and_assoc]

theorem receiptFor (t a s b x w k d i) (h : sound t a s b x=true) (m : w∈b)
    (wrote : w.what=Entry.receipt k d (some i)) :
    Qualifies (claim a k) ⟨w.uid,w.deal,w.time,d⟩ ∧
    ∃ z ∈ b, z.time.earlier w.time=true ∧ z.uid=i ∧ decided k z=true ∧
      ∃ y p n, z.what=.award y p n ∧ amount b (toward i)≤n := by
  have docs := ((sound_iff ..).mp h).2.2.2.1
  have c := docs w m
  simp only [correct,wrote,Bool.and_eq_true,direct_iff,Option.all,
    List.any_eq_true,beforeLine,List.mem_filter,beq_iff_eq] at c
  obtain ⟨⟨_,d₁⟩,z,⟨inB,lt⟩,rfl,kz⟩ := c
  refine ⟨d₁,z,inB,lt,rfl,kz,?_⟩
  have valid := docs z inB
  cases v : z.what <;> try simp [decided,v] at kz
  next y p n =>
    simp only [correct,v,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact ⟨y,p,n,rfl,valid.1.2.2⟩

end Dogma.Injury.Selection.Awards
