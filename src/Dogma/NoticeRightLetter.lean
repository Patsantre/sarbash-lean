import Dogma.NoticeRightRecord



set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Repeat.NoticeService.InRight.Written
open NoticeThing (Letter Mail Report)
open Accepted.Completion (Scope)

inductive Detail where | act | source | amount
  deriving Repr, DecidableEq

structure Document where
  letter : Letter
  right : Option Attachment
  balance : Option Nat
  deriving Repr, DecidableEq

structure Packet where
  asOf : Moment
  sent : Immediate.Scope
  delivered : Immediate.Scope
  docs : List Document

def box (p : Packet) : Mail := ⟨p.asOf,p.sent,p.delivered,p.docs.map Document.letter⟩
def plain (s : Mail) : Packet :=
  ⟨s.asOf,s.sent,s.delivered,s.letters.map fun l => ⟨l,none,none⟩⟩

theorem projection (s) : box (plain s) = s := by
  cases s
  simp [box,plain,List.map_map,Function.comp_def]

def matchesDoc (w : Detail) (i : Case) (n : Nat) (d : Document) :=
  (match d.right with
    | none => w == .act
    | some a => a == i.link) &&
  (match d.balance with
    | none => w != .amount
    | some b => b == n)

def Agrees (w : Detail) (i : Case) (n : Nat) (d : Document) :=
  (∀ a, d.right = some a → a = i.link) ∧
  (∀ b, d.balance = some b → b = n) ∧
  (w ≠ .act → d.right = some i.link) ∧
  (w = .amount → d.balance = some n)

theorem matches_iff (w i n d) : matchesDoc w i n d = true ↔ Agrees w i n d := by
  cases w <;> cases a : d.right <;> cases b : d.balance <;>
    simp [matchesDoc,Agrees,a,b]
  · exact fun h _ => h
  · exact fun h e => ⟨h,e⟩



def checked (w : Detail) (i : Case) (p : Packet) (y : Result) :=
  {y with mail := if p.docs.all (matchesDoc w i y.amount) then y.mail else none}

def inspect (v : Scope) (w : Detail) (i : Case) (p : Packet) :=
  (InRight.inspect v i (box p)).map (checked w i p)

theorem graph (v w i p z) : z ∈ inspect v w i p ↔
    ∃ a b k, Reading v i (box p) a b k ∧ checked w i p (row v i.transfer (box p) b k) = z := by
  simp only [inspect,List.mem_map,InRight.graph]
  constructor
  · rintro ⟨y,⟨a,b,k,m,rfl⟩,e⟩
    exact ⟨a,b,k,m,e⟩
  rintro ⟨a,b,k,m,e⟩
  exact ⟨_,⟨a,b,k,m,rfl⟩,e⟩

theorem retained (v w i p) :
    (inspect v w i p).map (fun y => (y.holder,y.amount,y.state,y.duty,y.observed)) =
    (InRight.inspect v i (box p)).map (fun y => (y.holder,y.amount,y.state,y.duty,y.observed)) := by
  rw [inspect,List.map_map]
  rfl

theorem duty_iff (v w i p d) :
    (∃ z ∈ inspect v w i p, z.duty=some d) ↔ Owed v i (box p) d := by
  rw [← InRight.duty_iff]
  simp only [inspect,List.mem_map]
  exact ⟨fun ⟨_,⟨y,h,rfl⟩,g⟩ => ⟨y,h,g⟩,fun ⟨y,h,g⟩ => ⟨_,⟨y,h,rfl⟩,g⟩⟩

theorem old (v i s) : inspect v .act i (plain s) = InRight.inspect v i s := by
  rw [inspect,projection]
  have h (y : Result) : checked .act i (plain s) y = y := by
    have a : (plain s).docs.all (matchesDoc .act i y.amount) = true := by
      simp [plain,List.all_eq_true,matchesDoc]
    simp [checked,a]
  rw [show checked .act i (plain s) = id from funext h,List.map_id]

theorem passed {v w i p z r} (m : z ∈ inspect v w i p) (a : z.mail = some r) :
    z ∈ InRight.inspect v i (box p) ∧ ∀ d ∈ p.docs, Agrees w i z.amount d := by
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  cases e : p.docs.all (matchesDoc w i y.amount) with
  | false => simp [checked,e] at a
  | true =>
    have u : checked w i p y = y := by simp [checked,e]
    rw [u]
    exact ⟨h,fun d k => (matches_iff ..).mp (List.all_eq_true.mp e d k)⟩

theorem mail_iff (v w i p d n r) :
    (∃ z ∈ inspect v w i p, z.duty=some d ∧ z.amount=n ∧ z.mail=some r) ↔
    Owed v i (box p) d ∧ (∃ a b, Conveyed i a b ∧ b.current.b.units=n) ∧
    (∀ x ∈ p.docs, Agrees w i n x) ∧ Parts.Full d (box p) ∧
    Checked d (Parts.later d (box p)) ∧ r=NoticeThing.report d.about (Parts.later d (box p)) := by
  constructor
  · rintro ⟨z,m,h,rfl,a⟩
    obtain ⟨u,g⟩ := passed m a
    obtain ⟨t,k⟩ := (InRight.mail_iff ..).mp ⟨z,u,h,a⟩
    obtain ⟨b,c,l,⟨j,_⟩,rfl⟩ := (InRight.graph ..).mp u
    exact ⟨t,⟨b,c,j,rfl⟩,g,k⟩
  rintro ⟨o,⟨a,b,j,rfl⟩,g,k⟩
  obtain ⟨z,m,h,u⟩ := (InRight.mail_iff ..).mpr ⟨o,k⟩
  have n : z.amount=b.current.b.units := by
    obtain ⟨c,f,l,⟨t,_⟩,rfl⟩ := (InRight.graph ..).mp m
    cases Option.some.inj (((title_iff ..).mpr t).symm.trans ((title_iff ..).mpr j))
    rfl
  have good : p.docs.all (matchesDoc w i z.amount) = true := by
    rw [n]
    exact List.all_eq_true.mpr fun x f => (matches_iff ..).mpr (g x f)
  exact ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,h,n,by simp [checked,good,u]⟩

theorem noSwap {v w i p z r v' w' i' z' r'} (m : z ∈ inspect v w i p) (a : z.mail = some r)
    (m' : z' ∈ inspect v' w' i' p) (a' : z'.mail = some r')
    {d} (k : d ∈ p.docs) (q : w ≠ .act) :
    i.link=i'.link ∧ i.sale.initial=i'.sale.initial ∧
    i.sale.move=i'.sale.move ∧ (w = .amount → z.amount=z'.amount) := by
  obtain ⟨x,f⟩ := passed m a
  obtain ⟨y,g⟩ := passed m' a'
  have l := (g d k).1 _ ((f d k).2.2.1 q)
  obtain ⟨_,_,_,⟨⟨b,_⟩,_⟩,_⟩ := (InRight.graph ..).mp x
  obtain ⟨_,_,_,⟨⟨c,_⟩,_⟩,_⟩ := (InRight.graph ..).mp y
  exact ⟨l,b.2.2.1.symm.trans ((congrArg Attachment.original l).trans c.2.2.1),
    b.2.2.2.1.symm.trans ((congrArg Attachment.alienation l).trans c.2.2.2.1),
    fun e => (g d k).2.1 _ ((f d k).2.2.2 e)⟩

end Dogma.Repeat.NoticeService.InRight.Written
