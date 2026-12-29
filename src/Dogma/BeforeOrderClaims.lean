import Dogma.BeforeOrder

set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before
open Actor PersonalOffer

def direct (a : Ledger) := a.contract.bind fun p =>
  if supports a p then some (promise p) else none

theorem direct_iff (a b) : direct a = some b ↔
    ∃ p, a.contract = some p ∧ Independent a p ∧ b = promise p := by
  cases k : a.contract with
  | none => simp [direct,k]
  | some p =>
    cases e : supports a p <;> simp [direct,k,← supports_iff,e]
    exact eq_comm

structure Outcome where
  grounds : List Entry
  learned : List Entry
  demands : List Demand

  receipt : Option (PersonalOffer.Result × Account)

def before (a : Ledger) : Outcome :=
  ⟨current a,known a,a.principal.answer :: (direct a).toList.map Bond.answer,none⟩

theorem claims (a d) :
    d ∈ (before a).demands ↔ d = a.principal.answer ∨
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  have mem (o : Option Bond) (x : Bond) : x ∈ o.toList ↔ o = some x := by
    cases o <;> simp [Option.toList,eq_comm (a:=x)]
  simp only [before,List.mem_cons,List.mem_map,mem,direct_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,⟨p,q,h,rfl⟩,r⟩; exact ⟨p,q,h,r⟩
  rintro ⟨p,q,h,r⟩
  exact ⟨_,⟨p,q,h,rfl⟩,r⟩

theorem third_iff {a} (h : Valid a) (d) :
    (d ∈ (before a).demands ∧ d.against = a.third) ↔
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  rw [claims]
  constructor
  · rintro ⟨rfl|q,u⟩
    · exact (h.2.1 u.symm).elim
    · exact q
  rintro ⟨p,v,w,rfl⟩
  exact ⟨.inr ⟨p,v,w,rfl⟩,w.2.2.2.1⟩

def issued (f : File) : List Entry :=
  (messages f.t f.cut).map fun e => ⟨e.uid,e.deal,e.time,.assignment e.what⟩

def directions (a : Ledger) := (visible a).filter fun e =>
  match e.what with | .assignment _ => true | _ => false




def aligned (a : Ledger) (f : File) :=
  f.t.frame.principal == a.principal && f.t.frame.proposal.what.giver == a.third &&
    issued f == directions a && f.contract == a.contract && separate f == direct a

def Coherent (a : Ledger) (f : File) :=
  f.t.frame.principal = a.principal ∧ f.t.frame.proposal.what.giver = a.third ∧
    issued f = directions a ∧ f.contract = a.contract ∧ separate f = direct a

theorem aligned_iff (a f) : aligned a f = true ↔ Coherent a f := by
  simp [aligned,Coherent,and_assoc]

def active (a : Ledger) (o : Option File) :=
  (o.filter fun f => f.t.frame.proposal.time.through a.cut).map fun f => {f with cut:=a.cut}

def read (v : Reading) (a : Ledger) (o : Option File) : Option Outcome :=
  if admissible a then
    match active a o with
    | none => some (before a)
    | some f => if aligned a f then
        (review v f).map fun z => ⟨current a,known a,z.demands,some (z.answer,z.account)⟩
      else none
  else none

def Answer (v : Reading) (a : Ledger) (o : Option File) (z : Outcome) :=
  Valid a ∧ ((active a o = none ∧ z = before a) ∨
    ∃ f r, active a o = some f ∧ Coherent a f ∧ review v f = some r ∧
      z = ⟨current a,known a,r.demands,some (r.answer,r.account)⟩)

theorem read_iff (v a o z) : read v a o = some z ↔ Answer v a o z := by
  cases k : active a o with
  | none =>
    cases e : admissible a <;> simp [read,k,Answer,← admissible_iff,e]
    exact eq_comm
  | some f =>
    cases h : admissible a <;> cases w : aligned a f <;>
      simp [read,k,Answer,← admissible_iff,← aligned_iff,h,w]
    cases r : review v f <;> simp [r]
    exact eq_comm

theorem whenEarly (v) {a} (ok : Valid a) (o : Option File)
    (early : ∀ f, o = some f → f.t.frame.proposal.time.through a.cut = false) :
    read v a o = some (before a) := by
  refine (read_iff ..).mpr ⟨ok,.inl ⟨?_,rfl⟩⟩
  cases o with
  | none => rfl
  | some f => simp [active,Option.filter,early f rfl]

theorem informed {v a o z} (h : read v a o = some z) (e) :
    e ∈ z.learned ↔ Informed a e := by
  rcases ((read_iff ..).mp h).2 with ⟨_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> exact knowledge _ _

theorem against {v a o z} (h : read v a o = some z) (d) :
    (d ∈ z.demands ∧ d.against = a.third) ↔
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  obtain ⟨w,c⟩ := (read_iff ..).mp h
  rcases c with ⟨_,rfl⟩ | ⟨f,r,_,g,t,rfl⟩
  · exact third_iff w d
  change (d ∈ r.demands ∧ _) ↔ _
  rw [← g.2.1,against_iff t]
  have eq : ∀ b, Title f b ↔ ∃ p, a.contract = some p ∧ Independent a p ∧ b = promise p := by
    intro b; rw [← separate_iff,g.2.2.2.2,direct_iff]
  constructor
  · rintro ⟨p,m,n,b⟩
    obtain ⟨y,u,v,e⟩ := (eq _).mp ⟨p,m,n,rfl⟩
    exact ⟨y,u,v,e ▸ b⟩
  rintro ⟨p,m,n,b⟩
  obtain ⟨y,u,v,e⟩ := (eq _).mpr ⟨p,m,n,rfl⟩
  exact ⟨y,u,v,e ▸ b⟩

theorem knowledgeAlone {v a o z} (h : read v a o = some z) {e} (k : e ∈ z.learned)
    (alone : a.contract = none) :
    Informed a e ∧ ∀ d ∈ z.demands, d.against ≠ a.third := by
  refine ⟨(informed h e).mp k,fun d m u => ?_⟩
  obtain ⟨p,v,_⟩ := (against h d).mp ⟨m,u⟩
  rw [alone] at v
  contradiction

end Dogma.Foreign.PartialDefence.Before
