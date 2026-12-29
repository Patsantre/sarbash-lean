import Dogma.PactQuorumRisk

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactConcern
open PactQuorum







structure Story where
  d : Dossier
  refusals : List Mark := []
  known : Option Moment := none

def Clear (s : Story) :=
  ∀ r p, Witness s.d.x s.refusals r p → ¬ Witness s.d.x s.d.marks r p

def clear (s : Story) :=
  s.refusals.all fun a =>
    !(a.target == s.d.x && a.time.through s.d.x.move.date &&
      has s.d.x s.d.marks a.role a.person)

theorem clear_iff (s : Story) : clear s = true ↔ Clear s := by
  simp only [clear,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    Bool.and_eq_true,beq_iff_eq,has_iff,Moment.through_iff]
  constructor
  · rintro h r p ⟨a,i,x,rfl,rfl,t⟩ v
    exact h a i ⟨⟨x,t⟩,v⟩
  · rintro h a i ⟨⟨x,t⟩,v⟩
    exact h _ _ ⟨a,i,x,rfl,rfl,t⟩ v

def Usable (s : Story) :=
  PartnerPact.Partners s.d.x.move s.d.xs ∧ s.d.x.move.next ∉ s.d.xs ∧ Clear s

def OthersAgree (d : Dossier) :=
  ∀ p ∈ d.xs, p ≠ d.x.move.old → Witness d.x d.marks .vote p



def Terms (d : Dossier) (t : Moment) :=
  Background d t ∧ Both d.x d.marks ∧ OthersAgree d

def Possible (s : Story) (t : Moment) := Usable s ∧ Terms s.d t



def assess (s : Story) (t : Moment) : Option Bool :=
  if decide (s.d.x.move.next ∉ s.d.xs) && clear s then
    PactQuorum.evaluate s.d (.partnership .separate) t
  else none

private theorem terms_iff (d t) :
    Rest d t ∧ Backed d (.partnership .separate) ↔ Terms d t := by
  simp [rest_iff,Backed,Terms,OthersAgree,and_assoc]

theorem assess_iff (s t y) : assess s t = y ↔
    PartnerPact.Result (Usable s) (Terms s.d t) y := by
  unfold assess
  split
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,clear_iff] at h
    rw [PactQuorum.evaluate_iff,terms_iff]
    simp [Valid,Usable,h.1,h.2]
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,clear_iff] at h
    cases y <;> simp [PartnerPact.Result,Usable,h]

theorem possible_iff (s t) : assess s t = some true ↔ Possible s t := by
  simp only [assess_iff,PartnerPact.Result,true_iff,Possible]



theorem everyone_iff (s t) : assess s t = some true ↔
    Usable s ∧ Background s.d t ∧ Witness s.d.x s.d.marks .take s.d.x.move.next ∧
      ∀ p ∈ s.d.xs, Witness s.d.x s.d.marks
        (if p = s.d.x.move.old then .give else .vote) p := by
  rw [possible_iff]
  constructor
  · rintro ⟨u,bg,⟨g,k⟩,v⟩
    refine ⟨u,bg,k,fun p i => ?_⟩
    by_cases e : p = s.d.x.move.old
    · simpa [e] using g
    · simpa [e] using v p i e
  · rintro ⟨u,bg,k,v⟩
    refine ⟨u,bg,⟨?_,k⟩,fun p i e => ?_⟩
    · simpa using v _ u.1.2.1
    · simpa [e] using v p i

theorem denied_iff (s t) : assess s t = some false ↔ Usable s ∧ ¬ Terms s.d t := by
  simp [assess_iff,PartnerPact.Result]


def objectors (s : Story) :=
  (others s.d.x.move s.d.xs).filter (has s.d.x s.refusals .vote)

theorem objectors_iff (s p) : p ∈ objectors s ↔
    p ∈ s.d.xs ∧ p ≠ s.d.x.move.old ∧ Witness s.d.x s.refusals .vote p := by
  simp [objectors,others,List.mem_filter,has_iff,and_assoc]

theorem veto {s p} (valid : Usable s) (no : p ∈ objectors s) (t) :
    assess s t = some false := by
  obtain ⟨i,diff,neg⟩ := (objectors_iff ..).mp no
  exact (denied_iff ..).mpr ⟨valid,fun h => valid.2.2 _ _ neg (h.2.2 p i diff)⟩



theorem last_voice {s t p} (valid : Usable s) (bg : Background s.d t)
    (parties : Both s.d.x s.d.marks) (i : p ∈ s.d.xs) (diff : p ≠ s.d.x.move.old)
    (rest : ∀ q ∈ s.d.xs, q ≠ s.d.x.move.old → q ≠ p → Witness s.d.x s.d.marks .vote q) :
    assess s t = some true ↔ Witness s.d.x s.d.marks .vote p := by
  rw [possible_iff]
  constructor
  · exact fun h => h.2.2.2 p i diff
  intro yesP
  refine ⟨valid,bg,parties,fun q j d => ?_⟩
  by_cases e : q = p
  · exact e.symm ▸ yesP
  exact rest q j d e



def event (s : Story) : Event :=
  ⟨s.d.x.move,.agreement (bargain s.d.x s.d.marks),s.known⟩

def Confirmed (s : Story) (t : Moment) :=
  ∃ k, s.known = some k ∧ s.d.x.move.date.through k = true ∧ k.through t = true

def acquire (s : Story) (t : Moment) :=
  change s.d.x.right (event s) t ((assess s t).getD false)

theorem acquire_iff (s t z) : acquire s t = some z ↔
    Possible s t ∧ Confirmed s t ∧
      Split s.d.x.right s.d.x.move s.d.x.amount z := by
  rw [acquire,change_iff]
  have countEq (p : Possible s t) :
      count s.d.x.right (event s).cause = s.d.x.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,le,_⟩ := p.2.1
    exact Nat.min_eq_right le
  constructor
  · rintro ⟨k,_,_,_,_,_,_,ok,split⟩
    have p := (possible_iff ..).mp ((PartnerPact.getD_iff ..).mp ok)
    rw [countEq p] at split
    exact ⟨p,k,split⟩
  · rintro ⟨p,k,sp⟩
    obtain ⟨day,m,pos,c,_,_,_,_,_,_,amt,_⟩ := p.2.1
    obtain ⟨g,b⟩ := p.2.2.1
    rw [Change,countEq p]
    exact ⟨k,day,m,pos,c,⟨rfl,rfl,(has_iff ..).mpr g,(has_iff ..).mpr b⟩,amt,
      (PartnerPact.getD_iff ..).mpr ((possible_iff ..).mpr p),sp⟩

end Dogma.Cession.Votes.PactConcern
