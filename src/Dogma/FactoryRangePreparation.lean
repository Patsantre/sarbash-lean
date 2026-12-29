import Dogma.FactoryRange




set_option autoImplicit false
namespace Dogma.Injury.Production.FactoryRange
open Plan
open Supply (File assess)




def arranged (f : File) := f.pact.any fun p =>
  p.customer == f.job.customer && p.partner != f.job.customer &&
    p.equipment == f.job.equipment && p.signed.through f.job.start &&
    f.job.start.earlier p.expires && p.signed.through p.known &&
    p.known.through f.seen && p.accepted

theorem record (f : File) : arranged f = true ↔
    ∃ p ∈ f.pact, p.customer = f.job.customer ∧ p.partner ≠ f.job.customer ∧
      p.equipment = f.job.equipment ∧ p.signed.through f.job.start = true ∧
      f.job.start.earlier p.expires = true ∧ p.signed.through p.known = true ∧
      p.known.through f.seen = true ∧ p.accepted = true := by
  simp [arranged,List.any_eq_true,and_assoc]

theorem partner (f : File)
    (other : ∀ a ∈ f.equipment, a.holder ≠ f.job.customer)
    (start : capable (unit f.job f.job.start) f.seen f.pact f.equipment = true) :
    arranged f = true := by
  obtain ⟨a,m,_,_,_,_,_,kind,_,_,useAt⟩ := (source ..).mp start
  rcases useAt with own | ⟨p,k,c,u,e,l,r,x,y,b⟩
  · exact False.elim (other a m own)
  · have t : f.job.start.earlier p.expires = true := by
      simp only [unit,tick,Moment.before_iff,Moment.through_iff] at r ⊢
      omega
    exact (record _).mpr ⟨p,k,c,u.symm ▸ other a m,e.trans kind,l,t,x,y,b⟩



def preparation (f : File) : Assessment :=
  match actual f with
  | .ready ms => assess {f with switches := ms} f.job.start
  | .shortage d => assess f d

theorem prepared (f : File) (n : Nat)
    (valid : f.job.start.earlier f.job.stop = true) (seen : f.job.stop.through f.seen = true) :
    preparation f = .supported n ↔ f.tradeKnown.through f.seen = true ∧
      (∃ ms, Covers f.seen f.pact f.equipment f.job ms) ∧ Minimum f n := by
  have ok : Correct f.seen f.pact f.equipment f.job (actual f) := solved _ _ _ _ valid seen
  unfold preparation
  cases e : actual f with
  | ready ms =>
    rw [e,Correct] at ok
    change assess {f with switches := ms} _ = _ ↔ _
    rw [Supply.supported]
    exact ⟨fun ⟨k,c,v⟩ => ⟨k,⟨ms,c⟩,v⟩,fun ⟨k,_,v⟩ => ⟨k,ok,v⟩⟩
  | shortage d =>
    rw [e,Correct] at ok
    have no := excludes _ _ _ _ _ ok.1
    constructor
    · intro p
      change assess f d = .supported n at p
      unfold Supply.assess at p
      split at p
      · exact False.elim (no _ ((Plan.positive ..).mp p).1)
      · contradiction
    · rintro ⟨_,⟨ms,c⟩,_⟩
      exact False.elim (no ms c)

private theorem preventedTime (f : File) (t d : Moment)
    (h : assess f t = .prevented d) : t = d := by
  unfold Supply.assess Plan.evaluate at h
  split at h
  · split at h
    · contradiction
    · split at h
      · exact Assessment.prevented.inj h
      · contradiction
  · contradiction



theorem stopped (f : File) (d : Moment)
    (valid : f.job.start.earlier f.job.stop = true) (seen : f.job.stop.through f.seen = true) :
    preparation f = .prevented d ↔ f.tradeKnown.through f.seen = true ∧
      Supply.full f = true ∧ FirstGap f.seen f.pact f.equipment f.job d := by
  have first : actual f = .shortage d ↔ FirstGap f.seen f.pact f.equipment f.job d :=
    earliest _ _ _ _ _ valid seen
  constructor
  · intro h
    unfold preparation at h
    cases e : actual f with
    | ready ms =>
      simp only [e] at h
      have eq := preventedTime _ _ _ h
      subst d
      have atStart := ((Supply.blocked ..).mp h).2.2
      have ok : Correct f.seen f.pact f.equipment f.job (actual f) := solved _ _ _ _ valid seen
      rw [e,Correct] at ok
      exact False.elim (excludes _ _ _ _ _ atStart ms ok)
    | shortage t =>
      simp only [e] at h
      have eq := preventedTime _ _ _ h
      subst t
      obtain ⟨k,c,_⟩ := (Supply.blocked ..).mp h
      exact ⟨k,c,first.mp e⟩
  · rintro ⟨k,c,g⟩
    simp only [preparation,first.mpr g]
    exact (Supply.blocked ..).mpr ⟨k,c,g.1⟩



theorem paired (f : File) (n : Nat) :
    loss f = some n ↔ Supply.good f = true ∧ f.missing = .machine ∧
      ∃ d, Received f.duty d f.delivery 0 ∧ preparation f = .prevented d ∧
        assess f d = .prevented d ∧ forecast f d = .supported n := by
  constructor
  · intro h
    obtain ⟨g,m,d,e,r,p,q⟩ := (selected ..).mp h
    exact ⟨g,m,d,r,by simp [preparation,e,p],p,q⟩
  · rintro ⟨g,m,d,r,_,p,q⟩
    exact (atGap ..).mpr ⟨g,m,d,r,p,q⟩




def raw (f : File) (k : Key) (ms : List Moment) : File :=
  {f with missing := .material k, duty := {f.duty with object := .thing k}, switches := ms}

theorem material (f : File) (k n : Nat) :
    (∃ ms, Supply.loss (raw f k ms) = some n) ↔
    Supply.good (raw f k []) = true ∧ Received (raw f k []).duty f.due f.delivery 0 ∧
      f.tradeKnown.through f.seen = true ∧
      (∃ ms, Covers f.seen f.pact f.equipment f.job ms) ∧ Minimum f n := by
  constructor
  · rintro ⟨ms,h⟩
    obtain ⟨g,r,_,t,c,v⟩ := (Supply.occasion ..).mp h
    exact ⟨g,r,t,⟨ms,c⟩,v⟩
  · rintro ⟨g,r,t,⟨ms,c⟩,v⟩
    exact ⟨ms,(Supply.occasion ..).mpr ⟨g,r,rfl,t,c,v⟩⟩

theorem materialPrepared (f : File) (k n : Nat)
    (valid : f.job.start.earlier f.job.stop = true) (seen : f.job.stop.through f.seen = true) :
    (∃ ms, Supply.loss (raw f k ms) = some n) ↔ Supply.good (raw f k []) = true ∧
      Received (raw f k []).duty f.due f.delivery 0 ∧ preparation f = .supported n := by
  rw [material,prepared _ _ valid seen]

theorem noRaw (f : File) (n k : Nat) (h : loss f = some n) (ms : List Moment) :
    Supply.loss (raw f k ms) = none := by
  cases e : Supply.loss (raw f k ms) with
  | none => rfl
  | some m =>
    obtain ⟨_,_,_,⟨cs,c⟩,_⟩ := (material f k m).mp ⟨ms,e⟩
    exact False.elim ((consequence _ _ h).2.1 cs c)
end Dogma.Injury.Production.FactoryRange
