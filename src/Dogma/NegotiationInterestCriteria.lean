import Dogma.NegotiationInterest

set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse
open SignatureUse (Signed Cited Realized Report)
open Interest (Entered)



def Personal (x : Input) (k : Bool) : Prop :=
  (k = true ∧ Realized x.file) ∧ ForWriter x



theorem facts_iff (x : Input) (s : Bool) (a : Answer) :
    Possible x s a ↔
      World x a.recognized a.hidden ∧
      (a.linked = true ↔ a.recognized = true ∧ Realized x.file) ∧
      (a.result.gain = true ↔ Personal x a.recognized) ∧
      Report x.file s a.hidden (Signed x.file) (Cited x.file) a.draft ∧
      Report x.file s a.hidden (a.recognized = true ∧ Entered x.file)
        (Personal x a.recognized) a.result.accepted ∧
      (a.result.reproach = true ↔ Personal x a.recognized ∧
        x.file.clause.ambiguous = true ∧ (s = true → a.hidden = true)) := by
  have eff (g : a.result.gain = true ↔ Personal x a.recognized) :
      (Realized (edition x.file a.recognized) ∧ a.result.gain = true) ↔
        Personal x a.recognized := by
    rw [linked_iff, g]
    exact ⟨And.right,fun p => ⟨p.1,p⟩⟩
  constructor
  · intro w
    have hw := ((world_iff ..).mp w).1
    obtain ⟨_,t,eg⟩ := (old_iff ..).mp w
    obtain ⟨_,_,_,hr,d,e,q⟩ := (SignatureUse.facts_iff ..).mp t
    rw [linked_iff] at hr
    have g : a.result.gain = true ↔ Personal x a.recognized := by
      rw [eg, Bool.and_eq_true, hr, own_iff]
      rfl
    rw [entered_iff, eff g] at e
    rw [← and_assoc, eff g] at q
    exact ⟨hw,hr,g,⟨d.trap,d.signature,d.invoke,d.against⟩,
      ⟨e.trap,e.signature,e.invoke,e.against⟩,q⟩
  · rintro ⟨⟨ok,pk,ph,comp⟩,hr,g,d,e,q⟩
    have eg : a.result.gain = (a.linked && own x) := by
      rw [Bool.eq_iff_iff, g, Bool.and_eq_true, hr, own_iff]
      rfl
    refine (old_iff ..).mpr ⟨pk, (SignatureUse.facts_iff ..).mpr
      ⟨ok,ph,?_,hr.trans (linked_iff ..).symm,⟨d.trap,d.signature,d.invoke,d.against⟩,?_,?_⟩,eg⟩
    · rw [eg]
      exact (consistent _ _ _ hr).mpr comp
    · rw [entered_iff, eff g]
      exact ⟨e.trap,e.signature,e.invoke,e.against⟩
    · rw [← and_assoc, eff g]
      exact q

inductive Question where
  | reproach | invoke
  deriving DecidableEq, Repr

def read (q : Question) (a : Answer) : Bool :=
  match q with
  | .reproach => a.result.reproach
  | .invoke => a.result.accepted.invoke

def Need (q : Question) (s h : Bool) : Prop :=
  match q with
  | .reproach => s = true → h = true
  | .invoke => h = true

def Grounds (x : Input) (q : Question) (s k h : Bool) : Prop :=
  Personal x k ∧ x.file.clause.ambiguous = true ∧ Need q s h

theorem read_iff {x : Input} {s : Bool} {a : Answer} (w : Possible x s a) (q : Question) :
    read q a = true ↔ Grounds x q s a.recognized a.hidden := by
  obtain ⟨_,_,_,_,e,r⟩ := (facts_iff ..).mp w
  cases q with
  | reproach => exact r
  | invoke =>
    exact e.invoke.trans ⟨fun p => ⟨p.2.2,p.1,p.2.1⟩, fun p => ⟨p.2.1,p.2.2,p.1⟩⟩

theorem gap_iff {x : Input} {s : Bool} {a : Answer} (w : Possible x s a) :
    a.result.reproach ≠ a.result.accepted.invoke ↔
      s = false ∧ a.hidden = false ∧ x.file.clause.ambiguous = true ∧
      Personal x a.recognized := by
  have g := SignatureUse.broader_gap ((old_iff ..).mp w).2.1
  have ownFact := ((facts_iff ..).mp w).2.2.1
  rw [g,linked_iff,ownFact]
  have red : (a.recognized = true ∧ Realized x.file) ∧ Personal x a.recognized ↔
      Personal x a.recognized := ⟨And.right,fun p => ⟨p.1,p⟩⟩
  rw [red]
  rfl

theorem live (x : Input) (s k h : Bool) :
    Possible x s (answer x s k h) ↔ World x k h :=
  (world_iff ..).trans (and_iff_left rfl)



theorem choice_iff (x : Input) (q : Question) (s k h b : Bool) :
    (∃ a, Possible x s a ∧ a.recognized = k ∧ a.hidden = h ∧ read q a = b) ↔
    World x k h ∧ (b = true ↔ Grounds x q s k h) := by
  constructor
  · rintro ⟨a,w,rfl,rfl,rfl⟩
    exact ⟨((world_iff ..).mp w).1, read_iff w q⟩
  · rintro ⟨facts,bv⟩
    have w := (live x s k h).mpr facts
    exact ⟨_,w,rfl,rfl,Bool.eq_iff_iff.mpr ((read_iff w q).trans bv.symm)⟩



def redirect (x : Input) (p : Person) : Input :=
  {x with price := {x.price with beneficiary := p}}

theorem switch_iff (x : Input) (p : Person) (other : p ≠ x.file.c.left)
    (q : Question) (s k h : Bool) :
    (∃ a b, Possible x s a ∧ Possible (redirect x p) s b ∧
      a.recognized = k ∧ b.recognized = k ∧ a.hidden = h ∧ b.hidden = h ∧
      a.draft = b.draft ∧ a.linked = b.linked ∧ read q a ≠ read q b) ↔
    World x k h ∧ World (redirect x p) k h ∧
      (k = true ∧ Realized x.file) ∧
      (x.price.original < x.price.claimed ∧ x.price.beneficiary = x.file.c.left) ∧
      x.file.clause.ambiguous = true ∧ Need q s h := by
  have off {b : Answer} (wb : Possible (redirect x p) s b) : read q b = false := by
    rw [← Bool.not_eq_true,read_iff wb]
    exact fun g => other g.1.2.2
  constructor
  · rintro ⟨a,b,wa,wb,ak,bk,ah,bh,_,_,diff⟩
    rw [off wb, Ne, Bool.not_eq_false, read_iff wa,ak,ah] at diff
    have u := ((world_iff ..).mp wa).1
    have v := ((world_iff ..).mp wb).1
    rw [ak,ah] at u
    rw [bk,bh] at v
    exact ⟨u,v,diff.1.1,diff.1.2,diff.2⟩
  · rintro ⟨u,v,act,gain,am,need⟩
    have wa := (live x s k h).mpr u
    have wb := (live (redirect x p) s k h).mpr v
    refine ⟨_,_,wa,wb,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [off wb, Ne, Bool.not_eq_false, read_iff wa]
    exact ⟨⟨act,gain⟩,am,need⟩


def summary (x : Input) (s : Bool) (q : Question) : Option Evidence :=
  (evaluate x s).map fun rows => Evidence.conclude rows (read q)

theorem summary_iff (x : Input) (s : Bool) (q : Question) (b : Bool) :
    (∃ e, summary x s q = some e ∧ e.allows b = true) ↔
      ∃ k h, World x k h ∧ (b = true ↔ Grounds x q s k h) := by
  simp only [← choice_iff]
  constructor
  · rintro ⟨e,eq,allowed⟩
    cases ev : evaluate x s with
    | none => simp [summary, ev] at eq
    | some rows =>
      simp only [summary, ev, Option.map, Option.some.injEq] at eq
      subst e
      obtain ⟨a,ha,ans⟩ := (Evidence.conclude_iff ..).mp allowed
      exact ⟨_,_,a,⟨rows,ev,ha⟩,rfl,rfl,ans⟩
  · rintro ⟨_,_,a,⟨rows,ev,ha⟩,_,_,ans⟩
    exact ⟨Evidence.conclude rows (read q), by simp [summary,ev],
      (Evidence.conclude_iff ..).mpr ⟨a,ha,ans⟩⟩





theorem calibrated_iff (x : Input) (s : Bool) (a : Answer)
    (free : ∀ y, x.file.reading = some y → y.ownAdvantage = .unknown) :
    Possible x s a ↔ x.recognition.allows a.recognized = true ∧
      SignatureUse.Together (SignatureUse.setGain (edition x.file a.recognized) (own x))
        s a.hidden a.draft a.linked a.result := by
  rw [world_iff,SignatureUse.setGain_iff]
  have cp : Compatible x a.recognized := by
    intro _ _ y hy
    rw [free y hy]
    rfl
  cases a
  simp only [World,cp,and_true,answer,Answer.mk.injEq,true_and]
  exact ⟨fun ⟨⟨ok,k,h⟩,t⟩ => ⟨k,ok,h,t⟩,fun ⟨k,ok,h,t⟩ => ⟨⟨ok,k,h⟩,t⟩⟩



theorem recognition_iff (x : Input) (u : x.recognition = .unknown)
    (q : Question) (s h : Bool) :
    (∃ a b, Possible x s a ∧ Possible x s b ∧
      a.recognized = true ∧ b.recognized = false ∧ a.hidden = h ∧ b.hidden = h ∧
      a.draft = b.draft ∧ read q a ≠ read q b) ↔
    World x true h ∧ Realized x.file ∧ ForWriter x ∧
      x.file.clause.ambiguous = true ∧ Need q s h := by
  have off {b : Answer} (w : Possible x s b) (e : b.recognized = false) :
      read q b = false := by
    rw [← Bool.not_eq_true, read_iff w q, e]
    exact fun g => Bool.noConfusion g.1.1.1
  constructor
  · rintro ⟨a,b,wa,wb,ak,bk,ah,_,_,diff⟩
    rw [off wb bk,Ne,Bool.not_eq_false,read_iff wa,ak,ah] at diff
    have v := ((world_iff ..).mp wa).1
    rw [ak,ah] at v
    exact ⟨v,diff.1.1.2,diff.1.2,diff.2⟩
  · rintro ⟨v,act,gain,am,need⟩
    have wa := (live x s true h).mpr v
    have wb := (live x s false h).mpr
      ⟨v.1,by rw [u]; rfl,v.2.2.1,fun bad => Bool.noConfusion bad⟩
    refine ⟨_,_,wa,wb,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [off wb rfl,Ne,Bool.not_eq_false,read_iff wa]
    exact ⟨⟨⟨rfl,act⟩,gain⟩,am,need⟩

end Dogma.Faith.Negotiations.PriceUse
