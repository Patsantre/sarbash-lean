import Dogma.LaterBalance



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later.Series
open Receipt

inductive Edge where | same | after
  deriving Repr, DecidableEq

def ordered (g : Edge) (u t : Moment) :=
  match g with
  | .same => u.through t
  | .after => u.earlier t

def fileOf (f : File) (e : Entry) (r : Report) (d : Denial) : Facts :=
  ⟨context f e r,true,some d,e.answer,⟨r.duty.state.base,[],[],0,true,none⟩⟩

def additional (v : When) (g : Edge) (f : File) (e : Entry) (r : Report) (d : Denial) :=
  let w := fileOf f e r d
  v==.ongoing && later w.scene &&
    w.scene.ask.any (fun a => ordered g a.whenAt d.address.whenAt) &&
    w.scene.proper && scope w && linked w && addressed w.scene d.address &&
    d.act != .handBack && (now v f e r).forAct d.act

def Added (v : When) (g : Edge) (f : File) (e : Entry) (r : Report) (d : Denial) :=
  let w := fileOf f e r d
  v=.ongoing ∧ LaterRequest w.scene ∧
  (∃ a, w.scene.ask=some a ∧ ordered g a.whenAt d.address.whenAt=true) ∧
  Fit w.scene ∧ Supported w ∧ Connected w ∧ Directed w.scene d.address ∧
  d.act≠.handBack ∧ (now v f e r).forAct d.act=true

theorem additional_iff (v g f e r d) :
    additional v g f e r d=true ↔ Added v g f e r d := by
  have a (s : Scene) :
      s.ask.any (fun a => ordered g a.whenAt d.address.whenAt)=true ↔
       ∃ a, s.ask=some a ∧ ordered g a.whenAt d.address.whenAt=true := by
    cases s.ask <;> simp [Option.any]
  simp [additional,Added,proper_iff,scope_iff,linked_iff,addressed_iff,a,later_iff,and_assoc]

def lateNow (v g f e r d) :=
  late (fileOf f e r d) f.mode .general || additional v g f e r d

theorem before (g f e r d) :
    lateNow .atReceipt g f e r d=late (fileOf f e r d) f.mode .general := by
  simp [lateNow,additional,show (When.atReceipt==When.ongoing)=false from rfl]

theorem approved (v g f e r d) :
    lateNow v g f e r d=true ↔ Denied (fileOf f e r d) f.mode ∨ Added v g f e r d := by
  simp [lateNow,late_iff,additional_iff,show (fileOf f e r d).ready=true from rfl]

theorem link (v g f e r d) (x : lateNow v g f e r d=true)
    (no : late (fileOf f e r d) f.mode .general=false) :
    anyOpen (now v f e r)=true ∧
      ∃ a, (context f e r).ask=some a ∧ e.paid.time.earlier a.whenAt=true ∧
        ordered g a.whenAt d.address.whenAt=true := by
  have h : Added v g f e r d := (additional_iff ..).mp (by simpa [lateNow,no] using x)
  obtain ⟨_,⟨a,s,_,_,_,_,z,_⟩,⟨b,t,q⟩,_,_,_,_,_,w⟩ := h
  have eq := Option.some.inj (s.symm.trans t)
  subst b
  refine ⟨?_,a,s,z,q⟩
  cases k : d.act <;> simp [anyOpen,k,Need.forAct] at w ⊢ <;> simp [w]

def examine (v g f e d) := do
  let s ← inspectAt v f [e]
  let r ← one f [] e
  return (s,lateNow v g f e r d)

theorem answer (v g f e d s q) :
    examine v g f e d=some (s,q) ↔
      inspectAt v f [e]=some s ∧
      ∃ r, ReadAt f [] e r ∧ ((Denied (fileOf f e r d) f.mode ∨ Added v g f e r d) ↔ q=true) := by
  simp only [examine,←one_iff,←approved,←Bool.eq_iff_iff]
  cases inspectAt v f [e] <;> cases one f [] e <;> simp [bind,Option.bind,pure]

theorem actual (v g f e d s r) (out : examine v g f e d=some (s,true))
    (rec : ReadAt f [] e r) (no : late (fileOf f e r d) f.mode .general=false) :
    s.confirm=true ∧ ∃ n, Received s.original f.cut [e.paid] n ∧ s.left=s.original.units-n := by
  have a : inspectAt v f [e]=some s ∧ lateNow v g f e r d=true := by
    cases c : inspectAt v f [e] <;>
      simp [examine,c,(one_iff ..).mpr rec,bind,Option.bind,pure] at out ⊢ <;> exact out
  refine ⟨?_,account _ _ _ _ a.1⟩
  have z := (link _ _ _ _ _ _ a.2 no).1
  obtain ⟨old,rs,_,j,equal⟩ := (changed ..).mp a.1
  have course : Course f [] [e] [r] :=
    .cons rec (by simp [TimelyReply]) (by simp [Fresh]) (.nil _)
  have unique := Option.some.inj ((complete _ _ _ j).symm.trans (complete _ _ _ course))
  subst rs
  rw [equal]
  change outstanding v f [e] [r]=true
  simp [outstanding,List.zip,z]

theorem noHold (f e r d) : hold (fileOf f e r d) f.mode=none := by
  simp [hold,fileOf,context,scene]

end Dogma.Bilateral.History.Papers.Later.Series
