import Dogma.ReceiptLater



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later.Series
open Receipt

def anyOpen (n : Need) := n.signed || n.original || n.lossMark

def context (f : File) (e : Entry) (r : Report) :=
  scene (history f [] e) r.duty.state e.papers

def now (v : When) (f : File) (e : Entry) (r : Report) :=
  openDuties v f.mode (context f e r) r

theorem usual (f e r) : anyOpen (now .atReceipt f e r)=Active.owed r := by
  simp [now,anyOpen,openDuties,Active.owed,show (When.atReceipt==When.ongoing)=false from rfl]

theorem full (v f e r) : anyOpen (now v f e r)=true ↔
    Active.Owed r ∨ v=.ongoing ∧ LaterRequest (context f e r) ∧
      (r.seen.signed=false ∨
        Applies (context f e r) f.mode ∧ (context f e r).canReturn=false ∧ r.seen.lossMark=false) := by
  simp only [←Active.owed_iff,←later_iff,←related_iff]
  generalize h : context f e r=s
  unfold now
  rw [h]
  unfold anyOpen openDuties Active.owed
  dsimp only
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ((⟨u|u,k⟩|t)|⟨m|⟨⟨u,p⟩,z⟩,k⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨u,k⟩))
    · exact Or.inr ⟨u.1,u.2,Or.inl k⟩
    · exact Or.inl (Or.inl (Or.inr t))
    · exact Or.inl (Or.inr ⟨m,k⟩)
    · exact Or.inr ⟨u.1,u.2,Or.inr ⟨p,z,k⟩⟩
  · rintro (((⟨u,k⟩|t)|⟨m,k⟩)|⟨u,t,k|⟨p,z,k⟩⟩)
    · exact Or.inl (Or.inl ⟨Or.inl u,k⟩)
    · exact Or.inl (Or.inr t)
    · exact Or.inr ⟨Or.inl m,k⟩
    · exact Or.inl (Or.inl ⟨Or.inr ⟨u,t⟩,k⟩)
    · exact Or.inr ⟨Or.inr ⟨⟨⟨u,t⟩,p⟩,z⟩,k⟩

def outstanding (v : When) (f : File) (es : List Entry) (rs : List Report) :=
  (es.zip rs).any fun p => anyOpen (now v f p.1 p.2)

theorem strict {f xs es rs} (h : Course f xs es rs) :
    outstanding .atReceipt f es rs=rs.any Active.owed := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [outstanding,List.zip,usual] at ih ⊢; rw [ih]

def inspectAt (v : When) (f : File) (es : List Entry) : Option Active.Status := do
  let b ← atIssue f.part f.deal f.cut
  let rs ← run f [] es
  if Many.distinct (Active.paperIDs rs) then
    some ⟨b,(balance b f.cut (es.map Entry.paid)).openAmount,outstanding v f es rs⟩
  else none

theorem same (f es) : inspectAt .atReceipt f es=Active.readAt f es := by
  unfold inspectAt Active.readAt
  cases atIssue f.part f.deal f.cut with
  | none => rfl
  | some b =>
   cases h : run f [] es with
   | none => rfl
   | some rs => simp [bind,Option.bind,strict (sound _ _ _ _ h)]

theorem changed (v f es s) :
    inspectAt v f es=some s ↔ ∃ old rs,
      Active.readAt f es=some old ∧ Course f [] es rs ∧
      s={old with confirm:=outstanding v f es rs} := by
  unfold inspectAt Active.readAt
  have a (rs) : Course f [] es rs ↔ run f [] es=some rs := by simp [run_iff]
  simp only [a]
  cases atIssue f.part f.deal f.cut <;> cases run f [] es <;>
    simp [bind,Option.bind]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩

theorem account (v f es s) (h : inspectAt v f es=some s) :
    ∃ n, Received s.original f.cut (es.map Entry.paid) n ∧ s.left=s.original.units-n := by
  obtain ⟨old,rs,k,_,rfl⟩ := (changed ..).mp h
  exact ((Active.answer_iff ..).mp k).2.1

end Dogma.Bilateral.History.Papers.Later.Series
