import Dogma.SetoffDraft
set_option autoImplicit false
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft



structure Form where
  original : Bond
  paid : List (Item Delivery)
  passive : Claim
  active : Claim
  delegated : Option Foreign.Tender
  uid : Key
  deal : Key
  planned : Moment
  byParty : Person
  toParty : Person
  activeKey : Key
  passiveKey : Key

def text (f : Form) (n : Nat) : Book :=
  ⟨f.original,f.paid,⟨f.passive,f.active,
    ⟨f.uid,f.deal,f.planned,⟨f.byParty,f.toParty,f.activeKey,f.passiveKey,n,none⟩⟩,f.delegated⟩⟩

inductive Question where
  | preparing (f : Form)
  | issued (b : Book)

def options (v : Reading) (s : Size) : Question → List Plan
  | .preparing f => list v (text f 0) s
  | .issued b => future v b s



def proposed (v : Reading) (s : Size) (f : Form) (n : Nat) :=
  forAmount v (text f 0) s n

theorem preparation (v s f p) :
    p ∈ options v s (.preparing f) ↔ ∃ n k cut, f.planned.earlier k = true ∧
      answer v (text f n) k p ∈ report v (delivered (text f n) k) .sent s cut := by
  rw [options,list_iff,Possible]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

theorem dispatch (v s b p) :
    p ∈ options v s (.issued b) ↔ b.claims.notice.what.received = none ∧
    ∃ k cut, b.claims.notice.time.earlier k = true ∧
      answer v b k p ∈ report v (delivered b k) .sent s cut := prospect_iff ..

theorem bySum (v s f p n) :
    p ∈ proposed v s f n ↔ p ∈ options v s (.preparing f) ∧ p.balance.net = n := by
  rw [proposed,exact_iff,options,list_iff]

theorem sameDocument {v s f p n} (h : p ∈ options v s (.issued (text f n))) :
    p ∈ options v s (.preparing f) ∧
    p.balance.net = min (min f.passive.b.units f.active.b.units) n ∧
    p.balance.left + p.balance.net + p.balance.cash = f.original.units ∧
    p.balance.counter + p.balance.net = f.active.b.units := by
  obtain ⟨_,k,c,u,j⟩ := (dispatch ..).mp h
  have e := (conserved j).2
  exact ⟨(preparation ..).mpr ⟨n,k,c,u,j⟩,e⟩

theorem actualSum {v s f p} (h : p ∈ options v s (.preparing f)) :
    p ∈ options v s (.issued (text f p.balance.net)) := by
  have g := (bySum ..).mpr ⟨h,rfl⟩
  unfold proposed forAmount at g
  split at g
  · exact g
  · cases g

theorem noRecord (v s f n cut) : report v (text f n) .sent s cut = [] := by
  cases e : f.delegated <;> simp [report,text,e]
end Dogma.Offset.Delegated.Terms.Prospect.Draft
