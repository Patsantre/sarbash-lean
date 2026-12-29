import Dogma.Outstanding



set_option autoImplicit false
namespace Dogma.Shop.Liberty

structure File where
  page : Record
  agreed : Bool
  lawfulClause : Bool
  othersRespected : Option Bool
  before : Nat
  after : Nat
  deriving Repr, DecidableEq


def observed (f : File) : Record :=
  {f.page with openings:=f.page.openings.filter fun e => decide (e.time.day ≤ f.page.throughDay)}

def burden (f : File) := f.before - f.after
def conclusion (f : File) :=
  if valid (observed f) then some (decideCase (observed f) f.agreed f.lawfulClause)
  else none

theorem measured (f n) : burden f = n ∧ 0 < n ↔ f.after+n=f.before ∧ 0<n := by
  unfold burden
  omega

theorem income (f : File) (x y) : conclusion {f with before:=x,after:=y}=conclusion f := rfl

theorem result_iff (f r) :
    conclusion f = some r ↔ Ready (observed f) ∧
      Follows (observed f) f.agreed f.lawfulClause r := by
  simp only [conclusion,←ready_iff,←decides]
  split <;> simp_all

def liberty (f : File) : Option Bool :=
  match conclusion f with
  | some .noAgreement => f.othersRespected
  | _ => none

theorem free (f) : liberty f=some true ↔
    Ready (observed f) ∧ f.agreed=false ∧ f.othersRespected=some true := by
  have eq : liberty f=some true ↔ conclusion f=some .noAgreement ∧ f.othersRespected=some true := by
    cases h : conclusion f with
    | none => simp [liberty,h]
    | some r => cases r <;> simp [liberty,h]
  rw [eq,result_iff]
  simp [Follows,and_assoc]

theorem breach_iff (f) (b : Bond) :
    conclusion f = some (.applies b .violation) ↔
    Ready (observed f) ∧ f.agreed=true ∧ f.lawfulClause=true ∧
    b=restraint f.page.terms ∧ Infringement f.page := by
  rw [result_iff]
  have g : Infringement (observed f) ↔ Infringement f.page := by
    unfold Infringement
    simp only [observed,List.mem_filter,decide_eq_true_eq]
    exact exists_congr fun e =>
      ⟨fun ⟨m,a,b,c,d,g,h⟩ => ⟨m.1,a,b,c,d,g,h⟩,
       fun ⟨m,a,b,c,d,g,h⟩ => ⟨⟨m,h⟩,a,b,c,d,g,h⟩⟩
  have o : (observed f).terms = f.page.terms := rfl
  simp only [Follows,Correct,g,o]



def continueDuty (f : File) (r : Outstanding.Request) :=
  match conclusion f with
  | some (.applies b .stillRunning) =>
    b.deal == r.deal && b.key == r.key && b.matches r.body
  | _ => false

def Pending (f : File) (r : Outstanding.Request) : Prop :=
  Ready (observed f) ∧ f.agreed=true ∧ f.lawfulClause=true ∧
  Correct (observed f) .stillRunning ∧
  f.page.terms.deal=r.deal ∧ f.page.terms.key=r.key ∧
  r.body.byWhom=f.page.terms.incumbent ∧ r.body.against=f.page.terms.operator ∧
  r.body.conduct=.abstain ∧ r.body.object=.shop f.page.terms.street f.page.terms.kind ∧
  r.body.quantity=1

theorem continues (f r) : continueDuty f r = true ↔ Pending f r := by
  have k : continueDuty f r = true ↔
      ∃ b, conclusion f=some (.applies b .stillRunning) ∧
        b.deal=r.deal ∧ b.key=r.key ∧ b.matches r.body=true := by
    cases h : conclusion f with
    | none => simp [continueDuty,h]
    | some z =>
      cases z with
      | applies b s => cases s <;> simp [continueDuty,h,and_assoc]
      | _ => simp [continueDuty,h]
  rw [k]
  simp only [result_iff,Follows]
  constructor
  · rintro ⟨b,⟨u,a,l,rfl,c⟩,d,i,e⟩
    exact ⟨u,a,l,c,d,i,(forbid_iff ..).mp e⟩
  rintro ⟨u,a,l,c,d,i,e⟩
  exact ⟨_,⟨u,a,l,rfl,c⟩,d,i,(forbid_iff ..).mpr e⟩

end Dogma.Shop.Liberty
