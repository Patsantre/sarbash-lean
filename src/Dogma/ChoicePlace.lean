import Dogma.SelectedFailure


set_option autoImplicit false
namespace Dogma.Venue.Bank.Selection
open Path (bearer exposure)

def consistent (c : Case) (b : Service) :=
  (offices c).all (fun y => y.institution != b.institution ||
    y.clientAccount != b.clientAccount || (y.client==b.client && y.chosenBy==b.chosenBy))

def Consistent (c : Case) (b : Service) :=
  ∀ y∈offices c, y.institution=b.institution →
    y.clientAccount=b.clientAccount → y.client=b.client ∧ y.chosenBy=b.chosenBy

theorem consistent_iff (c b) : consistent c b=true ↔ Consistent c b := by
  simp only [consistent,Consistent,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h y m i j
    rcases h y m with (g|g)|g
    · exact False.elim (g i)
    · exact False.elim (g j)
    · exact g
  · intro h y m
    by_cases g : y.institution=b.institution
    · by_cases j : y.clientAccount=b.clientAccount
      · exact .inr (h y m g j)
      · exact .inl (.inr j)
    · exact .inl (.inl g)

def picked (c : Case) (b : Service) :=
  Foreign.cashBond c.claim && decide (b∈offices c) && consistent c b &&
    serves .explanation c.claim.creditor b &&
    b.chosenBy==c.claim.creditor && b.chosenBy != c.claim.debtor

def Chosen (c : Case) (b : Service) :=
  Foreign.cashBond c.claim=true ∧ b∈offices c ∧ Consistent c b ∧
    serves .explanation c.claim.creditor b=true ∧
    b.chosenBy=c.claim.creditor ∧ b.chosenBy≠c.claim.debtor

theorem selected (c b) : picked c b=true ↔ Chosen c b := by
  simp [picked,Chosen,consistent_iff,and_assoc]

inductive Approach where
  | choice
  | confirmedPlace
  deriving Repr, DecidableEq

def allocate (v : Approach) (c : Case) (b : Service) :=
  if picked c b then
    match v with
    | .choice => some c.claim.creditor
    | .confirmedPlace => bearer c b
  else none

theorem allocation (v c b a) : allocate v c b=some a ↔
    Chosen c b ∧ a=c.claim.creditor ∧ (v=.confirmedPlace → Match c b) := by
  cases h : picked c b
  · simp [allocate,h,←selected]
  · have k := (selected ..).mp h
    obtain ⟨_,_,_,_,p,r⟩ := (selected ..).mp h
    cases v
    · simp [allocate,h,k,eq_comm]
    · simp only [allocate,h,if_true,Path.selection,k,true_and,imp_self,true_implies]
      exact ⟨fun ⟨m,_,_,j⟩ => ⟨j,m⟩,fun ⟨j,m⟩ => ⟨m,p,r,j⟩⟩

theorem independent (c d : Case) (b : Service) (h : c.claim=d.claim) (i : offices c=offices d) :
    allocate .choice c b=allocate .choice d b := by
  simp [allocate,picked,consistent,i,h]

theorem atBank (c b p) (h : allocate .confirmedPlace c b=some p) :
    allocate .choice c b=some p ∧ Legal .explanation .all false c b.site := by
  obtain ⟨k,m,y⟩ := (allocation ..).mp h
  exact ⟨(allocation ..).mpr ⟨k,m,by simp⟩,(y rfl).2.2.2⟩

def frozen (f : Path.File) (t : Moment) (d : Option (Item Path.Failure))
    (r : Option Path.Recovery) :=
  if consistent f.c f.order.what.destination then exposure f t d r else none

theorem numerical (f t d r p n) : frozen f t d r=some (p,n) ↔
    Consistent f.c f.order.what.destination ∧ exposure f t d r=some (p,n) := by
  cases h : consistent f.c f.order.what.destination <;> simp [frozen,h,←consistent_iff]

theorem connected (f t d r p n) (h : frozen f t d r=some (p,n)) :
    allocate .choice f.c f.order.what.destination=some p ∧
    allocate .confirmedPlace f.c f.order.what.destination=some p := by
  obtain ⟨g,y⟩ := (numerical ..).mp h
  obtain ⟨u,_,_,_x,o,_⟩ := Path.residual _ _ _ _ _ _ y
  obtain ⟨_,_,_,_,_,_,_,m,j,k,_⟩ := (Path.valid ..).mp ((Path.ledger ..).mp o).1
  have w : Chosen f.c f.order.what.destination :=
    ⟨(monetary _ _ m).1,m.2.1,g,m.2.2.1,j,k⟩
  have z := (allocation .confirmedPlace f.c f.order.what.destination p).mpr ⟨w,u,fun _ => m⟩
  exact ⟨(atBank _ _ _ z).1,z⟩
end Dogma.Venue.Bank.Selection
