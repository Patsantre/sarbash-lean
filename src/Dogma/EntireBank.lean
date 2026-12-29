import Dogma.ChoicePlace


set_option autoImplicit false
namespace Dogma.Venue.Bank.Selection

def exclusive (complete : Bool) (c : Case) (b : Service) :=
  complete && (offices c).all (fun y => y.institution != b.institution ||
    y.client != c.claim.creditor || y.chosenBy==c.claim.creditor)

def Exclusive (complete : Bool) (c : Case) (b : Service) :=
  complete=true ∧ ∀ y∈offices c,y.institution=b.institution →
    y.client=c.claim.creditor → y.chosenBy=c.claim.creditor

theorem exclusive_iff (k c b) : exclusive k c b=true ↔ Exclusive k c b := by
  simp only [exclusive,Exclusive,Bool.and_eq_true,List.all_eq_true,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h y u i j
    rcases h y u with (g|g)|g
    · exact False.elim (g i)
    · exact False.elim (g j)
    · exact g
  · intro h y m
    by_cases g : y.institution=b.institution
    · by_cases j : y.client=c.claim.creditor
      · exact .inr (h y m g j)
      · exact .inl (.inr j)
    · exact .inl (.inl g)

def institution (k : Bool) (v : Approach) (c : Case) (b : Service) :=
  if exclusive k c b then allocate v c b else none

theorem basis (k v c b p) : institution k v c b=some p ↔
    Exclusive k c b ∧ Chosen c b ∧ p=c.claim.creditor ∧
      (v=.confirmedPlace → Match c b) := by
  cases h : exclusive k c b <;> simp [institution,h,←exclusive_iff,allocation]

theorem nobodyElse (k v c b p) (h : institution k v c b=some p)
    (y : Service) (m : y∈offices c) (i : y.institution=b.institution) (u : y.client=p) :
    y.chosenBy=p ∧ y.chosenBy≠c.claim.debtor := by
  obtain ⟨⟨_,g⟩,⟨_,_,_,_,a,n⟩,e,_⟩ := (basis ..).mp h
  have l := g y m i (u.trans e)
  exact ⟨l.trans e.symm,fun w => n (a.trans (l.symm.trans w))⟩

theorem sameBank (k : Bool) (c d : Case) (b : Service)
    (h : c.claim=d.claim) (i : offices c=offices d) :
    institution k .choice c b=institution k .choice d b := by
  simp [institution,exclusive,independent _ _ b h i,h,i]

def value (k : Bool) (f : Path.File) (t : Moment) (d : Option (Item Path.Failure))
    (r : Option Path.Recovery) :=
  if exclusive k f.c f.order.what.destination then frozen f t d r else none

theorem value_iff (k f t d r p n) : value k f t d r=some (p,n) ↔
    Exclusive k f.c f.order.what.destination ∧ frozen f t d r=some (p,n) := by
  cases h : exclusive k f.c f.order.what.destination <;> simp [value,h,←exclusive_iff]

theorem parties (k f t d r p n) (h : value k f t d r=some (p,n)) :
    institution k .choice f.c f.order.what.destination=some p ∧
    institution k .confirmedPlace f.c f.order.what.destination=some p := by
  obtain ⟨q,x⟩ := (value_iff ..).mp h
  simp only [institution,(exclusive_iff ..).mpr q,if_true]
  exact connected _ _ _ _ _ _ x
end Dogma.Venue.Bank.Selection
