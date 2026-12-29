import Dogma.ReplaceSpot
set_option autoImplicit false
namespace Dogma.Injury.Replace

inductive Method where | deals | spotOnly | rest deriving Repr, DecidableEq
inductive Access where
  | absent
  | uncertain
  | agreed (d : NewDeal)
  deriving Repr, DecidableEq
structure Request where
  reading : Reading
  time : Timing
  context : Context
  plan : Method
  pool : Pool
  deriving DecidableEq, Repr

structure Report where
  replaced : Nat
  indexed : Nat
  uncovered : Nat
  additional : Nat
  via : Option Index
  deriving DecidableEq, Repr

def calculate (r : Request) (c : Contract) (qty money : Nat) (x : Option Index) : Report :=
  match x with
  | none => ⟨qty,0,c.duty.units-qty,gap .buyer (qty*c.each) money 0,none⟩
  | some i =>
    let rest := c.duty.units-qty
    ⟨qty,rest,0,sum r.pool c.each qty money rest i.price i.costs,some i⟩
theorem conservation (r) (c : Contract) (q x i) (h : q≤c.duty.units) :
    let z := calculate r c q x i
    z.replaced+z.indexed+z.uncovered=c.duty.units := by
  cases i <;> simp [calculate] <;> omega

def isolated (r : Request) (c : Contract) (u s : Moment) (a : Access) : Option (Nat × Nat) :=
  match a with
  | .absent =>
      if marketAvailable r.context c then some (0,0) else none
  | .uncertain => none
  | .agreed d =>
      if test c && r.plan != Method.spotOnly && alternative r.time c d u s then
        some (d.qty,d.qty*d.each) else none

theorem covers (r c u s a q p) : isolated r c u s a=some (q,p) ↔
    (a=.absent ∧ marketAvailable r.context c=true ∧ q=0 ∧ p=0) ∨
    (∃ d, a=.agreed d ∧ test c=true ∧ r.plan≠.spotOnly ∧
       alternative r.time c d u s=true ∧ q=d.qty ∧ p=d.qty*d.each) := by
  cases a with
  | absent =>
    simp [isolated,Defects.if_result,and_assoc]
    exact fun _ => and_congr eq_comm eq_comm
  | uncertain => simp [isolated]
  | agreed d =>
    simp [isolated,Defects.if_result,and_assoc]
    exact fun _ _ _ => and_congr eq_comm eq_comm

def useMarket (r : Request) (c : Contract) (q : Nat) :=
  r.plan != .deals && decide (q<c.duty.units)

def run (r : Request) (c : Contract) (u s : Moment) (a : Access) (qs : List Spot) (b : Option Elsewhere) :=
  if supported r.reading c && history c u s then
    match isolated r c u s a with
    | none => []
    | some (q,p) =>
      if useMarket r c q then
        (current c s qs b).map fun i => calculate r c q p (some i)
      else [calculate r c q p none]
  else []
def justified (r : Request) (c : Contract) (u s : Moment) (a : Access)
    (qs : List Spot) (b : Option Elsewhere) (z : Report) :=
  supported r.reading c=true ∧ history c u s=true ∧
    ∃ q p, isolated r c u s a=some (q,p) ∧
      ((useMarket r c q=false ∧ z=calculate r c q p none) ∨
       (useMarket r c q=true ∧ ∃ i ∈ current c s qs b, calculate r c q p (some i)=z))

theorem run_iff (r c u s a qs b z) : z ∈ run r c u s a qs b ↔ justified r c u s a qs b z := by
  unfold justified
  simp only [run,Price.on,Bool.and_eq_true,and_assoc]
  cases h : isolated r c u s a with
  | none => simp
  | some d =>
    rcases d with ⟨q,p⟩
    simp only [Option.some.injEq,Prod.mk.injEq]
    have existsP (f : Nat → Nat → Prop) :
        (∃ α β, (q=α ∧ p=β) ∧ f α β) ↔ f q p := by
      constructor
      · rintro ⟨α,β,⟨rfl,rfl⟩,k⟩; exact k
      exact fun k => ⟨q,p,⟨rfl,rfl⟩,k⟩
    rw [existsP]
    cases useMarket r c q <;> simp [List.mem_map]

theorem lifetime (r c u s a qs b z) (h : z ∈ run r c u s a qs b) :
    c.venue.born.through c.stopped=true ∧
    ∀ d, c.incident=some d → c.venue.born.through d=true ∧ d.through c.stopped=true := by
  obtain ⟨_,p,_⟩ := (run_iff ..).mp h
  obtain ⟨i,j,_⟩ := (chronology ..).mp p
  exact ⟨i,j⟩

theorem causal (r c u s a qs b z) (context : r.context=.full)
    (h : z ∈ run r c u s a qs b) : c.early=true ∧ c.caused=.yes ∧
    ∃ d, c.incident=some d ∧ c.venue.born.through d=true ∧ d.through c.stopped=true := by
  obtain ⟨_,_,q,p,w,_⟩ := (run_iff ..).mp h
  rw [← origin]
  rcases (covers ..).mp w with ⟨_,m,_⟩|⟨_,_,t,_⟩
  · simpa [marketAvailable,context] using m
  exact t

theorem noDuplicate (r c u s a qs b z) (h : z ∈ run r c u s a qs b) :
    z.replaced+z.indexed+z.uncovered=c.duty.units := by
  obtain ⟨_,_,q,p,initial,t⟩ := (run_iff ..).mp h
  have l : q≤c.duty.units := by
    rcases (covers ..).mp initial with ⟨_,_,rfl,_⟩|⟨d,_,_,_,e,rfl,_⟩
    · exact Nat.zero_le _
    exact ((concrete ..).mp e).2.2.2.2.2.2.2.1
  rcases t with ⟨_,rfl⟩|⟨_,i,_,rfl⟩
  · exact conservation r c q p none l
  exact conservation r c q p (some i) l
theorem exclusive (r c u s d qs b) (h : r.plan=.spotOnly) :
    run r c u s (.agreed d) qs b=[] := by
  simp [run,isolated,h]
theorem unit (r) (c : Contract) (u s) (d : NewDeal) (qs b) (h : d.qty=c.duty.units) (z)
    (p : z ∈ run r c u s (.agreed d) qs b) : z.indexed=0 := by
  obtain ⟨_,_,q,m,i,k⟩ := (run_iff ..).mp p
  simp [isolated,Defects.if_result] at i
  obtain ⟨_,rfl,rfl⟩ := i
  rcases k with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> simp [calculate,h]
theorem viaPlace (r c u s a qs b z i) (h : z ∈ run r c u s a qs b) (v : z.via=some i) :
    Venue.Legal .quote .all false c.venue i.atPlace ∧
    (i.atPlace,some i) ∈ bySite c s qs b := by
  obtain ⟨_,_,q,p,_,e⟩ := (run_iff ..).mp h
  rcases e with ⟨_,rfl⟩ | ⟨_,j,m,rfl⟩
  · cases v
  change some j=some i at v
  obtain rfl := Option.some.inj v
  have g := currentOrigin _ _ _ _ _ m
  exact ⟨g.1,(bySite_iff ..).mpr g⟩

end Dogma.Injury.Replace
