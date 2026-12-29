import Dogma.MixedCredits




set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Opportunity
inductive Measure where | discretion | limited deriving Repr, DecidableEq
structure Matter where
  file : Fault.File
  loss : Loss
  evaluated : Moment
  court : Moment
  reasonable : Bool
  skipped : Bool
  preventable : Nat
  before : Bool
  blame : Evidence
  deriving Repr, DecidableEq

def facts (x : Matter) : Facts :=
  ⟨true,false,.no,false,x.reasonable,x.skipped,decide (0<x.preventable),x.before⟩
def dossier (x : Matter) : Hearing :=
  ⟨x.file,x.loss,⟨x.file.breach,x.loss,x.evaluated,facts x,.no,x.blame,none⟩,x.court⟩
def limit (r : Measure) (x : Matter) : Limits :=
  ⟨none,if r=.limited then some x.preventable else none⟩
def correction (n : Nat) : Cut := ⟨0,n,0,0,0⟩
def choice (v : Policy) (x : Matter) (k : Bool) :=
  x.reasonable && x.skipped && decide (0<x.preventable) && (v.omitted==Omission.objective || k)
def decides (v r) (x : Matter) (n) :=
  if x.preventable≤x.loss.units then verdict v (dossier x) (limit r x) (correction n)
  else []

def Feasible (v : Policy) (r : Measure) (x : Matter) (k : Bool) (n : Nat) :=
  x.preventable≤x.loss.units ∧ Foundation (dossier x) ∧ x.blame.allows k=true ∧
  n≤x.loss.units ∧ (n=0 ∨ choice v x k=true) ∧ (r=.limited → n≤x.preventable)

theorem opened (x v k) : choice v x k=true ↔
    x.reasonable=true ∧ x.skipped=true ∧ 0<x.preventable ∧
      (v.omitted=.objective ∨ k=true) := by simp [choice,and_assoc]

theorem single (x e) : Witness (dossier x) e ↔
    Foundation (dossier x) ∧ e.breach=false ∧ e.growth=false ∧ x.blame.allows e.omission=true := by
  simp [Witness,dossier,facts,Evidence.allows]

theorem ruling (r) (x : Matter) (n b) (k : 0<x.loss.units) :
    DivisionOf ⟨.neither,false,b⟩ (limit r x) x.loss.units (correction n) ↔
    n≤x.loss.units ∧ (n=0 ∨ b=true) ∧ (r=.limited → n≤x.preventable) := by
  cases r <;> simp [DivisionOf,Fraction,limit,correction,removed,covered,k,and_assoc,
    and_left_comm,and_comm]

theorem court (v r x n e q) :
    (e,q)∈decides v r x n ↔
    Feasible v r x e.omission n ∧ e.breach=false ∧ e.growth=false ∧
      q=⟨.neither,false,choice v x e.omission⟩ := by
  by_cases p : x.preventable≤x.loss.units
  · have m : powers v (byRisk (dossier x)) (dossier x).assessment.facts e=
        ⟨.neither,false,choice v x e.omission⟩ := by
      simp [powers,dossier,facts,joint,choice]
    rw [decides,if_pos p,permits,single,m]
    constructor
    · rintro ⟨⟨a,c,d,g⟩,rfl,w⟩
      have j : 0<x.loss.units := a.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2
      obtain ⟨i,y,z⟩ := (ruling r x n _ j).mp w
      exact ⟨⟨p,a,g,i,y,z⟩,c,d,rfl⟩
    rintro ⟨⟨_,a,g,i,y,z⟩,c,d,rfl⟩
    have j : 0<x.loss.units := a.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2
    exact ⟨⟨a,c,d,g⟩,rfl,(ruling r x n _ j).mpr ⟨i,y,z⟩⟩
  simp [decides,Feasible,p]

def values (v r) (x : Matter) :=
  (throughZero x.loss.units).filter fun n => !(decides v r x n).isEmpty

theorem all (v r x n) : n∈values v r x ↔ ∃ k,Feasible v r x k n := by
  have law (ys : List (Episodes × Powers)) :
      (!ys.isEmpty)=true ↔ ∃ e q,(e,q)∈ys := by
    cases ys with
    | nil => simp [List.isEmpty]
    | cons y ys =>
      rcases y with ⟨e,q⟩
      exact ⟨fun _ => ⟨e,q,.head _⟩,fun _ => rfl⟩
  simp only [values,List.mem_filter,throughZero_iff,law,court]
  constructor
  · rintro ⟨_,e,q,h,_⟩;exact ⟨_,h⟩
  rintro ⟨k,h⟩
  exact ⟨h.2.2.2.1,⟨false,false,k⟩,_,h,rfl,rfl,rfl⟩

def collect (v r) (x : Matter) (n t ys) :=
  if x.preventable≤x.loss.units then
    Money.collect v (dossier x) (limit r x) (correction n) t ys else []

theorem money (v r x n t ys e q z) :
    (e,q,z)∈collect v r x n t ys ↔
    (e,q)∈decides v r x n ∧ Money.Admissible (dossier x) t ys ∧
    let paid := volume (Money.debt (dossier x)) t ys
    z=⟨n,x.loss.units-n-paid,paid-(x.loss.units-n)⟩ := by
  by_cases k : x.preventable≤x.loss.units
  · rw [collect,if_pos k,Money.record,decides,if_pos k,permits]
    simp only [←received_iff]
    have eq (p) (u : n≤x.loss.units) : Money.amount (dossier x) (correction n) p=
        ⟨n,x.loss.units-n-p,p-(x.loss.units-n)⟩ := by
      simp [Money.amount,dossier,account,correction,remainder,removed,covered];omega
    have b (i : DivisionOf q (limit r x) (dossier x).loss.units (correction n)) :
        n≤x.loss.units := by
      have w := (reconciliation _ _ _ _ i).2.2.1
      simp [removed,covered,correction,dossier] at w
      omega
    constructor
    · rintro ⟨a,u,p,i,_,rfl,rfl⟩
      exact ⟨⟨u,p,i⟩,a,eq _ (b i)⟩
    rintro ⟨⟨u,p,i⟩,a,rfl⟩
    exact ⟨a,u,p,i,_,rfl,eq _ (b i)⟩
  simp [collect,decides,k]
end Dogma.Redress.Shared.Division.Opportunity
