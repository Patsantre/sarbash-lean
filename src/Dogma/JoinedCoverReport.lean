import Dogma.JoinedCoverReach
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal




structure Row where
  plan : Plan
  history : Conclusion
  face : Option Nat
  atClose : Option Nat
  broad : Nat
  withinClaim : Option Nat
  entireBalance : Option Nat

def row (f : Events) (x : Option Inquiry) (p : Plan) (y : Conclusion) : Row :=
  ⟨p,y,Backing.capacity (document f y),current f p y,beyond y,
    collectible f p y x,extended f p y x⟩

structure Report where
  old : Opinion
  inquiry : Status
  rows : List Row

def study (b : File) (x : Option Inquiry) : Report :=
  let prev := evaluate b
  ⟨prev,status b.original x,prev.decisions.map fun t => row b.original x t.1 t.2⟩

def answer (b : File) (x : Option Inquiry) (p : Plan) :=
  (Trial.select b p).map (row b.original x p)

theorem previous (b x) : (study b x).old = evaluate b ∧
    (study b x).rows.map (fun y => (y.plan,y.history)) = (evaluate b).decisions := by
  refine ⟨rfl,?_⟩
  simp [study,row,List.map_map,Function.comp_def]

theorem included (b x z) :
    z ∈ (study b x).rows ↔
    (z.plan,z.history) ∈ (evaluate b).decisions ∧ row b.original x z.plan z.history = z := by
  simp only [study,List.mem_map]
  constructor
  · rintro ⟨⟨p,y⟩,m,rfl⟩
    exact ⟨m,rfl⟩
  · rintro ⟨m,r⟩
    exact ⟨(z.plan,z.history),m,r⟩

theorem sameAnswer (b x p z) :
    answer b x p = some z ↔ z ∈ (study b x).rows ∧ z.plan = p := by
  rw [answer,Option.map_eq_some',included]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨(Trial.select_iff ..).mp h,rfl⟩,rfl⟩
  · rintro ⟨⟨m,e⟩,rfl⟩
    exact ⟨_,(Trial.select_iff ..).mpr m,e⟩

def according (f : Events) (x : Option Inquiry) (n : Nat) : Option Nat :=
  match x with
  | none => none
  | some a =>
    if a.caseId = ticket f then
      if a.personal = .expiryPleadedBySurety ∨ a.borrowed = .expiryPleadedBySurety
      then some 0 else some n
    else none

theorem resolved (b p y x) (h : (p,y) ∈ (evaluate b).decisions) :
    collectible b.original p y x = according b.original x y.preserved ∧
    extended b.original p y x = according b.original x (beyond y) := by
  cases x with
  | none => exact ⟨rfl,rfl⟩
  | some a =>
    by_cases g : a.caseId = ticket b.original
    · by_cases q : a.personal = .expiryPleadedBySurety ∨ a.borrowed = .expiryPleadedBySurety
      · have nq : ¬Unopposed a := by
          rintro ⟨r,s⟩
          exact q.elim r s
        simp only [according,if_pos g,if_pos q]
        exact ⟨(rightAmount b p y a h _).mpr ⟨g,Or.inr ⟨nq,rfl⟩⟩,
          (whole_iff b p y a _ h).mpr ⟨g,Or.inr ⟨nq,rfl⟩⟩⟩
      · have u : Unopposed a := ⟨fun r => q (.inl r),fun s => q (.inr s)⟩
        simp only [according,if_pos g,if_neg q]
        exact ⟨(rightAmount b p y a h _).mpr ⟨g,Or.inl ⟨u,rfl⟩⟩,
          (whole_iff b p y a _ h).mpr ⟨g,Or.inl ⟨u,rfl⟩⟩⟩
    · simp [collectible,extended,according,g]

def Supported (b : File) (x : Option Inquiry) (z : Row) :=
  let f := b.original
  let y := z.history
  Regular b ∧ f.other.noBar.allows z.plan.noBar = true ∧ Valid b z.plan y ∧
    z.face = some (min f.security.limit y.written) ∧
    z.atClose = some (min (afterSetoff f z.plan y) y.written) ∧
    (f.InTime → z.broad = y.secondPart.balance.secured) ∧
    (¬ f.InTime → z.broad = 0) ∧
    z.withinClaim = according f x y.preserved ∧ z.entireBalance = according f x z.broad

theorem criterion (b x z) : z ∈ (study b x).rows ↔ Supported b x z := by
  rw [included]
  constructor
  · rintro ⟨m,e⟩
    have g := (run_iff ..).mp m
    obtain ⟨d,k⟩ := adjusted _ _ _ m
    have u := bothLimits _ _ _ m
    have v := resolved _ _ _ x m
    conv => rhs; rw [← e]
    exact ⟨g.1,g.2.1,g.2.2,(compatible _ _ _ m).1,d.trans (congrArg some k),
      fun h => (u.1 h).2,fun h => (u.2 h).2,v⟩
  · rcases z with ⟨p,y,c,d,r,m,n⟩
    rintro ⟨g,a,t,c0,d0,e,j,m0,n0⟩
    have h : (p,y) ∈ (evaluate b).decisions := (run_iff ..).mpr ⟨g,a,t⟩
    have u := bothLimits _ _ _ h
    have q : beyond y = r := by
      by_cases w : b.original.InTime
      · exact (u.1 w).2.trans (e w).symm
      · exact (u.2 w).2.trans (j w).symm
    obtain ⟨k,l⟩ := adjusted _ _ _ h
    obtain ⟨i1,i2⟩ := resolved _ _ _ x h
    refine ⟨h,?_⟩
    dsimp only at c0 d0 m0 n0
    simp only [row,document,(compatible b p y h).1,c0,d0,m0,n0,k,l,i1,i2,q]

end Dogma.Joined.Payments.Backstop
