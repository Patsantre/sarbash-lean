import Dogma.OneRightFrame



set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight.Common
open AssetReturn (options options_iff)

def side (f : File) (first : Bool) := if first then f.first else f.second

def possible (e : Evidence) (f : File) (first : Bool) (a : Report) :=
  e.options.any fun same => (options f.first.property).any fun x =>
    (options f.second.property).any fun y => joins f same x y &&
    (options (side f first).related).any (fun r => ((if first then x else y) && r)==a.applies)

def Enough (e : Evidence) (f : File) (first : Bool) (a : Report) :=
  ∃ same x y, e.allows same=true ∧ Can f.first.property x ∧ Can f.second.property y ∧
    (same=true → f.first.link.main.object=f.second.link.main.object ∧ x=y) ∧
    ∃ r, Can (side f first).related r ∧ ((if first then x else y) && r)=a.applies

theorem possible_iff (e f first a) : possible e f first a=true ↔ Enough e f first a := by
  simp only [possible,Enough,Can,List.any_eq_true,Evidence.option_iff,
    options_iff,Bool.and_eq_true,joins_iff,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨s,h,x,p,y,q,u⟩
    exact ⟨s,x,y,h,p,q,u⟩
  rintro ⟨s,x,y,h,p,q,u⟩
  exact ⟨s,h,x,p,y,q,u⟩

def provisional (v : Reading) (e : Evidence) (f : File) (first : Bool) :=
  let g := current f
  if aligned g then (line v (request g (side f first))).filter (possible e f first) else []

theorem provisional_iff (v e f first a) :
    a ∈ provisional v e f first ↔ Frame (current f) ∧
      Law v (request (current f) (side f first)) a ∧ Enough e f first a := by
  by_cases h : Frame (current f)
  · simp [provisional,(aligned_iff ..).mpr h,h,List.mem_filter,line_iff,possible_iff]
  · have k : aligned (current f) ≠ true := mt (aligned_iff ..).mp h
    simp [provisional,k,h]

theorem projections (v e f a b) : (a,b) ∈ together v e f ↔
    a ∈ provisional v e f true ∧ b ∈ provisional v e f false ∧ CommonFacts e f a b := by
  rw [pair_iff,provisional_iff,provisional_iff]
  constructor
  · rintro ⟨frame,one,two,common⟩
    obtain ⟨s,x,y,u,k,l,link,p,q⟩ := common
    exact ⟨⟨frame,one,s,x,y,u,k,l,link,p⟩,⟨frame,two,s,x,y,u,k,l,link,q⟩,s,x,y,u,k,l,link,p,q⟩
  rintro ⟨⟨frame,one,_⟩,⟨_,two,_⟩,common⟩
  exact ⟨frame,one,two,common⟩

def view (v : Reading) (e : Evidence) (f : File) :=
  (provisional v e f true,provisional v e f false,together v e f)

theorem stable (v e f xs)
    (h : ∀ a ∈ xs, a.act.time.through f.cut=false) :
    view v e {f with rows:=f.rows++xs}=view v e f := by
  simp only [view,provisional,together,samePast f xs h]
  rfl

end Dogma.Backing.Return.RetainedRight.Common
