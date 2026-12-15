/- Encadenamiento de las palabras finitas. Las listas se leen con
   la fecha más reciente primero. El inicio es la primera visita M. -/
import RutasIntermedias
namespace Franjas.Intermedias
set_option maxHeartbeats 30000000

structure Fecha where
  ocho : Bool
  visita : Bool
  baja : Bool

def Ocupada : List Fecha → Bool
  | [] => true
  | f::_ => f.visita

def Ahorro : List Fecha → Bool
  | [] => false
  | f::r => Ahorro r || (!Ocupada r && f.visita && f.ocho && f.baja)

def arista (o : Bool) (u v : Nat) : Bool :=
  arcos.any fun (i,j,p) => u==i && v==j && p.length==(if o then 8 else 11)

def alcanza : List Fecha → Nat → Prop
  | [],v => v=0
  | f::r,v => (v==0 || v==3 || v==4)=f.visita ∧
      (v=4 → f.ocho=true ∧ f.baja=true) ∧
      ∃ u, alcanza r u ∧ arista f.ocho u v=true

def Base (r : List Fecha) :=
  (Ocupada r=true → alcanza r 0) ∧
  (Ocupada r=false → alcanza r 1 ∧ alcanza r 2 ∧ alcanza r 5)

def Extra (r : List Fecha) :=
  (Ocupada r=true → alcanza r 3 ∨ alcanza r 4) ∧
  (Ocupada r=false → alcanza r 6)

theorem enlaces (o : Bool) :
    (arista o 0 0 ∧ arista o (if o then 1 else 2) 0) ∧
    (∀ i∈[0,2], ∀ j∈[1,2,5], arista o i j) ∧
    (∀ i∈[3,4,6], arista o i 3 ∧ arista o i 6) ∧
    arista true 5 4 := by
  cases o <;> simp only [List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] <;> decide +kernel

theorem encadenar (r : List Fecha) : Base r ∧ (Ahorro r=true → Extra r) := by
  induction r with
  | nil =>
    simp [Base,Ocupada,alcanza,Ahorro]
  | cons f r ih =>
    obtain ⟨⟨a,b⟩,e⟩ := ih
    obtain ⟨⟨u,v⟩,w,z,t⟩ := enlaces f.ocho
    constructor
    · constructor
      · intro l
        refine ⟨l.symm,by simp,?_⟩
        cases h : Ocupada r with
        | false =>
          obtain ⟨d,g,_⟩ := b h
          exact ⟨_,by cases f.ocho <;> simp [d,g],v⟩
        | true => exact ⟨_,a h,u⟩
      · intro l
        have y (j : Nat) (p : j∈[1,2,5]) : alcanza (f::r) j := by
          have c : (j==0 || j==3 || j==4)=false ∧ j≠4 := by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at p
            rcases p with rfl|rfl|rfl <;> decide
          refine ⟨c.1.trans l.symm,fun q => (c.2 q).elim,?_⟩
          cases h : Ocupada r with
          | false => exact ⟨_,(b h).2.1,w _ (by simp) j p⟩
          | true => exact ⟨_,a h,w _ (by simp) j p⟩
        exact ⟨y 1 (by simp),y 2 (by simp),y 5 (by simp)⟩
    intro m
    by_cases k : Ahorro r=true
    · obtain ⟨i,g,d⟩ : ∃ i∈[3,4,6], alcanza r i := by
        cases h : Ocupada r with
        | false => exact ⟨6,by simp,(e k).2 h⟩
        | true =>
          rcases (e k).1 h with x|x
          · exact ⟨3,by simp,x⟩
          · exact ⟨4,by simp,x⟩
      exact ⟨fun h => .inl ⟨h.symm,by simp,_,d,(z i g).1⟩,
        fun h => ⟨h.symm,by simp,_,d,(z i g).2⟩⟩
    have h : Ocupada r=false ∧ f.visita=true ∧ f.ocho=true ∧ f.baja=true := by
      simpa [Ahorro,k,and_assoc] using m
    refine ⟨fun _ => .inr ⟨h.2.1.symm,fun _ => h.2.2,5,(b h.1).2.2,?_⟩,?_⟩
    · rw [h.2.2.1]; exact t
    · simp [Ocupada,h.2.1]

#print axioms enlaces
#print axioms encadenar
end Franjas.Intermedias
