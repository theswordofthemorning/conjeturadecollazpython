/- Proyección a k y supresión de las dos clases contenidas. -/
import FamiliasTercero
namespace ClasesTercero
open DosTrasRacha CuatroPares FilaTercero TablaTercero FamiliasTercero

abbrev Codigo := Nat × Nat

def codigos (u r : Nat) (L : List Fila) : List Codigo :=
  L.map fun f => (u*f.base+r,u*f.M)

def completa := codigos 8 0 cinco ++ codigos 8 2 siete ++ codigos 32 15 dos
def clases := completa.filter fun c => c.1 != 5822144 && c.1 != 18293362

def Visita (k : Nat) (l : List Codigo) := ∃ c ∈ l, ∃ x, k=c.1+c.2*x

theorem codigo {k u r : Nat} {l : List Fila} :
    Visita k (codigos u r l) ↔ ∃ t A j, k=u*t+r ∧ Clase t A j l := by
  constructor
  · rintro ⟨c,h,x,v⟩
    obtain ⟨f,b,rfl⟩ := List.mem_map.mp h
    refine ⟨f.base+f.M*x,81*(f.indice+f.P*x)+20,f.n+4,?_,f,b,rfl,x,rfl,rfl⟩
    dsimp at v
    rw [Nat.mul_add,← Nat.mul_assoc u f.M]
    omega
  rintro ⟨t,A,j,rfl,f,h,rfl,x,rfl,rfl⟩
  refine ⟨(u*f.base+r,u*f.M),List.mem_map.mpr ⟨f,h,rfl⟩,x,?_⟩
  dsimp
  rw [Nat.mul_add,← Nat.mul_assoc u f.M]
  omega

theorem union {k : Nat} {p q : List Codigo} :
    Visita k (p++q) ↔ Visita k p ∨ Visita k q := by
  constructor
  · rintro ⟨c,h,w⟩
    rcases List.mem_append.mp h with x|x
    · exact Or.inl ⟨c,x,w⟩
    exact Or.inr ⟨c,x,w⟩
  rintro (⟨c,h,w⟩|⟨c,h,w⟩)
  · exact ⟨c,List.mem_append_left _ h,w⟩
  exact ⟨c,List.mem_append_right _ h,w⟩

theorem todas {k s F : Nat} (g : 0<k) (e : Rama k s F) :
    Visita k completa ↔ ∃ A j, Nueva k A s j ∧ j≤24 := by
  unfold completa
  rw [union,union,codigo,codigo,codigo]
  constructor
  · rintro ((⟨t,A,j,x,p⟩|⟨t,A,j,x,p⟩)|⟨t,A,j,x,p⟩)
    · exact ⟨A,j,volver g e (Or.inl ⟨t,x,p⟩)⟩
    · exact ⟨A,j,volver g e (Or.inr (Or.inl ⟨t,x,p⟩))⟩
    exact ⟨A,j,volver g e (Or.inr (Or.inr ⟨t,x,p⟩))⟩
  rintro ⟨A,j,h⟩
  rcases (FamiliasTercero.exacta g e).mp h with ⟨t,x,p⟩|⟨t,x,p⟩|⟨t,x,p⟩
  · exact Or.inl (Or.inl ⟨t,A,j,x,p⟩)
  · exact Or.inl (Or.inr ⟨t,A,j,x,p⟩)
  exact Or.inr ⟨t,A,j,x,p⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem eliminar : ∀ c ∈ completa, c ∈ clases ∨
    (c=(5822144,38263752) ∧ (153440,1417176) ∈ clases) ∨
    (c=(18293362,38263752) ∧ (1287250,1417176) ∈ clases) := by decide +kernel

theorem proyectar {k s F : Nat} (g : 0<k) (e : Rama k s F) :
    Visita k clases ↔ ∃ A j, Nueva k A s j ∧ j≤24 := by
  rw [← todas g e]
  constructor
  · rintro ⟨c,h,p⟩
    exact ⟨c,(List.mem_filter.mp h).1,p⟩
  rintro ⟨c,h,x,rfl⟩
  rcases eliminar c h with y|⟨rfl,y⟩|⟨rfl,y⟩
  · exact ⟨c,y,x,rfl⟩
  · exact ⟨_,y,4+27*x,by dsimp; omega⟩
  exact ⟨_,y,12+27*x,by dsimp; omega⟩

def separadas (p q : Codigo) :=
  p.1%Nat.gcd p.2 q.2 ≠ q.1%Nat.gcd p.2 q.2

instance (p q : Codigo) : Decidable (separadas p q) := by unfold separadas; infer_instance

def periodo := 459165024

theorem medidas : clases.length=90 ∧ clases.Pairwise separadas ∧
    (∀ c ∈ clases, c.1<c.2 ∧ c.2 ∣ periodo) ∧
    (clases.map (fun c => periodo/c.2)).sum=4727 := by decide +kernel

#print axioms proyectar
#print axioms medidas
end ClasesTercero
