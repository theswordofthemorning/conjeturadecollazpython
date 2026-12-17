/- De la hoja a una progresión de parejas y vuelta. -/
import UmbralTercero
import ConsultaSalida
namespace FilaTercero
open Salidas RachaDerecha DosTrasRacha CuatroPares UmbralTercero ArbolSalida ConsultaSalida

structure Fila where
  n : Nat
  p : Nodo
  M : Nat
  P : Nat
  base : Nat
  indice : Nat
  G : Nat
  deriving DecidableEq

def Valida (u r : Nat) (f : Fila) :=
    0<f.G ∧ f.M.Coprime f.P ∧ f.base<f.M ∧
    f.G*f.P=f.p.a ∧ f.G*f.M=f.p.g*81 ∧
    f.p.a*f.base+f.p.b=f.p.g*(81*f.indice+20)+f.p.c ∧
    f.p.g*9*u≤f.p.a ∧ f.p.c+f.p.g*(9*r+2)<f.p.b ∧
    f.indice<u*f.base+r ∧ f.P≤u*f.M

instance (u r f) : Decidable (Valida u r f) := by unfold Valida; infer_instance

def Pareja (t A : Nat) (f : Fila) :=
    ∃ l, t=f.base+f.M*l ∧ A=81*(f.indice+f.P*l)+20

theorem pareja {u r t A : Nat} {f : Fila} (h : Valida u r f) :
    (Sitio (u*t+r) A ∧ Vale t A f.p) ↔ Pareja t A f := by
  obtain ⟨g,c,b,y,w,e,d,x,i,l⟩ := h
  unfold Vale
  constructor
  · rintro ⟨⟨j,s,rfl⟩|⟨j,s,rfl⟩,v⟩
    · have a := Nat.mul_le_mul_right t d
      have z := Nat.mul_le_mul_left (f.p.g*9) s
      rw [Nat.mul_add,← Nat.mul_assoc] at z
      rw [Nat.mul_add,← Nat.mul_assoc] at v x
      omega
    rw [Nat.mul_add,← Nat.mul_assoc] at e v
    have a : f.P*t+f.M*f.indice=f.M*j+f.P*f.base := by
      apply Nat.eq_of_mul_eq_mul_left g
      rw [Nat.mul_add,Nat.mul_add f.G,← Nat.mul_assoc,← Nat.mul_assoc f.G f.M,
        ← Nat.mul_assoc f.G f.M,← Nat.mul_assoc f.G f.P,y,w]
      omega
    obtain ⟨o,a,z⟩ := FamiliasDesvio.linea c b a
    exact ⟨o,a,by rw [z]⟩
  rintro ⟨o,rfl,rfl⟩
  constructor
  · have a := Nat.mul_le_mul_right o l
    rw [Nat.mul_assoc] at a
    right
    refine ⟨f.indice+f.P*o,?_,rfl⟩
    rw [Nat.mul_add]
    omega
  have z : f.p.a*f.M=f.p.g*81*f.P := by
    rw [← y,← w,Nat.mul_right_comm]
  rw [Nat.mul_add f.p.a,Nat.mul_add 81,Nat.mul_add f.p.g,
    Nat.mul_add f.p.g,← Nat.mul_assoc f.p.a,← Nat.mul_assoc 81 f.P,
    ← Nat.mul_assoc f.p.g (81*f.P),← Nat.mul_assoc f.p.g 81,← Nat.mul_assoc f.p.g 81 f.P,z]
  rw [Nat.mul_add,← Nat.mul_assoc] at e
  omega

def Clase (t A j : Nat) (L : List Fila) :=
    ∃ f ∈ L, j=f.n+4 ∧ Pareja t A f

def Certificado (u r : Nat) (p : Nodo) (L : List Fila) :=
    L.map (fun f => (f.n,f.p))=ArbolSalida.buscar u r 0 20 p ∧
    ∀ f ∈ L, Valida u r f

instance (u r p L) : Decidable (Certificado u r p L) := by unfold Certificado; infer_instance

theorem alcance {u r t A j : Nat} {p : Nodo} {L : List Fila} (g : 0<u*t+r)
    (o : p.g%2=1) (c : Certificado u r p L) :
    (Sitio (u*t+r) A ∧ ∃ n, n≤20 ∧ j=n+4 ∧ Vale t (iterar n A) p) ↔ Clase t A j L := by
  constructor
  · rintro ⟨a,n,u,rfl,v⟩
    obtain ⟨q,m,h⟩ := (exacta g a o u).mpr v
    rw [← c.1,List.mem_map] at m
    obtain ⟨f,y,hf⟩ := m
    rw [Prod.mk.injEq] at hf
    obtain ⟨rfl,rfl⟩ := hf
    exact ⟨f,y,rfl,(pareja (c.2 f y)).mp ⟨a,h⟩⟩
  rintro ⟨f,y,h,w⟩
  obtain ⟨a,v⟩ := (pareja (c.2 f y)).mpr w
  have m : (f.n,f.p) ∈ ArbolSalida.buscar u r 0 20 p := by
    rw [← c.1,List.mem_map]
    exact ⟨f,y,rfl⟩
  obtain ⟨_,l,b,_⟩ := sonido _ _ _ o m v
  exact ⟨a,f.n,by omega,h,b⟩

#print axioms pareja
#print axioms alcance
end FilaTercero
