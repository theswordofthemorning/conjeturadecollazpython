/- Los tres residuos son necesarios y dos pasos adicionales son óptimos
   para quitar la excepción. Se certifica incluso la falta de ambos apoyos. -/
import TresClasesIzquierda
import TrioAislado
namespace BordeTresClases
open Salidas RaicesGrafo TrioAislado InduccionAisladas TresClasesIzquierda

def Doble (k H : Nat) := (∀ b, Lado k b → ¬Apoyo k H b) ∧ ¬Directa k H

def prueba (k H : Nat) : Bool :=
  TrioAislado.tres k k (9*k+2) H && (List.range (H+1)).all fun i =>
    (List.range (H+1)).all fun j => iterar i (9*k+2) != iterar j (81*k+20)

theorem doble {k H : Nat} (p : prueba k H=true) : Doble k H := by
  simp only [prueba,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne] at p
  have f := verificar p.1
  constructor
  · intro b l a
    rcases a with ⟨m,u,i,j,g,e,v,w,r⟩|⟨i,v,_,r⟩
    · exact (f _ ⟨b,i,Or.inr l,v,rfl⟩).2 u j
        ⟨m,by omega,by omega,e,Or.inl g⟩ w r.symm
    exact Nat.not_le_of_gt (f _ ⟨b,i,Or.inr l,v,rfl⟩).1 r
  · rintro ⟨i,j,v,w,r⟩
    exact p.2 i (by omega) j (by omega) r

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem excepcion : Doble 39768215 31 :=
  doble (by decide +kernel)

theorem justo : Contacto 32 39768215 (9*39768215+2) :=
  ⟨5592405,50331647,32,26,by decide,Or.inl rfl,by decide,by decide,by decide⟩

theorem optimo (c : Nat) :
    (∀ h k : Nat, 20≤h → 2^h≤k → k<2^(h+1) →
      ¬Contacto (6*h/5+c) k (9*k+2) → Tres k) ↔ 2≤c := by
  constructor
  · intro u
    apply Nat.le_of_not_lt
    intro r
    have a : ¬Tres 39768215 := by unfold Tres; decide
    apply a (u 25 _ (by decide) (by decide) (by decide) _)
    rintro ⟨m,b,i,j,d,t,v,w,f⟩
    exact excepcion.1 _ (Or.inl rfl) (Or.inl ⟨m,b,i,j,d,t,by omega,by omega,f⟩)
  intro u h k a t b f
  exact dosMas (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) t) b a (by omega) f

theorem testigos :
    Doble 1048917 24 ∧ Doble 1055023 24 ∧ Doble 1097087 24 :=
  ⟨doble (by decide +kernel),doble (by decide +kernel),doble (by decide +kernel)⟩

theorem fijo : Doble 27962026 25 := doble (by decide +kernel)

#print axioms doble
#print axioms excepcion
#print axioms justo
#print axioms optimo
#print axioms testigos
#print axioms fijo
end BordeTresClases
