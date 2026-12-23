import CodexBCualquierCentro

/- Codex B · Dos extremos libres. Se fijan por separado el número
   de pasos impares y de pasos pares del tramo intermedio completo. -/
namespace CodexBPesosEntreDosUves
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (uve)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (total)
open CodexBCualquierCentro (entre)
open CodexBVueltaDeUves (Vueltas una)
attribute [local irreducible] Salidas.T Salidas.iterar peso QuinceMenos.pendientes
variable {w v L P E : ℕ}
set_option maxHeartbeats 1100000

theorem exactos (p : viajero w) (q : viajero v)
    (a : peso 16 (punta w)+47≤P) (b : 158≤E+peso 16 (punta w)) :
    ∃ x d, viajero x ∧ 0<d ∧ uve x=uve w ∧ uve (sigue^[d] x)=uve v ∧
      reloj x d=P+E ∧ total x d=P := by
  let m := P-(peso 16 (punta w)+47)
  let n := E+peso 16 (punta w)-158
  obtain ⟨r,h⟩ := CodexBUnTextoLibre.peso_exacto m n
  obtain ⟨x,d,g,u,t,e,f,_⟩ := entre p q (m+n) r
  have l : 0<d := by
    by_contra! z
    rw [show d=0 by omega,reloj] at e
    omega
  rw [h] at f
  unfold m n at *
  exact ⟨x,d,g,l,u,t,by omega,by omega⟩

theorem todos (p : viajero w) (q : viajero v) (a : 63≤P) (b : 158≤E) :
    ∃ x d, viajero x ∧ 0<d ∧ uve x=uve w ∧ uve (sigue^[d] x)=uve v ∧
      reloj x d=P+E ∧ total x d=P :=
  exactos p q (by have := Cota.tope 16 (punta w);omega) (by omega)

theorem vuelta (p : viajero w) (a : 63≤P) (b : 158≤E) :
    ∃ x d, viajero x ∧ 0<d ∧ uve x=uve w ∧ Vueltas x d 0 ∧
      reloj x d=P+E ∧ total x d=P := by
  obtain ⟨x,d,g,l,f,h,t,v⟩ := todos p p a b
  exact ⟨x,d,g,l,f,una.mpr (f.trans h.symm),t,v⟩

theorem ambos (p : viajero w) (a : 63≤P) (b : 158≤E) (r B N : ℕ) (q : viajero v) :
    ∃ x d j, viajero x ∧ B<x ∧ 0<d ∧ uve x=uve w ∧
      CodexBCuantasVueltas.Justas x d r ∧ reloj x d=P+E ∧ total x d=P ∧
      N<j ∧ (r+2)*d<j ∧ sigue^[j] x=v := by
  obtain ⟨y,d,g,l,f,h,t,z⟩ := vuelta p a b
  obtain ⟨x,j,u,k,s,m,e,c⟩ := CodexBTrasLasVueltas.dirige g l h q r B (N+(r+2)*d)
  obtain ⟨i,n⟩ := CodexBTramosDeUves.relojes g s m
  exact ⟨x,d,j,s,u,l,(CodexBTramosDeUves.inicio m).symm.trans f,e,i.symm.trans t,
    n.symm.trans z,by omega,by omega,c⟩

end CodexBPesosEntreDosUves
#print axioms CodexBPesosEntreDosUves.exactos
#print axioms CodexBPesosEntreDosUves.todos
#print axioms CodexBPesosEntreDosUves.vuelta
#print axioms CodexBPesosEntreDosUves.ambos
