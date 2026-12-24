import CodexBAvocetasCincoNivelesDeMargen

/- Codex B · R1022 · Avocetas. Dos columnas que coinciden rama por rama a fechas fijas pueden intercambiar un emparejamiento a plazo explícito. -/
namespace CodexBAvocetasTransportarLosCuatroRelojes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasDecision (tablero Cubre acierta lectura exacto)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u w x y z q m : ℕ} {v g : Cuatro}

def columna (d i : ℕ) : Cuatro := fun p=>i+2^d*p

theorem normal (d i : ℕ) : numero 0 1 d i=columna d i := by
  funext p
  unfold numero CodexBTodasLasClasesEnCadaLinea.linea columna
  rw [one_mul,zero_add,add_comm]

theorem igual (a : iterar m x=iterar n y) (j : ℕ) :
    iterar (n+j) y=iterar (m+j) x := by rw [sumar,sumar m,a]

theorem traslada (a : iterar m x=iterar n y) (b : iterar m z=iterar n t)
    (h : Cita q x z) : Cita (q+n) y t := by
  obtain ⟨i,r,j,s,e⟩ := h
  refine ⟨n+i,by omega,n+j,by omega,?_⟩
  rw [igual a,igual b,add_comm m i,add_comm m j,sumar,sumar j,e]

theorem conserva (a : ∀ p, iterar m (v p)=iterar n (g p))
    (h : Juntas k q v) : Juntas k (q+n) g :=
  ⟨traslada (a _) (a _) h.1,traslada (a _) (a _) h.2⟩

theorem aumenta (h : Juntas k q v) (b : q≤r) : Juntas k r v :=
  ⟨amplia h.1 b,amplia h.2 b⟩

theorem llega (h : acierta q v=true) (a : ∀ p, iterar m (v p)=iterar n (g p)) :
    acierta (q+n) g=true := by
  obtain ⟨k,t,z⟩ := (lectura ..).mp h
  exact (lectura ..).mpr ⟨k,t,conserva a z⟩

theorem mas (h : acierta q v=true) (b : q≤r) : acierta r v=true := by
  obtain ⟨k,t,z⟩ := (lectura ..).mp h
  exact (lectura ..).mpr ⟨k,t,aumenta z b⟩

end CodexBAvocetasTransportarLosCuatroRelojes
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.normal
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.igual
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.traslada
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.conserva
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.aumenta
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.llega
#print axioms CodexBAvocetasTransportarLosCuatroRelojes.mas
