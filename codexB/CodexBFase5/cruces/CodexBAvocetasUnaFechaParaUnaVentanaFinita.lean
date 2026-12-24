import CodexBAvocetasElTableroTernarioConRelojes

/- Codex B · R886 · Avocetas. Si todas las unidades menores que N llegan a 1, hay un plazo común para reunir cualquier pareja de ellas. Las citas con 1 se suman sin pedir fases sincronizadas. -/
namespace CodexBAvocetasUnaFechaParaUnaVentanaFinita
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila nula_iff)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasCuatroListasParaTresNiveles (fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
open CodexBAvocetasHastaElDobleDelNivel (Piso Fase)
open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos)
open CodexBAvocetasDosNivelesRecuperanElAnterior (dos)
open CodexBAvocetasTresNivelesYTodoElIntervalo (todos)
open CodexBAvocetasPreguntas (marca si conserva)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura encuentro)
open CodexBPendientesImpares (Cita)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {n x y D w q j k : ℕ} {f : Fila}

open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel tablero lee_nivel paridad intervalo)
open Salidas (sumar)
variable {N r : ℕ}

def Resuelta (N : ℕ) := ∀ x, x%3≠0 → x<N → LlegaA1 x

theorem clase (x : ℕ) : marca 1 x=marca 1 1 ↔ LlegaA1 x := by
  rw [(si ..).mpr (identicos_refl 1),si,llega_a_1_iff]
  exact ⟨identicos_symm,identicos_symm⟩

theorem marcas (N : ℕ) : Piso N (marca 1) ↔ Resuelta N :=
  ⟨fun h x p v=>(clase x).mp (h x p v),fun h x p v=>(clase x).mpr (h x p v)⟩

theorem reloj (h : Resuelta N) : ∃ q, ∀ x, x%3≠0 → x<N → Cita q x 1 := by
  induction N with
  | zero => exact ⟨0,fun _ _ v=>by omega⟩
  | succ N ih =>
    obtain ⟨q,t⟩ := ih (fun x p v=>h x p (by omega))
    by_cases b : N%3=0
    · exact ⟨q,fun x p v=>t x p (by omega)⟩
    obtain ⟨i,j,e⟩ := (shortcut ..).mp ((llega_a_1_iff _).mp (h N b (by omega)))
    refine ⟨q+i+j,fun x p v=>?_⟩
    by_cases a : x=N
    · subst x;exact ⟨i,by omega,j,by omega,e⟩
    exact CodexBAvocetasCopias.amplia (t x p (by omega)) (by omega)

theorem combina (u : Cita q x 1) (v : Cita q y 1) : Cita (2*q) x y := by
  obtain ⟨i,a,j,b,t⟩ := u
  obtain ⟨k,c,l,d,f⟩ := v
  exact ⟨i+l,by omega,k+j,by omega,by rw [sumar,sumar,t,f,←sumar,←sumar,add_comm j l]⟩

theorem parejas (t : ∀ x, x%3≠0 → x<N → Cita q x 1) (e : 3∣D) (b : 4*D≤N) :
    nivel D (2*q)=true := by
  rw [lee_nivel]
  intro y p v
  have a (i : ℕ) (l : i≤3) : Cita q (ramas D y i) 1 := by
    have c : 3∣D*i := dvd_mul_of_dvd_left e _
    have d := Nat.mul_le_mul_left D l
    exact t _ (by unfold ramas;omega) (by unfold ramas;omega)
  exact (lectura ..).mpr ⟨0,by decide,combina (a 0 (by decide)) (a 1 (by decide)),
    combina (a 2 (by decide)) (a 3 (by decide))⟩

end CodexBAvocetasUnaFechaParaUnaVentanaFinita
#print axioms CodexBAvocetasUnaFechaParaUnaVentanaFinita.clase
#print axioms CodexBAvocetasUnaFechaParaUnaVentanaFinita.marcas
#print axioms CodexBAvocetasUnaFechaParaUnaVentanaFinita.reloj
#print axioms CodexBAvocetasUnaFechaParaUnaVentanaFinita.combina
#print axioms CodexBAvocetasUnaFechaParaUnaVentanaFinita.parejas
