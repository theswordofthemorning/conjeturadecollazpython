import CodexBAvocetasElAlgoritmoDelMargen

/- Codex B · R1028 · Avocetas. Acertar sobre cada racha de la longitud solicitada da un plazo para sus llegadas. Dos pesos consecutivos bastan para resolver todos los pesos pequeños. -/
namespace CodexBAvocetasLeerLaRachaEnElTablero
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
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (Imagen reproduce)
open CodexBAvocetasTransportarLosCuatroRelojes (columna normal llega mas aumenta conserva)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (ensaya vecina)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasDeUnaParejaATodoElPiso (sin_huecos)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes minimo techo)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta reloj parejas)
variable {H W L M C D : ℕ}

theorem lee (l : tablero 0 1 L d q=true) (h : Racha d w y L) :
    acierta q (ramas (3^w) y)=true := by
  obtain ⟨t,p,a⟩ := h
  obtain ⟨j,r,k,b,g⟩ := (exacto ..).mp l t p (a L le_rfl).bajo
  rw [normal] at g
  obtain ⟨_,c,e⟩ := a j r
  have z : ∀ s, iterar d (columna d (t+j) s)=iterar 0 (ramas (3^w) y s) := by
    intro s
    rw [columna,(alzar ..).1,c,e,ramas,iterar,add_comm]
  exact (lectura ..).mpr ⟨k,b,conserva z g⟩

theorem nivel_completo (l : tablero 0 1 L d q=true) (v : 1≤W) (s : Semillas L W H)
    (b : H≤d) : nivel (3^W) q=true :=
  (lee_nivel ..).mpr (fun y p e=>lee l (todas v s b y p e))

theorem dos (l : tablero 0 1 L d q=true) (v : 1≤W) (s : Semillas L (W+1) H)
    (t : Semillas L (W+2) H) (b : H≤d) : Resuelta (36*3^W) := by
  apply (CodexBAvocetasElAmarreEnDosAlturasExactas.equivalencia v).mp
  exact ⟨q,Bool.and_eq_true_iff.mpr
    ⟨nivel_completo l (by omega) s b,nivel_completo l (by omega) t b⟩⟩

theorem menores (h : Resuelta (36*3^W)) :
    ∃ r, ∀ w, 1≤w → w≤W → nivel (3^w) r=true := by
  obtain ⟨q,t⟩ := reloj h
  refine ⟨2*q,fun w p l=>parejas t (dvd_pow_self _ (by omega)) ?_⟩
  have a := Nat.pow_le_pow_right (by decide : 0<3) l
  omega

theorem retorna (f : Firma d i w y) (g : acierta r (ramas (3^w) y)=true) :
    acierta (r+d) (columna d i)=true := by
  exact llega (m:=0) g (fun s=>by
    rw [columna,(alzar ..).1,f.cuenta,f.valor,ramas,iterar,add_comm])

end CodexBAvocetasLeerLaRachaEnElTablero
#print axioms CodexBAvocetasLeerLaRachaEnElTablero.lee
#print axioms CodexBAvocetasLeerLaRachaEnElTablero.nivel_completo
#print axioms CodexBAvocetasLeerLaRachaEnElTablero.dos
#print axioms CodexBAvocetasLeerLaRachaEnElTablero.menores
#print axioms CodexBAvocetasLeerLaRachaEnElTablero.retorna
